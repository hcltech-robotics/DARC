// NeRO lacquer study. All three views share one camera, surface and clock.
(() => {
  'use strict';
  const inWorker = typeof document === 'undefined';
  const figure = inWorker ? null : document.querySelector('#lacquer');
  if (!inWorker && !figure) return;
  const one = selector => figure.querySelector(selector);
  const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));

  // Work in rest metres, retaining the original cell at
  // every vertex, including vertices arbitrarily close to a cell boundary.
  async function unpack(packed) {
    const stream = new Response(packed).body.pipeThrough(new DecompressionStream('deflate'));
    const buf = await new Response(stream).arrayBuffer();
    const header = new DataView(buf);
    const [n, nf, nc, nn, frames, units] = [4, 8, 12, 16, 20, 24].map(i => header.getUint32(i, true));
    const pitch = header.getFloat32(28, true);
    if (header.getUint32(0) !== 0x4e524231 || n !== 34834 || nf !== 69451 || frames !== 96)
      throw new Error('Unexpected motion record');
    let offset = 32;
    function words(size) {
      const values = new Uint16Array(size);
      const bytes = new Uint8Array(buf, offset, size * 2);
      for (let i = 0; i < size; i++) values[i] = bytes[i] | (bytes[i + size] << 8);
      offset += size * 2;
      return values;
    }
    const origin = new Int8Array(buf, offset, 3 * nc);
    offset += origin.length;
    const corner = words(nc * 8), cell = words(n), uvw = words(n * 3);
    const ao = new Uint8Array(buf, offset, n);
    offset += n;
    const ids = words(nf * 3), faces = new Uint16Array(ids.length);
    for (let f = 0, a = 0; f < nf; f++) {
      a = (a + ids[f]) & 65535;
      faces[3*f] = a;
      faces[3*f+1] = a + ids[f + nf];
      faces[3*f+2] = a + ids[f + 2*nf];
    }
    const stride = 3 * nn;
    const acc = new Int16Array(words(stride * frames).buffer);
    const studio = new Uint8Array(buf, offset, 128 * 64 * 3 * 3);
    offset += studio.length;
    if (offset !== buf.byteLength) throw new Error('Incomplete motion record');
    const motion = new Float32Array(acc.length);
    for (let j = 0; j < stride; j++) {
      let speed = 0, d = 0;
      for (let k = j; k < acc.length; k += stride) {
        speed += acc[k];
        d += speed;
        motion[k] = d / units;
      }
    }
    const rest = new Float32Array(4*n), basis = new Float32Array(32*n);
    for (let i = 0; i < n; i++) {
      const x = uvw[3*i] / 65535, y = uvw[3*i+1] / 65535, z = uvw[3*i+2] / 65535;
      for (let a = 0; a < 3; a++)
        rest[4*i+a] = (origin[3*cell[i]+a]/4 + uvw[3*i+a]/65535) * pitch;
      rest[4*i+3] = ao[i] / 255;
      for (let j = 0; j < 8; j++) {
        const a = j & 4 ? x : 1-x, b = j & 2 ? y : 1-y, c = j & 1 ? z : 1-z;
        const k = 32*i + 4*j;
        basis[k] = a*b*c;
        basis[k+1] = (j & 4 ? 1 : -1) * b*c / pitch;
        basis[k+2] = (j & 2 ? 1 : -1) * a*c / pitch;
        basis[k+3] = (j & 1 ? 1 : -1) * a*b / pitch;
      }
    }
    const pos = new Float32Array(3*n), normal = new Float32Array(3*n), magnitude = new Float32Array(n);
    function pose(frame, measure = 0) {
      const start = frame * stride;
      for (let i = 0; i < n; i++) {
        let x = rest[4*i], y = rest[4*i+1], z = rest[4*i+2];
        // x(X) = X + sum N_j(X) d_j, F = I + sum d_j (grad N_j)^T.
        let ax = 1, ay = 0, az = 0, bx = 0, by = 1, bz = 0, cx = 0, cy = 0, cz = 1;
        const id = 8*cell[i];
        for (let j = 0; j < 8; j++) {
          const p = start + corner[id+j], k = 32*i + 4*j;
          const dx = motion[p], dy = motion[p+nn], dz = motion[p+2*nn];
          const w = basis[k], u = basis[k+1], v = basis[k+2], t = basis[k+3];
          x += dx*w; y += dy*w; z += dz*w;
          ax += dx*u; ay += dy*u; az += dz*u;
          bx += dx*v; by += dy*v; bz += dz*v;
          cx += dx*t; cy += dy*t; cz += dz*t;
        }
        pos[3*i] = x; pos[3*i+1] = y; pos[3*i+2] = z;
        // ||(F^T F - I)/2||_F. Both copies of each mixed term count.
        const aa = ax*ax + ay*ay + az*az - 1, bb = bx*bx + by*by + bz*bz - 1;
        const cc = cx*cx + cy*cy + cz*cz - 1;
        const ab = ax*bx + ay*by + az*bz, bc = bx*cx + by*cy + bz*cz, ca = cx*ax + cy*ay + cz*az;
        const mixed = 2*(ab*ab + bc*bc + ca*ca);
        if (measure === 0) magnitude[i] = .5*Math.sqrt(aa*aa + bb*bb + cc*cc + mixed);
        else if (measure === 1) magnitude[i] = Math.sqrt(3 + aa + bb + cc); // ||F||_F
        else magnitude[i] = Math.sqrt((1+aa)**2 + (1+bb)**2 + (1+cc)**2 + mixed); // ||FᵀF||_F
      }
      normal.fill(0);
      for (let f = 0; f < faces.length; f += 3) {
        const a = faces[f]*3, b = faces[f+1]*3, c = faces[f+2]*3;
        const u = pos[b]-pos[a], v = pos[b+1]-pos[a+1], w = pos[b+2]-pos[a+2];
        const x = pos[c]-pos[a], y = pos[c+1]-pos[a+1], z = pos[c+2]-pos[a+2];
        const nx = v*z-w*y, ny = w*x-u*z, nz = u*y-v*x;
        normal[a] += nx; normal[a+1] += ny; normal[a+2] += nz;
        normal[b] += nx; normal[b+1] += ny; normal[b+2] += nz;
        normal[c] += nx; normal[c+1] += ny; normal[c+2] += nz;
      }
      for (let j = 0; j < normal.length; j += 3) {
        const x = normal[j], y = normal[j+1], z = normal[j+2];
        const t = 1 / (Math.sqrt(x*x + y*y + z*z) || 1);
        normal[j] *= t; normal[j+1] *= t; normal[j+2] *= t;
      }
    }
    return {n, frames, rest, faces, pos, normal, magnitude, pose, studio};
  }


  const reset = () => ({yaw: -.765, pitch: .17});
  const centre = [-.014, -.008, -.001], distance = .84;
  function camera({yaw, pitch}, aspect) {
    const a = Math.sin(yaw), b = Math.cos(yaw), c = Math.sin(pitch), d = Math.cos(pitch);
    const axis = [a*d, c, b*d], right = [b, 0, -a], up = [-a*c, d, -b*c];
    const eye = centre.map((x, i) => x + distance * axis[i]);
    // Leave enough headroom as the ears come towards the camera.
    const height = Math.max(.395 + .085 * Math.min(1, 2*Math.abs(pitch-.17)), .417/aspect);
    const fy = 2*distance / height;
    return {axis, right, up, eye, fx: fy/aspect, fy};
  }

  function lights(frame) {
    function unit(x,y,z) {
      const r = Math.hypot(x,y,z);
      return [x/r, y/r, z/r];
    }
    const s = 2*Math.PI*(frame+1)/96;
    const phi = -.99 + 1.41*Math.sin(s-.14*Math.PI);
    return [unit(Math.sin(phi),.97+.36*Math.cos(s),Math.cos(phi)), unit(.62,.21+.47*Math.sin(s),-.90)];
  }

  // Identical colour lookups for the plots, the legends and both renderers.
  function palettes() {
    const colours = new Uint8Array(256*2*3);
    figure.querySelectorAll('.bunny-scale').forEach((bar, j) => {
      const list = bar.style.getPropertyValue('--stops').match(/[0-9a-f]{6}/gi);
      const rgb = list.map(s => s.match(/../g).map(n => parseInt(n,16)));
      for (let i = 0; i < 256; i++) {
        const t = (rgb.length-1)*i/255, a = Math.min(rgb.length-2, Math.floor(t));
        for (let k = 0; k < 3; k++) {
          colours[(j*256+i)*3+k] = Math.round(rgb[a][k]*(1-t+a) + rgb[a+1][k]*(t-a));
        }
      }
    });
    return colours;
  }

  const vertex = `#version 300 es
  layout(location=0) in vec3 vertex;
  layout(location=1) in vec3 direction;
  layout(location=2) in vec4 rest;
  layout(location=3) in float strain;
  uniform vec3 rightAxis, upAxis, forwardAxis, eye;
  uniform vec2 focal;
  out vec3 p, normal;
  out vec4 material;
  out float magnitude;
  void main() {
    vec3 delta = vertex-eye;
    float depth = -dot(delta,forwardAxis);
    vec2 uv = vec2(dot(delta,rightAxis),dot(delta,upAxis));
    gl_Position = vec4(focal*uv, depth-.84, depth);
    normal = direction;
    p = vertex;
    material = rest;
    magnitude = strain;
  }`;

  function gpu(gl, model, colours, fragment) {
    const program = gl.createProgram();
    for (const [kind, code] of [[gl.VERTEX_SHADER,vertex],[gl.FRAGMENT_SHADER,fragment]]) {
      const shader = gl.createShader(kind);
      gl.shaderSource(shader, code);
      gl.compileShader(shader);
      if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(shader));
      gl.attachShader(program, shader);
      gl.deleteShader(shader);
    }
    gl.linkProgram(program);
    if (!gl.getProgramParameter(program, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(program));
    gl.useProgram(program);
    const names = ['rightAxis','upAxis','forwardAxis','eye','focal','keyLight','fillLight','mode','measure','room','colours'];
    const u = Object.fromEntries(names.map(name => [name,gl.getUniformLocation(program,name)]));
    const buffers = [model.pos, model.normal, model.rest, model.magnitude].map((array,i) => {
      const b = gl.createBuffer();
      gl.bindBuffer(gl.ARRAY_BUFFER, b);
      gl.bufferData(gl.ARRAY_BUFFER, array, i === 2 ? gl.STATIC_DRAW : gl.DYNAMIC_DRAW);
      gl.enableVertexAttribArray(i);
      gl.vertexAttribPointer(i, array.length/model.n, gl.FLOAT, false, 0, 0);
      return () => {
        gl.bindBuffer(gl.ARRAY_BUFFER, b);
        gl.bufferSubData(gl.ARRAY_BUFFER, 0, array);
      };
    });
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, gl.createBuffer());
    gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, model.faces, gl.STATIC_DRAW);
    function texture(unit, target, name, wrap) {
      gl.activeTexture(gl.TEXTURE0 + unit);
      gl.bindTexture(target, gl.createTexture());
      gl.texParameteri(target, gl.TEXTURE_MIN_FILTER, gl.LINEAR);
      gl.texParameteri(target, gl.TEXTURE_MAG_FILTER, gl.LINEAR);
      gl.texParameteri(target, gl.TEXTURE_WRAP_S, wrap);
      gl.texParameteri(target, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
      gl.uniform1i(u[name], unit);
    }
    texture(0, gl.TEXTURE_2D_ARRAY, 'room', gl.REPEAT);
    gl.texImage3D(gl.TEXTURE_2D_ARRAY,0,gl.RGB8,128,64,3,0,gl.RGB,gl.UNSIGNED_BYTE,model.studio);
    texture(1, gl.TEXTURE_2D, 'colours', gl.CLAMP_TO_EDGE);
    gl.texImage2D(gl.TEXTURE_2D,0,gl.RGB8,256,2,0,gl.RGB,gl.UNSIGNED_BYTE,colours);
    gl.enable(gl.DEPTH_TEST);
    gl.clearColor(0,0,0,0);
    return ({right, up, axis, eye, fx, fy}, frame, moved, measure) => {
      const w = gl.drawingBufferWidth/3, h = gl.drawingBufferHeight;
      if (moved) { buffers[0](); buffers[1](); buffers[3](); }
      gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
      const [key,fill] = lights(frame);
      gl.uniform3fv(u.keyLight, key);
      gl.uniform3fv(u.fillLight, fill);
      gl.uniform1i(u.measure,measure);
      gl.uniform3fv(u.rightAxis,right);
      gl.uniform3fv(u.upAxis,up);
      gl.uniform3fv(u.forwardAxis,axis);
      gl.uniform3fv(u.eye,eye);
      gl.uniform2f(u.focal,fx,fy);
      for (let i = 0; i < 3; i++) {
        gl.viewport(w*i,0,w,h);
        gl.uniform1i(u.mode,i);
        gl.drawElements(gl.TRIANGLES, model.faces.length, gl.UNSIGNED_SHORT, 0);
      }
    };
  }


  // Canvas 2D fallback for browsers with WebGL disabled. It keeps the same
  // rest-space texture, studio, light path, field scales and shared camera.
  function cpu(canvas, model, colours) {
    const {pos, normal, magnitude, rest, n, faces, studio} = model;
    const ctx = canvas.getContext('2d');
    const sx = new Float32Array(n), sy = new Float32Array(n), iz = new Float32Array(n);
    let w, h, pixels, depth, hits, wa, wb;

    function project({right:r,up:u,axis:d,eye,fx,fy}) {
      depth.fill(0);
      for (let i=0,j=0; i<n; i++,j+=3) {
        const x=pos[j]-eye[0], y=pos[j+1]-eye[1], z=pos[j+2]-eye[2];
        const k=iz[i]=-1/(d[0]*x+d[1]*y+d[2]*z);
        sx[i]=w*.5*(1+fx*k*(r[0]*x+r[1]*y+r[2]*z))-.5;
        sy[i]=h*.5*(1-fy*k*(u[0]*x+u[1]*y+u[2]*z))-.5;
      }
      // One visibility pass supplies perspective-correct weights for all three views.
      for (let f=0;f<faces.length;f+=3) {
        const a=faces[f], b=faces[f+1], c=faces[f+2];
        const ax=sx[a], ay=sy[a], bx=sx[b], by=sy[b], cx=sx[c], cy=sy[c];
        const l=Math.max(0,Math.ceil(Math.min(ax,bx,cx))), r=Math.min(w-1,Math.floor(Math.max(ax,bx,cx)));
        const t=Math.max(0,Math.ceil(Math.min(ay,by,cy))), bot=Math.min(h-1,Math.floor(Math.max(ay,by,cy)));
        if (l>r || t>bot) continue;
        const det=(ax-cx)*(by-cy)-(ay-cy)*(bx-cx);
        if (Math.abs(det)<1e-10) continue;
        const dx=(by-cy)/det, dy=(cx-bx)/det, ex=(cy-ay)/det, ey=(ax-cx)/det;
        for (let y=t;y<=bot;y++) {
          let s=dx*(l-cx)+dy*(y-cy), q=ex*(l-cx)+ey*(y-cy);
          for(let x=l;x<=r;x++,s+=dx,q+=ex) {
            if(s<0 || q<0 || s+q>1) continue;
            const i=y*w+x, a1=s*iz[a], a2=q*iz[b], z=a1+a2+(1-s-q)*iz[c];
            if(z<=depth[i]) continue;
            depth[i]=z; hits[i]=f; wa[i]=a1/z; wb[i]=a2/z;
          }
        }
      }
    }
    function smooth(t) { return t<=0 ? 0 : t>=1 ? 1 : t*t*(3-2*t); }
    function hash(i) {
      let x = Math.imul(i,0x9e3779b9);
      x = Math.imul(x^(x>>>16),0x7feb352d);
      x = Math.imul(x^(x>>>15),0x846ca68b);
      return ((x^(x>>>16))>>>8)/8388608-1;
    }
    const mix=(a,b,x)=>a+(b-a)*x;
    function noise(x,y,z,k) {
      x*=k; y*=k; z*=k;
      const i=Math.floor(x),j=Math.floor(y),l=Math.floor(z),u=smooth(x-i),v=smooth(y-j);
      const a=i+503*j+99191*l,b=a+99191;
      return mix(mix(mix(hash(a),hash(a+1),u),mix(hash(a+503),hash(a+504),u),v),
                 mix(mix(hash(b),hash(b+1),u),mix(hash(b+503),hash(b+504),u),v),smooth(z-l));
    }
    let gold, blue;
    function enamel(rx,ry,rz) {
      const x=rx+.14,y=ry+.32,z=rz+.73;
      const a=noise(x,y,z,21),b=noise(x,y,z,67),c=noise(x,y,z,174);
      const d=noise(x,y,z,380),e=noise(x,y,z,1100);
      const m=.018*a+.0045*b+.0015*c+.00055*d+.00023*e;
      const A=ry+.74*rx+.18*rz+.003+m, B=ry-.39*rx+.28*rz-.116-m*.8;
      const C=rx-.23*ry+.52*rz-.03-m*1.23, D=rx+.61*ry+.07*rz+.034+m*.81, E=ry+.09*rx-.31*rz+.108-m*.91;
      const f=Math.min(Math.abs(A)*.76,Math.abs(B)*.9,Math.max(Math.abs(C)*1.38,-A),
                       Math.max(Math.abs(D)*1.81,B),Math.max(Math.abs(E)*1.39,A));
      const main=1.53*(.00070+.00042*a+.00029*c+.00016*e)-f;
      const fine=.00022-Math.abs(A+.018-.011*b+.0009*d)*1.74;
      const vein=Math.max(main,Math.min(fine,.06-rz));
      gold=Math.max(smooth(.5+vein/Math.min(.0025,.4/h)),smooth((noise(x,y,z,850)+.32*d-.78)*12)*smooth(.84-f*79));
      blue=clamp(.46+.28*a+.12*b+.05*c+.035*d+.022*e,0,1);
      if (rx<-.08 && ry>.04 && rz>.04) {
        const eye=Math.sqrt(Math.min((rx+.0916)**2+1.36*(ry-.0563)**2+(rz-.0724)**2,
                                     (rx+.1458)**2+1.36*(ry-.0533)**2+(rz-.0548)**2));
        if (eye<.010) {
          gold=smooth((eye-.0059)/.0006)*smooth((.00845-eye)/.00085);
          blue=eye<.006?-.7:blue*.33;
        }
      }
    }
    const spec=new Float64Array(3), diffuse=new Float64Array(3), f0=new Float64Array(3);
    const power=[[2.1,1.71,1.28],[.46,.79,1.16]];
    function env(x,y,z,t,to) {
      const u=63.5+Math.atan2(x,z)*64/Math.PI, v=clamp(31.5+Math.asin(clamp(y,-1,1))*64/Math.PI,0,63);
      const k=Math.floor(u), l=Math.floor(v), a=3*(128*l+(k&127)), b=3*(128*l+((k+1)&127));
      const dy=l<63?384:0, size=24576, sx=u-k, sy=v-l;
      for(let j=0;j<3;j++) {
        const i=a+j+(t===2?size*2:0), q=b+j+(t===2?size*2:0);
        const l0=mix(mix(studio[i],studio[q],sx),mix(studio[i+dy],studio[q+dy],sx),sy);
        let val=l0*l0;
        if (t!==2) {
          const l1=mix(mix(studio[i+size],studio[q+size],sx),mix(studio[i+dy+size],studio[q+dy+size],sx),sy);
          val=mix(val,l1*l1,t);
        }
        to[j]=val*(6/65025);
      }
    }
    function tone(x) {
      x*=1.65;
      const c=x*(2.51*x+.03)/(x*(2.43*x+.59)+.14);
      return 255*(c<.0031308?12.92*c:1.055*Math.pow(c,1/2.4)-.055);
    }

    function shade({eye},lamps,measure) {
      const out=pixels.data, pitch=4*w;
      for(let i=0;i<w*h;i++) {
        if (!depth[i]) continue;
        const p=4*(i+2*w*Math.floor(i/w));
        const f=hits[i], a=faces[f], b=faces[f+1], c=faces[f+2], s=wa[i], t=wb[i], u=1-s-t;
        const j=3*a,k=3*b,l=3*c;
        let x=s*normal[j]+t*normal[k]+u*normal[l],y=s*normal[j+1]+t*normal[k+1]+u*normal[l+1];
        let z=s*normal[j+2]+t*normal[k+2]+u*normal[l+2];
        const m=1/(Math.sqrt(x*x+y*y+z*z)||1);
        x*=m; y*=m; z*=m;
        let vx=eye[0]-(s*pos[j]+t*pos[k]+u*pos[l]);
        let vy=eye[1]-(s*pos[j+1]+t*pos[k+1]+u*pos[l+1]);
        let vz=eye[2]-(s*pos[j+2]+t*pos[k+2]+u*pos[l+2]);
        const len=1/Math.sqrt(vx*vx+vy*vy+vz*vz);
        vx*=len; vy*=len; vz*=len;
        let nv=x*vx+y*vy+z*vz;
        if (nv<0) {nv=-nv; x=-x; y=-y; z=-z;}
        const ao=s*rest[4*a+3]+t*rest[4*b+3]+u*rest[4*c+3];
        {
          const e=s*magnitude[a]+t*magnitude[b]+u*magnitude[c];
          const d=e-Math.sqrt(3), span=measure===1 ? .05 : .10;
          const value=measure===0 ? Math.log1p(100*e)/Math.log(25) :
            .5+.5*Math.sign(d)*Math.log1p(10*Math.abs(d)/span)/Math.log(11);
          const index=3*(256+clamp(Math.floor(256*value),0,255));
          const light=(.72+.20*Math.max(0,(-.45*x+.82*y+.51*z)/1.06536)+.13*nv)*(.72+.28*ao);
          const o=p+2*pitch;
          out[o]=light*colours[index]; out[o+1]=light*colours[index+1]; out[o+2]=light*colours[index+2]; out[o+3]=255;
        }
        enamel(s*rest[4*a]+t*rest[4*b]+u*rest[4*c],
               s*rest[4*a+1]+t*rest[4*b+1]+u*rest[4*c+1],
               s*rest[4*a+2]+t*rest[4*b+2]+u*rest[4*c+2]);
        const g=gold, pupil=blue<0, dye=blue*blue;
        f0[0]=pupil ? .036:mix(.056,.99,g); f0[1]=pupil ? .036:mix(.063,.562,g); f0[2]=pupil ? .036:mix(.072,.112,g);
        const alpha=pupil ? .029:mix(.053+.042*blue,.09915,g), a2=alpha*alpha;
        const fv=(1-nv)**5;
        env(2*nv*x-vx,2*nv*y-vy,2*nv*z-vz,clamp((alpha-.05)/.053,0,1),spec);
        env(x,y,z,2,diffuse);
        for(let ch=0;ch<3;ch++) {
          const F=mix(f0[ch],1,fv); spec[ch]*=F; diffuse[ch]*=1-F;
        }
        for(let e=0;e<2;e++) {
          const L=lamps[e], nl=x*L[0]+y*L[1]+z*L[2];
          if(nl<=0) continue;
          const vh=Math.sqrt(.5*(1+vx*L[0]+vy*L[1]+vz*L[2])), nh=(nv+nl)/Math.max(2*vh,1e-8);
          const den=nh*nh*(a2-1)+1, ggx=a2/(Math.PI*den*den);
          const r=ggx*nl/((nl+Math.sqrt(a2+(1-a2)*nl*nl))*(nv+Math.sqrt(a2+(1-a2)*nv*nv)));
          const fh=(1-vh)**5;
          for(let ch=0;ch<3;ch++) {
            const F=mix(f0[ch],1,fh), flux=power[e][ch];
            spec[ch]+=flux*r*F; diffuse[ch]+=flux*nl/Math.PI*(1-F);
          }
        }
        const o=ao*ao;
        {
          out[p]=tone(o*spec[0]+ao*diffuse[0]*(pupil ? .001:mix(mix(.0018,.0085,dye),.138,g)));
          out[p+1]=tone(o*spec[1]+ao*diffuse[1]*(pupil ? .001:mix(mix(.0065,.111,dye),.059,g)));
          out[p+2]=tone(o*spec[2]+ao*diffuse[2]*(pupil ? .001:mix(mix(.014,.148,dye),.008,g)));
          out[p+3]=255;
        }
        {
          const Y=o*(.2126*spec[0]+.7152*spec[1]+.0722*spec[2]);
          const q=p+pitch,index=3*clamp(Math.floor(256*Math.log1p(80*Y)/Math.log(81)),0,255);
          out[q]=colours[index]; out[q+1]=colours[index+1]; out[q+2]=colours[index+2]; out[q+3]=255;
        }
      }
    }
    return (view,frame,moved,measure) => {
      if (!pixels || w*3!==canvas.width || h!==canvas.height) {
        if (!ctx) throw new Error('Canvas 2D unavailable');
        w=canvas.width/3; h=canvas.height;
        pixels=ctx.createImageData(w*3,h);
        depth=new Float32Array(w*h); hits=new Uint32Array(w*h);
        wa=new Float32Array(w*h); wb=new Float32Array(w*h);
      }
      pixels.data.fill(0);
      project(view);
      shade(view,lights(frame),measure);
      ctx.putImageData(pixels,0,0);
    };
  }


  // The hosted page can run the very same renderer in a worker. The offline
  // file and browsers without transferable canvases draw on the page.
  async function painter({surface, packed, colours, fragment, software}, onLoss) {
    const model = await unpack(packed);
    const gl = !software && surface.getContext('webgl2', {
      alpha: true, antialias: true, depth: true, powerPreference: 'low-power',
      failIfMajorPerformanceCaveat: true
    });
    if (gl) surface.addEventListener('webglcontextlost', onLoss, {once:true});
    const draw = gl ? gpu(gl,model,colours,fragment) : cpu(surface,model,colours);
    function render({w,h,frame,moved,measure,view}) {
      if (surface.width !== w*3 || surface.height !== h) {
        surface.width = w*3;
        surface.height = h;
      }
      if (moved) model.pose(frame,measure);
      draw(camera(view,w/h),frame,moved,measure);
    }
    return {render, frames:model.frames, software:!gl};
  }

  if (inWorker) {
    let engine;
    self.onmessage = async ({data}) => {
      try {
        if (data.surface) {
          engine = await painter(data, () => self.postMessage({failed:true}));
          self.postMessage({frames:engine.frames, software:engine.software});
        } else {
          engine.render(data);
          self.postMessage({painted:true});
        }
      } catch {
        self.postMessage({failed:true});
      }
    };
    return;
  }

  const rendererURL = document.currentScript.src;
  async function start() {
    const packed = await figureBytes('bunny-data');
    const fragment = document.getElementById('lacquer-fragment').textContent.trim();
    const stage = one('.bunny-stage');
    let view = reset(), drag = null;
    const reduce = matchMedia('(prefers-reduced-motion: reduce)');
    const colours = palettes();
    const field = one('#bunny-measure'), legend = one('#bunny-range');
    const options = [
      ['Strain','Green–Lagrange strain','0','0.04','0.24+'],
      ['Gradient','Deformation gradient','1.68−','√3','1.78+'],
      ['FᵀF','Right Cauchy–Green tensor','1.63−','√3','1.83+']
    ];
    function selectField() {
      const [label, name, low, mid, high] = options[field.selectedIndex];
      one('.metric-short').textContent = label;
      one('.metric-name').textContent = name;
      field.title = field.selectedOptions[0].textContent;
      legend.querySelectorAll('span').forEach((node,i) => node.textContent = [low,mid,high][i]);
      legend.setAttribute('aria-label',name+' magnitude, scale from '+low+' to '+high);
      rendered = -1;
      invalidate();
    }
    let canvas = one('canvas'), engine, worker, busy;
    let frame = 33, rendered = -1;
    let visible = true, ticket = 0, clock = null;
    let dirty = true, width, height, ratio;
    let lastPaint = 0, slowFrames = 0;

    function renderer(software = false, threaded = Boolean(rendererURL && window.Worker && canvas.transferControlToOffscreen)) {
      if (worker) worker.terminate();
      worker = engine = null;
      busy = true;
      rendered = -1;
      slowFrames = lastPaint = 0;
      dirty = true;
      const surface = canvas.cloneNode(false);
      canvas.replaceWith(surface);
      canvas = surface;
      function fallback(error) {
        if (canvas !== surface) return;
        if (!software) return renderer(true,threaded);
        if (threaded) return renderer(true,false);
        field.selectedIndex = 0;
        selectField();
        stage.removeAttribute('tabindex');
        stage.removeAttribute('aria-label');
        field.disabled = one('#bunny-reset').disabled = true;
        unavailable(error);
      }
      function ready(result) {
        if (canvas !== surface) return;
        engine = result;
        busy = false;
        invalidate();
      }
      const options = {packed, colours, fragment, software};
      if (!threaded) {
        painter({...options,surface}, fallback).then(ready, fallback);
        return;
      }
      try {
        const target = surface.transferControlToOffscreen();
        worker = new Worker(rendererURL);
        worker.onmessage = ({data}) => {
          if (surface !== canvas) return;
          if (data.failed) return fallback();
          if (!data.painted) return ready(data);
          busy = false;
          reveal();
          schedule();
        };
        worker.onerror = e => {
          e.preventDefault();
          if (surface === canvas) renderer(software,false);
        };
        worker.postMessage({...options,surface:target}, [target]);
      } catch {
        renderer(software,false);
      }
    }
    function schedule() {
      if (engine && !busy && !ticket && visible && !document.hidden) ticket = requestAnimationFrame(tick);
    }
    function invalidate() { dirty = true; schedule(); }
    function size() {
      width = canvas.clientWidth / 3;
      height = canvas.clientHeight;
      ratio = window.devicePixelRatio || 1;
      invalidate();
    }
    function tick(now) {
      ticket = 0;
      if (!engine || busy || document.hidden || !visible || !width || !height) { clock = null; return; }
      const running = !reduce.matches;
      if (running) {
        if (clock === null) clock = now-frame*1000/30;
        frame = Math.floor((now-clock)*.03 + .0001) % engine.frames;
        schedule();
      }
      // Emulated WebGL can take longer than the direct software renderer.
      // Switch only on sustained slow playback, never on one slow frame.
      if (!engine.software && running && lastPaint) {
        const gap = now-lastPaint;
        slowFrames = gap > 75 && gap < 900 ? slowFrames+1 : 0;
        if (slowFrames >= 5) return renderer(true);
      }
      const moved = frame !== rendered;
      if (!dirty && !moved) return;
      lastPaint = running ? now : 0;
      const scale = running ? clamp(354/width,.77,2) : clamp(550/width,1.45,2.5);
      const res = engine.software ? scale : Math.min(2.5,Math.max(1.5,ratio));
      const w = Math.round(width*res), h = Math.round(height*res);
      const request = {w,h,frame,moved,measure:field.selectedIndex,view};
      rendered = frame;
      dirty = false;
      if (worker) {
        // Send the latest pose only after the preceding frame finishes.
        busy = true;
        worker.postMessage(request);
        return;
      }
      try {
        engine.render(request);
        reveal();
      } catch(error) {
        if (!engine.software) return renderer(true,false);
        engine = null;
        field.disabled = one('#bunny-reset').disabled = true;
        unavailable(error);
      }
    }
    function reveal() {
      // Keep the labelled still in place until the renderer has painted a frame.
      if (figure.hasAttribute('data-preview')) {
        figure.removeAttribute('data-preview');
        stage.tabIndex = 0;
        stage.setAttribute('aria-label','Rotate all three views of the bunny');
        field.disabled = one('#bunny-reset').disabled = false;
      }
    }
    function rotate(yaw, pitch) {
      view = {yaw, pitch:clamp(pitch,-1.56,1.56)};
      const tilt = Math.abs(view.pitch-reset().pitch);
      stage.style.setProperty('--shadow',clamp(1-3.2*tilt,0,1).toFixed(2));
      invalidate();
    }
    function restore() {
      drag = null;
      rotate(reset().yaw,reset().pitch);
    }
    stage.addEventListener('pointerdown', e => {
      if (drag || e.button !== 0 || !e.isPrimary) return;
      stage.setPointerCapture(e.pointerId);
      drag = {id:e.pointerId, x:e.clientX, y:e.clientY, ...view};
    });
    stage.addEventListener('pointermove', e => {
      if (!drag || e.pointerId !== drag.id) return;
      const k = Math.PI / Math.max(125, width*.85);
      rotate(drag.yaw-(e.clientX-drag.x)*k,drag.pitch+(e.clientY-drag.y)*k);
    });
    for (const name of ['pointerup','pointercancel','lostpointercapture'])
      stage.addEventListener(name, e => { if (drag?.id === e.pointerId) drag = null; });
    stage.addEventListener('keydown', e => {
      if (e.altKey || e.ctrlKey || e.metaKey) return;
      const {yaw,pitch} = view, d = e.shiftKey ? .5 : .15;
      switch (e.key) {
        case 'Home': restore(); break;
        case 'ArrowLeft': rotate(yaw+d,pitch); break;
        case 'ArrowRight': rotate(yaw-d,pitch); break;
        case 'ArrowUp': rotate(yaw,pitch-d); break;
        case 'ArrowDown': rotate(yaw,pitch+d); break;
        default: return;
      }
      e.preventDefault();
    });
    one('#bunny-reset').addEventListener('click',restore);
    reduce.addEventListener('change', () => {
      clock = null;
      lastPaint = slowFrames = 0;
      invalidate();
    });
    document.addEventListener('visibilitychange', () => { clock = null; if (!document.hidden) invalidate(); });
    new IntersectionObserver(([entry]) => {
      visible = entry.isIntersecting;
      lastPaint = 0;
      clock = null;
      if (visible) invalidate();
    }).observe(figure);
    renderer();
    field.addEventListener('change',selectField);
    selectField();
    size();
    new ResizeObserver(size).observe(stage);
  }
  function unavailable(e) {
    figure.setAttribute('data-preview','');
    one('.bunny-status').textContent = 'Interactive views unavailable.';
    console.warn('Showing the static bunny preview.',e);
  }
  start().catch(unavailable);
})();
