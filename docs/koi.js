// One NeRO swim, followed by the two paths proved in DARCIII.Blind.
// The local optical instrument and the illustration of the fish are separate.
(() => {
  'use strict';
  const figure = document.getElementById('koi');
  if (!figure) return;
  const board = figure.querySelector('.koi-scene');
  const ctx = board.getContext('2d');
  const preference = matchMedia('(prefers-reduced-motion: reduce)');
  const smooth = x => x <= 0 ? 0 : x >= 1 ? 1 : x*x*(3-2*x);
  const TWO_PI = 2*Math.PI;

  // Evaluate the normal-incidence instrument and the material law
  // at the marked point. Both start from the stopped tangent frame.
  function experiment(s) {
    const a = 1, b = 4*s, c = -s, d = 1;
    // L = M diag(4,1) M^T is the transported slope precision. It is also
    // the footprint in this particular example. The Fresnel factor is fixed.
    const xx = 4*a*a+b*b, xy = 4*a*c+b*d, yy = 4*c*c+d*d;
    const peak = Math.sqrt(xx*yy-xy*xy)/2;
    // Initial shear A = [[1,1],[0,1]], F = M A. Unit stiffness.
    const e = a+b, f = c+d;
    const law=membrane([a,c,0,e,f,0]);
    const traction=Math.hypot(law[7],law[8],law[9]);
    return {a,b,c,d,xx,xy,yy,peak,energy:law[6],traction};
  }

  // The full surface and the three macro views use the same preintegrated
  // NeRO lights. Each material has a full and a specular-only response tile.
  let studio, closeDye;
  async function atlas() {
    const raw=atob(document.getElementById('koi-studio').textContent);
    const input=Uint8Array.from(raw,c=>c.charCodeAt(0));
    const stream=new Response(input).body.pipeThrough(new DecompressionStream('deflate'));
    studio=new Uint8Array(await new Response(stream).arrayBuffer());
    const size=960*960*3;
    if (studio.length!==2*size+1728*960) throw new Error('Unexpected studio map');
    closeDye=studio.subarray(2*size);
    studio=studio.subarray(0,2*size);
    for (let i=0;i<size;i++) studio[i+size]+=studio[i];
  }

  // Decode the original control lattice in the local viewing frame. Each
  // vertex remains attached to the same eight nodes throughout the swim.
  async function unpack() {
    const binary = atob(document.getElementById('koi-data').textContent);
    const input = new Uint8Array(binary.length);
    for (let i=0; i<binary.length; i++) input[i] = binary.charCodeAt(i);
    const stream = new Response(input).body.pipeThrough(new DecompressionStream('deflate'));
    const buf = await new Response(stream).arrayBuffer(), head = new DataView(buf);
    const [n,nf,nc,nn,frames,anchor,units] = [4,8,12,16,20,24,28].map(i=>head.getUint32(i,true));
    if (head.getUint32(0) !== 0x4b4f4931 || n !== 99486 || nf !== 196640 || frames !== 57)
      throw new Error('Unexpected swim record');
    let at = 32;
    function bytes(count) {
      const data = new Uint8Array(buf,at,count);
      at += count;
      return data;
    }
    function words(count) {
      const data = bytes(2*count), out = new Uint16Array(count);
      for (let i=0; i<count; i++) out[i] = data[i] | (data[i+count]<<8);
      return out;
    }
    const corners = words(nc*8), cell = words(n), local = words(3*n);
    const uv = words(2*n), material = bytes(n);
    const raw = bytes(12*nf), faces = new Uint32Array(3*nf);
    function difference(i) {
      return raw[i] | (raw[i+3*nf]<<8) | (raw[i+6*nf]<<16) | (raw[i+9*nf]<<24);
    }
    for (let f=0, a=0; f<nf; f++) {
      a += difference(f);
      faces[3*f] = a;
      faces[3*f+1] = a+difference(f+nf);
      faces[3*f+2] = a+difference(f+2*nf);
    }
    const stride = nn*3;
    const delta = new Int16Array(words(stride*frames).buffer);
    const motion = new Float32Array(delta.length);
    for (let i=0; i<stride; i++) {
      let v = 0, x = 0;
      for (let j=i; j<delta.length; j+=stride) {
        v += delta[j];
        x += v;
        motion[j] = x/units;
      }
    }
    const dye = bytes(1152*840+3*288*546);
    if (at !== buf.byteLength) throw new Error('Unexpected material record');
    const basis = new Float32Array(8*n), nodes = new Uint16Array(8*n);
    for (let i=0; i<n; i++) {
      const x=local[i]/1023, y=local[i+n]/1023, z=local[i+2*n]/1023;
      for (let j=0; j<8; j++) {
        basis[8*i+j]=(j&4?x:1-x)*(j&2?y:1-y)*(j&1?z:1-z);
        nodes[8*i+j]=corners[8*cell[i]+j];
      }
    }
    const pos = new Float32Array(3*n);
    const points = new Float32Array(stride);
    function pose(frame) {
      const f = Math.floor(frame), t = frame-f, a = f*stride, b = Math.min(f+1,frames-1)*stride;
      for (let i=0; i<stride; i++) points[i] = (1-t)*motion[a+i]+t*motion[b+i];
      for (let i=0; i<n; i++) {
        let x=0,y=0,z=0;
        for (let j=8*i; j<8*i+8; j++) {
          const p = nodes[j], w = basis[j];
          x+=w*points[p]; y+=w*points[p+nn]; z+=w*points[p+2*nn];
        }
        pos[i]=x; pos[i+n]=y; pos[i+2*n]=z;
      }
      // Cancel the sub-pixel quantisation residual at the common origin.
      if (frame === frames-1) {
        const x = pos[anchor], y = pos[anchor+n], z = pos[anchor+2*n];
        for (let i=0; i<n; i++) {
          pos[i]-=x; pos[i+n]-=y; pos[i+2*n]-=z;
        }
      }
    }
    return {n,frames,anchor,pos,uv,material,dye,faces,pose};
  }

  // The marked scale is the origin in metres. M(±t) is exact in an open
  // neighbourhood of it. Taper the tangent extension away from this region.
  // Outside a straight central segment, sweep transverse sections along
  // circular arcs of opposite signed curvature. Give the tail the larger bend.
  function bend(src,dst,n,t) {
    for (let i=0; i<n; i++) {
      const x=src[i], y=src[i+n], z=src[i+2*n];
      const r=Math.sqrt(x*x+4*(y*y+z*z));
      const s=t*(1-smooth((r-.018)/.12));
      const u=x+4*s*y, v=y-s*x;
      const run=u-Math.min(.023,Math.max(-.023,u));
      if (run===0 || !t) {
        dst[i]=u; dst[i+n]=v; dst[i+2*n]=z;
        continue;
      }
      // Rigid continuations preserve the head and tail beyond the curved trunk.
      const k=-t*(run>0 ? 28.0 : 18.0);
      const arc=Math.max(-.098,Math.min(.218,run));
      const tip=run-arc, theta=arc*k;
      const height=z+(run>0 ? .018 : .04);
      const radius=1/k-height;
      // |theta| < pi/2. Half angles keep 1-cos(theta) accurate at the stop.
      const half=Math.sin(theta*.5);
      const sn=2*half*Math.sqrt(1-half*half), vers=2*half*half;
      dst[i]=u-run+radius*sn+tip*(1-vers);
      dst[i+n]=v;
      dst[i+2*n]=z+radius*vers+tip*sn;
    }
  }

  // One point per small material-space cell. Reuse those vertex identities
  // in both branches and in both scroll directions.
  function samples(pos,n,side) {
    const cells=new Map();
    for (let i=0; i<n; i++) {
      const x=pos[i]/side, y=pos[i+n]/side, z=pos[i+2*n]/side;
      const a=Math.round(x), b=Math.round(y), c=Math.round(z);
      const key=a+128*b+16384*c;
      const d=(x-a)**2+(y-b)**2+(z-c)**2;
      const old=cells.get(key);
      if (!old || d<old.d) cells.set(key,{d,i});
    }
    return Uint32Array.from(cells.values(),p=>p.i);
  }

  const EYE=1.12;
  // View coordinates are in metres. Perspective and a real depth buffer
  // preserve foreshortening and let fins, tails and the marker occlude.
  function project(src,view,n,yaw,pitch) {
    const sa=Math.sin(yaw), ca=Math.cos(yaw), sb=Math.sin(pitch), cb=Math.cos(pitch);
    let l=1,r=-1,b=1,t=-1;
    for (let i=0; i<n; i++) {
      const x=src[i]-.05, y=src[i+n]+.014, z=src[i+2*n]+.022;
      const u=x*ca+z*sa, w=z*ca-x*sa;
      const v=y*cb-w*sb, d=w*cb+y*sb, f=EYE/(EYE-d);
      view[i]=u; view[i+n]=v; view[i+2*n]=d;
      l=Math.min(l,u*f); r=Math.max(r,u*f);
      b=Math.min(b,v*f); t=Math.max(t,v*f);
    }
    return {x:(l+r)/2,y:(b+t)/2,w:r-l,h:t-b};
  }

  function normals(pos,normal,faces,n) {
    normal.fill(0);
    for (let f=0; f<faces.length; f+=3) {
      const i=faces[f], j=faces[f+1], k=faces[f+2];
      const ux=pos[j]-pos[i], uy=pos[j+n]-pos[i+n], uz=pos[j+2*n]-pos[i+2*n];
      const vx=pos[k]-pos[i], vy=pos[k+n]-pos[i+n], vz=pos[k+2*n]-pos[i+2*n];
      const x=uy*vz-uz*vy, y=uz*vx-ux*vz, z=ux*vy-uy*vx;
      normal[i]+=x; normal[j]+=x; normal[k]+=x;
      normal[i+n]+=y; normal[j+n]+=y; normal[k+n]+=y;
      normal[i+2*n]+=z; normal[j+2*n]+=z; normal[k+2*n]+=z;
    }
  }

  // WebGL draws the same geometry as the software path. Keep the
  // measurement calculation independent of the choice of renderer.
  // The marked tangent frame was fitted on the unquantised resting
  // geometry. Within r < 18 mm the exact differential is diag(M(s),1).
  // Use its cofactor on the original normal, then rotate into view. This
  // avoids estimating the patch normal again from lossy moving triangles.
  function register(model,stopped) {
    const {n,faces,anchor}=model;
    const ref=new Float32Array(3*n), profile=new Float32Array(n), ids=[];
    normals(stopped,ref,faces,n);
    const mag=Math.hypot(ref[anchor],ref[anchor+n],ref[anchor+2*n]);
    ref[anchor]=ref[anchor+n]=0;
    ref[anchor+2*n]=Math.sign(ref[anchor+2*n])*mag;
    for (let i=0;i<n;i++) {
      const x=stopped[i], y=stopped[i+n], z=stopped[i+2*n];
      if (model.material[i]!==0 || Math.abs(x)>=.018) continue;
      const r=Math.sqrt(x*x+4*(y*y+z*z));
      if (r>=.018) continue;
      ids.push(i); profile[i]=1-smooth((r-.009)/.009);
    }
    model.profile=profile;
    model.transport=(ns,{t,yaw,pitch})=>{
      const sa=Math.sin(yaw),ca=Math.cos(yaw),sb=Math.sin(pitch),cb=Math.cos(pitch);
      for (const i of ids) {
        const x=ref[i]+t*ref[i+n], y=ref[i+n]-4*t*ref[i], z=(1+4*t*t)*ref[i+2*n];
        const d=z*ca-x*sa;
        ns[i]=x*ca+z*sa; ns[i+n]=y*cb-d*sb; ns[i+2*n]=d*cb+y*sb;
      }
    };
  }

  function acceleration({n,uv,material,dye,faces,profile}) {
    const surface=document.createElement('canvas');
    const gl=surface.getContext('webgl2',{
      antialias:true,alpha:true,depth:true,powerPreference:'low-power',
      failIfMajorPerformanceCaveat:true
    });
    if (!gl) return null;
    // Emulated WebGL can be substantially slower than our rasteriser.
    const info=gl.getExtension('WEBGL_debug_renderer_info');
    if (info && /SwiftShader|llvmpipe|WARP|Microsoft Basic Render|software rasterizer/i.test(
      gl.getParameter(info.UNMASKED_RENDERER_WEBGL))) return null;
    const program=gl.createProgram();
    function add(type,source) {
      const shader=gl.createShader(type);
      gl.shaderSource(shader,source);
      gl.compileShader(shader);
      if (!gl.getShaderParameter(shader,gl.COMPILE_STATUS))
        throw new Error(gl.getShaderInfoLog(shader));
      gl.attachShader(program,shader);
      gl.deleteShader(shader);
    }
    add(gl.VERTEX_SHADER,`#version 300 es
      precision highp float;
      layout(location=0) in float px;
      layout(location=1) in float py;
      layout(location=2) in float pz;
      layout(location=3) in float nx;
      layout(location=4) in float ny;
      layout(location=5) in float nz;
      layout(location=6) in vec4 pigment;
      layout(location=7) in float region;
      uniform float level;
      out float blend;
      uniform vec4 lens;
      uniform float eye;
      out vec3 m,n;
      out vec2 v;
      flat out int kind;
      void main(){
        float w = 1.0-pz/eye;
        gl_Position=vec4(lens.xy*vec2(px,py)+lens.zw*w,-pz,w);
        n=vec3(nx,ny,nz)*100000.0;
        blend=region*level;
        m=pigment.xyz;
        kind=int(pigment.w);
        v=-vec2(px,py)/(eye-pz);
      }`);
    add(gl.FRAGMENT_SHADER,`#version 300 es
      precision highp float;
      precision highp int;
      uniform highp usampler2D dye;
      uniform highp usampler2D scaleDye;
      uniform sampler2D studio;
      in float blend;
      vec3 illumination(int tile,vec2 index){
        vec2 base=160.*vec2(tile%6,tile/6);
        vec2 uv=(base+index+.5)/vec2(960.,1920.);
        vec3 a=texture(studio,uv).rgb;
        if (blend==0.) return a;
        return mix(a,texture(studio,uv+vec2(0.,.5)).rgb,blend);
      }
      in vec3 m,n;
      in vec2 v;
      flat in int kind;
      out vec4 rgba;
      void main(){
        int mat=kind;
        float tint=1.0;
        if(mat<4){
          float t=mat==0 ? fract(atan(m.y,m.z)/6.28318530718):m.y;
          ivec2 size=mat==0 ? ivec2(1152,840) : ivec2(288,546);
          ivec2 p=clamp(ivec2(vec2(m.x,t)*vec2(size)),ivec2(0),size-1);
          int idx=p.y*size.x+p.x+(mat==0 ? 0 : 1152*840+(mat-1)*288*546);
          int tex=int(texelFetch(dye,ivec2(idx%1152,idx/1152),0).r);
          vec2 micro=(vec2(m.x,t)*vec2(1152.,840.)-vec2(528.,84.))*6.;
          if(mat==0 && all(greaterThanEqual(micro,vec2(0.))) && all(lessThan(micro,vec2(1728.,960.))))
            tex=int(texelFetch(scaleDye,ivec2(micro),0).r);
          mat=tex&31;
          tint=.73+float(tex>>5)*.04;
        }
        vec3 eye=normalize(vec3(v,1.0));
        vec3 N=normalize(n);
        if(dot(N,eye)<0.0) N=-N;
        // Correct the lookup direction for a slightly off-axis eye.
        vec3 k=normalize(N-.5*vec3(v,0.));
        vec2 index=clamp(79.5*(1.+k.xy/(1.+abs(k.z))),0.,159.);
        vec3 full=illumination(mat*2,index), spec=illumination(mat*2+1,index);
        rgba=vec4(mix(spec,full,tint),1.);
      }`);
    gl.linkProgram(program);
    if (!gl.getProgramParameter(program,gl.LINK_STATUS))
      throw new Error(gl.getProgramInfoLog(program));
    gl.useProgram(program);
    gl.enable(gl.DEPTH_TEST);
    gl.uniform1i(gl.getUniformLocation(program,'studio'),1);
    gl.uniform1f(gl.getUniformLocation(program,'eye'),EYE);
    const lens=gl.getUniformLocation(program,'lens'), level=gl.getUniformLocation(program,'level');
    gl.uniform1i(gl.getUniformLocation(program,'scaleDye'),2);
    gl.bindTexture(gl.TEXTURE_2D,gl.createTexture());
    const H=Math.ceil(dye.length/1152);
    const tex=new Uint8Array(H*1152);
    tex.set(dye);
    gl.texImage2D(gl.TEXTURE_2D,0,gl.R8UI,1152,H,0,gl.RED_INTEGER,gl.UNSIGNED_BYTE,tex);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.NEAREST);
    gl.activeTexture(gl.TEXTURE1);
    gl.bindTexture(gl.TEXTURE_2D,gl.createTexture());
    gl.texImage2D(gl.TEXTURE_2D,0,gl.RGB8,960,1920,0,gl.RGB,gl.UNSIGNED_BYTE,studio);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR);
    gl.activeTexture(gl.TEXTURE2);
    gl.bindTexture(gl.TEXTURE_2D,gl.createTexture());
    gl.texImage2D(gl.TEXTURE_2D,0,gl.R8UI,1728,960,0,gl.RED_INTEGER,gl.UNSIGNED_BYTE,closeDye);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.NEAREST);
    gl.bindBuffer(gl.ARRAY_BUFFER,gl.createBuffer());
    gl.bufferData(gl.ARRAY_BUFFER,profile,gl.STATIC_DRAW);
    gl.vertexAttribPointer(7,1,gl.FLOAT,false,0,0);
    gl.enableVertexAttribArray(7);
    const terms=new Float32Array(4*n);
    for (let i=0; i<n; i++) {
      const v=uv[i+n]/65535, k=material[i];
      terms[4*i]=uv[i]/65535;
      terms[4*i+1]=k?v:Math.sin(TWO_PI*v);
      terms[4*i+2]=k?0:Math.cos(TWO_PI*v);
      terms[4*i+3]=k;
    }
    gl.bindBuffer(gl.ARRAY_BUFFER,gl.createBuffer());
    gl.bufferData(gl.ARRAY_BUFFER,terms,gl.STATIC_DRAW);
    gl.vertexAttribPointer(6,4,gl.FLOAT,false,0,0);
    gl.enableVertexAttribArray(6);
    const buffers=[gl.createBuffer(),gl.createBuffer()];
    for (let i=0; i<6; i++) {
      gl.bindBuffer(gl.ARRAY_BUFFER,buffers[Math.floor(i/3)]);
      gl.vertexAttribPointer(i,1,gl.FLOAT,false,0,(i%3)*4*n);
      gl.enableVertexAttribArray(i);
    }
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,gl.createBuffer());
    gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,faces,gl.STATIC_DRAW);
    return function paint(pos,normal,ppm,w,h,mx,my,blend) {
      if (gl.isContextLost()) return null;
      if (surface.width!==w || surface.height!==h) {
        surface.width=w; surface.height=h;
        gl.viewport(0,0,w,h);
      }
      gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
      gl.uniform1f(level,blend);
      gl.uniform4f(lens,2*ppm/w,2*ppm/h,-2*ppm*mx/w,-2*ppm*my/h);
      gl.bindBuffer(gl.ARRAY_BUFFER,buffers[0]);
      gl.bufferData(gl.ARRAY_BUFFER,pos,gl.STREAM_DRAW);
      gl.bindBuffer(gl.ARRAY_BUFFER,buffers[1]);
      gl.bufferData(gl.ARRAY_BUFFER,normal,gl.STREAM_DRAW);
      gl.drawElements(gl.TRIANGLES,faces.length,gl.UNSIGNED_INT,0);
      return surface;
    };
  }

  // During motion on the software path, sample alternate rings
  // of the regular body and fin grids. Keep tips, caps and ornaments.
  // Original vertices, UVs, camera and material-point samples are unchanged.
  function previewFaces({n,material,faces,uv,profile}) {
    const pick=Uint32Array.from({length:n},(_,i)=>i);
    for (let start=0; start<n;) {
      let end=start+1;
      while (end<n && material[end]===material[start]) end++;
      if (material[start]<4) {
        const last=material[start]===0?end-2:end;
        let stride=1;
        while (start+stride<last && uv[start+stride]===uv[start]) stride++;
        for (let i=start; i<last; i++) {
          if (profile[i]>0) continue;
          const col=(i-start)%stride, row=Math.floor((i-start)/stride);
          if (col%2 && (col+1<stride || !material[start])) pick[i]--;
          if (row%2 && i+stride<last) pick[i]-=stride;
        }
      }
      start=end;
    }
    const out=new Uint32Array(faces.length);
    let count=0;
    for (let i=0; i<faces.length; i+=3) {
      const a=pick[faces[i]], b=pick[faces[i+1]], c=pick[faces[i+2]];
      if (a!==b && a!==c && b!==c) {
        out[count++]=a; out[count++]=b; out[count++]=c;
      }
    }
    return out.slice(0,count);
  }

  function lightSample(id,tx,ty,fx,fy,c) {
    const j=((160*Math.floor(id/6)+ty)*960+160*(id%6)+tx)*3+c;
    const a=studio[j]+fx*(studio[j+3]-studio[j]);
    const b=studio[j+2880]+fx*(studio[j+2883]-studio[j+2880]);
    return a+fy*(b-a);
  }
  function renderer(model) {
    const {n,uv,material,dye,profile}=model;
    const preview=model.detail?model.faces:previewFaces(model);
    const surface = document.createElement('canvas');
    const pen = surface.getContext('2d');
    const x = new Float32Array(n), y = new Float32Array(n);
    let zbuf, baryA, baryB, triangle, image;
    let accelerated=null;
    try { if (!model.detail) accelerated=acceleration(model); } catch(e) {
      console.warn('Using software rendering for the koi',e);
    }
    let slow=0;
    const coarse=new Float32Array(224*224);
    function allocate(w,h) {
      const size = w*h;
      surface.width=w; surface.height=h;
      image=pen.createImageData(w,h);
      zbuf=new Float32Array(size);
      triangle=new Int32Array(size);
      baryA=new Float32Array(size); baryB=new Float32Array(size);
    }
    // Depth uses reciprocal distance. Interpolate material coordinates
    // and area-weighted normals with the same perspective correction.
    const normal=new Float32Array(3*n), inv=new Float32Array(n);
    return function render(pos,ppm,w,h,mx,my,fine,only=false,optics=null) {
      const faces=fine||accelerated?model.faces:preview;
      const ox=w*.5-mx*ppm, oy=h*.5+my*ppm;
      normals(pos,normal,faces,n);
      if (optics) model.transport(normal,optics);
      const level=optics?Math.min(1,(experiment(optics.t).peak-1)/.16):0;
      for (let i=0; i<n; i++) {
        const f=EYE/(EYE-pos[i+2*n]);
        inv[i]=f;
        x[i]=ox+ppm*pos[i]*f-.5;
        y[i]=oy-ppm*pos[i+n]*f-.5;
      }
      if (accelerated) {
        const start=performance.now();
        const tile=accelerated(pos,normal,ppm,w,h,mx,my,level);
        if (tile) {
          // For the vector overlay, check the front depth on a 3 mm grid.
          // This avoids transferring the GPU depth buffer to the CPU.
          const step=1/(.003*ppm);
          coarse.fill(0);
          for (let i=0; i<n; i++) {
            const cell=(112+((x[i]-w*.5)*step|0))+224*(112+((y[i]-h*.5)*step|0));
            if (inv[i]>coarse[cell]) coarse[cell]=inv[i];
          }
          slow=performance.now()-start>62 ? slow+1:0;
          if (slow>3) accelerated=null;
          return {surface:tile,x,y,inv,zbuf:coarse,w,h,ox,oy,ppm,step};
        }
        accelerated=null;
      }
      if (!image || surface.width!==w || surface.height!==h) allocate(w,h);
      zbuf.fill(0);
      triangle.fill(-1);
      for (let f=0; f<faces.length; f+=3) {
        const i=faces[f], j=faces[f+1], k=faces[f+2];
        const ax=x[i], bx=x[j], cx=x[k], ay=y[i], by=y[j], cy=y[k];
        const x0=Math.max(0,Math.ceil(Math.min(ax,bx,cx)));
        const x1=Math.min(w-1,Math.floor(Math.max(ax,bx,cx)));
        if (x1<x0) continue;
        const y0=Math.max(0,Math.ceil(Math.min(ay,by,cy)));
        const y1=Math.min(h-1,Math.floor(Math.max(ay,by,cy)));
        if (y1<y0) continue;
        const det=(ax-cx)*(by-cy)-(bx-cx)*(ay-cy);
        if (Math.abs(det)<1e-9) continue;
        const da=(by-cy)/det, db=(cy-ay)/det, ea=(cx-bx)/det, eb=(ax-cx)/det;
        const cz=inv[k], za=inv[i]-cz, zb=inv[j]-cz;
        for (let q=y0; q<=y1; q++) {
          let r=da*(x0-cx)+ea*(q-cy), s=db*(x0-cx)+eb*(q-cy), p=q*w+x0;
          for (let l=x0; l<=x1; l++,p++,r+=da,s+=db) {
            if (r<0 || s<0 || r+s>1) continue;
            const z=cz+r*za+s*zb;
            if (z<=zbuf[p]) continue;
            zbuf[p]=z;
            baryA[p]=r; baryB[p]=s; triangle[p]=f;
          }
        }
      }
      const px = image.data;
      for (let p=0; p<triangle.length; p++) {
        const f=triangle[p];
        if (f<0) { px[4*p+3]=0; continue; }
        const i=faces[f], j=faces[f+1], k=faces[f+2];
        const r=baryA[p]*inv[i]/zbuf[p], s=baryB[p]*inv[j]/zbuf[p], t=1-r-s;
        let mat=material[i], tint=1;
        if (mat<4) {
          const u=(r*uv[i]+s*uv[j]+t*uv[k])/65535;
          let a=uv[i+n], b=uv[j+n], c=uv[k+n];
          if (!mat && Math.max(a,b,c)-Math.min(a,b,c)>32768) {
            if (a<32768) a+=65535;
            if (b<32768) b+=65535;
            if (c<32768) c+=65535;
          }
          let v=(r*a+s*b+t*c)/65535;
          if (!mat && v>=1) v-=1;
          const W=mat?288:1152, H=mat?546:840, start=mat?1152*840+(mat-1)*288*546:0;
          let tex;
          // Re-evaluate the same NeRO pigments at high resolution on the
          // original material coordinates, without stretching screen pixels.
          const h=(u*1152-528)*6, l=(v*840-84)*6;
          if (!mat && h>=0 && h<1728 && l>=0 && l<960) {
            tex=closeDye[(h|0)+1728*(l|0)];
          } else {
            tex=dye[start+Math.min(W-1,(W*u)|0)+W*Math.min(H-1,(H*v)|0)];
          }
          mat=tex&31; tint=.73+(tex>>5)*.04;
        }
        let nx=normal[i]*r+normal[j]*s+normal[k]*t;
        let ny=normal[i+n]*r+normal[j+n]*s+normal[k+n]*t;
        let nz=normal[i+2*n]*r+normal[j+2*n]*s+normal[k+2*n]*t;
        const vx=(ox-.5-p%w)/(EYE*ppm), vy=((p/w|0)+.5-oy)/(EYE*ppm);
        const unit=(nx*vx+ny*vy+nz<0?-1:1)/Math.sqrt(nx*nx+ny*ny+nz*nz+1e-25);
        nx*=unit; ny*=unit; nz*=unit;
        const a=nx-.5*vx,b=ny-.5*vy;
        const multiplier=79.5/(Math.sqrt(a*a+b*b+nz*nz)+Math.abs(nz)+1e-12);
        const ix=79.5+a*multiplier, iy=79.5+b*multiplier;
        const tx=Math.max(0,Math.min(158,ix|0)),ty=Math.max(0,Math.min(158,iy|0));
        const mix=level*(r*profile[i]+s*profile[j]+t*profile[k]);
        for (let c=0;c<3;c++) {
          const spec=lightSample(2*mat+1,tx,ty,ix-tx,iy-ty,c);
          let colour=only?spec:spec+tint*(lightSample(2*mat,tx,ty,ix-tx,iy-ty,c)-spec);
          if (mix>0) {
            const sharp=lightSample(2*mat+37,tx,ty,ix-tx,iy-ty,c);
            const end=only?sharp:sharp+tint*(lightSample(2*mat+36,tx,ty,ix-tx,iy-ty,c)-sharp);
            colour+=mix*(end-colour);
          }
          px[4*p+c]=colour;
        }
        px[4*p+3]=255;
      }
      pen.putImageData(image,0,0);
      return {surface,x,y,inv,zbuf,w,h,ox,oy,ppm};
    };
  }



  // At the stopped surface choose an axial unit tangent u and its transverse
  // partner v. The initial shear sends the relaxed basis to (u,u+v).
  // This is a pointwise material assumption, not an equilibrium solve.
  function surfaceFrame({pos,faces,n,anchor}) {
    const ns=new Float32Array(3*n), basis=new Float32Array(n*6);
    normals(pos,ns,faces,n);
    const side=ns[anchor+2*n]<0?-1:1;
    for (let i=0; i<n; i++) {
      const k=i*6, x=ns[i], y=ns[i+n], z=ns[i+2*n];
      const h=Math.sqrt(y*y+z*z), length=Math.sqrt(x*x+h*h);
      if (i===anchor || length<1e-16) {
        basis[k]=1; basis[k+4]=1;
      } else if (h<1e-12) {
        basis[k+1]=1; basis[k+5]=Math.sign(x)*side;
      } else {
        basis[k]=h/length; basis[k+1]=-x*y/(h*length); basis[k+2]=-x*z/(h*length);
        basis[k+4]=side*z/h; basis[k+5]=-side*y/h;
      }
    }
    return basis;
  }

  // Analytic differential of bend() on the material tangent, including
  // taper, transverse offset from the spine and straight continuations.
  // At either curvature junction use the adjacent straight-side derivative.
  function stressAt(pos,n,basis,i,t,out) {
    const x=pos[i], y=pos[i+n], z=pos[i+2*n], j=i*6;
    const r=Math.sqrt(x*x+4*(y*y+z*z)), a=(r-.018)/.12;
    const s=t*(1-smooth(a));
    const grad=(a>0 && a<1)?-t*6*a*(1-a)/(.12*r):0;
    const u=x+4*s*y;
    const run=u-Math.min(.023,Math.max(-.023,u));
    const arc=Math.max(-.098,Math.min(.218,run));
    const k=-t*(run>0?28:18);
    const theta=k*arc, c=Math.cos(theta), d=Math.sin(theta);
    const stretch=run!==0 && run>-.098 && run<.218 ? 1-k*(z+(run>0 ? .018 : .04)) : 1;
    for (let col=0;col<=1;col++) {
      const m=col*3;
      const dx=basis[j]+col*basis[j+3],dy=basis[j+1]+col*basis[j+4],dz=basis[j+2]+col*basis[j+5];
      const ds=grad*(x*dx+4*(y*dy+z*dz));
      const du=stretch*(dx+4*(s*dy+y*ds));
      out[m]=c*du-d*dz;
      out[m+1]=dy-s*dx-x*ds;
      out[m+2]=d*du+c*dz;
    }
    return membrane(out);
  }

  // Both the lines and the history use this constitutive law.
  function membrane(out) {
    // F is 3 by 2. W = ||F^T F - I||², first Piola stress P = 4 F (F^T F - I).
    // Plot the traction P e₁ on a reference cut with normal e₁.
    const aa=out[0]**2+out[1]**2+out[2]**2-1;
    const ab=out[0]*out[3]+out[1]*out[4]+out[2]*out[5];
    const bb=out[3]**2+out[4]**2+out[5]**2-1;
    out[6]=aa*aa+2*ab*ab+bb*bb;
    for (let l=0;l<3;l++) out[7+l]=4*(out[l]*aa+out[l+3]*ab);
    return out;
  }

  // One bounded colour scale on both sides. W=3 is the colour of the
  // original shear. Values over 14 use the last swatch.
  const energyInk=['#006d8d','#008bbf','#0077cc','#3260c2','#5154ae','#64569c',
    '#833ea4','#aa128e','#cc006f','#db024a','#df3916','#ec6000'];
  function energyIndex(w) {
    return Math.min(11,Math.round(w<=3?5*w/3:5+6*(w-3)/11));
  }
  function energyStyle(w) { return energyInk[energyIndex(w)]; }

  function visibleAt(r,i) {
    if (r.step) {
      const a=112+((r.x[i]-r.w*.5)*r.step|0), b=112+((r.y[i]-r.h*.5)*r.step|0);
      return r.inv[i]+.005>=r.zbuf[a+224*b];
    }
    const px=Math.round(r.x[i]), py=Math.round(r.y[i]);
    return px>=0 && px<r.w && py>=0 && py<r.h &&
           r.inv[i]+.0035 >= r.zbuf[px+py*r.w];
  }

  // Average the projected vectors in a compact neighbourhood. Work in
  // metres relative to the ring so a resize does not change the field.
  function surfaceField(r,ref,view,model,basis,indices,t,s) {
    const {pos,n,anchor}=model, stress=field.value==='stress';
    const radius=.05, cells=new Map(), out=new Float64Array(10);
    const cellKey=(x,y)=>Math.floor(x/radius)+64*Math.floor(y/radius);
    const sa=Math.sin(s.yaw),ca=Math.cos(s.yaw),sb=Math.sin(s.pitch),cb=Math.cos(s.pitch);
    for (const i of indices) {
      if (!visibleAt(r,i)) continue;
      stressAt(pos,n,basis,i,t,out);
      let dx,dy;
      if (stress) {
        const x=out[7]*ca+out[9]*sa,z=out[9]*ca-out[7]*sa;
        const y=out[8]*cb-z*sb,depth=z*cb+out[8]*sb;
        // Differential of the perspective camera acting on P e₁.
        const f=r.inv[i];
        dx=f*(x+view[i]*depth*f/EYE);
        dy=-f*(y+view[i+n]*depth*f/EYE);
      } else {
        const f=EYE/(EYE-ref[i+2*n]);
        dx=(r.x[i]+.5-r.ox)/r.ppm-ref[i]*f;
        dy=(r.y[i]+.5-r.oy)/r.ppm+ref[i+n]*f;
      }
      const x=(r.x[i]-r.x[anchor])/r.ppm, y=(r.y[i]-r.y[anchor])/r.ppm;
      const key=cellKey(x,y);
      if (!cells.has(key)) cells.set(key,[]);
      cells.get(key).push({x,y,dx,dy,w:out[6]});
    }
    return function sample(x,y) {
      const key=cellKey(x,y);
      let dx=0,dy=0,w=0,sum=0;
      for (let j=-1;j<=1;j++) for (let i=-1;i<=1;i++) {
        const cell=cells.get(key+i+64*j);
        if (!cell) continue;
        for (const p of cell) {
          const q=1-((p.x-x)**2+(p.y-y)**2)/(radius*radius);
          if (q<=0) continue;
          const a=q*q;
          dx+=a*p.dx; dy+=a*p.dy; w+=a*p.w; sum+=a;
        }
      }
      const d=Math.hypot(dx,dy);
      if (sum<1 || d<sum*(stress ? .25 : .001*Math.abs(t))) return null;
      return {x,y,u:dx/d,v:dy/d,energy:w/sum};
    };
  }

  // Take 12 mm midpoint steps in both directions. Stop at the field
  // boundary, the marked scale or a sudden reversal in direction.
  function streamline(sample,steps,x,y,back=steps) {
    const seed=sample(x,y);
    if (!seed) return [];
    function follow(step,count) {
      const points=[];
      let p=seed;
      for (let i=0;i<count;i++) {
        const m=sample(p.x+.5*step*p.u,p.y+.5*step*p.v);
        if (!m) break;
        const q=sample(p.x+step*m.u,p.y+step*m.v);
        if (!q || q.x*q.x+q.y*q.y<.026**2 || p.u*q.u+p.v*q.v<.85) break;
        points.push(q);
        p=q;
      }
      return points;
    }
    return [...follow(-.012,back).reverse(),seed,...follow(.012,steps)];
  }

  // Starting points in metres from the ring. The two fields fan out
  // differently over the fins. Limit backward steps on the lower fin
  // so its line cannot jump the gap to the head when the fin turns.
  const seeds={
    stress:[[-.13,-.035],[-.10,-.01],[-.05,-.008],[.046,.015],[.11,.035],[-.03,.115,4]],
    displacement:[[-.15,.045],[-.11,.005],[-.07,.025],[-.015,-.06],[.05,-.035],[.072,-.011]]
  };

  // Reuse the paths across bends. Only the SVG dash moves during a hold.
  function tracerGroup(id) {
    const group=document.createElementNS(tracers.namespaceURI,'g');
    group.dataset.case=id;
    tracers.appendChild(group);
    return seeds.stress.map((_,i)=>{
      const trace=document.createElementNS(tracers.namespaceURI,'g');
      trace.classList.add('koi-pulse');
      trace.style.setProperty('--delay',i*65+'ms');
      const path=document.createElementNS(tracers.namespaceURI,'path');
      path.id='koi-trace-'+id+i;
      path.setAttribute('pathLength',100);
      const tip=document.createElementNS(tracers.namespaceURI,'use');
      tip.setAttribute('href','#'+path.id);
      trace.append(path,tip,tip.cloneNode());
      group.appendChild(trace);
      return path;
    });
  }

  function drawLines(sample,branch,x,y,ppm,weight,opacity) {
    ctx.save();
    ctx.lineCap='round'; ctx.lineJoin='round';
    const steps=field.value==='stress'?15:9;
    const point=(x,y)=>x.toFixed(1)+' '+y.toFixed(1);
    seeds[field.value].forEach((seed,i)=>{
      const points=streamline(sample,steps,...seed), tracer=branch[i];
      if (points.length<12) {
        tracer.removeAttribute('d');
        return;
      }
      for (const p of points) {
        p.x=x+p.x*ppm;
        p.y=y+p.y*ppm;
      }
      const a=points[0], b=points[points.length-1];
      const ink=ctx.createLinearGradient(a.x,a.y,b.x,b.y);
      const halo=ctx.createLinearGradient(a.x,a.y,b.x,b.y);
      let d='M'+point(a.x,a.y);
      // Join the midpoints with quadratic arcs, fading both ends.
      points.forEach((p,j)=>{
        const u=j/(points.length-1);
        const alpha=Math.round(255*smooth(Math.min(u,1-u)/.16)).toString(16).padStart(2,'0');
        ink.addColorStop(u,energyStyle(p.energy)+alpha);
        halo.addColorStop(u,'#ffffff'+alpha);
        const q=points[j+1];
        if (j && q) d+=' Q'+point(p.x,p.y)+' '+point((p.x+q.x)/2,(p.y+q.y)/2);
      });
      d+=' L'+point(b.x,b.y);
      const curve=new Path2D(d);
      ctx.globalAlpha=.7*opacity;
      ctx.strokeStyle=halo; ctx.lineWidth=3.4*weight; ctx.stroke(curve);
      ctx.globalAlpha=.93*opacity;
      ctx.strokeStyle=ink; ctx.lineWidth=1.75*weight; ctx.stroke(curve);
      tracer.setAttribute('d',d);
    });
    ctx.restore();
  }

  // Keep the original face indices and UVs around the marked scale.
  // A margin of neighbouring triangles supplies the same smooth normals
  // as the full model. Zoom by changing the lens, never by resizing RGB.
  function macroLens(model) {
    const {n,pos,uv,dye,material,faces,anchor}=model;
    const ids=[], local=new Int32Array(n).fill(-1), tri=[];
    for (let i=0; i<n; i++) {
      if (material[i]!==0 || Math.abs(pos[i])>.063 || Math.abs(pos[i+n])>.049 || pos[i+2*n]<-.035) continue;
      local[i]=ids.length; ids.push(i);
    }
    for (let j=0;j<faces.length;j+=3) {
      const a=local[faces[j]], b=local[faces[j+1]], c=local[faces[j+2]];
      if (a>=0 && b>=0 && c>=0) tri.push(a,b,c);
    }
    const count=ids.length, chart=new Uint16Array(2*count), eye=local[anchor];
    for (let i=0;i<count;i++) {
      chart[i]=uv[ids[i]]; chart[i+count]=uv[ids[i]+n];
    }
    const detail={n:count,material:new Uint8Array(count),uv:chart,dye,
      faces:Uint32Array.from(tri),detail:true,anchor:eye};
    const part=new Float32Array(3*count), lens=new Float32Array(3*count);
    for (let i=0;i<count;i++) {
      const j=ids[i];
      part[i]=pos[j]; part[i+count]=pos[j+n]; part[i+2*count]=pos[j+2*n];
    }
    register(detail,part);
    const zoom=renderer(detail);
    return function capture(source,angle,canvas,only,t,fine=true) {
      for (let i=0;i<count;i++) {
        const j=ids[i];
        part[i]=source[j]; part[i+count]=source[j+n]; part[i+2*count]=source[j+2*n];
      }
      // Each close-up uses the same fixed camera and lamps as the main bend.
      project(part,lens,count,0,angle);
      const f=EYE/(EYE-lens[eye+2*count]);
      // Use a smaller footprint during motion, still with every triangle.
      // Odd dimensions keep the central ray in the centre of a pixel.
      const w=fine?canvas.width:261,h=fine?canvas.height:121;
      const r=zoom(lens,w/.051,w,h,lens[eye]*f,lens[eye+count]*f,true,only,{t,yaw:0,pitch:angle});
      const pen=canvas.getContext('2d');
      // Change the screen convention for both lenses so the carp faces right.
      pen.setTransform(-1,0,0,1,canvas.width,0);
      pen.clearRect(0,0,canvas.width,canvas.height);
      pen.drawImage(r.surface,0,0,canvas.width,canvas.height);
    };
  }

  const tracers=figure.querySelector('.koi-tracers');
  const field=figure.querySelector('.koi-field');
  const spec=figure.querySelector('.koi-spec');
  const autoplay=figure.querySelector('.koi-auto');
  const control=figure.querySelector('.koi-control');
  const compare=figure.querySelector('.koi-compare');


  function marker(x,y,scale,amount,energy) {
    ctx.save();
    ctx.globalAlpha=amount;
    ctx.beginPath(); ctx.arc(x,y,10.5*scale,0,TWO_PI);
    ctx.strokeStyle='rgba(20,18,27,.75)'; ctx.lineWidth=6.8*scale; ctx.stroke();
    ctx.strokeStyle='white'; ctx.lineWidth=5.1*scale; ctx.stroke();
    ctx.strokeStyle=energyStyle(energy); ctx.lineWidth=2.65*scale; ctx.stroke();
    ctx.restore();
  }

  function readEnergy(el,m) {
    el.querySelector('.koi-energy').textContent=m.energy.toFixed(2);
    el.style.setProperty('--heat',energyStyle(m.energy));
  }

  // Each path is evaluated separately, including when the optical traces
  // coincide. The graph abscissa is the proportion of model time, not a
  // count of rendered frames. Rewinding therefore retraces the same record.
  const steps=100;
  function observe(u) {
    return [experiment(.2*u),experiment(-.2*u)];
  }
  const history=Array.from({length:steps+1},(_,j)=>observe(j/steps));
  function chart(root,optics) {
    const svg=root.querySelector('svg');
    const values=root.querySelectorAll('strong');
    const key=optics?'peak':'traction';
    const ticks=optics?[1,1.08,1.16]:[0,7,14];
    const base=ticks[0], span=ticks[2]-base;
    const svgNS='http://www.w3.org/2000/svg';
    function element(name,attrs,caption) {
      const node=document.createElementNS(svgNS,name);
      for(const [k,v] of Object.entries(attrs)) node.setAttribute(k,v);
      if(caption!==undefined) node.textContent=caption;
      svg.appendChild(node);
      return node;
    }
    let width=0,height=0,left,right,top,bottom,trails,traces,cursor,markers;
    const X=f=>left+(right-left)*f;
    const Y=v=>bottom-(bottom-top)*(v-base)/span;
    function axes(w,h) {
      width=w; height=h;
      const small=w<237;
      left=small?33:43; right=w-(small?6:10);
      top=small?9:13; bottom=h-(small?21:27);
      svg.setAttribute('viewBox','0 0 '+w+' '+h);
      svg.dataset.left=left; svg.dataset.right=right;
      svg.replaceChildren();
      for(const value of ticks) {
        const y=Y(value);
        element('line',{x1:left,x2:right,y1:y,y2:y,class:'koi-gridline'});
        element('text',{x:left-7,y:y+4,'text-anchor':'end'},optics?value.toFixed(2):value);
      }
      element('text',{x:left,y:h-3},'0%');
      element('text',{x:right,y:h-3,'text-anchor':'end'},'100%');
      if (!small) element('text',{x:X(.5),y:h-3,'text-anchor':'middle'},'Bend progress');
      if (!optics) {
        const y=Y(history[0][0].traction);
        element('line',{x1:left,x2:right,y1:y,y2:y,class:'koi-baseline'});
      }
      cursor=element('line',{y1:top,y2:bottom,class:'koi-playhead'});
      const classes=optics?['koi-same','koi-same']:['koi-a','koi-b'];
      trails=classes.map(c=>element('path',{class:c+' koi-trail'}));
      traces=classes.map(c=>element('path',{class:c}));
      markers=classes.map(c=>element('circle',{class:c,r:small?3:4}));
    }
    function trace(i,f,value) {
      let d='';
      for (let j=0;j<f*steps;j++) {
        d+=(j?'L':'M')+X(j/steps).toFixed(2)+' '+Y(history[j][i][key]).toFixed(2);
      }
      return d+(d?'L':'M')+X(f)+' '+Y(value);
    }
    return function plot(f,pair) {
      const w=svg.clientWidth,h=svg.clientHeight;
      if (!w || !h) return;
      if (width!==w || height!==h) axes(w,h);
      const x=X(f);
      cursor.setAttribute('x1',x); cursor.setAttribute('x2',x);
      for(let i=0;i<2;i++) {
        const value=pair[i][key];
        // During inspection retain the part the reader has already seen.
        if (extent>f) trails[i].setAttribute('d',trace(i,extent,observe(extent)[i][key]));
        else trails[i].removeAttribute('d');
        traces[i].setAttribute('d',trace(i,f,value));
        markers[i].setAttribute('cx',x); markers[i].setAttribute('cy',Y(value));
        if (values[i]) values[i].textContent=value.toFixed(2)+(optics?'×':'');
      }
    };
  }

  // No camera motion, recentering or rescaling during either bend.
  const duration=14200, stopAngle=.385;
  const startBend=.535;
  function shot(p) {
    const swim=Math.min(1,p/.20);
    const phase=swim<.66?swim/.83:1-(1-swim)**2/(.68*.83);
    const split=smooth((p-.30)/.165);
    const bend=Math.min(1,Math.max(0,(p-startBend)/(1-startBend)));
    const stage=p<.20?'swim':p<.235?'mark':p<.30?'still':
      p<.465?'split':p<startBend?'pair':p<1?'bend':'result';
    // Displacement has no direction until the copies have moved.
    const lines=field.value==='displacement'?smooth(bend/.1):Number(field.value==='stress');
    return {phase,stage,split,bend,yaw:0,pitch:stopAngle,
      copies:smooth((p-.302)/.163),readings:smooth((p-.343)/.116),
      mark:smooth((p-.20)/.035),field:lines*smooth((p-.465)/.06)};
  }

  function makeScene(model) {
    const {n,frames,anchor,pos,pose}=model;
    pose(frames-1);
    register(model,pos);
    const render=renderer(model);
    const [a,original,b]=figure.querySelectorAll('.koi-record');
    const patchA=a.querySelector('canvas'), patchB=b.querySelector('canvas');
    const patch0=original.querySelector('canvas');
    const plots=figure.querySelector('.koi-history');
    const optical=chart(plots.querySelector('.koi-optical'),true);
    const mechanical=chart(plots.querySelector('.koi-stress'),false);
    const shapeA=new Float32Array(3*n), shapeB=new Float32Array(3*n);
    const viewA=new Float32Array(3*n), viewB=new Float32Array(3*n);
    const reference=new Float32Array(3*n), arriving=new Float32Array(3*n);
    const indices=samples(pos,n,.01);
    const linesA=tracerGroup('a'),linesB=tracerGroup('b');
    const referencePose=pos.slice(), basis=surfaceFrame(model), capture=macroLens(model);
    const base=project(referencePose,reference,n,0,stopAngle);
    readEnergy(original,experiment(0));
    let previous=frames-1, measured=-1, component=null, sharp=false;

    // Keep a high-quality, immutable print of the stopped pose. The two
    // copies branch from these exact pixels and then deform independently.
    const still=document.createElement('canvas');
    let fixed=null,stamp='';
    const holdRatio=()=>Math.min(2.75,Math.max(2,devicePixelRatio||1));
    return function draw(progress,s,quality) {
      const W=board.clientWidth, H=board.clientHeight;
      if (!W || !H) return;
      // Keep the reference pixels on a fixed grid while the copies move.
      const retina=holdRatio();
      const ratio=quality?retina:Math.min(1.95,Math.max(1.23,805/W));
      const width=Math.round(W*retina), height=Math.round(H*retina);
      if (board.width!==width || board.height!==height) {
        board.width=width; board.height=height;
      }
      // Mirror the display axes consistently for the fish and its vectors.
      ctx.setTransform(-width/W,0,0,height/H,width,0);
      ctx.clearRect(0,0,W,H);
      ctx.imageSmoothingQuality='high';
      const frame=s.phase*(frames-1), amount=.2*s.bend;
      if (frame!==previous) { pose(frame); previous=frame; }
      const stopped=s.phase===1;
      if (!stopped) project(pos,arriving,n,0,stopAngle);
      // A fixed fit for the complete pair of paths, including the field lines.
      // Reserve space at the two outer edges even on narrow phone screens.
      const ppm=Math.min(.65*W/.54,H/.91);
      const pen=Math.min(1.06,Math.max(.56,ppm/780));
      const lane=Math.min(.32*H,.5*H-.158*ppm-10*pen);
      const centreX=.345*W, centreY=.5*H;
      const cx=centreX+(1-s.phase)*(W-centreX+.268*ppm);
      tracers.style.opacity=s.field;
      tracers.setAttribute('viewBox','0 0 '+W+' '+H);
      tracers.style.setProperty('--pen',pen);
      const w=Math.ceil(.585*ppm*ratio), h=Math.ceil((stopped ? .373 : .56)*ppm*ratio);
      const code=[W,H,width,height].join('/');
      function raster(view,t) {
        const optics=stopped?{t,yaw:0,pitch:stopAngle}:null;
        return render(view,ratio*ppm,w,h,base.x,base.y,quality,false,optics);
      }
      if (stopped && (!fixed || stamp!==code)) {
        still.width=Math.ceil(.585*ppm*retina);
        still.height=Math.ceil(.373*ppm*retina);
        const r=render(reference,retina*ppm,still.width,still.height,base.x,base.y,true,false,
          {t:0,yaw:0,pitch:stopAngle});
        still.getContext('2d').drawImage(r.surface,0,0);
        // The renderer reuses its raster and vertex buffers on every draw.
        fixed={surface:still,x:r.x[anchor],y:r.y[anchor],w:still.width,h:still.height};
        stamp=code;
      }
      if (amount>0 && amount!==measured) {
        bend(referencePose,shapeA,n,amount);
        bend(referencePose,shapeB,n,-amount);
        project(shapeA,viewA,n,0,stopAngle);
        project(shapeB,viewB,n,0,stopAngle);
      }
      const pair=observe(s.bend);
      function fish(view,y,alpha,t,energy,branch) {
        if (alpha<=0) return;
        const frozen=stopped && t===0 && (!branch || !s.field);
        const r=frozen?fixed:raster(view,t);
        const unit=1/(frozen?retina:ratio);
        const l=cx-.5*r.w*unit, top=y-.5*r.h*unit;
        ctx.globalAlpha=alpha;
        ctx.drawImage(r.surface,l,top,r.w*unit,r.h*unit);
        ctx.globalAlpha=1;
        if (branch && s.field) {
          const sample=surfaceField(r,reference,view,model,basis,indices,t,s);
          drawLines(sample,branch,l+(r.x[anchor]+.5)*unit,top+(r.y[anchor]+.5)*unit,
            ppm,pen,alpha*s.field);
        }
        if (s.mark>0) {
          const x=frozen?r.x:r.x[anchor], v=frozen?r.y:r.y[anchor];
          marker(l+(x+.5)*unit,top+(v+.5)*unit,pen,s.mark*alpha,energy);
        }
      }
      const delta=s.split*lane;
      fish(amount?viewA:reference,centreY-delta,s.copies,amount,pair[0].energy,linesA);
      fish(amount?viewB:reference,centreY+delta,s.copies,-amount,pair[1].energy,linesB);
      fish(stopped?reference:arriving,centreY,1,0,3,false);
      const only=spec.checked;
      if (component!==only) capture(referencePose,stopAngle,patch0,only,0);
      const fine=quality || amount===0;
      if (amount!==measured || component!==only || sharp!==fine) {
        capture(amount?shapeA:referencePose,stopAngle,patchA,only,amount,fine);
        capture(amount?shapeB:referencePose,stopAngle,patchB,only,-amount,fine);
        sharp=fine;
        readEnergy(a,pair[0]); readEnergy(b,pair[1]);
        measured=amount; component=only;
      }
      optical(s.bend,pair); mechanical(s.bend,pair);
      original.style.opacity=s.mark;
      a.style.opacity=b.style.opacity=s.readings;
      plots.style.setProperty('--recorded',s.mark);
      plots.dataset.paired=s.split>.4?'true':'false';
      const canInspect=!scrolling && progress>=startBend;
      if (plots.dataset.active!==String(canInspect)) {
        plots.dataset.active=String(canInspect);
        plots.tabIndex=canInspect?0:-1;
      }
      figure.dataset.stage=s.stage;
    };
  }

  const pin=figure.querySelector('.koi-pin');
  const note=figure.querySelector('.koi-note');
  const progress=figure.querySelector('.koi-progress');
  const hints={
    swim:'We follow one scale from the moment the koi stops.',
    mark:'The ring marks one point on a scale.',
    still:'The middle koi stays here as our reference. Its marked scale is already sheared.',
    split:'A and B start from the same state.',
    pair:'Both copies begin with the same specular return and the same stress.',
    bend:'At the mark, the specular returns agree as the stresses diverge.',
    result:'The returns match throughout. Stress rises in A and falls in B.'
  };
  let draw=null, scheduled=0, settled=0, last='', near=false, pinY=0;
  let p=preference.matches?1:0, paused=preference.matches, clock=null;
  let scrolling=false, refine=false;
  function schedule() {
    if (!scheduled && near && draw && !document.hidden) scheduled=requestAnimationFrame(update);
  }
  function invalidate() {
    last='';
    schedule();
  }
  function measure() {
    pinY=Math.max(8,Math.round((innerHeight-pin.offsetHeight)*.5));
    figure.style.setProperty('--pin-y',pinY+'px');
    invalidate();
  }
  function buttons() {
    control.hidden=compare.hidden=scrolling;
    if (p===1 && document.activeElement===compare) plots.focus({preventScroll:true});
    compare.disabled=p===1;
    const label=p===1?'Replay':paused?'Resume':'Pause';
    if (control.textContent!==label) control.textContent=label;
    autoplay.textContent=scrolling?'Autoplay':'Follow scroll';
    figure.dataset.mode=scrolling?'scroll':'auto';
  }
  function update(now) {
    scheduled=0;
    if (!near || !draw || document.hidden) {clock=null;return;}
    const box=pin.getBoundingClientRect();
    const visible=Math.min(box.bottom,innerHeight)-Math.max(box.top,0);
    const inView=visible>.54*Math.min(innerHeight,box.height);
    if (scrolling) {
      const rect=figure.getBoundingClientRect();
      const distance=rect.height-box.height;
      if (distance>0) {
        const travelled=pinY-rect.top;
        // Scroll positions can round off by a CSS pixel at either end.
        p=travelled<=1?0:travelled>=distance-1?1:travelled/distance;
      }
    }
    const advance=!scrolling && !paused && inView && p<1;
    if (advance && clock!==null) p=Math.min(1,p+Math.min(150,now-clock)/duration);
    clock=advance?now:null;
    const scene=shot(p), stage=scene.stage;
    const hold=stage==='still' || (stage==='pair' && p>=.525) || stage==='result';
    const fine=hold || refine || (!scrolling && paused && !drag);
    // During a hold the view and patch readings are already exact.
    const key=(hold?stage:p)+':'+fine;
    if (key!==last) {
      draw(p,scene,fine);
      let text=hints[stage];
      if (stage==='result' && !scrolling) text+=' Drag either graph to review.';
      if (stage==='bend' && paused && extent>0)
        text='Bend progress '+Math.round(100*scene.bend)+'%. Both graphs show the same instant.';
      if (note.textContent!==text) note.textContent=text;
      last=key;
    }
    tracers.toggleAttribute('data-running',inView && !preference.matches && !drag &&
      (!paused || p===1) && scene.field>0);
    progress.style.transform='scaleX('+p+')';
    if (scrolling) {
      clearTimeout(settled);
      if (!fine) settled=setTimeout(()=>{refine=true; schedule();},130);
    }
    refine=false;
    if (advance && p<1) schedule();
    if (p===1 && !scrolling && !paused) {paused=true; buttons();}
  }
  function mode(useScroll) {
    if (scrolling===useScroll) return;
    const above=figure.getBoundingClientRect().top+scrollY;
    scrolling=useScroll; extent=0;
    if (!scrolling && shot(p).stage==='result') p=0;
    paused=false; clock=null; buttons();
    const travel=figure.getBoundingClientRect().height-pin.offsetHeight;
    window.scrollTo({top:above-pinY+(scrolling?p*travel:0),behavior:'instant'});
    invalidate();
  }
  // Drag either time axis to inspect both branches at the same instant.
  // Retain the observed portion of each curve behind the moving markers.
  const plots=figure.querySelector('.koi-history');
  let drag=null, extent=0;
  function inspect(u) {
    if (scrolling) return;
    u=Math.max(0,Math.min(1,u));
    extent=Math.max(extent,shot(p).bend,u);
    p=startBend+(1-startBend)*u;
    clock=null; paused=true;
    buttons(); invalidate();
  }
  function pointerTime(e) {
    if (p<startBend) return;
    const svg=drag.svg, rect=svg.getBoundingClientRect();
    const x=(e.clientX-rect.left)*svg.clientWidth/rect.width;
    const left=Number(svg.dataset.left), right=Number(svg.dataset.right);
    inspect((x-left)/(right-left));
  }
  plots.addEventListener('pointerdown',e=>{
    const svg=e.target.closest('svg');
    if (plots.dataset.active!=='true' || !svg || e.button!==0 || !e.isPrimary) return;
    // On touch, wait for horizontal intent or a tap. A vertical page
    // scroll must never select a different instant or pause playback.
    drag={svg,id:e.pointerId,x:e.clientX,y:e.clientY,pending:e.pointerType!=='mouse'};
    plots.setPointerCapture(e.pointerId);
    if (!drag.pending) pointerTime(e);
  });
  plots.addEventListener('pointermove',e=>{
    if (!drag || drag.id!==e.pointerId || drag.vertical) return;
    if (drag.pending) {
      const dx=Math.abs(e.clientX-drag.x), dy=Math.abs(e.clientY-drag.y);
      if (Math.max(dx,dy)<5) return;
      if (dy>=dx) {drag.vertical=true; return;}
      drag.pending=false;
    }
    pointerTime(e);
  });
  plots.addEventListener('pointerup',e=>{
    if (drag && drag.id===e.pointerId && !drag.vertical) pointerTime(e);
  });
  plots.addEventListener('lostpointercapture',e=>{
    if (drag && drag.id===e.pointerId) {drag=null; invalidate();}
  });
  plots.addEventListener('keydown',e=>{
    if (plots.dataset.active!=='true') return;
    const step=e.shiftKey ? .1 : .01;
    const u=shot(p).bend;
    const keys={ArrowLeft:u-step,ArrowRight:u+step,Home:0,End:1};
    if (!Object.hasOwn(keys,e.key)) return;
    e.preventDefault(); inspect(keys[e.key]);
  });
  control.addEventListener('click',()=>{
    if (p===1) {p=0; paused=false; extent=0;} else paused=!paused;
    clock=null; buttons(); invalidate();
  });
  compare.addEventListener('click',()=>inspect(1));
  autoplay.addEventListener('click',()=>mode(!scrolling));
  field.addEventListener('change',()=>{
    figure.dataset.field=field.value;
    invalidate();
  });
  spec.addEventListener('change',invalidate);
  preference.addEventListener('change',()=>{
    if (scrolling) mode(false);
    paused=preference.matches; p=paused?1:0; clock=null; extent=0;
    buttons(); measure();
  });
  document.addEventListener('visibilitychange',()=>{
    clock=null;
    if (document.hidden) tracers.removeAttribute('data-running');
    else schedule();
  });
  new ResizeObserver(measure).observe(pin);
  window.addEventListener('resize',measure);
  window.addEventListener('scroll',schedule,{passive:true});
  buttons(); measure();
  let ready=false;
  const observer=new IntersectionObserver(entries=>{
    near=entries.some(e=>e.isIntersecting);
    if (!near) {clock=null; tracers.removeAttribute('data-running'); return;}
    if (ready) {schedule();return;}
    ready=true;
    Promise.all([unpack(),atlas()]).then(([model])=>{
      draw=makeScene(model);
      measure();
    }).catch(e=>{
      figure.hidden=true;
      console.warn('Koi figure unavailable',e);
    });
  },{rootMargin:'550px 0px'});
  observer.observe(figure);
})();
