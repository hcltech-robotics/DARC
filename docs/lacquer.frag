#version 300 es
precision highp float;
precision highp int;
precision highp sampler2DArray;

in vec3 p, normal;
in vec4 material;
in float magnitude;
uniform vec3 eye, keyLight, fillLight;
uniform int mode, measure;
uniform sampler2DArray room;
uniform sampler2D colours;
out vec4 pixel;

const float PI = 3.14159265359;
float hash(uint i) {
    uint x = i * 0x9e3779b9u;
    x = (x ^ (x >> 16u)) * 0x7feb352du;
    x = (x ^ (x >> 15u)) * 0x846ca68bu;
    return float((x ^ (x >> 16u)) >> 8u) / 8388608. - 1.;
}
float sliceNoise(uint i, vec2 t) {
    return mix(mix(hash(i),hash(i+1u),t.x), mix(hash(i+503u),hash(i+504u),t.x), t.y);
}
float field(vec3 p) {
    ivec3 q = ivec3(floor(p));
    uint i = uint(q.x + 503*q.y + 99191*q.z);
    vec3 t = smoothstep(0., 1., fract(p));
    return mix(sliceNoise(i,t.xy), sliceNoise(i+99191u,t.xy), t.z);
}

// NeRO's lacquer recipe in *material* metres. The blue dye, gilded joins
// and eye inlays travel with the surface. Only the highlights depend on view.
vec2 enamel(vec3 r) {
    vec3 q = r + vec3(.14,.32,.73);
    float a = field(q*21.), b = field(q*67.), c = field(q*174.);
    float d = field(q*380.), e = field(q*1100.);
    float m = .018*a + .0045*b + .0015*c + .00055*d + .00023*e;
    float A = r.y + .74*r.x + .18*r.z + .003 + m;
    float B = r.y - .39*r.x + .28*r.z - .116 - m*.8;
    float C = r.x - .23*r.y + .52*r.z - .03 - m*1.23;
    float D = r.x + .61*r.y + .07*r.z + .034 + m*.81;
    float E = r.y + .09*r.x - .31*r.z + .108 - m*.91;
    float h = .00070 + .00042*a + .00029*c + .00016*e;
    float f = min(abs(A)*.76, abs(B)*.9);
    f = min(f, max(abs(C)*1.38,-A));
    f = min(f, max(abs(D)*1.81,B));
    f = min(f, max(abs(E)*1.39,A));
    float hairline = .00022 - abs(A + .018 - .011*b + .0009*d)*1.74;
    float vein = max(h*1.53 - f, min(hairline,.06 - r.z));
    float width = max(.00056, min(.0025, fwidth(vein)));
    float gold = smoothstep(-.5*width,.5*width,vein);
    float fleck = smoothstep(.78,.78+1./12.,field(q*850.) + .32*d);
    gold = max(gold, fleck*smoothstep(0.,1.,.84-f*79.));
    float blue = clamp(.46+.28*a+.12*b+.05*c+.035*d+.022*e,0.,1.);
    vec3 a0 = (r-vec3(-.0916,.0563,.0724))*vec3(1.,1.16619,1.);
    vec3 a1 = (r-vec3(-.1458,.0533,.0548))*vec3(1.,1.16619,1.);
    float eyeD = min(length(a0),length(a1));
    if (eyeD < .010) {
        float ring = smoothstep(.0059,.0065,eyeD)*(1.-smoothstep(.0076,.00845,eyeD));
        return vec2(ring, eyeD < .006 ? -.7 : blue*.33);
    }
    return vec2(gold, blue);
}

vec2 direction(vec3 v) {
    return vec2(.5+atan(v.x,v.z)/(2.*PI), .5+asin(clamp(v.y,-1.,1.))/PI);
}
vec3 incident(vec2 uv, float layer) {
    vec3 radiance = texture(room, vec3(uv,layer)).rgb;
    return 6.*radiance*radiance;
}
vec3 fresnel(vec3 f0, float cosine) {
    float t = clamp(1.-cosine,0.,1.);
    return mix(f0,vec3(1.),t*t*t*t*t);
}
// Isotropic Cook–Torrance, GGX distribution and Smith masking. Contributions
// below include the projected solid-angle factor n·l for each distant lamp.
void lamp(vec3 n, vec3 v, float nv, float a2, vec3 f0, vec3 l, vec3 power,
          inout vec3 diffuse, inout vec3 spec) {
    float nl = dot(n,l);
    if (nl <= 0.) return;
    vec3 h = normalize(v+l);
    float nh = max(dot(n,h),0.);
    float den = nh*nh*(a2-1.)+1.;
    float ggx = a2/(PI*den*den);
    float vis = nl/((nl+sqrt(a2+(1.-a2)*nl*nl))*(nv+sqrt(a2+(1.-a2)*nv*nv)));
    vec3 F = fresnel(f0,dot(h,v));
    spec += power*ggx*vis*F;
    diffuse += power*nl/PI*(1.-F);
}
vec3 film(vec3 c) {
    c *= 1.65;
    c = clamp((c*(2.51*c+.03))/(c*(2.43*c+.59)+.14),0.,1.);
    return mix(12.92*c,1.055*pow(c,vec3(1./2.4))-.055,step(vec3(.0031308),c));
}
void main() {
    vec3 n = normalize(normal);
    vec3 v = normalize(eye-p);
    if (dot(n,v)<0.) n = -n;
    float nv = max(dot(n,v),.00001);
    float ao = material.w;
    if (mode == 2) {
        // The scale is fixed in material coordinates. A small neutral
        // modulation shows the shape even when strain vanishes everywhere.
        float t = log(1.+100.*max(magnitude,0.))/log(25.);
        if (measure != 0) {
            float d = magnitude-sqrt(3.);
            float span = measure == 1 ? .05 : .10;
            t = .5 + .5*sign(d)*log(1.+10.*abs(d)/span)/log(11.);
        }
        vec3 colour = texture(colours,vec2(t,.75)).rgb;
        float relief = .72+.20*max(dot(n,normalize(vec3(-.45,.82,.51))),0.)+.13*nv;
        pixel = vec4(colour*relief*(.72+.28*ao),1.);
        return;
    }
    vec2 dye = enamel(material.xyz);
    float g = dye.x, b = dye.y;
    vec3 base = mix(vec3(.0018,.0065,.014),vec3(.0085,.111,.148),b*b);
    base = mix(base,vec3(.138,.059,.008),g);
    vec3 f0 = mix(vec3(.056,.063,.072),vec3(.99,.562,.112),g);
    float alpha = mix(.053+.042*b,sqrt(.087*.113),g);
    if (b < 0.) { base = vec3(.001); f0 = vec3(.036); alpha = .029; }
    vec2 uv = direction(reflect(-v,n));
    vec3 env = mix(incident(uv,0.),incident(uv,1.),clamp((alpha-.05)/.053,0.,1.));
    vec3 F = fresnel(f0,nv);
    vec3 spec = env*F;
    vec3 diffuse = incident(direction(n),2.)*(1.-F);
    lamp(n,v,nv,alpha*alpha,f0,keyLight,vec3(2.1,1.71,1.28),diffuse,spec);
    lamp(n,v,nv,alpha*alpha,f0,fillLight,vec3(.46,.79,1.16),diffuse,spec);
    spec *= ao*ao;
    float Y = dot(spec,vec3(.2126,.7152,.0722));
    if (mode == 1) {
        pixel = vec4(texture(colours,vec2(log(1.+80.*Y)/log(81.),.25)).rgb,1.);
    } else {
        pixel = vec4(film(base*diffuse*ao + spec),1.);
    }
}
