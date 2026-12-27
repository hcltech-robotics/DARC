"""Small studio for the DARC I visual example. Blender 4.0, Cycles CPU."""
import sys
from pathlib import Path
from math import radians, sin, cos
import numpy as np
import bpy
from mathutils import Vector
import argparse
from time import perf_counter

ROOT=Path(__file__).resolve().parent
WORK=ROOT/'.build'

def setup(width,height,spp):
    bpy.ops.wm.read_factory_settings(use_empty=True)
    s=bpy.context.scene
    s.render.engine='CYCLES'
    s.cycles.device='CPU'
    s.cycles.samples=spp
    s.cycles.use_denoising=False
    s.cycles.use_adaptive_sampling=False
    s.cycles.max_bounces=8
    s.cycles.diffuse_bounces=1
    s.cycles.glossy_bounces=3
    s.cycles.transmission_bounces=7
    s.cycles.volume_bounces=0
    s.cycles.sample_clamp_indirect=4.
    s.cycles.blur_glossy=.35
    s.cycles.use_light_tree=False
    s.render.use_persistent_data=True
    s.render.threads_mode='FIXED'
    s.render.threads=2
    s.render.resolution_x=width
    s.render.resolution_y=height
    s.render.resolution_percentage=100
    s.render.image_settings.file_format='PNG'
    s.render.image_settings.color_mode='RGB'
    s.render.image_settings.compression=15
    s.render.film_transparent=False
    s.view_settings.view_transform='Standard'
    s.world=bpy.data.worlds.new('Studio')
    s.world.use_nodes=True
    w=s.world.node_tree
    lp=w.nodes.new('ShaderNodeLightPath')
    mix=w.nodes.new('ShaderNodeMixRGB')
    mix.inputs[1].default_value=(.66,.66,.66,1.)
    mix.inputs[2].default_value=(1.,1.,1.,1.)
    w.links.new(lp.outputs['Is Camera Ray'],mix.inputs[0])
    w.links.new(mix.outputs['Color'],w.nodes['Background'].inputs[0])
    return s

def point(obj,where):
    obj.rotation_euler=(Vector(where)-obj.location).to_track_quat('-Z','Y').to_euler()

def camera(scene,width,height):
    lens=bpy.data.cameras.new('Orthographic')
    lens.type='ORTHO'
    lens.ortho_scale=max(1.,width/height)*4.10
    obj=bpy.data.objects.new('Lens',lens)
    scene.collection.objects.link(obj)
    scene.camera=obj
    obj.location=(0.,-12.,3.58)
    point(obj,(0.,0.,1.78))
    return obj

def environment(tree,coords,specular=False):
    # Equirectangular studio, in linear radiance. No external textures.
    w,h=(1536,768) if specular else (512,256)
    theta=2*np.pi*(.5-(np.arange(w,dtype=np.float32)+.5)/w)[None,:]
    phi=np.pi*((np.arange(h,dtype=np.float32)+.5)/h-.5)[:,None]
    x,y,z=np.cos(theta)*np.cos(phi),np.sin(theta)*np.cos(phi),np.sin(phi)*np.ones_like(theta)
    def card(centre,width,height,edge=8):
        axis=np.array(centre,dtype=np.float32)
        axis=axis/np.linalg.norm(axis)
        u=np.cross(axis,[0,0,1]);u/=np.linalg.norm(u)
        v=np.cross(u,axis)
        dot=lambda q:q[0]*x+q[1]*y+q[2]*z
        depth=dot(axis)
        a=np.minimum(np.abs(dot(u))/np.maximum(depth*width,.001),4)
        b=np.minimum(np.abs(dot(v))/np.maximum(depth*height,.001),4)
        return (depth>0)*np.exp(-.85*(a**edge+b**edge))
    if specular:
        rad=.001+.70*card((-.82,-.72,.72),.15,.45,5)
        rad+=.28*card((-1.,-.42,.76),.045,.40,5)
        rad+=.109*card((-.79,-.54,.76),.44,.75,2)
        rad+=.54*card((.90,-.45,.31),.072,.51,5)
        rad+=.065*card((.90,-.45,.30),.22,.75,2)
        rad+=.87*card((.68,.69,.28),.15,.72,5)
        rad+=.79*card((-.58,.67,.32),.095,.74,5)
        rad+=.35*card((.25,-.03,1.),.48,.135,4)
        rad+=.042*card((-.41,-.3,-.88),.46,.23,4)
        rad+=.026*card((.03,-.94,.34),.53,.18,2)
        rad+=.59*card((-.025,-.990,.099),.176,.052,4)
        rad+=.10*card((-.025,-.990,.099),.35,.13,2)
        tint=(.94,.94,1.)
    else:
        rad=.055+.19*(z*.5+.5)+.06*x+.59*card((-.58,.9,.21),.60,.75,2)
        rad+=.85*card((.36,.8,.1),.40,.84,4)
        rad+=1.3*card((-.4,.51,-.62),.37,.56,4)
        tint=(.97,.90,1.)
    a=np.ones((h,w,4),dtype=np.float32)
    a[:,:,:3]=rad[:,:,None]*np.array(tint,dtype=np.float32)
    image=bpy.data.images.new('Softbox' if specular else 'Dome',width=w,height=h,float_buffer=True)
    image.colorspace_settings.name='Non-Color'
    image.pixels.foreach_set(a.ravel())
    image.update()
    tex=tree.nodes.new('ShaderNodeTexEnvironment')
    tex.image=image
    if coords:tree.links.new(coords,tex.inputs[0])
    return tex.outputs[0]

def lights(s):
    w=s.world.node_tree
    mix=next(n for n in w.nodes if n.type=='MIX_RGB')
    w.links.new(environment(w,None),mix.inputs[1])

def candy():
    m=bpy.data.materials.new('Blackcurrant')
    m.use_nodes=True
    tree=m.node_tree
    tree.nodes.clear()
    def node(t):return tree.nodes.new('ShaderNode'+t)
    def link(x,y):
        if isinstance(x,bpy.types.NodeSocket):tree.links.new(x,y)
        else:y.default_value=x
    def mix(op,a,b,f=1.):
        n=node('MixRGB')
        n.blend_type=op
        link(f,n.inputs[0]);link(a,n.inputs[1]);link(b,n.inputs[2])
        return n.outputs[0]
    def vec(op,a,b):
        n=node('VectorMath')
        n.operation=op
        link(a,n.inputs[0]);link(b,n.inputs[1])
        return n.outputs[0]
    geo=node('NewGeometry')
    coord=node('TexCoord')
    tex=node('TexNoise'); link(coord.outputs['Generated'],tex.inputs['Vector'])
    tex.inputs['Scale'].default_value=27.
    tex.inputs['Detail'].default_value=2.8
    bump=node('Bump'); bump.inputs['Strength'].default_value=.14
    bump.inputs['Distance'].default_value=.008
    link(tex.outputs['Fac'],bump.inputs['Height'])
    n=bump.outputs['Normal']
    view=geo.outputs['Incoming']
    ray=vec('REFLECT',vec('MULTIPLY',view,(-1.,-1.,-1.)),n)
    glossy=environment(tree,ray,True)
    layer=node('LayerWeight')
    layer.inputs[0].default_value=.38
    rim=layer.outputs['Facing']
    pigment=node('Attribute')
    pigment.attribute_name='features'
    tint=pigment.outputs['Color']
    local=mix('MIX',(.006,.0007,.028,1.),(.072,.014,.19,1.),rim)
    base=mix('MULTIPLY',local,tint)
    a=mix('ADD',base,glossy)
    mask=mix('MIX',a,(.012,.0015,.032,1.),geo.outputs['Backfacing'])
    emit=node('Emission');link(mask,emit.inputs[0])
    refr=node('BsdfRefraction')
    refr.inputs['Roughness'].default_value=0.
    refr.inputs['IOR'].default_value=1.435
    trans=mix('MULTIPLY',(.88,.52,.98,1.),tint)
    link(trans,refr.inputs[0]);link(n,refr.inputs['Normal'])
    add=node('AddShader')
    link(emit.outputs[0],add.inputs[0])
    link(refr.outputs[0],add.inputs[1])
    vol=node('VolumeAbsorption')
    vol.inputs[0].default_value=(.47,.008,.85,1.)
    vol.inputs[1].default_value=1.35
    out=node('OutputMaterial')
    link(add.outputs[0],out.inputs[0])
    link(vol.outputs[0],out.inputs[1])
    return m

def features(body,v):
    # The eyes and nose are moulded details, with darker fruit colouring.
    x,y,z=v.T
    ease=lambda a:np.clip(a,0.,1.)**2*(3.-2.*np.clip(a,0.,1.))
    eye=ease((1.08-((abs(x)-.347)/.101)**2-((z-2.862)/.113)**2)/.38)*ease((-.586-y)/.046)
    nose=ease((1.13-(x/.191)**2-((z-2.55)/.116)**2)/.28)*ease((-.858-y)/.04)
    smile=ease((.288-abs(x))/.027)*ease((.035-abs(z-2.316-1.34*x*x))/.027)*ease((-.719-y)/.04)
    a=(1.-.975*eye)*(1.-.90*nose)*(1.-.87*smile)
    col=body.color_attributes.new(name='features',type='FLOAT_COLOR',domain='POINT')
    col.data.foreach_set('color',np.ascontiguousarray(np.c_[a,a,a,np.ones_like(a)],dtype='float32').ravel())

def sculpt(scene):
    g=np.load(WORK/'sweet.npz')
    v,tri=g['v'],g['tri']
    body=bpy.data.meshes.new('Mould')
    body.from_pydata(v.tolist(),[],tri.tolist())
    body.polygons.foreach_set('use_smooth',np.ones(len(tri),dtype=bool))
    body.update()
    obj=bpy.data.objects.new('Bear',body)
    scene.collection.objects.link(obj)
    features(body,v)
    body.materials.append(candy())
    return obj,v

def pose(obj,v,pull,yaw):
    from mould import deform
    u=deform(v,pull)
    obj.data.vertices.foreach_set('co',np.ascontiguousarray(u,dtype='float32').ravel())
    obj.data.update()
    obj.rotation_euler.z=radians(yaw)

def bubbles(s):
    """Microbubbles follow the rubbery solid, including their local flattening."""
    from mould import mould
    import bmesh
    rng=np.random.default_rng(778)
    points=rng.uniform([-1.34,-.99,.14],[1.34,.26,3.49],size=(4000,3))
    x,y,z=points.T
    field=mould(x,y,z)
    possible=points[(field<-.021)&(field>-.27)&~((abs(x)<.59)&(z>2.14)&(z<3.05))]
    spots=possible[:225]
    bm=bmesh.new()
    bmesh.ops.create_icosphere(bm,subdivisions=2,radius=1)
    bm.verts.index_update()
    v=np.array([p.co[:] for p in bm.verts])
    t=np.array([[p.index for p in f.verts] for f in bm.faces])
    bm.free()
    size=.003+.011*rng.random(len(spots))**3
    centres=spots[:,None,:]+v[None,:,:]*size[:,None,None]
    faces=t[None,:,:]+np.arange(len(spots))[:,None,None]*len(v)
    verts=centres.reshape(-1,3)
    data=bpy.data.meshes.new('Bubbles')
    data.from_pydata(verts.tolist(),[],faces.reshape(-1,3).tolist())
    data.polygons.foreach_set('use_smooth',np.ones(len(data.polygons),dtype=bool))
    obj=bpy.data.objects.new('Bubbles',data)
    s.collection.objects.link(obj)
    mat=bpy.data.materials.new('Air pockets')
    mat.use_nodes=True
    tree=mat.node_tree
    bubble=tree.nodes.new('ShaderNodeBsdfRefraction')
    bubble.inputs['Roughness'].default_value=0.
    bubble.inputs['IOR'].default_value=1./1.435
    glow=tree.nodes.new('ShaderNodeEmission')
    glow.inputs[0].default_value=(.36,.21,.6,1.)
    add=tree.nodes.new('ShaderNodeAddShader')
    tree.links.new(glow.outputs[0],add.inputs[0])
    tree.links.new(bubble.outputs[0],add.inputs[1])
    tree.links.new(add.outputs[0],tree.nodes['Material Output'].inputs[0])
    data.materials.append(mat)
    return obj,verts

def main():
    sys.path.insert(0,str(ROOT))
    ap=argparse.ArgumentParser()
    ap.add_argument('--bake',action='store_true')
    ap.add_argument('--width',type=int,default=1088)
    ap.add_argument('--height',type=int,default=832)
    ap.add_argument('--spp',type=int,default=7)
    ap.add_argument('--yaw',type=float,default=-13.)
    ap.add_argument('--pull',type=float,default=0.)
    ap.add_argument('--name',default='bear')
    args=ap.parse_args(sys.argv[sys.argv.index('--')+1:])
    s=setup(args.width,args.height,args.spp)
    camera(s,args.width,args.height)
    lights(s)
    obj,v=sculpt(s)
    air,centres=bubbles(s)
    start=perf_counter()
    if args.bake:
        from timing import TURN,PULL,LAST,key
        cache=WORK/'bear'
        cache.mkdir(exist_ok=True)
        # Render representative stills first. An interrupted bake can resume.
        first=[TURN,TURN+PULL,0,LAST,TURN+PULL//2,TURN//2]
        for index in dict.fromkeys(first+list(range(LAST+1))):
            dest=cache/f'{index:03d}.png'
            if dest.exists(): continue
            pull,yaw=key(index)
            pose(obj,v,pull,yaw)
            pose(air,centres,pull,yaw)
            s.render.filepath=str(cache/'rendering.png')
            bpy.ops.render.render(write_still=True)
            (cache/'rendering.png').replace(dest)
            print('Baked',index,round(perf_counter()-start,3),'s',flush=True)
        return
    pose(obj,v,args.pull,args.yaw)
    pose(air,centres,args.pull,args.yaw)
    s.render.filepath=str(WORK/(args.name+'.png'))
    bpy.ops.render.render(write_still=True)
    print('Rendered',args.name,'in',round(perf_counter()-start,2),'s')

if __name__=='__main__':main()
