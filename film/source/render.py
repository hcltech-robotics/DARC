"""Local Cairo render and preview workflow for DARC I. See README.md."""
import os
for var in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMEXPR_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[var]='1'
import argparse
import json
from fractions import Fraction
from shutil import which
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
OUT=ROOT/'.build'
SUFFIX=''
MEDIA=OUT/'media'
QA=OUT/'qa'
QA.mkdir(parents=True,exist_ok=True)
(MEDIA/'Tex').mkdir(parents=True,exist_ok=True)
(MEDIA/'texts').mkdir(parents=True,exist_ok=True)
from manim import config, tempconfig, logger, Camera, CairoRenderer, SceneFileWriter
logger.setLevel('WARNING')
import film
from ink import PAPER, U, G
from manimpango import list_fonts
config.media_dir=str(MEDIA)

class QualityWriter(SceneFileWriter):
    """Use Manim's video writer with a lower CRF for the fine axes and TeX glyphs."""
    def open_partial_movie_stream(self,file_path=None):
        super().open_partial_movie_stream(file_path=file_path)
        self.video_stream.codec_context.thread_count=2
        options=dict(self.video_stream.options)
        options.update(crf='17',preset='medium',threads='2')
        self.video_stream.options=options

def settings(width,rate):
    return dict(pixel_width=width,pixel_height=width*9//16,frame_rate=rate,
                renderer='cairo',background_color=PAPER,disable_caching=True,
                write_to_movie=True,format='mp4',media_dir=str(MEDIA),progress_bar='none',
                verbosity='WARNING',preview=False)

def stills(specs,width):
    with tempconfig(settings(width,30)):
        cam=Camera()
        for spec in specs:
            index,t=spec.split('@')
            plate=film.frame(int(index)-1,float(t))
            name=f's{index}_{t}'
            for label,m in plate.labels:
                a,c=m.get_corner([-1,1,0]),m.get_corner([1,-1,0])
                if a[0] < -7 or c[0]>7 or a[1]>3.925 or c[1]<-3.925:
                    raise ValueError(f'{name} edge clipping risk for {label!r}.')
            cam.reset()
            cam.capture_mobjects(plate.objects)
            cam.get_image().convert('RGB').save(QA/(name+'.png'))
            print(name,flush=True)

def clip(index,width,rate):
    name,topic,seconds,_=film.SECTIONS[index]
    target=OUT/f'video-{width}-{rate}{SUFFIX}'
    target.mkdir(exist_ok=True)
    opts=settings(width,rate)
    opts.update(video_dir=str(target),output_file=name)
    with tempconfig(opts):
        scene=getattr(film,name)(renderer=CairoRenderer(file_writer_class=QualityWriter))
        scene.render()
        path=Path(scene.renderer.file_writer.movie_file_path)
        print(path,path.stat().st_size,flush=True)
        assert path==target/(name+'.mp4'), path

def check(path,width,rate,seconds):
    probe=subprocess.check_output([
        'ffprobe','-v','error','-show_streams','-show_chapters','-of','json',str(path)])
    data=json.loads(probe)
    videos=[v for v in data['streams'] if v['codec_type']=='video']
    if len(videos)!=1 or any(v['codec_type']=='audio' for v in data['streams']):
        raise RuntimeError(f'{path} must have exactly one picture track and no audio')
    v=videos[0]
    expected=(width,width*9//16,rate,seconds*rate,'h264','yuv420p')
    got=(v['width'],v['height'],Fraction(v['avg_frame_rate']),int(v['nb_frames']),
         v['codec_name'],v['pix_fmt'])
    if got!=expected or abs(float(v['duration'])-seconds) > 1.e-4:
        raise ValueError(f'{path} has {got} at {v["duration"]} s, expected {expected} at {seconds} s')
    return data['chapters']

def join(width,rate):
    """Stream-copy the seven Manim clips into a silent MP4 with seekable chapters."""
    folder=OUT/f'video-{width}-{rate}{SUFFIX}'
    title='DARC I · On the correspondence between mechanical deformation and specular light transport'
    meta=[';FFMETADATA1','title='+title,
          'artist=Chris von Csefalvay',
          'copyright=© 2026 Chris von Csefalvay. MIT licence. HCLTech marks excluded.',
          'comment=Deformation–Appearance Reciprocity and Consistency. Equivariance, orbit membership and stabilisers. Synthetic observations.']
    entries=['ffconcat version 1.0']
    duration=0
    for name,topic,seconds,_ in film.SECTIONS:
        check(folder/(name+'.mp4'),width,rate,seconds)
        entries+=['file '+name+'.mp4',f'duration {seconds}']
        meta+=['[CHAPTER]','TIMEBASE=1/1000',f'START={duration*1000}',
               f'END={(duration+seconds)*1000}',f'title={topic}']
        duration+=seconds
    (folder/'chapters.txt').write_text('\n'.join(meta)+'\n',encoding='utf-8')
    (folder/'film.ffconcat').write_text('\n'.join(entries)+'\n',encoding='utf-8')
    variant='' if (width,rate)==(1920,30) else f'-{width}-{rate}'
    dest=ROOT/f'DARC-I-film{SUFFIX}{variant}.mp4'
    working=folder/'joined.mp4'
    subprocess.run(['ffmpeg','-hide_banner','-loglevel','error','-nostdin','-y',
                    '-f','concat','-safe','1','-i','film.ffconcat',
                    '-f','ffmetadata','-i','chapters.txt','-map','0:v:0','-map_metadata','1',
                    '-map_chapters','1','-c:v','copy','-an','-movflags','+faststart',str(working)],
                   cwd=folder,check=True)
    chapters=check(working,width,rate,duration)
    if len(chapters)!=len(film.SECTIONS):raise RuntimeError('Missing chapter marks')
    for i,(_,topic,seconds,_) in enumerate(film.SECTIONS):
        ch=chapters[i]
        if ch['tags']['title']!=topic or abs(float(ch['end_time'])-float(ch['start_time'])-seconds)>1.e-4:
            raise RuntimeError(f'Invalid chapter {topic}')
    working.replace(dest)
    print(f'{dest}  {duration}s  {duration*rate} frames  {dest.stat().st_size} bytes')

def main():
    global SUFFIX
    ap=argparse.ArgumentParser(description='Render DARC I. With no arguments, render all scenes and join them.')
    group=ap.add_mutually_exclusive_group()
    group.add_argument('--stills',nargs='+',help='Sample 1-based chapter and local time e.g. 2@13.5')
    group.add_argument('--shot',type=int,choices=range(1,len(film.SECTIONS)+1))
    group.add_argument('--join',action='store_true',help='Join existing clips for this width and frame rate')
    ap.add_argument('--width',type=int,default=1920)
    ap.add_argument('--fps',type=int,default=30)
    ap.add_argument('--short',action='store_true',help='Render a separate 138-second cut, including all seven chapters')
    args=ap.parse_args()
    film.set_cut(args.short)
    SUFFIX='-short' if args.short else ''
    if args.width<320 or args.width%32 or args.fps<1:
        ap.error('Choose a multiple of 32 pixels at least 320 wide and a positive integer fps.')
    dependencies=['ffmpeg','ffprobe']
    if not args.join:
        dependencies+=['latex','dvisvgm']
        missing={G}-set(list_fonts())
        if missing:ap.error('Pango fonts required: '+', '.join(sorted(missing)))
    for tool in dependencies:
        if not which(tool):ap.error(f'{tool} must be on PATH')
    if args.stills:
        stills(args.stills,args.width)
    elif args.shot:
        clip(args.shot-1,args.width,args.fps)
    else:
        if not args.join:
            import mechanics
            mechanics.self_test()
            for i in range(len(film.SECTIONS)):
                # A clean Manim process per scene keeps the outline cache bounded.
                subprocess.run([sys.executable,'-B',str(ROOT/'render.py'),'--shot',str(i+1),
                                '--width',str(args.width),'--fps',str(args.fps)]+(['--short'] if args.short else []),check=True)
        join(args.width,args.fps)

if __name__=='__main__':main()
