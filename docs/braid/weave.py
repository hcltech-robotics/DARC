"""Path-traced macro of a braided climbing rope. Run with Blender 4.3 in background mode."""

import math
import sys
from math import pi
from pathlib import Path

import bpy
import numpy as np
from mathutils import Vector

sys.path.insert(0, str(Path(__file__).resolve().parent))
from curve import controls

base = Path.cwd()
args = sys.argv[sys.argv.index("--") + 1 :]
width = int(args[0])
samples = int(args[1])
states = args[2]
tag = args[3]
detail = int(args[4]) if len(args) > 4 else 2
bpy.ops.wm.read_factory_settings(use_empty=True)
sce = bpy.context.scene
sce.render.engine = "CYCLES"
cy = sce.cycles
cy.device = "CPU"
cy.samples = samples
cy.max_bounces = 3
cy.diffuse_bounces = 1
cy.glossy_bounces = 1
cy.transparent_max_bounces = 1
cy.use_denoising = False
cy.use_adaptive_sampling = False
cy.sample_clamp_indirect = 3
cy.blur_glossy = 0.8
cy.seed = 31
ren = sce.render
ren.hair_type = "STRIP"
ren.hair_subdiv = 0
ren.resolution_x = width
ren.resolution_y = round(width / 1.88)
ren.resolution_percentage = 100
ren.image_settings.file_format = "PNG"
ren.image_settings.color_mode = "RGB"
ren.image_settings.compression = 20
ren.use_persistent_data = True
sce.view_settings.view_transform = "Standard"
sce.world = bpy.data.worlds.new("White soft tent")
sce.world.use_nodes = True
bg = sce.world.node_tree.nodes.get("Background")
bg.inputs[0].default_value = (0.91, 0.947, 1, 1)
bg.inputs[1].default_value = 0.38


def new(name, data):
    o = bpy.data.objects.new(name, data)
    sce.collection.objects.link(o)
    return o


def principled(name, rgb, rough, shine=0.2, sheen=0.0, metal=0):
    m = bpy.data.materials.new(name)
    m.use_nodes = True
    bs = m.node_tree.nodes.get("Principled BSDF")
    for k, v in {
        "Base Color": (*rgb, 1),
        "Roughness": rough,
        "Specular IOR Level": shine,
        "Sheen Weight": sheen,
        "Sheen Roughness": 0.5,
        "Metallic": metal,
    }.items():
        bs.inputs[k].default_value = v
    return m


def lamp(name, p, dim, power, color):
    data = bpy.data.lights.new(name, "AREA")
    data.shape = "RECTANGLE"
    data.size, data.size_y = dim
    data.energy = power
    data.color = color
    o = new(name, data)
    o.location = p
    o.rotation_euler = (
        (Vector((0, 0, 0)) - o.location).to_track_quat("-Z", "Y").to_euler()
    )


lamp("Softbox", (-3.5, 3.6, 6.7), (7.7, 3.6), 1010, (1, 0.982, 0.972))
lamp("Edge", (5, 2.2, 3), (1.2, 7), 417, (0.92, 0.965, 1))
lamp("Fill", (-0.8, -5, 4.5), (7, 4), 228, (1, 0.99, 0.97))
bpy.ops.mesh.primitive_plane_add(size=200, location=(0, 0, -1.89))
floor = principled("Studio sweep", (0.99, 0.99, 0.99), 0.96, 0.08)
bpy.context.object.data.materials.append(floor)
floor.node_tree.nodes.get("Principled BSDF").inputs["Emission Color"].default_value = (
    1,
    1,
    1,
    1,
)
floor.node_tree.nodes.get("Principled BSDF").inputs[
    "Emission Strength"
].default_value = 0.105
floor.cycles.emission_sampling = "NONE"
cam = new("Macro", bpy.data.cameras.new("Macro"))
cam.data.type = "ORTHO"
cam.data.ortho_scale = 12.2
cam.location = (0, 0.35, 16)
sce.camera = cam


def unit(v):
    return v / np.linalg.norm(v, axis=-1, keepdims=True)


def frames():
    """Resample the cubic centreline and parallel transport a normal along it."""
    points = []
    for k in range(0, len(controls) - 1, 3):
        a, b, c, d = np.array(controls[k : k + 4])
        t = np.linspace(0, 1, math.ceil(np.linalg.norm(d - a) * 48), endpoint=False)[
            :, None
        ]
        u = 1 - t
        points.append(u**3 * a + 3 * u * t * (u * b + t * c) + t**3 * d)
    pts = np.concatenate(points)
    arc = np.r_[0, np.cumsum(np.linalg.norm(np.diff(pts, axis=0), axis=1))]
    s = np.linspace(0, arc[-1], round(arc[-1] * [26, 48, 63][detail]))
    p = np.stack([np.interp(s, arc, q) for q in pts.T], axis=1)
    v = unit(np.gradient(p, axis=0))
    A = []
    n = np.array([0, 1.0, 0])
    for a in v:
        n = unit(n - a * np.dot(n, a))
        A.append(n)
    keep = np.abs(p[:, 0]) < 7.2
    return p[keep], np.array(A)[keep], np.cross(v, np.array(A))[keep], s[keep]


p, n, b, s = frames()
N = len(s)
print("segments", N, flush=True)
rng = np.random.default_rng(571)


def curves(name, lines, radii, mat):
    """Batch curves into one Cycles hair object per material per carrier."""
    d = bpy.data.hair_curves.new(name)
    o = new(name, d)
    d.materials.append(mat)
    pts = np.asarray(lines, dtype="f")
    count, steps = pts.shape[:2]
    d.add_curves([steps] * count)
    d.attributes["position"].data.foreach_set("vector", pts.ravel())
    d.attributes.new("radius", "FLOAT", "POINT").data.foreach_set(
        "value", np.broadcast_to(radii, (count, steps)).astype("f").ravel()
    )
    d.update_tag()
    return o


def tube():
    ang = np.linspace(0, 2 * pi, 48, endpoint=False)[:, None, None]
    pts = p + 0.715 * (np.cos(ang) * n + np.sin(ang) * b)
    faces = [
        (i * N + j, ((i + 1) % 48) * N + j, ((i + 1) % 48) * N + j + 1, i * N + j + 1)
        for i in range(48)
        for j in range(N - 1)
    ]
    d = bpy.data.meshes.new("Kern")
    d.from_pydata(pts.reshape(-1, 3).tolist(), [], faces)
    d.update()
    new("Kern", d)
    d.materials.append(principled("Inner yarns", (0.004, 0.012, 0.035), 0.9))


tube()
colors = [
    (0.002, 0.024, 0.12),
    (0.0028, 0.042, 0.216),
    (0.004, 0.052, 0.287),
    (0.018, 0.12, 0.52),
    (0.022, 0.15, 0.58),
]
blue = [principled("Cobalt nylon", x, 0.57, 0.17, 0.039) for x in colors]
orange = principled("Bright polyester", (1, 0.098, 0.003), 0.27, 0.64, 0.054, 0.25)
glint = principled("Tracer highlights", (1, 0.421, 0.09), 0.22, 0.95, 0.08, 0.5)


def wavy(rate):
    return np.sin(s * rate + rng.uniform(0, 6.28))


tracers = []
# Twelve opposing pairs of carriers weave two over, two under.
# The main strands and their individual loose fibres share a transported frame.
for sign in [1, -1]:
    for j in range(12):
        can_be_tracer = sign == 1 and (j == 0 or j == 6)

        phase = s * 1.82 * sign
        main = []
        rr = []
        fine = []
        ff = []
        for strand in range(7):
            offset = (strand + 0.5) / 7 - 0.5
            u = offset + 0.006 * wavy(11) + 0.007 * wavy(23) + 0.011 * wavy(5.2)
            a = (phase + j + u) * (2 * pi / 12)
            rad = np.cos(a)[:, None] * n + np.sin(a)[:, None] * b
            # A rounded cross-section meets its neighbours at the edges of a carrier.
            seam = u * (1 + (2 * u) ** 8)
            wave = sign * np.sin((2 * phase + 2 * j + seam + 0.5) * pi / 2)
            r = (
                0.754
                + 0.05 * wave
                + 0.033 * (1 - (u * 2) ** 2)
                + 0.0031 * wavy(17)
                + 0.0027 * wavy(11)
                + 0.0022 * wavy(5.1)
            )
            loc = p + rad * r[:, None]
            along = unit(np.gradient(loc, axis=0))
            side = unit(np.cross(along, rad))
            up = unit(np.cross(side, along))
            helix = (
                s * (17.7 + rng.uniform(-2, 2)) * (1 if strand % 2 else -1)
                + 0.28 * wavy(4.1)
                + rng.uniform(0, 6.28)
            )
            # Alternate handedness in the seven three-ply yarns.
            count = 3
            for fibre in range(count):
                phi = helix + 2 * pi * fibre / count + 0.048 * wavy(31)
                q = (
                    loc
                    + (0.0139 * np.cos(phi))[:, None] * side
                    + (0.0128 * np.sin(phi))[:, None] * up
                )
                main.append(q)
                rr.append(0.0141 * (1 + 0.027 * wavy(34)))
            for f in range([1, 5, 8][detail]):
                phi = (
                    helix * 0.76
                    + f * 2 * pi / [1, 5, 8][detail]
                    + 0.2 * wavy(13)
                    + 0.09 * wavy(36)
                )
                radius = (
                    0.026 + 0.0016 * wavy(31) + 0.0014 * wavy(52) + 0.0005 * wavy(9)
                )
                # A sparse filament occasionally strays above the sheath.
                if f == 0:
                    radius += 0.051 * abs(wavy(2.92)) ** 20
                fine.append(
                    loc
                    + (radius * np.cos(phi))[:, None] * side
                    + (1.025 * radius * np.sin(phi))[:, None] * up
                )
                ff.append(0.00138 * (1 + 0.165 * wavy(45)))

        material = blue[j % 2 + (1 if sign > 0 else 0)]
        filament_material = blue[3 + j % 2]
        yarn = curves(f"Yarn {sign}/{j}", main, rr, material)
        filaments = curves(f"Filaments {sign}/{j}", fine, ff, filament_material)
        if can_be_tracer:
            tracers.append((yarn, j, material, orange))
            tracers.append((filaments, j, filament_material, glint))

# Send both albedo components to Open Image Denoise so the fine weave survives.
sce.use_nodes = True
tree = sce.node_tree
sce.view_layers[0].use_pass_diffuse_color = True
sce.view_layers[0].use_pass_glossy_color = True
comp = tree.nodes.get("Render Layers")
out = tree.nodes.new("CompositorNodeOutputFile")
out.base_path = str(base)
m = tree.nodes.new("CompositorNodeMixRGB")
m.blend_type = "ADD"
m.inputs[0].default_value = 1
tree.links.new(comp.outputs["DiffCol"], m.inputs[1])
tree.links.new(comp.outputs["GlossCol"], m.inputs[2])
tree.links.new(m.outputs[0], out.inputs[0])
print("Scene ready", flush=True)
# Keep the camera, geometry, random seed, lights and all other materials fixed.
# The one all-blue frame is shared by both unmarked hypotheses.
for state in states:
    for o, j, mat, bright in tracers:
        o.data.materials[0] = bright if state == str(j) else mat
    out.file_slots[0].path = f"{tag}-{state}-a"
    ren.filepath = str(base / f"{tag}-{state}.png")
    bpy.ops.render.render(write_still=True)
