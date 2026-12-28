"""Pack the Franka Emika Panda visual OBJ meshes for the DARC web viewer.

Source: https://github.com/google-deepmind/mujoco_menagerie/tree/0b8773ab17a2472e819ac366cd9f73d4df352435/franka_emika_panda
Derived from frankaemika/franka_ros. Retain the model's Apache-2.0 LICENSE.
Changes: weld positions, reduce triangles, split creases, rebuild normals,
quantize and compress. Local frames and MJCF material assignments are unchanged.

python3 -m pip install numpy==2.3.5 fast-simplification==0.2.0
python3 pack_panda.py path/to/franka_emika_panda panda.bin
"""

import argparse
import struct
import xml.etree.ElementTree as ET
import zlib
from pathlib import Path

import fast_simplification
import numpy as np

GROUPS = [f"link{i}" for i in range(8)] + ["hand", "left_finger", "right_finger"]
MATERIALS = ["white", "off_white", "black", "green", "light_blue"]
VERTEX = np.dtype([("p", "<i2", 3), ("n", "i1", 3), ("m", "u1")])

# Reserve more triangles for the large curved housings and the gripper.
BUDGET = {
    "link0_8": 1120,
    "link1": 1640,
    "link2": 1640,
    "link3_0": 1405,
    "link3_3": 400,
    "link4_1": 1405,
    "link4_2": 400,
    "link5_0": 510,
    "link5_2": 1700,
    "link6_0": 350,
    "link6_14": 300,
    "link6_16": 1500,
    "link7_0": 500,
    "link7_7": 405,
    "hand_3": 1180,
    "hand_4": 270,
    "finger_0": 295,
    "finger_1": 195,
}


def read_obj(path):
    # The Menagerie export uses triangular faces with positive v//vn indices.
    points, normals, faces = [], [], []
    with path.open() as obj:
        for line in obj:
            if line.startswith("v "):
                points.append(line[2:])
            elif line.startswith("vn "):
                normals.append(line[3:])
            elif line.startswith("f "):
                faces.append(line[2:].replace("//", " "))
    xyz = np.fromstring("".join(points), sep=" ").reshape(-1, 3) * 1000
    vn = np.fromstring("".join(normals), sep=" ").reshape(-1, 3)
    index = np.fromstring("".join(faces), sep=" ", dtype=np.int32).reshape(-1, 3, 2) - 1
    xyz, weld = np.unique(xyz, axis=0, return_inverse=True)
    tri = weld[index[:, :, 0]].astype(np.int32)
    a, b, c = xyz[tri].transpose(1, 0, 2)
    src = vn[index[:, :, 1]].mean(axis=1)
    reverse = (np.cross(b - a, c - a) * src).sum(axis=1) < 0
    tri[reverse] = tri[reverse, ::-1]
    return xyz, tri


def smooth(xyz, tri):
    """Join face corners only across shared edges smoother than 40 degrees."""
    p = xyz[tri].astype(float)
    u, v = np.roll(p, -1, axis=1) - p, np.roll(p, 1, axis=1) - p
    cross = np.cross(u, v)
    area = np.linalg.norm(cross, axis=2)
    valid = area[:, 0] > 0
    tri = tri[valid]
    normal = cross[valid, 0] / area[valid, :1]
    angle = np.arctan2(area[valid], (u[valid] * v[valid]).sum(axis=2))
    parent = list(range(tri.size))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    limit = np.cos(np.deg2rad(40))
    edges = {}
    for i, face in enumerate(tri.tolist()):
        for j, a in enumerate(face):
            k = (j + 1) % 3
            b = face[k]
            start, end = i * 3 + j, i * 3 + k
            if (b, a) in edges:
                s, t = edges.pop((b, a))
                if normal[i] @ normal[s // 3] > limit:
                    parent[root(start)] = root(t)
                    parent[root(end)] = root(s)
            else:
                edges[a, b] = (start, end)

    corners, ids = np.unique([root(i) for i in range(tri.size)], return_inverse=True)
    normals = np.zeros((len(corners), 3))
    np.add.at(normals, ids, (normal[:, None] * angle[:, :, None]).reshape(-1, 3))
    normals /= np.linalg.norm(normals, axis=1, keepdims=True)
    return xyz[tri.ravel()[corners]], normals, ids.reshape(-1, 3)


def pack_mesh(path, material):
    xyz, tri = read_obj(path)
    target = BUDGET.get(path.stem, 70)
    if len(tri) > target:
        # Preserve borders so adjoining material sections keep matching edges.
        xyz, tri = fast_simplification.simplify(
            xyz, tri, target_count=target, agg=5, preserve_border=True
        )
    xyz, normals, faces = smooth(np.rint(xyz * 50), tri)
    assert len(faces) and np.all(np.abs(xyz) < 32768)
    assert np.isfinite(normals).all()
    vertices = np.empty(len(xyz), dtype=VERTEX)
    vertices["p"] = xyz
    vertices["n"] = np.rint(normals * 127)
    vertices["m"] = MATERIALS.index(material)
    return vertices, faces


def pack(source, destination):
    model = ET.parse(source / "panda.xml")
    assets = source / model.find("compiler").get("meshdir")
    output = bytearray()
    counts = np.zeros(2, dtype=int)
    for name in GROUPS:
        body = model.find(f".//body[@name='{name}']")
        verts, faces = [], []
        offset = 0
        for geom in body.findall("geom[@class='visual']"):
            v, f = pack_mesh(assets / (geom.get("mesh") + ".obj"), geom.get("material"))
            verts.append(v)
            faces.append(f + offset)
            offset += len(v)
        verts, faces = np.concatenate(verts), np.concatenate(faces)
        assert len(verts) <= 65536
        print(f"{name:14s} {len(verts):5d} vertices  {len(faces):5d} triangles")
        counts += len(verts), len(faces)
        output.extend(struct.pack("<II", len(verts), len(faces)))
        output.extend(verts.tobytes())
        output.extend(faces.astype("<u2").tobytes())
    data = zlib.compress(output, 9)
    destination.write_bytes(data)
    print(f"Total: {counts[0]} vertices, {counts[1]} triangles, {len(data)} bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    pack(args.source, args.destination)
