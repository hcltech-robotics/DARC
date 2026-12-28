"""Compute seven-axis Panda poses for the two copper feed trials (mm, rad).

Joint frames and limits follow the Apache-2.0 MuJoCo Menagerie Panda
description pinned in README.md. The 107 mm flange offset and the hand's
fixed eighth rotation are applied after the seven revolute joints.
"""

import json
import sys

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.optimize import least_squares

limits = np.array(
    [
        [-2.8973, 2.8973],
        [-1.7628, 1.7628],
        [-2.8973, 2.8973],
        [-3.0718, -0.0698],
        [-2.8973, 2.8973],
        [-0.0175, 3.7525],
        [-2.8973, 2.8973],
    ]
)
# Link translations and quarter turns about the incoming x axis.
links = [
    (0, 0, 333, 0),
    (0, 0, 0, -1),
    (0, -316, 0, 1),
    (82.5, 0, 0, 1),
    (-82.5, 384, 0, -1),
    (0, 0, 0, 1),
    (88, 0, 0, 1),
    (0, 0, 107, 0),
]


def fk(base, q, side=1):
    mat = np.array(
        [
            [-side, 0, 0, side * base[0]],
            [0, -side, 0, base[1]],
            [0, 0, 1.0, base[2]],
            [0, 0, 0, 1.0],
        ]
    )
    frames = [mat]
    for (x, y, z, turn), angle in zip(links, [*q, -np.pi / 4]):
        c, s = np.cos(angle), np.sin(angle)
        k = 1 - abs(turn)
        mat = mat @ np.array(
            [
                [c, -s, 0, x],
                [k * s, k * c, -turn, y],
                [turn * s, turn * c, k, z],
                [0.0, 0.0, 0.0, 1.0],
            ]
        )
        frames.append(mat)
    return frames


def target(sign, feed, scale=3.5):
    theta = 0.85 * sign
    s, c = np.sin(theta), np.cos(theta)
    n = np.array([s, 0, c])
    t = np.array([c, 0, -s])
    edge = np.array([120 * scale * np.sinc(theta / np.pi), -60 * scale + feed, 0])
    y = np.array([0, 1, 0])
    return np.column_stack((np.cross(y, -n), y, -n, edge + 10 * t + (28 + 103.4) * n))


def solve(base, goal, seed, reg=5):
    def residual(q):
        diff = fk(base, q)[-1][:3, :] - goal
        return np.r_[diff[:, 3], (diff[:, :3] * 120).ravel(), reg * (q - seed)]

    pose = least_squares(residual, seed, bounds=limits.T, max_nfev=80).x
    # Remove residual regularisation error with minimum-norm corrections.
    for _ in range(3):
        jac = np.array(
            [
                (residual(pose + e) - residual(pose - e))[:12] / 2e-6
                for e in 1e-6 * np.eye(7)
            ]
        ).T
        pose -= np.linalg.lstsq(jac, residual(pose)[:12], rcond=1e-6)[0]
    return pose


base = [775, 215, -360]
seeds = {
    1: [1.2, -0.14, -0.21, -2.28, -1.11, 2.33, 2.51],
    -1: [0.4, 0.66, 0.34, -1.06, 0.38, 1.05, 1.61],
}


def path(sign):
    samples = []
    q = np.array(seeds[sign])
    end = 371 if sign == 1 else 196
    grid = np.linspace(0, end, 25 if sign == 1 else 15)
    for feed in grid:
        q = solve(base, target(sign, feed), q)
        samples.append(q)
    spline = CubicSpline(grid, samples)
    errors = []
    for feed in np.linspace(0, end, 401):
        q = spline(feed)
        left = q * [-1, 1, -1, 1, -1, 1, -1]
        left[-1] += np.pi / 2
        for side, joints in ((1, q), (-1, left)):
            assert np.all(limits[:, 0] <= joints) and np.all(joints <= limits[:, 1])
            actual = fk(base, joints, side)[-1][:3]
            # Mirroring the fixture reverses the hand's closing axis.
            goal = np.diag([side, 1, 1]) @ target(sign, feed) @ np.diag([1, side, 1, 1])
            for pad in (-6, 6):
                errors.append(np.linalg.norm((actual - goal) @ [0, pad, 103.4, 1]))
            assert np.linalg.norm(actual[:, :3] - goal[:, :3]) < 0.0002
    print("Max pad error (mm):", max(errors))
    assert max(errors) < 0.05
    return np.hstack((samples, spline(grid, 1) * grid[1])).round(9).tolist()


if __name__ == "__main__":
    data = {"base": base, "links": links, "arch": path(1), "trough": path(-1)}
    with open(sys.argv[1], "w") as out:
        print(json.dumps(data, separators=(",", ":")), file=out)
