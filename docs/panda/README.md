# Franka Panda feed fixture

The two seven-axis arms share one set of meshes. Each arm has a base, seven links, a hand and two moving fingers. The [source model](https://github.com/google-deepmind/mujoco_menagerie/tree/0b8773ab17a2472e819ac366cd9f73d4df352435/franka_emika_panda) comes from the MuJoCo Menagerie at commit `0b8773ab17a2472e819ac366cd9f73d4df352435`, derived from Franka’s ROS description. See the [Apache 2.0 licence](../assets/panda-LICENSE.txt). The packer simplifies the visual surfaces, splits normal discontinuities and quantises positions in the original link frames.

The bases stand at (±775, 215, −360) mm. Each hand pinches a 12 mm tab fixed to an edge clamp. The pad centre is 103.4 mm from the wrist flange along the hand axis. Its target is 10 mm out along the sheet tangent and 28 mm above the edge along the surface normal. The two flanges move apart for an arch and together for a trough. The dimension line reads the distance between them from the link transforms.

The side masks hide the arms during the first bend. As the masks withdraw, the arms flatten the sheet and repeat the bend in full view. The two trials share a single path from trough through flat to arch. The wrists start 860 mm apart on the flat sheet and finish 953.1 mm apart in the arch or 558.2 mm apart in the trough.

The ends of the bend path are the starting poses of the two feeds. Both arms move the sheet 196 mm to the entrance of the slit. The trough stops at first contact. The arch continues another 175 mm, for a total feed of 371 mm.

The solver fits the right hand to each target and reflects the joint angles for the other arm. It checks joint limits, hand orientation and pad positions on both arms at 401 points along each of the three paths. The browser interpolates joint angles and computes the link frames for each displayed pose. The paths illustrate the geometry without modelling contact forces.

## Regenerate the assets

From this directory, with a local copy of the pinned model including its mesh files, run the following in a separate Python environment.

```sh
python3 -m pip install numpy==2.3.5 fast-simplification==0.2.0 scipy==1.17.0
python3 pack_panda.py /path/to/franka_emika_panda ../assets/panda.bin
python3 solve.py path.json
```

The page build uses the checked-in mesh buffer and joint samples directly.
