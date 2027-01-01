# DARC

**Deformation–Appearance Reciprocity and Consistency**

[Chris von Csefalvay](https://chrisvoncsefalvay.com/), Pranav Doma, Achyuthan Unni Krishnan, Tamás Földi · HCLTech · [Project page](https://hcltech-robotics.github.io/DARC/) · [MIT licence](LICENSE) · [Citation](CITATION.cff)

**TL;DR** We prove that a single observation of a change in specular reflection need not identify the underlying mechanics. Even the complete optical history in our model can leave open whether elastic energy is rising or falling. Given the material law and reference state, we establish when further views can settle a mechanical question and how many are needed. We then show that some mechanical questions can be answered directly in observation space, with **strictly less information** than is required to reconstruct the body’s deformation.

When is the transformation of a body’s specular light field equivariant with respect to its mechanical deformation? Our ordinary experience dictates that physical change results in optical change. Yet this does not always have to be the case.

DARC is a broad research programme that originally arose as part of our work to close what is known as the sim-to-real gap. Humans and models alike rely on specularity and its well known connection to deformation to make inferences about the forces acting in and on the body.

A simulator can predict how a patch’s calibrated reflection changes from its deformation and the change in its microscopic relief. In reverse, several deformations may account for the same readings.

Take a sheet compressed to half its relaxed dimensions in both directions. After an unknown turn, double its width. The sheet retains half its initial stretching energy at zero Poisson ratio and two fifths at a ratio of 1/4. For ratios below −1/2 the pull adds energy. [Try the same pull with different materials](https://hcltech-robotics.github.io/DARC/#poisson) or see the [proof of the energy ratio](formal/DARCIII/PoissonExamples.lean).

What if the possible energies fall on both sides of a limit? We can choose a camera position specifically to test that limit. In one family of sheets, [one side view settles the energy test](formal/DARCIVContinuum/Optima.lean) for every possible turn, while identifying the turn in every case takes two. [Try changing the camera position](https://hcltech-robotics.github.io/DARC/#next-view).

## The four parts

| Part | Question |
| --- | --- |
| [I · Consistency](formal/README.md) | Can the same deformation explain the spatial and specular measurements? |
| [II · Identifiability](THEOREMS.md) | Which motions fit those measurements, and when do they determine a unique motion? |
| [III · Elastic energy and optimisation](PART-III.md) | With a known material law and reference, which mechanical conclusions hold for every explanation? |
| [IV · Camera selection](PART-IV.md) | If the explanations disagree, which further views can settle the question? |

For a fixed registered patch with known reference covariance and a nonzero tangent–normal covariance, the front footprint and [at most two more exact orthographic views](formal/DARCIVContinuum/Scan.lean) retain all the information in the available views. The conclusion depends on the transport and calibration assumptions. With measurement error, even an unlimited choice of views may leave a decision unresolved.

## Proofs and reproduction

The [proof strategy](STRATEGY.md) explains how the four parts fit together. The full development has one [Lake project](formal/lakefile.toml) with Lean and mathlib 4.24.0. From the combined source archive, with Bash, GNU Coreutils, Git, Python 3.10 or later, Lean and Lake available, run

```sh
bash verify.sh --fetch
```

With the pinned dependencies already available, use `bash verify.sh`. The [verification record](VERIFICATION.md) covers the four theorem indexes, the numerical examples, the axiom audit and the kernel replay. The script inside `formal/` is the original Part I verifier.

For all four parts use `import DARCIV`. The earlier entry points `DARC`, `DARCOptics`, `DARCII` and `DARCIII` remain available.

© 2026 Chris von Csefalvay. The MIT licence grants no rights to HCLTech marks.
