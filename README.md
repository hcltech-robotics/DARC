# DARC

**Deformation–Appearance Reciprocity and Consistency**

[Chris von Csefalvay](https://chrisvoncsefalvay.com/) · HCLTech · [Project page](https://hcltech-robotics.github.io/DARC/) · [MIT licence](LICENSE) · [Citation](CITATION.cff)

When is the transformation of a body’s specular light field equivariant with respect to its mechanical deformation? Our ordinary experience dictates that physical change results in optical change. Yet this does not always have to be the case.

DARC is a broad research programme that originally arose as part of our work to close what is known as the sim-to-real gap. Humans and models alike rely on specularity and its well known connection to deformation to make inferences about the forces acting in and on the body.

A simulator can predict how a patch’s calibrated reflection changes from its deformation and the change in its microscopic relief. In reverse, several deformations may account for the same readings. **We can sometimes check a mechanical requirement without reconstructing which deformation occurred.**

A circular patch that doubles in width illustrates the distinction. Any turn before the stretch gives the same outline. The challenge is to find the turns that also explain the measured reflection and, when available, the signed depth information.

This repository contains the Lean proofs for all three parts of DARC, worked numerical examples and the scripts you can use to check the proofs and reproduce the examples.

## Proofs and reproduction

The [proof strategy](STRATEGY.md) connects the [Part I guide](formal/README.md), the [Part II reconstruction](THEOREMS.md) and the [Part III optimisation results](PART-III.md). The full development has one [Lake project](formal/lakefile.toml) with Lean and mathlib 4.24.0. From the combined source archive, with Bash, GNU Coreutils, Git, Python 3.10 or later, Lean and Lake available, run

```sh
bash verify.sh --fetch
```

With the pinned dependencies already available, use `bash verify.sh`. The [verification record](VERIFICATION.md) covers the three theorem indexes, the numerical examples, the axiom audit and the kernel replay. The script inside `formal/` is the original Part I verifier.

For all three parts use `import DARCIII`. The smaller entry points are `DARC`, `DARCOptics` and `DARCII`.

© 2026 Chris von Csefalvay. The MIT licence grants no rights to HCLTech marks.
