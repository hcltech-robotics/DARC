# Proof strategy

> When is the transformation of a body’s specular light field equivariant with respect to its mechanical deformation?

Equivariance here would mean that changing a body and measuring it gives the same result as updating its earlier optical description by the corresponding transformation. The distinction between the material and the reflected light is essential. A painted mark on a cable moves with the material. Under fixed local side illumination, a highlight on a straight, uniform section can stay put as the cable slides through it. Transporting a stored spherical harmonic expansion with the cable assumes a particular relation between the light field and the material.

The forward question concerns economy. In the course of the NeDO and NeRO work, we wanted a physical optimiser that could transfer across objects without reconstructing a mesh for the optical calculation. Where the transformation law is known, one mechanical solution might also update the relevant optical parameters. Visibility, illumination and evaluation of the outgoing field can still require work. The present proofs provide no timing comparison.

The inverse question concerns confounding. A moving reflection might help us judge how much the cable has curled. Humans and learned visual systems may use such a shortcut quite often. That is a hypothesis. As with a visual illusion, a useful cue can support the wrong geometric inference. A change in lighting, or an intrinsic change of reflectance with temperature, stress or chemistry, can alter the evidence. The optical law proved here covers a specified geometric transformation of a slope distribution. It supplies no constitutive law for those other effects.

## Order of the argument

> Is it the right kind of problem? Do you have the right kind of evidence? Do you have the right kind of tool to draw a conclusion from it?

**I · Consistency.** We first need a model in which the proposed correspondence has a meaning. The spatial covariance transforms by congruence. Microscopic slopes transform by the inverse transpose and a relief factor. Taking slope *precision* and correcting for relief puts the two forms under the same action. Three determinant equalities then decide whether the observed pair belongs to the required orbit. The third equality compares the forms to one another. Two correct marginal area changes can still describe incompatible axes. A failure excludes this joint explanation without diagnosing the cause. A pass establishes existence.

**II · Identifiability.** Once an explanation exists we can ask what else fits. All alternatives are obtained by composing a solution with a symmetry of the reference evidence. Another measurement helps precisely to the extent that it removes a remaining symmetry. This is the role of the stabiliser intersection. A second quadratic form may leave a half-turn, and a proportional one may leave a continuum. A directed vector obtained from a nonzero tangent–normal covariance can remove both. Its sign depends on the registered order of the tilted views. Repeating a sign-blind measurement cannot do the same job. This is a statement about distinguishability in an exact model.

**III · Trust in a proposed update.** Alice wants a deformation and its optical consequences. Bob offers an optimiser. Alice can check whether Bob’s actual trial generates the claimed response, preserves clearance and regularity along the path, and reduces the specified energy sufficiently. If Bob supplies only evidence for a family of motions, Alice can instead ask whether every member meets the energy budget. This second question needs the range of the objective on the set of explanations. It can have a definite answer even when the motion does not.

**IV · Choosing the next view.** If compatible motions give opposing answers, which further observation would separate them? Hold the state fixed. For the exact registered model, two additional viewing lines suffice whenever the available cameras can settle the question. The reason is that the front footprint and two more projections on distinct planes determine the spatial covariance. With a known reference and a nonzero mixed column, Part II turns that covariance into the signed tangent map. Yet even when a whole circle of turns fits the front evidence, the energy can depend on just the square of one measured component. In the [worked example](PART-IV.md), one side view determines that component. No single view always recovers the turn.

With error the requirement changes. For each pair of candidates giving different answers, at least one view must give disjoint sets of possible readings. For an infinite set of settings, even this condition need not give a procedure that stops after finitely many observations in every case.

## Dependencies of the proofs

![Two routes from calibrated optical data and independent mechanics to a uniform decision or a check of one supplied state.](figures/dependencies.svg)

The arrows show selected mathematical dependencies in Parts I–III. The [compiled theorem graph](formal/data/theorem-dependencies.jsonl) records the intervening public results. The [editable drawing](figures/dependencies.typ) and [print version](figures/dependencies.pdf) accompany the graph.

The order matters for inference. Uniqueness on an empty set would be vacuous. A decision based on one arbitrarily chosen solution need not hold for another. Yet the logical order of the questions is different from the order in which one has to prove every lemma.

- The [mechanical construction](formal/DARC/Mechanics.lean) and [clearance and error arguments](formal/DARCIII/Path.lean) need no optical inverse. They supply a shell objective and the conditions under which sufficiently short steps preserve the tested constraints and allow a decrease.
- For an uncertain state, [Part I’s sharp interval](formal/DARCOptics/Fibre.lean) and its [congruence criterion](formal/DARCOptics/Compatibility.lean) give a range in specified target axes. [Part II’s complete optical fibre](formal/DARCII/Fibre.lean) determines whether that range survives or collapses. [Part III](formal/DARCIII/Assembly.lean) then computes the exact aggregate range over independent patch explanations.
- For a supplied state, [the response test](formal/DARCIII/Response.lean) uses the forward measurement equations and the Part II inverse. [The candidate test](formal/DARCIII/Filter.lean) combines that result with the true shell energy and the proposed physical path. It needs neither a unique optical inverse nor the worst-case energy estimate.

The [projection proof](formal/DARCIVContinuum/Projection.lean) is geometric. It needs neither a membrane law nor an optimiser. The [exact view bound](formal/DARCIVContinuum/Exact.lean) combines it with the signed decoder. The [protocol](formal/DARCIVContinuum/Protocol.lean) states when an adaptive strategy can succeed for a given task. The [energy example](formal/DARCIVContinuum/Optima.lean) specialises that task to the membrane law. The [bounded-error analysis](formal/DARCIVContinuum/Noise.lean) requires additional continuity and compactness assumptions for its finite-cover result.

Both mechanical routes require a mechanical reference. Optical agreement alone supplies no quadrature weight, stiffness, contact geometry or derivative of the full objective. With the reference entirely free, **every nonnegative membrane energy remains possible even for one fixed, known relative motion**. This is why the conclusion of the third part is a conditional test of a proposed solution.
