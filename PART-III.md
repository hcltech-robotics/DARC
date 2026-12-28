# DARC III · Physical optimisation under optical ambiguity

Bob offers a method that returns a deformation and its predicted optical response. Alice wants to decide whether to accept a step. If Bob supplies the trial state, she can test that particular solution. If she has only the calibrated readings and certain mechanical inputs, she may have to allow for several solutions. These are different mathematical specifications.

All theorem names below are relative to `DARC.Optimisation`. [The statement index](formal/data/optimisation-theorems.jsonl) includes exact Lean types, source ranges and proof text.

## 1. The quantity at issue

Consider a material neighbourhood with regular $3\times2$ tangent gradients $F,H$ at the start and trial states. The poses $p,q$ track the two normals. Write $A=p.\mathrm{inPlane}(F)$ for the **supplied** material-to-start map. The relative tangent motion $M$ satisfies $\det M>0$ and $MA=q.\mathrm{inPlane}(H)$. In particular $(MA)^\top MA=H^\top H$. The distinction between $M$ and $MA$ matters whenever the initial configuration is already strained.

For a positive tangent map $N$, Part I’s unit-stiffness membrane energy is

$$
W(N)=\|N^\top N-I\|_F^2
     =(\operatorname{tr}G-1)^2+1-2\det G,\qquad G=N^\top N.
$$

The quantity sought is $W(MA)$. For fixed $M$, if $A$ is free in $\mathrm{GL}^+(2)$ then $MA$ can be any positive map. For any $e\geq0$ choose $MA=\operatorname{diag}(\sqrt{1+\sqrt e},1)$. Its cost is $e$. [`Evidence.no_reference_iff`](formal/DARCIII/Evidence.lean#L227) proves the entire range under this absence of mechanical calibration.

The full mechanical objective of a state $y$ is the [Part I shell objective](formal/DARCOptics/Certificate.lean),

$$
E(y)=R(y)+\sum_i \mu_i k_i\,W(N_i(y)).
$$

Here $\mu_i\geq0$ is material area, $k_i\geq0$ is stiffness, and $R$ contains inertia, residual stabilisation and bending. These quantities come from mechanics. The optical extinction weight is a separate parameter. The sign of a change in membrane energy alone need not be the sign of the change in $E$.

## 2. A test of one joint output

[`Evidence.checks_iff`](formal/DARCIII/Response.lean) compares an output with all the raw readings from Part II. The candidate gives the local spatial covariances $S,T$, slope covariances $P,Q$, a conserved positive extinction weight, and independent positive bulk and relief stretches $s,h$. The calibrated forward laws are

$$
T=\operatorname{diag}(M,s)\,S\,\operatorname{diag}(M,s)^\top,\qquad
Q=h^2 M^{-\top}P M^{-1}.
$$

The test requires valid absolute samples, both congruences, area and the directed-vector equation for **that** $M$, and equality of the reported response to the decoded one. Lean proves equivalence to the forward equations, including all twelve opacities and seven angular returns per state. The possible optical response is unique on a valid record even if the possible motion is not. This response comprises the seven fields of [`Response`](formal/DARCIII/Response.lean). It does not describe arbitrary incident lighting or outgoing radiance.

For a direction $u$ from $x$, put $y(t)=x+tu$. Alice supplies the constitutive volume ratios $\nu_i$ and the mechanical test parameters. The candidate check requires the following simultaneously.

1. The proposed maps match the actual tangent gradients and tracked frames, and $s_i=\nu_i/\det M_i$. The relief stretch $h_i$ need not equal $s_i$.
2. The claimed response passes the raw check at each patch.
3. $t>0$. Throughout $0\leq a\leq t$ every specified separation is at least its radius and both fitted tangent pairs stay above the positive squared-area floor $\delta$. The path includes its endpoints.
4. With $0<\sigma<1$ and $g<0$, the cost assembled from the reported maps and the true mechanical remainder meets the budget $E(x)+t\sigma g$.

[`Proposal.check_iff`](formal/DARCIII/Filter.lean#L73) proves these requirements **necessary and sufficient** for matching the proposed state, satisfying the forward instrument equations and passing Part I’s physical acceptance test. [`Proposal.transfer`](formal/DARCIII/Filter.lean#L93) identifies the resulting world map with the shell map. [`Proposal.output_iff`](formal/DARCIII/Filter.lean#L134) proves uniqueness conditional on that state, its matched observations and the supplied volume law.

The decrease is strict even if $g$ is merely a prescribed negative target. A claim of Armijo backtracking requires the extra fact $g=\frac{d}{dt}E(y(t))|_{t=0}$. No choice of search direction or network architecture is prescribed. For a finite run whose endpoint objective equals the next initial objective, [`Proposal.run_bound`](formal/DARCIII/Contract.lean#L75) bounds the sum of the required decreases by the net decrease. It does not prove convergence to a minimiser, stationarity or correct recovery of a real body.

## 3. The full cost range from the observations

Let $\mathcal F(d)$ denote all the motions reproducing the Part II record $d$. The reference footprint is $C$, slope precision $K=P^{-1}$ and target footprint $D$. Pull $C$ back into material coordinates as $B=A^{-1}CA^{-\top}$. The reference mixed column is $b$. For **arbitrary** data, [`Evidence.raw_costs_iff`](formal/DARCIII/Evidence.lean#L175) gives

$$
\{W(MA):M\in\mathcal F(d)\} =
\begin{cases}
\varnothing &\text{if the record is invalid or incompatible},\\
[\ell,u] &\text{otherwise}.
\end{cases}
$$

On a valid record, [`Evidence.unique_cost_iff`](formal/DARCIII/Evidence.lean#L212) gives a precise test for a singleton. At least one of the following must hold.

- $b\ne0$. The Part II decoder determines the signed map.
- $K$ is not proportional to $C$. The Part I metric suffices even if $M$ and $-M$ both fit.
- $B$ or $D$ has a repeated eigenvalue. The scalar cost is fixed even in the residual family. The reference test is on $B$, which need not be round when $C$ is.

In the remaining case every positive $N$ satisfying $NBN^\top=D$ gives a raw explanation $M=NA^{-1}$. Put $\Delta(X)=(\operatorname{tr}X)^2-4\det X$ and

$$
m=\frac{\operatorname{tr}B\,\operatorname{tr}D}{2\det B},\qquad
r=\frac{\sqrt{\Delta(B)\Delta(D)}}{2\det B},\qquad
j=\frac{\det D}{\det B}.
$$

The endpoints are $\ell=\max(0,\max(0,|m-1|-r)^2+1-2j)$ and $u=(|m-1|+r)^2+1-2j$. The proof uses [Part I’s sharp interval](formal/DARCOptics/Fibre.lean#L184), factors each realising Gram matrix and then aligns the target axes by a proper rotation. [`oriented_range`](formal/DARCIII/Range.lean) closes the gap between matching spectra and matching a specified matrix.

### Stretching at a prescribed Poisson ratio

A turn need not affect the energy for a change of material to do so. Take a sheet compressed to half its relaxed dimensions in both directions. After an arbitrary turn, double one coordinate. At zero Poisson ratio the sheet retains half its initial stretching energy. At a Poisson ratio of $1/4$ it retains two fifths. Below $-1/2$ the pull adds energy.

The [plate law](formal/DARCIII/Poisson.lean) uses Young’s modulus $Y>0$, thickness $H>0$ and Poisson’s ratio $-1<\nu_{\mathrm P}<1/2$. These are material inputs. The separate $\nu_i$ in the volume constraint is a volume ratio. With $G=N^\top N$, $z=\operatorname{tr}G$, $j=\det G$ and $c=1+\nu_{\mathrm P}$, the stretching energy per unit reference area is

$$
U(N)=\frac{YH}{8c}\left[W(N)+\frac{\nu_{\mathrm P}}{1-\nu_{\mathrm P}}(z-2)^2\right]
=\frac{YH}{8c}\left[\frac{(z-c)^2}{1-\nu_{\mathrm P}}+c-2j\right].
$$

This is the stretching term of [Efrati, Sharon and Kupferman, equation (3.6)](https://doi.org/10.1016/j.jmps.2008.12.004) in coordinates orthonormal at rest. `Poisson.strain_formula` proves the equivalence to the expression in the strain $(G-I)/2$. At zero Poisson ratio the prefactor $YH/8$ gives the stiffness in the original law.

For the remaining rotation family every $z\in[m-r,m+r]$ is attained and $j$ is fixed. The nearest and farthest distances from $c$ are $\max(0,|m-c|-r)$ and $|m-c|+r$. Substitute these distances for $|z-c|$ above to obtain the exact endpoints. Both endpoints agree precisely when $r=0$.

[The calibrated result](formal/DARCIII/PoissonEvidence.lean) includes invalid readings, a recovered map and a recovered metric. For every prescribed material the same optical criterion decides whether the energy is unique. [The sheet calculation](formal/DARCIII/PoissonExamples.lean) gives $U(MA)/U(A)=1/[2(1+\nu_{\mathrm P})]$ for all turns. The shell objective and step results below retain the original unit law $W$.

## 4. A decision uniform over independent explanations

Take the Cartesian product of the local optical fibres and fix $R(y)$. Nonnegative coefficients give exact endpoints

$$
E_- = R(y)+\sum_i\mu_i k_i\ell_i,\qquad
E_+ = R(y)+\sum_i\mu_i k_i u_i .
$$

[`Batch.totals_iff`](formal/DARCIII/Assembly.lean#L62) proves that every intermediate value is attained. A common interpolation fraction in each local interval suffices. The aggregate is precise exactly when every positively weighted patch has a unique cost. Even a zero-weight record has to be valid.

| Test at budget $J=E(x)+t\sigma g$ | Conclusion for valid independent explanations |
|---|---|
| $J<E_-$ | None meets the budget. |
| $E_-\leq J<E_+$ | There are witnesses for both decisions. |
| $E_+\leq J$ | Every explanation meets the budget. |

An empty fibre is rejected before the universal test. See [`Batch.possible_iff`, `robust_iff` and `divided_iff`](formal/DARCIII/Assembly.lean). Patches sharing degrees of freedom may not realise independently chosen maps. The interval is exact for the product model and an enclosure for a registered physical trial with that remainder.

[`Proposal.sound`](formal/DARCIII/Decision.lean) requires registration of the actual trial, positive step length and the swept test. Passing the upper test then implies true acceptance and strict decrease. The lower test is necessary. The upper test can be conservative for one known trial. It becomes exact on cost-precise records. Registration means the actual relative map belongs to the optical fibre. A data validity test alone cannot establish that fact.

## 5. Availability of a step

Take finitely many tested relative paths $x_j+t v_j$ and steps $t_n=\beta^n$ with $0<\beta<1$. The initial quality must be strictly above $\delta$. A pair is admissible exactly if it has positive clearance or starts at contact with $\langle x_j,v_j\rangle\geq0$. [`admissible_iff_segment`](formal/DARCIII/Path.lean) proves equivalence to the existence of a clear positive segment. The argument uses straight relative paths.

Assume the stated negative derivative at zero. The following results concern **all sufficiently large $n$**.

- On forward data, given calibrated source acquisitions tracking the initial normals, [`Proposal.candidate_backtracking_iff`](formal/DARCIII/Contract.lean#L58) equates initial admissibility with availability of a checkable output for each tracked observation. This requires no signed cue. The trial state is specified.
- If each active source also has a directed cue or non-proportional forms, [`Proposal.observed_backtracking_iff`](formal/DARCIII/Experiment.lean#L86) gives the same equivalence for the uniform test. Both forward theorems include existence of a mathematical target observer. Neither supplies physical visibility or camera access.
- More generally, suppose that swept trials have registered records and $E_+-E_-\leq\kappa t_n$ eventually, with $\kappa<\sigma g-g$. [`Proposal.backtracking_iff`](formal/DARCIII/Search.lean#L61) gives eventual uniform certification exactly for admissible starts. The margin follows by subtracting the directional expansion $E(x)+t_ng+o(t_n)$ from the budget.
- If the **actual upper excess** $E_+-E(y(t_n))$ is eventually at least $\kappa t_n$ on swept trials, with $\kappa>\sigma g-g$, [`Proposal.eventual_refusal`](formal/DARCIII/Search.lean#L83) rules out eventual success. Excess and interval width differ. A wide interval can still put the true energy near the upper endpoint. Neither strict rate test settles equality.

## 6. Opposite slopes under identical observations

Take $C=K=\operatorname{diag}(4,1)$, $S=\operatorname{diag}(4,1,1)$, unit extinction, bulk and relief, with

$$
A=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
M(t)=\begin{pmatrix}1&4t\\-t&1\end{pmatrix}.
$$

Both $M(t)A$ and $M(-t)A$ are straight paths from $A$. Their relative determinants are $1+4t^2$. Each carries $C$ and $K$ to $(1+4t^2)C$, with the normal unchanged. The entire modelled optical distributions agree at every time. The unit membrane energy on the first path is

$$
W(M(t)A)=(2+6t+18t^2)^2+1-2(1+4t^2)^2 .
$$

Its derivative at zero is $24$. The reverse path has derivative $-24$. At $t=1/10$ the initial energy is $3$ and the decreasing branch has Armijo budget $3+(1/10)(1/4)(-24)=12/5$.

| Motion | Unit membrane cost | Against the budget |
|---|---:|---|
| $M(-1/10)$ | $3333/2500$ | Pass |
| $M(1/10)$ | $16413/2500$ | Fail |

Thus even a time series of these readings cannot determine the sign of this derivative. [`Blind.persistent_ambiguity`](formal/DARCIII/Blind.lean#L135) proves the split persists under geometric backtracking. [The independent consumer](formal/IIItools/Consumer.lean) checks the exact numbers. This is a membrane example. It does not assert opposite slopes of every complete mechanical objective.

## Limits of the contract

The results use exact real arithmetic, the isolated Gaussian extinction law, a calibrated specular slope model, correctly labelled and centred views, and a normal carried without tangential shear. Part II’s [acquisition cautions](ACQUISITION.md) apply. The mechanical path test quantifies over the entire segment and the specified contact pairs. A finite-precision implementation needs its own error analysis and a sound way to check that segment. No theorem here infers missing contact geometry, material coefficients, forces, hidden volume or an arbitrary reflectance law from an image.
