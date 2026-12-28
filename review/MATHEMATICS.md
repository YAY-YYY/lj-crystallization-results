# Two questions about the 3D Lennard–Jones potential

[Project](../README.md) · [Reproduction guide](README.md)

The following is a reading guide to the candidate results. All numerical endpoints below use the normalization $V(r)=r^{-12}-2r^{-6}$. A finite sample has energy $E(X)=\sum_{\{x,y\}\subset X}V(\|x-y\|)$, summing over two-element subsets. In particular a pair at unit distance has total energy −1 and energy per particle −0.5.

## A. Can any two-site crystal beat optimized HCP?

Let $L$ be a full-rank lattice in three-space. Allow $X=(u+L)\cup(v+L)$, with unrestricted shape, scale and offsets. The [orbit formulation](../proofs/HCP-Lean/LJ/Orbits.lean) allows coincident representatives. In the two-distinct-coset formulation a one-site crystal can be represented by doubling one lattice period. Translation and inversion through the midpoint of the two representatives make the energy at a particle independent of that particle.

For the HCP candidate, put $f_1=(1,0)$, $f_2=(1/2,\sqrt{3}/2)$, $T=\mathbb Z f_1+\mathbb Z f_2$ and $p=(f_1+f_2)/3$. Layer $n$ is $a(T+(n\bmod 2)p)$ at height $na\eta$. Thus $\eta$ is the height of **one** layer step divided by the in-plane spacing. The usual axial ratio is $2\eta$.

The proposed minimizer has $a\approx0.97127385936$, $\eta\approx0.81638165247$ and $e_*\approx-8.61107045937$. The equality case is an isometric image of this set. The ideal hard-sphere value $\sqrt{2/3}$ is not imposed.

**Proof route.** At a fixed shape, let $S_k$ be the sum of inverse powers of distances from one particle to the others. Scaling by $\lambda$ gives $e= S_{12}\lambda^{-12}/2-S_6\lambda^{-6}$. Minimizing this quadratic in $\lambda^{-6}$ gives $-S_6^2/(2S_{12})$. The hard part is then to exclude other shapes. The manuscript uses short translations to identify a plane, bounds remote layers, covers the remaining continuous parameter region, then uses local estimates and rigidity to handle equality.

**Review question.** Does the [expanded formulation](../proofs/HCP-Lean/CheckStatement.lean) capture the intended competitor class and count each interaction correctly? Compare [the orbit theorem](../proofs/HCP-Lean/LJ/Crystal.lean), [the comparison and uniqueness clauses](../proofs/HCP-Lean/LJ/Theorem1.lean) and [the existing query output](../notes/Checks/Replay.txt#L38-L47). The expanded statement uses coarser enclosures than the later numerical estimates.

For comparison, [Luo and Wei](https://arxiv.org/abs/2611.19696) study Bravais lattices at fixed covolume. Their density-dependent classification and the free-scale question here have different scopes. See also [Bétermin, Šamaj and Travěnec](https://arxiv.org/abs/2107.14020) and [Burrows, Cooper and Schwerdtfeger](https://doi.org/10.1103/PhysRevE.107.065302). Priority has not been independently established.

## B. How low can the energy of any finite sample be?

For a finite nonempty set in Euclidean three-space define $B=\sup_X(-E(X)/|X|)$. The proposed statement is $B<8.874620143434042$. There is no prescribed separation, boundary box, density or periodicity. In particular a one-particle set has zero total energy.

**Proof route.** The manuscript first reduces a possible violation to a separated configuration by deletion, force and geometric estimates. The intermediate 0.763 separation applies to this reduction only. Four angular estimates and a radial bound are then combined. The certificate partitions the radial domain into 333 base intervals with 40 additional splits, giving 373 pieces including the infinite tail.

**Why the strict sign matters.** Strict inequalities for individual samples alone need not survive the supremum. [Result.lean](../proofs/LJ-Stability-P9/LJ/Price9/Result.lean) gives boundedness separately and supplies a common rational upper bound below the displayed decimal. The arithmetic margin is about $3.89\times10^{-16}$. It measures rounding slack only. The new [audit file](Bound.lean) asks for both boundedness and the strict supremum statement, as well as the finite-sample inequality.

**Review question.** Do [the diagonal convention](../proofs/LJ-Stability-P9/LJ/Finite.lean), [the order argument](../proofs/LJ-Stability-P9/LJ/Least.lean) and [the final inequality](../proofs/LJ-Stability-P9/LJ/Price9/Result.lean) match the same normalization and domain as the benchmarks of [Yuhjtman](https://arxiv.org/abs/1501.05248) and [Pérez-Sánchez](https://doi.org/10.5281/zenodo.25323818)?

## Why these results would still leave a gap

Growing chunks of the HCP comparison crystal give a route to $\mu\le e_*$, with $\mu=-B$. This passage is discussed in Appendix B of the first manuscript. The [project's scope note](../papers/README.md) identifies supplementary arguments outside the original Lean projects. Even accepting both results and the finite-chunk comparison gives only

$$
-8.874620143434042 < \mu \le e_* \le -8.61107045935.
$$

The missing reverse inequality concerns **every** finite sample. Even equality of limiting energies alone would not specify the local structure at a defect or grain boundary. For context see [Blanc and Lewin](https://arxiv.org/abs/1504.01153).
