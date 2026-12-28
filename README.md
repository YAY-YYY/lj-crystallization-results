# The three-dimensional Lennard–Jones crystal

**Two AI-generated candidate proofs open for independent review** · [中文说明](README.zh-CN.md) · [Reproduction guide](review/README.md) · [Report a check](https://github.com/YAY-YYY/lj-crystallization-results/issues/new/choose)

Can the full, untruncated interaction distinguish two close packings with the same twelve nearest-neighbour distances? This project asks how far one can go with two different comparisons. In the first, the unit cell can deform freely but has at most two sites. In the second, the particles have no periodicity constraint at all.

## What P9 claims

We use $V(r)=r^{-12}-2r^{-6}$ in Euclidean three-space, with each unordered pair counted once. The energy minimum for an isolated pair is $-1$ at $r=1$. No pressure, temperature or cutoff term is included.

| Domain | Proposed result | Inspect the statement |
| --- | --- | --- |
| Periodic point sets admitting at most two translation orbits for some full-rank period lattice | Optimizing the scale, lattice shape and offset gives a unique minimizing **point set** up to isometry, namely HCP with optimized layer spacing. | [Orbit definition](proofs/HCP-Lean/LJ/Orbits.lean#L9-L15) · [theorem](proofs/HCP-Lean/LJ/Crystal.lean#L23-L34) · [expanded check](proofs/HCP-Lean/CheckStatement.lean) |
| Every nonempty finite set of distinct points, without a prescribed separation or density | The supremum of $-E(X)/N$ with $N=\#X$ is strictly below **8.874620143434042**. This gives a uniform lower bound on energy per particle. | [Pair count](proofs/LJ-Stability-P9/LJ/Finite.lean) · [bound and boundedness](proofs/LJ-Stability-P9/LJ/Price9/Result.lean#L15-L53) |

**Open question.** Let $e_*$ denote the optimized HCP energy per particle and $\mu$ the infimum over finite samples. The proposed bounds leave a gap of approximately 0.26355. The project does not establish $\mu=e_*$ or prove crystallization for arbitrary configurations. [Read the two arguments and their limits](review/MATHEMATICS.md).

## How to check the work

With Python 3.10 or later, from the repository root, run

```sh
python3 verify.py quick
```

This checks archive integrity, the expanded sources, selected arithmetic and existing reports. **It does not run Lean.** For a fresh build of the local proof modules using pinned external dependencies, see [Lean replay instructions](review/README.md). The two archives contain separate projects that both use the module name LJ.

| Evidence | Scope |
| --- | --- |
| [Original Lean query log](notes/Checks/Replay.txt) | Recorded project output. The 79 axiom queries include intermediate results and equivalent statements. |
| [Arithmetic](review/evidence/arithmetic.log) · [HCP reconstruction](review/evidence/hcp.log) · [Stability reconstruction](review/evidence/stability.log) | A subsequent AI-assisted rerun reproduced selected arithmetic and regenerated 362 and 269 source files under the supplied comparison rules. |
| External assessment | Independent builds, mathematical review and prior-art checks are invited. No external endorsement is claimed. |

**Provenance.** The project initiator selected the problem, ran repeated trials and released the materials. The initiator reports using GPT-6.3. AI generated the mathematical derivations, manuscripts, proof code and computational certificates. The review materials were also prepared with AI. The released records do not establish a success rate. [Original public snapshot](https://github.com/YAY-YYY/lj-crystallization-results/tree/cab2cb1e646bb397e562fc37d7ee38560b54e005).

## Reading and review

- **HCP** · [3-page guide](papers/01-Route.pdf) · [Chinese manuscript](papers/01-HCP.pdf) · [original archive](papers/Proofs/HCP-Lean-Source.zip)
- **Stability** · [3-page guide](papers/02-Route.pdf) · [Chinese manuscript](papers/02-Stability.pdf) · [original archive](papers/Proofs/LJ-Stability-P9.zip)
- [Proof index](papers/Proof-index.md) · [Five short notes](notes/README.md) · [Chinese illustrated introduction](https://www.bilibili.com/opus/1286758135905648707)
- [Later work, 28 December](results-20261228/README.md) covers vacancies, insertion and local matching. The three later manuscripts have separate checks and are **not formalized in Lean**.

A useful review can be as small as identifying one missing hypothesis, a related theorem, or the first unsuccessful command. Please include the commit and name the claim you checked.
