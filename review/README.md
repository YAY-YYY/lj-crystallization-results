# Reproducing P9

[English overview](../README.md) · [中文说明](../README.zh-CN.md) · [Mathematical claims](MATHEMATICS.md)

The original public release is fixed at [cab2cb1e646bb397e562fc37d7ee38560b54e005](https://github.com/YAY-YYY/lj-crystallization-results/tree/cab2cb1e646bb397e562fc37d7ee38560b54e005). The commands on this page target the **review edition** containing this file. Record its own commit with `git rev-parse HEAD` before a replay. A fresh checkout should show no tracked modifications.

## Choose one check

Run these commands at the repository root. On Windows, replace `python3` with `py -3` if appropriate. Use a short, writable temporary path. None of the scripts needs a password or a GitHub token.

| Command | What happens |
| --- | --- |
| `python3 verify.py sources` | Check the root manifest and compare the expanded source files and build metadata against both pinned archives byte for byte. |
| `python3 verify.py quick` | Also run the original four Python arithmetic checks and inspect the supplied logs. Python 3.10+ standard library only. |
| `python3 verify.py regenerate` | Regenerate selected HCP and P9 certificate source files in temporary directories and compare with the supplied versions, following each generator's normalization rules. |
| `python3 verify.py hcp` | Recompile local HCP modules with CheckFull and check the expanded formulation. |
| `python3 verify.py stability` | Recompile local P9 modules with Check9 and Bulk, then test the new expanded bound in [Bound.lean](Bound.lean). |
| `python3 verify.py full` | Run quick checks, both local Lean builds, and the five original query files against the new objects. The separate regeneration mode remains optional. |

The last three modes require Git and elan with Lean 4.19.0, plus network access to GitHub and the Mathlib cache. Set `--jobs 1` to reduce memory pressure. For large builds, save the terminal output. The runner discards temporary compilation directories on exit. The two projects share module names and therefore need separate import paths. The Mathlib commit is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Both builds use the HCP dependency lock, changing just the root name for the stability project. The runner checks package revisions after cache retrieval. External Mathlib objects may be reused. Each local build starts from freshly extracted sources.

The [workflow](../.github/workflows/p9.yml) defaults to **quick**. A green default run covers arithmetic only. The other modes require manual selection in GitHub Actions after the workflow is on the default branch. A timed-out run leaves the mathematical question open. This workflow has not been run on GitHub in this preparation environment.

## What was replayed on 29 December 2026?

The public repository was reconstructed from its 139 tracked files. Its Git tree matched `79cbe20b9e3d40f59e3bb9846d3b078dcbc90285`. The original root manifest and all 91 entries in the papers manifest matched. With CPython 3.12.16 on Linux, the original scripts produced the logs below. This was an AI-assisted, project-side check.

- [Arithmetic replay](evidence/arithmetic.log) checked selected rational inequalities, 28 spectral pieces, 373 radial pieces and 4,054 plotting samples. The 20 + 32 + 10 axiom lists here come from three pre-existing logs.
- [HCP reconstruction](evidence/hcp.log) regenerated 362 source files with zero reported mismatches. Its temporary path was redacted.
- [Stability reconstruction](evidence/stability.log) regenerated 269 source files and matched them under the generator's comparison.
- The expanded projects contain 522 and 420 Lean files. These counts include entry points and support files. Regeneration counts and theorem counts measure different things.

**Remaining work.** The local runner had no Lean or Lake installation. The new Lean build modes and audit file need a first real run. Neither Python checks nor the existing logs establish that the full mathematical arguments are correct. The original 79 axiom reports are available [here](../notes/Checks/Replay.txt). A separate mathematical review should examine the domain, energy normalization, equality conditions and any paper-only steps. No independent kernel or Palomar check is claimed.

## How to contribute

Please open an [issue](https://github.com/YAY-YYY/lj-crystallization-results/issues/new/choose) or send a reproducible report to the maintainer. Include the revision, OS, tool versions, command, first error or successful scope, and whether any objects were reused. A counterexample or a reference for an earlier result is welcome even without a build.
