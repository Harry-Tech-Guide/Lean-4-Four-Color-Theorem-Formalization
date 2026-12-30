# Four Color Theorem in Lean 4 (zero-Mathlib)

[![Palomar: registered v2](https://data.palomar-registry.org/badges/PALOMAR-2026-11-20-000011.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000011&version=2)
[![DOI](https://zenodo.org/badge/github/1414142100.svg)](https://doi.org/10.5281/zenodo.25704050)
[![Lean 4](https://img.shields.io/badge/Lean-v4.35.0-blue)](./lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](./LICENSE)

A zero-Mathlib **Lean 4** (`leanprover/lean4:v4.35.0`, Lean `module` system) formalization of both the **Combinatorial Four Color Theorem** over orientable combinatorial maps (involutive hypermaps satisfying $e^2 = \mathrm{id}$ and $e \circ n \circ f = \mathrm{id}$) and the **Topological $\mathbb{R}^2$ Four Color Theorem** over open connected regions (`Spec.SimpleMap`) of Dedekind-cut `Spec.Real × Spec.Real`, following the *published mathematics* of Robertson–Sanders–Seymour–Thomas (RSST 1996/1997) and the hypermap and real-plane formalism of Gonthier (2008). No Coq/C source is transliterated and zero external Lean packages (`0` Mathlib) are imported.

Officially registered on the **Palomar Registry** as **[`PALOMAR-2026-11-20-000011` (v2)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000011&version=2)** at verified commit `327e1af57ab89eb66432603447fcb4b0fad74d18` (tag `v2.0-palomar`, both `four_color_theorem` and `four_color_real_plane`, `0` project dependencies)—building on **[`PALOMAR-2026-11-20-000011` (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000011&version=1)** at verified commit `5827daedcf71c0f9992a29fda7ecb4c588d3a6b2` (tag `v1.0-palomar`)—and permanently archived on **Zenodo** under DOI **[`10.5281/zenodo.25704051`](https://doi.org/10.5281/zenodo.25704051)** (all-versions DOI [`10.5281/zenodo.25704050`](https://doi.org/10.5281/zenodo.25704050)). Licensed under **Apache-2.0** ([`LICENSE`](./LICENSE), Copyright 2026 Harry Wang), with citation metadata in [`CITATION.cff`](./CITATION.cff), Palomar registry metadata in [`formalization.yaml`](./formalization.yaml), and comparator configuration in [`comparator.json`](./comparator.json).

---

## Status: **PROVED UNCONDITIONALLY & PALOMAR-REGISTERED (`v1` & `v2`)**

> [!IMPORTANT]
> **Both the Combinatorial Four Color Theorem (`four_color_theorem`) and the Topological $\mathbb{R}^2$ Four Color Theorem (`four_color_real_plane`) are unconditionally proved in [`Solution.lean`](./Solution.lean) and officially registered on Palomar as [`PALOMAR-2026-11-20-000011` (v2)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000011&version=2).**
> Both declarations in [`Solution.lean`](./Solution.lean) (`43` lines) match [`Challenge.lean`](./Challenge.lean) (`288` lines, `12,311` bytes, zero-import, prelude-only, `trust_level: high`) identically in name, universe levels (`lvl_eq=true`), and kernel expression type (`expr_eq=true`), with **zero `sorry`** outside `Challenge.lean` and using only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
> **`v2` (`327e1af57ab89eb66432603447fcb4b0fad74d18`)** passed full dual-kernel Palomar verification (`palomar-namespace-16x32-v1`, `bwrap v0.12.0`, **`4h 55m 20s`** execute step / `4h 24m 47s` mandatory: `302` Lake jobs built in `33.10 min`, `Solution` exported in `1h 14m 43s`, and both theorems accepted by `nanoda` + Lean `v4.35.0` in `2h 36m 58s` at **`8.82 GiB`** peak comparator RAM, `0` errors; automated editorial review: *"No problems identified"*), adding `5,828` lines in [`FourColorTheorem/RealPlane/`](./FourColorTheorem/RealPlane) without modifying `FourColorTheorem/Math/` or `FiveColorTheorem/` relative to **`v1` (`5827daedcf71c0f9992a29fda7ecb4c588d3a6b2`)**.

```lean
theorem four_color_theorem (H : Spec.Hypermap) [DecidableEq H.Dart] (darts : List H.Dart)
    (h_complete : Spec.IsCompleteDarts H darts)
    (h_planar : Spec.IsPlanar H darts)
    (h_bridgeless : Spec.Hypermap.isBridgeless H darts) :
    Nonempty (Spec.MapColoring H)

theorem four_color_real_plane (m : Spec.Map) (h : Spec.SimpleMap m) :
    Spec.ColorableWith 4 m
```

### What is established

| Item | Status |
| :--- | :--- |
| `four_color_theorem` ([`Solution.lean`](./Solution.lean)) | **Proved unconditionally**: `0` `sorry`, axioms `[propext, Classical.choice, Quot.sound]`, `31,729` transitive constants (`#guard_msgs` in `Solution.lean`, `AxiomCheck.lean`, `lean_verify`, `PALOMAR-2026-11-20-000011` `v1` & `v2`) |
| `four_color_real_plane` ([`Solution.lean`](./Solution.lean), [`CompactnessInfinite.lean`](./FourColorTheorem/RealPlane/CompactnessInfinite.lean)) | **Proved unconditionally**: `0` `sorry`, axioms `[propext, Classical.choice, Quot.sound]`, `32,886` transitive constants (`883` `RealPlane`/`Solution` declarations checked with `0` disallowed axioms; exact `Expr` & `levelParams` match with `Challenge.four_color_real_plane`; `PALOMAR-2026-11-20-000011` `v2`) |
| `Math.four_color_theorem` ([`MainTheorem.lean`](./FourColorTheorem/Math/MainTheorem.lean)) | **Proved unconditionally**: `RSSTStandardizationBridge` discharged by `Math.rsst_standardization_bridge` (`0` `sorry`, standard axioms only) |
| Spec interface & zero-import Challenge ([`Spec.lean`](./Spec.lean), [`Challenge.lean`](./Challenge.lean), [`SpecBridge.lean`](./FourColorTheorem/Math/SpecBridge.lean)) | **Proved unconditionally**: prelude-only orientable hypermaps (`Spec.Hypermap`) and Dedekind-cut plane maps (`Spec.Rat`, `Spec.Real`, `Spec.SimpleMap`, `Spec.ColorableWith`), inlined byte-for-byte (`237` lines in `namespace Spec ... end Spec`) into zero-import `Challenge.lean` (`288` lines) and bridged via `SpecBridge.four_color_theorem_spec` |
| Topological $\mathbb{R}^2$ layer ([`FourColorTheorem/RealPlane/`](./FourColorTheorem/RealPlane), `5` files / `5,828` lines) | **Proved unconditionally**: `DedekindReal.lean` (`963` lines), `RectConnectivity.lean` (`618` lines), `FiniteDiscretize.lean` (`1,648` lines), `GridToHypermap.lean` (`2,199` lines: `gridHypermap`, `gridHypermap_isPlanar`, `MergedByDel`, `four_color_real_plane_finite`), and `CompactnessInfinite.lean` (`400` lines: `restrictMap`, `konigBranch`, `konig_four_coloring`, `RealPlane.four_color_real_plane`) |
| 633 RSST reducibility certificates (249 D + 384 C, rings 6–14) | **Proved unconditionally (`Math.rsst_all_unavoidable_reducible : ∀ c ∈ theUnavoidableSet, IsReducible c`)**: pass **in-kernel** (`kernel_rfl` / `rfl`) checks across all 138 batch modules (`Batch01`–`Batch52` and `CBatch01`–`CBatch86`) under the canonical geometric ring order $(0, 1, \dots, r-1)$ (`249/249` D-reducible, `384/384` C-reducible, `0` false D-reducible, `0` RSST mismatches) and are formally proved sound end-to-end (`verifyIdxD_sound`, `verifyIdxC_sound` in `FourColorTheorem/Math/KernelSoundness/`) |
| 5 RSST cartwheel discharging trees (degrees 7–11) | **Proved unconditionally (`Math.rsst_unavoidability_dual_projection` & `Unavoidability.discharging_forces_unavoidable`)**: pass **in-kernel** (`rfl`) checks (`DischargeMaster.discharging_trees_verified`) and are **formally proved sound end-to-end across all degrees `5, 6, 7–11, ≥ 12` to explicit `h < 633` matched triangulation embeddings `AppearsInTriangulation` and RSST `(3.3)–(3.4)` `CorrespondingProjection` on `H.dual`** (`DischargingBase.lean` + `Discharging.lean` + `HintBounds.lean` + `AllDegreesDischarge.lean` + `FastConfEquiv*` + `ConfGeomCert*` + `CheckIsoSoundness.lean` + `FreeCompletionProjection.lean`) |
| Hypermap / Euler genus / surgery planarity / `K_5` obstruction / Jordan separation / planar Kempe partitions / charge conservation | **Proved unconditionally** (`0` `sorry`, standard axioms only) |
| Primal minimal-counterexample structure (`mc_numComponents_eq_one`, `mc_nodeDegree_eq_three`, `mc_faceDegree_ge_five`, `mc_dual_triangulation`, `mc_cartwheelEmbedded_dual`) | **Proved unconditionally** (`0` `sorry`, standard axioms only) via `MinimalCounterexamplePrimal.lean`, `CubicGirth5.lean`, `ShortCircuits.lean`, `Birkhoff5Ring.lean`, `CartwheelFaithfulness.lean`, and `MainTheorem.lean` |
| D- and C-reducibility elimination (`d_reducible_matched_impossible`, `c_reducible_matched_impossible_of_mod_coloring`, `mc_c_reducible_mod_coloring`) | **Proved unconditionally** (`0` `sorry`, standard axioms only) across `DiskExcision.lean` (all 249 D-reducible configs) and `ContractedColoring.lean` (all 384 C-reducible configs via contract-edge subtype deletion & quotient coloring lift) |
| Palomar layout & module rules | **Compliant**: Lean `v4.35.0`, all `325` `module` `.lean` files (`+ lakefile.lean = 326` tracked `.lean` files, `163,584` total lines, max `6,380` <= `10,000` cap) have zero `import Lean` in proof modules, `0` BOMs, and `Challenge.lean` has `0` imports |
| Kernel & Palomar verification ([`PALOMAR-2026-11-20-000011` `v2`](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000011&version=2) & [`v1`](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000011&version=1), `lake comparator`, `nanoda_bin`, `con-ron`, `leanchecker --fresh`, `verify_fast.ps1`) | **`v2` Passed & Registered (`327e1af`):** Palomar `bwrap v0.12.0` (`palomar-namespace-16x32-v1`, 16 vCPU, **`4h 55m 20s`** execute step) checked `326` `.lean` files (`0` project deps, `Challenge.lean` `trust_level: high`), built `302` jobs (`33.10 min`, `25.08 GiB` peak), exported `Solution` (`1h 14m 43s`, `1.13 GiB`), and accepted both `four_color_theorem` and `four_color_real_plane` under `nanoda` + Lean `v4.35.0` (`2h 36m 58s`, `8.82 GiB`, `0` errors; editorial review: *"No problems identified"*). **`v1` Passed & Registered (`5827dae`):** accepted `four_color_theorem` under `nanoda` + Lean `v4.35.0` (`2h 50m 52s`, `8.50 GiB`, `0` errors). Also verified locally via `leanchecker --fresh` (`Challenge`, `SanityChecks`, `FiniteDiscretize`, `Solution`) and `con-ron --verified` on Layer 0–2 pruned `FiniteDiscretize` (`1,920` decls, `exit=0`) |
| Semantic sanity checks ($K_4$, $K_5$, Dedekind completeness, quadrants, bricks, and infinite strips) | Built & verified in [`SanityChecks.lean`](./SanityChecks.lean) (`1,979` lines, `107` theorems incl. `r2_real_has_sup`, `quadrantMap_colorable2`, `brickK4Map_not_colorable3`, and `stripMap_infinite`) |

### Official Palomar Registry Verification (`PALOMAR-2026-11-20-000011`)

Mechanically verified on `palomar-namespace-16x32-v1` (16 vCPU `x86_64`, `bwrap v0.12.0`, `leanprover/lean4:v4.35.0`) via [`PalomarSubmission` Actions Run `#47326525980`](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/47326525980) (`submission_id: evyyk9kyazta`, verified `2026-12-04T16:31:47Z`, registered `2026-12-05`):

| Palomar `v2` Phase (`327e1af`) | Wall Time | CPU Time | Cgroup Peak RAM | Peak Disk | Result |
| :--- | ---: | ---: | ---: | ---: | :--- |
| **`challenge-export`** (`Challenge.lean`, `288` lines) | `0.35 s` | `0.37 s` | `0.34 GiB` | `0 B` | **Exit `0`** (`0` imports, `trust_level: high`) |
| **`solution-build`** (`302` Lake jobs, 16 vCPU) | `33.10 min` | `6.49 h` | `25.08 GiB` | `1.30 GB` | **Exit `0`** (`326` `.lean` files checked, `0` deps) |
| **`solution-export`** (`leanexport`) | `1h 14m 43s` | `1.24 h` | `1.13 GiB` | `515.6 MB` | **Exit `0`** |
| **`comparator`** (`nanoda` + Lean `v4.35.0`) | `2h 36m 58s` | `3.49 h` | **`8.82 GiB`** | `1.9 MB` | **Exit `0`** (both theorems accepted, `0` errors) |
| **Mandatory Total** (`build` + `export` + `comparator`) | **`4h 24m 47s`** | **`11.22 h`** | `25.08 GiB` | `1.30 GB` | **PASS** ([`PALOMAR-2026-11-20-000011` v2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000011&version=2)) |
| **Full Execute Step** (incl. preflight + advisory `con-ron`) | **`4h 55m 20s`** | `12.22 h` | `25.08 GiB` | `1.30 GB` | **PASS** (Editorial review: *"No problems identified"*) |

---

## Resolved Architectural Milestones

1. **[RESOLVED] Unconditional fuel-independence (`fuel := darts.length`, no default fuel constants).** `Spec.lean` and `Challenge.lean` require explicit `fuel : Nat` parameters on internal orbit/component helpers and instantiate top-level predicates at `darts.length`; `OrbitLemmas.lean` and `DischargingBase.lean` prove unconditional fuel-independence for all `fuel ≥ darts.length` on any complete dart list.
2. **[RESOLVED] Primal–dual hypermap bridge (`H` ↔ `H.dual`) and dual triangulation/Euler equations.** `DischargingBase.lean` formally bridges a bridgeless cubic planar map `H` (and its face coloring) to its loopless dual triangulation `H.dual` (and its vertex coloring, Euler/handshaking equations, initial charge sum `120`, and local-to-global discharging identity).
3. **[RESOLVED] Faithful configuration embeddings and RSST `(3.3)–(3.4)` projections.** Dual triangulation embeddings `AppearsInTriangulation c H.dual darts` (`CheckIsoSoundness.lean`) and free-completion projections `CorrespondingProjection c H.dual darts` + `RingFanProjectionConsistent` (`FreeCompletionProjection.lean`) encode exact interior degrees, planar dart fan ordering around interior vertices, ring closure, and canonical configuration geometry across all 633 configurations.
4. **[RESOLVED] D- and C-reduction edge contraction (Phase 4 — 100% DONE).** Discrete Jordan `k`-cycle separation (`JordanCycleSeparation.lean`), dual short-circuit reductions (`ShortCircuits.lean`), Birkhoff 5-ring reduction (`Birkhoff5Ring.lean`), dual cartwheel faithfulness (`CartwheelFaithfulness.lean`), and capped-ring subtype disk excision (`DiskExcision.lean`) unconditionally discharge all **249 D-reducible configurations** via `d_reducible_matched_impossible`. `ContractedColoring.lean` (`2,378` lines) constructs `VertexColoringMod H.dual (mappedContractDarts p.emb)` by deleting symmetric contract-edge darts from `H`, proving planarity and bridgelessness of the contracted subtype hypermap, invoking minimality, and lifting its coloring via `c_reducible_matched_impossible_of_mod_coloring` across all **384 C-reducible configurations**.
5. **[RESOLVED] Discharging prerequisites, `verifyTree` cartwheel soundness, and subconfiguration matching (Phase 5 — 100% DONE).** Global-to-local charge conservation, faithful 17-coordinate `ruleVertexDart` identities, 360-bit SWAR bitmask and hub-cap LP soundness (`DischargingBase.lean` + `Discharging.lean`), explicit `h < 633` hint bounds (`HintBounds.lean`), full positive-charge elimination across all degrees `5, 6, 7–11, ≥ 12` (`AllDegreesDischarge.lean`), kernel-checked configuration/geometric-order certificates across all 633 configs (`FastConfEquiv*`, `ConfGeomCert*`), isomorphism soundness (`CheckIsoSoundness.lean`), and free-completion projection lifting (`FreeCompletionProjection.lean`) establish `Math.rsst_unavoidability_dual_projection` and `Unavoidability.discharging_forces_unavoidable`.
6. **[RESOLVED] `KernelReducer` end-to-end soundness.** All **138 `Batch/*` certificate modules** (`Batch01`–`Batch52` and `CBatch01`–`CBatch86`) pass in-kernel (`249/249` D + `384/384` C = `633/633`), and the `KernelSoundness/*`, `CheckerSoundness/*`, and `Soundness/*` stacks prove `verifyIdxD_sound` and `verifyIdxC_sound`, making `Math.rsst_all_unavoidable_reducible : ∀ c ∈ theUnavoidableSet, IsReducible c` unconditional.
7. **[RESOLVED] Zero-Mathlib Topological $\mathbb{R}^2$ Layer (`v2` — 100% DONE).** Constructed canonical rationals `Spec.Rat`, Dedekind reals `Spec.Real`, rectangle connectivity (`DedekindReal.lean`, `RectConnectivity.lean`), uniform dyadic pixel discretization (`FiniteDiscretize.lean`), grid hypermap Euler planarity & iterative edge-contraction lifting to `SpecBridge.four_color_theorem_spec` (`GridToHypermap.lean`), and 4-way König compactness lifting to unbounded/infinite `SimpleMap`s (`CompactnessInfinite.lean`), exporting `Solution.four_color_real_plane`.

---

## Architecture & Completion Status

```mermaid
flowchart TD
    P1["1. Checker soundness: unconditional all 633 configurations reducible (COMPLETED)"]
    P2["2. Fuel-free map theory, Euler genus, K_5, Jordan separation, Kempe partition (COMPLETED)"]
    P3["3. Minimal counterexample: connected, cubic, girth >= 5, CartwheelEmbedded (COMPLETED)"]
    P4["4. Disk excision (249 D-configs) & contract-edge coloring lift (384 C-configs) (COMPLETED)"]
    P5["5. Unavoidability soundness: discharging & config embeddings to CorrespondingProjection (COMPLETED)"]
    P6["6. Combinatorial Solution: SpecBridge & Solution.four_color_theorem (REGISTERED, v1)"]
    P7["7. Topological R^2 layer: DedekindReal -> RectConnectivity -> FiniteDiscretize -> GridToHypermap -> CompactnessInfinite (REGISTERED, v2)"]
    P2 --> P3
    P1 --> P4
    P3 --> P4
    P3 --> P5
    P4 --> P6
    P5 --> P6
    P6 --> P7
```

---

## Repository layout

| Path | Role |
| :--- | :--- |
| [`Spec.lean`](./Spec.lean) (249 lines) | Self-contained prelude-only specification of orientable combinatorial maps (`Spec.Hypermap`), Euler planarity, bridgelessness, 4-colorings, and topological $\mathbb{R}^2$ maps (`Spec.Rat`, `Spec.Real`, `Spec.SimpleMap`, `Spec.ColorableWith`). |
| [`Challenge.lean`](./Challenge.lean) (288 lines) | Zero-import, prelude-only Palomar / `lake comparator` challenge module inlining `namespace Spec ... end Spec` and declaring `four_color_theorem := sorry` and `four_color_real_plane := sorry`. |
| [`Solution.lean`](./Solution.lean) (43 lines) | Unconditional zero-`sorry` proofs of `four_color_theorem` and `four_color_real_plane` matching `Challenge`, with `#guard_msgs` axiom checks. |
| [`FourColorTheorem/Math/SpecBridge.lean`](./FourColorTheorem/Math/SpecBridge.lean) (142 lines) | Equivalence bridge from `Spec` types/predicates to `Math` and `SpecBridge.four_color_theorem_spec`. |
| [`SanityChecks.lean`](./SanityChecks.lean) (1,979 lines) | Non-vacuity and sharpness checks (`K4_hypermap`, `K5_hypermap`, `r2_real_has_sup`, `quadrantMap_colorable2`, `brickK4Map_not_colorable3`, and `stripMap_infinite`). |
| [`formalization.yaml`](./formalization.yaml) | Schema-validated (`v0.4`) Palomar registry metadata. |
| [`comparator.json`](./comparator.json) | `lake comparator` config checking `Solution.{four_color_theorem, four_color_real_plane}` against `Challenge` (`enable_nanoda: true`). |
| [`LICENSE`](./LICENSE) | Apache License 2.0 (`Copyright 2026 Harry Wang`). |
| `FourColorTheorem/RealPlane/` (5 files, 5,828 lines) | Analytic $\mathbb{R}^2$ formalization: `DedekindReal`, `RectConnectivity`, `FiniteDiscretize`, `GridToHypermap`, and `CompactnessInfinite`. |
| `FourColorTheorem/Math/` | Core combinatorial proof library (`v1`): hypermaps, Kempe, reducibility, discharging (`DischargingBase.lean` + `Discharging.lean`), soundness, topology, certificates. |
| `FourColorTheorem/Math/Batch/` | 138 reducibility certificate modules and 36 discharging-tree certificate modules. |
| `FiveColorTheorem/` | Separate completed Five Color Theorem development. |

---

## Building & Verification

Prerequisite: Lean `v4.35.0` via [`elan`](https://github.com/leanprover/elan).

Light, auditable targets (seconds):
```powershell
lake build Spec Challenge SanityChecks Solution
```
(`Challenge.lean` intentionally uses `sorry` as the problem statement; `Solution.lean` has zero `sorry`.)

On 16 GB RAM machines, heavy proof modules should be built **sequentially and throttled** (per-process 4096 MB RAM cap, `BelowNormal` priority, 2-core affinity):
```powershell
powershell -ExecutionPolicy Bypass -File ".\.agents\skills\lean-mcp-proving\scripts\build_safe.ps1" FourColorTheorem.Math.MainTheorem FourColorTheorem.Math.SpecBridge FourColorTheorem.RealPlane.DedekindReal FourColorTheorem.RealPlane.RectConnectivity FourColorTheorem.RealPlane.FiniteDiscretize FourColorTheorem.RealPlane.GridToHypermap FourColorTheorem.RealPlane.CompactnessInfinite Solution
```

Fast sorry scan, incremental build, and axiom audit (`Math.four_color_theorem`, `four_color_theorem`, and `four_color_real_plane`):
```powershell
powershell -ExecutionPolicy Bypass -File ".\.agents\skills\lean-mcp-proving\scripts\verify_fast.ps1"
```

Standalone fresh-kernel replay and `lake comparator` verification (Linux / WSL2 with `bubblewrap`):
```bash
lake env leanchecker --fresh Solution
lake comparator --config comparator.json
```

### Reusable Low-RAM Agent & GMP-Bitset Starter Kit

The 16 GB consumer-RAM Lake build runners (`build_safe`, `verify_fast`), `lean-lsp` MCP proving rules, zero-import `Challenge.lean` / `Solution.lean` / `comparator.json` trust boundary, and zero-`native_decide` `@Nat.rec` CPS GMP-bitset reflection pattern (with theorem-boundary WHNF cache checkpointing and `nanoda` symbolic-vs-literal bitwise safety) have been extracted into a standalone, zero-dependency GitHub Template Repository:

- **[`Harry-Tech-Guide/lean4-lowram-kernel-kit`](https://github.com/Harry-Tech-Guide/lean4-lowram-kernel-kit)** (`leanprover/lean4:v4.35.0`, Apache-2.0) — includes a self-contained 576-bit 2D labyrinth fixed-point worked example (`[propext, Quot.sound]` only) and turnkey GitHub Actions CI.

---

## Rules this project holds itself to

- Zero `sorry` outside the problem statement [`Challenge.lean`](./Challenge.lean).
- Zero custom `axiom`; no `native_decide`, `bv_decide`, `Lean.ofReduceBool`, `unsafe`, `extern`. No `partial` definition is used by any theorem (`partial` code in `FastReducer`, `Batch/Runner`, `CRunner`, `Runner13`, and `DischargingAlgo` is executable-only and kernel-opaque).
- Zero Mathlib, zero `import Lean` in proof modules, and `<= 10,000` physical lines per `.lean` file.
- Follow published mathematics; no transliteration of Coq/C source.

## References

1. K. Appel and W. Haken, *Every planar map is four colorable*, Bull. AMS 82(5):711–712, 1976.
2. N. Robertson, D. P. Sanders, P. D. Seymour, and R. Thomas, *The four-colour theorem*, J. Combin. Theory Ser. B 70(1):2–44, 1997 (`doi:10.1006/jctb.1997.1750`).
3. N. Robertson, D. P. Sanders, P. D. Seymour, and R. Thomas, *A new proof of the four-colour theorem*, ERA-AMS 2(1):17–25, 1996 (`doi:10.1090/S1079-6762-96-00003-0`).
4. G. Gonthier, *Formal proof — the four-color theorem*, Notices AMS 55(11):1382–1393, 2008.
