# EFT Formal Conjectures Proofs

**Author:** Jesse J. Shaffer I  
**License:** Apache-2.0  
**Toolchain:** `leanprover/lean4:v4.36.0` (Mathlib `8f0b06a5e55dda386538d4d631fca67d6a523055`, 100% Lean 4 `module` system)  
**Upstream Target:** [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`cf95275a`)

Standalone, 100% Mathlib-only Lean 4 `module`-mode proof bundles verified with `-DwarningAsError=true`, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` (`0 sorryAx`, `0 native_decide`), `leanchecker`, and kernel `Comparator` statement equivalence (`59` upstream declarations across `46` problem modules, **1 single `Comparator/comparator.json` per bundle**):

| Bundle | Project Directory | Comparator Config | Problem Modules | Verified Declarations | Scope |
|---|---|---|---:|---:|---|
| **Bundle 1** | `bundles/Bundle1_PureDiscrete` | `Comparator/comparator.json` | `24` | `32` | Pure discrete (`ℕ/ℤ/ℚ`) number theory, combinatorics & graph theory (`research solved`) |
| **Bundle 2** | `bundles/Bundle2_AnalyticAndGraph` | `Comparator/comparator.json` | `21` | `25` | Analytic number theory, asymptotics & combinatorial geometry (`research solved`) |
| **Bundle 3** | `bundles/Bundle3_ColtonA111291` | `Comparator/comparator.json` | `1` | `2` | **Unconditional PNT-Free Proof of Colton's Conjecture** (`OEIS/111291.lean`: `colton_conjecture` `research open → solved` + `conjecture`) |
| **Total** | | `3` configs | **`46`** | **`59`** | Plus fast-track in-repo `PR 0` (`GreensOpenProblems/22.lean`) |

See [`docs/SPECSHEET_AND_BUILD_GUIDE.md`](docs/SPECSHEET_AND_BUILD_GUIDE.md) for full build, Palomar registration, and PR submission instructions, [`docs/CROSSWALK_MANIFEST_v1.json`](docs/CROSSWALK_MANIFEST_v1.json) for the machine-readable crosswalk, and [`docs/MATHLIB_FOLLOWUP_ROADMAP.md`](docs/MATHLIB_FOLLOWUP_ROADMAP.md) for the standalone Mathlib4 PR roadmap (including `#172` Friendship / Windmill / SRG classification).
