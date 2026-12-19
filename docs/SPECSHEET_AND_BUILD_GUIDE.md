# EFT-FormalConjectures-Proofs — Specsheet, Crosswalk & PR Submission Guide

**Author:** Jesse J. Shaffer I  
**Repository:** `https://github.com/JesseJShaffer/EFT-FormalConjectures-Proofs`  
**Toolchain:** `leanprover/lean4:v4.36.0` (100% Lean 4 `module` system) · **Mathlib:** `8f0b06a5e55dda386538d4d631fca67d6a523055`  
**Upstream Reference:** `google-deepmind/formal-conjectures` (`cf95275a`)

---

## 1. Bundle Architecture & Verification Summary

Every bundle under `bundles/` is an independent Lean 4.36 `module`-mode Lake package with **zero EFT dependencies** (100% Mathlib-only) structured specifically for the [Palomar Registry](https://palomar-registry.org/) and Lean FRO [`comparator`](https://github.com/leanprover/comparator):

- **100% Lean 4 `module` System:** Every `.lean` source file across the entire repository begins with `module` (`0` symlinks, every file `≪ 10,000` lines; every `Challenge` file is **100% self-contained with Mathlib-only imports** — `0` local `SharedDefs` imports — and `< 900` lines / `< 25 KiB`, well under Palomar's `1,000`-line / `100 KiB` limits).
- `Challenge/Basic.lean` (Bundles 1 & 2) / `Challenge/OeisA111291.lean` (Bundle 3): Single standalone Mathlib-only challenge file containing verbatim upstream definitions, namespaces, binder signatures, and theorem statements (`:= by sorry`), verified under Palomar's isolated canonical-challenge compilation.
- `SharedDefs/*.lean`: Verbatim upstream definitions (`FormalConjectures` + `FormalConjecturesForMathlib`) used by `Solution/*` (`0 sorry`), structurally matched against the standalone `Challenge` via Lean 4.36 `leanexport` + `lake comparator`.
- `Solution/<Problem>.lean` + `Solution/Basic.lean`: Complete kernel-checked proofs (`0 sorry`, `0 native_decide`, `-DwarningAsError=true`) re-exported through a single barrel module (`Solution.Basic` for Bundles 1 & 2; `Solution.OeisA111291` for Bundle 3).
- `Comparator/comparator.json`: **One single Comparator configuration per bundle** (`permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`) checking all declarations of that bundle in one Palomar entry (`lake comparator` verified `exit=0: Your solution is okay!`).
- `formalization.yaml`: Validated `v0.4` formalization metadata manifest listing every `main_results` entry pointing to `Comparator/comparator.json`.

### Verified Counts & Gates (`59` Declarations Across `46` Upstream Files)

- **`Bundle1_PureDiscrete`**: `55` `module`-mode `.lean` files (`Challenge/Basic.lean` = `889`L / `23.3 KiB`, Mathlib-only), `1` `Comparator/comparator.json`, **`32`** pure-discrete (`ℕ/ℤ/ℚ`) `research solved` declarations (`-DwarningAsError=true` PASS, real `lake comparator` `exit=0: Your solution is okay!`, `53/53` `leanchecker -v` PASS).
- **`Bundle2_AnalyticAndGraph`**: `47` `module`-mode `.lean` files (`Challenge/Basic.lean` = `854`L / `24.5 KiB`, Mathlib-only), `1` `Comparator/comparator.json`, **`25`** analytic / asymptotic / combinatorial-geometry `research solved` declarations (`-DwarningAsError=true` PASS, real `lake comparator` `exit=0: Your solution is okay!`, `45/45` `leanchecker -v` PASS).
- **`Bundle3_ColtonA111291`**: `32` `module`-mode `.lean` files (`Challenge/OeisA111291.lean` = `63`L / `1.7 KiB`, Mathlib-only), `1` `Comparator/comparator.json`, **`2`** declarations closing **Simon Colton's Conjecture (1999)** unconditionally for all `n : ℕ` (`OeisA111291.colton_conjecture`, flipping `@[category research open]` → `@[category research solved]`, plus `OeisA111291.conjecture` asymptotic bound; `-DwarningAsError=true` PASS, real `lake comparator` `exit=0: Your solution is okay!`, `31/31` `leanchecker -v` PASS).

---

## 2. Step-by-Step GitHub Push, Palomar Registration & Formal Conjectures PR Workflow

### Step A — Push This Repository to GitHub
```bash
cd /home/nothideokuze/Github/Targets/EFT-FormalConjectures-Proofs
git add -A
git commit -m "Palomar compliance: Lean 4 module system and single Comparator/comparator.json per bundle"
git push
```

*(Note: to build any bundle fresh on a machine without a local cache, run `cd bundles/Bundle1_PureDiscrete && lake exe cache get && lake build`.)*

### Step B — Fast-Track Contributor Onboarding PR (`PR 0`, No Palomar Wait Needed)
`GreensOpenProblems/22.lean :: Green22.green_22.variants.lower_nine` has a 5-line pure-Mathlib proof (`≤ 50`-line in-repo rule in `FormalConjectures` `CONTRIBUTING.md`):
```bash
cd ~/Github/OtherRepos/formal-conjectures
git checkout -b jshaffer/green-22-lower-nine
git apply /home/nothideokuze/Github/Targets/EFT-FormalConjectures-Proofs/pr_patches/PR0_FastTrack_InRepo_ShortProofs/green_22_and_AUTHORS.patch
```

### Step C — Register Bundles 1, 2, and 3 on Palomar Registry
Submit the pushed commit SHA of `https://github.com/JesseJShaffer/EFT-FormalConjectures-Proofs` at `https://palomar-registry.org/` (`3` entries total — one per bundle):

| Palomar Entry | Project Directory | Comparator Configuration | Formalization Metadata |
|---|---|---|---|
| **Bundle 1** (`32` theorems) | `bundles/Bundle1_PureDiscrete` | `bundles/Bundle1_PureDiscrete/Comparator/comparator.json` | *(leave blank — auto-reads `formalization.yaml`)* |
| **Bundle 2** (`25` theorems) | `bundles/Bundle2_AnalyticAndGraph` | `bundles/Bundle2_AnalyticAndGraph/Comparator/comparator.json` | *(leave blank — auto-reads `formalization.yaml`)* |
| **Bundle 3** (`2` Colton theorems) | `bundles/Bundle3_ColtonA111291` | `bundles/Bundle3_ColtonA111291/Comparator/comparator.json` | *(leave blank — auto-reads `formalization.yaml`)* |

### Step D — Auto-Patch `formal-conjectures` for `PR 1` (`research solved` Links) & `PR 2` (Flagship Colton `open → solved`)
```bash
# Preview PR 1 (`--skip-green22` omits Green22 if already submitted in PR 0):
python3 -B pr_patches/apply_palomar_ids_to_formal_conjectures.py \
  --fc-repo ~/Github/OtherRepos/formal-conjectures \
  --bundle1-id PALOMAR-YYYY-MM-DD-NNNNNN \
  --bundle2-id PALOMAR-YYYY-MM-DD-MMMMMM \
  --skip-green22 --dry-run

# Apply PR 1 (--apply) on branch jshaffer/palomar-bundles-1-2, then apply PR 2 on branch jshaffer/colton-a111291-closure:
python3 -B pr_patches/apply_palomar_ids_to_formal_conjectures.py \
  --fc-repo ~/Github/OtherRepos/formal-conjectures \
  --bundle3-id PALOMAR-YYYY-MM-DD-KKKKKK \
  --apply
```

---

## 3. Complete Verified Crosswalk (`59` Declarations)

| Bundle | Module | Upstream `FormalConjectures` File | Verified Full Declaration Name |
|---|---|---|---|
| Bundle 1 (Pure Discrete) | `AgohGiuga` | `FormalConjectures/Wikipedia/AgohGiuga.lean` | `AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga` |
| Bundle 1 (Pure Discrete) | `ClaudesCycles` | `FormalConjectures/Paper/ClaudesCycles.lean` | `ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2` |
| Bundle 1 (Pure Discrete) | `Erdos1008` | `FormalConjectures/ErdosProblems/1008.lean` | `Erdos1008.erdos_1008.variants.folkman` |
| Bundle 1 (Pure Discrete) | `Erdos1189` | `FormalConjectures/ErdosProblems/1189.lean` | `Erdos1189.erdos_1189.variants.simpson` |
| Bundle 1 (Pure Discrete) | `Erdos138` | `FormalConjectures/ErdosProblems/138.lean` | `Erdos138.monoAP_guarantee_set_nonempty` |
| Bundle 1 (Pure Discrete) | `Erdos150` | `FormalConjectures/ErdosProblems/150.lean` | `Erdos150.erdos_150.variants.seymour` |
| Bundle 1 (Pure Discrete) | `Erdos150` | `FormalConjectures/ErdosProblems/150.lean` | `Erdos150.erdos_150.variants.erdos_nesetril` |
| Bundle 1 (Pure Discrete) | `Erdos151` | `FormalConjectures/ErdosProblems/151.lean` | `Erdos151.erdos_151.variants.cliqueFree_three` |
| Bundle 1 (Pure Discrete) | `Erdos151` | `FormalConjectures/ErdosProblems/151.lean` | `Erdos151.erdos_151.variants.sqrt_bound` |
| Bundle 1 (Pure Discrete) | `Erdos23` | `FormalConjectures/ErdosProblems/23.lean` | `Erdos23.erdos_23.variants.n5_tight` |
| Bundle 1 (Pure Discrete) | `Erdos273` | `FormalConjectures/ErdosProblems/273.lean` | `Erdos273.erdos_273.variants.three` |
| Bundle 1 (Pure Discrete) | `Erdos291` | `FormalConjectures/ErdosProblems/291.lean` | `Erdos291.erdos_291.parts.ii` |
| Bundle 1 (Pure Discrete) | `Erdos292` | `FormalConjectures/ErdosProblems/292.lean` | `Erdos292.erdos_292.variants.mul` |
| Bundle 1 (Pure Discrete) | `Erdos292` | `FormalConjectures/ErdosProblems/292.lean` | `Erdos292.erdos_292.variants.prime_pow` |
| Bundle 1 (Pure Discrete) | `Erdos292` | `FormalConjectures/ErdosProblems/292.lean` | `Erdos292.erdos_292.variants.two_mul` |
| Bundle 1 (Pure Discrete) | `Erdos602` | `FormalConjectures/ErdosProblems/602.lean` | `Erdos602.erdos_602.variants.countable_index` |
| Bundle 1 (Pure Discrete) | `Erdos629` | `FormalConjectures/ErdosProblems/629.lean` | `Erdos629.erdos_629.variants.n_two` |
| Bundle 1 (Pure Discrete) | `Erdos723` | `FormalConjectures/ErdosProblems/723.lean` | `Erdos723.erdos_723.variants.prime_power_is_projplane_order` |
| Bundle 1 (Pure Discrete) | `Erdos778` | `FormalConjectures/ErdosProblems/778.lean` | `Erdos778.erdos_778.variants.clique_succ` |
| Bundle 1 (Pure Discrete) | `Erdos934` | `FormalConjectures/ErdosProblems/934.lean` | `Erdos934.erdos_934.variants.h_one` |
| Bundle 1 (Pure Discrete) | `Erdos934` | `FormalConjectures/ErdosProblems/934.lean` | `Erdos934.erdos_934.variants.h_two` |
| Bundle 1 (Pure Discrete) | `EswarathasanLevineConjecture` | `FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean` | `EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset` |
| Bundle 1 (Pure Discrete) | `Green22` | `FormalConjectures/GreensOpenProblems/22.lean` | `Green22.green_22.variants.lower_nine` |
| Bundle 1 (Pure Discrete) | `Mersenne` | `FormalConjectures/Wikipedia/Mersenne.lean` | `Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne` |
| Bundle 1 (Pure Discrete) | `OeisA100478` | `FormalConjectures/OEIS/100478.lean` | `OeisA100478.conjecture` |
| Bundle 1 (Pure Discrete) | `RamseyNumbers` | `FormalConjectures/Wikipedia/RamseyNumbers.lean` | `RamseyNumbers.ramsey_number_three_three` |
| Bundle 1 (Pure Discrete) | `RamseyNumbers` | `FormalConjectures/Wikipedia/RamseyNumbers.lean` | `RamseyNumbers.ramsey_number_three_four` |
| Bundle 1 (Pure Discrete) | `RamseyNumbers` | `FormalConjectures/Wikipedia/RamseyNumbers.lean` | `RamseyNumbers.ramsey_number_three_five` |
| Bundle 1 (Pure Discrete) | `RamseyNumbers` | `FormalConjectures/Wikipedia/RamseyNumbers.lean` | `RamseyNumbers.ramsey_number_four_four` |
| Bundle 1 (Pure Discrete) | `RowlandSequence` | `FormalConjectures/Wikipedia/RowlandSequence.lean` | `RowlandSequence.rowland_diff_eq_one_or_prime` |
| Bundle 1 (Pure Discrete) | `SeymourSecondNeighborhoodConjecture` | `FormalConjectures/Wikipedia/SeymourSecondNeighborhoodConjecture.lean` | `SeymourSecondNeighborhoodConjecture.seymour_second_neighborhood_conjecture.variants.tournament` |
| Bundle 1 (Pure Discrete) | `SumnerUniversalTournamentConjecture` | `FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean` | `SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp` |
| Bundle 2 (Analytic & Geometry) | `CramerConjecture` | `FormalConjectures/Wikipedia/CramerConjecture.lean` | `CramerConjecture.cramer_conjecture.variants.westzynthius` |
| Bundle 2 (Analytic & Geometry) | `Erdos1084` | `FormalConjectures/ErdosProblems/1084.lean` | `Erdos1084.erdos_1084.variants.easy_upper_d2` |
| Bundle 2 (Analytic & Geometry) | `Erdos1148` | `FormalConjectures/ErdosProblems/1148.lean` | `Erdos1148.erdos_1148.variants.weaker` |
| Bundle 2 (Analytic & Geometry) | `Erdos1184` | `FormalConjectures/ErdosProblems/1184.lean` | `Erdos1184.erdos_1184.variants.upper` |
| Bundle 2 (Analytic & Geometry) | `Erdos1191` | `FormalConjectures/ErdosProblems/1191.lean` | `Erdos1191.erdos_1191.variants.liminf_le` |
| Bundle 2 (Analytic & Geometry) | `Erdos1194` | `FormalConjectures/ErdosProblems/1194.lean` | `Erdos1194.erdos_1194.variants.limsup_eq_top` |
| Bundle 2 (Analytic & Geometry) | `Erdos1201` | `FormalConjectures/ErdosProblems/1201.lean` | `Erdos1201.erdos_1201.variants.epsilon_half` |
| Bundle 2 (Analytic & Geometry) | `Erdos133` | `FormalConjectures/ErdosProblems/133.lean` | `Erdos133.erdos_133.variants.lower_bound` |
| Bundle 2 (Analytic & Geometry) | `Erdos156` | `FormalConjectures/ErdosProblems/156.lean` | `Erdos156.erdos_156.variants.greedy_lower_bound` |
| Bundle 2 (Analytic & Geometry) | `Erdos173` | `FormalConjectures/ErdosProblems/173.lean` | `Erdos173.erdos_173.variants.equilateral_exception` |
| Bundle 2 (Analytic & Geometry) | `Erdos174` | `FormalConjectures/ErdosProblems/174.lean` | `Erdos174.erdos_174.variants.spherical` |
| Bundle 2 (Analytic & Geometry) | `Erdos30` | `FormalConjectures/ErdosProblems/30.lean` | `Erdos30.erdos_30.variants.erdos_turan` |
| Bundle 2 (Analytic & Geometry) | `Erdos318` | `FormalConjectures/ErdosProblems/318.lean` | `Erdos318.erdos_318.variants.contain_single_even` |
| Bundle 2 (Analytic & Geometry) | `Erdos318` | `FormalConjectures/ErdosProblems/318.lean` | `Erdos318.erdos_318.parts.i` |
| Bundle 2 (Analytic & Geometry) | `Erdos367` | `FormalConjectures/ErdosProblems/367.lean` | `Erdos367.erdos_367.parts.ii` |
| Bundle 2 (Analytic & Geometry) | `Erdos367` | `FormalConjectures/ErdosProblems/367.lean` | `Erdos367.erdos_367.variants.k_le_two` |
| Bundle 2 (Analytic & Geometry) | `Erdos367` | `FormalConjectures/ErdosProblems/367.lean` | `Erdos367.erdos_367.variants.k_ge_three_lower` |
| Bundle 2 (Analytic & Geometry) | `Erdos499` | `FormalConjectures/ErdosProblems/499.lean` | `Erdos499.erdos_499.variants.one_le` |
| Bundle 2 (Analytic & Geometry) | `Erdos669` | `FormalConjectures/ErdosProblems/669.lean` | `Erdos669.erdos_669.variants.k_two` |
| Bundle 2 (Analytic & Geometry) | `Erdos712` | `FormalConjectures/ErdosProblems/712.lean` | `Erdos712.erdos_712.variants.graph_case` |
| Bundle 2 (Analytic & Geometry) | `Erdos712` | `FormalConjectures/ErdosProblems/712.lean` | `Erdos712.erdos_712.variants.graph_case_div_sq` |
| Bundle 2 (Analytic & Geometry) | `Erdos802` | `FormalConjectures/ErdosProblems/802.lean` | `Erdos802.erdos_802.variants.r_eq_three` |
| Bundle 2 (Analytic & Geometry) | `Erdos818` | `FormalConjectures/ErdosProblems/818.lean` | `Erdos818.erdos_818.variants.solymosi` |
| Bundle 2 (Analytic & Geometry) | `Erdos833` | `FormalConjectures/ErdosProblems/833.lean` | `Erdos833.erdos_833` |
| Bundle 2 (Analytic & Geometry) | `OeisA226163` | `FormalConjectures/OEIS/226163.lean` | `OeisA226163.conjecture` |
| Bundle 3 (Colton OEIS A111291) | `OeisA111291` | `FormalConjectures/OEIS/111291.lean` | `OeisA111291.colton_conjecture` |
| Bundle 3 (Colton OEIS A111291) | `OeisA111291` | `FormalConjectures/OEIS/111291.lean` | `OeisA111291.conjecture` |
