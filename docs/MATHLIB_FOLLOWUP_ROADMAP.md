# Mathlib4 Follow-Up Contribution Note — `#172` Friendship / Windmill / SRG & Greenfield Landmarks

**Recorded:** `2026-12-18` · **Author:** `Jesse J. Shaffer I`  
**Status:** Queued **after** `EFT-FormalConjectures-Proofs` (`Bundles 1–3` + `PR 0`) ship  
**Source Module (Read-Only):** [`ExactFlickerTheorem/Goldbach/Research/AdditionalProofs/PegBoard172_FriendshipTheoremErdosRenyiSos.lean`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/AdditionalProofs/PegBoard172_FriendshipTheoremErdosRenyiSos.lean) (`881` lines, pure `ℕ/ℤ/ℚ`, `0` `ℝ/ℂ`)

---

## 1. Exact Preflight Audit of `#172` Against Full `mathlib4` (`Mathlib/` + `Archive/` + `Counterexamples/`)

A full-tree declaration scan across `mathlib4` (`8f0b06a5e5`) revealed an important distinction between what already exists in `Archive/` vs. what is genuinely missing from `Mathlib/` and `Archive/`:

1. **Already in `Archive/` (Do Not Duplicate):**
   - `Archive/Wiedijk100Theorems/FriendshipGraphs.lean` (`339`L) proves the base `Theorems100.friendship_theorem : Friendship G → ExistsPolitician G` using `ZMod p` characteristic polynomials.
2. **Genuinely Missing From Both `Mathlib/` and `Archive/` (`0` Hits Repo-Wide — Direct `#172` PR Scope):**
   - **Gap 1 — Windmill Graph Construction & Full Windmill Classification (`windmill` → `0` hits):**
     - `FriendshipGraphs.lean` stops at `ExistsPolitician G`; it neither defines the **Windmill Graph** $Wd(2, m) = K_1 \vee m K_2$ (already formalized in our `#172` lines `805–881`: `windmillGraph`, `windmillGraph_card`, `windmillGraph_isFriendship`, `windmillGraph_hasPolitician`) nor proves the **iff classification** (*a finite nonempty simple graph satisfies `Friendship G` iff removing its politician yields a 1-regular matching, i.e., `Nonempty (G ≃g windmillGraph m)`*).
   - **Gap 2 — Strongly Regular Graph (`srg(n, k, 1, 1)`) Rational Trace / Eigenvalue Integrality (`Mathlib/Combinatorics/SimpleGraph/StronglyRegular.lean`):**
     - `StronglyRegular.lean` currently stops at line `206` (`IsSRGWith.matrix_eq`: $A^2 = k I + \ell A + \mu (J - I - A)$) and has **zero** spectral/trace multiplicity exclusions!
     - Our `#172` lines `240–780` prove the **100% pure-`ℚ` trace/eigenspace exclusion** (`A * A = (k - 1) • 1 + J` and `trace A = 0` on `∑ x_v = 0` forces `k = 2` without needing `ℝ`, `ℂ`, or algebraic closure). Refactoring that onto `SimpleGraph.IsSRGWith G n k 1 1` (and the general SRG rational eigenvalue-multiplicity integrality theorem) adds reusable core library power directly to `Mathlib/Combinatorics/SimpleGraph/StronglyRegular.lean` (right next to `Wanted/Combinatorics/SimpleGraph/StronglyRegular.lean`!).

---

## 2. Companion `100%` Greenfield Backup Targets (`12` Landmarks — `0` Hits Across `Mathlib/` + `Archive/` + `Counterexamples/`)

Verified `0` occurrences anywhere in `mathlib4` (`Mathlib/`, `Archive/`, `Counterexamples/`), including **all 4 brand-new `v3.88.0` Sprint `#37` closures (`#181–#184`, `0 Classical.choose`)**:

| Peg ID | Theorem | Target `Mathlib/` Location | EFT Source Lines |
|---|---|---|---|
| **`#184`** *(v3.88.0)* | **Menger's Connectivity Duality (`A–B` vertex, `s–t` vertex, `s–t` edge, `0 Classical.choose`)** | `Mathlib/Combinatorics/SimpleGraph/Connectivity/Menger.lean` | `898L` (`PegBoard184_MengerGraphConnectivityDuality.lean`) |
| **`#183`** *(v3.88.0)* | **Lindström–Gessel–Viennot Lemma (`CommRing R` incl. char `2`, computable `lgvInvolution`)** | `Mathlib/Combinatorics/Enumerative/LindstromGesselViennot.lean` | `844L` (`PegBoard183_LindstromGesselViennotLemma.lean`) |
| **`#182`** *(v3.88.0)* | **Multicolor `k`-Uniform Hypergraph Ramsey (1930) & Erdős–Szekeres Graph Bound (1935)** | `Mathlib/Combinatorics/SimpleGraph/Ramsey.lean` / `SetFamily/Ramsey.lean` | `363L` (`PegBoard182_RamseyHypergraphAndErdosSzekeresBound.lean`) |
| **`#181`** *(v3.88.0)* | **Majumdar (1953) Non-Uniform Fisher & Classical Fisher BIBD Inequality (`b ≥ v`)** | `Mathlib/Combinatorics/SetFamily/FisherInequality.lean` | `326L` (`PegBoard181_FisherMajumdarNonUniformInequality.lean`) |
| **`#179`** | **Bondy–Chvátal Closure, Ore's Theorem & Dirac's Theorem** | `Mathlib/Combinatorics/SimpleGraph/Hamiltonian.lean` *(currently has `IsHamiltonian` def only)* | `644L` (`PegBoard179_DiracOreBondyChvatalHamiltonian.lean`) |
| **`#171`** | **Brooks' Vertex-Coloring Theorem (`χ(G) ≤ Δ(G)`)** | `Mathlib/Combinatorics/SimpleGraph/Coloring/Brooks.lean` | `898L` (`PegBoard171_BrooksVertexColoringTheorem.lean`) |
| **`#170`** | **Vizing's Edge-Coloring Theorem (`χ'(G) ≤ Δ(G) + 1`)** | `Mathlib/Combinatorics/SimpleGraph/Coloring/Vizing.lean` | `887L` (`PegBoard170_VizingEdgeColoringTheorem.lean`) |
| **`#165`** | **Dilworth's Poset Chain/Antichain Min-Max Theorem** | `Mathlib/Order/Antichain/Dilworth.lean` | `374L` (`PegBoard165_DilworthPosetChainAntichain.lean`) |
| **`#164+`** | **General $K_{s,t}$-Free Kővári–Sós–Turán Theorem** | `Mathlib/Combinatorics/SimpleGraph/Extremal/KovariSosTuran.lean` | `PegBoard164_Upgrade_*` |
| **`#178`** | **Frankl–Wilson & Ray-Chaudhuri–Wilson Intersection Theorems** | `Mathlib/Combinatorics/SetFamily/FranklWilson.lean` | `353L` (`PegBoard178_FranklWilsonModularIntersection.lean`) |
| **`#176`** | **Cayley's $n^{n-2}$ Tree Formula & Prüfer Bijection** | `Mathlib/Combinatorics/SimpleGraph/Acyclic/Prufer.lean` | `815L` (`PegBoard176_CayleyTreeFormulaPruferBijection.lean`) |
| **`#175`** | **De Bruijn–Erdős Finite Incidence Theorem** | `Mathlib/Combinatorics/Configuration/DeBruijnErdos.lean` | `466L` (`PegBoard175_DeBruijnErdosIncidenceTheorem.lean`) |

*(Note: `#162` Erdős–Ko–Rado is already in `Mathlib/Combinatorics/KatonaCircle.lean`, and `#163` Erdős–Szekeres is already in `Archive/Wiedijk100Theorems/AscendingDescendingSequences.lean` — do not submit those two.)*

---

## 3. Concrete `#172` Mathlib PR Split (2 Bite-Sized `< 250`-Line PRs)

When ready to open the `#172` Mathlib PRs:
1. **Mathlib PR A (`~180L`):** `feat(Combinatorics/SimpleGraph): windmill graphs and iff characterization of friendship graphs` — adds `SimpleGraph.windmillGraph` and upgrades `Archive/Wiedijk100Theorems/FriendshipGraphs.lean` from `ExistsPolitician G` to the complete structural equivalence `Friendship G ↔ ∃ m, Nonempty (G ≃g windmillGraph m)`.
2. **Mathlib PR B (`~220L`):** `feat(Combinatorics/SimpleGraph/StronglyRegular): pure-Q trace integrality and nonexistence of srg(n, k, 1, 1) for k > 2` — ports `#172`'s pure-`ℚ` zero-sum hyperplane trace decomposition directly onto `SimpleGraph.IsSRGWith`.
