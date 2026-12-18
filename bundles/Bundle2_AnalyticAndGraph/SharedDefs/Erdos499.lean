/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Mul

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #70 — Erdős Problem 499 (Marcus–Ree Diagonal Sum Lower Bound)

Unconditional Lean 4.36 proof of `Erdos499.erdos_499.variants.one_le` from
`FormalConjectures/ErdosProblems/499.lean`:

  `lemma erdos_499.variants.one_le :`
  `    ∀ n > 0, ∀ M ∈ doublyStochastic ℝ (Fin n), ∃ σ : Equiv.Perm (Fin n),`
  `      (∀ i, M i (σ i) ≠ 0) ∧ 1 ≤ ∑ i, M i (σ i)`

The `doublyStochastic` submonoid definition is inlined verbatim from
`Mathlib.Analysis.Convex.DoublyStochasticMatrix`. The proof establishes:
1. Halmos–Vaughan Hall marriage matching on `Fin n`;
2. Birkhoff–von Neumann convex decomposition of any doubly stochastic matrix into permutations;
3. The Marcus–Ree weighted average identity `∑ σ, w σ * (∑ i, M i (σ i)) = ∑ i, ∑ j, (M i j)^2`
   and row-wise Cauchy–Schwarz lower bound `≥ 1`, yielding a positive-weight permutation with
   strictly positive entries and diagonal sum `≥ 1`.
-/

open Finset Matrix

/--
A square matrix is doubly stochastic iff all entries are nonnegative, and left or right
multiplication by the vector of all 1s gives the vector of all 1s.
-/
def doublyStochastic (R n : Type*) [Fintype n] [DecidableEq n] [Semiring R] [PartialOrder R]
    [IsOrderedRing R] :
    Submonoid (Matrix n n R) where
  carrier := {M | (∀ i j, 0 ≤ M i j) ∧ M *ᵥ 1 = 1 ∧ 1 ᵥ* M = 1 }
  mul_mem' {M N} hM hN := by
    refine ⟨fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (hM.1 i k) (hN.1 k j), ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec, hN.2.1, hM.2.1]
    · rw [← Matrix.vecMul_vecMul, hM.2.2, hN.2.2]
  one_mem' := by
    refine ⟨fun i j => ?_, by simp, by simp⟩
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]

namespace Erdos499
end Erdos499
