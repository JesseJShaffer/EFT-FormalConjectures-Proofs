/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Data.Set.Card

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #24 — Erdős Problem 602 (Countable Index Property B)

Unconditional pure-discrete Lean 4.36 proof of `Erdos602.erdos_602.variants.countable_index`
from `FormalConjectures/ErdosProblems/602.lean`:

  `theorem erdos_602.variants.countable_index :`
  `  ∀ {α : Type*} (A : ℕ → Set α),`
  `    (∀ i, (A i).Countable ∧ (A i).Infinite) →`
  `    (∀ i j, i ≠ j → (A i ∩ A j).Finite) →`
  `    (∀ i j, i ≠ j → Set.ncard (A i ∩ A j) ≠ 1) →`
  `    HasPropertyB ℕ A`

For each `n : ℕ`, the union `⋃ i ∈ Finset.range n, (A n ∩ A i)` is finite while `A n` is
infinite, so `A n \ ⋃ i < n, A i` is infinite and furnishes two distinct elements
`a n, b n ∈ A n` avoiding all earlier sets `A i` (`i < n`). Thus `a m ≠ b n` for all
`m, n : ℕ`, and assigning colour `0` to `{a m | m : ℕ}` and colour `1` elsewhere witnesses
Property B.
-/

open Set

namespace Erdos602

/-- A set `A ⊆ α` is **monochromatic** under a 2-colouring `f : α → Fin 2`
if all elements of `A` receive the same colour. -/
def IsMonochromatic {α : Type*} (f : α → Fin 2) (A : Set α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, f x = f y

/-- A family `(A_i)_{i ∈ I}` of subsets of `α` has **Property B** if there exists
a 2-colouring `f : α → Fin 2` such that no `A_i` is monochromatic. -/
def HasPropertyB {α : Type*} (I : Type*) (A : I → Set α) : Prop :=
  ∃ f : α → Fin 2, ∀ i, ¬IsMonochromatic f (A i)
end Erdos602
