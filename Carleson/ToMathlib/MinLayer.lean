import VerifiedAgora.tagger
/-
Copyright (c) 2024 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan, Joachim Breitner
-/
import Mathlib.Order.KrullDimension

/-!
# Minimal and maximal layers of a set

This file defines `Set.minLayer` and `Set.maxLayer` as the sets obtained from iterated application
of `Minimal`/`Maximal` on a set, excluding earlier layers.

## Main declarations

* `Set.minLayer` (`Set.maxLayer`): the `n`th minimal (maximal) layer of the given set `A`.
* `Set.pairwiseDisjoint_minLayer` (`Set.pairwiseDisjoint_maxLayer`),
  `Set.isAntichain_minLayer` (`Set.isAntichain_maxLayer`):
  minimal (maximal) layers are pairwise disjoint antichains.
* `Set.iUnion_minLayer_iff_bounded_series`: if the length of `LTSeries` in `A` is bounded,
  `A` equals the union of its `minLayer`s up to `n`.
-/

-- Upstreaming status: the file generally looks useful and should go into mathlib;
-- the code can probably be polished and golfed more

namespace Set

variable {α : Type*} [PartialOrder α]

/-- The `n`th minimal layer of `A`. -/
/-- The `n`th minimal layer of `A`. -/
def minLayer (A : Set α) (n : ℕ) : Set α := by sorry


/-- The `n`th maximal layer of `A`. -/
/-- The `n`th maximal layer of `A`. -/
def maxLayer (A : Set α) (n : ℕ) : Set α := by sorry


/-- The elements above `A`'s `n` minimal layers. -/
/-- The elements above `A`'s `n` minimal layers. -/
def layersAbove (A : Set α) (n : ℕ) : Set α := by sorry


/-- The elements below `A`'s `n` maximal layers. -/
def layersBelow (A : Set α) (n : ℕ) : Set α :=
  A \ ⋃ (k ≤ n), A.maxLayer k

variable {A : Set α} {m n : ℕ} {a : α}

@[target] lemma maxLayer_def : A.maxLayer n = {a | Maximal (· ∈ A \ ⋃ (k < n), A.maxLayer k) a} := by
  sorry


@[target] lemma minLayer_subset : A.minLayer n ⊆ A :=
  calc
    _ ⊆ A \ ⋃ (k < n), A.minLayer k := by
      sorry


@[target] lemma maxLayer_subset : A.maxLayer n ⊆ A := by sorry


@[target] lemma layersAbove_subset : A.layersAbove n ⊆ A := by sorry


@[target] lemma layersBelow_subset : A.layersBelow n ⊆ A := by sorry

@[target] lemma minLayer_zero : A.minLayer 0 = {a | Minimal (· ∈ A) a} := by sorry


lemma maxLayer_zero : A.maxLayer 0 = {a | Maximal (· ∈ A) a} := by rw [maxLayer_def]; simp

@[target] lemma disjoint_minLayer_of_ne (h : m ≠ n) : Disjoint (A.minLayer m) (A.minLayer n) := by
  sorry


lemma disjoint_maxLayer_of_ne (h : m ≠ n) : Disjoint (A.maxLayer m) (A.maxLayer n) :=
  disjoint_minLayer_of_ne h

@[target] lemma pairwiseDisjoint_minLayer : univ.PairwiseDisjoint A.minLayer := by sorry


@[target] lemma pairwiseDisjoint_maxLayer : univ.PairwiseDisjoint A.maxLayer := by sorry


@[target] lemma isAntichain_minLayer : IsAntichain (· ≤ ·) (A.minLayer n) := by
  sorry


@[target] lemma isAntichain_maxLayer : IsAntichain (· ≤ ·) (A.maxLayer n) := by
  sorry


@[target] lemma exists_le_in_minLayer_of_le (ha : a ∈ A.minLayer n) (hm : m ≤ n) :
    ∃ c ∈ A.minLayer m, c ≤ a := by
  sorry


lemma exists_le_in_maxLayer_of_le (ha : a ∈ A.maxLayer n) (hm : m ≤ n) :
    ∃ c ∈ A.maxLayer m, a ≤ c := exists_le_in_minLayer_of_le (α := αᵒᵈ) ha hm

open Order

-- XXX: is this in mathlib already/can it also be removed?
@[target] lemma subtype_mk_minimal_iff (α : Type*) [Preorder α]
    (s : Set α) (t : Set s) (x : α) (hx : x ∈ s) :
    Minimal (· ∈ t) (⟨x, hx⟩ : s) ↔ Minimal (fun y ↦ ∃ h, y ∈ s ∧ ⟨y, h⟩ ∈ t) x := by
  sorry


/-- `A.minLayer n` comprises exactly `A`'s elements of height `n`. -/
/-- `A.minLayer n` comprises exactly `A`'s elements of height `n`. -/
@[target] lemma minLayer_eq_setOf_height : A.minLayer n = {x | ∃ hx : x ∈ A, height (⟨x, hx⟩ : A) = n} := by
  sorry


@[target] lemma iUnion_lt_minLayer_iff_bounded_series :
    ⋃ (k < n), A.minLayer k = A ↔ ∀ p : LTSeries A, p.length < n := by
  sorry


/-- `A` equals the union of its `minLayer`s up to `n` iff
all `LTSeries` in `A` have length at most `n`. -/
/-- `A` equals the union of its `minLayer`s up to `n` iff
all `LTSeries` in `A` have length at most `n`. -/
@[target] lemma iUnion_minLayer_iff_bounded_series :
    ⋃ (k ≤ n), A.minLayer k = A ↔ ∀ p : LTSeries A, p.length ≤ n := by
  sorry


variable [Fintype α]

@[target] lemma exists_le_in_layersAbove_of_le (ha : a ∈ A.layersAbove n) (hm : m ≤ n) :
    ∃ c ∈ A.minLayer m, c ≤ a := by
  sorry

  classical
  have ma : a ∈ A \ ⋃ (l' < n), A.minLayer l' := by
    simp only [layersAbove, mem_diff, mem_iUnion, exists_prop, not_exists, not_and] at ha ⊢
    exact ⟨ha.1, fun l' hl' h ↦ ha.2 l' hl'.le h⟩
  let C : Finset α :=
    (A.toFinset \ (Finset.range n).biUnion fun l ↦ (A.minLayer l).toFinset).filter (· ≤ a)
  have Cn : C.Nonempty := by use a; simp_all [C]
  obtain ⟨a', ma', mina'⟩ := C.exists_minimal Cn
  simp_rw [C, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_range, not_exists,
    not_and, mem_toFinset] at ma' mina'
  conv at mina' => enter [x]; rw [and_imp]
  have ma'₁ : a' ∈ A.minLayer n := by
    rw [minLayer, mem_setOf, minimal_iff]
    simp_rw [mem_diff, mem_iUnion, exists_prop, not_exists, not_and]
    exact ⟨ma'.1, fun y hy ly ↦ le_antisymm (mina' hy (ly.trans ma'.2) ly) ly⟩
  obtain ⟨c, mc, lc⟩ := exists_le_in_minLayer_of_le ma'₁ hm
  use c, mc, lc.trans ma'.2

@[target] lemma exists_le_in_layersBelow_of_le (ha : a ∈ A.layersBelow n) (hm : m ≤ n) :
    ∃ c ∈ A.maxLayer m, a ≤ c := by sorry


end Set
