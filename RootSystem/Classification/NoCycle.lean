/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import RootSystem.Classification.BoundLemma

/-!
# Excluding cycles in Dynkin graphs

This file proves that the Dynkin graph of a generalized Cartan
matrix whose associated symmetric matrix is positive definite
cannot contain a cycle of length at least three.

The proof constructs a nonzero nonnegative vector supported on
the vertices of a given cycle. Each vertex on the cycle has at
least two distinct neighbors on the cycle, so the neighbor bound
from `BoundLemma` implies that the associated quadratic form is
nonpositive. This contradicts positive definiteness.

## Main results:

* `no_cycle`: A generalized Cartan matrix with positive definite
  symmetrization has no cycle of length at least three in its
  Dynkin graph. The cycle is represented by an injective map
  from `Fin k` whose consecutive vertices are adjacent.

-/

variable {n : ℕ}

/-
A cycle of length ≥ 3 in a GCM with positive definite symmetrization is impossible.
    Here the cycle is given as an injective map `f : Fin k → Fin n` with `f i` adjacent to
    `f (i+1 mod k)` for all `i`.
-/
theorem no_cycle (C : Matrix (Fin n) (Fin n) ℤ)
    (hGCM : IsGeneralizedCartanMatrix C)
    (k : ℕ) (hk : 3 ≤ k) (f : Fin k ↪ Fin n)
    (hcycle : ∀ i : Fin k, C (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ≠ 0) :
    ¬(SymmMatrix C).PosDef := by
  -- Define the vector x such that x_i = 1 for all i in the cycle, and x_i = 0 elsewhere.
  let x : Fin n → ℝ := fun i => if ∃ j : Fin k, i = f j then 1 else 0
  have hx_ne : x ≠ 0 := by
    intro h
    have hx_at : x (f ⟨0, by omega⟩) = 1 := by simp [x]
    simp [h] at hx_at
  have hx_nn : ∀ i, (0 : ℝ) ≤ x i := by intro i; simp only [x]; split_ifs <;> norm_num
  have h_neighbor_bound : ∀ i, 0 < x i → 2 * x i ≤ ∑ j with j ∈ neighborSet C i, x j := by
    intro i hxi
    obtain ⟨r, hi_mem⟩ : ∃ r : Fin k, i = f r := by
      simp [x] at hxi
      split_ifs at hxi with hxi'
      <;> simp_all
    simp only [hi_mem, EmbeddingLike.apply_eq_iff_eq, exists_eq', ↓reduceIte, mul_one,
      Finset.subset_univ, Finset.filter_mem_eq_of_subset, Finset.sum_boole, Nat.ofNat_le_cast, x]
    let r₁ : Fin k := ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    let r₂ : Fin k := ⟨(r.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    have hr1_ne : r ≠ r₁ := by
      simp only [ne_eq, Fin.ext_iff, r₁]
      rw [Nat.mod_eq_ite]
      split_ifs
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · omega
    have hr2_ne : r ≠ r₂ := by
      simp only [ne_eq, Fin.ext_iff, r₂]
      rw [Nat.mod_eq_ite]
      split_ifs
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · omega
    have hr12_ne : r₁ ≠ r₂ := by
      simp only [ne_eq, Fin.mk.injEq, r₁, r₂]
      rw [Nat.mod_eq_ite]
      nth_rw 2 [Nat.mod_eq_ite]
      split_ifs
      <;> simp_all only [Order.add_one_le_iff, Fin.is_lt, Nat.sub_eq_zero_of_le, Nat.zero_mod]
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · omega
    rw [Finset.le_card_iff_exists_subset_card]
    use {f r₁, f r₂}
    split_ands
    · simp only [Finset.subset_iff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      forall_eq_or_imp, EmbeddingLike.apply_eq_iff_eq, exists_eq', and_true, forall_eq]
      split_ands
      · simp only [neighborSet, ne_eq, Finset.mem_filter, Finset.mem_univ,
        EmbeddingLike.apply_eq_iff_eq, true_and]
        exact ⟨hcycle r, hr1_ne⟩
      · simp only [neighborSet, ne_eq, Finset.mem_filter, Finset.mem_univ,
        EmbeddingLike.apply_eq_iff_eq, true_and]
        split_ands
        · rw [hGCM.vanish_symm]
          have : (r₂ + 1) % k = r := by
            simp only [Nat.mod_add_mod, r₂]
            rw [Nat.mod_eq_ite]
            split_ifs
            · rw [Nat.mod_eq_of_lt (by omega)]
              omega
            · omega
          simpa [this] using hcycle r₂
        · apply hr2_ne
    · simp [hr12_ne]
  have h_le := quadform_nonpos_of_neighbor_bound C hGCM x hx_nn h_neighbor_bound
  -- This contradicts positive definiteness
  intro hPD
  have h_pos := hPD.dotProduct_mulVec_pos hx_ne
  simp [star] at h_pos
  linarith
