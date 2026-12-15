/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import RootSystem.Cartan.Determinant
import RootSystem.Cartan.ExtendedCartan

/-!
# Determinants of affine Cartan matrices

This file computes the determinants of affine Cartan matrices of types
A, B, C, D, E, F, and G.

For the classical types, it establishes determinant formulas in terms of
the rank. For the exceptional types, it computes the determinants directly
or by reducing to determinants of smaller matrices.

In particular, the determinants of the affine Cartan matrices of types
E₆, E₇, E₈, F₄, and G₂ are shown to be zero. These results are used to
establish that affine Cartan matrices are not positive definite.

## Main results:

* `det_A_tilde`, `det_B_tilde`, `det_C_tilde`, `det_D_tilde`:
  Determinant formulas for affine Cartan matrices of classical types.
* `det_E_tilde₃`, `det_E_tilde₄`, `det_E_tilde₅`,
  `det_E_tilde₆`, `det_E_tilde₇`, `det_E_tilde₈`:
  Determinants of the auxiliary and affine matrices of exceptional type E.
* `det_F_tilde₄`, `det_G_tilde₂`:
  Determinants of the affine Cartan matrices of types F₄ and G₂.

-/

namespace CartanMatrix

open Matrix

section Preliminaries

lemma det_E_tilde₃ : E_tilde₃.det = 9 := by decide

lemma det_E_tilde₄ : E_tilde₄.det = 6 := by
  simp [E_tilde₄, det_A]

lemma det_E_tilde₅ : E_tilde₅.det = 3 := by
  rw [ind_det E_tilde₅ E_tilde₄ E_tilde₃ (-1) (-1)]
  · simp [det_E_tilde₄, det_E_tilde₃]
  · ext i j
    simp only [ind_matrix, E_tilde₅, E_tilde₄, A, Fin.castLT]
    fin_cases i
    <;> fin_cases j
    <;> decide
  · ext i j
    simp only [isTopLeftBlock, E_tilde₄, E_tilde₃, A]
    fin_cases i
    <;> fin_cases j
    <;> decide

end Preliminaries

theorem det_A_tilde (n : ℕ) : (A_tilde n).det =
    if n = 0 then 2
    else if n = 1 then 3
    else 0 := by
  by_cases h0 : n = 0
  · rw [h0]
    simp
  by_cases h1 : n = 1
  · rw [h1]
    decide
  · simp only [h0, h1, ite_false]
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    let v : Fin (n + 1) → ℤ := fun _ ↦ 1
    use v
    split_ands
    · apply ne_zero_of_eq_one rfl
    · ext i
      simp only [Matrix.mulVec, dotProduct, v, Pi.zero_apply]
      simp only [A_tilde]
      -- i < n なら ∑ x , (A n) i x に関する式
      -- 第 0 行目と第 n - 1 行目の各成分の合計が特殊
      by_cases hi : i.val < n
      <;> simp only [Fin.val_eq_zero_iff, Int.reduceNeg, of_apply, mul_one]
      · by_cases hi' : i.val = 0
        <;> by_cases hi'' : i.val = n - 1
        <;> simp only [Int.reduceNeg, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt, and_true,
          Fin.castSucc_ne_last, not_false_eq_true, Fin.castLT_eq_castPred, Fin.castPred_castSucc,
          Finset.sum_dite_irrel, Fin.val_last, lt_self_iff_false, and_false, ↓reduceDIte,
          Fin.last_eq_zero_iff]
        · -- i = 0 ∧ i = n - 1
          omega
        · -- i = 0
          rcases n with ( _ | _ | n )
          <;> simp_all [Fin.sum_univ_succ, A, Fin.castLT, Fin.succ]
        · -- i = n - 1
          simp only [A, Int.reduceNeg, Fin.castLT, of_apply]
          rcases n with ( _ | _ | n )
          -- <;> simp_all? [Fin.ext_iff]
          · contradiction
          · contradiction
          simp only [hi'', add_tsub_cancel_right, lt_add_iff_pos_right, Order.lt_one_iff,
            ↓reduceDIte, Nat.add_right_cancel_iff, Int.reduceNeg, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, and_self, Nat.left_eq_add, Nat.add_eq_left, or_false, or_true, ↓reduceIte]
          rw [Finset.sum_ite]
          norm_num
          rw [Finset.sum_eq_single ⟨n, by linarith⟩]
          <;> norm_num
          · split_ifs
            · grind
            · ring_nf
              simp only [Int.reduceNeg, neg_add_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, right_eq_mul₀, Nat.cast_eq_one]
              rw [Finset.card_eq_one]
              use ⟨n + 1, by omega⟩
              grind
          · grind
        · -- i ≠ 0 ∧ i ≠ n - 1 のときは各成分の和が 0
          split_ifs
          · grind
          · grind
          · simp only [A, Int.reduceNeg, Fin.castLT, of_apply, add_zero]
            simp only [Int.reduceNeg, Finset.sum_ite, Finset.sum_const, Int.nsmul_eq_mul, not_or]
            norm_num
            rw [add_comm, neg_add_eq_zero]
            rw [Finset.card_eq_two.mpr]
            · simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                right_eq_mul₀, Nat.cast_eq_one, Finset.card_eq_one]
              use ⟨i, by omega⟩
              grind
            · use ⟨i + 1, by omega⟩, ⟨i - 1, by omega⟩
              grind
      · have hi' : i = n := by omega
        simp only [hi', lt_self_iff_false, false_and, ↓reduceDIte, and_true, Int.reduceNeg]
        simp only [Int.reduceNeg, Finset.sum_ite, Finset.sum_const, Int.nsmul_eq_mul,
          not_or, not_and]
        norm_num
        rw [add_comm, neg_add_eq_zero]
        rw [Finset.card_eq_two.mpr]
        · simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, right_eq_mul₀,
          Nat.cast_eq_one, Finset.card_eq_one]
          use i
          grind
        · use ⟨0, by omega ⟩, ⟨ n - 1, by omega ⟩
          grind


theorem det_B_tilde (n : ℕ) : (B_tilde n).det =
  if n = 0 ∨ n = 1 then 2
  else if n = 2 then 4
  else 0 :=
    Nat.strong_induction_on n fun n ih => by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have h1 := ih (n) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
      have h2 := ih (n+1) (Nat.lt_succ_self _)
      by_cases hn0 : n = 0
      · rw [hn0]
        decide
      · rw [ind_det (B_tilde (n + 1 + 1)) (D_rev (n + 1 + 1)) (D_rev (n + 1)) (-1) (-2)]
        · simp [D_rev_eq, det_rev, det_D]
          omega
        · ext i j
          simp [ind_matrix, B_tilde, D_rev, Fin.castLT]
        · rw [D_rev_isTopLeftBlock]

theorem det_C_tilde (n : ℕ) : (C_tilde n).det =
  if n = 0 ∨ n = 1 then 2
  else 0 :=
    Nat.strong_induction_on n fun n ih => by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have h1 := ih (n) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
      have h2 := ih (n+1) (Nat.lt_succ_self _)
      by_cases hn0 : n = 0
      · rw [hn0]
        decide
      · rw [ind_det (C_tilde (n + 1 + 1)) (rev (C (n + 1 + 1))) (rev (C (n + 1))) (-2) (-1)]
        · simp [det_rev, det_C]
        · ext i j
          simp [ind_matrix, C_tilde, C, Fin.castLT]
        · ext i j
          simp [isTopLeftBlock, rev, C]
          grind

theorem det_D_tilde (n : ℕ) : (D_tilde n).det =
  if n = 0 then 2
  else if n = 1 then 3
  else if n = 2 ∨ n = 3 then 4
  else if n = 4 then 8
  else 0 :=
    Nat.strong_induction_on n fun n ih => by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have h1 := ih (n) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
      have h2 := ih (n+1) (Nat.lt_succ_self _)
      by_cases hn0 : n = 0
      · rw [hn0]
        decide
      by_cases hn1 : n = 1
      · rw [hn1]
        decide
      by_cases hn2 : n = 2
      · rw [hn2]
        have : D_tilde 4 =
            (Matrix.fromBlocks
              (Matrix.of fun _ _ => (2 : ℤ))
              (0 : Matrix (Fin 1) (Fin 4) ℤ)
              (0 : Matrix (Fin 4) (Fin 1) ℤ)
              (D_rev 4)).reindex
              (finSumFinEquiv (m := 1) (n := 4)) (finSumFinEquiv (m := 1) (n := 4)) := by
          ext i j
          fin_cases i
          <;> fin_cases j
          <;> decide
        simp [this, D_rev_eq, det_rev, det_D]
      · rw [ind_det (D_tilde (n + 1 + 1)) (D_tilde_remove_last (n + 1 + 1) (by omega))
            ((D_tilde_remove_last_two (n + 1)).reindex
              (finSumFinEquiv (m := n) (n := 1)) (finSumFinEquiv (m := n) (n := 1)))
            (-1) (-1)]
        · simp only [det_D_tilde_remove_last, Int.reduceNeg, mul_neg, mul_one, neg_neg,
          reindex_apply, det_submatrix_equiv_self, one_mul, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, and_self, ↓reduceIte, Nat.add_eq_right, Nat.reduceEqDiff]
          change 2 * (D (n + 1 + 1)).det - (D_tilde_remove_last_two (n + 1)).det = _
          rw [det_D_tilde_remove_last_two (n + 1)]
          simp only [det_D]
          omega
        · ext i j
          simp only [D_tilde, Nat.reduceSubDiff, Fin.castLT, Nat.add_right_cancel_iff,
            Nat.reduceEqDiff, Int.reduceNeg, of_apply, ind_matrix, Order.lt_add_one_iff,
            D_tilde_remove_last, add_tsub_cancel_right, reindex_apply, Equiv.symm_swap,
            submatrix_apply, Equiv.swap_apply_def, Fin.mk.injEq]
          by_cases hi : i < n
          · have hi' : i ≤ n + 1 := by omega
            by_cases hj : j < n
            · have hj' : j ≤ n + 1 := by omega
              simp [hi, hj, hi', hj']
              grind
            · have hj' : j = n ∨ j = n + 1 ∨ j = n + 2 := by omega
              rcases hj' with (hj' | hj' | hj')
              <;> simp [hi, hi', hj', D_rev]
              <;> grind
          · have hi' : i = n ∨ i = n + 1 ∨ i = n + 2 := by omega
            rcases hi' with (hi' | hi' | hi')
            <;> simp [hi', D_rev]
            <;> grind
        · ext i j
          simp [isTopLeftBlock, D_tilde_remove_last, D_tilde_remove_last_two]
          simp [Equiv.swap_apply_def, finSumFinEquiv]
          simp [Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.addCases, Fin.castLT]
          rcases i with ⟨i, hi⟩
          rcases j with ⟨j, hj⟩
          have hni1 : ¬i = n + 1 := by omega
          have hni2 : ¬n + 1 + 1 = i := by omega
          have hnj1 : ¬j = n + 1 := by omega
          have hnj2 : ¬n + 1 + 1 = j := by omega
          by_cases hi : i < n
          <;> by_cases hj : j < n
          · have hni0 : ¬i = n := by omega
            have hnj0 : ¬j = n := by omega
            simp [hi, hj, hni0, hni1, hnj0, hnj1, D_rev]
          · have hni0 : ¬i = n := by omega
            have hnj0 : j = n := by omega
            simp [hi, hni0, hni1, hnj0, D_rev]
            simp [hn0, hn1, hni2]
          · have hni0 : i = n := by omega
            have hnj0 : ¬j = n := by omega
            have hnj1' : ¬n + 1 = j := by omega
            simp [hj, hni0, hnj1, hnj0, D_rev]
            simp [hn0, hn1, hnj1', hnj2]
          · have hni0 : i = n := by omega
            have hnj0 : j = n := by omega
            simp [hni0, hnj0, D_rev]

theorem det_E_tilde₆ : (E_tilde₆).det = 0 := by
  rw [ind_det E_tilde₆ E_tilde₅ E_tilde₄ (-1) (-1)]
  · simp [det_E_tilde₅, det_E_tilde₄]
  · ext i j
    simp only [ind_matrix, E_tilde₆, E_tilde₅, Fin.castLT]
    fin_cases i
    <;> fin_cases j
    <;> simp
  · ext i j
    simp only [isTopLeftBlock, E_tilde₅, E_tilde₄, A]
    fin_cases i
    <;> fin_cases j
    <;> decide

theorem det_E_tilde₇ : (E_tilde₇).det = 0 := by
  rw [ind_det E_tilde₇ (rev (E 7)) (D 6) (-1) (-1)]
  · simp [det_rev, det_E₇, det_D]
  · ext i j
    simp only [ind_matrix, E_tilde₇, rev, E_seven_eq, Fin.castLT]
    fin_cases i
    <;> fin_cases j
    <;> simp
  · ext i j
    simp only [isTopLeftBlock, rev, E_seven_eq, D]
    fin_cases i
    <;> fin_cases j
    <;> simp

theorem det_E_tilde₈ : (E_tilde₈).det = 0 := by
  rw [ind_det E_tilde₈ (E 8) (E 7) (-1) (-1)]
  · simp [det_E₈, det_E₇]
  · ext i j
    simp only [ind_matrix, E_tilde₈, E_eight_eq, Fin.castLT]
    fin_cases i
    <;> fin_cases j
    <;> simp
  · rw [E_isTopLeftBlock (by linarith)]

theorem det_F_tilde₄ : (F_tilde₄).det = 0 := by
  rw [ind_det F_tilde₄ F₄ (B 3) (-1) (-1)]
  · simp [det_F₄, det_B]
  · ext i j
    simp only [ind_matrix, F_tilde₄, F₄, Fin.castLT]
    fin_cases i
    <;> fin_cases j
    <;> simp
  · rw [F₄_isTopLeftBlock]

theorem det_G_tilde₂ : (G_tilde₂).det = 0 := by decide

end CartanMatrix
