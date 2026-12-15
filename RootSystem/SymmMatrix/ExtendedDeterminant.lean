/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import Mathlib.Tactic
import RootSystem.Cartan.ExtendedDeterminant
import RootSystem.SymmMatrix.Determinant
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Tactic.FinCases

/-!
# Determinants of symmetric matrices associated with affine Cartan matrices

This file computes the determinants of the symmetric matrices associated
with affine Cartan matrices of types A, B, C, D, E, F, and G.

It transfers determinant formulas for affine Cartan matrices to their
associated symmetric matrices. It also establishes invariance of these
determinants under reversal of indices for certain classical types.

In particular, it shows that the symmetric matrices associated with
affine Cartan matrices of types A, B, C, D, E, F, and G have determinant
zero, apart from the low-rank exceptional cases specified in the formulas.

## Main results:

* `det_SymmMatrix_C_rev`, `det_SymmMatrix_D_rev`:
  Invariance of the determinants under reversal of indices.
* `det_SymmMatrix_A_tilde`, `det_SymmMatrix_B_tilde`,
  `det_SymmMatrix_C_tilde`, `det_SymmMatrix_D_tilde`:
  Determinant formulas for the symmetric matrices associated with
  affine Cartan matrices of classical types.
* `det_SymmMatrix_E_tilde₆`, `det_SymmMatrix_E_tilde₇`,
  `det_SymmMatrix_E_tilde₈`, `det_SymmMatrix_F_tilde₄`,
  `det_SymmMatrix_G_tilde₂`:
  The symmetric matrices associated with the exceptional affine
  Cartan matrices have determinant zero.

-/

namespace CartanMatrix

variable {n : ℕ}

open Matrix

section Preliminaries

variable (n : ℕ)

theorem det_SymmMatrix_C_rev : (SymmMatrix (rev (C n))).det = (SymmMatrix (C n)).det := by
  have : (SymmMatrix (rev (C n))) = rev (SymmMatrix (C n)) := by
    ext i j
    simp [SymmMatrix, rev]
  rw [this, det_rev]

theorem det_SymmMatrix_D_rev : (SymmMatrix (D_rev n)).det = (SymmMatrix (D n)).det := by
  rw [det_SymmMatrix_eq_rfl (D_isSymm n) (D_diag n) (isSimplyLaced_D n)]
  rw [D_rev_eq, det_SymmMatrix_eq_rfl (rev_isSymm (D_isSymm n)) (by simp [rev_diag, D_diag])
      (isSimplyLaced_rev (isSimplyLaced_D n))]
  · rw [det_rev]

end Preliminaries

variable (n : ℕ)

theorem det_SymmMatrix_A_tilde : (SymmMatrix (A_tilde n)).det =
    if n = 0 then 2
    else if n = 1 then 3
    else 0 := by
  rw [det_SymmMatrix_eq_rfl (A_tilde_isSymm n) (A_tilde_diag n) (isSimplyLaced_A_tilde n)]
  simp [det_A_tilde]

theorem det_SymmMatrix_B_tilde : (SymmMatrix (B_tilde n)).det =
    if n = 0 ∨ n = 1 then 2
    else if n = 2 then 4
    else 0 :=
    Nat.strong_induction_on n fun n ih => by
  cases n with
  | zero => simp [SymmMatrix]
  | succ n =>
    cases n with
    | zero =>
      have : SymmMatrix (B_tilde 1) = !![2, -√2; -√2, 2] := by
        simp only [SymmMatrix, B_tilde]
        ext i j
        fin_cases i
        <;> fin_cases j
        <;> simp
      simp [this]; norm_num
    | succ n =>
      have h1 := ih (n) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
      have h2 := ih (n+1) (Nat.lt_succ_self _)
      by_cases hn : n = 0
      · rw [hn]
        have : SymmMatrix (B_tilde 2) = !![2, 0, 0; 0, 2, -√2; 0, -√2, 2] := by
          dsimp [SymmMatrix, B_tilde, D_rev]
          ext i j
          fin_cases i
          <;> fin_cases j
          <;> simp
        simp [this, Matrix.det_fin_three]
        grind
      · rw [ind_det (SymmMatrix (B_tilde (n + 1 + 1))) (SymmMatrix (D_rev (n + 1 + 1)))
            (SymmMatrix (D_rev (n + 1))) (-√2 : ℝ) (-√2 : ℝ)]
        · simp [det_SymmMatrix_D_rev, det_SymmMatrix_D]
          aesop
        · ext i j
          simp [SymmMatrix, ind_matrix, B_tilde, Fin.castLT]
          by_cases hi : i ≤ n + 1
          · by_cases hj : j ≤ n + 1
            · simp [hi, hj]
              grind
            · have : j = n + 1 + 1 := by omega
              simp [hi, hj]
              split_ifs
              <;> grind
          · simp [hi]
            have : i = n + 1 + 1 := by omega
            split_ifs
            <;> grind
        · rw [SymmMatrix_D_rev_isTopLeftBlock]

theorem det_SymmMatrix_C_tilde : (SymmMatrix (C_tilde n)).det =
    if n = 0 ∨ n = 1 then 2
    else 0 :=
    Nat.strong_induction_on n fun n ih => by
  cases n with
  | zero => simp [SymmMatrix, C_tilde]
  | succ n =>
    cases n with
    | zero =>
      have : SymmMatrix (C_tilde 1) = !![2, -√2; -√2, 2] := by
        simp only [SymmMatrix, C_tilde]
        ext i j
        fin_cases i
        <;> fin_cases j
        <;> simp
      simp [this]; norm_num
    | succ n =>
      have h1 := ih (n) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
      have h2 := ih (n+1) (Nat.lt_succ_self _)
      rw [ind_det (SymmMatrix (C_tilde (n + 1 + 1))) (SymmMatrix (rev (C (n + 1 + 1))))
          (SymmMatrix (rev (C (n + 1)))) (-√2) (-√2)]
      · simp [det_SymmMatrix_C_rev, det_SymmMatrix_C]
      · ext i j
        simp [SymmMatrix, ind_matrix, C_tilde, Fin.castLT]
        by_cases hi : i ≤ n + 1
        · by_cases hj : j ≤ n + 1
          · simp [hi, hj]
            grind
          · have : j = n + 1 + 1 := by omega
            simp [hi, hj]
            split_ifs
            <;> grind
        · simp [hi]
          have : i = n + 1 + 1 := by omega
          split_ifs
          <;> grind
      · ext i j
        simp [isTopLeftBlock, SymmMatrix, rev, C]
        grind

theorem det_SymmMatrix_D_tilde (n : ℕ) : (SymmMatrix (D_tilde n)).det =
    if n = 0 then 2
    else if n = 1 then 3
    else if n = 2 ∨ n = 3 then 4
    else if n = 4 then 8
    else 0 := by
  rw [det_SymmMatrix_eq_rfl (D_tilde_isSymm n) (D_tilde_diag n) (isSimplyLaced_D_tilde n)]
  simp [det_D_tilde]

theorem det_SymmMatrix_E_tilde₆ : (SymmMatrix E_tilde₆).det = 0 := by
  rw [det_SymmMatrix_eq_rfl E_tilde₆_isSymm E_tilde₆_diag isSimplyLaced_E_tilde₆]
  simp [det_E_tilde₆]

theorem det_SymmMatrix_E_tilde₇ : (SymmMatrix E_tilde₇).det = 0 := by
  rw [det_SymmMatrix_eq_rfl E_tilde₇_isSymm E_tilde₇_diag isSimplyLaced_E_tilde₇]
  simp [det_E_tilde₇]

theorem det_SymmMatrix_E_tilde₈ : (SymmMatrix E_tilde₈).det = 0 := by
  rw [det_SymmMatrix_eq_rfl E_tilde₈_isSymm E_tilde₈_diag isSimplyLaced_E_tilde₈]
  simp [det_E_tilde₈]

theorem det_SymmMatrix_F_tilde₄ : (SymmMatrix F_tilde₄).det = 0 := by
  rw [ind_det (SymmMatrix F_tilde₄) (SymmMatrix F₄) (SymmMatrix (B 3)) (-1) (-1)]
  · simp [det_SymmMatrix_F₄, det_SymmMatrix_B]
  · ext i j
    simp only [SymmMatrix, ind_matrix, F_tilde₄, F₄, Fin.castLT]
    fin_cases i
    <;> fin_cases j
    <;> simp
  · rw [SymmMatrix_F₄_isTopLeftBlock]

theorem det_SymmMatrix_G_tilde₂ : (SymmMatrix G_tilde₂).det = 0 := by
  have : SymmMatrix G_tilde₂ = !![2, -√3, 0; -√3, 2, -1; 0, -1, 2] := by
    simp only [G_tilde₂, SymmMatrix]
    ext i j
    fin_cases i
    <;> fin_cases j
    <;> simp
  simp [this, det_fin_three]
  norm_num

end CartanMatrix
