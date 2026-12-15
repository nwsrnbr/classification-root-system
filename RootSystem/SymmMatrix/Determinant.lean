/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Tactic.FinCases
import RootSystem.Cartan.Determinant
import RootSystem.SymmMatrix.Basic

/-!
# Determinants of symmetric matrices associated with Cartan matrices

This file computes the determinants of the symmetric matrices associated
with Cartan matrices of finite types A, B, C, D, E, F, and G.

For the classical types, it establishes determinant formulas in terms
of the rank. For the exceptional types, it derives the determinants
using these formulas and reductions to smaller matrices.

In particular, it computes the determinants of the symmetric matrices
associated with the exceptional Cartan matrices of types E₆, E₇, E₈,
F₄, and G₂.

## Main results:

* `det_SymmMatrix_A`, `det_SymmMatrix_B`, `det_SymmMatrix_C`,
  `det_SymmMatrix_D`, `det_SymmMatrix_E`:
  Determinant formulas for the symmetric matrices associated with
  the classical Cartan matrices.
* `det_SymmMatrix_E₆`, `det_SymmMatrix_E₇`, `det_SymmMatrix_E₈`:
  Determinants of the symmetric matrices associated with the
  exceptional Cartan matrices of types E₆, E₇, and E₈.
* `det_SymmMatrix_F₄`, `det_SymmMatrix_G₂`:
  Determinants of the symmetric matrices associated with the
  exceptional Cartan matrices of types F₄ and G₂.

-/

namespace CartanMatrix

variable {n : ℕ}

open Matrix

variable (n : ℕ)

theorem det_SymmMatrix_A : (SymmMatrix (A n)).det = (n : ℝ) + 1 := by
  rw [det_SymmMatrix_eq_rfl (A_isSymm n) (by simp [A, Matrix.of_apply]) (isSimplyLaced_A n)]
  simp [det_A]

theorem det_SymmMatrix_B : (SymmMatrix (B n)).det = if n = 0 then 1 else 2 :=
    Nat.strong_induction_on n fun n ih => by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp [SymmMatrix]
    | succ n =>
      rw [ind_det (SymmMatrix (B (n + 1 + 1))) (SymmMatrix (A (n + 1)))
          (SymmMatrix (A n)) (-√2) (-√2)]
      · simp [det_SymmMatrix_A]; ring
      · ext i j
        simp [SymmMatrix, ind_matrix, A, B, Fin.castLT]
        grind
      · rw [SymmMatrix_A_isTopLeftBlock]

theorem det_SymmMatrix_C : (SymmMatrix (C n)).det = if n = 0 then 1 else 2 := by
  calc
    _ = (SymmMatrix (B n).transpose).det := by rw [B_transpose]
    _ = (SymmMatrix (B n)).det := by
      congr 1
      simp [SymmMatrix]
      grind
    _ = if n = 0 then 1 else 2 := by rw [det_SymmMatrix_B]

theorem det_SymmMatrix_D : (SymmMatrix (D n)).det =
    if n = 0 then 1
    else if n = 1 then 2
    else 4 := by
  rw [det_SymmMatrix_eq_rfl (D_isSymm n) (D_diag n) (isSimplyLaced_D n)]
  simp [det_D]

theorem det_SymmMatrix_E : (SymmMatrix (E n)).det =
  if n = 0 then 1
  else if n = 1 then 2
  else if n = 2 then 4
  else 9 - (n : ℝ) := by
  rw [det_SymmMatrix_eq_rfl (E_isSymm n) (by intro; simp [E_diag]) (isSimplyLaced_E n)]
  by_cases hn : 3 ≤ n
  · simp [E_det hn]
    aesop
  · interval_cases n
    <;> simp
    have : E 2 = !![2, 0; 0, 2] := by decide
    simp [this]

theorem det_SymmMatrix_E₆ : (SymmMatrix (E 6)).det = 3 := by
  rw [det_SymmMatrix_E 6]
  norm_num

theorem det_SymmMatrix_E₇ : (SymmMatrix (E 7)).det = 2 := by
  rw [det_SymmMatrix_E 7]
  norm_num

theorem det_SymmMatrix_E₈ : (SymmMatrix (E 8)).det = 1 := by
  rw [det_SymmMatrix_E 8]
  norm_num

theorem det_SymmMatrix_F₄ : (SymmMatrix F₄).det = 1 := by
  rw [ind_det (SymmMatrix F₄) (SymmMatrix (B (2 + 1))) (SymmMatrix (A 2)) (-1 : ℝ) (-1 : ℝ)]
  · simp [det_SymmMatrix_A, det_SymmMatrix_B]
    norm_num
  · ext i j
    simp only [SymmMatrix, ind_matrix, F₄, B, Fin.castLT]
    fin_cases i
    <;> fin_cases j
    <;> simp
  · rw [SymmMatrix_B_isTopLeftBlock]

theorem det_SymmMatrix_G₂ : (SymmMatrix G₂).det = 1 := by
  have : SymmMatrix G₂ = !![2, -√3; -√3, 2] := by
    simp only [G₂, SymmMatrix]
    ext i j
    fin_cases i
    <;> fin_cases j
    <;> simp
  rw [this]
  simp; norm_num

section Extended



end Extended

end CartanMatrix
