/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Tactic.FinCases
import RootSystem.SylvesterCriterion.SylvesterCriterion
import RootSystem.SymmMatrix.ExtendedDeterminant

/-!
# Positive definiteness of symmetric matrices associated with Cartan matrices

This file establishes positive definiteness of the symmetric matrices
associated with Cartan matrices of finite types and rules out positive
definiteness for those associated with affine Cartan matrices.

The proofs use Sylvester's criterion together with determinant formulas
for the symmetric matrices and their leading principal submatrices.

## Main results:

* `A_isPosDef`, `B_isPosDef`, `C_isPosDef`, `D_isPosDef`,
  `E₆_isPosDef`, `E₇_isPosDef`, `E₈_isPosDef`, `F₄_isPosDef`,
  `G₂_isPosDef`:
  The symmetric matrices associated with Cartan matrices of finite
  types A, B, C, D, E, F, and G are positive definite.
* `A_tilde_isNotPosDef`, `B_tilde_isNotPosDef`,
  `C_tilde_isNotPosDef`, `D_tilde_isNotPosDef`,
  `E_tilde₆_isNotPosDef`, `E_tilde₇_isNotPosDef`,
  `E_tilde₈_isNotPosDef`, `F_tilde₄_isNotPosDef`,
  `G_tilde₂_isNotPosDef`:
  The symmetric matrices associated with affine Cartan matrices
  of types A, B, C, D, E, F, and G are not positive definite.

-/

namespace CartanMatrix

open Matrix

theorem A_isPosDef (n : ℕ) : (SymmMatrix (A n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  rw [SymmMatrix_leadingSubmatrix_comm, A_leadingSubmatrix, det_SymmMatrix_A]
  linarith

theorem B_isPosDef (n : ℕ) : (SymmMatrix (B n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  rw [SymmMatrix_leadingSubmatrix_comm, B_leadingSubmatrix]
  split_ifs
  · simp [det_SymmMatrix_B]
    grind
  · rw [det_SymmMatrix_A]
    linarith

theorem C_isPosDef (n : ℕ) : (SymmMatrix (C n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  rw [SymmMatrix_leadingSubmatrix_comm, C_leadingSubmatrix]
  split_ifs
  · simp [det_SymmMatrix_C]
    grind
  · rw [det_SymmMatrix_A]
    linarith

theorem D_isPosDef (n : ℕ) : (SymmMatrix (D n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  rw [SymmMatrix_leadingSubmatrix_comm, D_leadingSubmatrix]
  split_ifs
  · simp [det_SymmMatrix_D]
    grind
  · rw [det_SymmMatrix_A]
    linarith

theorem E₆_isPosDef : (SymmMatrix (E 6)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  rw [SymmMatrix_leadingSubmatrix_comm, E_leadingSubmatrix (by norm_num),
      det_SymmMatrix_E k]
  split_ifs
  <;> simp; omega

theorem E₇_isPosDef : (SymmMatrix (E 7)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  rw [SymmMatrix_leadingSubmatrix_comm, E_leadingSubmatrix (by norm_num),
      det_SymmMatrix_E k]
  split_ifs
  <;> simp; omega

theorem E₈_isPosDef : (SymmMatrix (E 8)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  rw [SymmMatrix_leadingSubmatrix_comm, E_leadingSubmatrix (by norm_num),
      det_SymmMatrix_E k]
  split_ifs
  <;> simp; omega

theorem F₄_isPosDef : (SymmMatrix F₄).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  rw [SymmMatrix_leadingSubmatrix_comm, F₄_leadingSubmatrix]
  split_ifs
  · apply lt_of_lt_of_eq zero_lt_one
    rw [← det_SymmMatrix_F₄]
    aesop
  · rw [det_SymmMatrix_B]
    grind
  · rw [det_SymmMatrix_A]
    linarith

theorem G₂_isPosDef : (SymmMatrix G₂).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  rw [SymmMatrix_leadingSubmatrix_comm]
  interval_cases k
  <;> dsimp [leadingSubmatrix]
  · apply lt_of_lt_of_eq zero_lt_two
    aesop
  · simp [det_SymmMatrix_G₂]



theorem A_tilde_isNotPosDef (n : ℕ) (hn : 2 ≤ n) : ¬(SymmMatrix (A_tilde n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use n + 1
  simp [leadingSubmatrix, det_SymmMatrix_A_tilde]
  grind

theorem B_tilde_isNotPosDef (n : ℕ) (hn : 3 ≤ n) : ¬(SymmMatrix (B_tilde n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use n + 1
  simp [leadingSubmatrix, det_SymmMatrix_B_tilde]
  grind

theorem C_tilde_isNotPosDef (n : ℕ) (hn : 2 ≤ n) : ¬(SymmMatrix (C_tilde n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use n + 1
  simp [leadingSubmatrix, det_SymmMatrix_C_tilde]
  grind

theorem D_tilde_isNotPosDef (n : ℕ) (hn : 5 ≤ n) : ¬(SymmMatrix (D_tilde n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use n + 1
  simp [leadingSubmatrix, det_SymmMatrix_D_tilde]
  grind

theorem E_tilde₆_isNotPosDef : ¬(SymmMatrix E_tilde₆).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use 7
  simp [leadingSubmatrix, det_SymmMatrix_E_tilde₆]

theorem E_tilde₇_isNotPosDef : ¬(SymmMatrix E_tilde₇).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use 8
  simp [leadingSubmatrix, det_SymmMatrix_E_tilde₇]

theorem E_tilde₈_isNotPosDef : ¬(SymmMatrix E_tilde₈).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use 9
  simp [leadingSubmatrix, det_SymmMatrix_E_tilde₈]

theorem F_tilde₄_isNotPosDef : ¬(SymmMatrix F_tilde₄).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use 5
  simp [leadingSubmatrix, det_SymmMatrix_F_tilde₄]

theorem G_tilde₂_isNotPosDef : ¬(SymmMatrix G_tilde₂).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use 3
  simp [leadingSubmatrix, det_SymmMatrix_G_tilde₂]

end CartanMatrix
