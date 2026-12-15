/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import RootSystem.Cartan.LeadingSubmatrix

/-!
# Symmetric matrices associated with Cartan matrices

This file defines a symmetric real matrix associated with a generalized
Cartan matrix and establishes its basic properties.

The matrix `SymmMatrix` is obtained by replacing each off-diagonal entry
with the negative square root of the product of the corresponding pair
of Cartan matrix entries. It is used to study positive definiteness
of generalized Cartan matrices.

This file also establishes the compatibility of `SymmMatrix` with
leading principal submatrices and describes the resulting matrices
for Cartan matrices of types A, B, D, E, and F.

## Main definitions / results:

* `SymmMatrix`: The symmetric real matrix associated with an integer
  matrix, used to study positive definiteness.
* `SymmMatrix_isSymm`, `symmMatrix_off_diag_nonpos`:
  Symmetry and nonpositivity of the off-diagonal entries.
* `SymmMatrix_eq_rfl`, `det_SymmMatrix_eq_rfl`:
  Under symmetry, diagonal-entry, and simply-laced assumptions,
  `SymmMatrix` agrees with the real-valued Cartan matrix, and their
  determinants coincide.
* `SymmMatrix_leadingSubmatrix_comm`:
  Shows that constructing `SymmMatrix` commutes with taking
  leading principal submatrices.
* `SymmMatrix_A_isTopLeftBlock`, `SymmMatrix_B_isTopLeftBlock`,
  `SymmMatrix_D_rev_isTopLeftBlock`, `SymmMatrix_E_isTopLeftBlock`,
  `SymmMatrix_F₄_isTopLeftBlock`:
  Describe the corresponding leading principal submatrices
  for Cartan matrices of types A, B, D, E, and F.

-/

open Matrix

variable {ι : Type*} [DecidableEq ι]

variable {n : ℕ} {k : ℕ} {hk : k ≤ n} {C : Matrix (Fin n) (Fin n) ℤ}

noncomputable def SymmMatrix (C : Matrix ι ι ℤ) : Matrix ι ι ℝ :=
  Matrix.of fun i j : ι ↦
    if i = j then 2
    else -√(C i j * C j i)

lemma SymmMatrix_isSymm : (SymmMatrix C).IsSymm := by
  ext i j
  simp [SymmMatrix, mul_comm]
  aesop

lemma symmMatrix_off_diag_nonpos (C : Matrix (Fin n) (Fin n) ℤ)
    {i j : Fin n} (hij : i ≠ j) :
    SymmMatrix C i j ≤ 0 := by
  unfold SymmMatrix
  simp [hij]

lemma SymmMatrix_eq_rfl (hsymm : C.IsSymm) (hd : ∀ i, C i i = 2) (hsimp : C.IsSimplyLaced) :
    SymmMatrix C = (C.map (↑)) := by
  ext i j
  dsimp [SymmMatrix]
  by_cases hij : i = j
  · simp [hij, hd]
  · simp only [hij]
    dsimp [IsSimplyLaced, Pairwise] at hsimp
    rcases (hsimp hij) with h | h
    <;> simp [h, hsymm.apply]

lemma det_SymmMatrix_eq_rfl (hsymm : C.IsSymm) (hd : ∀ i, C i i = 2) (hsimp : C.IsSimplyLaced) :
    (SymmMatrix C).det = C.det := by
  simp only [SymmMatrix_eq_rfl hsymm hd hsimp]
  apply Eq.symm (Int.cast_det C)

lemma SymmMatrix_leadingSubmatrix_comm :
    (SymmMatrix C).leadingSubmatrix k hk = SymmMatrix (C.leadingSubmatrix k hk) := by
  ext i j
  simp [SymmMatrix, leadingSubmatrix]

namespace CartanMatrix

lemma SymmMatrix_A_isTopLeftBlock :
    isTopLeftBlock (SymmMatrix (A (n + 1))) = SymmMatrix (A n) := by
  rw [isTopLeftBlock_eq, SymmMatrix_leadingSubmatrix_comm, A_leadingSubmatrix]

lemma SymmMatrix_B_isTopLeftBlock :
    isTopLeftBlock (SymmMatrix (B (n + 1))) = SymmMatrix (A n) := by
  simp [isTopLeftBlock_eq, SymmMatrix_leadingSubmatrix_comm, B_leadingSubmatrix]

lemma SymmMatrix_D_rev_isTopLeftBlock :
    isTopLeftBlock (SymmMatrix (D_rev (n + 1))) = SymmMatrix (D_rev n) := by
  rw [isTopLeftBlock_eq, SymmMatrix_leadingSubmatrix_comm, D_rev_leadingSubmatrix]

lemma SymmMatrix_E_isTopLeftBlock (hn : n + 1 ≤ 8) :
    isTopLeftBlock (SymmMatrix (E (n + 1))) = SymmMatrix (E n) := by
  rw [isTopLeftBlock_eq, SymmMatrix_leadingSubmatrix_comm, E_leadingSubmatrix hn]

lemma SymmMatrix_F₄_isTopLeftBlock :
    isTopLeftBlock (SymmMatrix F₄) = SymmMatrix (B 3) := by
  simp [isTopLeftBlock_eq, SymmMatrix_leadingSubmatrix_comm, F₄_leadingSubmatrix]

end CartanMatrix
