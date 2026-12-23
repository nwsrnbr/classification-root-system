/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Sylvester's criterion

This file proves Sylvester's criterion, which characterizes positive definiteness of a real
symmetric matrix in terms of its leading principal minors.

The forward direction shows that every leading principal minor of a positive definite matrix
is positive. For the converse, the proof proceeds by induction on the matrix size. Its key
step uses the Schur complement to extend positive definiteness from a leading principal
submatrix to the whole matrix.

## Main definitions / results:

* `Matrix.leadingSubmatrix`: Defines the leading principal submatrix of a given order, obtained
  by taking the upper-left square submatrix.
* `posDef_leading_minors_pos`: Shows that every leading principal minor of a positive definite
  matrix is positive.
* `posDef_of_leading_submatrix_posDef_and_det_pos`: Proves the inductive step for the converse:
  a Hermitian matrix is positive definite if its leading principal submatrix is positive
  definite and its determinant is positive.
* `leading_minors_pos_implies_posDef`: Shows that a real symmetric matrix is positive definite
  if all its leading principal minors are positive.
* `sylvester_criterion`: Establishes Sylvester's criterion: a real symmetric matrix is positive
  definite if and only if all its leading principal minors are positive.

-/

open Matrix

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The leading principal submatrix of order k, i.e., the upper-left k×k submatrix. -/
noncomputable def Matrix.leadingSubmatrix (M : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) R :=
  M.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-!
# Sylvester's Criterion - Forward Direction

A positive definite matrix has positive leading principal minors.
-/

/-
Forward direction: A positive definite matrix has positive leading principal minors.
-/
theorem posDef_leading_minors_pos {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (k : ℕ) (hk : k ≤ n) :
    0 < (M.leadingSubmatrix k hk).det := by
  apply Matrix.PosDef.det_pos
  apply Matrix.PosDef.submatrix
  · apply hM
  · intro i j hij
    aesop

/-!
# Sylvester's Criterion - Backward Direction

If a Hermitian (real symmetric) matrix has all positive leading principal minors,
then it is positive definite. The proof proceeds by induction on the matrix size.
-/

/-- The key inductive step: a symmetric (n+1)×(n+1) matrix with PosDef leading
    submatrix and positive determinant is PosDef. -/
theorem posDef_of_leading_submatrix_posDef_and_det_pos
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hM : M.IsHermitian)
    (hA : (M.leadingSubmatrix n (Nat.le_succ n)).PosDef)
    (hdet : 0 < M.det) :
    M.PosDef := by
  let : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  set M' := M.submatrix e e with hM'_def
  let A := M'.toBlocks₁₁
  let B := M'.toBlocks₁₂
  let D := M'.toBlocks₂₂
  -- By symmetry, M' = fromBlocks A B Bᴴ D
  have h21 : M'.toBlocks₂₁ = Bᴴ := by
    ext i j
    simpa [M', B, toBlocks₂₁, toBlocks₁₂, conjTranspose] using
      (hM.apply (e (Sum.inr i)) (e (Sum.inl j))).symm
  have hM'_eq : fromBlocks A B Bᴴ D = M' := by
    rw [← h21, fromBlocks_toBlocks]
  have hA_eq : A = M.leadingSubmatrix n (Nat.le_succ n) := by aesop
  have hA' : A.PosDef := hA_eq ▸ hA
  have : Invertible A := hA'.isUnit.invertible
  -- 1. Show that the determinant of the 1×1 Schur complement is positive using det_fromBlocks₁₁
  have hdet_S : 0 < (D - Bᴴ * A⁻¹ * B).det := by
    have h1 : M.det = A.det * (D - Bᴴ * A⁻¹ * B).det := by
      rw [← det_submatrix_equiv_self e M, ← hM'_def,
            ← hM'_eq, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    nlinarith [hA'.det_pos]
  -- 2. Since it is a 1×1 matrix, a positive determinant (= the (0,0) entry)
  -- immediately implies positive semidefiniteness
  have hS_psd : (D - Bᴴ * A⁻¹ * B).PosSemidef := by
    have hS_pos : 0 < (D - Bᴴ * A⁻¹ * B) 0 0 := by
      simpa [det_fin_one] using hdet_S
    have hdiag : D - Bᴴ * A⁻¹ * B = diagonal (fun _ => (D - Bᴴ * A⁻¹ * B) 0 0) := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hdiag]
    exact PosSemidef.diagonal (fun _ => hS_pos.le)
  -- 3. Deduce M.PosSemidef via the Schur complement criterion,
  -- then upgrade to M.PosDef using det ≠ 0
  have hM'_psd : M'.PosSemidef := by
    rw [← hM'_eq, hA'.fromBlocks₁₁]
    exact hS_psd
  have hM_psd : M.PosSemidef := (posSemidef_submatrix_equiv e).mp hM'_psd
  exact hM_psd.posDef_iff_det_ne_zero.mpr hdet.ne'

/-- Backward direction: If all leading principal minors of a symmetric matrix are positive,
    then the matrix is positive definite. -/
theorem leading_minors_pos_implies_posDef
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (hminors : ∀ (k : ℕ) (hk : k ≤ n), 0 < k → 0 < (M.leadingSubmatrix k hk).det) :
    M.PosDef := by
  induction n with
  | zero =>
    exact ⟨hM, fun x hx => absurd (Subsingleton.elim x 0) hx⟩
  | succ n ih =>
    apply posDef_of_leading_submatrix_posDef_and_det_pos M hM
    · apply ih
      · exact hM.submatrix (Fin.castLE (Nat.le_succ n))
      · intro k hk hk0
        have hsub : (M.leadingSubmatrix n (Nat.le_succ n)).leadingSubmatrix k hk =
            M.leadingSubmatrix k (le_trans hk (Nat.le_succ n)) := by
          ext i j; rfl
        rw [hsub]
        exact hminors k (le_trans hk (Nat.le_succ n)) hk0
    · have htop : M.leadingSubmatrix (n + 1) le_rfl = M := by ext i j; rfl
      rw [← htop]
      exact hminors (n + 1) le_rfl (Nat.succ_pos _)

/-- **Sylvester's criterion**: A real symmetric matrix is positive definite if and only if
all its leading principal minors (determinants of upper-left k×k submatrices) are positive. -/
theorem sylvester_criterion {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    M.PosDef ↔ ∀ (k : ℕ) (hk : k ≤ n), 0 < k → 0 < (M.leadingSubmatrix k hk).det :=
  ⟨fun hpd k hk _ => posDef_leading_minors_pos hpd k hk,
   fun hminors => leading_minors_pos_implies_posDef M hM hminors⟩
