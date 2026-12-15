/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Matrix.Cartan
import RootSystem.Cartan.Auxiliary

/-!
# Affine Cartan matrices

This file defines Cartan matrices associated with affine Dynkin diagrams of types
A, B, C, D, E, F, and G. It also establishes basic properties of these matrices,
including their diagonal entries, symmetry, and the simply-laced condition.

These matrices are used to identify forbidden affine Dynkin subdiagrams in the
classification of positive-definite generalized Cartan matrices.

## Main definitions / results:

* `A_tilde`, `B_tilde`, `C_tilde`, `D_tilde`: Affine Cartan matrices of classical types.
* `E_tilde₆`, `E_tilde₇`, `E_tilde₈`, `F_tilde₄`, `G_tilde₂`:
  Affine Cartan matrices of exceptional types.
* `A_tilde_diag`, `B_tilde_diag`, `C_tilde_diag`, `D_tilde_diag`:
  The diagonal entries of the affine Cartan matrices of classical types are all 2.
* `A_tilde_isSymm`, `D_tilde_isSymm`, `E_tilde₆_isSymm`,
  `E_tilde₇_isSymm`, `E_tilde₈_isSymm`: Symmetry of the corresponding affine
  Cartan matrices.
* `isSimplyLaced_A_tilde`, `isSimplyLaced_D_tilde`,
  `isSimplyLaced_E_tilde₆`, `isSimplyLaced_E_tilde₇`,
  `isSimplyLaced_E_tilde₈`: The corresponding affine Cartan matrices are
  simply-laced.

-/

namespace CartanMatrix

open Matrix

variable (n : ℕ)

/-- The Cartan matrix of type \widetilde{A}ₙ.

The corresponding Coxeter-Dynkin diagram is:
```
    ┌---------- o ------------┐
    o --- o --- o ⬝ ⬝ ⬝ ⬝ o --- o
```
-/
def A_tilde : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j : Fin (n + 1) ↦
    if h : i < n ∧ j < n then (A n) (i.castLT h.1) (j.castLT h.2)
    else if i = j then 2
    else if (i.val = 0 ∧ j.val = n) ∨ (j.val = 0 ∧ i.val = n) ∨
            (i.val = n - 1 ∧ j.val = n) ∨ (j.val = n - 1 ∧ i.val = n) then -1
    else 0

/-- The Cartan matrix of type \widetilde{B}ₙ.

The corresponding Coxeter-Dynkin diagram is:
```
    o
     \
      o --- o ⬝ ⬝ ⬝ ⬝ o =>= o
     /
    o
```
-/
def B_tilde : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j : Fin (n + 1) ↦
    if h : i < n ∧ j < n then (D_rev n) (i.castLT h.1) (j.castLT h.2)
    else if i = j then 2
    else if (j : ℕ) + 1 = i then -1
    else if (i : ℕ) + 1 = j then -2
    else 0

/-- The Cartan matrix of type \widetilde{C}ₙ.

The corresponding Coxeter-Dynkin diagram is:
```

    o =>= o --- o ⬝ ⬝ ⬝ ⬝ o =<= o
```
-/
def C_tilde : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j : Fin (n + 1) ↦
    if h : i < n ∧ j < n then (rev (C n)) (i.castLT h.1) (j.castLT h.2)
    else if i = j then 2
    else if (j : ℕ) + 1 = i then -2
    else if (i : ℕ) + 1 = j then -1
    else 0

/-- The Cartan matrix of type \widetilde{D}ₙ.

The corresponding Coxeter-Dynkin diagram is:
```
    o                       o
     \                     /
      o --- o ⬝ ⬝ ⬝ ⬝ o --- o
     /                     \
    o                       o
```
-/
def D_tilde : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j : Fin (n + 1) ↦
    if h : i < n - 2 ∧ j < n - 2 then (D_rev n) (i.castLT (by omega)) (j.castLT (by omega))
    else if i = j then 2
    else if i.val + 1 = n ∧ (j.val + 3 = n ∨ j.val + 2 = n ∨ j.val = n) then -1
    else if j.val + 1 = n ∧ (i.val + 3 = n ∨ i.val + 2 = n ∨ i.val = n) then -1
    else 0

/-- The Cartan matrix of type \widetilde{E}₆.

The corresponding Dynkin diagram is:
```
            o
            |
            o
            |
o --- o --- o --- o --- o
```
-/
def E_tilde₆ : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0;
    -1, 2, 0, 0, -1, 0, 0;
    0, 0, 2, -1, 0, 0, 0;
    0, 0, -1, 2, -1, 0, 0;
    0, -1, 0, -1, 2, -1, 0;
    0, 0, 0, 0, -1, 2, -1;
    0, 0, 0, 0, 0, -1, 2]

/-- The Cartan matrix of type \widetilde{E}₇.

The corresponding Dynkin diagram is:
```
                  o
                  |
o --- o --- o --- o --- o --- o --- o
```
-/
def E_tilde₇ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0;
    -1, 2, -1, 0, 0, 0, 0, 0;
    0, -1, 2, -1, 0, 0, 0, 0;
    0, 0, -1, 2, -1, -1, 0, 0;
    0, 0, 0, -1, 2, 0, -1, 0;
    0, 0, 0, -1, 0, 2, 0, 0;
    0, 0, 0, 0, -1, 0, 2, -1;
    0, 0, 0, 0, 0, 0, -1, 2]

/-- The Cartan matrix of type \widetilde{E}₈.

The corresponding Dynkin diagram is:
```
            o
            |
o --- o --- o --- o --- o --- o --- o --- o
```
-/
def E_tilde₈ : Matrix (Fin 9) (Fin 9) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0,  0,  0, -1,  2]

/-- The Cartan matrix of type \widetilde{F}₄.

The corresponding Dynkin diagram is:
```
o --- o --- o =>= o --- o
```
-/
def F_tilde₄ : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2, -1, 0, 0, 0;
    -1, 2, -2, 0, 0;
    0, -1, 2, -1, 0;
    0, 0, -1, 2, -1;
    0, 0, 0, -1, 2]

/-- The Cartan matrix of type \widetilde{G}₂.

The corresponding Dynkin diagram is:
```
o --- o ≡>≡ o
```
Actually we are using the transpose of Bourbaki's matrix. This is to make this matrix consistent
with `CartanMatrix.F₄`, in the sense that all non-zero values below the diagonal are -1. -/
def G_tilde₂ : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -3, 0;
    -1, 2, -1;
    0, -1, 2]

/-! ### Properties -/

section Properties

variable (n : ℕ)

@[simp] theorem A_tilde_diag (i : Fin (n + 1)) : A_tilde n i i = 2 := by
  simp [A_tilde, A, of_apply]
@[simp] theorem B_tilde_diag (i : Fin (n + 1)) : B_tilde n i i = 2 := by
  simp [B_tilde, D_rev, of_apply]
@[simp] theorem C_tilde_diag (i : Fin (n + 1)) : C_tilde n i i = 2 := by
  simp [C_tilde, C, rev, of_apply]
@[simp] theorem D_tilde_diag (i : Fin (n + 1)) : D_tilde n i i = 2 := by
  simp [D_tilde, D_rev, of_apply]

/-! ### Transpose properties -/

@[simp] theorem A_tilde_transpose : (A_tilde n).transpose = A_tilde n := by
  ext; simp only [A_tilde, A, transpose_apply, of_apply]; grind

theorem A_tilde_isSymm : (A_tilde n).IsSymm := A_tilde_transpose n

@[simp] theorem D_tilde_transpose : (D_tilde n).transpose = D_tilde n := by
  ext; simp only [D_tilde, D_rev, transpose_apply, of_apply]; grind

theorem D_tilde_isSymm : (D_tilde n).IsSymm := D_tilde_transpose n

/-! ### Exceptional matrix diagonal entries -/

@[simp] theorem E_tilde₆_diag (i : Fin 7) : E_tilde₆ i i = 2 := by fin_cases i <;> decide

@[simp] theorem E_tilde₇_diag (i : Fin 8) : E_tilde₇ i i = 2 := by fin_cases i <;> decide

@[simp] theorem E_tilde₈_diag (i : Fin 9) : E_tilde₈ i i = 2 := by fin_cases i <;> decide

@[simp] theorem F_tilde₄_diag (i : Fin 5) : F_tilde₄ i i = 2 := by fin_cases i <;> decide

@[simp] theorem G_tilde₂_diag (i : Fin 3) : G_tilde₂ i i = 2 := by fin_cases i <;> decide

/-! ### Exceptional matrix transpose properties -/

@[simp] theorem E_tilde₆_transpose : E_tilde₆.transpose = E_tilde₆ := by decide
@[simp] theorem E_tilde₇_transpose : E_tilde₇.transpose = E_tilde₇ := by decide
@[simp] theorem E_tilde₈_transpose : E_tilde₈.transpose = E_tilde₈ := by decide

theorem E_tilde₆_isSymm : E_tilde₆.IsSymm := E_tilde₆_transpose
theorem E_tilde₇_isSymm : E_tilde₇.IsSymm := E_tilde₇_transpose
theorem E_tilde₈_isSymm : E_tilde₈.IsSymm := E_tilde₈_transpose



theorem isSimplyLaced_A_tilde (n : ℕ) : IsSimplyLaced (A_tilde n) := by
  intro i j h
  simp only [A_tilde, A, of_apply]
  grind

theorem isSimplyLaced_D_tilde (n : ℕ) : IsSimplyLaced (D_tilde n) := by
  intro i j h
  simp only [D_tilde, D_rev, of_apply]
  grind

theorem isSimplyLaced_E_tilde₆ : IsSimplyLaced E_tilde₆ := by
  intro i j h
  simp only [E_tilde₆]
  fin_cases i <;> fin_cases j <;> simp_all

theorem isSimplyLaced_E_tilde₇ : IsSimplyLaced E_tilde₇ := by
  intro i j h
  simp only [E_tilde₇]
  fin_cases i <;> fin_cases j <;> simp_all

theorem isSimplyLaced_E_tilde₈ : IsSimplyLaced E_tilde₈ := by
  intro i j h
  simp only [E_tilde₈]
  fin_cases i <;> fin_cases j <;> simp_all

end Properties

end CartanMatrix
