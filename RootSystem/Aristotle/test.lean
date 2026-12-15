import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Matrix.Cartan
import Mathlib.Data.Real.Sqrt

namespace CartanMatrix

open Matrix

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The matrix obtained by replacing each index `i` with `n - i + 1`. -/
def rev (X : Matrix (Fin n) (Fin n) R) := Matrix.of fun i j : Fin n ↦ X (i.rev) (j.rev)

lemma det_rev (X : Matrix (Fin n) (Fin n) R) : (rev X).det = X.det := by
  let e := Equiv.ofBijective (fun i : Fin n ↦ i.rev) Fin.rev_bijective
  have : rev X = (reindex e e) X := by
    ext i j
    simp [rev, reindex, e, Equiv.ofBijective, Function.surjInv]
    grind
  simp [this]

omit [CommRing R]
lemma rev_isSymm {X : Matrix (Fin n) (Fin n) R} (h : X.IsSymm) : (rev X).IsSymm := by
  ext i j
  dsimp [rev]
  rw [IsSymm.apply h]

lemma rev_diag {X : Matrix (Fin n) (Fin n) R} {i : Fin n} : (rev X) i i = X i.rev i.rev := by
  dsimp [rev]

lemma isSimplyLaced_rev {X : Matrix (Fin n) (Fin n) ℤ} (hs : X.IsSimplyLaced) :
    (rev X).IsSimplyLaced := by
  intro i j h
  dsimp [rev]
  apply hs
  simpa

def D_rev (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j : Fin n ↦
    if i = j then 2
      else (if i = (0 : ℕ) ∧ j = (2 : ℕ) ∨ j = (0 : ℕ) ∧ i = (2 : ℕ) then -1
        else(if i = (0 : ℕ) ∧ j = (1 : ℕ) ∨ j = (0 : ℕ) ∧ i = (1 : ℕ) then 0
          else (if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then -1 else 0)))

lemma D_rev_eq (n : ℕ) : D_rev n = rev (D n) := by
  ext i j
  simp [D_rev, rev, D, Fin.rev]
  split_ifs
  <;> grind

lemma D_rev_isSymm (n : ℕ) : (D_rev n).IsSymm := by
  rw [D_rev_eq]
  apply rev_isSymm
  apply D_isSymm

lemma D_rev_diag (n : ℕ) (i : Fin n) : (D_rev n) i i = 2 := by
  rw [D_rev_eq, rev_diag, D_diag]

lemma D_rev_isSimplyLaced (n : ℕ) : (D_rev n).IsSimplyLaced := by
  rw [D_rev_eq]
  apply isSimplyLaced_rev
  apply isSimplyLaced_D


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

open Matrix

variable {ι : Type*} [DecidableEq ι]

variable {n : ℕ} {k : ℕ} {hk : k ≤ n}

noncomputable def SymmMatrix (C : Matrix ι ι ℤ) : Matrix ι ι ℝ :=
  Matrix.of fun i j : ι ↦
    if i = j then 2
    else -√(C i j * C j i)

lemma SymmMatrix_isSymm {C : Matrix (Fin n) (Fin n) ℤ} : (SymmMatrix C).IsSymm := by
  ext i j
  simp [SymmMatrix, mul_comm]
  aesop

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The leading principal submatrix of order k, i.e., the upper-left k×k submatrix. -/
noncomputable def Matrix.leadingSubmatrix (M : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) R :=
  M.submatrix (Fin.castLE hk) (Fin.castLE hk)

lemma SymmMatrix_leadingSubmatrix_comm :
    (SymmMatrix C).leadingSubmatrix k hk = SymmMatrix (C.leadingSubmatrix k hk) := by
  ext i j
  simp [SymmMatrix, leadingSubmatrix]

/-- **Sylvester's criterion**: A real symmetric matrix is positive definite if and only if
all its leading principal minors (determinants of upper-left k×k submatrices) are positive. -/
theorem sylvester_criterion {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    M.PosDef ↔ ∀ (k : ℕ) (hk : k ≤ n), 0 < k → 0 < (M.leadingSubmatrix k hk).det := by
  sorry

namespace CartanMatrix

theorem A_isPosDef (n : ℕ) : (SymmMatrix (A n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  sorry

theorem B_isPosDef (n : ℕ) : (SymmMatrix (B n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  sorry

theorem C_isPosDef (n : ℕ) : (SymmMatrix (C n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  sorry

theorem D_isPosDef (n : ℕ) : (SymmMatrix (D n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  sorry

theorem E₆_isPosDef : (SymmMatrix (E 6)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  sorry

theorem E₇_isPosDef : (SymmMatrix (E 7)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  sorry

theorem E₈_isPosDef : (SymmMatrix (E 8)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  sorry

theorem F₄_isPosDef : (SymmMatrix F₄).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  sorry

theorem G₂_isPosDef : (SymmMatrix G₂).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm)]
  intro k hk _
  sorry



theorem A_tilde_isNotPosDef (n : ℕ) (hn : 2 ≤ n) : ¬(SymmMatrix (A_tilde n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use n + 1
  sorry

theorem B_tilde_isNotPosDef (n : ℕ) (hn : 3 ≤ n) : ¬(SymmMatrix (B_tilde n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use n + 1
  sorry

theorem C_tilde_isNotPosDef (n : ℕ) (hn : 2 ≤ n) : ¬(SymmMatrix (C_tilde n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use n + 1
  sorry

theorem D_tilde_isNotPosDef (n : ℕ) (hn : 5 ≤ n) : ¬(SymmMatrix (D_tilde n)).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use n + 1
  sorry

theorem E_tilde₆_isNotPosDef : ¬(SymmMatrix E_tilde₆).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use 7
  sorry

theorem E_tilde₇_isNotPosDef : ¬(SymmMatrix E_tilde₇).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use 8
  sorry

theorem E_tilde₈_isNotPosDef : ¬(SymmMatrix E_tilde₈).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use 9
  sorry

theorem F_tilde₄_isNotPosDef : ¬(SymmMatrix F_tilde₄).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use 5
  sorry

theorem G_tilde₂_isNotPosDef : ¬(SymmMatrix G_tilde₂).PosDef := by
  rw [sylvester_criterion (by apply SymmMatrix_isSymm), not_forall]
  use 3
  sorry


end CartanMatrix
