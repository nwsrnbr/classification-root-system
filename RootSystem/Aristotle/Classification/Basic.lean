import Classification.TestVectors
import Classification.Graph

/-!
# Basic setup for the classification of positive definite Cartan matrices
-/

open Finset Matrix

namespace DynkinAux

variable {m : ℕ}

/-- The standing hypotheses on an integer matrix indexed by `Fin m`: it is a generalized
Cartan matrix, it is indecomposable, and its symmetrization is positive definite. -/
structure Good (C : Matrix (Fin m) (Fin m) ℤ) : Prop where
  gcm : IsGeneralizedCartanMatrix C
  indec : IsIndecomposable C
  pd : (SymmMatrix C).PosDef

/-- The possible values of a pair of off-diagonal entries `(C i j, C j i)` for an edge. -/
lemma Good.edge {C : Matrix (Fin m) (Fin m) ℤ} (hG : Good C) {i j : Fin m} (hij : i ≠ j)
    (h : C i j ≠ 0) :
    (C i j = -1 ∧ C j i = -1) ∨ (C i j = -1 ∧ C j i = -2) ∨ (C i j = -2 ∧ C j i = -1) ∨
      (C i j = -1 ∧ C j i = -3) ∨ (C i j = -3 ∧ C j i = -1) := by
  have h1 := hG.gcm.off_diag_nonpos i j hij
  have h2 := hG.gcm.off_diag_nonpos j i (Ne.symm hij)
  have h3 : C j i ≠ 0 := fun h' => h ((hG.gcm.vanish_symm i j).mpr h')
  have h4 := prod_lt_four C hG.pd hij
  have a1 : C i j ≤ -1 := by omega
  have a2 : C j i ≤ -1 := by omega
  have b1 : -3 ≤ C i j := by nlinarith
  have b2 : -3 ≤ C j i := by nlinarith
  interval_cases hc : C i j <;> interval_cases hd : C j i <;> simp_all

lemma Good.symm_ne_zero {C : Matrix (Fin m) (Fin m) ℤ} (hG : Good C) {i j : Fin m}
    (h : C i j ≠ 0) : C j i ≠ 0 := fun h' => h ((hG.gcm.vanish_symm i j).mpr h')

/-- An ordering `g 0, …, g (m-1)` of the vertices along which the Dynkin diagram is a path. -/
structure PathOrder (C : Matrix (Fin m) (Fin m) ℤ) (g : ℕ → Fin m) : Prop where
  inj : ∀ i j, i < m → j < m → g i = g j → i = j
  surj : ∀ x, ∃ i < m, g i = x
  adj : ∀ i j, i < m → j < m → ((i ≠ j ∧ C (g i) (g j) ≠ 0) ↔ (i + 1 = j ∨ j + 1 = i))

/-- The adjacency of the "path `0 - 1 - ⋯ - (m-2)` plus a leaf `m-1` attached to `s`". -/
def Model (m s i j : ℕ) : Prop :=
  (i + 1 = j ∧ j + 1 < m) ∨ (j + 1 = i ∧ i + 1 < m) ∨ (i + 1 = m ∧ j = s) ∨ (j + 1 = m ∧ i = s)

instance (m s i j : ℕ) : Decidable (Model m s i j) := by unfold Model; infer_instance

/-- An ordering of the vertices along which the Dynkin diagram is a path
`g 0 - ⋯ - g (m-2)` together with a leaf `g (m-1)` attached to the interior vertex `g s`. -/
structure BranchOrder (C : Matrix (Fin m) (Fin m) ℤ) (g : ℕ → Fin m) (s : ℕ) : Prop where
  hs1 : 1 ≤ s
  hs2 : s + 3 ≤ m
  inj : ∀ i j, i < m → j < m → g i = g j → i = j
  surj : ∀ x, ∃ i < m, g i = x
  adj : ∀ i j, i < m → j < m → ((i ≠ j ∧ C (g i) (g j) ≠ 0) ↔ Model m s i j)

/-- Producing a Cartan equivalence from an explicit ordering. -/
lemma cartanEquiv_of_order {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ)
    (C : Matrix (Fin m) (Fin m) ℤ) (g : ℕ → Fin m)
    (hinj : ∀ i j, i < m → j < m → g i = g j → i = j)
    (π : Fin n → ℕ) (hπ : Function.Injective π) (hπm : ∀ k, π k < m) (hnm : n = m)
    (hX : ∀ k l, C (g (π k)) (g (π l)) = X k l) : CartanEquiv X C := by
  subst hnm
  have hinj' : Function.Injective (fun k => g (π k)) := fun k l h =>
    hπ (hinj _ _ (hπm k) (hπm l) h)
  let σ : Fin n ≃ Fin n := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj')
  refine ⟨σ, ?_⟩
  ext i j
  obtain ⟨k, rfl⟩ := σ.surjective i
  obtain ⟨l, rfl⟩ := σ.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact hX k l

/-- The disjunction of all the types. -/
def IsClassified (C : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ n : ℕ,
    CartanEquiv (CartanMatrix.A n) C ∨
    CartanEquiv (CartanMatrix.B n) C ∨
    CartanEquiv (CartanMatrix.C n) C ∨
    CartanEquiv (CartanMatrix.D n) C ∨
    CartanEquiv CartanMatrix.E₆ C ∨
    CartanEquiv CartanMatrix.E₇ C ∨
    CartanEquiv CartanMatrix.E₈ C ∨
    CartanEquiv CartanMatrix.F₄ C ∨
    CartanEquiv CartanMatrix.G₂ C

end DynkinAux
