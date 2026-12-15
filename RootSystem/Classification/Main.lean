/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import RootSystem.Classification.BranchCase
import RootSystem.Classification.Branch.DegreeLeThree
import RootSystem.Classification.Branch.NumOfBranchLeOne
import RootSystem.Classification.RootPairingConnected
import RootSystem.SymmMatrix.RootCartanPos

/-!
# Classification of the Cartan matrices of irreducible root systems

This file establishes the classification of Cartan matrices of irreducible crystallographic
root pairings with finitely many roots.

The main result is `classification_root_corrected`, which shows that the Cartan matrix associated
with any base of such a root pairing is Cartan-equivalent to one of the finite-type Cartan
matrices `Aₙ`, `Bₙ`, `Cₙ`, `Dₙ`, `E₆`, `E₇`, `E₈`, `F₄`, or `G₂`.

The proof first establishes the classification for indecomposable generalized Cartan matrices
whose symmetrizations are positive definite. The theorem `classify` handles this classification
on `Fin m` by separating the cases in which all vertices have degree at most two and in which
a vertex of degree three exists. The former case is treated by `classify_path`, while the latter
is reduced to a branch ordering and handled by `classify_of_branchOrder`.

To apply this result to a root pairing, the support of a base is reindexed by `Fin m`. The
resulting Cartan matrix is shown to be an indecomposable generalized Cartan matrix with positive
definite symmetrization. Positive definiteness is obtained from `root_cartan_pos`, and
indecomposability follows from the connectedness of the root pairing. Finally, the classification
is transported back along the reindexing equivalence.

## Main definitions / results:

* `classify`: Classifies indecomposable generalized Cartan matrices with positive definite
  symmetrization, up to Cartan equivalence, as one of the finite types `A` through `G`.
* `posDef_submatrix_equiv`: Shows that positive definiteness is preserved under reindexing by
  an equivalence of finite index types.
* `classification_root_corrected`: Shows that the Cartan matrix of any base of a finite
  irreducible crystallographic root pairing is Cartan-equivalent to one of the finite-type
  Cartan matrices `Aₙ`, `Bₙ`, `Cₙ`, `Dₙ`, `E₆`, `E₇`, `E₈`, `F₄`, or `G₂`.

-/

open Matrix

namespace DynkinAux

variable {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ}

/-- **Classification on `Fin m`.** An indecomposable generalized Cartan matrix with positive
definite symmetrization is equivalent to one of the Cartan matrices of type `A`, `B`, `C`,
`D`, `E₆`, `E₇`, `E₈`, `F₄`, `G₂`. -/
theorem classify (hGCM : IsGeneralizedCartanMatrix C) (hI : _root_.IsIndecomposable C)
  (hP : (SymmMatrix C).PosDef) : ∃ n : ℕ,
    CartanEquiv (CartanMatrix.A n) C ∨
    CartanEquiv (CartanMatrix.B n) C ∨
    CartanEquiv (CartanMatrix.C n) C ∨
    CartanEquiv (CartanMatrix.D n) C ∨
    CartanEquiv (CartanMatrix.E 6) C ∨
    CartanEquiv (CartanMatrix.E 7) C ∨
    CartanEquiv (CartanMatrix.E 8) C ∨
    CartanEquiv CartanMatrix.F₄ C ∨
    CartanEquiv CartanMatrix.G₂ C := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨0, Or.inl ⟨Equiv.refl _, by ext i; exact i.elim0⟩⟩
  by_cases hdeg : ∀ i, degree C i ≤ 2
  · obtain ⟨g, hg⟩ := exists_pathOrder hGCM hI hP hdeg hm
    exact classify_path hGCM hP hg
  push Not at hdeg
  obtain ⟨u, hu⟩ := hdeg
  have hu3 : degree C u = 3 := le_antisymm (pos_degree_le_three C hGCM hP u) (by omega)
  have hoth : ∀ v, v ≠ u → degree C v ≤ 2 := by
    intro v hvu
    by_contra hv
    have hsub : ({u, v} : Finset (Fin m)) ⊆ Finset.univ.filter (fun i => IsBranch C i) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [IsBranch]
      rcases hx with rfl | rfl <;> grind
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hvu.symm] at h2
    have := pos_numOfBranch_le_one C hGCM hI hP
    unfold numOfBranch at this
    omega
  obtain ⟨g, s, h, hgs⟩ := exists_branchOrder hGCM hI hP hu3 hoth
  exact classify_of_branchOrder hGCM hP h (hgs ▸ hu3)

lemma posDef_submatrix_equiv {α β : Type*} [Finite α] [Finite β] {M : Matrix α α ℝ}
    (hM : M.PosDef) (e : β ≃ α) : (M.submatrix e e).PosDef := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hM.isHermitian.submatrix e) fun x hx => ?_
  have hx' : x ∘ e.symm ≠ 0 := by
    intro h
    apply hx
    ext i
    have := congrFun h (e i)
    simpa using this
  have := hM.dotProduct_mulVec_pos hx'
  convert this using 1
  simp only [star_trivial, dotProduct, mulVec, Matrix.submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · simp
  · rw [← e.sum_comp]; simp

end DynkinAux

variable {ι : Type*}
variable {E F : Type*}
  [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
  (P : RootPairing ι ℝ E F) [P.IsCrystallographic] [P.IsIrreducible] [Finite ι] (b : P.Base)

/-- **Mein statement** -/
theorem classification_root_corrected : ∃ n : ℕ,
    CartanEquiv (CartanMatrix.A n) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.B n) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.C n) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.D n) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.E 6) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.E 7) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.E 8) b.cartanMatrix ∨
    CartanEquiv CartanMatrix.F₄ b.cartanMatrix ∨
    CartanEquiv CartanMatrix.G₂ b.cartanMatrix := by
  classical
  set m := Fintype.card b.support
  let e : b.support ≃ Fin m := Fintype.equivFin _
  let C : Matrix (Fin m) (Fin m) ℤ := Matrix.reindex e e b.cartanMatrix
  have hCapp : ∀ i j, C i j = b.cartanMatrix (e.symm i) (e.symm j) := fun i j => rfl
  have hGCM : IsGeneralizedCartanMatrix C := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; rw [hCapp]; exact b.cartanMatrix_apply_same _
    · intro i j hij
      rw [hCapp]
      exact b.cartanMatrix_le_zero_of_ne _ _ (e.symm.injective.ne hij)
    · intro i j
      rw [hCapp, hCapp]
      exact b.cartanMatrix_apply_eq_zero_iff_symm
  have hI : _root_.IsIndecomposable C := by
    intro S hS hSu
    have hS' : (e ⁻¹' S).Nonempty := by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hS
      exact ⟨e.symm x, by simpa using hx⟩
    have hSu' : e ⁻¹' S ≠ Set.univ := by
      intro h
      apply hSu
      ext x
      simp only [Set.mem_univ, iff_true]
      have : e.symm x ∈ e ⁻¹' S := h ▸ Set.mem_univ _
      simpa using this
    obtain ⟨i, hi, j, hj, hij⟩ := DynkinAux.exists_cartanMatrix_ne_zero b (e ⁻¹' S) hS' hSu'
    refine ⟨e i, hi, e j, hj, ?_⟩
    rw [hCapp]
    simpa using hij
  have hP : (SymmMatrix C).PosDef := by
    have hS : SymmMatrix C = (SymmMatrix b.cartanMatrix).submatrix e.symm e.symm := by
      ext i j
      simp only [SymmMatrix, Matrix.of_apply, Matrix.submatrix_apply, hCapp,
        e.symm.injective.eq_iff]
    rw [hS]
    exact DynkinAux.posDef_submatrix_equiv (root_cartan_pos P b) e.symm
  have tr : ∀ {k : ℕ} (X : Matrix (Fin k) (Fin k) ℤ), CartanEquiv X C →
      CartanEquiv X b.cartanMatrix := by
    rintro k X ⟨σ, hσ⟩
    refine ⟨σ.trans e.symm, ?_⟩
    ext i j
    have := congrFun (congrFun hσ (e i)) (e j)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hCapp, Equiv.symm_apply_apply] at this
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm]
    exact this
  obtain ⟨n, h⟩ := DynkinAux.classify hGCM hI hP
  refine ⟨n, ?_⟩
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Or.inl (tr _ h)
  · exact Or.inr (Or.inl (tr _ h))
  · exact Or.inr (Or.inr (Or.inl (tr _ h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (tr _ h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tr _ h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tr _ h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tr _ h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tr _ h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (tr _ h))))))))
