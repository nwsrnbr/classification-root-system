import Classification.BranchCase
import Classification.Connected

/-!
# Classification of the Cartan matrices of irreducible root systems

This file proves `classification_root_corrected`: the Cartan matrix of an irreducible
crystallographic root pairing with finitely many roots, with respect to any base, is
Cartan-equivalent to one of `A n`, `B n`, `C n`, `D n`, `E₆`, `E₇`, `E₈`, `F₄`, `G₂`.
-/

open Matrix

namespace DynkinAux

lemma posDef_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {M : Matrix α α ℝ} (hM : M.PosDef) (e : β ≃ α) :
    (M.submatrix e e).PosDef := by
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

variable {ι : Type*} [DecidableEq ι]
variable {E F : Type*}
  [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
  (P : RootPairing ι ℝ E F) [P.IsCrystallographic] (b : P.Base)

/-- **Corrected statement** of `classification_root` (see `test.lean`).
Changes compared with the original:
* the rank is existentially quantified (`∃ n, ...`) instead of being a free variable;
* the root pairing is assumed irreducible (`[P.IsIrreducible]`) and to have finitely many roots
  (`[Finite ι]`);
* the exceptional types are written `CartanMatrix.E₆`, `CartanMatrix.E₇`, `CartanMatrix.E₈`. -/
theorem classification_root_corrected [Finite ι] [P.IsIrreducible] : ∃ n : ℕ,
    CartanEquiv (CartanMatrix.A n) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.B n) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.C n) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.D n) b.cartanMatrix ∨
    CartanEquiv CartanMatrix.E₆ b.cartanMatrix ∨
    CartanEquiv CartanMatrix.E₇ b.cartanMatrix ∨
    CartanEquiv CartanMatrix.E₈ b.cartanMatrix ∨
    CartanEquiv CartanMatrix.F₄ b.cartanMatrix ∨
    CartanEquiv CartanMatrix.G₂ b.cartanMatrix := by
  set m := Fintype.card b.support
  let e : b.support ≃ Fin m := Fintype.equivFin _
  let C : Matrix (Fin m) (Fin m) ℤ := Matrix.reindex e e b.cartanMatrix
  have hCapp : ∀ i j, C i j = b.cartanMatrix (e.symm i) (e.symm j) := fun i j => rfl
  have hG : DynkinAux.Good C := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i; rw [hCapp]; exact b.cartanMatrix_apply_same _
    · intro i j hij
      rw [hCapp]
      exact b.cartanMatrix_le_zero_of_ne _ _ (e.symm.injective.ne hij)
    · intro i j
      rw [hCapp, hCapp]
      exact b.cartanMatrix_apply_eq_zero_iff_symm
    · intro S hS hSu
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
    · have hS : SymmMatrix C = (SymmMatrix b.cartanMatrix).submatrix e.symm e.symm := by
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
  obtain ⟨n, h⟩ := DynkinAux.classify hG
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
