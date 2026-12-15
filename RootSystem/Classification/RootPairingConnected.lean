/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# The Dynkin diagram of an irreducible root pairing is connected

Mathlib's `RootPairing.Base.induction_on_cartanMatrix` assumes that the root pairing is reduced.
Here we prove connectedness of the Dynkin diagram (in the form needed for indecomposability of
the Cartan matrix) without the reducedness assumption, for root pairings over `ℝ`.
-/

open Function Set Submodule

namespace DynkinAux

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} [P.IsCrystallographic] [Finite ι] (b : P.Base)

/-- The roots which are integral combinations of the simple roots indexed by `X`. -/
def InSpan (X : Set ι) (k : ι) : Prop :=
  ∃ f : ι → ℤ, (∀ l, f l ≠ 0 → l ∈ X) ∧ P.root k = ∑ l ∈ b.support, f l • P.root l

omit [P.IsCrystallographic] [Finite ι] in
lemma pairing_of_sum (f : ι → ℤ) (k j : ι) (hk : P.root k = ∑ l ∈ b.support, f l • P.root l) :
    P.pairing k j = ∑ l ∈ b.support, (f l : ℝ) * P.pairing l j := by
  rw [← P.root_coroot'_eq_pairing, hk, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_zsmul, P.root_coroot'_eq_pairing, zsmul_eq_mul]

omit [P.IsCrystallographic] [Finite ι] in
lemma pairing_eq_zero_of_inSpan {X Y : Set ι} (hXY : ∀ l ∈ X, ∀ t ∈ Y, P.pairing l t = 0)
    {k : ι} (hk : InSpan b X k) {t : ι} (ht : t ∈ Y) : P.pairing k t = 0 := by
  obtain ⟨f, hf, hk⟩ := hk
  rw [pairing_of_sum b f k t hk]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hfl : f l = 0
  · simp [hfl]
  · simp [hXY l (hf l hfl) t ht]

omit [P.IsCrystallographic] [Finite ι] in
/-- If `α_i` lies in the span of the simple roots `X` and `α_j` is a simple root orthogonal
to `X`, then `α_i + α_j` is not a root. -/
lemma not_root_add {X Y : Set ι} (hXY : ∀ l, l ∈ X → l ∉ Y)
    (hpXY : ∀ l ∈ X, ∀ t ∈ Y, P.pairing l t = 0) (hXs : X ⊆ b.support)
    {i j k : ι} (hi : InSpan b X i) (hjY : j ∈ Y) (hjs : j ∈ b.support)
    (hk : P.root k = P.root i + P.root j) : False := by
  classical
  have hpij : P.pairing i j = 0 := pairing_eq_zero_of_inSpan b hpXY hi hjY
  obtain ⟨f, hf, hi⟩ := hi
  have hfj : f j = 0 := by
    by_contra h
    exact hXY j (hf j h) hjY
  have hfs : ∀ l, f l ≠ 0 → l ∈ b.support := fun l hl => hXs (hf l hl)
  -- the root `α_i + α_j`
  let f₁ : ι → ℤ := fun l => f l + if l = j then 1 else 0
  have hsum1 : ∑ l ∈ b.support, f₁ l • P.root l = P.root k := by
    simp only [f₁, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', ite_eq_left hjs, ← hi, hk]
  have hsupp1 : f₁.support ⊆ b.support := by
    intro l hl
    simp only [Function.mem_support, f₁] at hl
    by_cases hlj : l = j
    · rw [hlj]; exact hjs
    · rw [ite_eq_right hlj, add_zero] at hl; exact hfs l hl
  have hfnn : ∀ l, 0 ≤ f l := by
    rcases b.pos_or_neg_of_sum_smul_root_mem f₁ ⟨k, hsum1.symm⟩ hsupp1 with h1 | h1
    · intro l
      have := h1.le l
      by_cases hlj : l = j
      · rw [hlj, hfj]
      · simpa [f₁, hlj] using this
    · exfalso
      have := h1.le j
      simp [f₁, hfj] at this
  -- the root `s_j (α_i + α_j) = α_i - α_j`
  have hpkj : P.pairing k j = 2 := by
    rw [← P.root_coroot'_eq_pairing, hk, map_add, P.root_coroot'_eq_pairing,
      P.root_coroot'_eq_pairing, P.pairing_same, hpij, zero_add]
  let f₂ : ι → ℤ := fun l => f l - if l = j then 1 else 0
  have hsum2 : ∑ l ∈ b.support, f₂ l • P.root l = P.root (P.reflectionPerm j k) := by
    rw [P.root_reflectionPerm, P.reflection_apply_root, hpkj, hk]
    simp only [f₂, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', ite_eq_left hjs, ← hi]
    module
  have hsupp2 : f₂.support ⊆ b.support := by
    intro l hl
    simp only [Function.mem_support, f₂] at hl
    by_cases hlj : l = j
    · rw [hlj]; exact hjs
    · rw [ite_eq_right hlj, sub_zero] at hl; exact hfs l hl
  rcases b.pos_or_neg_of_sum_smul_root_mem f₂ ⟨_, hsum2.symm⟩ hsupp2 with h2 | h2
  · have := h2.le j
    simp [f₂, hfj] at this
  · have hf0 : ∀ l, f l = 0 := by
      intro l
      by_cases hlj : l = j
      · rw [hlj, hfj]
      · have := h2.le l
        simp only [f₂, ite_eq_right hlj, sub_zero, Pi.zero_apply] at this
        exact le_antisymm this (hfnn l)
    apply P.ne_zero i
    rw [hi]
    exact Finset.sum_eq_zero fun l _ => by simp [hf0 l]

/-- **Connectedness of the Dynkin diagram** of an irreducible crystallographic root pairing
(no reducedness assumption). -/
theorem exists_cartanMatrix_ne_zero [P.IsIrreducible] (S : Set b.support) (hS : S.Nonempty)
    (hSu : S ≠ Set.univ) : ∃ i ∈ S, ∃ j ∉ S, b.cartanMatrix i j ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  let A : Set ι := Subtype.val '' S
  let B : Set ι := Subtype.val '' Sᶜ
  have hAs : A ⊆ b.support := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hBs : B ⊆ b.support := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hAB : ∀ l ∈ A, ∀ t ∈ B, P.pairing l t = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (b.cartanMatrix_apply_eq_zero_iff_pairing).mp (hcon x hx y hy)
  have hBA : ∀ l ∈ B, ∀ t ∈ A, P.pairing l t = 0 := fun l hl t ht =>
    P.pairing_eq_zero_iff'.mp (hAB t ht l hl)
  have hdAB : ∀ l, l ∈ A → l ∉ B := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact hy (Subtype.ext hyx ▸ hx)
  have hdBA : ∀ l, l ∈ B → l ∉ A := fun l hl hl' => hdAB l hl' hl
  have hmemAB : ∀ l ∈ b.support, l ∈ A ∨ l ∈ B := by
    intro l hl
    by_cases h : (⟨l, hl⟩ : b.support) ∈ S
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr ⟨_, h, rfl⟩
  -- every root lies in the span of `A` or in the span of `B`
  have key : ∀ k, InSpan b A k ∨ InSpan b B k := by
    intro k
    refine b.induction_add (p := fun k => InSpan b A k ∨ InSpan b B k) k ?_ ?_ ?_
    · intro i hi
      have hneg : P.root (P.reflectionPerm i i) = -P.root i := by
        rw [P.root_reflectionPerm, P.reflection_apply_self]
      rcases hi with ⟨f, hf, hi⟩ | ⟨f, hf, hi⟩
      · refine Or.inl ⟨-f, fun l hl => hf l (by simpa using hl), ?_⟩
        rw [hneg, hi, ← Finset.sum_neg_distrib]
        simp
      · refine Or.inr ⟨-f, fun l hl => hf l (by simpa using hl), ?_⟩
        rw [hneg, hi, ← Finset.sum_neg_distrib]
        simp
    · intro i hi
      have hsum : P.root i = ∑ l ∈ b.support, (if l = i then (1 : ℤ) else 0) • P.root l := by
        simp [ite_smul, Finset.sum_ite_eq', hi]
      rcases hmemAB i hi with h | h
      · exact Or.inl ⟨_, fun l hl => by by_cases hli : l = i <;> simp_all, hsum⟩
      · exact Or.inr ⟨_, fun l hl => by by_cases hli : l = i <;> simp_all, hsum⟩
    · intro i j k hk hi hj
      have add_case : ∀ X : Set ι, InSpan b X i → j ∈ X → InSpan b X k := by
        rintro X ⟨f, hf, hi⟩ hjX
        refine ⟨fun l => f l + if l = j then 1 else 0, fun l hl => ?_, ?_⟩
        · by_cases hlj : l = j
          · rw [hlj]; exact hjX
          · simp only [ite_eq_right hlj, add_zero] at hl; exact hf l hl
        · simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', ite_eq_left hj, ← hi, hk]
      rcases hi with hi | hi <;> rcases hmemAB j hj with hjA | hjB
      · exact Or.inl (add_case A hi hjA)
      · exact (not_root_add b hdAB hAB hAs hi hjB hj hk).elim
      · exact (not_root_add b hdBA hBA hBs hi hjA hj hk).elim
      · exact Or.inr (add_case B hi hjB)
  -- the span of the roots in `A` is invariant under all reflections
  let q : Submodule ℝ M := span ℝ ((P.root ∘ Subtype.val) '' S)
  have hrootq : ∀ l ∈ A, P.root l ∈ q := by
    rintro _ ⟨x, hx, rfl⟩
    exact subset_span ⟨x, hx, rfl⟩
  have hq : ∀ k, q ∈ Module.End.invtSubmodule (P.reflection k) := by
    intro k
    rw [Module.End.mem_invtSubmodule]
    intro x hx
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, P.reflection_apply]
    rcases key k with ⟨f, hf, hk⟩ | hkB
    · apply q.sub_mem hx
      apply q.smul_mem
      rw [hk]
      refine q.sum_mem fun l _ => ?_
      by_cases hfl : f l = 0
      · simp [hfl]
      · exact zsmul_mem (hrootq l (hf l hfl)) _
    · have : P.coroot' k x = 0 := by
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨l, hl, rfl⟩ := hy
          rw [Function.comp_apply, P.root_coroot'_eq_pairing]
          exact P.pairing_eq_zero_iff'.mp
            (pairing_eq_zero_of_inSpan b hBA hkB ⟨l, hl, rfl⟩)
        | zero => simp
        | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
        | smul a x _ hx => rw [map_smul, hx, smul_zero]
      rw [this, zero_smul, sub_zero]
      exact hx
  have hq0 : q ≠ ⊥ := by
    obtain ⟨s, hs⟩ := hS
    rw [Submodule.ne_bot_iff]
    exact ⟨P.root s, subset_span ⟨s, hs, rfl⟩, P.ne_zero _⟩
  have htop := RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection q hq hq0
  obtain ⟨t, ht⟩ : ∃ t, t ∉ S := by
    by_contra h
    push Not at h
    exact hSu (Set.eq_univ_of_forall h)
  have hmem : P.root t ∈ q := htop ▸ Submodule.mem_top
  exact b.linearIndepOn_root.linearIndependent.notMem_span_image ht hmem

end DynkinAux
