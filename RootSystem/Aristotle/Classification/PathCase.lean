import Classification.Basic

/-!
# The case without branch vertex: types `A`, `B`, `C`, `F₄`, `G₂`
-/

open Finset Matrix

namespace DynkinAux

variable {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ}

lemma three_le_degree {a b c d : Fin m} (hb : a ≠ b ∧ C a b ≠ 0) (hc : a ≠ c ∧ C a c ≠ 0)
    (hd : a ≠ d ∧ C a d ≠ 0) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : 3 ≤ degree C a := by
  unfold degree neighborSet
  have hsub : ({b, c, d} : Finset (Fin m)) ⊆ Finset.univ.filter (fun j => C a j ≠ 0 ∧ a ≠ j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [*]
  have h3 : ({b, c, d} : Finset (Fin m)).card = 3 :=
    Finset.card_eq_three.mpr ⟨b, c, d, hbc, hbd, hcd, rfl⟩
  exact h3 ▸ Finset.card_le_card hsub

/-- If all degrees are at most two, the Dynkin diagram is a path. -/
lemma exists_pathOrder (hG : Good C) (hdeg : ∀ i, degree C i ≤ 2) (hm : 0 < m) :
    ∃ g, PathOrder C g := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨g, h1, h2, h3⟩ := exists_path_order (α := Fin m) (fun i j => i ≠ j ∧ C i j ≠ 0)
    (fun a b h => ⟨h.1.symm, hG.symm_ne_zero h.2⟩) (fun a h => h.1 rfl)
    (by
      intro S hS hSu
      obtain ⟨i, hi, j, hj, h⟩ := hG.indec S hS.ne_empty hSu
      exact ⟨i, hi, j, hj, fun e => hj (e ▸ hi), h⟩)
    (by
      intro k hk f hf
      exact no_cycle C hG.gcm k hk f (fun i => (hf i).2) hG.pd)
    (by
      intro a b c d hb hc hd
      by_contra hne
      push_neg at hne
      have := three_le_degree hb hc hd hne.1 hne.2.1 hne.2.2
      have := hdeg a
      omega)
  simp only [Fintype.card_fin] at h1 h2 h3
  refine ⟨g, ⟨h1, h2, fun i j hi hj => ?_⟩⟩
  rw [← h3 i j hi hj]
  exact ⟨fun ⟨hne, hc⟩ => ⟨fun e => hne (h1 i j hi hj e), hc⟩,
    fun ⟨hne, hc⟩ => ⟨fun e => hne (by rw [e]), hc⟩⟩

namespace PathOrder

variable {g : ℕ → Fin m}

lemma rev (h : PathOrder C g) : PathOrder C (fun i => g (m - 1 - i)) where
  inj i j hi hj e := by have := h.inj _ _ (by omega) (by omega) e; omega
  surj x := by
    obtain ⟨i, hi, rfl⟩ := h.surj x
    exact ⟨m - 1 - i, by omega, by congr 1; omega⟩
  adj i j hi hj := by
    constructor
    · rintro ⟨hne, hc⟩
      have := (h.adj _ _ (by omega) (by omega)).mp ⟨by omega, hc⟩
      omega
    · intro hh
      have := (h.adj (m - 1 - i) (m - 1 - j) (by omega) (by omega)).mpr (by omega)
      exact ⟨by omega, this.2⟩

lemma ne (h : PathOrder C g) {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) : g i ≠ g j :=
  fun e => hij (h.inj i j hi hj e)

lemma adj_of (h : PathOrder C g) {a b : ℕ} (ha : a < m) (hb : b < m)
    (hab : a + 1 = b ∨ b + 1 = a) : C (g a) (g b) ≠ 0 :=
  ((h.adj a b ha hb).mpr hab).2

lemma far (h : PathOrder C g) {i j : ℕ} (hi : i < m) (hj : j < m) (hne : i ≠ j)
    (h1 : i + 1 ≠ j) (h2 : j + 1 ≠ i) : C (g i) (g j) = 0 := by
  by_contra hc
  have := (h.adj i j hi hj).mp ⟨hne, hc⟩
  omega

end PathOrder

/-- The weight of the edge `g k - g (k+1)`. -/
def wt (C : Matrix (Fin m) (Fin m) ℤ) (g : ℕ → Fin m) (k : ℕ) : ℤ :=
  C (g k) (g (k + 1)) * C (g (k + 1)) (g k)

variable {g : ℕ → Fin m}

lemma wt_cases (hG : Good C) (h : PathOrder C g) {k : ℕ} (hk : k + 1 < m) :
    (C (g k) (g (k + 1)) = -1 ∧ C (g (k + 1)) (g k) = -1) ∨
    (C (g k) (g (k + 1)) = -1 ∧ C (g (k + 1)) (g k) = -2) ∨
    (C (g k) (g (k + 1)) = -2 ∧ C (g (k + 1)) (g k) = -1) ∨
    (C (g k) (g (k + 1)) = -1 ∧ C (g (k + 1)) (g k) = -3) ∨
    (C (g k) (g (k + 1)) = -3 ∧ C (g (k + 1)) (g k) = -1) :=
  hG.edge (h.ne (by omega) hk (by omega)) (h.adj_of (by omega) hk (Or.inl rfl))

lemma wt_rev {k : ℕ} (hk : k + 1 < m) :
    wt C (fun i => g (m - 1 - i)) k = wt C g (m - 2 - k) := by
  unfold wt
  have e1 : m - 1 - k = m - 2 - k + 1 := by omega
  have e2 : m - 1 - (k + 1) = m - 2 - k := by omega
  simp only [e1, e2]
  ring

/-- Two edges of weight `≥ 2` are impossible (extended diagram `C̃`). -/
lemma two_nonsimple_false (hG : Good C) (h : PathOrder C g) {k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    (hk₂ : k₂ + 1 < m) (hw₁ : 2 ≤ wt C g k₁) (hw₂ : 2 ≤ wt C g k₂) : False := by
  refine no_Ctilde C hG.gcm hG.pd (k₂ - k₁ - 1) (fun a => g (k₁ + a)) ?_ ?_ ?_ ?_
  · intro a b ha hb e
    have := h.inj _ _ (by omega) (by omega) e
    omega
  · intro a ha
    exact h.adj_of (by omega) (by omega) (by omega)
  · simpa [wt] using hw₁
  · have e1 : k₁ + (k₂ - k₁ - 1 + 1) = k₂ := by omega
    have e2 : k₁ + (k₂ - k₁ - 1 + 2) = k₂ + 1 := by omega
    simp only [e1, e2]
    exact hw₂

lemma nonsimple_unique (hG : Good C) (h : PathOrder C g) {k : ℕ} (hk : k + 1 < m)
    (hw : 2 ≤ wt C g k) : ∀ k', k' + 1 < m → k' ≠ k → wt C g k' = 1 := by
  intro k' hk' hne
  have hc : 2 ≤ wt C g k' ∨ wt C g k' = 1 := by
    rcases wt_cases hG h hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [wt, h1, h2]
  rcases hc with hc | hc
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (two_nonsimple_false hG h hlt hk hc hw).elim
    · exact (two_nonsimple_false hG h hlt hk' hw hc).elim
  · exact hc

/-- An edge of weight `3` only occurs in rank two (extended diagram `G̃₂`). -/
lemma triple_rank_two (hG : Good C) (h : PathOrder C g) {k : ℕ} (hk : k + 1 < m)
    (hw : 3 ≤ wt C g k) : m = 2 ∧ k = 0 := by
  by_contra hcon
  have hm : 3 ≤ m := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine no_G2tilde C hG.gcm hG.pd (a := g 2) (b := g 1) (c := g 0) (h.ne (by omega) (by omega)
      (by omega)) (h.ne (by omega) (by omega) (by omega)) (h.ne (by omega) (by omega) (by omega))
      (h.adj_of (by omega) (by omega) (by omega)) ?_
    simp only [wt] at hw
    linarith [mul_comm (C (g 0) (g 1)) (C (g 1) (g 0))]
  · refine no_G2tilde C hG.gcm hG.pd (a := g (k - 1)) (b := g k) (c := g (k + 1))
      (h.ne (by omega) (by omega) (by omega)) (h.ne (by omega) (by omega) (by omega))
      (h.ne (by omega) (by omega) (by omega)) (h.adj_of (by omega) (by omega) (by omega)) hw

/-- An interior edge of weight `≥ 2` only occurs for `F₄` (extended diagram `F̃₄`). -/
lemma double_interior (hG : Good C) (h : PathOrder C g) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k + 3 ≤ m) (hw : 2 ≤ wt C g k) : m = 4 ∧ k = 1 := by
  by_contra hcon
  rcases Nat.lt_or_ge k 2 with hk | hk
  · -- `k = 1` and `m ≥ 5`
    have hk1' : k = 1 := by omega
    subst hk1'
    refine no_F4tilde C hG.gcm hG.pd (fun a => g (4 - a)) ?_ ?_ ?_ ?_ ?_
    · intro a b ha hb e
      have := h.inj _ _ (by omega) (by omega) e
      omega
    · exact h.adj_of (by omega) (by omega) (by omega)
    · exact h.adj_of (by omega) (by omega) (by omega)
    · simp only [wt] at hw
      show 2 ≤ C (g 2) (g 1) * C (g 1) (g 2)
      linarith [mul_comm (C (g 1) (g 2)) (C (g 2) (g 1))]
    · exact h.adj_of (by omega) (by omega) (by omega)
  · refine no_F4tilde C hG.gcm hG.pd (fun a => g (k - 2 + a)) ?_ ?_ ?_ ?_ ?_
    · intro a b ha hb e
      have := h.inj _ _ (by omega) (by omega) e
      omega
    · exact h.adj_of (by omega) (by omega) (by omega)
    · exact h.adj_of (by omega) (by omega) (by omega)
    · show 2 ≤ C (g (k - 2 + 2)) (g (k - 2 + 3)) * C (g (k - 2 + 3)) (g (k - 2 + 2))
      have e1 : k - 2 + 2 = k := by omega
      have e2 : k - 2 + 3 = k + 1 := by omega
      rw [e1, e2]
      exact hw
    · exact h.adj_of (by omega) (by omega) (by omega)

/-- Explicit entries of `C` along a path whose edges are all simple except possibly `k`. -/
lemma entry_formula (hG : Good C) (h : PathOrder C g) (k : ℕ)
    (hsimple : ∀ k', k' + 1 < m → k' ≠ k → wt C g k' = 1) {i j : ℕ} (hi : i < m) (hj : j < m) :
    C (g i) (g j) =
      if i = j then 2
      else if i + 1 = j then (if i = k then C (g k) (g (k + 1)) else -1)
      else if j + 1 = i then (if j = k then C (g (k + 1)) (g k) else -1)
      else 0 := by
  have simple : ∀ k', k' + 1 < m → k' ≠ k →
      C (g k') (g (k' + 1)) = -1 ∧ C (g (k' + 1)) (g k') = -1 := by
    intro k' hk' hne
    have := hsimple k' hk' hne
    rcases wt_cases hG h hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all [wt]
  split_ifs with h1 h2 h3 h4 h5
  · subst h1; exact hG.gcm.diag _
  · subst h2; subst h3; rfl
  · subst h2; exact (simple i hj h3).1
  · subst h4; subst h5; rfl
  · subst h4; exact (simple j hi h5).2
  · exact h.far hi hj h1 h2 h4

/-! ### Identifying the types -/

lemma typeA (hG : Good C) (h : PathOrder C g) (hsimple : ∀ k, k + 1 < m → wt C g k = 1) :
    CartanEquiv (CartanMatrix.A m) C := by
  refine cartanEquiv_of_order _ C g h.inj (fun k => k.val) Fin.val_injective (fun k => k.isLt)
    rfl fun k l => ?_
  rw [entry_formula hG h m (fun k' hk' _ => hsimple k' hk') k.isLt l.isLt]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

lemma typeBC (hG : Good C) (h : PathOrder C g) (hm : 2 ≤ m) (hw : wt C g (m - 2) = 2) :
    CartanEquiv (CartanMatrix.B m) C ∨ CartanEquiv (CartanMatrix.C m) C := by
  have hsimple := nonsimple_unique hG h (k := m - 2) (by omega) hw.ge
  have hk : m - 2 + 1 < m := by omega
  rcases wt_cases hG h hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [wt, h1, h2] at hw
  · right
    refine cartanEquiv_of_order _ C g h.inj (fun k => k.val) Fin.val_injective
      (fun k => k.isLt) rfl fun k l => ?_
    rw [entry_formula hG h (m - 2) hsimple k.isLt l.isLt, h1, h2]
    simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  · left
    refine cartanEquiv_of_order _ C g h.inj (fun k => k.val) Fin.val_injective
      (fun k => k.isLt) rfl fun k l => ?_
    rw [entry_formula hG h (m - 2) hsimple k.isLt l.isLt, h1, h2]
    simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  · simp [wt, h1, h2] at hw
  · simp [wt, h1, h2] at hw

lemma typeF4_aux (hG : Good C) (h : PathOrder C g) (hm : m = 4) (hw : wt C g 1 = 2)
    (h1 : C (g 1) (g 2) = -2) (h2 : C (g 2) (g 1) = -1) : CartanEquiv CartanMatrix.F₄ C := by
  have hsimple := nonsimple_unique hG h (k := 1) (by omega) hw.ge
  subst hm
  refine cartanEquiv_of_order _ C g h.inj (fun k => k.val) Fin.val_injective
    (fun k => k.isLt) rfl fun k l => ?_
  rw [entry_formula hG h 1 hsimple k.isLt l.isLt]
  fin_cases k <;> fin_cases l <;> simp [CartanMatrix.F₄, h1, h2]

lemma typeF4 (hG : Good C) (h : PathOrder C g) (hm : m = 4) (hw : wt C g 1 = 2) :
    CartanEquiv CartanMatrix.F₄ C := by
  subst hm
  rcases wt_cases hG h (k := 1) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [wt, h1, h2] at hw
  · refine typeF4_aux hG h.rev rfl ?_ ?_ ?_
    · rw [wt_rev (by omega)]; exact hw
    · exact h2
    · exact h1
  · exact typeF4_aux hG h rfl hw h1 h2
  · simp [wt, h1, h2] at hw
  · simp [wt, h1, h2] at hw

lemma typeG2_aux (hG : Good C) (h : PathOrder C g) (hm : m = 2)
    (h1 : C (g 0) (g 1) = -3) (h2 : C (g 1) (g 0) = -1) : CartanEquiv CartanMatrix.G₂ C := by
  subst hm
  refine cartanEquiv_of_order _ C g h.inj (fun k => k.val) Fin.val_injective
    (fun k => k.isLt) rfl fun k l => ?_
  have hd : ∀ i, C i i = 2 := hG.gcm.diag
  fin_cases k <;> fin_cases l <;> simp [CartanMatrix.G₂, h1, h2, hd]

lemma typeG2 (hG : Good C) (h : PathOrder C g) (hm : m = 2) (hw : wt C g 0 = 3) :
    CartanEquiv CartanMatrix.G₂ C := by
  subst hm
  rcases wt_cases hG h (k := 0) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [wt, h1, h2] at hw
  · simp [wt, h1, h2] at hw
  · simp [wt, h1, h2] at hw
  · exact typeG2_aux hG h.rev rfl h2 h1
  · exact typeG2_aux hG h rfl h1 h2

/-- Classification when the Dynkin diagram is a path. -/
theorem classify_path (hG : Good C) (h : PathOrder C g) : IsClassified C := by
  by_cases hall : ∀ k, k + 1 < m → wt C g k = 1
  · exact ⟨m, Or.inl (typeA hG h hall)⟩
  push_neg at hall
  obtain ⟨k, hk, hw1⟩ := hall
  have hw : wt C g k = 2 ∨ wt C g k = 3 := by
    rcases wt_cases hG h hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all [wt]
  rcases hw with hw | hw
  · by_cases hkm : k = m - 2
    · subst hkm
      rcases typeBC hG h (by omega) hw with h' | h'
      · exact ⟨m, Or.inr (Or.inl h')⟩
      · exact ⟨m, Or.inr (Or.inr (Or.inl h'))⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hw' : wt C (fun i => g (m - 1 - i)) (m - 2) = 2 := by
        rw [wt_rev (by omega), show m - 2 - (m - 2) = 0 by omega]; exact hw
      rcases typeBC hG h.rev (by omega) hw' with h' | h'
      · exact ⟨m, Or.inr (Or.inl h')⟩
      · exact ⟨m, Or.inr (Or.inr (Or.inl h'))⟩
    obtain ⟨hm4, rfl⟩ := double_interior hG h (k := k) (by omega) (by omega) hw.ge
    exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (typeF4 hG h hm4 hw))))))))⟩
  · obtain ⟨hm2, rfl⟩ := triple_rank_two hG h hk hw.ge
    exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (typeG2 hG h hm2 hw))))))))⟩

end DynkinAux
