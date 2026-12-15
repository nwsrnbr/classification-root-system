import Classification.PathCase

/-!
# Diagrams with a branch vertex: types `D`, `E₆`, `E₇`, `E₈`

We work with a `BranchOrder`: the diagram is a path `g 0 - ⋯ - g (m-2)` with an extra leaf
`g (m-1)` attached to `g s`.
-/

open Finset Matrix

namespace DynkinAux

variable {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ}

/-- Reversal of the path part of a branch ordering. -/
def revg (m : ℕ) (g : ℕ → Fin m) : ℕ → Fin m := fun i => if i < m - 1 then g (m - 2 - i) else g i

lemma model_rev (m s i j : ℕ) (hi : i < m) (hj : j < m) (hs1 : 1 ≤ s) (hs2 : s + 3 ≤ m) :
    Model m (m - 2 - s) i j ↔
      Model m s (if i < m - 1 then m - 2 - i else i) (if j < m - 1 then m - 2 - j else j) := by
  unfold Model
  split_ifs <;> omega

namespace BranchOrder

variable {g : ℕ → Fin m} {s : ℕ}

lemma ne (h : BranchOrder C g s) {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) :
    g i ≠ g j :=
  fun e => hij (h.inj i j hi hj e)

lemma adj_of (h : BranchOrder C g s) {i j : ℕ} (hi : i < m) (hj : j < m) (hm : Model m s i j) :
    C (g i) (g j) ≠ 0 :=
  ((h.adj i j hi hj).mpr hm).2

lemma not_adj (h : BranchOrder C g s) {i j : ℕ} (hi : i < m) (hj : j < m) (hne : i ≠ j)
    (hm : ¬ Model m s i j) : C (g i) (g j) = 0 := by
  by_contra hc
  exact hm ((h.adj i j hi hj).mp ⟨hne, hc⟩)

lemma model_of (h : BranchOrder C g s) {i j : ℕ} (hi : i < m) (hj : j < m) (hne : i ≠ j)
    (hc : C (g i) (g j) ≠ 0) : Model m s i j :=
  (h.adj i j hi hj).mp ⟨hne, hc⟩

lemma rev (h : BranchOrder C g s) : BranchOrder C (revg m g) (m - 2 - s) where
  hs1 := by have := h.hs2; omega
  hs2 := by have := h.hs1; have := h.hs2; omega
  inj i j hi hj e := by
    unfold revg at e
    split_ifs at e with h1 h2 h2
    · have := h.inj _ _ (by omega) (by omega) e; omega
    · have := h.inj _ _ (by omega) (by omega) e; omega
    · have := h.inj _ _ (by omega) (by omega) e; omega
    · omega
  surj x := by
    obtain ⟨i, hi, rfl⟩ := h.surj x
    by_cases hi' : i < m - 1
    · refine ⟨m - 2 - i, by omega, ?_⟩
      simp only [revg, show m - 2 - i < m - 1 by omega, if_true]
      congr 1; omega
    · exact ⟨i, hi, by simp [revg, hi']⟩
  adj i j hi hj := by
    have hs1 := h.hs1
    have hs2 := h.hs2
    have key := h.adj (if i < m - 1 then m - 2 - i else i) (if j < m - 1 then m - 2 - j else j)
      (by split_ifs <;> omega) (by split_ifs <;> omega)
    have ei : revg m g i = g (if i < m - 1 then m - 2 - i else i) := by
      unfold revg; split_ifs <;> rfl
    have ej : revg m g j = g (if j < m - 1 then m - 2 - j else j) := by
      unfold revg; split_ifs <;> rfl
    rw [ei, ej]
    have hm := model_rev m s i j hi hj hs1 hs2
    constructor
    · rintro ⟨hne, hc⟩
      exact hm.mpr (key.mp ⟨by split_ifs <;> omega, hc⟩)
    · intro hh
      have := key.mpr (hm.mp hh)
      exact ⟨by split_ifs at this <;> omega, this.2⟩

lemma revg_s (h : BranchOrder C g s) : revg m g (m - 2 - s) = g s := by
  have := h.hs1; have := h.hs2
  simp only [revg, show m - 2 - s < m - 1 by omega, if_true]
  congr 1; omega

lemma revg_s_pred (h : BranchOrder C g s) : revg m g (m - 2 - s - 1) = g (s + 1) := by
  have := h.hs1; have := h.hs2
  simp only [revg, show m - 2 - s - 1 < m - 1 by omega, if_true]
  congr 1; omega

end BranchOrder

/-! ### Branch sizes -/

lemma branchSize_pred {g : ℕ → Fin m} {s : ℕ} (h : BranchOrder C g s) :
    branchSize C (g s) (g (s - 1)) = s := by
  have hs1 := h.hs1
  have hs2 := h.hs2
  have hset : branchSet C (g s) (g (s - 1)) = ↑((Finset.range s).image g) := by
    ext w
    simp only [branchSet, reachExcl, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range,
      Set.mem_image, Set.mem_Iio]
    constructor
    · intro hw
      induction hw with
      | refl => exact ⟨s - 1, by omega, rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨j, hj, rfl⟩ := ih
        obtain ⟨hne, -, hcu, hc⟩ := hbc
        obtain ⟨j', hj', rfl⟩ := h.surj c
        have hjj' : j ≠ j' := fun e => hne (e ▸ rfl)
        have hj's : j' ≠ s := fun e => hcu (e ▸ rfl)
        have := h.model_of (by omega) hj' hjj' hc
        unfold Model at this
        exact ⟨j', by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have key : ∀ n, n < s → Relation.ReflTransGen (adjExcl C (g s)) (g (s - 1))
          (g (s - 1 - n)) := by
        intro n
        induction n with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ n ih =>
          intro hn
          refine (ih (by omega)).tail ⟨?_, ?_, ?_, ?_⟩
          · exact h.ne (by omega) (by omega) (by omega)
          · exact h.ne (by omega) (by omega) (by omega)
          · exact h.ne (by omega) (by omega) (by omega)
          · exact h.adj_of (by omega) (by omega) (by unfold Model; omega)
      have := key (s - 1 - j) (by omega)
      rwa [show s - 1 - (s - 1 - j) = j by omega] at this
  unfold branchSize
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb e
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  exact h.inj a b (by omega) (by omega) e

lemma branchSize_succ {g : ℕ → Fin m} {s : ℕ} (h : BranchOrder C g s) :
    branchSize C (g s) (g (s + 1)) = m - 2 - s := by
  have := branchSize_pred h.rev
  rwa [h.revg_s, h.revg_s_pred] at this

lemma branchSize_last {g : ℕ → Fin m} {s : ℕ} (h : BranchOrder C g s) :
    branchSize C (g s) (g (m - 1)) = 1 := by
  have hs1 := h.hs1
  have hs2 := h.hs2
  have hset : branchSet C (g s) (g (m - 1)) = {g (m - 1)} := by
    ext w
    simp only [branchSet, reachExcl, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hw
      induction hw with
      | refl => rfl
      | @tail b c _ hbc ih =>
        subst ih
        obtain ⟨hne, -, hcu, hc⟩ := hbc
        obtain ⟨j', hj', rfl⟩ := h.surj c
        have hjj' : m - 1 ≠ j' := fun e => hne (e ▸ rfl)
        have hj's : j' ≠ s := fun e => hcu (e ▸ rfl)
        have := h.model_of (by omega) hj' hjj' hc
        unfold Model at this
        omega
    · rintro rfl; exact Relation.ReflTransGen.refl
  unfold branchSize
  rw [hset, Set.ncard_singleton]

/-! ### All edges are simple -/

lemma simple_right {g : ℕ → Fin m} {s : ℕ} (hG : Good C) (h : BranchOrder C g s) {i : ℕ}
    (hsi : s ≤ i) (him : i + 2 < m) : wt C g i = 1 := by
  have hs1 := h.hs1
  have hs2 := h.hs2
  have hk : i + 1 < m := by omega
  have hc : C (g i) (g (i + 1)) ≠ 0 := h.adj_of (by omega) hk (by unfold Model; omega)
  rcases hG.edge (h.ne (by omega) hk (by omega)) hc with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [wt, h1, h2]
  all_goals
    exfalso
    have hw : 2 ≤ wt C g i := by simp [wt, h1, h2]
    let k := i - s
    let p : ℕ → Fin m := fun a => if a < k + 3 then g (s - 1 + a) else g (m - 1)
    refine no_Btilde C hG.gcm hG.pd k p ?_ ?_ ?_ ?_
    · intro a b ha hb e
      simp only [p] at e
      split_ifs at e with h1 h2 h2
      · have := h.inj _ _ (by omega) (by omega) e; omega
      · have := h.inj _ _ (by omega) (by omega) e; omega
      · have := h.inj _ _ (by omega) (by omega) e; omega
      · omega
    · intro a ha
      simp only [p, if_pos ha, if_pos (show a < k + 3 by omega)]
      exact h.adj_of (by omega) (by omega) (by unfold Model; omega)
    · simp only [p, if_pos (show 1 < k + 3 by omega), lt_irrefl, if_false]
      exact h.adj_of (by omega) (by omega) (by unfold Model; omega)
    · simp only [p, if_pos (show k + 1 < k + 3 by omega), if_pos (show k + 2 < k + 3 by omega)]
      have e1 : s - 1 + (k + 1) = i := by omega
      have e2 : s - 1 + (k + 2) = i + 1 := by omega
      rw [e1, e2]
      exact hw

lemma simple_leaf {g : ℕ → Fin m} {s : ℕ} (hG : Good C) (h : BranchOrder C g s) :
    C (g s) (g (m - 1)) * C (g (m - 1)) (g s) = 1 := by
  have hs1 := h.hs1
  have hs2 := h.hs2
  have hc : C (g s) (g (m - 1)) ≠ 0 := h.adj_of (by omega) (by omega) (by unfold Model; omega)
  rcases hG.edge (h.ne (by omega) (by omega) (by omega)) hc with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  all_goals
    exfalso
    have hw : 2 ≤ C (g s) (g (m - 1)) * C (g (m - 1)) (g s) := by simp [h1, h2]
    let p : ℕ → Fin m := fun a =>
      if a = 0 then g (s - 1) else if a = 1 then g s else if a = 2 then g (m - 1) else g (s + 1)
    refine no_Btilde C hG.gcm hG.pd 0 p ?_ ?_ ?_ ?_
    · intro a b ha hb e
      have hinj := h.inj
      have ha' : a < 4 := by omega
      have hb' : b < 4 := by omega
      interval_cases a <;> interval_cases b <;> simp only [p] at e <;> norm_num at e <;>
        first | rfl | (have := hinj _ _ (by omega) (by omega) e; omega)
    · intro a ha
      have ha' : a < 2 := by omega
      interval_cases a
      · exact h.adj_of (by omega) (by omega) (by unfold Model; omega)
      · exact h.adj_of (by omega) (by omega) (by unfold Model; omega)
    · exact h.adj_of (by omega) (by omega) (by unfold Model; omega)
    · exact hw

/-- In a branch ordering, all edges are simple. -/
lemma all_simple {g : ℕ → Fin m} {s : ℕ} (hG : Good C) (h : BranchOrder C g s) {i j : ℕ}
    (hi : i < m) (hj : j < m) (hm : Model m s i j) : C (g i) (g j) = -1 := by
  have hs1 := h.hs1
  have hs2 := h.hs2
  have hne : i ≠ j := by unfold Model at hm; omega
  have hc := h.adj_of hi hj hm
  have hprod : C (g i) (g j) * C (g j) (g i) = 1 := by
    unfold Model at hm
    rcases hm with ⟨hij, hj'⟩ | ⟨hji, hi'⟩ | ⟨hi', hjs⟩ | ⟨hj', his⟩
    · subst hij
      by_cases hsi : s ≤ i
      · exact simple_right hG h hsi (by omega)
      · have := simple_right hG h.rev (i := m - 3 - i) (by omega) (by omega)
        unfold wt at this
        simp only [revg, show m - 3 - i < m - 1 by omega, show m - 3 - i + 1 < m - 1 by omega,
          if_true, show m - 2 - (m - 3 - i) = i + 1 by omega,
          show m - 2 - (m - 3 - i + 1) = i by omega] at this
        linarith [mul_comm (C (g i) (g (i + 1))) (C (g (i + 1)) (g i))]
    · subst hji
      by_cases hsi : s ≤ j
      · have := simple_right hG h hsi (by omega)
        unfold wt at this
        linarith [mul_comm (C (g j) (g (j + 1))) (C (g (j + 1)) (g j))]
      · have := simple_right hG h.rev (i := m - 3 - j) (by omega) (by omega)
        unfold wt at this
        simp only [revg, show m - 3 - j < m - 1 by omega, show m - 3 - j + 1 < m - 1 by omega,
          if_true, show m - 2 - (m - 3 - j) = j + 1 by omega,
          show m - 2 - (m - 3 - j + 1) = j by omega] at this
        exact this
    · have := simple_leaf hG h
      rw [show i = m - 1 by omega, hjs]
      linarith [mul_comm (C (g s) (g (m - 1))) (C (g (m - 1)) (g s))]
    · rw [show j = m - 1 by omega, his]
      exact simple_leaf hG h
  rcases hG.edge (h.ne hi hj hne) hc with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all

/-- The explicit entries of `C` along a branch ordering. -/
def modelMat (m s i j : ℕ) : ℤ := if i = j then 2 else if Model m s i j then -1 else 0

lemma entry_modelMat {g : ℕ → Fin m} {s : ℕ} (hG : Good C) (h : BranchOrder C g s) {i j : ℕ}
    (hi : i < m) (hj : j < m) : C (g i) (g j) = modelMat m s i j := by
  unfold modelMat
  split_ifs with h1 h2
  · subst h1; exact hG.gcm.diag _
  · exact all_simple hG h hi hj h2
  · exact h.not_adj hi hj h1 h2

/-! ### Identifying the types -/

lemma typeD {g : ℕ → Fin m} {s : ℕ} (hG : Good C) (h : BranchOrder C g s) (hs : s + 3 = m) :
    CartanEquiv (CartanMatrix.D m) C := by
  refine cartanEquiv_of_order _ C g h.inj (fun k => k.val) Fin.val_injective (fun k => k.isLt)
    rfl fun k l => ?_
  rw [entry_modelMat hG h k.isLt l.isLt]
  have hk := k.isLt
  have hl := l.isLt
  simp only [modelMat, Model, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- Relabelling of `E₆`. -/
def πE6 : Fin 6 → ℕ := ![0, 5, 1, 2, 3, 4]
/-- Relabelling of `E₇`. -/
def πE7 : Fin 7 → ℕ := ![5, 6, 4, 3, 2, 1, 0]
/-- Relabelling of `E₈`. -/
def πE8 : Fin 8 → ℕ := ![6, 7, 5, 4, 3, 2, 1, 0]

lemma E6_eq : ∀ k l : Fin 6, modelMat 6 2 (πE6 k) (πE6 l) = CartanMatrix.E₆ k l := by decide
lemma E7_eq : ∀ k l : Fin 7, modelMat 7 3 (πE7 k) (πE7 l) = CartanMatrix.E₇ k l := by decide
lemma E8_eq : ∀ k l : Fin 8, modelMat 8 4 (πE8 k) (πE8 l) = CartanMatrix.E₈ k l := by decide

lemma typeE {g : ℕ → Fin m} {s : ℕ} (hG : Good C) (h : BranchOrder C g s) (hs : s + 4 = m)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    CartanEquiv CartanMatrix.E₆ C ∨ CartanEquiv CartanMatrix.E₇ C ∨
      CartanEquiv CartanMatrix.E₈ C := by
  interval_cases s
  · left
    subst hs
    refine cartanEquiv_of_order _ C g h.inj πE6 (by decide) (by decide) rfl fun k l => ?_
    rw [entry_modelMat hG h (by fin_cases k <;> decide) (by fin_cases l <;> decide)]
    exact E6_eq k l
  · right; left
    subst hs
    refine cartanEquiv_of_order _ C g h.inj πE7 (by decide) (by decide) rfl fun k l => ?_
    rw [entry_modelMat hG h (by fin_cases k <;> decide) (by fin_cases l <;> decide)]
    exact E7_eq k l
  · right; right
    subst hs
    refine cartanEquiv_of_order _ C g h.inj πE8 (by decide) (by decide) rfl fun k l => ?_
    rw [entry_modelMat hG h (by fin_cases k <;> decide) (by fin_cases l <;> decide)]
    exact E8_eq k l

end DynkinAux
