/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import RootSystem.Classification.Branch.Inequality
import RootSystem.Classification.PathCase

/-!
# Classification of Dynkin diagrams with a branch vertex: types `D`, `E₆`, `E₇`, and `E₈`

This file classifies indecomposable generalized Cartan matrices with positive definite
symmetrization whose Dynkin diagrams have a branch vertex.

The main structure is `BranchOrder`, which describes the diagram as a path
`g 0 - ⋯ - g (m-2)` with an additional leaf `g (m-1)` attached to the vertex `g s`.
The reversal operation allows the two sides of the path to be treated uniformly.

The file first computes the sizes of the three branches at the branching vertex. It then uses
positive definiteness to show that every edge in the diagram is simple. Consequently, the
entries of the Cartan matrix are completely determined by the model diagram. Finally, the
possible branch lengths identify the matrix, up to Cartan equivalence, as one of the types
`Dₙ`, `E₆`, `E₇`, or `E₈`.

## Main definitions / results:

* `revg`: Reverses the path part of a branch ordering while leaving the additional leaf fixed.
* `Model`: Describes the adjacency relation in the model diagram consisting of a path and an
  additional leaf attached to an interior vertex.
* `BranchOrder`: Encodes an ordering of the vertices of a Dynkin diagram in this form, including
  the location `s` of the branching vertex.
* `BranchOrder.rev`: Reverses the path part of a branch ordering and changes the branching
  position accordingly.
* `branchSize_pred`, `branchSize_succ`, `branchSize_last`: Compute the sizes of the three
  branches at the branching vertex from the branch ordering.
* `all_simple`: Shows that every edge in a branch ordering has weight one, so all edges are
  simple.
* `modelMat`, `entry_modelMat`: Define the Cartan matrix of the model diagram and show that
  the entries of the given matrix agree with it under the branch ordering.
* `typeD`: Identifies the model with the Cartan matrix of type `D`.
* `typeE`: Identifies the model with one of the Cartan matrices of types `E₆`, `E₇`, or `E₈`,
  under the corresponding conditions on the branch position and the number of vertices.

-/

open Finset Matrix

namespace DynkinAux

variable {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ}

/-- Reversal of the path part of a branch ordering. -/
def revg (m : ℕ) (g : ℕ → Fin m) : ℕ → Fin m := fun i => if i < m - 1 then g (m - 2 - i) else g i

/-- The adjacency of the "path `0 - 1 - ⋯ - (m-2)` plus a leaf `m-1` attached to `s`". -/
def Model (m s i j : ℕ) : Prop :=
  (i + 1 = j ∧ j + 1 < m) ∨ (j + 1 = i ∧ i + 1 < m) ∨ (i + 1 = m ∧ j = s) ∨ (j + 1 = m ∧ i = s)

lemma model_rev (m s i j : ℕ) (hi : i < m) (hj : j < m) (hs1 : 1 ≤ s) (hs2 : s + 3 ≤ m) :
    Model m (m - 2 - s) i j ↔
      Model m s (if i < m - 1 then m - 2 - i else i) (if j < m - 1 then m - 2 - j else j) := by
  unfold Model
  split_ifs <;> omega

/-- An ordering of the vertices along which the Dynkin diagram is a path
`g 0 - ⋯ - g (m-2)` together with a leaf `g (m-1)` attached to the interior vertex `g s`. -/
structure BranchOrder (C : Matrix (Fin m) (Fin m) ℤ) (g : ℕ → Fin m) (s : ℕ) : Prop where
  hs1 : 1 ≤ s
  hs2 : s + 3 ≤ m
  inj : ∀ i j, i < m → j < m → g i = g j → i = j
  surj : ∀ x, ∃ i < m, g i = x
  adj : ∀ i j, i < m → j < m → ((i ≠ j ∧ C (g i) (g j) ≠ 0) ↔ Model m s i j)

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
      simp only [revg, show m - 2 - i < m - 1 by omega, ite_true]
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
  simp only [revg, show m - 2 - s < m - 1 by omega, ite_true]
  congr 1; omega

lemma revg_s_pred (h : BranchOrder C g s) : revg m g (m - 2 - s - 1) = g (s + 1) := by
  have := h.hs1; have := h.hs2
  simp only [revg, show m - 2 - s - 1 < m - 1 by omega, ite_true]
  congr 1; omega

end BranchOrder

/-! ### Branch sizes -/

lemma branchSize_pred {g : ℕ → Fin m} {s : ℕ} (h : BranchOrder C g s) :
    branchSize C (g s) (g (s - 1)) = s := by
  have hs1 := h.hs1
  have hs2 := h.hs2
  have hset : branchSet C (g s) (g (s - 1)) = ↑((Finset.range s).image g) := by
    ext w
    simp only [branchSet, reachExcl, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range,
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
    simp only [branchSet, reachExcl, Set.mem_ofPred_eq, Set.mem_singleton_iff]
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

lemma simple_right {g : ℕ → Fin m} {s : ℕ} (hGCM : IsGeneralizedCartanMatrix C)
  (hP : (SymmMatrix C).PosDef) (h : BranchOrder C g s) {i : ℕ}
    (hsi : s ≤ i) (him : i + 2 < m) : wt C g i = 1 := by
  have hs1 := h.hs1
  have hs2 := h.hs2
  have hk : i + 1 < m := by omega
  have hc : C (g i) (g (i + 1)) ≠ 0 := h.adj_of (by omega) hk (by unfold Model; omega)
  rcases edge_values C hGCM hP (h.ne (by omega) hk (by omega)) hc with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [wt, h1, h2]
  all_goals
    exfalso
    have hw : 2 ≤ wt C g i := by simp [wt, h1, h2]
    let k := i - s
    let p : ℕ → Fin m := fun a => if a < k + 3 then g (s - 1 + a) else g (m - 1)
    refine no_Btilde C hGCM hP k p ?_ ?_ ?_ ?_
    · intro a b ha hb e
      simp only [p] at e
      split_ifs at e with h1 h2 h2
      · have := h.inj _ _ (by omega) (by omega) e; omega
      · have := h.inj _ _ (by omega) (by omega) e; omega
      · have := h.inj _ _ (by omega) (by omega) e; omega
      · omega
    · intro a ha
      simp only [p, ite_eq_left ha, ite_eq_left (show a < k + 3 by omega)]
      exact h.adj_of (by omega) (by omega) (by unfold Model; omega)
    · simp only [p, ite_eq_left (show 1 < k + 3 by omega), lt_irrefl, ite_false]
      exact h.adj_of (by omega) (by omega) (by unfold Model; omega)
    · simp only [p, ite_eq_left (show k + 1 < k + 3 by omega),
        ite_eq_left (show k + 2 < k + 3 by omega)]
      have e1 : s - 1 + (k + 1) = i := by omega
      have e2 : s - 1 + (k + 2) = i + 1 := by omega
      rw [e1, e2]
      exact hw

lemma simple_leaf {g : ℕ → Fin m} {s : ℕ} (hGCM : IsGeneralizedCartanMatrix C)
  (hP : (SymmMatrix C).PosDef) (h : BranchOrder C g s) :
    C (g s) (g (m - 1)) * C (g (m - 1)) (g s) = 1 := by
  have hs1 := h.hs1
  have hs2 := h.hs2
  have hc : C (g s) (g (m - 1)) ≠ 0 := h.adj_of (by omega) (by omega) (by unfold Model; omega)
  rcases edge_values C hGCM hP (h.ne (by omega) (by omega) (by omega)) hc with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  all_goals
    exfalso
    have hw : 2 ≤ C (g s) (g (m - 1)) * C (g (m - 1)) (g s) := by simp [h1, h2]
    let p : ℕ → Fin m := fun a =>
      if a = 0 then g (s - 1) else if a = 1 then g s else if a = 2 then g (m - 1) else g (s + 1)
    refine no_Btilde C hGCM hP 0 p ?_ ?_ ?_ ?_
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
lemma all_simple {g : ℕ → Fin m} {s : ℕ} (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) (h : BranchOrder C g s) {i j : ℕ}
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
      · exact simple_right hGCM hP h hsi (by omega)
      · have := simple_right hGCM hP h.rev (i := m - 3 - i) (by omega) (by omega)
        unfold wt at this
        simp only [revg, show m - 3 - i < m - 1 by omega, show m - 3 - i + 1 < m - 1 by omega,
          ite_true, show m - 2 - (m - 3 - i) = i + 1 by omega,
          show m - 2 - (m - 3 - i + 1) = i by omega] at this
        linarith [mul_comm (C (g i) (g (i + 1))) (C (g (i + 1)) (g i))]
    · subst hji
      by_cases hsi : s ≤ j
      · have := simple_right hGCM hP h hsi (by omega)
        unfold wt at this
        linarith [mul_comm (C (g j) (g (j + 1))) (C (g (j + 1)) (g j))]
      · have := simple_right hGCM hP h.rev (i := m - 3 - j) (by omega) (by omega)
        unfold wt at this
        simp only [revg, show m - 3 - j < m - 1 by omega, show m - 3 - j + 1 < m - 1 by omega,
          ite_true, show m - 2 - (m - 3 - j) = j + 1 by omega,
          show m - 2 - (m - 3 - j + 1) = j by omega] at this
        exact this
    · have := simple_leaf hGCM hP h
      rw [show i = m - 1 by omega, hjs]
      linarith [mul_comm (C (g s) (g (m - 1))) (C (g (m - 1)) (g s))]
    · rw [show j = m - 1 by omega, his]
      exact simple_leaf hGCM hP h
  rcases edge_values C hGCM hP (h.ne hi hj hne) hc with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all

/-- The explicit entries of `C` along a branch ordering. -/
noncomputable def modelMat (m s i j : ℕ) : ℤ := by
  classical
  exact if i = j then 2 else if Model m s i j then -1 else 0

lemma entry_modelMat {g : ℕ → Fin m} {s : ℕ} (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) (h : BranchOrder C g s) {i j : ℕ}
    (hi : i < m) (hj : j < m) : C (g i) (g j) = modelMat m s i j := by
  unfold modelMat
  split_ifs with h1 h2
  · subst h1; exact hGCM.diag _
  · exact all_simple hGCM hP h hi hj h2
  · exact h.not_adj hi hj h1 h2

/-! ### Identifying the types -/

lemma typeD {g : ℕ → Fin m} {s : ℕ} (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) (h : BranchOrder C g s) (hs : s + 3 = m) :
    CartanEquiv (CartanMatrix.D m) C := by
  refine cartanEquiv_of_order _ C g h.inj (fun k => k.val) Fin.val_injective (fun k => k.isLt)
    rfl fun k l => ?_
  rw [entry_modelMat hGCM hP h k.isLt l.isLt]
  have hk := k.isLt
  have hl := l.isLt
  simp only [modelMat, Model, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

lemma typeE {g : ℕ → Fin m} {s : ℕ} (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) (h : BranchOrder C g s) (hs : s + 4 = m)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    CartanEquiv (CartanMatrix.E 6) C ∨ CartanEquiv (CartanMatrix.E 7) C ∨
      CartanEquiv (CartanMatrix.E 8) C := by
  interval_cases s
  · left
    subst hs
    let πE6 : Fin 6 → ℕ := ![0, 5, 1, 2, 3, 4]
    refine cartanEquiv_of_order _ C g h.inj πE6 (by decide) (by decide) rfl fun k l => ?_
    rw [entry_modelMat hGCM hP h (by fin_cases k <;> decide) (by fin_cases l <;> decide)]
    simp only [πE6, modelMat, Model, CartanMatrix.E, Matrix.of_apply, Fin.ext_iff]
    fin_cases k <;> fin_cases l <;> aesop
    -- exact E6_eq k l
  · right; left
    subst hs
    let πE7 : Fin 7 → ℕ := ![5, 6, 4, 3, 2, 1, 0]
    refine cartanEquiv_of_order _ C g h.inj πE7 (by decide) (by decide) rfl fun k l => ?_
    rw [entry_modelMat hGCM hP h (by fin_cases k <;> decide) (by fin_cases l <;> decide)]
    simp only [πE7, modelMat, Model, CartanMatrix.E, Matrix.of_apply, Fin.ext_iff]
    fin_cases k <;> fin_cases l <;> aesop
  · right; right
    subst hs
    let πE8 : Fin 8 → ℕ := ![6, 7, 5, 4, 3, 2, 1, 0]
    refine cartanEquiv_of_order _ C g h.inj πE8 (by decide) (by decide) rfl fun k l => ?_
    rw [entry_modelMat hGCM hP h (by fin_cases k <;> decide) (by fin_cases l <;> decide)]
    simp only [πE8, modelMat, Model, CartanMatrix.E, Matrix.of_apply, Fin.ext_iff]
    fin_cases k <;> fin_cases l <;> aesop

end DynkinAux
