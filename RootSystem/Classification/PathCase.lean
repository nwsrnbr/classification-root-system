/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import RootSystem.Classification.EdgeWeight
import RootSystem.Classification.NoCycle

/-!
# Classification of Dynkin diagrams without branch vertices

This file classifies generalized Cartan matrices whose Dynkin diagrams have no branch vertices
and whose symmetrizations are positive definite.

First, it establishes that a finite connected acyclic graph with maximal degree at most two is a
path. This gives an ordering of the vertices along the Dynkin diagram, represented by `PathOrder`.
The classification then reduces to studying the weights of the edges along this path.

Positive definiteness and the exclusion of forbidden subdiagrams severely restrict the possible
multiple edges. In particular, there can be at most one edge of weight greater than one. An edge
of weight three can occur only in rank two, while an interior edge of weight two can occur only in
rank four. These restrictions, together with the possible orientations of the corresponding
Cartan matrix entries, yield the classifications of types `A`, `B`, `C`, `F₄`, and `G₂`.

## Main definitions / results:

* `exists_path_order`: Shows that a finite connected acyclic graph with maximal degree at most
  two admits an ordering of its vertices along a path.
* `PathOrder`: Encodes an ordering of the vertices in which adjacency is equivalent to being
  consecutive in the ordering.
* `exists_pathOrder`: Establishes that the Dynkin diagram of an indecomposable generalized
  Cartan matrix with positive definite symmetrization and maximal degree at most two admits
  a path ordering.
* `wt`: Defines the weight of an edge along a path as the product of the two corresponding
  off-diagonal entries.
* `two_nonsimple_false`, `nonsimple_unique`: Show that two distinct edges of weight at least
  two cannot occur, so there is at most one multiple edge.
* `triple_rank_two`, `double_interior`: Restrict the location and rank of edges of weight three
  and interior edges of weight two, respectively.
* `entry_formula`: Determines all matrix entries from the path ordering and the possible
  exceptional edge.
* `classify_path`: Classifies the Cartan matrix, up to Cartan equivalence, as one of the types
  `Aₙ`, `Bₙ`, `Cₙ`, `F₄`, or `G₂`.

-/


open Classical in
/-- A connected acyclic graph with maximal degree at most two is a path. -/
theorem exists_path_order {α : Type*} [Fintype α] [Nonempty α]
    (adj : α → α → Prop) (hsymm : ∀ a b, adj a b → adj b a) (hirr : ∀ a, ¬ adj a a)
    (hconn : ∀ S : Set α, S.Nonempty → S ≠ Set.univ → ∃ a ∈ S, ∃ b ∉ S, adj a b)
    (hacyc : ∀ (k : ℕ) (hk : 3 ≤ k) (f : Fin k ↪ α),
      ¬ ∀ i : Fin k, adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (hdeg : ∀ a b c d, adj a b → adj a c → adj a d → b = c ∨ b = d ∨ c = d) :
    ∃ g : ℕ → α,
      (∀ i j, i < Fintype.card α → j < Fintype.card α → g i = g j → i = j) ∧
      (∀ x, ∃ i < Fintype.card α, g i = x) ∧
      (∀ i j, i < Fintype.card α → j < Fintype.card α →
        (adj (g i) (g j) ↔ i + 1 = j ∨ j + 1 = i)) := by
  let Q : ℕ → Prop := fun k => ∃ l : List α, l.Nodup ∧ l.IsChain adj ∧ l.length = k
  obtain ⟨K, hK⟩ : ∃ K, K = Nat.findGreatest Q (Fintype.card α) := ⟨_, rfl⟩
  obtain ⟨a0⟩ := ‹Nonempty α›
  have hQ1 : Q 1 := ⟨[a0], by simp, by simp, rfl⟩
  have hbound : ∀ l : List α, l.Nodup → l.length ≤ Fintype.card α := fun l hl =>
    hl.length_le_card
  have h1card : 1 ≤ Fintype.card α := by
    have := hbound [a0] (by simp); simpa using this
  have hK1 : 1 ≤ K := hK ▸ Nat.le_findGreatest h1card hQ1
  obtain ⟨l, hnd, hch, hlen⟩ : Q K := hK ▸ Nat.findGreatest_spec (P := Q) h1card hQ1
  have hmax : ∀ l' : List α, l'.Nodup → l'.IsChain adj → l'.length ≤ K := fun l' h1 h2 =>
    hK ▸ Nat.le_findGreatest (hbound l' h1) ⟨l', h1, h2, rfl⟩
  have hlpos : 0 < l.length := by omega
  -- every vertex lies on the path
  have hall : ∀ x, x ∈ l := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha, b, hb, hab⟩ := hconn {x | x ∈ l} ⟨l[0], by simp⟩ (by
      intro h; obtain ⟨x, hx⟩ := hcon; rw [Set.eq_univ_iff_forall] at h; exact hx (h x))
    simp only [Set.mem_ofPred_eq] at ha hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    by_cases hi0 : i = 0
    · subst hi0
      have : (b :: l).IsChain adj := by
        obtain ⟨c, l', rfl⟩ : ∃ c l', l = c :: l' := by
          cases l with
          | nil => simp at hlpos
          | cons c l' => exact ⟨c, l', rfl⟩
        exact List.isChain_cons_cons.mpr ⟨hsymm _ _ hab, hch⟩
      have := hmax (b :: l) (List.nodup_cons.mpr ⟨hb, hnd⟩) this
      simp at this; omega
    by_cases hil : i = l.length - 1
    · subst hil
      have h2 : (l ++ [b]).IsChain adj := by
        rw [List.isChain_iff_getElem]
        intro t ht
        simp only [List.length_append, List.length_singleton] at ht
        by_cases htl : t + 1 < l.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left htl]
          exact hch.getElem t htl
        · have e : t = l.length - 1 := by omega
          subst e
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simpa using hab
      have := hmax (l ++ [b]) (by
        rw [List.nodup_append]
        simp only [hnd, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
          and_self, List.mem_cons, or_false, ne_eq, forall_eq, true_and]
        intro x hx hxb
        exact hb (hxb ▸ hx)) h2
      simp at this; omega
    · have h1 : adj l[i] l[i - 1] := by
        have := hch.getElem (i - 1) (by omega)
        have e : i - 1 + 1 = i := by omega
        simp only [e] at this
        exact hsymm _ _ this
      have h2 : adj l[i] l[i + 1] := hch.getElem i (by omega)
      rcases hdeg _ _ _ _ h1 h2 hab with h | h | h
      · have := (hnd.getElem_inj_iff).mp h; omega
      · exact hb (h ▸ List.getElem_mem _)
      · exact hb (h ▸ List.getElem_mem _)
  have hcard : l.length = Fintype.card α := by
    have : l.toFinset = Finset.univ := by ext x; simp [hall x]
    rw [← List.toFinset_card_of_nodup hnd, this, Finset.card_univ]
  let g : ℕ → α := fun i => if h : i < l.length then l[i] else a0
  have hg : ∀ i (h : i < l.length), g i = l[i] := fun i h => by simp [g, h]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    rw [← hcard] at hi hj
    rw [hg i hi, hg j hj] at hij
    exact (hnd.getElem_inj_iff).mp hij
  · intro x
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hall x)
    exact ⟨i, hcard ▸ hi, hg i hi⟩
  · intro i j hi hj
    rw [← hcard] at hi hj
    rw [hg i hi, hg j hj]
    constructor
    · intro hadj
      by_contra hne
      push Not at hne
      have hij : i ≠ j := by rintro rfl; exact hirr _ hadj
      -- WLOG i < j
      have key : ∀ i j (hi : i < l.length) (hj : j < l.length), i + 2 ≤ j →
          adj l[i] l[j] → False := by
        intro i j hi hj hij hadj
        let k := j - i + 1
        have hk : 3 ≤ k := by omega
        let f : Fin k ↪ α := ⟨fun t => l[i + t.val]'(by omega), by
          intro s t hst
          have := (hnd.getElem_inj_iff).mp hst
          exact Fin.ext (by omega)⟩
        apply hacyc k hk f
        intro t
        by_cases ht : t.val + 1 < k
        · have e : (t.val + 1) % k = t.val + 1 := Nat.mod_eq_of_lt ht
          simp only [e]
          have := hch.getElem (i + t.val) (by omega)
          omega
        · have e1 : t.val + 1 = k := by omega
          have e : (t.val + 1) % k = 0 := by rw [e1, Nat.mod_self]
          simp only [e]
          have : f t = l[j] := by
            calc
              _ = l[i + t.val] := by rfl
              _ = l[j] := by
                have e2 : i + t.val = j := by omega
                simp only [e2]
          rw [this]
          exact hsymm _ _ hadj
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j hi hj (by omega) hadj
      · exact key j i hj hi (by omega) (hsymm _ _ hadj)
    · rintro (h | h)
      · subst h; exact hch.getElem i hj
      · subst h; exact hsymm _ _ (hch.getElem j hi)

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

/-- An ordering `g 0, …, g (m-1)` of the vertices along which the Dynkin diagram is a path. -/
structure PathOrder (C : Matrix (Fin m) (Fin m) ℤ) (g : ℕ → Fin m) : Prop where
  inj : ∀ i j, i < m → j < m → g i = g j → i = j
  surj : ∀ x, ∃ i < m, g i = x
  adj : ∀ i j, i < m → j < m → ((i ≠ j ∧ C (g i) (g j) ≠ 0) ↔ (i + 1 = j ∨ j + 1 = i))

/-- If all degrees are at most two, the Dynkin diagram is a path. -/
lemma exists_pathOrder (hGCM : IsGeneralizedCartanMatrix C) (hI : _root_.IsIndecomposable C)
  (hP : (SymmMatrix C).PosDef) (hdeg : ∀ i, degree C i ≤ 2) (hm : 0 < m) :
    ∃ g, PathOrder C g := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨g, h1, h2, h3⟩ := exists_path_order (α := Fin m) (fun i j => i ≠ j ∧ C i j ≠ 0)
    (fun a b h => ⟨h.1.symm, symm_ne_zero hGCM h.2⟩) (fun a h => h.1 rfl)
    (by
      intro S hS hSu
      obtain ⟨i, hi, j, hj, h⟩ := hI S hS.ne_empty hSu
      exact ⟨i, hi, j, hj, fun e => hj (e ▸ hi), h⟩)
    (by
      intro k hk f hf
      exact no_cycle C hGCM k hk f (fun i => (hf i).2) hP)
    (by
      intro a b c d hb hc hd
      by_contra hne
      push Not at hne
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

lemma wt_cases (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
  (h : PathOrder C g) {k : ℕ} (hk : k + 1 < m) :
    (C (g k) (g (k + 1)) = -1 ∧ C (g (k + 1)) (g k) = -1) ∨
    (C (g k) (g (k + 1)) = -1 ∧ C (g (k + 1)) (g k) = -2) ∨
    (C (g k) (g (k + 1)) = -2 ∧ C (g (k + 1)) (g k) = -1) ∨
    (C (g k) (g (k + 1)) = -1 ∧ C (g (k + 1)) (g k) = -3) ∨
    (C (g k) (g (k + 1)) = -3 ∧ C (g (k + 1)) (g k) = -1) :=
  edge_values C hGCM hP (h.ne (by omega) hk (by omega)) (h.adj_of (by omega) hk (Or.inl rfl))

lemma wt_rev {k : ℕ} (hk : k + 1 < m) :
    wt C (fun i => g (m - 1 - i)) k = wt C g (m - 2 - k) := by
  unfold wt
  have e1 : m - 1 - k = m - 2 - k + 1 := by omega
  have e2 : m - 1 - (k + 1) = m - 2 - k := by omega
  simp only [e1, e2]
  ring

/-- Two edges of weight `≥ 2` are impossible (extended diagram `C̃`). -/
lemma two_nonsimple_false (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (h : PathOrder C g) {k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    (hk₂ : k₂ + 1 < m) (hw₁ : 2 ≤ wt C g k₁) (hw₂ : 2 ≤ wt C g k₂) : False := by
  refine no_Ctilde C hGCM hP (k₂ - k₁ - 1) (fun a => g (k₁ + a)) ?_ ?_ ?_ ?_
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

lemma nonsimple_unique (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (h : PathOrder C g) {k : ℕ} (hk : k + 1 < m)
    (hw : 2 ≤ wt C g k) : ∀ k', k' + 1 < m → k' ≠ k → wt C g k' = 1 := by
  intro k' hk' hne
  have hc : 2 ≤ wt C g k' ∨ wt C g k' = 1 := by
    rcases wt_cases hGCM hP h hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [wt, h1, h2]
  rcases hc with hc | hc
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (two_nonsimple_false hGCM hP h hlt hk hc hw).elim
    · exact (two_nonsimple_false hGCM hP h hlt hk' hw hc).elim
  · exact hc

/-- An edge of weight `3` only occurs in rank two (extended diagram `G̃₂`). -/
lemma triple_rank_two (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (h : PathOrder C g) {k : ℕ} (hk : k + 1 < m)
    (hw : 3 ≤ wt C g k) : m = 2 ∧ k = 0 := by
  by_contra hcon
  have hm : 3 ≤ m := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine no_G2tilde C hGCM hP (a := g 2) (b := g 1) (c := g 0) (h.ne (by omega) (by omega)
      (by omega)) (h.ne (by omega) (by omega) (by omega)) (h.ne (by omega) (by omega) (by omega))
      (h.adj_of (by omega) (by omega) (by omega)) ?_
    simp only [wt] at hw
    linarith [mul_comm (C (g 0) (g 1)) (C (g 1) (g 0))]
  · refine no_G2tilde C hGCM hP (a := g (k - 1)) (b := g k) (c := g (k + 1))
      (h.ne (by omega) (by omega) (by omega)) (h.ne (by omega) (by omega) (by omega))
      (h.ne (by omega) (by omega) (by omega)) (h.adj_of (by omega) (by omega) (by omega)) hw

/-- An interior edge of weight `≥ 2` only occurs for `F₄` (extended diagram `F̃₄`). -/
lemma double_interior (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (h : PathOrder C g) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k + 3 ≤ m) (hw : 2 ≤ wt C g k) : m = 4 ∧ k = 1 := by
  by_contra hcon
  rcases Nat.lt_or_ge k 2 with hk | hk
  · -- `k = 1` and `m ≥ 5`
    have hk1' : k = 1 := by omega
    subst hk1'
    refine no_F4tilde C hGCM hP (fun a => g (4 - a)) ?_ ?_ ?_ ?_ ?_
    · intro a b ha hb e
      have := h.inj _ _ (by omega) (by omega) e
      omega
    · exact h.adj_of (by omega) (by omega) (by omega)
    · exact h.adj_of (by omega) (by omega) (by omega)
    · simp only [wt] at hw
      linarith [mul_comm (C (g 1) (g 2)) (C (g 2) (g 1))]
    · exact h.adj_of (by omega) (by omega) (by omega)
  · refine no_F4tilde C hGCM hP (fun a => g (k - 2 + a)) ?_ ?_ ?_ ?_ ?_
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
lemma entry_formula (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (h : PathOrder C g) (k : ℕ)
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
    rcases wt_cases hGCM hP h hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all [wt]
  split_ifs with h1 h2 h3 h4 h5
  · subst h1; exact hGCM.diag _
  · subst h2; subst h3; rfl
  · subst h2; exact (simple i hj h3).1
  · subst h4; subst h5; rfl
  · subst h4; exact (simple j hi h5).2
  · exact h.far hi hj h1 h2 h4

/-! ### Identifying the types -/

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

lemma typeA (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (h : PathOrder C g) (hsimple : ∀ k, k + 1 < m → wt C g k = 1) :
    CartanEquiv (CartanMatrix.A m) C := by
  refine cartanEquiv_of_order _ C g h.inj (fun k => k.val) Fin.val_injective (fun k => k.isLt)
    rfl fun k l => ?_
  rw [entry_formula hGCM hP h m (fun k' hk' _ => hsimple k' hk') k.isLt l.isLt]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

lemma typeBC (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (h : PathOrder C g) (hm : 2 ≤ m) (hw : wt C g (m - 2) = 2) :
    CartanEquiv (CartanMatrix.B m) C ∨ CartanEquiv (CartanMatrix.C m) C := by
  have hsimple := nonsimple_unique hGCM hP h (k := m - 2) (by omega) hw.ge
  have hk : m - 2 + 1 < m := by omega
  rcases wt_cases hGCM hP h hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [wt, h1, h2] at hw
  · right
    refine cartanEquiv_of_order _ C g h.inj (fun k => k.val) Fin.val_injective
      (fun k => k.isLt) rfl fun k l => ?_
    rw [entry_formula hGCM hP h (m - 2) hsimple k.isLt l.isLt, h1, h2]
    simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  · left
    refine cartanEquiv_of_order _ C g h.inj (fun k => k.val) Fin.val_injective
      (fun k => k.isLt) rfl fun k l => ?_
    rw [entry_formula hGCM hP h (m - 2) hsimple k.isLt l.isLt, h1, h2]
    simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  · simp [wt, h1, h2] at hw
  · simp [wt, h1, h2] at hw

lemma typeF4_aux (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (h : PathOrder C g) (hm : m = 4) (hw : wt C g 1 = 2)
    (h1 : C (g 1) (g 2) = -2) (h2 : C (g 2) (g 1) = -1) : CartanEquiv CartanMatrix.F₄ C := by
  have hsimple := nonsimple_unique hGCM hP h (k := 1) (by omega) hw.ge
  subst hm
  refine cartanEquiv_of_order _ C g h.inj (fun k => k.val) Fin.val_injective
    (fun k => k.isLt) rfl fun k l => ?_
  rw [entry_formula hGCM hP h 1 hsimple k.isLt l.isLt]
  fin_cases k <;> fin_cases l <;> simp [CartanMatrix.F₄, h1, h2]

lemma typeF4 (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (h : PathOrder C g) (hm : m = 4) (hw : wt C g 1 = 2) :
    CartanEquiv CartanMatrix.F₄ C := by
  subst hm
  rcases wt_cases hGCM hP h (k := 1) (by omega)
    with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [wt, h1, h2] at hw
  · refine typeF4_aux hGCM hP h.rev rfl ?_ ?_ ?_
    · rw [wt_rev (by omega)]; exact hw
    · exact h2
    · exact h1
  · exact typeF4_aux hGCM hP h rfl hw h1 h2
  · simp [wt, h1, h2] at hw
  · simp [wt, h1, h2] at hw

lemma typeG2_aux (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (h : PathOrder C g) (hm : m = 2)
    (h1 : C (g 0) (g 1) = -3) (h2 : C (g 1) (g 0) = -1) : CartanEquiv CartanMatrix.G₂ C := by
  subst hm
  refine cartanEquiv_of_order _ C g h.inj (fun k => k.val) Fin.val_injective
    (fun k => k.isLt) rfl fun k l => ?_
  have hd : ∀ i, C i i = 2 := hGCM.diag
  fin_cases k <;> fin_cases l <;> simp [CartanMatrix.G₂, h1, h2, hd]

lemma typeG2 (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (h : PathOrder C g) (hm : m = 2) (hw : wt C g 0 = 3) :
    CartanEquiv CartanMatrix.G₂ C := by
  subst hm
  rcases wt_cases hGCM hP h (k := 0) (by omega)
    with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [wt, h1, h2] at hw
  · simp [wt, h1, h2] at hw
  · simp [wt, h1, h2] at hw
  · exact typeG2_aux hGCM hP h.rev rfl h2 h1
  · exact typeG2_aux hGCM hP h rfl h1 h2

/-- Classification when the Dynkin diagram is a path. -/
theorem classify_path (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (h : PathOrder C g) : ∃ n : ℕ,
    CartanEquiv (CartanMatrix.A n) C ∨
    CartanEquiv (CartanMatrix.B n) C ∨
    CartanEquiv (CartanMatrix.C n) C ∨
    CartanEquiv (CartanMatrix.D n) C ∨
    CartanEquiv (CartanMatrix.E 6) C ∨
    CartanEquiv (CartanMatrix.E 7) C ∨
    CartanEquiv (CartanMatrix.E 8) C ∨
    CartanEquiv CartanMatrix.F₄ C ∨
    CartanEquiv CartanMatrix.G₂ C := by
  by_cases hall : ∀ k, k + 1 < m → wt C g k = 1
  · exact ⟨m, Or.inl (typeA hGCM hP h hall)⟩
  push Not at hall
  obtain ⟨k, hk, hw1⟩ := hall
  have hw : wt C g k = 2 ∨ wt C g k = 3 := by
    rcases wt_cases hGCM hP h hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all [wt]
  rcases hw with hw | hw
  · by_cases hkm : k = m - 2
    · subst hkm
      rcases typeBC hGCM hP h (by omega) hw with h' | h'
      · exact ⟨m, Or.inr (Or.inl h')⟩
      · exact ⟨m, Or.inr (Or.inr (Or.inl h'))⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hw' : wt C (fun i => g (m - 1 - i)) (m - 2) = 2 := by
        rw [wt_rev (by omega), show m - 2 - (m - 2) = 0 by omega]; exact hw
      rcases typeBC hGCM hP h.rev (by omega) hw' with h' | h'
      · exact ⟨m, Or.inr (Or.inl h')⟩
      · exact ⟨m, Or.inr (Or.inr (Or.inl h'))⟩
    obtain ⟨hm4, rfl⟩ := double_interior hGCM hP h (k := k) (by omega) (by omega) hw.ge
    exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (typeF4 hGCM hP h hm4 hw))))))))⟩
  · obtain ⟨hm2, rfl⟩ := triple_rank_two hGCM hP h hk hw.ge
    exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (typeG2 hGCM hP h hm2 hw))))))))⟩

end DynkinAux
