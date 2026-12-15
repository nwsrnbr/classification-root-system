module

public import Mathlib

/-!
# Connected acyclic graphs of maximal degree two are paths

For a finite simple graph (given by a symmetric irreflexive relation) which is connected,
has no cycles and in which every vertex has at most two neighbours, we construct an
ordering of the vertices `g 0, g 1, …, g (N - 1)` in which two vertices are adjacent
exactly when their indices are consecutive.
-/

@[expose] public section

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
  obtain ⟨a0⟩ := ‹Nonempty α›
  let Q : ℕ → Prop := fun k => ∃ l : List α, l.Nodup ∧ l.IsChain adj ∧ l.length = k
  have hQ1 : Q 1 := ⟨[a0], by simp, by simp, rfl⟩
  have hbound : ∀ l : List α, l.Nodup → l.length ≤ Fintype.card α := fun l hl =>
    hl.length_le_card
  obtain ⟨K, hK⟩ : ∃ K, K = Nat.findGreatest Q (Fintype.card α) := ⟨_, rfl⟩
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
    push_neg at hcon
    obtain ⟨a, ha, b, hb, hab⟩ := hconn {x | x ∈ l} ⟨l[0], by simp⟩ (by
      intro h; obtain ⟨x, hx⟩ := hcon; rw [Set.eq_univ_iff_forall] at h; exact hx (h x))
    simp only [Set.mem_setOf_eq] at ha hb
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
        rw [List.nodup_append]; simp [hnd]; intro x hx hxb; exact hb (hxb ▸ hx)) h2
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
      push_neg at hne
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
        simp only [f, Function.Embedding.coeFn_mk]
        by_cases ht : t.val + 1 < k
        · have e : (t.val + 1) % k = t.val + 1 := Nat.mod_eq_of_lt ht
          simp only [e]
          have := hch.getElem (i + t.val) (by omega)
          simpa [Nat.add_assoc] using this
        · have e1 : t.val + 1 = k := by omega
          have e : (t.val + 1) % k = 0 := by rw [e1, Nat.mod_self]
          simp only [e, Nat.add_zero]
          have e2 : i + t.val = j := by omega
          simp only [e2]
          exact hsymm _ _ hadj
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j hi hj (by omega) hadj
      · exact key j i hj hi (by omega) (hsymm _ _ hadj)
    · rintro (h | h)
      · subst h; exact hch.getElem i hj
      · subst h; exact hsymm _ _ (hch.getElem j hi)
