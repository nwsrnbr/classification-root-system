/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import RootSystem.Classification.BranchOrder

/-!
# Construction of branch orderings and classification of diagrams with a branch vertex

This file constructs a `BranchOrder` for the Dynkin diagram of an indecomposable generalized
Cartan matrix with positive definite symmetrization and a unique vertex of degree three.
It then establishes the classification in the presence of such a branch ordering.

The construction starts by showing that a vertex of degree three has a neighboring leaf, using
the bounds on branch sizes established in `Branch.Inequality`. Removing this leaf leaves a finite
connected acyclic graph of maximal degree at most two, which can therefore be ordered as a path.
The removed leaf is then reattached to recover a branch ordering around the original vertex.

Once a branch ordering has been constructed, `classify_of_branchOrder` applies the results of
`BranchOrder` to determine the possible branch lengths. These force the diagram to be of type
`Dₙ`, `E₆`, `E₇`, or `E₈`, up to Cartan equivalence.

## Main definitions / results:

* `mem_neighborSet`: Characterizes membership in the neighbor set in terms of a nonzero matrix
  entry and distinct vertices.
* `branchSize_pos`: Shows that every branch has positive size.
* `leaf_of_branchSize_one`: Shows that a branch of size one consists only of its initial
  neighboring vertex, which must therefore be a leaf.
* `exists_leaf_nbr`: Shows that a vertex of degree three has a neighboring leaf, using the
  bounds on branch sizes.
* `exists_branchOrder`: Constructs a branch ordering around a vertex of degree three, assuming
  that all other vertices have degree at most two.
* `classify_of_branchOrder`: Classifies the Cartan matrix, up to Cartan equivalence, as one of
  the finite types `Aₙ`, `Bₙ`, `Cₙ`, `Dₙ`, `E₆`, `E₇`, `E₈`, `F₄`, or `G₂`, given a branch
  ordering whose distinguished vertex has degree three.

-/

open Finset Matrix

namespace DynkinAux

variable {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ}

lemma mem_neighborSet {i j : Fin m} : j ∈ neighborSet C i ↔ C i j ≠ 0 ∧ i ≠ j := by
  simp [neighborSet]

lemma branchSize_pos (u v : Fin m) : 1 ≤ branchSize C u v := by
  unfold branchSize
  have : (branchSet C u v).Nonempty := ⟨v, Relation.ReflTransGen.refl⟩
  exact (Set.ncard_pos (Set.toFinite _)).mpr this

lemma leaf_of_branchSize_one {u v : Fin m} (hvu : v ≠ u) (h1 : branchSize C u v = 1) :
    ∀ w, w ≠ u → w ≠ v → C v w = 0 := by
  intro w hwu hwv
  by_contra hc
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
  have hv : v ∈ branchSet C u v := Relation.ReflTransGen.refl
  have hw : w ∈ branchSet C u v :=
    Relation.ReflTransGen.single ⟨fun e => hwv e.symm, hvu, hwu, hc⟩
  rw [ha] at hv hw
  exact hwv ((Set.mem_singleton_iff.mp hw).trans (Set.mem_singleton_iff.mp hv).symm)

/-- A vertex of degree three has a neighbour which is a leaf (this uses `branchSize_bounds`). -/
lemma exists_leaf_nbr (hGCM : IsGeneralizedCartanMatrix C)
  (hP : (SymmMatrix C).PosDef) {u : Fin m} (hu : degree C u = 3) :
    ∃ v ∈ neighborSet C u, branchSize C u v = 1 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp hu
  have hx : x ∈ neighborSet C u := by rw [hset]; simp
  have hy : y ∈ neighborSet C u := by rw [hset]; simp
  have hz : z ∈ neighborSet C u := by rw [hset]; simp
  have B := fun a b c ha hb hc hd h12 h23 =>
    (branchSize_bounds C hGCM hP u hu a b c ha hb hc hd h12 h23).1
  by_cases h1 : branchSize C u x ≤ branchSize C u y <;>
  by_cases h2 : branchSize C u y ≤ branchSize C u z <;>
  by_cases h3 : branchSize C u x ≤ branchSize C u z
  · exact ⟨x, hx, B x y z hx hy hz ⟨hxy, hxz, hyz⟩ h1 h2⟩
  · omega
  · exact ⟨x, hx, B x z y hx hz hy ⟨hxz, hxy, hyz.symm⟩ h3 (by omega)⟩
  · exact ⟨z, hz, B z x y hz hx hy ⟨hxz.symm, hyz.symm, hxy⟩ (by omega) h1⟩
  · exact ⟨y, hy, B y x z hy hx hz ⟨hxy.symm, hyz, hxz⟩ (by omega) h3⟩
  · exact ⟨y, hy, B y z x hy hz hx ⟨hyz, hxy.symm, hxz.symm⟩ h2 (by omega)⟩
  · omega
  · exact ⟨z, hz, B z y x hz hy hx ⟨hyz.symm, hxz.symm, hxy.symm⟩ (by omega) (by omega)⟩

/-- Construction of a branch ordering around the unique vertex of degree three. -/
lemma exists_branchOrder (hGCM : IsGeneralizedCartanMatrix C) (hI : _root_.IsIndecomposable C)
  (hP : (SymmMatrix C).PosDef) {u : Fin m} (hu : degree C u = 3)
    (hoth : ∀ v, v ≠ u → degree C v ≤ 2) : ∃ g s, BranchOrder C g s ∧ g s = u := by
  obtain ⟨v₁, hv₁, hsize⟩ := exists_leaf_nbr hGCM hP hu
  obtain ⟨hcuv, huv⟩ := mem_neighborSet.mp hv₁
  have hvu : v₁ ≠ u := huv.symm
  have hcvu : C v₁ u ≠ 0 := symm_ne_zero hGCM hcuv
  have hleaf := leaf_of_branchSize_one hvu hsize
  -- the graph with `v₁` removed
  let α := {x : Fin m // x ≠ v₁}
  have : Nonempty α := ⟨⟨u, huv⟩⟩
  obtain ⟨g', h1, h2, h3⟩ := exists_path_order (α := α)
    (fun a b => a.val ≠ b.val ∧ C a.val b.val ≠ 0)
    (fun a b h => ⟨h.1.symm, symm_ne_zero hGCM h.2⟩) (fun a h => h.1 rfl)
    (by
      intro S hS hSu
      obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ S := by
        by_contra hcon
        push Not at hcon
        exact hSu (Set.eq_univ_of_forall hcon)
      by_cases huS : (⟨u, huv⟩ : α) ∈ S
      · obtain ⟨i, hi, j, hj, hij⟩ := hI (Subtype.val '' S ∪ {v₁})
          (Set.Nonempty.ne_empty ⟨v₁, Or.inr rfl⟩)
          (by
            intro h
            have : x₀.val ∈ Subtype.val '' S ∪ {v₁} := h ▸ Set.mem_univ _
            rcases this with ⟨y, hy, hyx⟩ | hx
            · exact hx₀ (Subtype.ext hyx ▸ hy)
            · exact x₀.2 hx)
        have hjv : j ≠ v₁ := fun e => hj (Or.inr e)
        rcases hi with ⟨i, hi, rfl⟩ | hi
        · refine ⟨i, hi, ⟨j, hjv⟩, fun hm => hj (Or.inl ⟨_, hm, rfl⟩), ?_, hij⟩
          intro e; exact hj (Or.inl ⟨i, hi, e⟩)
        · rw [Set.mem_singleton_iff] at hi
          subst hi
          by_cases hju : j = u
          · exact absurd (Or.inl ⟨_, huS, hju.symm⟩) hj
          · exact absurd (hleaf j hju hjv) hij
      · obtain ⟨a₀, ha₀⟩ := hS
        obtain ⟨i, hi, j, hj, hij⟩ := hI (Subtype.val '' S)
          (Set.Nonempty.ne_empty ⟨a₀.val, a₀, ha₀, rfl⟩)
          (by
            intro h
            have : u ∈ Subtype.val '' S := h ▸ Set.mem_univ _
            obtain ⟨y, hy, hyu⟩ := this
            have e : (⟨u, huv⟩ : α) = y := Subtype.ext hyu.symm
            exact huS (e ▸ hy))
        obtain ⟨i, hi, rfl⟩ := hi
        have hjv : j ≠ v₁ := by
          rintro rfl
          have hau : i.val = u := by
            by_contra hau
            exact hij (by
              have := hleaf i.val hau i.2
              exact (hGCM.vanish_symm _ _).mpr this)
          have e : (⟨u, huv⟩ : α) = i := Subtype.ext hau.symm
          exact huS (e ▸ hi)
        refine ⟨i, hi, ⟨j, hjv⟩, fun hm => hj ⟨_, hm, rfl⟩, ?_, hij⟩
        intro e; exact hj ⟨i, hi, e⟩)
    (by
      intro k hk f hf
      exact no_cycle C hGCM k hk (f.trans (Function.Embedding.subtype _))
        (fun i => (hf i).2) hP)
    (by
      intro a b c d hb hc hd
      by_contra hne
      push Not at hne
      obtain ⟨hbc, hbd, hcd⟩ := hne
      have hbc' : b.val ≠ c.val := fun e => hbc (Subtype.ext e)
      have hbd' : b.val ≠ d.val := fun e => hbd (Subtype.ext e)
      have hcd' : c.val ≠ d.val := fun e => hcd (Subtype.ext e)
      by_cases hau : a.val = u
      · have hsub : ({b.val, c.val, d.val, v₁} : Finset (Fin m)) ⊆ neighborSet C u := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [mem_neighborSet, ← hau]
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨hb.2, hb.1⟩
          · exact ⟨hc.2, hc.1⟩
          · exact ⟨hd.2, hd.1⟩
          · rw [hau]; exact ⟨hcuv, huv⟩
        have hcard : ({b.val, c.val, d.val, v₁} : Finset (Fin m)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using d.2
          · simp [hcd', c.2]
          · simp [hbc', hbd', b.2]
        have := Finset.card_le_card hsub
        unfold degree at hu
        omega
      · have := three_le_degree hb hc hd hbc' hbd' hcd'
        have := hoth a.val hau
        omega)
  have hcard : Fintype.card α = m - 1 := by simp [α]
  rw [hcard] at h1 h2 h3
  have hm1 : 1 ≤ m := by have := v₁.isLt; omega
  -- the ordering
  let g : ℕ → Fin m := fun i => if i < m - 1 then (g' i).val else v₁
  have hgi : ∀ i, i < m - 1 → g i = (g' i).val := fun i hi => by simp [g, hi]
  have hgl : g (m - 1) = v₁ := by simp [g]
  obtain ⟨s, hs, hgs⟩ := h2 ⟨u, huv⟩
  have hgs' : g s = u := by rw [hgi s hs, hgs]
  -- adjacency
  have hadj : ∀ i j, i < m → j < m → ((i ≠ j ∧ C (g i) (g j) ≠ 0) ↔ Model m s i j) := by
    intro i j hi hj
    unfold Model
    rcases Nat.lt_or_ge i (m - 1) with hi' | hi' <;>
    rcases Nat.lt_or_ge j (m - 1) with hj' | hj'
    · rw [hgi i hi', hgi j hj']
      have key := h3 i j hi' hj'
      constructor
      · rintro ⟨hne, hc⟩
        have := key.mp ⟨fun e => hne (h1 i j hi' hj' (Subtype.ext e)), hc⟩
        omega
      · intro hh
        have := key.mpr (by omega)
        exact ⟨by omega, this.2⟩
    · have hj'' : j = m - 1 := by omega
      subst hj''
      rw [hgi i hi', hgl]
      constructor
      · rintro ⟨-, hc⟩
        have : (g' i).val = u := by
          by_contra hne
          exact hc ((hGCM.vanish_symm _ _).mpr (hleaf _ hne (g' i).2))
        have : i = s := h1 i s hi' hs (by rw [hgs]; exact Subtype.ext this)
        omega
      · intro hh
        have his : i = s := by omega
        subst his
        rw [hgs]
        exact ⟨by omega, hcuv⟩
    · have hi'' : i = m - 1 := by omega
      subst hi''
      rw [hgi j hj', hgl]
      constructor
      · rintro ⟨-, hc⟩
        have : (g' j).val = u := by
          by_contra hne
          exact hc (hleaf _ hne (g' j).2)
        have : j = s := h1 j s hj' hs (by rw [hgs]; exact Subtype.ext this)
        omega
      · intro hh
        have hjs : j = s := by omega
        subst hjs
        rw [hgs]
        exact ⟨by omega, hcvu⟩
    · have hi'' : i = m - 1 := by omega
      have hj'' : j = m - 1 := by omega
      subst hi'' hj''
      constructor
      · rintro ⟨hne, -⟩; exact absurd rfl hne
      · intro hh; omega
  have hinj : ∀ i j, i < m → j < m → g i = g j → i = j := by
    intro i j hi hj e
    rcases Nat.lt_or_ge i (m - 1) with hi' | hi' <;>
    rcases Nat.lt_or_ge j (m - 1) with hj' | hj'
    · rw [hgi i hi', hgi j hj'] at e
      exact h1 i j hi' hj' (Subtype.ext e)
    · rw [hgi i hi', show j = m - 1 by omega, hgl] at e
      exact absurd e (g' i).2
    · rw [hgi j hj', show i = m - 1 by omega, hgl] at e
      exact absurd e.symm (g' j).2
    · omega
  have hsurj : ∀ x, ∃ i < m, g i = x := by
    intro x
    by_cases hx : x = v₁
    · exact ⟨m - 1, by omega, by rw [hgl, hx]⟩
    · obtain ⟨i, hi, hgi'⟩ := h2 ⟨x, hx⟩
      exact ⟨i, by omega, by rw [hgi i hi, hgi']⟩
  -- the degree of `u` forces `g s` to be an interior vertex
  have hnb : ∀ x ∈ neighborSet C u, ∃ j < m, g j = x ∧ Model m s s j := by
    intro x hx
    obtain ⟨hc, hne⟩ := mem_neighborSet.mp hx
    obtain ⟨j, hj, rfl⟩ := hsurj x
    refine ⟨j, hj, rfl, (hadj s j (by omega) hj).mp ⟨?_, ?_⟩⟩
    · rintro rfl; exact hne hgs'.symm
    · rw [hgs']; exact hc
  have hs1 : 1 ≤ s := by
    by_contra h0
    have h0 : s = 0 := by omega
    subst h0
    have hsub : neighborSet C u ⊆ {g 1, g (m - 1)} := by
      intro x hx
      obtain ⟨j, hj, rfl, hm⟩ := hnb x hx
      unfold Model at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · left; rw [← h]
      · omega
      · omega
      · right; congr 1; omega
    have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    unfold degree at hu
    omega
  have hs2 : s + 3 ≤ m := by
    by_contra h0
    have h0 : s = m - 2 := by omega
    have hsub : neighborSet C u ⊆ {g (m - 3), g (m - 1)} := by
      intro x hx
      obtain ⟨j, hj, rfl, hm⟩ := hnb x hx
      unfold Model at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with ⟨h, h'⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · omega
      · left; congr 1; omega
      · omega
      · right; congr 1; omega
    have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    unfold degree at hu
    omega
  exact ⟨g, s, ⟨hs1, hs2, hinj, hsurj, hadj⟩, hgs'⟩

/-- Classification in the presence of a branch ordering. -/
theorem classify_of_branchOrder (hGCM : IsGeneralizedCartanMatrix C)
  (hP : (SymmMatrix C).PosDef) {g : ℕ → Fin m} {s : ℕ} (h : BranchOrder C g s)
    (hu : degree C (g s) = 3) : ∃ n : ℕ,
    CartanEquiv (CartanMatrix.A n) C ∨
    CartanEquiv (CartanMatrix.B n) C ∨
    CartanEquiv (CartanMatrix.C n) C ∨
    CartanEquiv (CartanMatrix.D n) C ∨
    CartanEquiv (CartanMatrix.E 6) C ∨
    CartanEquiv (CartanMatrix.E 7) C ∨
    CartanEquiv (CartanMatrix.E 8) C ∨
    CartanEquiv CartanMatrix.F₄ C ∨
    CartanEquiv CartanMatrix.G₂ C := by
  have hs1 := h.hs1
  have hs2 := h.hs2
  have mem : ∀ j, j < m → Model m s s j → g j ∈ neighborSet C (g s) := fun j hj hm =>
    mem_neighborSet.mpr ⟨h.adj_of (by omega) hj hm,
      h.ne (by omega) hj (by unfold Model at hm; omega)⟩
  have hv1 := mem (m - 1) (by omega) (by unfold Model; omega)
  have ha := mem (s - 1) (by omega) (by unfold Model; omega)
  have hc := mem (s + 1) (by omega) (by unfold Model; omega)
  have hd1 : g (m - 1) ≠ g (s - 1) := h.ne (by omega) (by omega) (by omega)
  have hd2 : g (m - 1) ≠ g (s + 1) := h.ne (by omega) (by omega) (by omega)
  have hd3 : g (s - 1) ≠ g (s + 1) := h.ne (by omega) (by omega) (by omega)
  have e1 := branchSize_last h
  have e2 := branchSize_pred h
  have e3 := branchSize_succ h
  have hDE : (s + 3 = m ∨ s = 1) ∨ (s + 4 = m ∧ 2 ≤ s ∧ s ≤ 4) ∨ (s = 2 ∧ 6 ≤ m ∧ m ≤ 8) := by
    rcases le_total s (m - 2 - s) with hle | hle
    · have := (branchSize_bounds C hGCM hP (g s) hu _ _ _ hv1 ha hc ⟨hd1, hd2, hd3⟩
        (by rw [e1, e2]; omega) (by rw [e2, e3]; omega)).2
      rw [e2, e3] at this
      omega
    · have := (branchSize_bounds C hGCM hP (g s) hu _ _ _ hv1 hc ha ⟨hd2, hd1, hd3.symm⟩
        (by rw [e1, e3]; omega) (by rw [e2, e3]; omega)).2
      rw [e2, e3] at this
      omega
  rcases hDE with (hD | hD) | hE | hE
  · exact ⟨m, Or.inr (Or.inr (Or.inr (Or.inl (typeD hGCM hP h hD))))⟩
  · exact ⟨m, Or.inr (Or.inr (Or.inr (Or.inl (typeD hGCM hP h.rev (by omega)))))⟩
  · rcases typeE hGCM hP h hE.1 hE.2.1 hE.2.2 with h' | h' | h'
    · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))⟩
    · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))⟩
    · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))⟩
  · rcases typeE hGCM hP h.rev (by omega) (by omega) (by omega) with h' | h' | h'
    · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))⟩
    · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))⟩
    · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))⟩

end DynkinAux
