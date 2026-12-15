/-
Copyright (c) 2026 Noboru Nawashiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noboru Nawashiro
-/

import RootSystem.Classification.GCM
import RootSystem.SymmMatrix.PosDef

/-!
# Forbidden subdiagrams

If `(SymmMatrix C).PosDef`, then certain configurations cannot occur in the Dynkin diagram of
`C`: edges of weight `≥ 4`, and the extended diagrams `G̃₂`, `F̃₄`, `C̃ₙ`, `B̃ₙ`.

The main tool is the comparison principle `posDef_of_le_prod`: if the vertices of a matrix `X`
can be mapped injectively into the diagram of `C` so that every edge weight of `X` is at most
the corresponding edge weight of `C`, then positive definiteness of `SymmMatrix C` implies that
of `SymmMatrix X`. Combined with the facts `X_tilde_isNotPosDef`, this rules out
the extended diagrams.
-/

open Finset Matrix CartanMatrix

namespace DynkinAux

variable {m : ℕ}

/-! ### The comparison principle -/

lemma sum_push {k : ℕ} (f : Fin k → Fin m) (a : Fin k → ℝ) (g : Fin m → ℝ) :
    ∑ v, (∑ i, if f i = v then a i else 0) * g v = ∑ i, a i * g (f i) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- **Comparison principle.** Let `f` embed the vertices of `X` into those of `C`, such that
every edge weight `X i j * X j i` is at most the corresponding weight of `C`. If
`SymmMatrix C` is positive definite, so is `SymmMatrix X`. -/
theorem posDef_of_le_prod {k : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) (hP : (SymmMatrix C).PosDef)
    (X : Matrix (Fin k) (Fin k) ℤ) (f : Fin k → Fin m) (hf : Function.Injective f)
    (hX : ∀ i j, i ≠ j → X i j * X j i ≤ C (f i) (f j) * C (f j) (f i)) :
    (SymmMatrix X).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos SymmMatrix_isSymm fun x hx => ?_
  -- the vector `|x|`, transported along `f`
  let y : Fin m → ℝ := fun v => ∑ i, if f i = v then |x i| else 0
  have hy : ∀ i, y (f i) = |x i| := by
    intro i
    simp only [y]
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hf.ne hji]) (by simp)]
    simp
  have hy0 : y ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    intro h
    have := hy i
    rw [h] at this
    exact hi (abs_eq_zero.mp this.symm)
  have hC := hP.dotProduct_mulVec_pos hy0
  simp only [star_trivial] at hC ⊢
  have eC : y ⬝ᵥ (SymmMatrix C *ᵥ y) =
      ∑ i, ∑ j, |x i| * |x j| * SymmMatrix C (f i) (f j) := by
    simp only [dotProduct]
    rw [sum_push]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mulVec, dotProduct]
    simp_rw [mul_comm (SymmMatrix C (f i) _) (y _)]
    rw [sum_push, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have eX : x ⬝ᵥ (SymmMatrix X *ᵥ x) = ∑ i, ∑ j, x i * x j * SymmMatrix X i j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [eC] at hC
  rw [eX]
  refine lt_of_lt_of_le hC (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
  by_cases hij : i = j
  · subst hij
    simp only [SymmMatrix, of_apply, ite_true]
    rw [abs_mul_abs_self]
  · simp only [SymmMatrix, of_apply, ite_eq_right hij, ite_eq_right (hf.ne hij)]
    have hs : √((X i j : ℝ) * (X j i : ℝ)) ≤ √((C (f i) (f j) : ℝ) * (C (f j) (f i) : ℝ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hX i j hij)
    have h0 := Real.sqrt_nonneg ((X i j : ℝ) * (X j i : ℝ))
    have h1 : x i * x j ≤ |x i| * |x j| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : 0 ≤ |x i| * |x j| := by positivity
    nlinarith

/-! ### Edge weights of `C̃ₙ` and `B̃ₙ` -/

lemma C_tilde_prod_le (n : ℕ) (i j : Fin (n + 1)) (hij : i ≠ j) :
    C_tilde n i j * C_tilde n j i ≤
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        (if i.val + j.val = 1 ∨ i.val + j.val = 2 * n - 1 then 2 else 1) else 0 := by
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  simp only [C_tilde, rev, CartanMatrix.C, of_apply, Fin.ext_iff, Fin.val_rev, Fin.val_castLT]
  split_ifs <;> omega

lemma B_tilde_apply (n : ℕ) (i j : Fin (n + 1)) : B_tilde n i j =
    if i.val < n ∧ j.val < n then
      (if i.val = j.val then 2
       else if (i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) then -1
       else if (i.val = 0 ∧ j.val = 1) ∨ (j.val = 0 ∧ i.val = 1) then 0
       else if j.val + 1 = i.val ∨ i.val + 1 = j.val then -1 else 0)
    else if i.val = j.val then 2
    else if j.val + 1 = i.val then -1
    else if i.val + 1 = j.val then -2
    else 0 := by
  simp only [B_tilde, D_rev, of_apply, Fin.ext_iff, Fin.val_castLT]
  split_ifs <;> simp_all

lemma B_tilde_prod_le (n : ℕ) (hn : 3 ≤ n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    B_tilde n i j * B_tilde n j i ≤
      if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then 1
      else if 1 ≤ i.val ∧ 1 ≤ j.val ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) then
        (if i.val + j.val = 2 * n - 1 then 2 else 1) else 0 := by
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  rw [B_tilde_apply, B_tilde_apply]
  generalize i.val = a at *
  generalize j.val = b at *
  rcases Nat.lt_or_ge a n with ha | ha <;> rcases Nat.lt_or_ge b n with hb | hb
  · simp only [ha, hb, and_self, ite_true, hij', ite_false, show b ≠ a by omega]
    split_ifs <;> omega
  · simp only [ite_false, hij', show b ≠ a by omega, show ¬ b < n by omega, and_false, false_and]
    split_ifs <;> omega
  · simp only [ite_false, hij', show b ≠ a by omega, show ¬ a < n by omega, and_false, false_and]
    split_ifs <;> omega
  · omega

/-! ### The concrete forbidden configurations -/

/-- The symmetrization of `!![2, -2; -2, 2]` is not positive definite. -/
lemma not_posDef_two : ¬ (SymmMatrix !![(2 : ℤ), -2; -2, 2]).PosDef := by
  intro h
  have := h.dotProduct_mulVec_pos (x := ![1, 1]) (by simp [funext_iff, Fin.forall_fin_two])
  simp [SymmMatrix, dotProduct, mulVec, Fin.sum_univ_two] at this

/-- No edge of weight `≥ 4`. -/
lemma prod_lt_four (C : Matrix (Fin m) (Fin m) ℤ) (hP : (SymmMatrix C).PosDef)
    {i j : Fin m} (hij : i ≠ j) : C i j * C j i < 4 := by
  by_contra h
  push Not at h
  refine not_posDef_two (posDef_of_le_prod C hP _ ![i, j] ?_ ?_)
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [mul_comm]

/-- The possible values of a pair of off-diagonal entries `(C i j, C j i)` for an edge. -/
lemma edge_values (C : Matrix (Fin m) (Fin m) ℤ) (hGCM : IsGeneralizedCartanMatrix C)
  (hP : (SymmMatrix C).PosDef) {i j : Fin m} (hij : i ≠ j) (h : C i j ≠ 0) :
    (C i j = -1 ∧ C j i = -1) ∨ (C i j = -1 ∧ C j i = -2) ∨ (C i j = -2 ∧ C j i = -1) ∨
    (C i j = -1 ∧ C j i = -3) ∨ (C i j = -3 ∧ C j i = -1) := by
  have h1 := hGCM.off_diag_nonpos i j hij
  have h2 := hGCM.off_diag_nonpos j i (Ne.symm hij)
  have h3 : C j i ≠ 0 := symm_ne_zero hGCM h
  have h4 := prod_lt_four C hP hij
  have a1 : C i j ≤ -1 := by omega
  have a2 : C j i ≤ -1 := by omega
  have b1 : -3 ≤ C i j := by nlinarith
  have b2 : -3 ≤ C j i := by nlinarith
  interval_cases hc : C i j <;> interval_cases hd : C j i <;> simp_all

/-- The extended diagram `G̃₂`: `a - b ≡ c` (with `b ≡ c` of weight `≥ 3`) is forbidden. -/
lemma no_G2tilde (C : Matrix (Fin m) (Fin m) ℤ) (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : C a b ≠ 0) (h2 : 3 ≤ C b c * C c b) : False := by
  have e1 := edge_product_ge_one C hGCM hab h1
  have e2 := edge_product_ge_zero C hGCM a c
  refine G_tilde₂_isNotPosDef (posDef_of_le_prod C hP _ ![c, b, a] ?_ ?_)
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [G_tilde₂] at hxy ⊢ <;> linarith

/-- The extended diagram `F̃₄`: `a - b - c = d - e` (with `c = d` of weight `≥ 2`). -/
lemma no_F4tilde (C : Matrix (Fin m) (Fin m) ℤ) (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) (p : ℕ → Fin m)
    (hinj : ∀ a b, a < 5 → b < 5 → p a = p b → a = b)
    (h1 : C (p 0) (p 1) ≠ 0) (h2 : C (p 1) (p 2) ≠ 0) (h3 : 2 ≤ C (p 2) (p 3) * C (p 3) (p 2))
    (h4 : C (p 3) (p 4) ≠ 0) : False := by
  have hne : ∀ a b, a < 5 → b < 5 → a ≠ b → p a ≠ p b := fun a b ha hb hab h =>
    hab (hinj a b ha hb h)
  have e1 := edge_product_ge_one C hGCM (hne 0 1 (by omega) (by omega) (by omega)) h1
  have e2 := edge_product_ge_one C hGCM (hne 1 2 (by omega) (by omega) (by omega)) h2
  have e4 := edge_product_ge_one C hGCM (hne 3 4 (by omega) (by omega) (by omega)) h4
  have z := edge_product_ge_zero C hGCM
  refine F_tilde₄_isNotPosDef (posDef_of_le_prod C hP _ (fun i => p (4 - i.val)) ?_ ?_)
  · intro x y hxy
    have := hinj _ _ (by omega) (by omega) hxy
    exact Fin.ext (by omega)
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [F_tilde₄] at hxy ⊢ <;>
      linarith [z (p 0) (p 2), z (p 0) (p 3), z (p 0) (p 4), z (p 1) (p 3), z (p 1) (p 4),
        z (p 2) (p 4)]

/-- The extended diagrams `C̃ₙ`: a path whose first and last edges both have weight `≥ 2`. -/
lemma no_Ctilde (C : Matrix (Fin m) (Fin m) ℤ) (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) (k : ℕ) (p : ℕ → Fin m)
    (hinj : ∀ a b, a < k + 3 → b < k + 3 → p a = p b → a = b)
    (hadj : ∀ a, a + 1 < k + 3 → C (p a) (p (a + 1)) ≠ 0)
    (hfirst : 2 ≤ C (p 0) (p 1) * C (p 1) (p 0))
    (hlast : 2 ≤ C (p (k + 1)) (p (k + 2)) * C (p (k + 2)) (p (k + 1))) : False := by
  refine C_tilde_isNotPosDef (k + 2) (by omega)
    (posDef_of_le_prod C hP _ (fun i => p i.val) ?_ ?_)
  · intro x y hxy
    exact Fin.ext (hinj _ _ x.isLt y.isLt hxy)
  · intro x y hxy
    refine (C_tilde_prod_le (k + 2) x y hxy).trans ?_
    have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have hx := x.isLt
    have hy := y.isLt
    generalize x.val = a at *
    generalize y.val = b at *
    -- an edge `a - (a + 1)` of the path has weight at least the required one
    have edge : ∀ a, a + 1 < k + 3 →
        (if a + (a + 1) = 1 ∨ a + (a + 1) = 2 * (k + 2) - 1 then (2 : ℤ) else 1) ≤
          C (p a) (p (a + 1)) * C (p (a + 1)) (p a) := by
      intro a ha
      split_ifs with h
      · rcases h with h | h
        · obtain rfl : a = 0 := by omega
          exact hfirst
        · obtain rfl : a = k + 1 := by omega
          exact hlast
      · exact edge_product_ge_one C hGCM (fun e => by have := hinj _ _ (by omega) ha e; omega)
          (hadj a ha)
    by_cases h1 : a + 1 = b ∨ b + 1 = a
    · rw [ite_eq_left h1]
      rcases h1 with rfl | rfl
      · exact edge a (by omega)
      · rw [show b + 1 + b = b + (b + 1) by ring, mul_comm (C _ _) (C _ _)]; exact edge b (by omega)
    · rw [ite_eq_right h1]
      exact edge_product_ge_zero C hGCM _ _

/-- The extended diagrams `B̃ₙ`: a path `p 0 - p 1 - ⋯ - p (k+2)` whose last edge has weight
`≥ 2`, with an extra leaf `p (k+3)` attached to `p 1`. -/
lemma no_Btilde (C : Matrix (Fin m) (Fin m) ℤ) (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) (k : ℕ) (p : ℕ → Fin m)
    (hinj : ∀ a b, a < k + 4 → b < k + 4 → p a = p b → a = b)
    (hadj : ∀ a, a + 1 < k + 3 → C (p a) (p (a + 1)) ≠ 0)
    (hleaf : C (p 1) (p (k + 3)) ≠ 0)
    (hlast : 2 ≤ C (p (k + 1)) (p (k + 2)) * C (p (k + 2)) (p (k + 1))) : False := by
  -- vertex `0` of `B̃` is the leaf `p (k + 3)`, vertex `a ≥ 1` is `p (a - 1)`
  obtain ⟨q, hq⟩ : ∃ q : ℕ → Fin m, ∀ a, q a = if a = 0 then p (k + 3) else p (a - 1) :=
    ⟨_, fun _ => rfl⟩
  refine B_tilde_isNotPosDef (k + 3) (by omega)
    (posDef_of_le_prod C hP _ (fun i => q i.val) ?_ ?_)
  · intro x y hxy
    have hx := x.isLt
    have hy := y.isLt
    simp only [hq] at hxy
    split_ifs at hxy with h1 h2 h2
    · exact Fin.ext (by omega)
    · have := hinj _ _ (by omega) (by omega) hxy; omega
    · have := hinj _ _ (by omega) (by omega) hxy; omega
    · have := hinj _ _ (by omega) (by omega) hxy; exact Fin.ext (by omega)
  · intro x y hxy
    refine (B_tilde_prod_le (k + 3) (by omega) x y hxy).trans ?_
    have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have hx := x.isLt
    have hy := y.isLt
    generalize x.val = a at *
    generalize y.val = b at *
    have hleaf' := edge_product_ge_one C hGCM
      (fun e => by have := hinj _ _ (by omega) (by omega) e; omega) hleaf
    -- an edge `a - (a + 1)` with `a ≥ 1` has weight at least the required one
    have edge : ∀ a, 1 ≤ a → a + 1 < k + 4 →
        (if a + (a + 1) = 2 * (k + 3) - 1 then (2 : ℤ) else 1) ≤
          C (q a) (q (a + 1)) * C (q (a + 1)) (q a) := by
      intro a ha1 ha
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      simp only [hq, ite_eq_right (show c + 1 ≠ 0 by omega),
        ite_eq_right (show c + 1 + 1 ≠ 0 by omega), Nat.add_sub_cancel]
      split_ifs with h
      · obtain rfl : c = k + 1 := by omega
        exact hlast
      · exact edge_product_ge_one C hGCM
          (fun e => by have := hinj _ _ (by omega) (by omega) e; omega) (hadj c (by omega))
    by_cases h1 : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
    · rw [ite_eq_left h1]
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [hq, ite_true, ite_eq_right (show (2 : ℕ) ≠ 0 by omega)]
        rw [mul_comm]; exact hleaf'
      · simp only [hq, ite_true, ite_eq_right (show (2 : ℕ) ≠ 0 by omega)]
        exact hleaf'
    rw [ite_eq_right h1]
    by_cases h2 : 1 ≤ a ∧ 1 ≤ b ∧ (a + 1 = b ∨ b + 1 = a)
    · rw [ite_eq_left h2]
      obtain ⟨ha, hb, rfl | rfl⟩ := h2
      · exact edge a ha (by omega)
      · rw [show b + 1 + b = b + (b + 1) by ring, mul_comm (C _ _) (C _ _)]
        exact edge b hb (by omega)
    · rw [ite_eq_right h2]
      exact edge_product_ge_zero C hGCM _ _

end DynkinAux
