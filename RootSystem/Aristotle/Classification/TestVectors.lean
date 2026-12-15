import test

/-!
# Forbidden subdiagrams via test vectors

If `(SymmMatrix C).PosDef`, then evaluating the quadratic form on suitable nonnegative test
vectors rules out certain configurations in the Dynkin diagram of `C`: edges of weight `≥ 4`,
and the (extended) diagrams `G̃₂`, `F̃₄`, `C̃ₙ`, `B̃ₙ`.
-/

open Finset Matrix

namespace DynkinAux

variable {m : ℕ}

/-- The vector `∑_{a < N} y a • e_{p a}`. -/
noncomputable def vecOf (p : ℕ → Fin m) (y : ℕ → ℝ) (N : ℕ) : Fin m → ℝ :=
  fun v => ∑ a ∈ range N, if p a = v then y a else 0

lemma vecOf_dot (p : ℕ → Fin m) (y : ℕ → ℝ) (N : ℕ) (w : Fin m → ℝ) :
    vecOf p y N ⬝ᵥ w = ∑ a ∈ range N, y a * w (p a) := by
  simp only [dotProduct, vecOf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

lemma mulVec_vecOf (S : Matrix (Fin m) (Fin m) ℝ) (p : ℕ → Fin m) (y : ℕ → ℝ) (N : ℕ)
    (x : Fin m) : (S *ᵥ vecOf p y N) x = ∑ b ∈ range N, y b * S x (p b) := by
  simp only [Matrix.mulVec, dotProduct, vecOf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [mul_ite, mul_comm]

lemma quad_vecOf (S : Matrix (Fin m) (Fin m) ℝ) (p : ℕ → Fin m) (y : ℕ → ℝ) (N : ℕ) :
    vecOf p y N ⬝ᵥ (S *ᵥ vecOf p y N) =
      ∑ a ∈ range N, ∑ b ∈ range N, y a * y b * S (p a) (p b) := by
  rw [vecOf_dot]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mulVec_vecOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma vecOf_apply (p : ℕ → Fin m) (y : ℕ → ℝ) (N : ℕ)
    (hinj : ∀ a b, a < N → b < N → p a = p b → a = b) (a : ℕ) (ha : a < N) :
    vecOf p y N (p a) = y a := by
  unfold vecOf
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    rw [if_neg]
    intro h
    exact hba (hinj b a (Finset.mem_range.mp hb) ha h)
  · intro h; exact absurd (Finset.mem_range.mpr ha) h

/-- Main estimate: the quadratic form of `SymmMatrix C` on `vecOf p y N` is bounded above by
the quadratic form of a "pattern" with edge weights `W`, as soon as the `W` are bounded by the
true edge weights. -/
lemma quad_le (C : Matrix (Fin m) (Fin m) ℤ) (N : ℕ) (p : ℕ → Fin m)
    (hinj : ∀ a b, a < N → b < N → p a = p b → a = b) (y : ℕ → ℝ) (hy : ∀ a, 0 ≤ y a)
    (W : ℕ → ℕ → ℝ) (hWd : ∀ a, W a a = 0)
    (hWle : ∀ a b, a < N → b < N → a ≠ b →
      W a b ≤ √((C (p a) (p b) : ℝ) * (C (p b) (p a) : ℝ))) :
    vecOf p y N ⬝ᵥ (SymmMatrix C *ᵥ vecOf p y N) ≤
      ∑ a ∈ range N, 2 * y a ^ 2 - ∑ a ∈ range N, ∑ b ∈ range N, W a b * y a * y b := by
  rw [quad_vecOf, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  have : 2 * y a ^ 2 = ∑ b ∈ range N, if a = b then 2 * y a * y b else 0 := by
    rw [Finset.sum_ite_eq]; simp [ha]; ring
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b hb => ?_
  simp only [Finset.mem_range] at ha hb
  by_cases hab : a = b
  · subst hab; simp [SymmMatrix, hWd]; apply le_of_eq; ring
  · have hp : p a ≠ p b := fun h => hab (hinj a b ha hb h)
    simp only [SymmMatrix, Matrix.of_apply, if_neg hp, if_neg hab]
    have h1 := hWle a b ha hb hab
    have h2 : 0 ≤ y a * y b := mul_nonneg (hy a) (hy b)
    nlinarith

/-- If a nonnegative test vector has nonpositive pattern value, `SymmMatrix C` is not positive
definite. -/
lemma false_of_pattern (C : Matrix (Fin m) (Fin m) ℤ) (hP : (SymmMatrix C).PosDef) (N : ℕ)
    (p : ℕ → Fin m) (hinj : ∀ a b, a < N → b < N → p a = p b → a = b) (y : ℕ → ℝ)
    (hy : ∀ a, 0 ≤ y a) (a₀ : ℕ) (ha₀ : a₀ < N) (hya₀ : y a₀ ≠ 0)
    (W : ℕ → ℕ → ℝ) (hWd : ∀ a, W a a = 0)
    (hWle : ∀ a b, a < N → b < N → a ≠ b →
      W a b ≤ √((C (p a) (p b) : ℝ) * (C (p b) (p a) : ℝ)))
    (hval : ∑ a ∈ range N, 2 * y a ^ 2 - ∑ a ∈ range N, ∑ b ∈ range N, W a b * y a * y b ≤ 0) :
    False := by
  have hne : vecOf p y N ≠ 0 := by
    intro h
    have := congrFun h (p a₀)
    rw [vecOf_apply p y N hinj a₀ ha₀] at this
    exact hya₀ this
  have hpos := hP.dotProduct_mulVec_pos hne
  simp only [star_trivial] at hpos
  have := quad_le C N p hinj y hy W hWd hWle
  linarith

/-! ### Path patterns -/

/-- Edge weights of a path pattern `0 - 1 - ⋯ - (N-1)`, with weight `s a` on the edge
`a - (a+1)`. -/
noncomputable def pathW (N : ℕ) (s : ℕ → ℝ) : ℕ → ℕ → ℝ := fun a b =>
  if b = a + 1 ∧ b < N then s a else if a = b + 1 ∧ a < N then s b else 0

lemma pathW_self (N : ℕ) (s : ℕ → ℝ) (a : ℕ) : pathW N s a a = 0 := by
  simp [pathW]

lemma sum_pathW (M N : ℕ) (hNM : N ≤ M) (s y : ℕ → ℝ) :
    ∑ a ∈ range M, ∑ b ∈ range M, pathW N s a b * y a * y b =
      2 * ∑ a ∈ range (N - 1), s a * y a * y (a + 1) := by
  have h1 : ∀ a ∈ range M, ∑ b ∈ range M, pathW N s a b * y a * y b =
      (if a + 1 < N then s a * y a * y (a + 1) else 0) +
      (if 1 ≤ a ∧ a < N then s (a - 1) * y (a - 1) * y a else 0) := by
    intro a ha
    simp only [Finset.mem_range] at ha
    have : ∀ b, pathW N s a b * y a * y b =
        (if b = a + 1 then (if a + 1 < N then s a * y a * y b else 0) else 0) +
        (if a = b + 1 then (if a < N then s b * y b * y a else 0) else 0) := by
      intro b
      unfold pathW
      by_cases h1 : b = a + 1
      · subst h1; by_cases h2 : a + 1 < N <;> simp [h2, show a ≠ a + 1 + 1 by omega]
      · by_cases h3 : a = b + 1
        · subst h3; by_cases h2 : b + 1 < N <;> simp [h2, h1]; ring
        · simp [h1, h3]
    simp only [this, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite_eq']
      by_cases h : a + 1 < N
      · simp [h, show a + 1 < M by omega]
      · simp [h]
    · rcases Nat.eq_zero_or_pos a with rfl | hpos
      · simp
      · have : ∀ b, (if a = b + 1 then (if a < N then s b * y b * y a else 0) else 0) =
            if b = a - 1 then (if a < N then s b * y b * y a else 0) else 0 := by
          intro b; congr 1; apply propext; omega
        simp only [this, Finset.sum_ite_eq']
        have hm : a - 1 < M := by omega
        simp only [Finset.mem_range, hm, if_true]
        by_cases h : a < N
        · simp [h, show 1 ≤ a by omega]
        · simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : ∑ a ∈ range M, (if a + 1 < N then s a * y a * y (a + 1) else 0) =
      ∑ a ∈ range (N - 1), s a * y a * y (a + 1) := by
    rw [← Finset.sum_filter]
    congr 1
    ext a; simp; omega
  have h3 : ∑ a ∈ range M, (if 1 ≤ a ∧ a < N then s (a - 1) * y (a - 1) * y a else 0) =
      ∑ a ∈ range (N - 1), s a * y a * y (a + 1) := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; have : N = 0 := by omega
      subst this; simp
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [show ¬ (1 ≤ 0 ∧ 0 < N) by omega, if_false, add_zero]
    simp only [show ∀ a, 1 ≤ a + 1 by omega, true_and, Nat.add_sub_cancel]
    rw [← Finset.sum_filter]
    congr 1
    ext a; simp; omega
  rw [h2, h3]; ring

/-- In a positive definite diagram, the test vector `y` along a path `p 0 - ⋯ - p (N-1)`,
with weights `s a` bounded by the edge weights, gives a positive value. -/
lemma path_pattern (C : Matrix (Fin m) (Fin m) ℤ) (hP : (SymmMatrix C).PosDef) (N : ℕ)
    (p : ℕ → Fin m) (hinj : ∀ a b, a < N → b < N → p a = p b → a = b) (y : ℕ → ℝ)
    (hy : ∀ a, 0 ≤ y a) (hN : 0 < N) (hy0 : y 0 ≠ 0) (s : ℕ → ℝ)
    (hs : ∀ a, a + 1 < N →
      s a ≤ √((C (p a) (p (a + 1)) : ℝ) * (C (p (a + 1)) (p a) : ℝ)))
    (hval : ∑ a ∈ range N, 2 * y a ^ 2 - 2 * ∑ a ∈ range (N - 1), s a * y a * y (a + 1) ≤ 0) :
    False := by
  refine false_of_pattern C hP N p hinj y hy 0 hN hy0 (pathW N s) (pathW_self N s) ?_ ?_
  · intro a b ha hb hab
    unfold pathW
    split_ifs with h1 h2
    · obtain ⟨rfl, -⟩ := h1; exact hs a hb
    · obtain ⟨rfl, -⟩ := h2; rw [mul_comm]; exact hs b ha
    · exact Real.sqrt_nonneg _
  · rwa [sum_pathW N N le_rfl]

/-- Edge weight of the extra leaf `N`, attached to vertex `1`. -/
noncomputable def leafW (N : ℕ) (t : ℝ) : ℕ → ℕ → ℝ := fun a b =>
  if (a = 1 ∧ b = N) ∨ (a = N ∧ b = 1) then t else 0

lemma sum_leafW (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (y : ℕ → ℝ) :
    ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), leafW N t a b * y a * y b =
      2 * t * y 1 * y N := by
  have : ∀ a b, leafW N t a b * y a * y b =
      (if a = 1 then (if b = N then t * y 1 * y N else 0) else 0) +
      (if a = N then (if b = 1 then t * y 1 * y N else 0) else 0) := by
    intro a b
    unfold leafW
    by_cases ha1 : a = 1
    · subst ha1; by_cases hb : b = N
      · subst hb; simp [show (1 : ℕ) ≠ b by omega]
      · simp [hb, show (1 : ℕ) ≠ N by omega]
    · by_cases haN : a = N
      · subst haN; by_cases hb : b = 1
        · subst hb; simp [ha1]; ring
        · simp [hb, ha1]
      · simp [ha1, haN]
  simp only [this, Finset.sum_add_distrib]
  simp [show 1 < N + 1 by omega]
  ring

/-- Path pattern with one extra leaf `p N` attached to `p 1`. -/
lemma path_leaf_pattern (C : Matrix (Fin m) (Fin m) ℤ) (hP : (SymmMatrix C).PosDef) (N : ℕ)
    (hN : 2 ≤ N) (p : ℕ → Fin m) (hinj : ∀ a b, a < N + 1 → b < N + 1 → p a = p b → a = b)
    (y : ℕ → ℝ) (hy : ∀ a, 0 ≤ y a) (hy0 : y 0 ≠ 0) (s : ℕ → ℝ)
    (hs : ∀ a, a + 1 < N →
      s a ≤ √((C (p a) (p (a + 1)) : ℝ) * (C (p (a + 1)) (p a) : ℝ)))
    (t : ℝ) (ht : t ≤ √((C (p 1) (p N) : ℝ) * (C (p N) (p 1) : ℝ)))
    (hval : ∑ a ∈ range (N + 1), 2 * y a ^ 2 -
      2 * ∑ a ∈ range (N - 1), s a * y a * y (a + 1) - 2 * t * y 1 * y N ≤ 0) :
    False := by
  refine false_of_pattern C hP (N + 1) p hinj y hy 0 (by omega) hy0
    (fun a b => pathW N s a b + leafW N t a b) (fun a => by simp [pathW_self, leafW]; omega)
    ?_ ?_
  · intro a b ha hb hab
    dsimp only
    by_cases hl : (a = 1 ∧ b = N) ∨ (a = N ∧ b = 1)
    · have : pathW N s a b = 0 := by unfold pathW; rw [if_neg (by omega), if_neg (by omega)]
      rw [this, zero_add]; unfold leafW; rw [if_pos hl]
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ht
      · rw [mul_comm]; exact ht
    · have : leafW N t a b = 0 := by unfold leafW; rw [if_neg hl]
      rw [this, add_zero]; unfold pathW
      split_ifs with h1 h2
      · obtain ⟨rfl, h⟩ := h1; exact hs a h
      · obtain ⟨rfl, h⟩ := h2; rw [mul_comm]; exact hs b h
      · exact Real.sqrt_nonneg _
  · simp only [add_mul, Finset.sum_add_distrib]
    rw [sum_pathW (N + 1) N (by omega), sum_leafW N hN]
    linarith

/-! ### Auxiliary facts on generalized Cartan matrices -/

lemma prod_ge_one (C : Matrix (Fin m) (Fin m) ℤ) (hGCM : IsGeneralizedCartanMatrix C)
    {i j : Fin m} (hij : i ≠ j) (h : C i j ≠ 0) : 1 ≤ C i j * C j i := by
  have h1 := hGCM.off_diag_nonpos i j hij
  have h2 := hGCM.off_diag_nonpos j i (Ne.symm hij)
  have h3 : C j i ≠ 0 := fun h' => h ((hGCM.vanish_symm i j).mpr h')
  nlinarith [show C i j ≤ -1 by omega, show C j i ≤ -1 by omega]

lemma sqrt_ge_of_prod_ge (C : Matrix (Fin m) (Fin m) ℤ) {i j : Fin m} {k : ℕ}
    (h : (k : ℤ) ≤ C i j * C j i) :
    √(k : ℝ) ≤ √((C i j : ℝ) * (C j i : ℝ)) := by
  apply Real.sqrt_le_sqrt
  exact_mod_cast h

lemma one_le_sqrt_of_adj (C : Matrix (Fin m) (Fin m) ℤ) (hGCM : IsGeneralizedCartanMatrix C)
    {i j : Fin m} (hij : i ≠ j) (h : C i j ≠ 0) :
    1 ≤ √((C i j : ℝ) * (C j i : ℝ)) := by
  have := sqrt_ge_of_prod_ge C (k := 1) (by simpa using prod_ge_one C hGCM hij h)
  simpa using this

lemma sqrt2_sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma sqrt3_sq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-! ### The concrete forbidden configurations -/

/-- No edge of weight `≥ 4`. -/
lemma prod_lt_four (C : Matrix (Fin m) (Fin m) ℤ) (hP : (SymmMatrix C).PosDef)
    {i j : Fin m} (hij : i ≠ j) : C i j * C j i < 4 := by
  by_contra h
  push_neg at h
  let p : ℕ → Fin m := fun a => if a = 0 then i else j
  refine path_pattern C hP 2 p ?_ (fun _ => 1) (fun _ => zero_le_one) (by omega) one_ne_zero
    (fun _ => 2) ?_ ?_
  · intro a b ha hb hab
    simp only [p] at hab
    split_ifs at hab <;> omega
  · intro a ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [p, if_true, show (0 + 1 = 0) = False by simp, if_false]
    have := sqrt_ge_of_prod_ge C (k := 4) (i := i) (j := j) (by exact_mod_cast h)
    have h4 : √((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · simp

/-- The extended diagram `G̃₂`: `a - b ≡ c` (with `b ≡ c` of weight `≥ 3`) is forbidden. -/
lemma no_G2tilde (C : Matrix (Fin m) (Fin m) ℤ) (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : C a b ≠ 0) (h2 : 3 ≤ C b c * C c b) : False := by
  let p : ℕ → Fin m := fun k => if k = 0 then a else if k = 1 then b else c
  let y : ℕ → ℝ := fun k => if k = 0 then 1 else if k = 1 then 2 else √3
  let s : ℕ → ℝ := fun k => if k = 0 then 1 else √3
  refine path_pattern C hP 3 p ?_ y ?_ (by omega) (by simp [y]) s ?_ ?_
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> simp_all [p]
  · intro k; simp only [y]; split_ifs <;> positivity
  · intro k hk
    have hk' : k < 2 := by omega
    interval_cases k
    · simpa [p, s] using one_le_sqrt_of_adj C hGCM hab h1
    · simpa [p, s] using sqrt_ge_of_prod_ge C (k := 3) (i := b) (j := c) (by exact_mod_cast h2)
  · simp [Finset.sum_range_succ, y, s]
    nlinarith [sqrt3_sq]

/-- The extended diagram `F̃₄`: `a - b - c = d - e` (with `c = d` of weight `≥ 2`). -/
lemma no_F4tilde (C : Matrix (Fin m) (Fin m) ℤ) (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) (p : ℕ → Fin m)
    (hinj : ∀ a b, a < 5 → b < 5 → p a = p b → a = b)
    (h1 : C (p 0) (p 1) ≠ 0) (h2 : C (p 1) (p 2) ≠ 0) (h3 : 2 ≤ C (p 2) (p 3) * C (p 3) (p 2))
    (h4 : C (p 3) (p 4) ≠ 0) : False := by
  let y : ℕ → ℝ := fun k => if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 3
    else if k = 3 then 2 * √2 else √2
  let s : ℕ → ℝ := fun k => if k = 2 then √2 else 1
  have hne : ∀ a b, a < 5 → b < 5 → a ≠ b → p a ≠ p b := fun a b ha hb hab h =>
    hab (hinj a b ha hb h)
  refine path_pattern C hP 5 p hinj y ?_ (by omega) (by simp [y]) s ?_ ?_
  · intro k; simp only [y]; split_ifs <;> positivity
  · intro k hk
    have hk' : k < 4 := by omega
    interval_cases k
    · simpa [s] using one_le_sqrt_of_adj C hGCM (hne 0 1 (by omega) (by omega) (by omega)) h1
    · simpa [s] using one_le_sqrt_of_adj C hGCM (hne 1 2 (by omega) (by omega) (by omega)) h2
    · simpa [s] using sqrt_ge_of_prod_ge C (k := 2) (by exact_mod_cast h3)
    · simpa [s] using one_le_sqrt_of_adj C hGCM (hne 3 4 (by omega) (by omega) (by omega)) h4
  · simp [Finset.sum_range_succ, y, s]
    nlinarith [sqrt2_sq]

lemma sum_range_const_of (n : ℕ) (f : ℕ → ℝ) (c : ℝ) (h : ∀ a < n, f a = c) :
    ∑ a ∈ range n, f a = (n : ℝ) * c := by
  rw [Finset.sum_congr rfl (fun a ha => h a (Finset.mem_range.mp ha))]
  simp

/-- The extended diagrams `C̃ₙ`: a path whose first and last edges both have weight `≥ 2`. -/
lemma no_Ctilde (C : Matrix (Fin m) (Fin m) ℤ) (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) (k : ℕ) (p : ℕ → Fin m)
    (hinj : ∀ a b, a < k + 3 → b < k + 3 → p a = p b → a = b)
    (hadj : ∀ a, a + 1 < k + 3 → C (p a) (p (a + 1)) ≠ 0)
    (hfirst : 2 ≤ C (p 0) (p 1) * C (p 1) (p 0))
    (hlast : 2 ≤ C (p (k + 1)) (p (k + 2)) * C (p (k + 2)) (p (k + 1))) : False := by
  let y : ℕ → ℝ := fun a => if a = 0 ∨ a = k + 2 then 1 else √2
  let s : ℕ → ℝ := fun a => if a = 0 ∨ a = k + 1 then √2 else 1
  refine path_pattern C hP (k + 3) p hinj y ?_ (by omega) (by simp [y]) s ?_ ?_
  · intro a; simp only [y]; split_ifs <;> positivity
  · intro a ha
    simp only [s]
    split_ifs with h
    · rcases h with rfl | rfl
      · exact sqrt_ge_of_prod_ge C (k := 2) (by exact_mod_cast hfirst)
      · exact sqrt_ge_of_prod_ge C (k := 2) (by exact_mod_cast hlast)
    · exact one_le_sqrt_of_adj C hGCM (fun h' => by have := hinj _ _ (by omega) ha h'; omega)
        (hadj a ha)
  · have e1 : ∑ a ∈ range (k + 3), 2 * y a ^ 2 = 4 * (k : ℝ) + 8 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      rw [sum_range_const_of (k + 1) _ 4 (fun a ha => by
        simp only [y, if_neg (show ¬ (a + 1 = 0 ∨ a + 1 = k + 2) by omega)]; nlinarith [sqrt2_sq])]
      simp [y]; ring
    have e2 : ∑ a ∈ range (k + 3 - 1), s a * y a * y (a + 1) = 2 * (k : ℝ) + 4 := by
      rw [show k + 3 - 1 = k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
      rw [sum_range_const_of k _ 2 (fun a ha => by
        simp only [s, y, if_neg (show ¬ (a + 1 = 0 ∨ a + 1 = k + 1) by omega),
          if_neg (show ¬ (a + 1 = 0 ∨ a + 1 = k + 2) by omega),
          if_neg (show ¬ (a + 1 + 1 = 0 ∨ a + 1 + 1 = k + 2) by omega)]
        nlinarith [sqrt2_sq])]
      simp only [s, y, if_neg (show ¬ (k + 1 = 0 ∨ k + 1 = k + 2) by omega),
        if_neg (show ¬ (0 + 1 = 0 ∨ 0 + 1 = k + 2) by omega)]
      simp
      nlinarith [sqrt2_sq]
    rw [e1, e2]; ring_nf; rfl

/-- The extended diagrams `B̃ₙ`: a path `p 0 - p 1 - ⋯ - p (k+2)` whose last edge has weight
`≥ 2`, with an extra leaf `p (k+3)` attached to `p 1`. -/
lemma no_Btilde (C : Matrix (Fin m) (Fin m) ℤ) (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) (k : ℕ) (p : ℕ → Fin m)
    (hinj : ∀ a b, a < k + 4 → b < k + 4 → p a = p b → a = b)
    (hadj : ∀ a, a + 1 < k + 3 → C (p a) (p (a + 1)) ≠ 0)
    (hleaf : C (p 1) (p (k + 3)) ≠ 0)
    (hlast : 2 ≤ C (p (k + 1)) (p (k + 2)) * C (p (k + 2)) (p (k + 1))) : False := by
  let y : ℕ → ℝ := fun a => if a = 0 then 1 else if a ≤ k + 1 then 2 else if a = k + 2 then √2
    else 1
  let s : ℕ → ℝ := fun a => if a = k + 1 then √2 else 1
  refine path_leaf_pattern C hP (k + 3) (by omega) p hinj y ?_ (by simp [y]) s ?_ 1 ?_ ?_
  · intro a; simp only [y]; split_ifs <;> positivity
  · intro a ha
    simp only [s]
    split_ifs with h
    · subst h; exact sqrt_ge_of_prod_ge C (k := 2) (by exact_mod_cast hlast)
    · exact one_le_sqrt_of_adj C hGCM (fun h' => by have := hinj _ _ (by omega) (by omega) h'; omega)
        (hadj a ha)
  · exact one_le_sqrt_of_adj C hGCM
      (fun h' => by have := hinj _ _ (by omega) (by omega) h'; omega) hleaf
  · have e1 : ∑ a ∈ range (k + 3 + 1), 2 * y a ^ 2 = 8 * (k : ℝ) + 16 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']
      rw [sum_range_const_of (k + 1) _ 8 (fun a ha => by
        simp only [y, if_neg (show a + 1 ≠ 0 by omega), if_pos (show a + 1 ≤ k + 1 by omega)]
        norm_num)]
      simp [y]
      nlinarith [sqrt2_sq]
    have e2 : ∑ a ∈ range (k + 3 - 1), s a * y a * y (a + 1) = 4 * (k : ℝ) + 6 := by
      rw [show k + 3 - 1 = k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
      rw [sum_range_const_of k _ 4 (fun a ha => by
        simp only [s, y, if_neg (show a + 1 ≠ k + 1 by omega), if_neg (show a + 1 ≠ 0 by omega),
          if_pos (show a + 1 ≤ k + 1 by omega), if_neg (show a + 1 + 1 ≠ 0 by omega),
          if_pos (show a + 1 + 1 ≤ k + 1 by omega)]
        norm_num)]
      simp [s, y]
      by_cases hk : k = 0
      · subst hk; simp; nlinarith [sqrt2_sq]
      · nlinarith [sqrt2_sq]
    have e3 : y 1 = 2 := by simp [y]
    have e4 : y (k + 3) = 1 := by simp [y]
    rw [e1, e2, e3, e4]; ring_nf; rfl

end DynkinAux
