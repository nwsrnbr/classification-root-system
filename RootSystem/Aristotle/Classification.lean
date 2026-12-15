import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.Data.Matrix.Cartan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.RootSystem.Irreducible

variable {ι : Type*} [DecidableEq ι]

variable {n : ℕ}

noncomputable def SymmMatrix (C : Matrix ι ι ℤ) : Matrix ι ι ℝ :=
  Matrix.of fun i j : ι ↦
    if i = j then 2
    else -√(C i j * C j i)

/-- A matrix `C` over `ℤ` is a **generalized Cartan matrix** if:
  1. Diagonal entries are 2.
  2. Off-diagonal entries are non-positive.
  3. `C i j = 0 ↔ C j i = 0` (symmetry of vanishing). -/
structure IsGeneralizedCartanMatrix {n : Type*} [DecidableEq n]
    (C : Matrix n n ℤ) : Prop where
  diag : ∀ i, C i i = 2
  off_diag_nonpos : ∀ i j, i ≠ j → C i j ≤ 0
  vanish_symm : ∀ i j, C i j = 0 ↔ C j i = 0

/-- A generalized Cartan matrix is **indecomposable** if there is no non-trivial partition
  of the index set into two subsets with all cross-entries zero.
  (Equivalently, the Dynkin diagram is connected.) -/
def IsIndecomposable {n : Type*} [DecidableEq n]
    (C : Matrix n n ℤ) : Prop :=
  ∀ (S : Set n), S ≠ ∅ → S ≠ Set.univ →
    ∃ i ∈ S, ∃ j ∉ S, C i j ≠ 0

theorem no_cycle (C : Matrix (Fin n) (Fin n) ℤ)
    (hGCM : IsGeneralizedCartanMatrix C)
    (k : ℕ) (hk : 3 ≤ k) (f : Fin k ↪ Fin n)
    (hcycle : ∀ i : Fin k, C (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ≠ 0) :
    ¬(SymmMatrix C).PosDef := by
  sorry

/-- The set of neighbors of vertex `u` in the Dynkin diagram. -/
def neighborSet (C : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => C i j ≠ 0 ∧ i ≠ j

def degree (C : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : ℕ :=
  (neighborSet C i).card

def IsBranch (C : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Prop :=
  3 ≤ degree C i

instance IsBranch.decidable (C : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Decidable (IsBranch C i) :=
  inferInstanceAs (Decidable (3 ≤ degree C i))

def numOfBranch (C : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  (Finset.univ.filter (fun i => IsBranch C i)).card

/-
**Corrected statement**: An indecomposable GCM of size ≥ 5 with positive-definite
    symmetrization has at most one branch vertex (vertex of degree ≥ 3).
    The proof uses the fact that if there were two branch vertices, we could
    construct a non-negative nonzero vector making the quadratic form ≤ 0,
    contradicting positive definiteness.
-/
theorem pos_numOfBranch_le_one (C : Matrix (Fin n) (Fin n) ℤ)
    (hGCM : IsGeneralizedCartanMatrix C) (hI : IsIndecomposable C)
    (hP : (SymmMatrix C).PosDef) :
    numOfBranch C ≤ 1 := by
  sorry

/-
In a generalized Cartan matrix with positive definite symmetrization,
every vertex has degree at most 3.
-/
theorem pos_degree_le_three (C : Matrix (Fin n) (Fin n) ℤ)
    (hGCM : IsGeneralizedCartanMatrix C)
    (hP : (SymmMatrix C).PosDef) (i : Fin n) :
    degree C i ≤ 3 := by
  sorry

/-- Adjacency in the Dynkin diagram with the vertex `u` deleted: `a` and `b` are
adjacent, and neither of them is `u`. -/
def adjExcl (C : Matrix (Fin n) (Fin n) ℤ) (u : Fin n) (a b : Fin n) : Prop :=
  a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ C a b ≠ 0

instance (C : Matrix (Fin n) (Fin n) ℤ) (u : Fin n) : DecidableRel (adjExcl C u) := by
  intro a b; unfold adjExcl; infer_instance

/-- Reachability in the Dynkin diagram with the vertex `u` deleted. -/
def reachExcl (C : Matrix (Fin n) (Fin n) ℤ) (u v w : Fin n) : Prop :=
  Relation.ReflTransGen (adjExcl C u) v w

/-- The branch at `u` through `v`: all vertices reachable from `v` without
passing through `u`. -/
def branchSet (C : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n) : Set (Fin n) :=
  {w | reachExcl C u v w}

/-- The number of vertices in the branch at `u` through `v`. -/
noncomputable def branchSize (C : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n) : ℕ :=
  (branchSet C u v).ncard

theorem branchSize_bounds (C : Matrix (Fin n) (Fin n) ℤ)
    (hGCM : IsGeneralizedCartanMatrix C) (hP : (SymmMatrix C).PosDef)
    (u : Fin n) (hu : degree C u = 3)
    (v₁ v₂ v₃ : Fin n)
    (hv₁ : v₁ ∈ neighborSet C u) (hv₂ : v₂ ∈ neighborSet C u)
    (hv₃ : v₃ ∈ neighborSet C u)
    (hdist : v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃)
    (h12 : branchSize C u v₁ ≤ branchSize C u v₂)
    (h23 : branchSize C u v₂ ≤ branchSize C u v₃) :
      branchSize C u v₁ = 1 ∧
      (branchSize C u v₂ = 1 ∨ branchSize C u v₂ = 2 ∧ branchSize C u v₃ ≤ 4) := by
  sorry

variable {E F : Type*}
  [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
  (P : RootPairing ι ℝ E F) [P.IsCrystallographic] (b : P.Base)

theorem root_cartan_pos : (SymmMatrix b.cartanMatrix).PosDef := by
  sorry

/-- Two matrices are **Cartan-equivalent** if they are related by simultaneous
  permutation of rows and columns (i.e., reindexing).
  Here `σ : m ≃ n` gives `(reindex σ σ) C` with `((reindex σ σ) C) i j = C (σ⁻¹ i) (σ⁻¹ j)`. -/
def CartanEquiv {m : Type u_1} {n : Type u_2} (C : Matrix m m ℤ) (C' : Matrix n n ℤ) : Prop :=
  ∃ σ : m ≃ n, C' = (Matrix.reindex σ σ) C

/-
**The original statement is false**, so it has been commented out.

* `n` is a section variable, so the statement claims the conclusion for *every* `n`
  simultaneously, whereas a fixed root system has a fixed rank;
* there is no irreducibility hypothesis, so reducible root systems such as `A₁ × A₁ × A₁`
  (whose Cartan matrix is `2 • 1 : Matrix (Fin 3) (Fin 3) ℤ`) are not covered;
* `CartanMatrix.E 6`, `CartanMatrix.E 7`, `CartanMatrix.E 8` do not exist in Mathlib (the names are
  `CartanMatrix.E₆`, `CartanMatrix.E₇`, `CartanMatrix.E₈`), so the statement did not elaborate.

See `A1Cube.not_classification` and `not_classification_root` below for a formal disproof
(with the names `E₆`, `E₇`, `E₈`), valid for every value of `n`.

theorem classification_root :
    CartanEquiv (CartanMatrix.A n) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.B n) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.C n) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.D n) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.E 6) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.E 7) b.cartanMatrix ∨
    CartanEquiv (CartanMatrix.E 8) b.cartanMatrix ∨
    CartanEquiv CartanMatrix.F₄ b.cartanMatrix ∨
    CartanEquiv CartanMatrix.G₂ b.cartanMatrix := by
  sorry
-/

/-- **Corrected statement** of `classification_root` (not proved here).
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
  sorry

/-! ## Counterexample: the root system `A₁ × A₁ × A₁` -/

open Module

namespace A1Cube

abbrev V := EuclideanSpace ℝ (Fin 3)

/-- sign attached to a boolean -/
def sg (s : Bool) : ℝ := if s then 1 else -1

lemma sg_mul_self (s : Bool) : sg s * sg s = 1 := by cases s <;> simp [sg]

noncomputable def vec (c : ℝ) (p : Fin 3 × Bool) : V :=
  WithLp.toLp 2 (fun k => if k = p.1 then c * sg p.2 else 0)

@[simp] lemma vec_apply (c : ℝ) (p : Fin 3 × Bool) (k : Fin 3) :
    vec c p k = if k = p.1 then c * sg p.2 else 0 := rfl

lemma vec_injective {c : ℝ} (hc : c ≠ 0) : Function.Injective (vec c) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have h1 := congrArg (fun v : V => v i) h
  have h2 := congrArg (fun v : V => v j) h
  simp only [vec_apply, if_true] at h1 h2
  by_cases hij : i = j
  · subst hij
    cases s <;> cases t <;> first | rfl | (simp only [sg] at h1; norm_num at h1; exact absurd (by linarith : c = 0) hc)
  · rw [if_neg hij] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hc
    · cases s <;> simp [sg] at h

lemma inner_vec (c d : ℝ) (p q : Fin 3 × Bool) :
    inner ℝ (vec c p) (vec d q) = if p.1 = q.1 then c * d * sg p.2 * sg q.2 else 0 := by
  rw [PiLp.inner_apply]
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  fin_cases i <;> fin_cases j <;> simp <;> ring

noncomputable def pairingMap : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := innerₗ V

instance : pairingMap.IsPerfPair := by
  apply LinearMap.IsPerfPair.of_injective
  · intro x y h
    have := congrArg (fun f => f (x - y)) h
    simp only [pairingMap, innerₗ_apply_apply] at this
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, this, sub_self]
  · intro x y h
    have := congrArg (fun f => f (x - y)) h
    simp only [pairingMap, LinearMap.flip_apply, innerₗ_apply_apply] at this
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_right, this, sub_self]

def refl (i : Fin 3 × Bool) : (Fin 3 × Bool) ≃ (Fin 3 × Bool) where
  toFun q := if q.1 = i.1 then (q.1, !q.2) else q
  invFun q := if q.1 = i.1 then (q.1, !q.2) else q
  left_inv q := by obtain ⟨a, b⟩ := q; by_cases h : a = i.1 <;> simp [h]
  right_inv q := by obtain ⟨a, b⟩ := q; by_cases h : a = i.1 <;> simp [h]

lemma vec_refl (c : ℝ) (i q : Fin 3 × Bool) :
    vec c q - (if q.1 = i.1 then 2 * sg q.2 * sg i.2 else 0) • vec c i = vec c (refl i q) := by
  ext k
  obtain ⟨a, s⟩ := q
  obtain ⟨b, t⟩ := i
  by_cases h : a = b
  · subst h
    simp only [refl, Equiv.coe_fn_mk, if_true, PiLp.sub_apply, PiLp.smul_apply, vec_apply,
      smul_eq_mul]
    split_ifs
    · cases s <;> cases t <;> simp [sg] <;> ring
    · simp
  · simp [refl, h]

/-- The root system `A₁ × A₁ × A₁` in `ℝ³`: roots `±eᵢ`, coroots `±2eᵢ`. -/
noncomputable def rootPairing : RootPairing (Fin 3 × Bool) ℝ V V where
  toLinearMap := pairingMap
  root := ⟨vec 1, vec_injective one_ne_zero⟩
  coroot := ⟨vec 2, vec_injective two_ne_zero⟩
  root_coroot_two i := by
    simp only [pairingMap, Function.Embedding.coeFn_mk, innerₗ_apply_apply, inner_vec, if_true]
    linear_combination 2 * sg_mul_self i.2
  reflectionPerm := refl
  reflectionPerm_root i j := by
    simp only [pairingMap, Function.Embedding.coeFn_mk, innerₗ_apply_apply, inner_vec]
    rw [← vec_refl]
    congr 2
    split_ifs <;> ring
  reflectionPerm_coroot i j := by
    simp only [pairingMap, Function.Embedding.coeFn_mk, innerₗ_apply_apply, inner_vec]
    rw [← vec_refl]
    congr 2
    split_ifs with h1 h2 h2
    · ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

lemma pairing_eq (i j : Fin 3 × Bool) :
    rootPairing.pairing i j = if i.1 = j.1 then 2 * sg i.2 * sg j.2 else 0 := by
  simp only [RootPairing.pairing, rootPairing, pairingMap, RootPairing.root',
    Function.Embedding.coeFn_mk]
  rw [innerₗ_apply_apply, inner_vec]
  split_ifs <;> ring

instance : rootPairing.IsCrystallographic where
  exists_value i j := by
    refine ⟨if i.1 = j.1 then (if i.2 = j.2 then 2 else -2) else 0, ?_⟩
    rw [pairing_eq]
    obtain ⟨a, s⟩ := i
    obtain ⟨c, t⟩ := j
    cases s <;> cases t <;> split_ifs <;> simp_all [sg]

lemma vec_ne_zero {c : ℝ} (hc : c ≠ 0) (p : Fin 3 × Bool) : vec c p ≠ 0 := by
  intro h
  have := congrArg (fun v : V => v p.1) h
  simp only [vec_apply, if_true, PiLp.zero_apply] at this
  rcases mul_eq_zero.mp this with h | h
  · exact hc h
  · cases hp : p.2 <;> simp [hp, sg] at h

lemma linIndep_vec {c : ℝ} (hc : c ≠ 0) :
    LinearIndepOn ℝ (vec c) (↑(Finset.univ.filter (fun p : Fin 3 × Bool => p.2 = true))) := by
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro x; exact vec_ne_zero hc _
  · rintro ⟨⟨a, s⟩, hx⟩ ⟨⟨d, t⟩, hy⟩ hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
    subst hx hy
    simp only [inner_vec]
    rw [if_neg]
    intro h
    exact hxy (by simp_all)

lemma vec_neg (c : ℝ) (a : Fin 3) (s : Bool) : -vec c (a, s) = vec c (a, !s) := by
  ext k
  by_cases h : k = a <;> cases s <;> simp [h, sg]

lemma vec_mem_or_neg_mem (c : ℝ) (i : Fin 3 × Bool) :
    vec c i ∈ AddSubmonoid.closure
        (vec c '' ↑(Finset.univ.filter (fun p : Fin 3 × Bool => p.2 = true))) ∨
      -vec c i ∈ AddSubmonoid.closure
        (vec c '' ↑(Finset.univ.filter (fun p : Fin 3 × Bool => p.2 = true))) := by
  obtain ⟨a, s⟩ := i
  cases s
  · right
    rw [vec_neg]
    exact AddSubmonoid.subset_closure ⟨(a, true), by simp, rfl⟩
  · left
    exact AddSubmonoid.subset_closure ⟨(a, true), by simp, rfl⟩

/-- The base `{e₀, e₁, e₂}`. -/
noncomputable def base : rootPairing.Base where
  support := Finset.univ.filter (fun p => p.2 = true)
  linearIndepOn_root := linIndep_vec one_ne_zero
  linearIndepOn_coroot := linIndep_vec two_ne_zero
  root_mem_or_neg_mem i := vec_mem_or_neg_mem 1 i
  coroot_mem_or_neg_mem i := vec_mem_or_neg_mem 2 i

lemma mem_support {p : Fin 3 × Bool} (hp : p ∈ base.support) : p.2 = true := by
  simpa [base] using hp

lemma cartanMatrix_off_diag (i j : base.support) (h : i ≠ j) : base.cartanMatrix i j = 0 := by
  rw [RootPairing.Base.cartanMatrix_apply_eq_zero_iff_pairing, pairing_eq, if_neg]
  intro h'
  apply h
  obtain ⟨⟨a, s⟩, hs⟩ := i
  obtain ⟨⟨d, t⟩, ht⟩ := j
  have hs' := mem_support hs
  have ht' := mem_support ht
  simp only at hs' ht' h'
  subst hs' ht' h'
  rfl

lemma card_support : Fintype.card base.support = 3 := by
  rw [Fintype.card_coe]; rfl

end A1Cube

lemma A1Cube.not_cartanEquiv {m : ℕ} (X : Matrix (Fin m) (Fin m) ℤ)
    (h : m ≠ 3 ∨ ∃ k l, k ≠ l ∧ X k l ≠ 0) : ¬ CartanEquiv X A1Cube.base.cartanMatrix := by
  rintro ⟨σ, hσ⟩
  rcases h with h | ⟨k, l, hkl, h⟩
  · exact h (by simpa [A1Cube.card_support] using Fintype.card_congr σ)
  · apply h
    have := congrFun (congrFun hσ (σ k)) (σ l)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at this
    rw [← this]
    exact A1Cube.cartanMatrix_off_diag _ _ (σ.injective.ne hkl)

theorem A1Cube.not_classification (n : ℕ) : ¬ (
    CartanEquiv (CartanMatrix.A n) A1Cube.base.cartanMatrix ∨
    CartanEquiv (CartanMatrix.B n) A1Cube.base.cartanMatrix ∨
    CartanEquiv (CartanMatrix.C n) A1Cube.base.cartanMatrix ∨
    CartanEquiv (CartanMatrix.D n) A1Cube.base.cartanMatrix ∨
    CartanEquiv CartanMatrix.E₆ A1Cube.base.cartanMatrix ∨
    CartanEquiv CartanMatrix.E₇ A1Cube.base.cartanMatrix ∨
    CartanEquiv CartanMatrix.E₈ A1Cube.base.cartanMatrix ∨
    CartanEquiv CartanMatrix.F₄ A1Cube.base.cartanMatrix ∨
    CartanEquiv CartanMatrix.G₂ A1Cube.base.cartanMatrix) := by
  have key : ∀ X : Matrix (Fin 3) (Fin 3) ℤ, X 0 1 ≠ 0 → ¬ CartanEquiv X A1Cube.base.cartanMatrix :=
    fun X hX => A1Cube.not_cartanEquiv X (Or.inr ⟨0, 1, by decide, hX⟩)
  have fam : ∀ (F : (m : ℕ) → Matrix (Fin m) (Fin m) ℤ), F 3 0 1 ≠ 0 →
      ¬ CartanEquiv (F n) A1Cube.base.cartanMatrix := by
    intro F hF
    rcases eq_or_ne n 3 with rfl | hn
    · exact key _ hF
    · exact A1Cube.not_cartanEquiv _ (Or.inl hn)
  rintro (h | h | h | h | h | h | h | h | h)
  · exact fam CartanMatrix.A (by decide) h
  · exact fam CartanMatrix.B (by decide) h
  · exact fam CartanMatrix.C (by decide) h
  · exact fam CartanMatrix.D (by decide) h
  all_goals exact A1Cube.not_cartanEquiv _ (Or.inl (by decide)) h

/-- **Disproof of the original `classification_root`.** The statement of `classification_root`
(with `E 6`, `E 7`, `E 8` read as `E₆`, `E₇`, `E₈`), universally quantified over all of its
variables as it was in the file, is false. -/
theorem not_classification_root :
    ¬ ∀ (n : ℕ) (ι E F : Type) [DecidableEq ι]
      [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
      [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
      (P : RootPairing ι ℝ E F) [P.IsCrystallographic] (b : P.Base),
      CartanEquiv (CartanMatrix.A n) b.cartanMatrix ∨
      CartanEquiv (CartanMatrix.B n) b.cartanMatrix ∨
      CartanEquiv (CartanMatrix.C n) b.cartanMatrix ∨
      CartanEquiv (CartanMatrix.D n) b.cartanMatrix ∨
      CartanEquiv CartanMatrix.E₆ b.cartanMatrix ∨
      CartanEquiv CartanMatrix.E₇ b.cartanMatrix ∨
      CartanEquiv CartanMatrix.E₈ b.cartanMatrix ∨
      CartanEquiv CartanMatrix.F₄ b.cartanMatrix ∨
      CartanEquiv CartanMatrix.G₂ b.cartanMatrix :=
  fun h => A1Cube.not_classification 0 (h 0 _ _ _ A1Cube.rootPairing A1Cube.base)
