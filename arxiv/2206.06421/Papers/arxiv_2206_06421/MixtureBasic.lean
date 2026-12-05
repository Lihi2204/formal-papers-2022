module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-ge Xie, Peng Wang, "Repro Samples
   Method for Finite- and Large-Sample Inferences", arXiv:2206.06421 (v1),
   https://arxiv.org/abs/2206.06421. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.GaussianProjection

/-!
# Normal Mixture Membership Assignments and Cluster Orthogonal Projectors

Normal mixture membership assignments, design matrices, cluster constant subspaces, data and noise
vectors, and orthogonal cluster projectors (Section 4.1) of Min-ge Xie and Peng Wang, *Repro
Samples Method for Finite- and Large-Sample Inferences* (`arXiv:2206.06421v1`), formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_06421.MembershipAssignment`: surjective cluster assignment of `n`
  observations into `τ` nonempty components, with `clusterSet`, `membershipMatrix`,
  `expandClusterVec`, `clusterSpan`, `mixtureDataVec`, `mixtureNoiseVec`, `hatProj`, and
  `residProj`.

## Source correspondence

- `ReproArchiveJune2022.tex` (Section 4.1, lines 1084–1150).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_06421

open MeasureTheory Metric ProbabilityTheory Real Set
open scoped RealInnerProductSpace Matrix

local notation:max "Euc(" n ")" => EuclideanSpace ℝ (Fin n)

private theorem norm_sq_proj_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Submodule ℝ E) (x : E) :
    ‖x‖ ^ 2 = ‖K.starProjection x‖ ^ 2 + ‖Kᗮ.starProjection x‖ ^ 2 := by
  conv_lhs => rw [← K.starProjection_add_starProjection_orthogonal x]
  rw [norm_add_sq_real, (Submodule.mem_orthogonal K _).mp (Submodule.starProjection_apply_mem Kᗮ x)
    _ (Submodule.starProjection_apply_mem K x)]; ring

/-- Surjective cluster membership assignment of `n` observations into `τ` nonempty components. -/
@[ext] structure MembershipAssignment (n τ : ℕ) where
  /-- Component index assigned to each sample unit `i : Fin n`. -/
  assign : Fin n → Fin τ
  /-- Surjectivity ensuring every component `k : Fin τ` contains at least one observation. -/
  surjective : Function.Surjective assign

local notation:max "MA(" n ", " τ ")" => MembershipAssignment n τ

namespace MembershipAssignment

variable {n τ : ℕ}

/-- Decidable equality on `MembershipAssignment n τ` induced by `assign`. -/
instance instDecidableEq : DecidableEq MA(n, τ) := fun M₁ M₂ ↦
  decidable_of_iff (M₁.assign = M₂.assign) MembershipAssignment.ext_iff.symm

/-- Finite enumeration of surjective assignments `Fin n → Fin τ`. -/
instance instFintype : Fintype MA(n, τ) := Fintype.ofEquiv {f : Fin n → Fin τ //
    Function.Surjective f}
  ⟨fun f ↦ ⟨f.1, f.2⟩, fun M ↦ ⟨M.assign, M.surjective⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The number of surjective assignments into `τ` clusters is at most `τ ^ n`. -/
theorem card_le_pow (n τ : ℕ) : Fintype.card MA(n, τ) ≤ τ ^ n := by
  simpa using Fintype.card_le_of_injective (assign (n := n) (τ := τ)) fun _ _ h ↦
    MembershipAssignment.ext h

/-- Surjectivity implies `τ ≤ n`. -/
theorem le_sample_size (M : MembershipAssignment n τ) : τ ≤ n := by
  simpa using Fintype.card_le_of_surjective M.assign M.surjective

/-- Permutes component labels of `M` by an equivalence `e : Fin τ ≃ Fin τ`. -/
def reindex (M : MA(n, τ)) (e : Fin τ ≃ Fin τ) : MA(n, τ) :=
  ⟨e ∘ M.assign, e.surjective.comp M.surjective⟩

variable (M : MA(n, τ))

/-- Finite set of sample indices belonging to component `k : Fin τ`. -/
def clusterSet (k : Fin τ) : Finset (Fin n) := Finset.univ.filter (fun i ↦ M.assign i = k)

@[simp, grind =] theorem mem_clusterSet (k : Fin τ) (i : Fin n) :
    i ∈ M.clusterSet k ↔ M.assign i = k := by simp [clusterSet]

/-- Every cluster of `M` contains at least one observation. -/
theorem clusterSet_nonempty (k : Fin τ) : (M.clusterSet k).Nonempty :=
  let ⟨i, hi⟩ := M.surjective k; ⟨i, by simp [hi]⟩

/-- Every cluster of `M` has cardinality at least `1`. -/
theorem one_le_card_clusterSet (k : Fin τ) : 1 ≤ (M.clusterSet k).card :=
  Finset.card_pos.mpr (M.clusterSet_nonempty k)

/-- Distinct clusters of `M` are disjoint subsets of `Fin n`. -/
theorem pairwiseDisjoint_clusterSet : (univ : Set (Fin τ)).PairwiseDisjoint M.clusterSet :=
  fun _ _ _ _ hk ↦ Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
    hk (((M.mem_clusterSet _ _).mp hi₁).symm.trans ((M.mem_clusterSet _ _).mp hi₂))

@[simp] theorem biUnion_clusterSet : Finset.univ.biUnion M.clusterSet = Finset.univ := by ext; simp

@[simp] theorem sum_card_clusterSet : ∑ k : Fin τ, (M.clusterSet k).card = n := by
  simpa [M.biUnion_clusterSet] using (Finset.card_biUnion (s := Finset.univ) (t := M.clusterSet)
    fun k₁ _ k₂ _ hk ↦ M.pairwiseDisjoint_clusterSet (mem_univ k₁) (mem_univ k₂) hk).symm

/-- Binary `n × τ` membership design matrix whose `(i, k)` entry indicates `M.assign i = k`. -/
def membershipMatrix : Matrix (Fin n) (Fin τ) ℝ :=
  Matrix.of fun i k ↦ if M.assign i = k then 1 else 0

@[simp, grind =] theorem membershipMatrix_apply (i : Fin n) (k : Fin τ) :
    M.membershipMatrix i k = if M.assign i = k then 1 else 0 := rfl

/-- Gram matrix `Mᵀ M` equals the diagonal matrix of cluster sizes. -/
theorem transpose_mul_membershipMatrix :
    M.membershipMatrixᵀ * M.membershipMatrix =
      Matrix.diagonal (fun k ↦ ((M.clusterSet k).card : ℝ)) := by
  ext k₁ k₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, membershipMatrix_apply,
    Matrix.diagonal_apply]; by_cases hk : k₁ = k₂
  · subst hk; simp only [↓reduceIte]; rw [show (∑ i : Fin n, (if M.assign i = k₁ then (1 : ℝ) else
      0) * if M.assign i = k₁ then 1 else 0) =
      ∑ i : Fin n, if M.assign i = k₁ then 1 else 0 from Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : M.assign i = k₁ <;> simp [h], Finset.sum_boole]; rfl
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases h1 : M.assign i = k₁ <;> simp [h1, hk]

/-- Lifts a component-level vector `v : Fin τ → ℝ` to `EuclideanSpace ℝ (Fin n)` along `M`. -/
def expandClusterVec (v : Fin τ → ℝ) : Euc(n) := WithLp.toLp 2 (fun i ↦ v (M.assign i))

@[simp, grind =] theorem expandClusterVec_apply (v : Fin τ → ℝ) (i : Fin n) :
    M.expandClusterVec v i = v (M.assign i) := rfl

@[simp, grind =] theorem membershipMatrix_mulVec_apply (v : Fin τ → ℝ) (i : Fin n) :
    M.membershipMatrix.mulVec v i = M.expandClusterVec v i := by
  simp [Matrix.mulVec, dotProduct, membershipMatrix_apply, expandClusterVec_apply]

@[simp] theorem expandClusterVec_one : M.expandClusterVec (fun _ ↦ 1) = WithLp.toLp 2 fun _ ↦ 1 :=
  rfl

/-- Subspace of `EuclideanSpace ℝ (Fin n)` of vectors constant on every cluster of `M`. -/
def clusterSpan : Submodule ℝ Euc(n) where
  carrier := {x | ∀ i j, M.assign i = M.assign j → x i = x j}
  add_mem' ha hb i j hij := by simp [ha i j hij, hb i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hx i j hij := by simp [hx i j hij]

@[simp, grind =] theorem mem_clusterSpan_iff (x : Euc(n)) :
    x ∈ M.clusterSpan ↔ ∀ i j, M.assign i = M.assign j → x i = x j := Iff.rfl

/-- Every lifted cluster vector `M.expandClusterVec v` belongs to `M.clusterSpan`. -/
theorem expandClusterVec_mem_clusterSpan (v : Fin τ → ℝ) :
    M.expandClusterVec v ∈ M.clusterSpan := fun _ _ hij ↦ congrArg v hij

/-- Membership in `M.clusterSpan` is equivalent to being of the form `M.expandClusterVec v`. -/
theorem mem_clusterSpan_exists (x : Euc(n)) :
    x ∈ M.clusterSpan ↔ ∃ v : Fin τ → ℝ, M.expandClusterVec v = x :=
  ⟨fun hx ↦ ⟨fun k ↦ x (Classical.choose (M.surjective k)),
      by ext i; exact hx _ i (Classical.choose_spec (M.surjective (M.assign i)))⟩,
    fun ⟨v, hv⟩ ↦ hv ▸ M.expandClusterVec_mem_clusterSpan v⟩

/-- `M.clusterSpan` equals the Euclidean column space of `M.membershipMatrix`. -/
theorem clusterSpan_eq_range_toEuclideanLin :
    M.clusterSpan = LinearMap.range M.membershipMatrix.toEuclideanLin := by
  ext x; rw [M.mem_clusterSpan_exists, LinearMap.mem_range]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨WithLp.toLp 2 v, by
      ext i; exact (M.membershipMatrix_mulVec_apply v i).trans (congrArg (· i) hv)⟩,
    fun ⟨w, hw⟩ ↦ ⟨w.ofLp, by
      ext i; exact (M.membershipMatrix_mulVec_apply w.ofLp i).symm.trans (congrArg (· i) hw)⟩⟩

private def expandClusterLinearEquiv : (Fin τ → ℝ) ≃ₗ[ℝ] M.clusterSpan := LinearEquiv.ofBijective
  ({ toFun := fun v ↦ ⟨M.expandClusterVec v, M.expandClusterVec_mem_clusterSpan v⟩,
     map_add' := fun _ _ ↦ (by ext; rfl), map_smul' := fun _ _ ↦ (by ext; rfl) } :
    (Fin τ → ℝ) →ₗ[ℝ] M.clusterSpan)
  ⟨fun _ _ h ↦ funext fun k ↦ let ⟨i, hi⟩ := M.surjective k;
      hi ▸ congrArg (fun x : Euc(n) ↦ x i) (congrArg Subtype.val h),
    fun ⟨x, hx⟩ ↦ let ⟨v, hv⟩ := (M.mem_clusterSpan_exists x).mp hx; ⟨v, Subtype.ext hv⟩⟩

@[simp] theorem finrank_clusterSpan : Module.finrank ℝ M.clusterSpan = τ := by
  rw [M.expandClusterLinearEquiv.symm.finrank_eq, Module.finrank_fin_fun]

@[simp] theorem finrank_clusterSpan_orthogonal : Module.finrank ℝ ↥M.clusterSpanᗮ = n - τ := by
  have h := M.clusterSpan.finrank_add_finrank_orthogonal
  rw [M.finrank_clusterSpan, finrank_euclideanSpace_fin] at h; omega

/-- Normal mixture data vector `M μ + diag(M σ) u` in `EuclideanSpace ℝ (Fin n)`. -/
def mixtureDataVec (μ σ : Fin τ → ℝ) (u : Euc(n)) : Euc(n) :=
  WithLp.toLp 2 (fun i ↦ μ (M.assign i) + σ (M.assign i) * u i)

/-- Heteroscedastic normal mixture noise vector `W = diag(M σ) u` in `EuclideanSpace ℝ (Fin n)`. -/
def mixtureNoiseVec (σ : Fin τ → ℝ) (u : Euc(n)) : Euc(n) :=
  WithLp.toLp 2 (fun i ↦ σ (M.assign i) * u i)

@[simp, grind =] theorem mixtureDataVec_apply (μ σ : Fin τ → ℝ) (u : Euc(n)) (i : Fin n) :
    M.mixtureDataVec μ σ u i = μ (M.assign i) + σ (M.assign i) * u i := rfl

@[simp, grind =] theorem mixtureNoiseVec_apply (σ : Fin τ → ℝ) (u : Euc(n)) (i : Fin n) :
    M.mixtureNoiseVec σ u i = σ (M.assign i) * u i := rfl

/-- Decomposition of `mixtureDataVec` into mean signal plus noise vector. -/
theorem mixtureDataVec_eq_add (μ σ : Fin τ → ℝ) (u : Euc(n)) :
    M.mixtureDataVec μ σ u = M.expandClusterVec μ + M.mixtureNoiseVec σ u := by ext; rfl

@[simp] theorem mixtureNoiseVec_const (s : ℝ) (u : Euc(n)) :
    M.mixtureNoiseVec (fun _ ↦ s) u = s • u := by ext; rfl

/-- Continuity of the diagonal noise scaling operator `M.mixtureNoiseVec σ`. -/
@[fun_prop] theorem continuous_mixtureNoiseVec (σ : Fin τ → ℝ) : Continuous (M.mixtureNoiseVec σ) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i))

/-- Two-sided Euclidean norm bounds `σ_min ‖u‖ ≤ ‖M.mixtureNoiseVec σ u‖ ≤ σ_max ‖u‖`. -/
theorem norm_mixtureNoiseVec_bounds (σ : Fin τ → ℝ) {σ_min σ_max : ℝ} (hmin₀ : 0 ≤ σ_min)
    (hmin : ∀ k, σ_min ≤ σ k) (hmax : ∀ k, σ k ≤ σ_max) (u : Euc(n)) :
    σ_min * ‖u‖ ≤ ‖M.mixtureNoiseVec σ u‖ ∧ ‖M.mixtureNoiseVec σ u‖ ≤ σ_max * ‖u‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (M.mixtureNoiseVec σ u) 0, Subsingleton.elim u 0]; simp
  have hmax₀ : 0 ≤ σ_max := hmin₀.trans ((hmin (M.assign ⟨0, hn⟩)).trans (hmax _))
  refine ⟨nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_, nonneg_le_nonneg_of_sq_le_sq (mul_nonneg
    hmax₀ (norm_nonneg _)) ?_⟩ <;> simp only [← sq, mul_pow, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum, mixtureNoiseVec_apply, Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmin₀ (hmin _)
      2) (sq_nonneg _)
  · exact Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hmin₀.trans
      (hmin _)) (hmax _) 2) (sq_nonneg _)

/-- Positive component scales preserve nonvanishing of noise vectors. -/
theorem mixtureNoiseVec_ne_zero {σ : Fin τ → ℝ} (hσ : ∀ k, 0 < σ k) {u : Euc(n)} (hu : u ≠ 0) :
    M.mixtureNoiseVec σ u ≠ 0 := fun h0 ↦ hu <| by
  ext i; exact (mul_eq_zero.mp (congrArg (· i) h0)).resolve_left (hσ (M.assign i)).ne'

/-- Orthogonal hat projector `H_τ = M_τ (M_τᵀ M_τ)⁻¹ M_τᵀ` onto `M.clusterSpan`. -/
def hatProj : Euc(n) →L[ℝ] Euc(n) := M.clusterSpan.starProjection

/-- Residual orthogonal projector `I - H_τ` onto `M.clusterSpanᗮ`. -/
def residProj : Euc(n) →L[ℝ] Euc(n) := M.clusterSpanᗮ.starProjection

/-- Cluster-mean coordinate formula for the orthogonal hat projector `M.hatProj`. -/
theorem hatProj_apply (y : Euc(n)) (i : Fin n) :
    M.hatProj y i = (∑ j ∈ M.clusterSet (M.assign i), y j) / (M.clusterSet (M.assign i)).card := by
  set z := M.expandClusterVec (fun k ↦ (∑ j ∈ M.clusterSet k, y j) / (M.clusterSet k).card)
  suffices h : M.hatProj y = z from congrArg (· i) h
  refine Submodule.eq_starProjection_of_mem_orthogonal (M.expandClusterVec_mem_clusterSpan _)
    ((Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_)
  obtain ⟨v, rfl⟩ := (M.mem_clusterSpan_exists w).mp hw
  rw [PiLp.inner_apply, ← M.biUnion_clusterSet, Finset.sum_biUnion (fun k₁ _ k₂ _ hk ↦
    M.pairwiseDisjoint_clusterSet (mem_univ k₁) (mem_univ k₂) hk)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (fun j hj ↦ show ⟪(M.expandClusterVec v).ofLp j, (y - z).ofLp j⟫ =
      v k * (y j - (∑ m ∈ M.clusterSet k, y m) / (M.clusterSet k).card) by
    simp [z, (M.mem_clusterSet k j).mp hj, mul_comm]), ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr
      (Finset.card_ne_zero.mpr (M.clusterSet_nonempty k))), sub_self, mul_zero]

@[simp] theorem hatProj_expandClusterVec (v : Fin τ → ℝ) :
    M.hatProj (M.expandClusterVec v) = M.expandClusterVec v :=
  Submodule.starProjection_eq_self_iff.mpr (M.expandClusterVec_mem_clusterSpan v)

@[simp] theorem residProj_expandClusterVec (v : Fin τ → ℝ) :
    M.residProj (M.expandClusterVec v) = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero (M.expandClusterVec_mem_clusterSpan v)

@[simp] theorem hatProj_add_residProj (y : Euc(n)) : M.hatProj y + M.residProj y = y :=
  M.clusterSpan.starProjection_add_starProjection_orthogonal y

/-- Pythagorean identity decomposing `‖y‖²` into `‖M.hatProj y‖² + ‖M.residProj y‖²`. -/
theorem norm_sq_eq_hatProj_add_residProj (y : Euc(n)) :
    ‖y‖ ^ 2 = ‖M.hatProj y‖ ^ 2 + ‖M.residProj y‖ ^ 2 := norm_sq_proj_add M.clusterSpan y

/-- Orthogonal residual projection is norm-nonexpansive. -/
theorem norm_residProj_le (y : Euc(n)) : ‖M.residProj y‖ ≤ ‖y‖ :=
  nonneg_le_nonneg_of_sq_le_sq (norm_nonneg y)
    (by linarith [M.norm_sq_eq_hatProj_add_residProj y, sq_nonneg ‖M.hatProj y‖])

end MembershipAssignment

end Papers.arxiv_2206_06421

end
