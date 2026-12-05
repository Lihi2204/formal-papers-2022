module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Powell, Jia Guo, Sai Tej Parachuri,
   John Burns, Boone Estes, Andrew Kurdila, "Kernel Methods for Regression in Continuous Time
   over Subsets and Manifolds", arXiv:2209.03804, https://arxiv.org/abs/2209.03804. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2209_03804.SpectralSpaces
public import Papers.arxiv_2209_03804.TrajectoryOperator

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Spectral Convergence Repairs: Cutoff Subspaces and Operator-Form `T`-PE

Formalization of two rigorous repairs for Section 3.4 (L414, L672–760) of Powell, Guo, Parachuri,
Burns, Estes, and Kurdila, *Kernel Methods for Regression in Continuous Time over Subsets and
Manifolds* (`arXiv:2209.03804`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_03804.spectralCutoffSubspace`,
  `Papers.arxiv_2209_03804.spectralSpaceNorm_bounds_spectralCutoffSubspace`,
  `Papers.arxiv_2209_03804.norm_sub_starProjection_spectralCutoffSubspace_le`,
  `Papers.arxiv_2209_03804.norm_galerkinRegressor_sub_target_spectralCutoff_le`:
  cutoff subspaces `V_δ`, norm equivalence, tail error, `H`/`A^s`-PE equivalence, Galerkin bound.
* `Papers.arxiv_2209_03804.HasOperatorPE`,
  `Papers.arxiv_2209_03804.norm_optRegressor_sub_le_of_hasOperatorPE`,
  `Papers.arxiv_2209_03804.norm_optRegressor_sub_le_of_hasOperatorPE_one`,
  `Papers.arxiv_2209_03804.tendsto_norm_optRegressor_sub_zero`,
  `Papers.arxiv_2209_03804.hasOperatorPE_of_periodic`:
  operator-form `T`-PE, `O(m^{-1/2})` rates on `A^{1/2}`/`A^1`, `H`-density, periodic witnesses.

## Source correspondence

* `continuousRegression.tex` Section 3.4 (L414, L672–760).

## Formalization Notes

* Addresses Erratum 3 (L414, L719, L738–754; see `SpectralSpaces.lean`,
  `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2209_03804

private lemma rpow_sq_two_mul {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, mul_comm]

private lemma rpow_two_mul_add_neg {x : ℝ} (hx : 0 < x) (r : ℝ) :
    x ^ (2 * r) * x ^ (-2 * r) = 1 := by
  rw [← Real.rpow_add hx, show 2 * r + -2 * r = 0 by ring, Real.rpow_zero]

/-! ### Part 1: Finite-Dimensional Spectral Cutoff Subspaces (Repair A) -/

section SpectralCutoff

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (b : HilbertBasis ι ℝ H) (ev : ι → ℝ)

/-- Index set `{i | δ ≤ ev i}` for finite-dimensional spectral cutoff subspaces. -/
def spectralCutoffSet (δ : ℝ) : Set ι := {i : ι | δ ≤ ev i}

/-- Unfolding equation for `spectralCutoffSet`. -/
theorem spectralCutoffSet_def (δ : ℝ) : spectralCutoffSet ev δ = {i : ι | δ ≤ ev i} := by rfl

/-- Membership characterization for `spectralCutoffSet`. -/
@[simp] theorem mem_spectralCutoffSet_iff (δ : ℝ) (i : ι) :
    i ∈ spectralCutoffSet ev δ ↔ δ ≤ ev i := by rfl

/-- When `ev → 0` along `Filter.cofinite` and `δ > 0`, `spectralCutoffSet ev δ` is finite. -/
theorem finite_spectralCutoffSet {ev : ι → ℝ} (hev_zero : Tendsto ev cofinite (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : (spectralCutoffSet ev δ).Finite := by
  refine (Filter.eventually_cofinite.mp ((Metric.tendsto_nhds.mp hev_zero) δ hδ)).subset
    fun i hi ↦ not_lt.mpr ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos (hδ.trans_le hi)]; exact hi

/-- Finite-dimensional spectral cutoff subspace `V_δ := span {b_i | δ ≤ ev i} ⊆ H`. -/
def spectralCutoffSubspace (δ : ℝ) : Submodule ℝ H :=
  Submodule.span ℝ (b '' spectralCutoffSet ev δ)

/-- Unfolding equation for `spectralCutoffSubspace`. -/
theorem spectralCutoffSubspace_def (δ : ℝ) :
    spectralCutoffSubspace b ev δ = Submodule.span ℝ (b '' spectralCutoffSet ev δ) := by rfl

/-- Any eigenvector `b i` with `δ ≤ ev i` belongs to `spectralCutoffSubspace b ev δ`. -/
theorem basis_mem_spectralCutoffSubspace {ev : ι → ℝ} {δ : ℝ} {i : ι} (hi : δ ≤ ev i) :
    b i ∈ spectralCutoffSubspace b ev δ := by
  rw [spectralCutoffSubspace_def]; exact Submodule.subset_span ⟨i, hi, rfl⟩

/-- For `δ > 0`, `spectralCutoffSubspace b ev δ` is finite-dimensional. -/
theorem finiteDimensional_spectralCutoffSubspace {ev : ι → ℝ}
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    FiniteDimensional ℝ (spectralCutoffSubspace b ev δ) := by
  rw [spectralCutoffSubspace_def]
  exact FiniteDimensional.span_of_finite ℝ ((finite_spectralCutoffSet hev_zero hδ).image b)

/-- For `δ > 0`, `spectralCutoffSubspace b ev δ` is a complete subspace of `H`. -/
theorem completeSpace_spectralCutoffSubspace {ev : ι → ℝ}
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    CompleteSpace (spectralCutoffSubspace b ev δ) := by
  have := finiteDimensional_spectralCutoffSubspace b hev_zero hδ; infer_instance

private lemma repr_sum_finset_basis [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) (i : ι) :
    b.repr (∑ j ∈ s, c j • b j) i = if i ∈ s then c i else 0 := by
  rw [b.repr_apply_apply, inner_sum]; simp only [inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

private lemma repr_eq_zero_of_mem_spectralCutoffSubspace {ev : ι → ℝ} {δ : ℝ} {h : H}
    (hh : h ∈ spectralCutoffSubspace b ev δ) {i : ι} (hi : ev i < δ) : b.repr h i = 0 := by
  rw [spectralCutoffSubspace_def] at hh
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
    (fun _ _ _ hx ↦ by simp [hx]) hh
  rintro _ ⟨j, hj, rfl⟩; rw [b.repr_apply_apply]
  exact b.orthonormal.2 fun hkj ↦ not_le_of_gt (hkj ▸ hi) hj

/-- Membership characterization: `h ∈ V_δ` iff `b.repr h i = 0` for all `i` with `ev i < δ`. -/
theorem mem_spectralCutoffSubspace_iff {ev : ι → ℝ}
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) (h : H) :
    h ∈ spectralCutoffSubspace b ev δ ↔ ∀ i : ι, ev i < δ → b.repr h i = 0 := by
  classical
  refine ⟨fun hh _ hi ↦ repr_eq_zero_of_mem_spectralCutoffSubspace b hh hi, fun hzero ↦ ?_⟩
  let S := (finite_spectralCutoffSet hev_zero hδ).toFinset
  have hsum : ∑ i ∈ S, b.repr h i • b i = h := b.repr.injective <| by
    ext j; rw [repr_sum_finset_basis]; split_ifs with hj
    exacts [rfl, (hzero j (by simpa [S] using hj)).symm]
  rw [← hsum]; exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (basis_mem_spectralCutoffSubspace b (by simpa [S] using hi))

/-- Every cutoff subspace `V_δ` is contained in every spectral space `A^s`. -/
theorem spectralCutoffSubspace_le_spectralSpaceSubmodule {ev : ι → ℝ}
    (hev_pos : ∀ i, 0 < ev i) (hev_zero : Tendsto ev cofinite (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    (s : ℝ) : spectralCutoffSubspace b ev δ ≤ spectralSpaceSubmodule b ev hev_pos s := by
  classical
  intro h hh; rw [mem_spectralSpaceSubmodule_iff, b.inSpectralSpace_iff]
  refine summable_of_ne_finset_zero (s := (finite_spectralCutoffSet hev_zero hδ).toFinset)
    fun i hi ↦ by simp [repr_eq_zero_of_mem_spectralCutoffSubspace b hh (by simpa using hi)]

/-- Monotonicity of spectral cutoff subspaces: smaller threshold yields a larger subspace. -/
theorem spectralCutoffSubspace_mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    spectralCutoffSubspace b ev δ₂ ≤ spectralCutoffSubspace b ev δ₁ := by
  rw [spectralCutoffSubspace_def, spectralCutoffSubspace_def]
  exact Submodule.span_mono (Set.image_mono fun _ hi ↦ hδ.trans hi)

/-- Upper norm equivalence on `V_δ`: `‖h‖_{A^s} ≤ δ^{-s} ‖h‖_H` for `s ≥ 0`, `h ∈ V_δ`. -/
theorem spectralSpaceNorm_le_mul_norm_of_mem_cutoff {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i)
    {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s) {h : H}
    (hh : h ∈ spectralCutoffSubspace b ev δ) : spectralSpaceNorm b ev s h ≤ δ ^ (-s) * ‖h‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.rpow_nonneg hδ.le _)
    (norm_nonneg h)) ?_
  rw [spectralSpaceNorm_sq b ev hev_pos s h, mul_pow, ← b.tsum_norm_sq_inner h, ← tsum_mul_left,
    rpow_sq_two_mul hδ.le, show 2 * -s = -2 * s by ring]
  have hle i : (ev i) ^ (-2 * s) * (b.repr h i) ^ 2 ≤ δ ^ (-2 * s) * ‖⟪b i, h⟫_ℝ‖ ^ 2 := by
    rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rcases le_or_gt δ (ev i) with hi | hi
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hδ hi (by linarith))
        (sq_nonneg _)
    · rw [repr_eq_zero_of_mem_spectralCutoffSubspace b hh hi]; simp
  exact (Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (Real.rpow_nonneg (hev_pos i).le _)
    (sq_nonneg _)) hle ((b.summable_norm_sq_inner h).mul_left _)).tsum_le_tsum hle
    ((b.summable_norm_sq_inner h).mul_left _)

/-- Lower norm comparison on `A^s`: when `0 < ev i ≤ M` (`0 < M`) and `s ≥ 0`, every `h ∈ A^s`
satisfies `M^{-s} ‖h‖_H ≤ ‖h‖_{A^s}`. -/
theorem mul_norm_le_spectralSpaceNorm {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i) {M : ℝ}
    (hM_pos : 0 < M) (hM : ∀ i, ev i ≤ M) {s : ℝ} (hs : 0 ≤ s) {h : H}
    (hh : h ∈ spectralSpaceSubmodule b ev hev_pos s) :
    M ^ (-s) * ‖h‖ ≤ spectralSpaceNorm b ev s h := by
  have hup := spectralSpaceNorm_le_of_le b ev hev_pos hM_pos hM hs hh
  rw [spectralSpaceNorm_zero_exp, sub_zero] at hup
  simpa only [← mul_assoc, ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero, one_mul] using
    mul_le_mul_of_nonneg_left hup (Real.rpow_pos_of_pos hM_pos (-s)).le

/-- Two-sided norm equivalence between `‖·‖_H` and `‖·‖_{A^s}` on `V_δ`:
`M^{-s} ‖h‖_H ≤ ‖h‖_{A^s} ≤ δ^{-s} ‖h‖_H`. -/
theorem spectralSpaceNorm_bounds_spectralCutoffSubspace {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i)
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {M δ : ℝ} (hM_pos : 0 < M) (hM : ∀ i, ev i ≤ M)
    (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s) {h : H} (hh : h ∈ spectralCutoffSubspace b ev δ) :
    M ^ (-s) * ‖h‖ ≤ spectralSpaceNorm b ev s h ∧
      spectralSpaceNorm b ev s h ≤ δ ^ (-s) * ‖h‖ :=
  ⟨mul_norm_le_spectralSpaceNorm b hev_pos hM_pos hM hs
      (spectralCutoffSubspace_le_spectralSpaceSubmodule b hev_pos hev_zero hδ s hh),
    spectralSpaceNorm_le_mul_norm_of_mem_cutoff b hev_pos hδ hs hh⟩

/-- Explicit Fourier-truncation formula for the orthogonal projection onto `V_δ`. -/
theorem starProjection_spectralCutoffSubspace_eq_sum {ev : ι → ℝ}
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    [CompleteSpace (spectralCutoffSubspace b ev δ)] (h : H) :
    (spectralCutoffSubspace b ev δ).starProjection h =
      ∑ i ∈ (finite_spectralCutoffSet hev_zero hδ).toFinset, b.repr h i • b i := by
  classical
  let S := (finite_spectralCutoffSet hev_zero hδ).toFinset
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ <| basis_mem_spectralCutoffSubspace b (by simpa [S] using hi)) ?_
  intro v hv; rw [spectralCutoffSubspace_def] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hv
  rintro _ ⟨j, hj, rfl⟩
  have hbj : ⟪∑ i ∈ S, b.repr h i • b i, b j⟫_ℝ = b.repr h j := by
    rw [real_inner_comm, ← b.repr_apply_apply, repr_sum_finset_basis,
      ite_eq_left_iff.mpr fun hnj ↦ False.elim (hnj ((Set.Finite.mem_toFinset _).mpr hj))]
  rw [inner_sub_left, hbj, real_inner_comm, ← b.repr_apply_apply, sub_self]

/-- Hilbert-basis coordinates of the orthogonal projection onto `V_δ`. -/
@[simp] theorem repr_starProjection_spectralCutoffSubspace {ev : ι → ℝ}
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    [CompleteSpace (spectralCutoffSubspace b ev δ)] (h : H) (i : ι) :
    b.repr ((spectralCutoffSubspace b ev δ).starProjection h) i =
      if δ ≤ ev i then b.repr h i else 0 := by
  classical
  simp only [starProjection_spectralCutoffSubspace_eq_sum b hev_zero hδ h, repr_sum_finset_basis,
    Set.Finite.mem_toFinset, mem_spectralCutoffSet_iff]

/-- Hilbert-basis coordinates of the spectral truncation tail `(I - Π_{V_δ}) h`. -/
theorem repr_sub_starProjection_spectralCutoffSubspace {ev : ι → ℝ}
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    [CompleteSpace (spectralCutoffSubspace b ev δ)] (h : H) (i : ι) :
    b.repr (h - (spectralCutoffSubspace b ev δ).starProjection h) i =
      if ev i < δ then b.repr h i else 0 := by
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_starProjection_spectralCutoffSubspace b hev_zero
    hδ h i]; by_cases hi : δ ≤ ev i <;> simp [hi, not_lt.mpr]

/-- Spectral tail approximation bound on `A^s`: `‖(I - Π_{V_δ}) h‖_H ≤ δ^s ‖h‖_{A^s}`. -/
theorem norm_sub_starProjection_spectralCutoffSubspace_le {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i)
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    [CompleteSpace (spectralCutoffSubspace b ev δ)] {s : ℝ} (hs : 0 ≤ s) {h : H}
    (hh : h ∈ spectralSpaceSubmodule b ev hev_pos s) :
    ‖h - (spectralCutoffSubspace b ev δ).starProjection h‖ ≤
      δ ^ s * spectralSpaceNorm b ev s h := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.rpow_nonneg hδ.le s)
    (spectralSpaceNorm_nonneg b ev s h)) ?_
  rw [← b.tsum_norm_sq_inner _, mul_pow, spectralSpaceNorm_sq b ev hev_pos s h, ← tsum_mul_left,
    rpow_sq_two_mul hδ.le]
  have hh_sum : Summable fun i ↦ (ev i) ^ (-2 * s) * (b.repr h i) ^ 2 := by
    simpa [mem_spectralSpaceSubmodule_iff, b.inSpectralSpace_iff] using hh
  refine (b.summable_norm_sq_inner _).tsum_le_tsum (fun i ↦ ?_) (hh_sum.mul_left _)
  rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs,
    repr_sub_starProjection_spectralCutoffSubspace b hev_zero hδ h i]
  split_ifs with hi
  · have hmul : 1 ≤ δ ^ (2 * s) * (ev i) ^ (-2 * s) := by
      rw [← rpow_two_mul_add_neg (hev_pos i) s]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hev_pos i).le hi.le (by positivity))
        (Real.rpow_nonneg (hev_pos i).le _)
    simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hmul (sq_nonneg (b.repr h i))
  · rw [zero_pow two_ne_zero]; exact mul_nonneg (Real.rpow_nonneg hδ.le _)
      (mul_nonneg (Real.rpow_nonneg (hev_pos i).le _) (sq_nonneg _))

end SpectralCutoff

/-! ### Part 1b: Galerkin Regression on Spectral Cutoff Subspaces -/

section SpectralCutoffGalerkin

variable {X ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]
variable (b : HilbertBasis ι ℝ H) (ev : ι → ℝ) {φ : ℝ → X} {ν : Measure ℝ}

omit [CompleteSpace H] in
private lemma cutoff_norm_sq_bounds {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i)
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {M δ s : ℝ} (hM_pos : 0 < M) (hM : ∀ i, ev i ≤ M)
    (hδ : 0 < δ) (hs : 0 ≤ s) {v : H} (hv : v ∈ spectralCutoffSubspace b ev δ) :
    (spectralSpaceNorm b ev s v) ^ 2 ≤ δ ^ (-2 * s) * ‖v‖ ^ 2 ∧
      M ^ (-2 * s) * ‖v‖ ^ 2 ≤ (spectralSpaceNorm b ev s v) ^ 2 ∧
      δ ^ (2 * s) * (spectralSpaceNorm b ev s v) ^ 2 ≤ ‖v‖ ^ 2 ∧
      ‖v‖ ^ 2 ≤ M ^ (2 * s) * (spectralSpaceNorm b ev s v) ^ 2 := by
  obtain ⟨hlow, hup⟩ :=
    spectralSpaceNorm_bounds_spectralCutoffSubspace b hev_pos hev_zero hM_pos hM hδ hs hv
  have hup_sq : (spectralSpaceNorm b ev s v) ^ 2 ≤ δ ^ (-2 * s) * ‖v‖ ^ 2 := by
    simpa [mul_pow, rpow_sq_two_mul hδ.le, show 2 * -s = -2 * s by ring] using
      pow_le_pow_left₀ (spectralSpaceNorm_nonneg ..) hup 2
  have hlow_sq : M ^ (-2 * s) * ‖v‖ ^ 2 ≤ (spectralSpaceNorm b ev s v) ^ 2 := by
    simpa [mul_pow, rpow_sq_two_mul hM_pos.le, show 2 * -s = -2 * s by ring] using
      pow_le_pow_left₀ (by positivity) hlow 2
  exact ⟨hup_sq, hlow_sq, by simpa only [← mul_assoc, rpow_two_mul_add_neg hδ, one_mul] using
      mul_le_mul_of_nonneg_left hup_sq (Real.rpow_nonneg hδ.le (2 * s)),
    by simpa only [← mul_assoc, rpow_two_mul_add_neg hM_pos, one_mul] using
      mul_le_mul_of_nonneg_left hlow_sq (Real.rpow_nonneg hM_pos.le (2 * s))⟩

/-- Equivalence of `H`-PE and `A^s`-PE on `V_δ` (forward): `H`-PE with `(γ₁, γ₂)` implies
`A^s`-PE with `(γ₁ δ^{2s}, γ₂ M^{2s})`. -/
theorem spectralNormPE_of_subspacePE_cutoff {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i)
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {M δ Δ γ₁ γ₂ s : ℝ} (hM_pos : 0 < M)
    (hM : ∀ i, ev i ≤ M) (hδ : 0 < δ) (hs : 0 ≤ s) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hPE : ∀ τ : ℝ, 0 ≤ τ → ∀ v ∈ spectralCutoffSubspace b ev δ, γ₁ * ‖v‖ ^ 2 ≤
      ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ ∧ ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ ≤ γ₂ * ‖v‖ ^ 2) :
    ∀ τ : ℝ, 0 ≤ τ → ∀ v ∈ spectralCutoffSubspace b ev δ,
      (γ₁ * δ ^ (2 * s)) * (spectralSpaceNorm b ev s v) ^ 2 ≤ ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ ∧
        ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ ≤ (γ₂ * M ^ (2 * s)) * (spectralSpaceNorm b ev s v) ^ 2 :=
  fun τ hτ v hv ↦ by
    obtain ⟨-, -, hδ_sq, hM_sq⟩ := cutoff_norm_sq_bounds b hev_pos hev_zero hM_pos hM hδ hs hv
    exact ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hδ_sq hγ₁).trans (hPE τ hτ v hv).1,
      (hPE τ hτ v hv).2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hM_sq hγ₂)⟩

/-- Equivalence of `H`-PE and `A^s`-PE on `V_δ` (converse): `A^s`-PE with `(α₁, α₂)` implies
`H`-PE with `(α₁ M^{-2s}, α₂ δ^{-2s})`. -/
theorem subspacePE_of_spectralNormPE_cutoff {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i)
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {M δ Δ α₁ α₂ s : ℝ} (hM_pos : 0 < M)
    (hM : ∀ i, ev i ≤ M) (hδ : 0 < δ) (hs : 0 ≤ s) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hPE : ∀ τ : ℝ, 0 ≤ τ → ∀ v ∈ spectralCutoffSubspace b ev δ,
      α₁ * (spectralSpaceNorm b ev s v) ^ 2 ≤ ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ ∧
        ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ ≤ α₂ * (spectralSpaceNorm b ev s v) ^ 2) :
    ∀ τ : ℝ, 0 ≤ τ → ∀ v ∈ spectralCutoffSubspace b ev δ,
      (α₁ * M ^ (-2 * s)) * ‖v‖ ^ 2 ≤ ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ ∧
        ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ ≤ (α₂ * δ ^ (-2 * s)) * ‖v‖ ^ 2 := fun τ hτ v hv ↦ by
  obtain ⟨hup_sq, hlow_sq, -, -⟩ := cutoff_norm_sq_bounds b hev_pos hev_zero hM_pos hM hδ hs hv
  exact ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hlow_sq hα₁).trans (hPE τ hτ v hv).1,
    (hPE τ hτ v hv).2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hup_sq hα₂)⟩

private lemma norm_galerkinRegressor_sub_starProjection_le_cutoff_aux [NullSingletonClass ν]
    {V : Submodule ℝ H} [CompleteSpace V] {Δ γ₁ γ kbar t : ℝ} (hΔ : 0 < Δ) (hγ₁ : 0 < γ₁)
    (hγ : 0 < γ) (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hν : ν (Set.Icc 0 t) ≠ ⊤) (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ))
      (Set.Icc 0 t) ν) {m : ℕ} (hm : (m : ℝ) * Δ ≤ t) (hPE : ∀ τ : ℝ, 0 ≤ τ → ∀ v ∈ V,
      γ₁ * ‖v‖ ^ 2 ≤ ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ) (G : H) :
    ‖(galerkinRegressor H φ ν γ t hInt hγ V G : H) - V.starProjection G‖ ≤
      (kbar ^ 2 * ν.real (Set.Icc 0 t) / (γ₁ * m + γ)) * ‖G - V.starProjection G‖ +
        (γ / (γ₁ * m + γ)) * ‖V.starProjection G‖ := by
  let gV : V := galerkinRegressor H φ ν γ t hInt hγ V G
  let pV : V := V.orthogonalProjectionOnto G; let eV : V := gV - pV
  have hpV : (pV : H) = V.starProjection G := Submodule.coe_orthogonalProjectionOnto_apply V G
  have hcoer : (γ₁ * m + γ) * ‖eV‖ ^ 2 ≤ ⟪projTrajRegOp H φ ν γ t V eV, eV⟫_ℝ := by
    rw [inner_projTrajRegOp, inner_trajRegOp, real_inner_self_eq_norm_sq,
      show ‖eV‖ = ‖(eV : H)‖ from rfl]
    have hblock : (m : ℝ) * γ₁ * ‖(eV : H)‖ ^ 2 ≤ ⟪trajOp H φ ν 0 (m * Δ) eV, eV⟫_ℝ := by
      rw [trajOp_zero_natMul_eq_sum H hΔ.le m (hInt.mono_set (Set.Icc_subset_Icc_right hm)),
        sum_apply, sum_inner, show (m : ℝ) * γ₁ * ‖(eV : H)‖ ^ 2 =
          ∑ _ ∈ Finset.range m, γ₁ * ‖(eV : H)‖ ^ 2 by simp [Finset.sum_const]; ring]
      exact Finset.sum_le_sum fun k _ ↦ by
        simpa only [add_mul, one_mul] using hPE _ (mul_nonneg (Nat.cast_nonneg k) hΔ.le) eV eV.2
    linarith [inner_trajOp_mono_right H hm hInt (eV : H)]
  have hrhs_le : ⟪projTrajRegOp H φ ν γ t V eV, eV⟫_ℝ ≤ (kbar ^ 2 * ν.real (Set.Icc 0 t) *
      ‖G - V.starProjection G‖ + γ * ‖V.starProjection G‖) * ‖eV‖ := by
    rw [inner_projTrajRegOp, show ⟪trajRegOp H φ ν γ t eV, (eV : H)⟫_ℝ =
        ⟪trajOp H φ ν 0 t (G - V.starProjection G) - γ • V.starProjection G, eV⟫_ℝ by
      nth_rw 1 [show (eV : H) = (gV : H) - (pV : H) by simp [eV]]
      rw [map_sub, inner_sub_left, galerkinRegressor_weak_eq H hInt hγ V G eV, inner_trajRegOp,
        ← hpV, map_sub, inner_sub_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      ring]
    refine (real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      <| add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
        (norm_trajOp_le H hk_bound hν) (norm_nonneg _)) (by rw [norm_smul,
          Real.norm_of_nonneg hγ.le])) (norm_nonneg _)
  nth_rw 1 [← hpV]; change ‖eV‖ ≤ _
  refine (eq_or_lt_of_le (norm_nonneg eV)).elim (fun h0 ↦ by rw [← h0]; positivity)
    fun he_pos ↦ ((le_div_iff₀' (by positivity : 0 < γ₁ * m + γ)).mpr (le_of_mul_le_mul_right
      ((by ring : (γ₁ * m + γ) * ‖eV‖ * ‖eV‖ = (γ₁ * m + γ) * ‖eV‖ ^ 2) ▸
        hcoer.trans hrhs_le) he_pos)).trans_eq (by ring)

/-- Galerkin-vs-projection error bound on `V_δ` for `G ∈ A^s`. -/
theorem norm_galerkinRegressor_sub_starProjection_spectralCutoff_le [NullSingletonClass ν]
    {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i) (hev_zero : Tendsto ev cofinite (𝓝 0)) {δ : ℝ}
    (hδ : 0 < δ) [CompleteSpace (spectralCutoffSubspace b ev δ)] {Δ γ₁ γ kbar t s : ℝ}
    (hΔ : 0 < Δ) (hγ₁ : 0 < γ₁) (hγ : 0 < γ) (hs : 0 ≤ s) (hk_bound : ∀ x : X,
      Real.sqrt (RKHS.kernel H x x 1) ≤ kbar) (hν : ν (Set.Icc 0 t) ≠ ⊤)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) {m : ℕ}
    (hm : (m : ℝ) * Δ ≤ t) (hPE : ∀ τ : ℝ, 0 ≤ τ → ∀ v ∈ spectralCutoffSubspace b ev δ,
      γ₁ * ‖v‖ ^ 2 ≤ ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ) {G : H}
    (hG : G ∈ spectralSpaceSubmodule b ev hev_pos s) :
    ‖(galerkinRegressor H φ ν γ t hInt hγ (spectralCutoffSubspace b ev δ) G : H) -
        (spectralCutoffSubspace b ev δ).starProjection G‖ ≤
      (kbar ^ 2 * ν.real (Set.Icc 0 t) / (γ₁ * m + γ)) * (δ ^ s * spectralSpaceNorm b ev s G) +
        (γ / (γ₁ * m + γ)) * ‖(spectralCutoffSubspace b ev δ).starProjection G‖ :=
  (norm_galerkinRegressor_sub_starProjection_le_cutoff_aux (H := H) (φ := φ) (ν := ν) hΔ hγ₁ hγ
    hk_bound hν hInt hm hPE G).trans (by
    have := norm_sub_starProjection_spectralCutoffSubspace_le b hev_pos hev_zero hδ hs hG; gcongr)

/-- **Main Repair A Convergence Theorem**: if `H`-PE holds on `V_δ` with constant `γ₁ > 0`,
then for `G ∈ A^s` (`s ≥ 0`) and `m * Δ ≤ t`, `‖g_{V_δ}(t) - G‖` is bounded by
`(kbar² ν([0, t]) / (γ₁ m + γ) + 1) δ^s ‖G‖_{A^s} + (γ / (γ₁ m + γ)) ‖Π_{V_δ} G‖`. -/
theorem norm_galerkinRegressor_sub_target_spectralCutoff_le [NullSingletonClass ν]
    {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i) (hev_zero : Tendsto ev cofinite (𝓝 0)) {δ : ℝ}
    (hδ : 0 < δ) [CompleteSpace (spectralCutoffSubspace b ev δ)] {Δ γ₁ γ kbar t s : ℝ}
    (hΔ : 0 < Δ) (hγ₁ : 0 < γ₁) (hγ : 0 < γ) (hs : 0 ≤ s) (hk_bound : ∀ x : X,
      Real.sqrt (RKHS.kernel H x x 1) ≤ kbar) (hν : ν (Set.Icc 0 t) ≠ ⊤)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) {m : ℕ}
    (hm : (m : ℝ) * Δ ≤ t) (hPE : ∀ τ : ℝ, 0 ≤ τ → ∀ v ∈ spectralCutoffSubspace b ev δ,
      γ₁ * ‖v‖ ^ 2 ≤ ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ) {G : H}
    (hG : G ∈ spectralSpaceSubmodule b ev hev_pos s) :
    ‖(galerkinRegressor H φ ν γ t hInt hγ (spectralCutoffSubspace b ev δ) G : H) - G‖ ≤
      (kbar ^ 2 * ν.real (Set.Icc 0 t) / (γ₁ * m + γ) + 1) * δ ^ s * spectralSpaceNorm b ev s G +
        (γ / (γ₁ * m + γ)) * ‖(spectralCutoffSubspace b ev δ).starProjection G‖ := by
  have h1 := norm_galerkinRegressor_sub_starProjection_spectralCutoff_le b hev_pos hev_zero hδ
    hΔ hγ₁ hγ hs hk_bound hν hInt hm hPE hG
  have h2 := norm_sub_starProjection_spectralCutoffSubspace_le b hev_pos hev_zero hδ hs hG
  rw [norm_sub_rev] at h2
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- **Repair A Corollary under `A^s`-PE on `V_δ`**: when `0 < ev i ≤ M` (`0 < M`) and `A^s`-PE
holds on `V_δ` with constant `α₁ > 0`, the cutoff estimate holds with `γ₁ = α₁ M^{-2s}`. -/
theorem norm_galerkinRegressor_sub_target_spectralCutoff_le_of_spectralNormPE
    [NullSingletonClass ν] {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i)
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {M δ : ℝ} (hM_pos : 0 < M) (hM : ∀ i, ev i ≤ M)
    (hδ : 0 < δ) [CompleteSpace (spectralCutoffSubspace b ev δ)] {Δ α₁ α₂ γ kbar t s : ℝ}
    (hΔ : 0 < Δ) (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hγ : 0 < γ) (hs : 0 ≤ s) (hk_bound : ∀ x : X,
      Real.sqrt (RKHS.kernel H x x 1) ≤ kbar) (hν : ν (Set.Icc 0 t) ≠ ⊤)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) {m : ℕ}
    (hm : (m : ℝ) * Δ ≤ t) (hPE : ∀ τ : ℝ, 0 ≤ τ → ∀ v ∈ spectralCutoffSubspace b ev δ,
      α₁ * (spectralSpaceNorm b ev s v) ^ 2 ≤ ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ ∧
        ⟪trajOp H φ ν τ (τ + Δ) v, v⟫_ℝ ≤ α₂ * (spectralSpaceNorm b ev s v) ^ 2) {G : H}
    (hG : G ∈ spectralSpaceSubmodule b ev hev_pos s) :
    ‖(galerkinRegressor H φ ν γ t hInt hγ (spectralCutoffSubspace b ev δ) G : H) - G‖ ≤
      (kbar ^ 2 * ν.real (Set.Icc 0 t) / (α₁ * M ^ (-2 * s) * m + γ) + 1) * δ ^ s *
          spectralSpaceNorm b ev s G + (γ / (α₁ * M ^ (-2 * s) * m + γ)) *
            ‖(spectralCutoffSubspace b ev δ).starProjection G‖ :=
  norm_galerkinRegressor_sub_target_spectralCutoff_le b hev_pos hev_zero hδ hΔ
    (mul_pos hα₁ (Real.rpow_pos_of_pos hM_pos _)) hγ hs hk_bound hν hInt hm
    (fun τ hτ v hv ↦ (subspacePE_of_spectralNormPE_cutoff b hev_pos hev_zero hM_pos hM hδ hs
      hα₁.le hα₂ hPE τ hτ v hv).1) hG

end SpectralCutoffGalerkin

/-! ### Part 2: Infinite-Dimensional Operator-Form `T`-PE Convergence (Repair B) -/

section OperatorPE

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Operator-form persistency of excitation (`T`-PE) on `H`: `T_φ(t, t + Δ)` is uniformly
comparable to `T` (`γ₁ ⟪T h, h⟫ ≤ ⟪T_φ(t, t + Δ) h, h⟫ ≤ γ₂ ⟪T h, h⟫` for all `t ≥ 0, h ∈ H`),
formalizing `T_φ(t, t + Δ) ≈ T` (Section 3.4, L721) on all of `H`. -/
def HasOperatorPE (φ : ℝ → X) (ν : Measure ℝ) (T : H →L[ℝ] H) (Δ γ₁ γ₂ : ℝ) : Prop :=
  0 < Δ ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ ∀ t : ℝ, 0 ≤ t → ∀ h : H,
    γ₁ * ⟪T h, h⟫_ℝ ≤ ⟪trajOp H φ ν t (t + Δ) h, h⟫_ℝ ∧
      ⟪trajOp H φ ν t (t + Δ) h, h⟫_ℝ ≤ γ₂ * ⟪T h, h⟫_ℝ

/-- Unfolding equation for `HasOperatorPE`. -/
theorem hasOperatorPE_def (φ : ℝ → X) (ν : Measure ℝ) (T : H →L[ℝ] H) (Δ γ₁ γ₂ : ℝ) :
    HasOperatorPE H φ ν T Δ γ₁ γ₂ = (0 < Δ ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ ∀ t : ℝ, 0 ≤ t → ∀ h : H,
      γ₁ * ⟪T h, h⟫_ℝ ≤ ⟪trajOp H φ ν t (t + Δ) h, h⟫_ℝ ∧
        ⟪trajOp H φ ν t (t + Δ) h, h⟫_ℝ ≤ γ₂ * ⟪T h, h⟫_ℝ) := by rfl

/-- Characterization of `HasOperatorPE`. -/
@[simp] theorem hasOperatorPE_iff (φ : ℝ → X) (ν : Measure ℝ) (T : H →L[ℝ] H) (Δ γ₁ γ₂ : ℝ) :
    HasOperatorPE H φ ν T Δ γ₁ γ₂ ↔ 0 < Δ ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ ∀ t : ℝ, 0 ≤ t → ∀ h : H,
      γ₁ * ⟪T h, h⟫_ℝ ≤ ⟪trajOp H φ ν t (t + Δ) h, h⟫_ℝ ∧
        ⟪trajOp H φ ν t (t + Δ) h, h⟫_ℝ ≤ γ₂ * ⟪T h, h⟫_ℝ := by rfl

variable {H}

/-- Block accumulation of operator-form `T`-PE: `m γ₁ ⟪T h, h⟫_H ≤ ⟪T_φ(0, t) h, h⟫_H`. -/
theorem inner_trajOp_ge_of_hasOperatorPE {φ : ℝ → X} {ν : Measure ℝ} [NullSingletonClass ν]
    {T : H →L[ℝ] H} {Δ γ₁ γ₂ t : ℝ} (hPE : HasOperatorPE H φ ν T Δ γ₁ γ₂) {m : ℕ}
    (hm : (m : ℝ) * Δ ≤ t) (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (h : H) : (m : ℝ) * γ₁ * ⟪T h, h⟫_ℝ ≤ ⟪trajOp H φ ν 0 t h, h⟫_ℝ := by
  refine le_trans ?_ (inner_trajOp_mono_right H hm hInt h)
  rw [trajOp_zero_natMul_eq_sum H hPE.1.le m (hInt.mono_set (Set.Icc_subset_Icc_right hm)),
    sum_apply, sum_inner, show (m : ℝ) * γ₁ * ⟪T h, h⟫_ℝ = ∑ _ ∈ Finset.range m, γ₁ * ⟪T h, h⟫_ℝ
      by simp [Finset.sum_const]; ring]
  exact Finset.sum_le_sum fun k _ ↦ by simpa only [add_mul, one_mul] using
    (hPE.2.2.2 _ (mul_nonneg (Nat.cast_nonneg k) hPE.1.le) h).1

/-- Block upper bound for operator-form `T`-PE at exact multiples `t = m * Δ`. -/
theorem inner_trajOp_le_of_hasOperatorPE {φ : ℝ → X} {ν : Measure ℝ} [NullSingletonClass ν]
    {T : H →L[ℝ] H} {Δ γ₁ γ₂ : ℝ} (hPE : HasOperatorPE H φ ν T Δ γ₁ γ₂) (m : ℕ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 (m * Δ)) ν) (h : H) :
    ⟪trajOp H φ ν 0 (m * Δ) h, h⟫_ℝ ≤ (m : ℝ) * γ₂ * ⟪T h, h⟫_ℝ := by
  rw [trajOp_zero_natMul_eq_sum H hPE.1.le m hInt, sum_apply, sum_inner,
    show (m : ℝ) * γ₂ * ⟪T h, h⟫_ℝ = ∑ _ ∈ Finset.range m, γ₂ * ⟪T h, h⟫_ℝ by
      simp [Finset.sum_const]; ring]
  exact Finset.sum_le_sum fun k _ ↦ by simpa only [add_mul, one_mul] using
    (hPE.2.2.2 _ (mul_nonneg (Nat.cast_nonneg k) hPE.1.le) h).2

omit [CompleteSpace H] in
/-- Eigenvalues of a bounded operator on an orthonormal basis are bounded above by `‖T‖`. -/
theorem eigenvalues_le_opNorm_of_eigenvectors {ι : Type*} (T : H →L[ℝ] H)
    (b : HilbertBasis ι ℝ H) (ev : ι → ℝ) (hT : ∀ i, T (b i) = ev i • b i) (i : ι) :
    ev i ≤ ‖T‖ := by
  have hle := T.le_opNorm (b i); rw [hT i, norm_smul, b.orthonormal.1 i, mul_one, mul_one,
    Real.norm_eq_abs] at hle; exact (le_abs_self _).trans hle

/-- Spectral energy identity `⟪T h, h⟫_H = ‖T^{1/2} h‖_H^2`. -/
theorem inner_eq_norm_sq_spectralOpPow_half {ι : Type*} (T : H →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M)
    (hT : ∀ i, T (b i) = ev i • b i) (h : H) :
    ⟪T h, h⟫_ℝ = ‖spectralOpPow b ev hev_pos hev_bdd (by norm_num : (0 : ℝ) ≤ 1 / 2) h‖ ^ 2 := by
  let Thalf := spectralOpPow b ev hev_pos hev_bdd (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hcomp : Thalf (Thalf h) = T h := by
    rw [← spectralOpPow_one_eq_of_eigenvectors b ev hev_pos hev_bdd T hT]
    apply b.repr.injective; ext i
    simp only [Thalf, repr_spectralOpPow, Real.rpow_one, ← mul_assoc, ← Real.rpow_add (hev_pos i),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
  have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_spectralOpPow b ev hev_pos hev_bdd (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rw [← hcomp, show ⟪Thalf (Thalf h), h⟫_ℝ = ⟪Thalf h, Thalf h⟫_ℝ from hsymm _ _,
    real_inner_self_eq_norm_sq]

/-- Error residual identity `(T_φ(0, t) + γ I) (g_hat - G) = -γ G`. -/
theorem trajRegOp_optRegressor_sub {φ : ℝ → X} {ν : Measure ℝ} {γ t : ℝ}
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ) (G : H) :
    trajRegOp H φ ν γ t (optRegressor H φ ν γ t hInt hγ G - G) = -(γ • G) := by
  rw [map_sub, trajRegOp_optRegressor, trajRegOp_apply, sub_add_eq_sub_sub, sub_self, zero_sub]

private lemma operatorPE_energy_ineq {ι : Type*} {φ : ℝ → X} {ν : Measure ℝ}
    [NullSingletonClass ν] {T : H →L[ℝ] H} {Δ γ₁ γ₂ γ t : ℝ} (hPE : HasOperatorPE H φ ν T Δ γ₁ γ₂)
    (b : HilbertBasis ι ℝ H) {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M)
    (hT : ∀ i, T (b i) = ev i • b i) (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ))
      (Set.Icc 0 t) ν) (hγ : 0 < γ) {m : ℕ} (hm : (m : ℝ) * Δ ≤ t) {G : H}
    (hG : G ∈ spectralSpaceSubmodule b ev hev_pos (1 / 2)) :
    let Thalf := spectralOpPow b ev hev_pos hev_bdd (by norm_num : (0 : ℝ) ≤ 1 / 2)
    let e := optRegressor H φ ν γ t hInt hγ G - G
    (m : ℝ) * γ₁ * ‖Thalf e‖ ^ 2 + γ * ‖e‖ ^ 2 ≤
      γ * spectralSpaceNorm b ev (1 / 2) G * ‖Thalf e‖ := by
  intro Thalf e
  have hpe_e := inner_trajOp_ge_of_hasOperatorPE hPE hm hInt e
  rw [inner_eq_norm_sq_spectralOpPow_half T b hev_pos hev_bdd hT e] at hpe_e
  have hreg_eq : ⟪trajOp H φ ν 0 t e, e⟫_ℝ + γ * ‖e‖ ^ 2 = -γ * ⟪G, e⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_trajRegOp, trajRegOp_optRegressor_sub,
      inner_neg_left, inner_smul_left, RCLike.conj_to_real]; ring
  let u := spectralInvApply b ev hev_pos (1 / 2) G hG
  have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_spectralOpPow b ev hev_pos hev_bdd (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hinner_le : -γ * ⟪G, e⟫_ℝ ≤ γ * spectralSpaceNorm b ev (1 / 2) G * ‖Thalf e‖ := by
    nth_rw 1 [← spectralOpPow_spectralInvApply b ev hev_pos hev_bdd (by norm_num) hG]
    rw [show ⟪Thalf u, e⟫_ℝ = ⟪u, Thalf e⟫_ℝ from hsymm u e,
      ← norm_spectralInvApply b ev hev_pos (1 / 2) hG, mul_assoc]
    refine (le_abs_self _).trans <| by
      rw [abs_mul, abs_neg, abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hγ.le
  linarith

/-- Faster `O(m⁻¹)` rate in the `T^{1/2}`-energy norm under `HasOperatorPE` for `G ∈ A^{1/2}`:
`‖T^{1/2} (g_hat(t) - G)‖_H ≤ (γ / (m γ₁)) ‖G‖_{A^{1/2}}`. -/
theorem norm_spectralOpPow_half_optRegressor_sub_le {ι : Type*} {φ : ℝ → X} {ν : Measure ℝ}
    [NullSingletonClass ν] {T : H →L[ℝ] H} {Δ γ₁ γ₂ γ t : ℝ} (hPE : HasOperatorPE H φ ν T Δ γ₁ γ₂)
    (b : HilbertBasis ι ℝ H) {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M)
    (hT : ∀ i, T (b i) = ev i • b i) (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ))
      (Set.Icc 0 t) ν) (hγ : 0 < γ) {m : ℕ} (hm_pos : 1 ≤ m) (hm : (m : ℝ) * Δ ≤ t) {G : H}
    (hG : G ∈ spectralSpaceSubmodule b ev hev_pos (1 / 2)) :
    ‖spectralOpPow b ev hev_pos hev_bdd (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (optRegressor H φ ν γ t hInt hγ G - G)‖ ≤
      (γ / ((m : ℝ) * γ₁)) * spectralSpaceNorm b ev (1 / 2) G := by
  set Thalf := spectralOpPow b ev hev_pos hev_bdd (by norm_num : (0 : ℝ) ≤ 1 / 2)
  set e := optRegressor H φ ν γ t hInt hγ G - G
  have henergy := operatorPE_energy_ineq hPE b hev_pos hev_bdd hT hInt hγ hm hG
  have hmγ₁ : 0 < (m : ℝ) * γ₁ := mul_pos (Nat.cast_pos.mpr hm_pos) hPE.2.1
  refine (eq_or_lt_of_le (norm_nonneg (Thalf e))).elim (fun h0 ↦ h0 ▸ mul_nonneg
    (div_nonneg hγ.le hmγ₁.le) (spectralSpaceNorm_nonneg ..)) fun hpos ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hmγ₁]
  exact le_of_mul_le_mul_right (by linarith [mul_nonneg hγ.le (sq_nonneg ‖e‖), sq ‖Thalf e‖]) hpos

/-- **Main Repair B Theorem (`O(m⁻¹/²)` convergence rate for `G ∈ A^{1/2}`)**:
`‖optRegressor(t, G) - G‖_H ≤ √(γ / (m γ₁)) ‖G‖_{A^{1/2}}`. -/
theorem norm_optRegressor_sub_le_of_hasOperatorPE {ι : Type*} {φ : ℝ → X} {ν : Measure ℝ}
    [NullSingletonClass ν] {T : H →L[ℝ] H} {Δ γ₁ γ₂ γ t : ℝ} (hPE : HasOperatorPE H φ ν T Δ γ₁ γ₂)
    (b : HilbertBasis ι ℝ H) {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i)
    (hT : ∀ i, T (b i) = ev i • b i) (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ))
      (Set.Icc 0 t) ν) (hγ : 0 < γ) {m : ℕ} (hm_pos : 1 ≤ m) (hm : (m : ℝ) * Δ ≤ t) {G : H}
    (hG : G ∈ spectralSpaceSubmodule b ev hev_pos (1 / 2)) :
    ‖optRegressor H φ ν γ t hInt hγ G - G‖ ≤
      Real.sqrt (γ / ((m : ℝ) * γ₁)) * spectralSpaceNorm b ev (1 / 2) G := by
  let hev_bdd : ∃ M, ∀ i, ev i ≤ M := ⟨‖T‖, eigenvalues_le_opNorm_of_eigenvectors T b ev hT⟩
  set Thalf := spectralOpPow b ev hev_pos hev_bdd (by norm_num : (0 : ℝ) ≤ 1 / 2)
  set e := optRegressor H φ ν γ t hInt hγ G - G
  have h1 : γ * ‖e‖ ^ 2 ≤ γ * spectralSpaceNorm b ev (1 / 2) G * ‖Thalf e‖ := by
    linarith [operatorPE_energy_ineq hPE b hev_pos hev_bdd hT hInt hγ hm hG,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hPE.2.1.le) (sq_nonneg ‖Thalf e‖)]
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (spectralSpaceNorm_nonneg ..)) ?_
  rw [mul_pow, Real.sq_sqrt (div_nonneg hγ.le (mul_nonneg (Nat.cast_nonneg m) hPE.2.1.le))]
  exact le_of_mul_le_mul_left (h1.trans ((mul_le_mul_of_nonneg_left
    (norm_spectralOpPow_half_optRegressor_sub_le hPE b hev_pos hev_bdd hT hInt hγ hm_pos hm hG)
    (mul_nonneg hγ.le (spectralSpaceNorm_nonneg ..))).trans_eq (by ring))) hγ

/-- **Repair B Corollary for `G ∈ A^1`** (matching Section 3.4, L751): when `0 < ev i ≤ M`
(`0 < M`) and `G ∈ A^1`, `‖optRegressor(t, G) - G‖_H ≤ √(γ M / (m γ₁)) ‖G‖_{A^1}`. -/
theorem norm_optRegressor_sub_le_of_hasOperatorPE_one {ι : Type*} {φ : ℝ → X} {ν : Measure ℝ}
    [NullSingletonClass ν] {T : H →L[ℝ] H} {Δ γ₁ γ₂ γ t M : ℝ}
    (hPE : HasOperatorPE H φ ν T Δ γ₁ γ₂) (b : HilbertBasis ι ℝ H) {ev : ι → ℝ}
    (hev_pos : ∀ i, 0 < ev i) (hM_pos : 0 < M) (hM : ∀ i, ev i ≤ M)
    (hT : ∀ i, T (b i) = ev i • b i) (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ))
      (Set.Icc 0 t) ν) (hγ : 0 < γ) {m : ℕ} (hm_pos : 1 ≤ m) (hm : (m : ℝ) * Δ ≤ t)
    {G : H} (hG : G ∈ spectralSpaceSubmodule b ev hev_pos 1) :
    ‖optRegressor H φ ν γ t hInt hγ G - G‖ ≤
      Real.sqrt (γ * M / ((m : ℝ) * γ₁)) * spectralSpaceNorm b ev 1 G := by
  have hle := spectralSpaceNorm_le_of_le b ev hev_pos hM_pos hM (by norm_num : (1 / 2 : ℝ) ≤ 1) hG
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hle
  refine (norm_optRegressor_sub_le_of_hasOperatorPE hPE b hev_pos hT hInt hγ hm_pos hm
    (spectralSpaceSubmodule_antitone b ev hev_pos hM (by norm_num) hG)).trans
    ((mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hγ.le (mul_nonneg (Nat.cast_nonneg m)
    hPE.2.1.le)), div_mul_eq_mul_div]

/-- Additivity of `optRegressor` in the target `G`. -/
theorem optRegressor_add {φ : ℝ → X} {ν : Measure ℝ} {γ t : ℝ}
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ) (G₁ G₂ : H) :
    optRegressor H φ ν γ t hInt hγ (G₁ + G₂) = optRegressor H φ ν γ t hInt hγ G₁ +
      optRegressor H φ ν γ t hInt hγ G₂ := by simp only [optRegressor_def, map_add]

/-- Linearity of `optRegressor` under subtraction of targets. -/
theorem optRegressor_sub {φ : ℝ → X} {ν : Measure ℝ} {γ t : ℝ}
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ) (G₁ G₂ : H) :
    optRegressor H φ ν γ t hInt hγ (G₁ - G₂) = optRegressor H φ ν γ t hInt hγ G₁ -
      optRegressor H φ ν γ t hInt hγ G₂ := by simp only [optRegressor_def, map_sub]

/-- Scalar homogeneity of `optRegressor` in the target `G`. -/
theorem optRegressor_smul {φ : ℝ → X} {ν : Measure ℝ} {γ t : ℝ}
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ)
    (c : ℝ) (G : H) : optRegressor H φ ν γ t hInt hγ (c • G) =
      c • optRegressor H φ ν γ t hInt hγ G := by simp only [optRegressor_def, map_smul]

/-- Unconditional non-expansiveness: `‖optRegressor(t, f) - f‖_H ≤ ‖f‖_H` for every `f ∈ H`. -/
theorem norm_optRegressor_sub_le {φ : ℝ → X} {ν : Measure ℝ} {γ t : ℝ}
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ) (f : H) :
    ‖optRegressor H φ ν γ t hInt hγ f - f‖ ≤ ‖f‖ := by
  set e := optRegressor H φ ν γ t hInt hγ f - f
  have heq : ⟪trajOp H φ ν 0 t e, e⟫_ℝ + γ * ‖e‖ ^ 2 = -γ * ⟪f, e⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_trajRegOp, trajRegOp_optRegressor_sub,
      inner_neg_left, inner_smul_left, RCLike.conj_to_real]; ring
  have hle : γ * ‖e‖ ^ 2 ≤ γ * (‖f‖ * ‖e‖) := by
    refine le_trans (by linarith [inner_trajOp_self_nonneg H hInt e])
      ((le_abs_self (-γ * ⟪f, e⟫_ℝ)).trans ?_)
    rw [abs_mul, abs_neg, abs_of_pos hγ]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hγ.le
  refine (eq_or_lt_of_le (norm_nonneg e)).elim (fun h0 ↦ h0 ▸ norm_nonneg f) fun hpos_e ↦
    le_of_mul_le_mul_right (by linarith [le_of_mul_le_mul_left hle hγ, sq ‖e‖]) hpos_e

/-- Lipschitz stability of the offline regression error in the target `G`. -/
theorem norm_optRegressor_sub_sub_le {φ : ℝ → X} {ν : Measure ℝ} {γ t : ℝ}
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ) (G G₀ : H) :
    ‖(optRegressor H φ ν γ t hInt hγ G - G) - (optRegressor H φ ν γ t hInt hγ G₀ - G₀)‖ ≤
      ‖G - G₀‖ := by
  simpa only [optRegressor_sub, sub_sub_sub_comm] using norm_optRegressor_sub_le hInt hγ (G - G₀)

/-- **Full-Space Density Convergence (`Tendsto` for ALL `G : H`)**:
under `HasOperatorPE`, when `T` has an eigenbasis `(b, ev)` (`0 < ev i`), `ν` is atomless, and
`γ > 0`, `Tendsto (fun t ↦ ‖optRegressor H φ ν γ t (hInt t) hγ G - G‖) atTop (𝓝 0)` for every
`G ∈ H`. -/
theorem tendsto_norm_optRegressor_sub_zero {ι : Type*} {φ : ℝ → X} {ν : Measure ℝ}
    [NullSingletonClass ν] {T : H →L[ℝ] H} {Δ γ₁ γ₂ γ : ℝ} (hPE : HasOperatorPE H φ ν T Δ γ₁ γ₂)
    (b : HilbertBasis ι ℝ H) {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i)
    (hT : ∀ i, T (b i) = ev i • b i)
    (hInt : ∀ t : ℝ, IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (G : H) :
    Tendsto (fun t : ℝ ↦ ‖optRegressor H φ ν γ t (hInt t) hγ G - G‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨G₀, hG₀_mem, hG₀_dist⟩ := Metric.mem_closure_iff.mp
    (topologicalClosure_spectralSpaceSubmodule_eq_top b ev hev_pos (1 / 2) ▸ Submodule.mem_top)
    (ε / 2) (half_pos hε)
  set A := Real.sqrt (γ / γ₁) * spectralSpaceNorm b ev (1 / 2) G₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * A / ε) ^ 2)
  let M : ℕ := max N 1; have hM_pos : 1 ≤ M := le_max_right N 1
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hM_rate : Real.sqrt (γ / ((M : ℝ) * γ₁)) * spectralSpaceNorm b ev (1 / 2) G₀ < ε / 2 := by
    have hlt := (div_lt_iff₀ hε).mp (Real.lt_sqrt_of_sq_lt (hN.trans_le
      (Nat.cast_le.mpr (le_max_left N 1))))
    rw [show γ / ((M : ℝ) * γ₁) = (γ / γ₁) / M by ring, Real.sqrt_div (div_nonneg hγ.le
      hPE.2.1.le), div_mul_eq_mul_div, div_lt_iff₀ (Real.sqrt_pos.mpr hM_pos_r)]
    change A < ε / 2 * Real.sqrt M; linarith
  refine ⟨(M : ℝ) * Δ, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith [dist_eq_norm G G₀ ▸ hG₀_dist,
    norm_optRegressor_sub_le_of_hasOperatorPE hPE b hev_pos hT (hInt t) hγ hM_pos ht hG₀_mem,
    norm_optRegressor_sub_sub_le (hInt t) hγ G G₀, norm_le_norm_sub_add
      (optRegressor H φ ν γ t (hInt t) hγ G - G) (optRegressor H φ ν γ t (hInt t) hγ G₀ - G₀)]

/-- Translation invariance of `trajOp` under Lebesgue measure for a `Δ`-periodic trajectory. -/
theorem trajOp_add_eq_of_periodic {φ : ℝ → X} {Δ : ℝ} (hφ : Function.Periodic φ Δ)
    (hΔ : 0 ≤ Δ) (t : ℝ) : trajOp H φ volume t (t + Δ) = trajOp H φ volume 0 Δ := by
  rw [trajOp_def, trajOp_def, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hΔ),
    ← intervalIntegral.integral_of_le hΔ]; nth_rw 2 [← zero_add Δ]
  exact (hφ.comp (evalRankOne H)).intervalIntegral_add_eq t 0

/-- **Consistency witness**: constant-window trajectory operators satisfy `HasOperatorPE` with
constants `(1, 1)`. -/
theorem hasOperatorPE_of_trajOp_eq {φ : ℝ → X} {ν : Measure ℝ} {T : H →L[ℝ] H} {Δ : ℝ}
    (hΔ : 0 < Δ) (hEq : ∀ t : ℝ, 0 ≤ t → trajOp H φ ν t (t + Δ) = T) :
    HasOperatorPE H φ ν T Δ 1 1 :=
  ⟨hΔ, zero_lt_one, le_rfl, fun t ht h ↦ by rw [hEq t ht, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩

/-- **Periodic consistency witness**: any `Δ`-periodic trajectory (`Δ > 0`) under Lebesgue
measure unconditionally satisfies `HasOperatorPE H φ volume (trajOp H φ volume 0 Δ) Δ 1 1`. -/
theorem hasOperatorPE_of_periodic {φ : ℝ → X} {Δ : ℝ} (hΔ : 0 < Δ) (hφ : Function.Periodic φ Δ) :
    HasOperatorPE H φ volume (trajOp H φ volume 0 Δ) Δ 1 1 :=
  hasOperatorPE_of_trajOp_eq hΔ fun t _ ↦ trajOp_add_eq_of_periodic hφ hΔ.le t

end OperatorPE

end Papers.arxiv_2209_03804
