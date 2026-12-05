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

public import PaperLib.Analysis.InnerProductSpace.SpectralScale
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Spectral Approximation Spaces, Fractional Powers, and Infinite-Dimensional Obstructions

Formalization of Section 3.4 (spectral decomposition of compact positive injective self-adjoint
operators, fractional powers `T^s`, spectral approximation spaces `A^s`, and Theorem 2
`th:spectralspaces`) together with the infinite-dimensional structural impossibility theorems
documenting Erratum 3 (Section 3.1 L414 and Section 3.4 L719, L741–742) of Powell, Guo,
Parachuri, Burns, Estes, and Kurdila, *Kernel Methods for Regression in Continuous Time over
Subsets and Manifolds* (`arXiv:2209.03804`).

## Main declarations

* `Papers.arxiv_2209_03804.tendsto_eigenvalues_cofinite_zero`,
  `Papers.arxiv_2209_03804.exists_hilbertBasis_pos_eigenvalues`,
  `Papers.arxiv_2209_03804.infinite_of_not_finiteDimensional`:
  spectral decomposition of compact positive injective self-adjoint operators with positive
  eigenvalues tending to `0` along `Filter.cofinite`, and infinite basis cardinality in
  infinite-dimensional Hilbert spaces.
* `Papers.arxiv_2209_03804.bounded_rpow_of_nonneg`,
  `Papers.arxiv_2209_03804.spectralOpPow`,
  `Papers.arxiv_2209_03804.hasSum_spectralOpPow`,
  `Papers.arxiv_2209_03804.spectralOpPow_zero`,
  `Papers.arxiv_2209_03804.spectralOpPow_one_eq_of_eigenvectors`,
  `Papers.arxiv_2209_03804.isSelfAdjoint_spectralOpPow`,
  `Papers.arxiv_2209_03804.isPositive_spectralOpPow`,
  `Papers.arxiv_2209_03804.spectralOpPow_comp_spectralOpPow`:
  bounded fractional powers `T^s` for `s ≥ 0`.
* `Papers.arxiv_2209_03804.spectralSpaceSubmodule`,
  `Papers.arxiv_2209_03804.spectralSpaceNorm`,
  `Papers.arxiv_2209_03804.spectralSpaceSubmodule_zero`,
  `Papers.arxiv_2209_03804.spectralSpaceNorm_zero_exp`,
  `Papers.arxiv_2209_03804.spectralSpaceSubmodule_antitone`,
  `Papers.arxiv_2209_03804.spectralSpaceNorm_le_of_le`:
  the spectral approximation subspaces `A^s`, their norms, and scale nesting.
* `Papers.arxiv_2209_03804.spectralInvApply`,
  `Papers.arxiv_2209_03804.spectralSpaceNorm_sq_eq_inner_spectralInvApply`,
  `Papers.arxiv_2209_03804.mem_spectralSpaceSubmodule_iff_mem_range_spectralOpPow`,
  `Papers.arxiv_2209_03804.SpectralSpace`,
  `Papers.arxiv_2209_03804.spectralOpPowIsometryEquiv`,
  `Papers.arxiv_2209_03804.spectralOpIsometryEquiv`:
  unbounded inverse `T^{-s}`, complete Hilbert space structure on `A^s`, and Theorem 2
  (`T^s : H ≃ₗᵢ[ℝ] A^s`, in particular `T : H ≃ₗᵢ[ℝ] A^1`).
* `Papers.arxiv_2209_03804.topologicalClosure_spectralSpaceSubmodule_eq_top`,
  `Papers.arxiv_2209_03804.exists_notMem_spectralSpaceSubmodule`,
  `Papers.arxiv_2209_03804.not_isClosed_spectralSpaceSubmodule`,
  `Papers.arxiv_2209_03804.not_spectral_pe_of_bounded`,
  `Papers.arxiv_2209_03804.exists_norm_lt_spectralSpaceNorm`:
  infinite-dimensional density, strict properness, non-closedness, impossibility of a bounded-
  operator `A^s`-PE lower bound, and failure of `‖h‖_{A^s} ≤ ‖h‖_H`.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2209_03804

/-! ### Part 1: Spectral Decomposition of Compact Positive Injective Operators -/

section SpectralDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The eigenvalues of a compact operator on an orthonormal basis converge to `0` along
`Filter.cofinite`: for every `ε > 0`, only finitely many indices satisfy `ε ≤ |ev i|`. -/
theorem tendsto_eigenvalues_cofinite_zero {ι : Type*} (T : H →L[ℝ] H) (hcomp : IsCompactOperator T)
    (b : HilbertBasis ι ℝ H) (ev : ι → ℝ) (hb : ∀ i, T (b i) = ev i • b i) :
    Tendsto ev cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  have htb : TotallyBounded (T '' Metric.closedBall 0 1) :=
    ((hcomp.isCompact_closure_image_closedBall 1).totallyBounded).subset subset_closure
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (half_pos hε)
  let S : Set ι := {i | ¬dist (ev i) 0 < ε}
  suffices hfin : S.Finite from hfin
  have hmem : ∀ i ∈ S, ∃ y ∈ t, T (b i) ∈ Metric.ball y (ε / 2) := fun i _ ↦ by
    have hbi : T (b i) ∈ T '' Metric.closedBall 0 1 :=
      ⟨b i, by simp [Metric.mem_closedBall, b.orthonormal.1 i], rfl⟩
    have hcov := ht_cov hbi
    simpa only [Set.mem_iUnion, exists_prop] using hcov
  choose f hft hfb using hmem
  have hinj : Set.InjOn (fun i : S ↦ (⟨f i.1 i.2, hft i.1 i.2⟩ : t)) Set.univ := by
    intro i _ j _ hij
    have hfeq : f i.1 i.2 = f j.1 j.2 := congrArg Subtype.val hij
    by_contra hne
    have hne_val : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
    have hdist_lt : dist (T (b i.1)) (T (b j.1)) < ε := by
      have hi := Metric.mem_ball.mp (hfb i.1 i.2)
      have hj := Metric.mem_ball.mp (hfb j.1 j.2)
      rw [hfeq] at hi
      linarith [dist_triangle_right (T (b i.1)) (T (b j.1)) (f j.1 j.2)]
    have horth : ⟪b i.1, b j.1⟫_ℝ = 0 := b.orthonormal.2 hne_val
    have hnorm_sq : ‖T (b i.1) - T (b j.1)‖ ^ 2 = (ev i.1) ^ 2 + (ev j.1) ^ 2 := by
      rw [hb i.1, hb j.1, norm_sub_sq_real, norm_smul, norm_smul, b.orthonormal.1 i.1,
        b.orthonormal.1 j.1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        inner_smul_left, inner_smul_right, horth]
      ring
    have hi_ge : ε ≤ |ev i.1| := by
      have hi' : ¬|ev i.1| < ε := by
        simpa [S, Real.dist_eq, sub_zero] using i.2
      exact le_of_not_gt hi'
    have hge : ε ^ 2 ≤ ‖T (b i.1) - T (b j.1)‖ ^ 2 := by
      rw [hnorm_sq]
      have : ε ^ 2 ≤ (ev i.1) ^ 2 := by
        rw [← sq_abs (ev i.1)]
        exact pow_le_pow_left₀ hε.le hi_ge 2
      nlinarith [sq_nonneg (ev j.1)]
    have hlt_sq : ‖T (b i.1) - T (b j.1)‖ ^ 2 < ε ^ 2 := by
      rw [← dist_eq_norm]
      exact pow_lt_pow_left₀ hdist_lt dist_nonneg two_ne_zero
    linarith
  have : Finite t := ht_fin.to_subtype
  have : Finite S := Finite.of_injective (fun i : S ↦ (⟨f i.1 i.2, hft i.1 i.2⟩ : t))
    (fun i j hij ↦ hinj (Set.mem_univ i) (Set.mem_univ j) hij)
  exact Set.toFinite S

/-- Spectral decomposition of a compact, positive, injective self-adjoint operator on a real
Hilbert space: there is an orthonormal eigenbasis whose eigenvalues are strictly positive,
bounded above by `‖T‖`, satisfy the strongly convergent spectral expansion
`T h = ∑' i, ev i • b.repr h i • b i`, and converge to `0` along `Filter.cofinite`. -/
theorem exists_hilbertBasis_pos_eigenvalues [CompleteSpace H] (T : H →L[ℝ] H)
    (hcomp : IsCompactOperator T) (hpos : T.IsPositive)
    (hker : LinearMap.ker (T : H →ₗ[ℝ] H) = ⊥) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (ev : s → ℝ),
      (∀ i : s, 0 < ev i) ∧
      (∀ i : s, ev i ≤ ‖T‖) ∧
      (∀ i : s, T (b i) = ev i • b i) ∧
      (∀ h : H, HasSum (fun i : s ↦ ev i • b.repr h i • b i) (T h)) ∧
      Tendsto ev cofinite (𝓝 0) := by
  obtain ⟨s, b, ev, hb_coe, hev_ne, heig⟩ :=
    T.exists_hilbertBasis_forall_hasEigenvector_ne_zero hcomp hpos.isSymmetric hker
  have hTeig : ∀ i : s, T (b i) = ev i • b i := fun i ↦ by
    have h1 := (heig i).apply_eq_smul
    simpa only [hb_coe, ContinuousLinearMap.coe_coe] using h1
  have hev_pos : ∀ i : s, 0 < ev i := fun i ↦ by
    have hnn : 0 ≤ ev i := by
      have hinner : 0 ≤ ⟪T (b i), b i⟫_ℝ := hpos.inner_nonneg_left (b i)
      rw [hTeig i, inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at hinner
      simpa using hinner
    exact lt_of_le_of_ne hnn (hev_ne i).symm
  have hev_le : ∀ i : s, ev i ≤ ‖T‖ := fun i ↦ by
    have hnorm : ‖T (b i)‖ ≤ ‖T‖ * ‖b i‖ := T.le_opNorm (b i)
    rw [hTeig i, norm_smul, b.orthonormal.1 i, mul_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (hev_pos i)] at hnorm
    exact hnorm
  refine ⟨s, b, ev, hev_pos, hev_le, hTeig,
    T.hasSum_smul_repr_of_apply_eq_smul b ev hTeig,
    tendsto_eigenvalues_cofinite_zero T hcomp b ev hTeig⟩

/-- Any Hilbert basis of an infinite-dimensional real Hilbert space has an infinite index type. -/
theorem infinite_of_not_finiteDimensional {ι : Type*} (b : HilbertBasis ι ℝ H)
    (hinf : ¬FiniteDimensional ℝ H) : Infinite ι := by
  by_contra hnot
  rw [not_infinite_iff_finite] at hnot
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : FiniteDimensional ℝ H :=
    (b.toOrthonormalBasis.toBasis.equivFun).symm.finiteDimensional
  exact hinf hfin

/-- If `ev : ι → ℝ` is strictly positive on an infinite index type and tends to `0` along
`Filter.cofinite`, then `ev` takes arbitrarily small positive values. -/
theorem exists_eigenvalue_lt {ι : Type*} [Infinite ι] {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i)
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ i : ι, 0 < ev i ∧ ev i < ε := by
  have hev : ∀ᶠ i in cofinite, dist (ev i) 0 < ε :=
    (Metric.tendsto_nhds.mp hev_zero) ε hε
  obtain ⟨i, hi⟩ := hev.exists
  refine ⟨i, hev_pos i, ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hev_pos i)] at hi
  exact hi

end SpectralDecomposition

/-! ### Part 2: Fractional Powers `T^s` (`s ≥ 0`) and Spectral Approximation Spaces `A^s` -/

section FractionalPowersAndSpaces

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (b : HilbertBasis ι ℝ H) (ev : ι → ℝ)

omit b in
/-- Nonnegative real powers of positive eigenvalues bounded above by `M` are uniformly bounded. -/
theorem bounded_rpow_of_nonneg {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C, ∀ i, |(ev i) ^ s| ≤ C := by
  obtain ⟨M, hM⟩ := hev_bdd
  refine ⟨(max M 0) ^ s, fun i ↦ ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (hev_pos i).le s)]
  exact Real.rpow_le_rpow (hev_pos i).le ((hM i).trans (le_max_left M 0)) hs

/-- Bounded fractional power `T^s : H →L[ℝ] H` (`s ≥ 0`) defined via the spectral functional
calculus `T^s h = ∑' i, (ev i)^s • ⟪b_i, h⟫ b_i`. -/
def spectralOpPow (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M)
    {s : ℝ} (hs : 0 ≤ s) : H →L[ℝ] H :=
  b.spectralPow ev s (bounded_rpow_of_nonneg hev_pos hev_bdd hs)

/-- Unfolding equation for `spectralOpPow`. -/
theorem spectralOpPow_def (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M)
    {s : ℝ} (hs : 0 ≤ s) :
    spectralOpPow b ev hev_pos hev_bdd hs =
      b.spectralPow ev s (bounded_rpow_of_nonneg hev_pos hev_bdd hs) := by
  rfl

/-- Hilbert-basis coordinates of `T^s h`. -/
@[simp]
theorem repr_spectralOpPow (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M)
    {s : ℝ} (hs : 0 ≤ s) (h : H) (i : ι) :
    b.repr (spectralOpPow b ev hev_pos hev_bdd hs h) i = (ev i) ^ s * b.repr h i := by
  rw [spectralOpPow_def, b.repr_spectralPow]

/-- Action of `T^s` on an eigenbasis vector `b i`. -/
@[simp]
theorem spectralOpPow_apply_basis (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M)
    {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    spectralOpPow b ev hev_pos hev_bdd hs (b i) = (ev i) ^ s • b i := by
  rw [spectralOpPow_def, b.spectralPow_def, b.spectralMultiplier_apply_basis]

/-- Strongly convergent spectral series expansion of `T^s h` in `H`. -/
theorem hasSum_spectralOpPow (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M)
    {s : ℝ} (hs : 0 ≤ s) (h : H) :
    HasSum (fun i ↦ (ev i) ^ s • b.repr h i • b i)
      (spectralOpPow b ev hev_pos hev_bdd hs h) :=
  (spectralOpPow b ev hev_pos hev_bdd hs).hasSum_smul_repr_of_apply_eq_smul b
    (fun i ↦ (ev i) ^ s) (spectralOpPow_apply_basis b ev hev_pos hev_bdd hs) h

/-- Zeroth fractional power `T^0 = I`. -/
@[simp]
theorem spectralOpPow_zero (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M) :
    spectralOpPow b ev hev_pos hev_bdd (le_refl 0) = ContinuousLinearMap.id ℝ H := by
  ext h
  apply b.repr.injective
  ext i
  simp [repr_spectralOpPow]

/-- First fractional power `T^1` recovers any bounded operator diagonalized by `(b, ev)`. -/
theorem spectralOpPow_one_eq_of_eigenvectors (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) (T : H →L[ℝ] H) (hT : ∀ i, T (b i) = ev i • b i) :
    spectralOpPow b ev hev_pos hev_bdd zero_le_one = T := by
  ext h
  have h1 := hasSum_spectralOpPow b ev hev_pos hev_bdd zero_le_one h
  have h2 := T.hasSum_smul_repr_of_apply_eq_smul b ev hT h
  simp only [Real.rpow_one] at h1
  exact h1.unique h2

/-- Every fractional power `T^s` (`s ≥ 0`) is self-adjoint on a complete Hilbert space. -/
theorem isSelfAdjoint_spectralOpPow [CompleteSpace H] (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    IsSelfAdjoint (spectralOpPow b ev hev_pos hev_bdd hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, spectralOpPow_def, b.spectralPow_def]
  exact b.isSymmetric_spectralMultiplier _ _

/-- Every fractional power `T^s` (`s ≥ 0`) is a positive continuous linear operator. -/
theorem isPositive_spectralOpPow (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M)
    {s : ℝ} (hs : 0 ≤ s) :
    (spectralOpPow b ev hev_pos hev_bdd hs).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff, spectralOpPow_def, b.spectralPow_def]
  exact ⟨b.isSymmetric_spectralMultiplier _ _, fun h ↦
    b.inner_spectralMultiplier_self_nonneg _ (fun i ↦ Real.rpow_nonneg (hev_pos i).le s) h⟩

/-- Semigroup law `T^{s₁} ∘ T^{s₂} = T^{s₁ + s₂}` for nonnegative exponents `s₁, s₂ ≥ 0`. -/
theorem spectralOpPow_comp_spectralOpPow (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    (spectralOpPow b ev hev_pos hev_bdd hs₁).comp (spectralOpPow b ev hev_pos hev_bdd hs₂) =
      spectralOpPow b ev hev_pos hev_bdd (add_nonneg hs₁ hs₂) := by
  ext h
  apply b.repr.injective
  ext i
  simp only [ContinuousLinearMap.comp_apply, repr_spectralOpPow, ← mul_assoc,
    ← Real.rpow_add (hev_pos i)]

/-- Spectral approximation subspace `A^s = {h ∈ H | ∑' i, (ev i)^(-2*s) * (b.repr h i)^2 < ∞}`
as a real `Submodule` of `H`. -/
def spectralSpaceSubmodule (hev_pos : ∀ i, 0 < ev i) (s : ℝ) : Submodule ℝ H where
  carrier := {h : H | b.InSpectralSpace ev (-2 * s) h}
  zero_mem' := b.inSpectralSpace_zero ev (-2 * s)
  add_mem' hx hy := b.inSpectralSpace_add (fun i ↦ (hev_pos i).le) (-2 * s) hx hy
  smul_mem' c _ hx := b.inSpectralSpace_smul ev (-2 * s) c hx

/-- Unfolding equation for the carrier of `spectralSpaceSubmodule`. -/
theorem spectralSpaceSubmodule_def (hev_pos : ∀ i, 0 < ev i) (s : ℝ) :
    (spectralSpaceSubmodule b ev hev_pos s : Set H) =
      {h : H | b.InSpectralSpace ev (-2 * s) h} := by
  rfl

/-- Membership characterization for `spectralSpaceSubmodule`. -/
@[simp]
theorem mem_spectralSpaceSubmodule_iff (hev_pos : ∀ i, 0 < ev i) (s : ℝ) (h : H) :
    h ∈ spectralSpaceSubmodule b ev hev_pos s ↔ b.InSpectralSpace ev (-2 * s) h := by
  rfl

/-- Every eigenbasis vector `b i` lies in `A^s` for every exponent `s : ℝ`. -/
theorem basis_mem_spectralSpaceSubmodule (hev_pos : ∀ i, 0 < ev i) (s : ℝ) (i : ι) :
    b i ∈ spectralSpaceSubmodule b ev hev_pos s :=
  b.inSpectralSpace_basis ev (-2 * s) i

/-- The spectral approximation norm `‖h‖_{A^s} = (∑' i, (ev i)^(-2*s) * (b.repr h i)^2)^(1/2)`. -/
def spectralSpaceNorm (s : ℝ) (h : H) : ℝ :=
  b.spectralNorm ev (-2 * s) h

/-- Unfolding equation for `spectralSpaceNorm`. -/
theorem spectralSpaceNorm_def (s : ℝ) (h : H) :
    spectralSpaceNorm b ev s h = b.spectralNorm ev (-2 * s) h := by
  rfl

/-- Squared spectral approximation norm formula
`‖h‖_{A^s}^2 = ∑' i, (ev i)^(-2*s) * (b.repr h i)^2`. -/
theorem spectralSpaceNorm_sq (hev_pos : ∀ i, 0 < ev i) (s : ℝ) (h : H) :
    (spectralSpaceNorm b ev s h) ^ 2 = ∑' i, (ev i) ^ (-2 * s) * (b.repr h i) ^ 2 := by
  rw [spectralSpaceNorm_def, b.spectralNorm_sq (fun i ↦ (hev_pos i).le), b.spectralNormSq_def]

/-- Nonnegativity of `spectralSpaceNorm`. -/
theorem spectralSpaceNorm_nonneg (s : ℝ) (h : H) : 0 ≤ spectralSpaceNorm b ev s h :=
  b.spectralNorm_nonneg ev (-2 * s) h

/-- The `A^s`-norm of an eigenbasis vector `b i` equals `(ev i)^(-s)`. -/
@[simp]
theorem spectralSpaceNorm_basis (hev_pos : ∀ i, 0 < ev i) (s : ℝ) (i : ι) :
    spectralSpaceNorm b ev s (b i) = (ev i) ^ (-s) := by
  rw [spectralSpaceNorm_def, b.spectralNorm_basis ev (-2 * s) (hev_pos i)]
  congr 1
  ring

/-- At exponent `s = 0`, the spectral approximation space coincides with all of `H`. -/
@[simp]
theorem spectralSpaceSubmodule_zero (hev_pos : ∀ i, 0 < ev i) :
    spectralSpaceSubmodule b ev hev_pos 0 = ⊤ := by
  ext h
  simp only [Submodule.mem_top, iff_true, mem_spectralSpaceSubmodule_iff, mul_zero]
  exact b.inSpectralSpace_zero_exp ev h

/-- At exponent `s = 0`, the spectral approximation norm coincides with the ambient Hilbert norm. -/
@[simp]
theorem spectralSpaceNorm_zero_exp (h : H) : spectralSpaceNorm b ev 0 h = ‖h‖ := by
  rw [spectralSpaceNorm_def, mul_zero, b.spectralNorm_zero_exp]

private lemma spectral_term_le_of_le {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i) {M : ℝ}
    (hM : ∀ i, ev i ≤ M) {r s : ℝ} (hrs : r ≤ s) (h : H) (i : ι) :
    (ev i) ^ (-2 * r) * (b.repr h i) ^ 2 ≤
      M ^ (2 * (s - r)) * ((ev i) ^ (-2 * s) * (b.repr h i) ^ 2) := by
  have hexp : (ev i) ^ (-2 * r) = (ev i) ^ (2 * (s - r)) * (ev i) ^ (-2 * s) := by
    rw [← Real.rpow_add (hev_pos i)]
    congr 1
    ring
  rw [hexp, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (Real.rpow_nonneg (hev_pos i).le _) (sq_nonneg _))
  exact Real.rpow_le_rpow (hev_pos i).le (hM i) (by linarith)

/-- Scale nesting of spectral spaces: when `0 < ev i ≤ M` and `r ≤ s`, we have `A^s ≤ A^r`. -/
theorem spectralSpaceSubmodule_antitone (hev_pos : ∀ i, 0 < ev i) {M : ℝ} (hM : ∀ i, ev i ≤ M)
    {r s : ℝ} (hrs : r ≤ s) :
    spectralSpaceSubmodule b ev hev_pos s ≤ spectralSpaceSubmodule b ev hev_pos r := by
  intro h hh
  rw [mem_spectralSpaceSubmodule_iff, b.inSpectralSpace_iff] at hh ⊢
  exact Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (Real.rpow_nonneg (hev_pos i).le _) (sq_nonneg _))
    (spectral_term_le_of_le b hev_pos hM hrs h)
    (hh.mul_left (M ^ (2 * (s - r))))

/-- Quantitative scale norm comparison: when `0 < ev i ≤ M`, `0 < M`, and `r ≤ s`, every
`h ∈ A^s` satisfies `‖h‖_{A^r} ≤ M^(s - r) * ‖h‖_{A^s}`. -/
theorem spectralSpaceNorm_le_of_le (hev_pos : ∀ i, 0 < ev i) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ i, ev i ≤ M) {r s : ℝ} (hrs : r ≤ s) {h : H}
    (hh : h ∈ spectralSpaceSubmodule b ev hev_pos s) :
    spectralSpaceNorm b ev r h ≤ M ^ (s - r) * spectralSpaceNorm b ev s h := by
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.rpow_nonneg hM_pos.le _) (spectralSpaceNorm_nonneg b ev s h)) ?_
  rw [spectralSpaceNorm_sq b ev hev_pos r, mul_pow, spectralSpaceNorm_sq b ev hev_pos s,
    ← tsum_mul_left]
  have hpow : (M ^ (s - r)) ^ 2 = M ^ (2 * (s - r)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, Nat.cast_ofNat, mul_comm]
  rw [hpow]
  have hh_r : b.InSpectralSpace ev (-2 * r) h :=
    spectralSpaceSubmodule_antitone b ev hev_pos hM hrs hh
  rw [b.inSpectralSpace_iff] at hh_r
  have hh_s : Summable fun i ↦ (ev i) ^ (-2 * s) * (b.repr h i) ^ 2 := by
    simpa [mem_spectralSpaceSubmodule_iff, b.inSpectralSpace_iff] using hh
  exact hh_r.tsum_le_tsum (spectral_term_le_of_le b hev_pos hM hrs h) (hh_s.mul_left _)

end FractionalPowersAndSpaces

/-! ### Part 3: Unbounded Inverse `T^{-s}`, Complete Hilbert Structure on `A^s`, and Theorem 2 -/

section Theorem2SpectralSpaces

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (b : HilbertBasis ι ℝ H) (ev : ι → ℝ)

/-- Unbounded inverse operator application `T^{-s} h ∈ H` for `h ∈ A^s`. -/
def spectralInvApply (hev_pos : ∀ i, 0 < ev i) (s : ℝ) (h : H)
    (hh : h ∈ spectralSpaceSubmodule b ev hev_pos s) : H :=
  b.spectralPowApply (fun i ↦ (hev_pos i).le) (-s) h
    (by rw [show (2 : ℝ) * (-s) = -2 * s by ring]; exact hh)

/-- Unfolding equation for `spectralInvApply`. -/
theorem spectralInvApply_def (hev_pos : ∀ i, 0 < ev i) (s : ℝ) (h : H)
    (hh : h ∈ spectralSpaceSubmodule b ev hev_pos s) :
    spectralInvApply b ev hev_pos s h hh =
      b.spectralPowApply (fun i ↦ (hev_pos i).le) (-s) h
        (by rw [show (2 : ℝ) * (-s) = -2 * s by ring]; exact hh) := by
  rfl

/-- Hilbert-basis coordinates of `T^{-s} h`. -/
@[simp]
theorem repr_spectralInvApply (hev_pos : ∀ i, 0 < ev i) (s : ℝ) (h : H)
    (hh : h ∈ spectralSpaceSubmodule b ev hev_pos s) (i : ι) :
    b.repr (spectralInvApply b ev hev_pos s h hh) i = (ev i) ^ (-s) * b.repr h i := by
  rw [spectralInvApply_def, b.repr_spectralPowApply]

/-- `T^{-s}` sends `0` to `0`. -/
@[simp]
theorem spectralInvApply_zero (hev_pos : ∀ i, 0 < ev i) (s : ℝ) :
    spectralInvApply b ev hev_pos s 0 (zero_mem _) = 0 := by
  apply b.repr.injective
  ext i
  simp [repr_spectralInvApply]

/-- Additivity of `T^{-s}` on `A^s`. -/
theorem spectralInvApply_add (hev_pos : ∀ i, 0 < ev i) (s : ℝ) {x y : H}
    (hx : x ∈ spectralSpaceSubmodule b ev hev_pos s)
    (hy : y ∈ spectralSpaceSubmodule b ev hev_pos s) :
    spectralInvApply b ev hev_pos s (x + y) (add_mem hx hy) =
      spectralInvApply b ev hev_pos s x hx + spectralInvApply b ev hev_pos s y hy := by
  apply b.repr.injective
  ext i
  simp only [repr_spectralInvApply, map_add, lp.coeFn_add, Pi.add_apply, mul_add]

/-- Homogeneity of `T^{-s}` on `A^s`. -/
theorem spectralInvApply_smul (hev_pos : ∀ i, 0 < ev i) (s : ℝ) (c : ℝ) {x : H}
    (hx : x ∈ spectralSpaceSubmodule b ev hev_pos s) :
    spectralInvApply b ev hev_pos s (c • x) (Submodule.smul_mem _ c hx) =
      c • spectralInvApply b ev hev_pos s x hx := by
  apply b.repr.injective
  ext i
  simp only [repr_spectralInvApply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Injectivity of `T^{-s}` on `A^s`. -/
theorem spectralInvApply_eq_zero_iff (hev_pos : ∀ i, 0 < ev i) (s : ℝ) {x : H}
    (hx : x ∈ spectralSpaceSubmodule b ev hev_pos s) :
    spectralInvApply b ev hev_pos s x hx = 0 ↔ x = 0 := by
  constructor
  · intro h0
    apply b.repr.injective
    ext i
    have hi := congrArg (fun z : H ↦ b.repr z i) h0
    simp only [repr_spectralInvApply, map_zero, lp.coeFn_zero, Pi.zero_apply] at hi ⊢
    exact (mul_eq_zero.mp hi).resolve_left (Real.rpow_pos_of_pos (hev_pos i) (-s)).ne'
  · rintro rfl
    exact spectralInvApply_zero b ev hev_pos s

/-- **Theorem 2, Part 1** (`th:spectralspaces`): for every `h ∈ A^s`,
`‖h‖_{A^s}^2 = ⟪T^{-s} h, T^{-s} h⟫_H`. -/
theorem spectralSpaceNorm_sq_eq_inner_spectralInvApply (hev_pos : ∀ i, 0 < ev i) (s : ℝ) {h : H}
    (hh : h ∈ spectralSpaceSubmodule b ev hev_pos s) :
    (spectralSpaceNorm b ev s h) ^ 2 =
      ⟪spectralInvApply b ev hev_pos s h hh, spectralInvApply b ev hev_pos s h hh⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq, spectralInvApply_def, b.norm_spectralPowApply,
    spectralSpaceNorm_def]
  have hEq : (2 : ℝ) * (-s) = -2 * s := by ring
  rw [hEq]

/-- Norm identity `‖T^{-s} h‖_H = ‖h‖_{A^s}` for `h ∈ A^s`. -/
theorem norm_spectralInvApply (hev_pos : ∀ i, 0 < ev i) (s : ℝ) {h : H}
    (hh : h ∈ spectralSpaceSubmodule b ev hev_pos s) :
    ‖spectralInvApply b ev hev_pos s h hh‖ = spectralSpaceNorm b ev s h := by
  rw [spectralInvApply_def, b.norm_spectralPowApply, spectralSpaceNorm_def]
  have hEq : (2 : ℝ) * (-s) = -2 * s := by ring
  rw [hEq]

/-- For `s ≥ 0`, `T^s` maps `H` into `A^s`. -/
theorem spectralOpPow_mem_spectralSpaceSubmodule (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) {s : ℝ} (hs : 0 ≤ s) (g : H) :
    spectralOpPow b ev hev_pos hev_bdd hs g ∈ spectralSpaceSubmodule b ev hev_pos s := by
  rw [mem_spectralSpaceSubmodule_iff, b.inSpectralSpace_iff]
  have hEq :
      (fun i ↦ (ev i) ^ (-2 * s) * (b.repr (spectralOpPow b ev hev_pos hev_bdd hs g) i) ^ 2) =
      fun i ↦ (b.repr g i) ^ 2 := by
    ext i
    rw [repr_spectralOpPow, mul_pow, ← mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_mul (hev_pos i).le, Nat.cast_ofNat, ← Real.rpow_add (hev_pos i)]
    have h0 : -2 * s + s * 2 = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul]
  rw [hEq]
  simpa only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using b.summable_norm_sq_inner g

/-- Left inverse identity `T^s (T^{-s} h) = h` for `h ∈ A^s` and `s ≥ 0`. -/
@[simp]
theorem spectralOpPow_spectralInvApply (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) {s : ℝ} (hs : 0 ≤ s) {h : H}
    (hh : h ∈ spectralSpaceSubmodule b ev hev_pos s) :
    spectralOpPow b ev hev_pos hev_bdd hs (spectralInvApply b ev hev_pos s h hh) = h := by
  apply b.repr.injective
  ext i
  rw [repr_spectralOpPow, repr_spectralInvApply, ← mul_assoc, ← Real.rpow_add (hev_pos i),
    add_neg_cancel, Real.rpow_zero, one_mul]

/-- Right inverse identity `T^{-s} (T^s g) = g` for `g ∈ H` and `s ≥ 0`. -/
@[simp]
theorem spectralInvApply_spectralOpPow (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) {s : ℝ} (hs : 0 ≤ s) (g : H) :
    spectralInvApply b ev hev_pos s (spectralOpPow b ev hev_pos hev_bdd hs g)
      (spectralOpPow_mem_spectralSpaceSubmodule b ev hev_pos hev_bdd hs g) = g := by
  apply b.repr.injective
  ext i
  rw [repr_spectralInvApply, repr_spectralOpPow, ← mul_assoc, ← Real.rpow_add (hev_pos i),
    neg_add_cancel, Real.rpow_zero, one_mul]

/-- Domain characterization: for `s ≥ 0`, `A^s = range(T^s)`. -/
theorem mem_spectralSpaceSubmodule_iff_mem_range_spectralOpPow (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) {s : ℝ} (hs : 0 ≤ s) (h : H) :
    h ∈ spectralSpaceSubmodule b ev hev_pos s ↔
      h ∈ Set.range (spectralOpPow b ev hev_pos hev_bdd hs) := by
  constructor
  · intro hh
    exact ⟨spectralInvApply b ev hev_pos s h hh,
      spectralOpPow_spectralInvApply b ev hev_pos hev_bdd hs hh⟩
  · rintro ⟨g, rfl⟩
    exact spectralOpPow_mem_spectralSpaceSubmodule b ev hev_pos hev_bdd hs g

/-- Isometry norm formula `‖T^s g‖_{A^s} = ‖g‖_H` for `g ∈ H` and `s ≥ 0`. -/
theorem spectralSpaceNorm_spectralOpPow (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) {s : ℝ} (hs : 0 ≤ s) (g : H) :
    spectralSpaceNorm b ev s (spectralOpPow b ev hev_pos hev_bdd hs g) = ‖g‖ := by
  rw [← norm_spectralInvApply b ev hev_pos s
    (spectralOpPow_mem_spectralSpaceSubmodule b ev hev_pos hev_bdd hs g),
    spectralInvApply_spectralOpPow]

/-- The spectral approximation space `A^s` as a standalone real inner product space carrier
equipped with the intrinsic `A^s`-inner product `⟪x, y⟫_{A^s} = ⟪T^{-s} x, T^{-s} y⟫_H`. -/
@[ext]
structure SpectralSpace (hev_pos : ∀ i, 0 < ev i) (s : ℝ) where
  /-- The underlying element of the ambient Hilbert space `H`. -/
  val : H
  /-- Proof that `val` lies in the spectral subspace `A^s`. -/
  mem : val ∈ spectralSpaceSubmodule b ev hev_pos s

section SpectralSpaceInstances

variable {b ev} {hev_pos : ∀ i, 0 < ev i} {s : ℝ}

instance instZeroSpectralSpace : Zero (SpectralSpace b ev hev_pos s) := ⟨⟨0, zero_mem _⟩⟩
instance instAddSpectralSpace : Add (SpectralSpace b ev hev_pos s) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, add_mem x.2 y.2⟩⟩
instance instNegSpectralSpace : Neg (SpectralSpace b ev hev_pos s) := ⟨fun x ↦ ⟨-x.1, neg_mem x.2⟩⟩
instance instSubSpectralSpace : Sub (SpectralSpace b ev hev_pos s) :=
  ⟨fun x y ↦ ⟨x.1 - y.1, sub_mem x.2 y.2⟩⟩
instance instSMulNatSpectralSpace : SMul ℕ (SpectralSpace b ev hev_pos s) :=
  ⟨fun n x ↦ ⟨n • x.1, nsmul_mem x.2 n⟩⟩
instance instSMulIntSpectralSpace : SMul ℤ (SpectralSpace b ev hev_pos s) :=
  ⟨fun z x ↦ ⟨z • x.1, zsmul_mem x.2 z⟩⟩
instance instSMulRealSpectralSpace : SMul ℝ (SpectralSpace b ev hev_pos s) :=
  ⟨fun c x ↦ ⟨c • x.1, Submodule.smul_mem _ c x.2⟩⟩

@[simp]
theorem SpectralSpace.zero_val : (0 : SpectralSpace b ev hev_pos s).val = 0 := rfl

@[simp]
theorem SpectralSpace.add_val (x y : SpectralSpace b ev hev_pos s) :
    (x + y).val = x.val + y.val := rfl

@[simp]
theorem SpectralSpace.neg_val (x : SpectralSpace b ev hev_pos s) :
    (-x).val = -x.val := rfl

@[simp]
theorem SpectralSpace.sub_val (x y : SpectralSpace b ev hev_pos s) :
    (x - y).val = x.val - y.val := rfl

@[simp]
theorem SpectralSpace.smul_val (c : ℝ) (x : SpectralSpace b ev hev_pos s) :
    (c • x).val = c • x.val := rfl

@[simp]
theorem SpectralSpace.nsmul_val (n : ℕ) (x : SpectralSpace b ev hev_pos s) :
    (n • x).val = n • x.val := rfl

@[simp]
theorem SpectralSpace.zsmul_val (z : ℤ) (x : SpectralSpace b ev hev_pos s) :
    (z • x).val = z • x.val := rfl

/-- The underlying-vector projection `SpectralSpace.val` is injective. -/
theorem SpectralSpace.val_injective :
    Function.Injective (SpectralSpace.val (b := b) (ev := ev) (hev_pos := hev_pos) (s := s)) :=
  fun _ _ h ↦ SpectralSpace.ext h

/-- Underlying `AddCommGroup` structure on `SpectralSpace b ev hev_pos s`. -/
instance instAddCommGroupSpectralSpace : AddCommGroup (SpectralSpace b ev hev_pos s) :=
  fast_instance% SpectralSpace.val_injective.addCommGroup _
    SpectralSpace.zero_val SpectralSpace.add_val SpectralSpace.neg_val SpectralSpace.sub_val
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Underlying real `Module` structure on `SpectralSpace b ev hev_pos s`. -/
instance instModuleSpectralSpace : Module ℝ (SpectralSpace b ev hev_pos s) :=
  fast_instance% SpectralSpace.val_injective.module ℝ
    { toFun := SpectralSpace.val, map_zero' := SpectralSpace.zero_val,
      map_add' := SpectralSpace.add_val } SpectralSpace.smul_val

private lemma spectralInvApply_eq_of_eq {x y : H} (hxy : x = y)
    (hx : x ∈ spectralSpaceSubmodule b ev hev_pos s)
    (hy : y ∈ spectralSpaceSubmodule b ev hev_pos s) :
    spectralInvApply b ev hev_pos s x hx = spectralInvApply b ev hev_pos s y hy := by
  subst hxy; rfl

/-- `InnerProductSpace.Core` defining the intrinsic Hilbert inner product
`⟪x, y⟫_{A^s} = ⟪T^{-s} x, T^{-s} y⟫_H` on `SpectralSpace b ev hev_pos s`. -/
abbrev spectralSpaceCore :
    InnerProductSpace.Core ℝ (SpectralSpace b ev hev_pos s) where
  inner x y := ⟪spectralInvApply b ev hev_pos s x.1 x.2, spectralInvApply b ev hev_pos s y.1 y.2⟫_ℝ
  conj_inner_symm x y := by
    simpa only [RCLike.conj_to_real] using
      real_inner_comm (spectralInvApply b ev hev_pos s x.1 x.2)
        (spectralInvApply b ev hev_pos s y.1 y.2)
  re_inner_nonneg x := real_inner_self_nonneg
  add_left x y z := by
    have hxy : spectralInvApply b ev hev_pos s (x + y).val (x + y).mem =
        spectralInvApply b ev hev_pos s x.val x.mem +
          spectralInvApply b ev hev_pos s y.val y.mem :=
      (spectralInvApply_eq_of_eq (SpectralSpace.add_val x y) (x + y).mem
        (add_mem x.mem y.mem)).trans (spectralInvApply_add b ev hev_pos s x.mem y.mem)
    rw [hxy, inner_add_left]
  smul_left x y r := by
    have hrx : spectralInvApply b ev hev_pos s (r • x).val (r • x).mem =
        r • spectralInvApply b ev hev_pos s x.val x.mem :=
      (spectralInvApply_eq_of_eq (SpectralSpace.smul_val r x) (r • x).mem
        (Submodule.smul_mem _ r x.mem)).trans (spectralInvApply_smul b ev hev_pos s r x.mem)
    rw [hrx, inner_smul_left, RCLike.conj_to_real]
  definite x hx := by
    have h0 : spectralInvApply b ev hev_pos s x.val x.mem = 0 := inner_self_eq_zero.mp hx
    exact SpectralSpace.ext (((spectralInvApply_eq_zero_iff b ev hev_pos s x.mem).mp h0).trans
      SpectralSpace.zero_val.symm)

/-- Unfolding equation for the inner product of `spectralSpaceCore`. -/
theorem spectralSpaceCore_inner_def (x y : SpectralSpace b ev hev_pos s) :
    (spectralSpaceCore (b := b) (ev := ev) (hev_pos := hev_pos) (s := s)).inner x y =
      ⟪spectralInvApply b ev hev_pos s x.1 x.2, spectralInvApply b ev hev_pos s y.1 y.2⟫_ℝ := by
  rfl

/-- Intrinsic `NormedAddCommGroup` structure on `SpectralSpace b ev hev_pos s` induced by the
`A^s`-norm `‖x‖_{A^s} = ‖T^{-s} x‖_H`. -/
instance instNormedAddCommGroupSpectralSpace :
    NormedAddCommGroup (SpectralSpace b ev hev_pos s) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := spectralSpaceCore)

/-- Intrinsic `InnerProductSpace ℝ` structure on `SpectralSpace b ev hev_pos s`. -/
instance instInnerProductSpaceSpectralSpace :
    InnerProductSpace ℝ (SpectralSpace b ev hev_pos s) :=
  fast_instance% InnerProductSpace.ofCore spectralSpaceCore.toCore

/-- Explicit formula for the inner product on `SpectralSpace b ev hev_pos s`. -/
theorem spectralSpace_inner_eq (x y : SpectralSpace b ev hev_pos s) :
    ⟪x, y⟫_ℝ =
      ⟪spectralInvApply b ev hev_pos s x.1 x.2, spectralInvApply b ev hev_pos s y.1 y.2⟫_ℝ := by
  rfl

/-- Explicit formula identifying the norm on `SpectralSpace b ev hev_pos s` with
`spectralSpaceNorm b ev s x.val`. -/
theorem spectralSpace_norm_eq (x : SpectralSpace b ev hev_pos s) :
    ‖x‖ = spectralSpaceNorm b ev s x.val := by
  have hsq : ‖x‖ ^ 2 = (spectralSpaceNorm b ev s x.val) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, spectralSpace_inner_eq,
      spectralSpaceNorm_sq_eq_inner_spectralInvApply]
  have hnn : 0 ≤ spectralSpaceNorm b ev s x.val := spectralSpaceNorm_nonneg b ev s x.val
  nlinarith [norm_nonneg x, hnn]

end SpectralSpaceInstances

/-- **Theorem 2, Part 2** (`th:spectralspaces`): for every `s ≥ 0`, the fractional power
`T^s : H → A^s` is a surjective linear isometry equivalence `H ≃ₗᵢ[ℝ] SpectralSpace b ev hev_pos s`.
-/
def spectralOpPowIsometryEquiv (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M)
    {s : ℝ} (hs : 0 ≤ s) :
    H ≃ₗᵢ[ℝ] SpectralSpace b ev hev_pos s where
  toFun g := ⟨spectralOpPow b ev hev_pos hev_bdd hs g,
    spectralOpPow_mem_spectralSpaceSubmodule b ev hev_pos hev_bdd hs g⟩
  invFun x := spectralInvApply b ev hev_pos s x.val x.mem
  left_inv g := spectralInvApply_spectralOpPow b ev hev_pos hev_bdd hs g
  right_inv x := SpectralSpace.ext (spectralOpPow_spectralInvApply b ev hev_pos hev_bdd hs x.mem)
  map_add' x y := by
    apply SpectralSpace.ext
    rw [SpectralSpace.add_val]
    exact map_add _ x y
  map_smul' c x := by
    apply SpectralSpace.ext
    dsimp only [RingHom.id_apply]
    rw [SpectralSpace.smul_val]
    exact map_smul _ c x
  norm_map' g := by
    rw [spectralSpace_norm_eq]
    exact spectralSpaceNorm_spectralOpPow b ev hev_pos hev_bdd hs g

/-- Unfolding equation for the underlying ambient vector of `spectralOpPowIsometryEquiv`. -/
@[simp]
theorem spectralOpPowIsometryEquiv_apply_val (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) {s : ℝ} (hs : 0 ≤ s) (g : H) :
    (spectralOpPowIsometryEquiv b ev hev_pos hev_bdd hs g).val =
      spectralOpPow b ev hev_pos hev_bdd hs g := by
  rfl

/-- Unfolding equation for the inverse of `spectralOpPowIsometryEquiv`. -/
@[simp]
theorem spectralOpPowIsometryEquiv_symm_apply (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) {s : ℝ} (hs : 0 ≤ s)
    (x : SpectralSpace b ev hev_pos s) :
    (spectralOpPowIsometryEquiv b ev hev_pos hev_bdd hs).symm x =
      spectralInvApply b ev hev_pos s x.val x.mem := by
  rfl

/-- Norm preservation of `spectralOpPowIsometryEquiv`. -/
theorem norm_spectralOpPowIsometryEquiv (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) {s : ℝ} (hs : 0 ≤ s) (g : H) :
    ‖spectralOpPowIsometryEquiv b ev hev_pos hev_bdd hs g‖ = ‖g‖ :=
  (spectralOpPowIsometryEquiv b ev hev_pos hev_bdd hs).norm_map g

/-- When `H` is complete and `ev` is positive and bounded above, every spectral space
`SpectralSpace b ev hev_pos s` with `s ≥ 0` is a complete Hilbert space. -/
theorem completeSpace_spectralSpace [CompleteSpace H] (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    CompleteSpace (SpectralSpace b ev hev_pos s) :=
  ((spectralOpPowIsometryEquiv b ev hev_pos hev_bdd hs).toIsometryEquiv.completeSpace_iff).mp
    inferInstance

/-- **Theorem 2, `s = 1` specialization**: `T : H ≃ₗᵢ[ℝ] A^1` is a surjective linear isometry
equivalence onto the spectral space `SpectralSpace b ev hev_pos 1`. -/
def spectralOpIsometryEquiv (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M) :
    H ≃ₗᵢ[ℝ] SpectralSpace b ev hev_pos 1 :=
  spectralOpPowIsometryEquiv b ev hev_pos hev_bdd zero_le_one

/-- Unfolding equation for `spectralOpIsometryEquiv`. -/
theorem spectralOpIsometryEquiv_def (hev_pos : ∀ i, 0 < ev i) (hev_bdd : ∃ M, ∀ i, ev i ≤ M) :
    spectralOpIsometryEquiv b ev hev_pos hev_bdd =
      spectralOpPowIsometryEquiv b ev hev_pos hev_bdd zero_le_one := by
  rfl

/-- Action of `spectralOpIsometryEquiv` matches `T` whenever `T` is diagonalized by `(b, ev)`. -/
theorem spectralOpIsometryEquiv_apply_val_of_eigenvectors (hev_pos : ∀ i, 0 < ev i)
    (hev_bdd : ∃ M, ∀ i, ev i ≤ M) (T : H →L[ℝ] H) (hT : ∀ i, T (b i) = ev i • b i) (g : H) :
    (spectralOpIsometryEquiv b ev hev_pos hev_bdd g).val = T g := by
  rw [spectralOpIsometryEquiv_def, spectralOpPowIsometryEquiv_apply_val,
    spectralOpPow_one_eq_of_eigenvectors b ev hev_pos hev_bdd T hT]

end Theorem2SpectralSpaces

/-! ### Part 4: Infinite-Dimensional Structural Impossibilities (Erratum 3) -/

section InfiniteDimObstructions

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (b : HilbertBasis ι ℝ H) (ev : ι → ℝ)

/-- Every spectral subspace `A^s` is dense in `H` since it contains the entire eigenbasis `b`. -/
theorem topologicalClosure_spectralSpaceSubmodule_eq_top (hev_pos : ∀ i, 0 < ev i) (s : ℝ) :
    (spectralSpaceSubmodule b ev hev_pos s).topologicalClosure = ⊤ := by
  have hspan : Submodule.span ℝ (Set.range b) ≤ spectralSpaceSubmodule b ev hev_pos s := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact basis_mem_spectralSpaceSubmodule b ev hev_pos s i
  exact top_unique (b.dense_span.symm.le.trans (Submodule.topologicalClosure_mono hspan))

private lemma exists_inj_eigenvalue_decay [Infinite ι] {ev : ι → ℝ} (hev_pos : ∀ i, 0 < ev i)
    (hev_zero : Tendsto ev cofinite (𝓝 0)) (s : ℝ) :
    ∃ idx : ℕ → ι, Function.Injective idx ∧
      ∀ n : ℕ, ev (idx n) < ((n + 1 : ℝ)) ^ (-(1 / s)) := by
  classical
  have hstep : ∀ (S : Finset ι) (n : ℕ),
      ∃ i : ι, i ∉ S ∧ ev i < ((n + 1 : ℝ)) ^ (-(1 / s)) := by
    intro S n
    have hε : (0 : ℝ) < ((n + 1 : ℝ)) ^ (-(1 / s)) := Real.rpow_pos_of_pos (by positivity) _
    have h1 : ∀ᶠ i in cofinite, dist (ev i) 0 < ((n + 1 : ℝ)) ^ (-(1 / s)) :=
      (Metric.tendsto_nhds.mp hev_zero) _ hε
    have h2 : ∀ᶠ i in cofinite, i ∉ S := by
      rw [Filter.eventually_cofinite]
      simp
    obtain ⟨i, hi1, hi2⟩ := (h1.and h2).exists
    rw [Real.dist_eq, sub_zero, abs_of_pos (hev_pos i)] at hi1
    exact ⟨i, hi2, hi1⟩
  let next : ℕ → Finset ι → ι := fun n S ↦ (hstep S n).choose
  have hnext_notMem : ∀ n S, next n S ∉ S := fun n S ↦ (hstep S n).choose_spec.1
  have hnext_lt : ∀ n S, ev (next n S) < ((n + 1 : ℝ)) ^ (-(1 / s)) :=
    fun n S ↦ (hstep S n).choose_spec.2
  let build : ℕ → Finset ι × ι := Nat.rec (∅, next 0 ∅) fun k prev ↦
    let S' := insert prev.2 prev.1
    (S', next (k + 1) S')
  have hbuild_sub : ∀ {m n : ℕ}, m < n → (build m).2 ∈ (build n).1 := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact Finset.mem_insert_of_mem (ih hlt)
      · exact Finset.mem_insert_self _ _
  refine ⟨fun n ↦ (build n).2, ?_, ?_⟩
  · intro m n hmn
    dsimp only at hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (build m).2 ∈ (build n).1 := hbuild_sub hlt
      rw [hmn] at hmem
      cases n with
      | zero => exact Finset.notMem_empty _ hmem
      | succ k => exact hnext_notMem (k + 1) _ hmem
    · have hmem : (build n).2 ∈ (build m).1 := hbuild_sub hgt
      rw [← hmn] at hmem
      cases m with
      | zero => exact Finset.notMem_empty _ hmem
      | succ k => exact hnext_notMem (k + 1) _ hmem
  · intro n
    cases n with
    | zero => exact hnext_lt 0 ∅
    | succ k => exact hnext_lt (k + 1) _

/-- Strict properness of `A^s` (`s > 0`) in infinite dimensions: when `ev` is positive and tends
to `0` along `Filter.cofinite` on an infinite index type, there exists `h ∈ H` outside `A^s`. -/
theorem exists_notMem_spectralSpaceSubmodule [Infinite ι] (hev_pos : ∀ i, 0 < ev i)
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {s : ℝ} (hs : 0 < s) :
    ∃ h : H, h ∉ spectralSpaceSubmodule b ev hev_pos s := by
  classical
  obtain ⟨idx, hinj, hdec⟩ := exists_inj_eigenvalue_decay hev_pos hev_zero s
  let c : ι → ℝ := fun i ↦
    if h : ∃ n : ℕ, idx n = i then (1 : ℝ) / ((h.choose : ℝ) + 1) else 0
  have hc_idx : ∀ n : ℕ, c (idx n) = 1 / ((n : ℝ) + 1) := fun n ↦ by
    dsimp [c]
    split_ifs with hex
    · have hch : hex.choose = n := hinj hex.choose_spec
      rw [hch]
    · exact False.elim (hex ⟨n, rfl⟩)
  have hsum_nat : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) := by
    have hp := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hp
    refine hshift.congr fun n ↦ ?_
    simp [Nat.cast_add, Nat.cast_one, one_div, inv_pow]
  have hc_mem : Memℓp c 2 := by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < ENNReal.toReal 2)).mpr ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hcomp : Summable (fun n : ℕ ↦ (c (idx n)) ^ 2) :=
      hsum_nat.congr fun n ↦ by rw [hc_idx n]
    refine (hinj.summable_iff ?_).mp hcomp
    intro i hi
    dsimp [c]
    split_ifs with hex
    · exact False.elim (hi hex)
    · simp
  let h : H := b.repr.symm ⟨c, hc_mem⟩
  refine ⟨h, fun hmem ↦ ?_⟩
  rw [mem_spectralSpaceSubmodule_iff, b.inSpectralSpace_iff] at hmem
  have hcomp_sum : Summable (fun n : ℕ ↦ (ev (idx n)) ^ (-2 * s) * (b.repr h (idx n)) ^ 2) :=
    hmem.comp_injective hinj
  have htend : Tendsto (fun n : ℕ ↦ (ev (idx n)) ^ (-2 * s) * (b.repr h (idx n)) ^ 2)
      atTop (𝓝 0) := hcomp_sum.tendsto_atTop_zero
  have hge_one : ∀ n : ℕ, 1 ≤ (ev (idx n)) ^ (-2 * s) * (b.repr h (idx n)) ^ 2 := fun n ↦ by
    have hrepr : b.repr h (idx n) = 1 / ((n : ℝ) + 1) := by
      dsimp [h]
      rw [b.repr.apply_symm_apply]
      exact hc_idx n
    rw [hrepr]
    have hpow_ge : ((n : ℝ) + 1) ^ (2 : ℝ) ≤ (ev (idx n)) ^ (-2 * s) := by
      have hle := Real.rpow_le_rpow_of_nonpos (hev_pos (idx n)) (hdec n).le
        (by linarith : (-2 * s : ℝ) ≤ 0)
      have hsimp : (((n : ℝ) + 1) ^ (-(1 / s))) ^ (-2 * s) = ((n : ℝ) + 1) ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        field_simp [hs.ne']
      rwa [hsimp] at hle
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (1 : ℝ)
        = ((n : ℝ) + 1) ^ (2 : ℝ) * (1 / ((n : ℝ) + 1)) ^ 2 := by
          rw [Real.rpow_two]; field_simp [hpos_n.ne']
      _ ≤ (ev (idx n)) ^ (-2 * s) * (1 / ((n : ℝ) + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right hpow_ge (sq_nonneg _)
  have hlim_ge : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hge_one)
  linarith

/-- Disproof of the claim in Section 3.1 (L414) that `A^s` is a closed subspace of `H`:
in infinite dimensions, `A^s` is not closed in `H` for any `s > 0`. -/
theorem not_isClosed_spectralSpaceSubmodule [Infinite ι] (hev_pos : ∀ i, 0 < ev i)
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {s : ℝ} (hs : 0 < s) :
    ¬IsClosed (spectralSpaceSubmodule b ev hev_pos s : Set H) := by
  intro hclosed
  obtain ⟨h, hnot⟩ := exists_notMem_spectralSpaceSubmodule b ev hev_pos hev_zero hs
  have hcl : (spectralSpaceSubmodule b ev hev_pos s).topologicalClosure =
      spectralSpaceSubmodule b ev hev_pos s := hclosed.submodule_topologicalClosure_eq
  rw [topologicalClosure_spectralSpaceSubmodule_eq_top b ev hev_pos s] at hcl
  exact hnot (hcl ▸ Submodule.mem_top)

/-- Disproof of the spectral persistency lower bound `γ₁ ‖h‖_{A^s}^2 ≤ ⟪S h, h⟫_H` (Section 3.4,
L719) for any bounded linear operator `S : H →L[ℝ] H` in infinite dimensions when `s > 0`. -/
theorem not_spectral_pe_of_bounded [Infinite ι] (hev_pos : ∀ i, 0 < ev i)
    (hev_zero : Tendsto ev cofinite (𝓝 0)) (S : H →L[ℝ] H) {s γ₁ : ℝ}
    (hs : 0 < s) (hγ₁ : 0 < γ₁) :
    ¬(∀ h ∈ spectralSpaceSubmodule b ev hev_pos s,
      γ₁ * (spectralSpaceNorm b ev s h) ^ 2 ≤ ⟪S h, h⟫_ℝ) := by
  intro hpe
  let M : ℝ := (‖S‖ + 1) / γ₁
  have hM : 0 < M := div_pos (by linarith [norm_nonneg S]) hγ₁
  have hε : 0 < M ^ (-(1 / (2 * s))) := Real.rpow_pos_of_pos hM _
  obtain ⟨i, hi_pos, hi_lt⟩ := exists_eigenvalue_lt hev_pos hev_zero hε
  have hlow := hpe (b i) (basis_mem_spectralSpaceSubmodule b ev hev_pos s i)
  have hnorm_bi : spectralSpaceNorm b ev s (b i) = (ev i) ^ (-s) :=
    spectralSpaceNorm_basis b ev hev_pos s i
  have hupper : ⟪S (b i), b i⟫_ℝ ≤ ‖S‖ := by
    calc ⟪S (b i), b i⟫_ℝ
        ≤ ‖S (b i)‖ * ‖b i‖ := real_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖b i‖) * ‖b i‖ :=
          mul_le_mul_of_nonneg_right (S.le_opNorm (b i)) (norm_nonneg _)
      _ = ‖S‖ := by rw [b.orthonormal.1 i]; ring
  have hpow_gt : M < (ev i) ^ (-2 * s) := by
    have hlt := Real.rpow_lt_rpow_of_neg hi_pos hi_lt (by linarith : (-2 * s : ℝ) < 0)
    have hsimp : (M ^ (-(1 / (2 * s)))) ^ (-2 * s) = M := by
      rw [← Real.rpow_mul hM.le]
      have hexp : -(1 / (2 * s)) * (-2 * s) = 1 := by field_simp [hs.ne']
      rw [hexp, Real.rpow_one]
    rwa [hsimp] at hlt
  have hsq_eq : ((ev i) ^ (-s)) ^ 2 = (ev i) ^ (-2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le, Nat.cast_ofNat]
    congr 1
    ring
  rw [hnorm_bi, hsq_eq] at hlow
  have hprod : ‖S‖ + 1 < γ₁ * (ev i) ^ (-2 * s) := by
    have := mul_lt_mul_of_pos_left hpow_gt hγ₁
    have hmulM : γ₁ * M = ‖S‖ + 1 := mul_div_cancel₀ _ hγ₁.ne'
    rwa [hmulM] at this
  linarith

/-- Disproof of the norm comparison `‖h‖_{A^s} ≤ ‖h‖_H` used in Section 3.4 (L741–742):
in infinite dimensions, for every `s > 0` there exists `h ∈ A^s` with `‖h‖_H < ‖h‖_{A^s}`. -/
theorem exists_norm_lt_spectralSpaceNorm [Infinite ι] (hev_pos : ∀ i, 0 < ev i)
    (hev_zero : Tendsto ev cofinite (𝓝 0)) {s : ℝ} (hs : 0 < s) :
    ∃ h ∈ spectralSpaceSubmodule b ev hev_pos s, ‖h‖ < spectralSpaceNorm b ev s h := by
  obtain ⟨i, hi_pos, hi_lt⟩ := exists_eigenvalue_lt hev_pos hev_zero one_pos
  refine ⟨b i, basis_mem_spectralSpaceSubmodule b ev hev_pos s i, ?_⟩
  rw [b.orthonormal.1 i, spectralSpaceNorm_basis b ev hev_pos s i]
  have h1 : (1 : ℝ) ^ (-s) < (ev i) ^ (-s) :=
    Real.rpow_lt_rpow_of_neg hi_pos hi_lt (neg_lt_zero.mpr hs)
  simpa only [Real.one_rpow] using h1

end InfiniteDimObstructions

end Papers.arxiv_2209_03804
