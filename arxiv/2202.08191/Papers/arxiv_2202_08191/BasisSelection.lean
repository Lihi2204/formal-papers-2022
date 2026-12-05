module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Rahm, "Sampling The Lowest Eigenfunction
   to Recover the Potential in a One-Dimensional Schrödinger Equation", arXiv:2202.08191 (v1,
   2022-02-16), https://arxiv.org/abs/2202.08191. Original paper copyright (c) 2022 Rob Rahm,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (CC BY 4.0 Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.Fourier.EndpointCorrection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.Parseval
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Orthonormal Basis Selection, Cosine Truncation, and Concrete $L^2([0, 1])$ Bases

Formalizes the Hilbert-space orthonormal projection and basis selection criterion, Parseval
identities, cosine Fourier truncation estimates and counterexample on $[0, 1]$, and the concrete
trigonometric and Legendre orthonormal families on $L^2([0, 1])$ used in Rob Rahm's inverse
Sturm--Liouville sampling method (`arXiv:2202.08191v1`, 2022-02-16).

## Main declarations

* **Hilbert-space projection and basis selection**:
  `Papers.arxiv_2202_08191.orthoProj`, `Papers.arxiv_2202_08191.orthoProj_eq_self_of_mem`,
  `Papers.arxiv_2202_08191.orthoProj_orthoProj`,
  `Papers.arxiv_2202_08191.inner_sub_orthoProj_eq_zero_of_mem`,
  `Papers.arxiv_2202_08191.inner_sub_orthoProj_ortho`,
  `Papers.arxiv_2202_08191.norm_orthoProj_sq_eq_sum_sq`,
  `Papers.arxiv_2202_08191.norm_sub_orthoProj_sq_add_norm_orthoProj_sq`,
  `Papers.arxiv_2202_08191.norm_sub_orthoProj_sq_eq`,
  `Papers.arxiv_2202_08191.basisSelection_norm_le_iff`,
  `Papers.arxiv_2202_08191.basisSelection_le_iff`,
  `Papers.arxiv_2202_08191.basisSelection_norm_lt_iff`,
  `Papers.arxiv_2202_08191.basisSelection_lt_iff`,
  `Papers.arxiv_2202_08191.norm_sub_orthoProj_le_of_card_eq_of_abs_inner_le`,
  `Papers.arxiv_2202_08191.parseval_norm_sq`, `Papers.arxiv_2202_08191.parseval_sum_sq_eq`,
  `Papers.arxiv_2202_08191.erratum_parseval_unsquared_counterexample`.
* **Cosine Fourier truncation on $[0, 1]$**:
  `Papers.arxiv_2202_08191.cosineHalfMode`, `Papers.arxiv_2202_08191.cosineCoeff01`,
  `Papers.arxiv_2202_08191.cosinePartialSum01`,
  `Papers.arxiv_2202_08191.integral_cosineHalfMode_mul`,
  `Papers.arxiv_2202_08191.cosineCoeff01_cosineHalfMode`,
  `Papers.arxiv_2202_08191.cosinePartialSum01_cosineHalfMode`,
  `Papers.arxiv_2202_08191.erratum_cosineTruncation_counterexample`,
  `Papers.arxiv_2202_08191.sqrt_integral_sub_cosinePartialSum01_le`,
  `Papers.arxiv_2202_08191.sqrt_integral_sub_cosinePartialSum01_le_of_continuousOn`,
  `Papers.arxiv_2202_08191.sqrt_integral_sub_cosinePartialSum01_eq_sharp`.
* **Concrete orthonormal basis families on $L^2([0, 1])$**:
  `Papers.arxiv_2202_08191.toL2Icc01`, `Papers.arxiv_2202_08191.inner_toLp_Icc01`,
  `Papers.arxiv_2202_08191.inner_toL2Icc01`, `Papers.arxiv_2202_08191.norm_sq_toL2Icc01`,
  `Papers.arxiv_2202_08191.orthonormal_toL2Icc01`, `Papers.arxiv_2202_08191.evenCosineUnnorm`,
  `Papers.arxiv_2202_08191.evenCosineMode`,
  `Papers.arxiv_2202_08191.integral_evenCosineMode_mul`,
  `Papers.arxiv_2202_08191.evenCosineModeLp`,
  `Papers.arxiv_2202_08191.orthonormal_evenCosineModeLp`,
  `Papers.arxiv_2202_08191.trigBasisMode`, `Papers.arxiv_2202_08191.integral_trigBasisMode_mul`,
  `Papers.arxiv_2202_08191.trigBasisModeLp`,
  `Papers.arxiv_2202_08191.orthonormal_trigBasisModeLp`,
  `Papers.arxiv_2202_08191.trigBasisHilbertBasis`,
  `Papers.arxiv_2202_08191.shiftedLegendreOrthonormal_one_sub`,
  `Papers.arxiv_2202_08191.shiftedLegendreLp`,
  `Papers.arxiv_2202_08191.orthonormal_shiftedLegendreLp`,
  `Papers.arxiv_2202_08191.shiftedLegendreHilbertBasis`,
  `Papers.arxiv_2202_08191.evenShiftedLegendre`,
  `Papers.arxiv_2202_08191.evenShiftedLegendre_one_sub`,
  `Papers.arxiv_2202_08191.integral_evenShiftedLegendre_mul`,
  `Papers.arxiv_2202_08191.evenShiftedLegendreLp`,
  `Papers.arxiv_2202_08191.orthonormal_evenShiftedLegendreLp`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.08191v1`, 2022-02-16):
* Section 3.1 (line 412) and Section 3.3 Examples 1--2, 4--8 (lines 781--942):
  `Papers.arxiv_2202_08191.evenCosineUnnorm`, `Papers.arxiv_2202_08191.evenCosineMode`,
  `Papers.arxiv_2202_08191.trigBasisMode`, `Papers.arxiv_2202_08191.evenShiftedLegendre`, and
  their
  orthonormal embeddings into `Lp ℝ 2 (volume.restrict (Icc 0 1))`.
* Section 3.2 (lines 627--630): `Papers.arxiv_2202_08191.cosineHalfMode`,
  `Papers.arxiv_2202_08191.cosineCoeff01`,
  `Papers.arxiv_2202_08191.cosinePartialSum01`,
  `Papers.arxiv_2202_08191.integral_cosineHalfMode_mul`,
  `Papers.arxiv_2202_08191.erratum_cosineTruncation_counterexample`, and
  `Papers.arxiv_2202_08191.sqrt_integral_sub_cosinePartialSum01_le`.
* Section 3.2 (lines 663--683) and Section 3.3 Example 8 (lines 924--942):
  `Papers.arxiv_2202_08191.orthoProj`, `Papers.arxiv_2202_08191.basisSelection_le_iff`,
  `Papers.arxiv_2202_08191.basisSelection_lt_iff`,
  `Papers.arxiv_2202_08191.norm_sub_orthoProj_le_of_card_eq_of_abs_inner_le`,
  `Papers.arxiv_2202_08191.parseval_norm_sq`, `Papers.arxiv_2202_08191.parseval_sum_sq_eq`, and
  `Papers.arxiv_2202_08191.erratum_parseval_unsquared_counterexample`.

## Formalization Notes

1. Lines 628--630 (`cosinePartialSum01` truncation): states $\|q - q_N\| \le 1/N$ for cosine
   expansions without any derivative-norm factor $\|q'\|_{L^2(0,1)}/\pi$ or $H^1$ regularity
   hypothesis (and prints $\cos(l\pi k)$ for $\cos(l\pi x)$ on line 628). Refuted for every
   $N \ge 1$ by `q(x) = 2 cos(N π x)` (`erratum_cosineTruncation_counterexample`) and repaired
   sharply by `sqrt_integral_sub_cosinePartialSum01_le`.
2. Line 675 (Parseval identity): omits the square on $\|q\|_{L^2}$ in
   $\|q\|_{L^2} = \sum_{l=1}^{\infty} \langle q, \varphi_l\rangle^2$. Refuted by `q ≡ 2` on
   $[0, 1]$ (`erratum_parseval_unsquared_counterexample`) and repaired by `parseval_norm_sq`
   and `parseval_sum_sq_eq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2202_08191

/-! ### 1. Hilbert-Space Orthonormal Projection & Basis Selection Criterion -/

section HilbertSelection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite-subset orthogonal projection `∑ i ∈ s, ⟪q, φ i⟫_ℝ • φ i` of `q` onto the family `φ`
indexed by `s`. -/
def orthoProj {ι : Type*} (s : Finset ι) (φ : ι → H) (q : H) : H :=
  ∑ i ∈ s, ⟪q, φ i⟫_ℝ • φ i

/-- Definitional equality for `orthoProj`. -/
lemma orthoProj_def {ι : Type*} (s : Finset ι) (φ : ι → H) :
    orthoProj s φ = fun q ↦ ∑ i ∈ s, ⟪q, φ i⟫_ℝ • φ i := rfl

@[grind =]
lemma orthoProj_apply {ι : Type*} (s : Finset ι) (φ : ι → H) (q : H) :
    orthoProj s φ q = ∑ i ∈ s, ⟪q, φ i⟫_ℝ • φ i := rfl

@[simp, grind =]
lemma orthoProj_empty {ι : Type*} (φ : ι → H) (q : H) :
    orthoProj (∅ : Finset ι) φ q = 0 := by simp [orthoProj_apply]

@[simp, grind =]
lemma orthoProj_singleton {ι : Type*} (i : ι) (φ : ι → H) (q : H) :
    orthoProj {i} φ q = ⟪q, φ i⟫_ℝ • φ i := by simp [orthoProj_apply]

lemma orthoProj_insert {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s)
    (φ : ι → H) (q : H) :
    orthoProj (insert i s) φ q = ⟪q, φ i⟫_ℝ • φ i + orthoProj s φ q := by
  simp [orthoProj_apply, Finset.sum_insert hi]

@[simp, grind =]
lemma orthoProj_zero {ι : Type*} (s : Finset ι) (φ : ι → H) :
    orthoProj s φ (0 : H) = 0 := by simp [orthoProj_apply]

lemma orthoProj_add {ι : Type*} (s : Finset ι) (φ : ι → H) (p q : H) :
    orthoProj s φ (p + q) = orthoProj s φ p + orthoProj s φ q := by
  simp [orthoProj_apply, inner_add_left, add_smul, Finset.sum_add_distrib]

lemma orthoProj_sub {ι : Type*} (s : Finset ι) (φ : ι → H) (p q : H) :
    orthoProj s φ (p - q) = orthoProj s φ p - orthoProj s φ q := by
  simp [orthoProj_apply, inner_sub_left, sub_smul, Finset.sum_sub_distrib]

@[simp, grind =]
lemma orthoProj_neg {ι : Type*} (s : Finset ι) (φ : ι → H) (q : H) :
    orthoProj s φ (-q) = -orthoProj s φ q := by
  simp [orthoProj_apply, Finset.sum_neg_distrib]

lemma orthoProj_smul {ι : Type*} (s : Finset ι) (φ : ι → H) (c : ℝ) (q : H) :
    orthoProj s φ (c • q) = c • orthoProj s φ q := by
  simp [orthoProj_apply, real_inner_smul_left, smul_smul, Finset.smul_sum]

/-- `orthoProj s φ` fixes every basis vector `φ i` with `i ∈ s`. -/
theorem orthoProj_eq_self_of_mem {ι : Type*} {s : Finset ι} {φ : ι → H}
    (hφ : Orthonormal ℝ φ) {i : ι} (hi : i ∈ s) : orthoProj s φ (φ i) = φ i := by
  classical
  simp [orthoProj_apply, orthonormal_iff_ite.mp hφ, hi]

/-- Finite orthonormal projection is idempotent. -/
theorem orthoProj_orthoProj {ι : Type*} {s : Finset ι} {φ : ι → H}
    (hφ : Orthonormal ℝ φ) (q : H) : orthoProj s φ (orthoProj s φ q) = orthoProj s φ q := by
  rw [orthoProj_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [real_inner_comm, orthoProj_apply, hφ.inner_right_sum (fun j ↦ ⟪q, φ j⟫_ℝ) hi]

/-- The projection residual `q - orthoProj s φ q` is orthogonal to every basis vector `φ i` with
`i ∈ s`. -/
theorem inner_sub_orthoProj_eq_zero_of_mem {ι : Type*} {s : Finset ι} {φ : ι → H}
    (hφ : Orthonormal ℝ φ) (q : H) {i : ι} (hi : i ∈ s) :
    ⟪q - orthoProj s φ q, φ i⟫_ℝ = 0 := by
  rw [inner_sub_left, orthoProj_apply, hφ.inner_left_sum (fun j ↦ ⟪q, φ j⟫_ℝ) hi]
  simp

/-- The projection residual `q - orthoProj s φ q` is orthogonal to `orthoProj s φ q`. -/
theorem inner_sub_orthoProj_ortho {ι : Type*} {s : Finset ι} {φ : ι → H}
    (hφ : Orthonormal ℝ φ) (q : H) :
    ⟪q - orthoProj s φ q, orthoProj s φ q⟫_ℝ = 0 := by
  nth_rw 2 [orthoProj_apply]
  rw [inner_sum]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [inner_smul_right, inner_sub_orthoProj_eq_zero_of_mem hφ q hi, mul_zero]

/-- **Squared norm of finite orthonormal projection**:
`‖orthoProj s φ q‖ ^ 2 = ∑ i ∈ s, ⟪q, φ i⟫_ℝ ^ 2`. -/
theorem norm_orthoProj_sq_eq_sum_sq {ι : Type*} {s : Finset ι} {φ : ι → H}
    (hφ : Orthonormal ℝ φ) (q : H) :
    ‖orthoProj s φ q‖ ^ 2 = ∑ i ∈ s, ⟪q, φ i⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, orthoProj_apply, hφ.inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

/-- **Pythagorean identity for finite orthonormal projection**:
`‖q - orthoProj s φ q‖ ^ 2 + ‖orthoProj s φ q‖ ^ 2 = ‖q‖ ^ 2`. -/
theorem norm_sub_orthoProj_sq_add_norm_orthoProj_sq {ι : Type*} {s : Finset ι} {φ : ι → H}
    (hφ : Orthonormal ℝ φ) (q : H) :
    ‖q - orthoProj s φ q‖ ^ 2 + ‖orthoProj s φ q‖ ^ 2 = ‖q‖ ^ 2 := by
  have hpy := norm_add_sq_real (q - orthoProj s φ q) (orthoProj s φ q)
  rw [sub_add_cancel, inner_sub_orthoProj_ortho hφ q, mul_zero, add_zero] at hpy
  exact hpy.symm

/-- Exact squared residual norm `‖q - orthoProj s φ q‖ ^ 2 = ‖q‖ ^ 2 - ∑ i ∈ s, ⟪q, φ i⟫_ℝ ^ 2`. -/
theorem norm_sub_orthoProj_sq_eq {ι : Type*} {s : Finset ι} {φ : ι → H}
    (hφ : Orthonormal ℝ φ) (q : H) :
    ‖q - orthoProj s φ q‖ ^ 2 = ‖q‖ ^ 2 - ∑ i ∈ s, ⟪q, φ i⟫_ℝ ^ 2 := by
  linarith [norm_sub_orthoProj_sq_add_norm_orthoProj_sq (s := s) hφ q,
    norm_orthoProj_sq_eq_sum_sq (s := s) hφ q]

/-- **Basis Selection Criterion (norm comparison)**: between two finite orthonormal projections,
`orthoProj s₁ φ q` is closer to `q` in norm if and only if its norm is larger. -/
theorem basisSelection_norm_le_iff {ι₁ ι₂ : Type*} {φ : ι₁ → H} {ψ : ι₂ → H}
    (hφ : Orthonormal ℝ φ) (hψ : Orthonormal ℝ ψ) (s₁ : Finset ι₁) (s₂ : Finset ι₂) (q : H) :
    ‖q - orthoProj s₁ φ q‖ ≤ ‖q - orthoProj s₂ ψ q‖ ↔
      ‖orthoProj s₂ ψ q‖ ≤ ‖orthoProj s₁ φ q‖ := by
  have h1 := norm_sub_orthoProj_sq_add_norm_orthoProj_sq hφ (s := s₁) q
  have h2 := norm_sub_orthoProj_sq_add_norm_orthoProj_sq hψ (s := s₂) q
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h <;> linarith

/-- **Basis Selection Criterion (sum-of-squares comparison)**: between two finite orthonormal
projections, `orthoProj s₁ φ q` is closer to `q` if and only if it captures a larger sum of
squared inner products. -/
theorem basisSelection_le_iff {ι₁ ι₂ : Type*} {φ : ι₁ → H} {ψ : ι₂ → H}
    (hφ : Orthonormal ℝ φ) (hψ : Orthonormal ℝ ψ) (s₁ : Finset ι₁) (s₂ : Finset ι₂) (q : H) :
    ‖q - orthoProj s₁ φ q‖ ≤ ‖q - orthoProj s₂ ψ q‖ ↔
      ∑ i ∈ s₂, ⟪q, ψ i⟫_ℝ ^ 2 ≤ ∑ j ∈ s₁, ⟪q, φ j⟫_ℝ ^ 2 := by
  rw [basisSelection_norm_le_iff hφ hψ s₁ s₂ q, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_orthoProj_sq_eq_sum_sq hφ q, norm_orthoProj_sq_eq_sum_sq hψ q]

/-- **Basis Selection Criterion (strict norm comparison)**: `orthoProj s₁ φ q` is strictly closer
to `q` in norm if and only if its norm is strictly larger. -/
theorem basisSelection_norm_lt_iff {ι₁ ι₂ : Type*} {φ : ι₁ → H} {ψ : ι₂ → H}
    (hφ : Orthonormal ℝ φ) (hψ : Orthonormal ℝ ψ) (s₁ : Finset ι₁) (s₂ : Finset ι₂) (q : H) :
    ‖q - orthoProj s₁ φ q‖ < ‖q - orthoProj s₂ ψ q‖ ↔
      ‖orthoProj s₂ ψ q‖ < ‖orthoProj s₁ φ q‖ := by
  have h1 := norm_sub_orthoProj_sq_add_norm_orthoProj_sq hφ (s := s₁) q
  have h2 := norm_sub_orthoProj_sq_add_norm_orthoProj_sq hψ (s := s₂) q
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h <;> linarith

/-- **Basis Selection Criterion (strict sum-of-squares comparison)**: `orthoProj s₁ φ q` is
strictly closer to `q` if and only if it captures a strictly larger sum of squared inner
products. -/
theorem basisSelection_lt_iff {ι₁ ι₂ : Type*} {φ : ι₁ → H} {ψ : ι₂ → H}
    (hφ : Orthonormal ℝ φ) (hψ : Orthonormal ℝ ψ) (s₁ : Finset ι₁) (s₂ : Finset ι₂) (q : H) :
    ‖q - orthoProj s₁ φ q‖ < ‖q - orthoProj s₂ ψ q‖ ↔
      ∑ i ∈ s₂, ⟪q, ψ i⟫_ℝ ^ 2 < ∑ j ∈ s₁, ⟪q, φ j⟫_ℝ ^ 2 := by
  rw [basisSelection_norm_lt_iff hφ hψ s₁ s₂ q, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_orthoProj_sq_eq_sum_sq hφ q, norm_orthoProj_sq_eq_sum_sq hψ q]

/-- **Optimal $K$-term subset selection**: among `K`-element subsets of an orthonormal family `φ`,
a subset `S` whose replacement indices dominate those of `T` in coefficient magnitude yields a
smaller approximation error `‖q - orthoProj S φ q‖ ≤ ‖q - orthoProj T φ q‖`. -/
theorem norm_sub_orthoProj_le_of_card_eq_of_abs_inner_le {ι : Type*} [DecidableEq ι]
    {φ : ι → H} (hφ : Orthonormal ℝ φ) {S T : Finset ι} (hcard : S.card = T.card) (q : H)
    (hle : ∀ i ∈ S \ T, ∀ j ∈ T \ S, |⟪q, φ j⟫_ℝ| ≤ |⟪q, φ i⟫_ℝ|) :
    ‖q - orthoProj S φ q‖ ≤ ‖q - orthoProj T φ q‖ := by
  rw [basisSelection_le_iff hφ hφ S T q]
  have hS_split : ∑ i ∈ S, ⟪q, φ i⟫_ℝ ^ 2 =
      ∑ i ∈ S ∩ T, ⟪q, φ i⟫_ℝ ^ 2 + ∑ i ∈ S \ T, ⟪q, φ i⟫_ℝ ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T)),
      Finset.sdiff_inter_self_left, add_comm]
  have hTS : T \ (S ∩ T) = T \ S := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hT_split : ∑ j ∈ T, ⟪q, φ j⟫_ℝ ^ 2 =
      ∑ j ∈ S ∩ T, ⟪q, φ j⟫_ℝ ^ 2 + ∑ j ∈ T \ S, ⟪q, φ j⟫_ℝ ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := S) (s₂ := T)), hTS, add_comm]
  have hcard_diff : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  rw [hS_split, hT_split]
  refine add_le_add le_rfl ?_
  rcases Nat.eq_zero_or_pos (S \ T).card with h0 | hpos
  · have hS0 : S \ T = ∅ := Finset.card_eq_zero.mp h0
    have hT0 : T \ S = ∅ := Finset.card_eq_zero.mp (hcard_diff ▸ h0)
    rw [hS0, hT0]
  · have hsum : ∑ j ∈ T \ S, ∑ i ∈ S \ T, ⟪q, φ j⟫_ℝ ^ 2 ≤
        ∑ j ∈ T \ S, ∑ i ∈ S \ T, ⟪q, φ i⟫_ℝ ^ 2 :=
      Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦ by
        rw [← sq_abs, ← sq_abs (⟪q, φ i⟫_ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hle i hi j hj) 2
    have hdouble : ((S \ T).card : ℝ) * ∑ j ∈ T \ S, ⟪q, φ j⟫_ℝ ^ 2 ≤
        ((T \ S).card : ℝ) * ∑ i ∈ S \ T, ⟪q, φ i⟫_ℝ ^ 2 := by
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_comm] using
        hsum.trans_eq (by rw [Finset.sum_comm]; simp [Finset.sum_const, nsmul_eq_mul, mul_comm])
    rw [← hcard_diff] at hdouble
    exact le_of_mul_le_mul_left hdouble (Nat.cast_pos.mpr hpos)

/-- **Parseval's identity in norm-square form** for a real `HilbertBasis`:
`∑' i, ⟪q, b i⟫_ℝ ^ 2 = ‖q‖ ^ 2`. -/
theorem parseval_norm_sq {ι : Type*} (b : HilbertBasis ι ℝ H) (q : H) :
    ∑' i, ⟪q, b i⟫_ℝ ^ 2 = ‖q‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using b.tsum_norm_sq_inner q

/-- Two real Hilbert bases of `H` have equal Parseval sums of squared inner products. -/
theorem parseval_sum_sq_eq {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℝ H)
    (b₂ : HilbertBasis ι₂ ℝ H) (q : H) :
    ∑' i, ⟪q, b₁ i⟫_ℝ ^ 2 = ∑' j, ⟪q, b₂ j⟫_ℝ ^ 2 := by
  rw [parseval_norm_sq b₁ q, parseval_norm_sq b₂ q]

end HilbertSelection

/-! ### 2. $L^2([0, 1])$ Embedding Helper and Parseval Missing-Square Counterexample -/

section L2Icc01

private lemma coeFn_finset_sum_smul {μ : Measure ℝ} (s : Finset ℕ) (c : ℕ → ℝ)
    (b : ℕ → Lp ℝ 2 μ) (φ : ℕ → ℝ → ℝ) (hb : ∀ i, ⇑(b i) =ᵐ[μ] φ i) :
    ((∑ i ∈ s, c i • b i : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦ by simpa using hx
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (c a • b a) (∑ i ∈ s, c i • b i),
      Lp.coeFn_smul (c a) (b a), hb a, ih] with x hadd hsmul ha ihx
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, ha, ihx, smul_eq_mul]

private lemma setIntegral_Icc01_eq_interval (g : ℝ → ℝ) :
    ∫ x in Icc (0 : ℝ) 1, g x = ∫ x in (0 : ℝ)..1, g x := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, intervalIntegral.integral_of_le zero_le_one]

/-- Every function continuous on `[0, 1]` belongs to `L²(volume.restrict (Icc 0 1))`. -/
theorem memLp_Icc01_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  exact (hf.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc
    Subset.rfl).mono_exponent le_top

/-- Embeds a function continuous on `[0, 1]` into `Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
def toL2Icc01 (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_Icc01_of_continuousOn hf).toLp f

/-- Almost-everywhere representative of `toL2Icc01 f hf`. -/
theorem coeFn_toL2Icc01 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ⇑(toL2Icc01 f hf) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f :=
  MemLp.coeFn_toLp _

/-- Inner product of two `MemLp` elements on `[0, 1]` as an interval integral over `0..1`. -/
theorem inner_toLp_Icc01 {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x ↦ ⟪hf.toLp f x, hg.toLp g x⟫_ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x ↦ f x * g x := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, setIntegral_Icc01_eq_interval]

/-- Inner product of two `toL2Icc01` embeddings as an interval integral over `0..1`. -/
theorem inner_toL2Icc01 {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ⟪toL2Icc01 f hf, toL2Icc01 g hg⟫_ℝ = ∫ x in (0 : ℝ)..1, f x * g x :=
  inner_toLp_Icc01 (memLp_Icc01_of_continuousOn hf) (memLp_Icc01_of_continuousOn hg)

/-- Squared $L^2([0, 1])$ norm of `toL2Icc01 f hf` as an interval integral. -/
theorem norm_sq_toL2Icc01 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ‖toL2Icc01 f hf‖ ^ 2 = ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toL2Icc01 hf hf]
  exact intervalIntegral.integral_congr fun x _ ↦ (sq (f x)).symm

/-- Any family of continuous functions on `[0, 1]` satisfying the Kronecker-delta integral
relation embeds into an `Orthonormal ℝ` family in `Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
theorem orthonormal_toL2Icc01 {ι : Type*} [DecidableEq ι] {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, ContinuousOn (φ i) (Icc (0 : ℝ) 1))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..1, φ i x * φ j x = if i = j then 1 else 0) :
    Orthonormal ℝ (fun i ↦ toL2Icc01 (φ i) (hφ i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_toL2Icc01 (hφ i) (hφ j), horth i j]

/-- **Counterexample to the unsquared Parseval formula**: on `Lp ℝ 2 (volume.restrict (Icc 0 1))`
with constant potential `q ≡ 2`, one has `‖q‖ = 2 ≠ 4 = ‖q‖ ^ 2`, and both the Parseval sum
for any Hilbert basis and the squared-coefficient sum for any orthonormal family containing the
unit constant function `1` equal `4 ≠ ‖q‖`. -/
theorem erratum_parseval_unsquared_counterexample :
    ∃ q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)),
      (q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ (2 : ℝ)) ∧
      ‖q‖ = 2 ∧
      ‖q‖ ^ 2 = 4 ∧
      (∀ {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))),
        ∑' i, ⟪q, b i⟫_ℝ ^ 2 = 4 ∧ ∑' i, ⟪q, b i⟫_ℝ ^ 2 ≠ ‖q‖) ∧
      (∀ {ι : Type*} {φ : ι → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))},
        Orthonormal ℝ φ →
        (∃ i₀, φ i₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ (1 : ℝ)) →
        ∑' i, ⟪q, φ i⟫_ℝ ^ 2 = 4 ∧ ∑' i, ⟪q, φ i⟫_ℝ ^ 2 ≠ ‖q‖) := by
  let q := toL2Icc01 (fun _ : ℝ ↦ (2 : ℝ)) continuousOn_const
  have hq_ae : q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ (2 : ℝ) :=
    coeFn_toL2Icc01 continuousOn_const
  have hq_sq : ‖q‖ ^ 2 = 4 := by
    rw [norm_sq_toL2Icc01 continuousOn_const]
    norm_num
  have hq_norm : ‖q‖ = 2 :=
    (sq_eq_sq₀ (norm_nonneg q) (by norm_num)).mp (hq_sq.trans (by norm_num))
  refine ⟨q, hq_ae, hq_norm, hq_sq, ?_, ?_⟩
  · intro ι b
    have hpar : ∑' i, ⟪q, b i⟫_ℝ ^ 2 = 4 := by rw [parseval_norm_sq b q, hq_sq]
    exact ⟨hpar, by rw [hpar, hq_norm]; norm_num⟩
  · intro ι φ hφ ⟨i₀, hi₀⟩
    have hinner0 : ⟪q, φ i₀⟫_ℝ = 2 := by
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun x ↦ ⟪q x, φ i₀ x⟫_ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun _ ↦ (2 : ℝ) := by
        filter_upwards [hq_ae, hi₀] with x hqx hx1
        rw [hqx, hx1, RCLike.inner_apply, conj_trivial, one_mul]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul]
      simp [Real.volume_real_Icc]
    have hsumm : Summable fun i ↦ ⟪q, φ i⟫_ℝ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using hφ.inner_products_summable q
    have hge : 4 ≤ ∑' i, ⟪q, φ i⟫_ℝ ^ 2 :=
      (by rw [hinner0]; norm_num : (4 : ℝ) = ⟪q, φ i₀⟫_ℝ ^ 2).trans_le
        (hsumm.le_tsum i₀ fun _ _ ↦ sq_nonneg _)
    have hle : ∑' i, ⟪q, φ i⟫_ℝ ^ 2 ≤ 4 := by
      simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm, hq_sq] using
        hφ.tsum_inner_products_le q
    have heq : ∑' i, ⟪q, φ i⟫_ℝ ^ 2 = 4 := le_antisymm hle hge
    exact ⟨heq, by rw [heq, hq_norm]; norm_num⟩

end L2Icc01

/-! ### 3. Cosine Fourier Truncation Bound on `[0, 1]` -/

section CosineTruncation

/-- Unnormalized half-period cosine mode `cos(l π x)` on `[0, 1]`. -/
def cosineHalfMode (l : ℕ) (x : ℝ) : ℝ :=
  Real.cos (l * Real.pi * x)

/-- Definitional equality for `cosineHalfMode`. -/
lemma cosineHalfMode_def (l : ℕ) :
    cosineHalfMode l = fun x ↦ Real.cos (l * Real.pi * x) := rfl

@[grind =]
lemma cosineHalfMode_apply (l : ℕ) (x : ℝ) :
    cosineHalfMode l x = Real.cos (l * Real.pi * x) := rfl

@[simp, grind =]
lemma cosineHalfMode_zero (x : ℝ) : cosineHalfMode 0 x = 1 := by simp [cosineHalfMode_apply]

@[fun_prop]
lemma continuous_cosineHalfMode (l : ℕ) : Continuous (cosineHalfMode l) := by
  rw [cosineHalfMode_def]; fun_prop

/-- Cosine Fourier coefficient `a_l(f) = 2 ∫₀¹ f(x) cos(l π x) dx` on `[0, 1]`. -/
def cosineCoeff01 (f : ℝ → ℝ) (l : ℕ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..1, f x * cosineHalfMode l x

/-- Definitional equality for `cosineCoeff01`. -/
lemma cosineCoeff01_def (f : ℝ → ℝ) (l : ℕ) :
    cosineCoeff01 f l = 2 * ∫ x in (0 : ℝ)..1, f x * cosineHalfMode l x := rfl

@[simp, grind =]
lemma cosineCoeff01_zero_fun (l : ℕ) : cosineCoeff01 0 l = 0 := by simp [cosineCoeff01_def]

lemma cosineCoeff01_zero_index (f : ℝ → ℝ) :
    cosineCoeff01 f 0 = 2 * ∫ x in (0 : ℝ)..1, f x := by simp [cosineCoeff01_def]

lemma cosineCoeff01_smul (c : ℝ) (f : ℝ → ℝ) (l : ℕ) :
    cosineCoeff01 (fun x ↦ c * f x) l = c * cosineCoeff01 f l := by
  simp only [cosineCoeff01_def, mul_assoc, intervalIntegral.integral_const_mul]; ring

lemma cosineCoeff01_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (l : ℕ) :
    cosineCoeff01 (fun x ↦ f x + g x) l = cosineCoeff01 f l + cosineCoeff01 g l := by
  simp only [cosineCoeff01_def, add_mul]
  rw [intervalIntegral.integral_add (hf.mul_continuousOn (continuous_cosineHalfMode l).continuousOn)
    (hg.mul_continuousOn (continuous_cosineHalfMode l).continuousOn), mul_add]

lemma cosineCoeff01_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (l : ℕ) :
    cosineCoeff01 (fun x ↦ f x - g x) l = cosineCoeff01 f l - cosineCoeff01 g l := by
  simp only [cosineCoeff01_def, sub_mul]
  rw [intervalIntegral.integral_sub (hf.mul_continuousOn (continuous_cosineHalfMode l).continuousOn)
    (hg.mul_continuousOn (continuous_cosineHalfMode l).continuousOn), mul_sub]

lemma cosineCoeff01_congr_ae {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g) (l : ℕ) :
    cosineCoeff01 f l = cosineCoeff01 g l := by
  rw [cosineCoeff01_def, cosineCoeff01_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact congr_arg (2 * ·) (integral_congr_ae (by filter_upwards [h] with x hx; rw [hx]))

/-- `N`-term cosine Fourier partial sum on `[0, 1]`:
`q_N(x) = a₀/2 + ∑_{l=1}^{N-1} a_l cos(l π x)` for `N ≥ 1`, and `0` for `N = 0`. -/
def cosinePartialSum01 (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if N = 0 then 0 else
    cosineCoeff01 f 0 / 2 + ∑ l ∈ Finset.Icc 1 (N - 1), cosineCoeff01 f l * cosineHalfMode l x

/-- Definitional equality for `cosinePartialSum01`. -/
lemma cosinePartialSum01_def (f : ℝ → ℝ) (N : ℕ) :
    cosinePartialSum01 f N = fun x ↦
      if N = 0 then 0 else
        cosineCoeff01 f 0 / 2 +
          ∑ l ∈ Finset.Icc 1 (N - 1), cosineCoeff01 f l * cosineHalfMode l x := rfl

@[grind =]
lemma cosinePartialSum01_apply (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    cosinePartialSum01 f N x =
      if N = 0 then 0 else
        cosineCoeff01 f 0 / 2 +
          ∑ l ∈ Finset.Icc 1 (N - 1), cosineCoeff01 f l * cosineHalfMode l x := rfl

@[simp, grind =]
lemma cosinePartialSum01_zero (f : ℝ → ℝ) (x : ℝ) : cosinePartialSum01 f 0 x = 0 := by
  simp [cosinePartialSum01_apply]

/-- `1`-term cosine partial sum equals the half-mean `a₀ / 2`. -/
lemma cosinePartialSum01_one (f : ℝ → ℝ) (x : ℝ) :
    cosinePartialSum01 f 1 x = cosineCoeff01 f 0 / 2 := by simp [cosinePartialSum01_apply]

/-- Inductive step for `cosinePartialSum01` (`N ≥ 1`). -/
lemma cosinePartialSum01_succ {N : ℕ} (hN : 1 ≤ N) (f : ℝ → ℝ) (x : ℝ) :
    cosinePartialSum01 f (N + 1) x =
      cosinePartialSum01 f N x + cosineCoeff01 f N * cosineHalfMode N x := by
  have hN0 : N ≠ 0 := by omega
  rw [cosinePartialSum01_apply, ite_eq_right (Nat.succ_ne_zero N),
    cosinePartialSum01_apply, ite_eq_right hN0, Nat.add_sub_cancel]
  have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring

@[simp, grind =]
lemma cosinePartialSum01_zero_fun (N : ℕ) (x : ℝ) : cosinePartialSum01 0 N x = 0 := by
  by_cases hN : N = 0 <;> simp [cosinePartialSum01_apply, hN]

lemma cosinePartialSum01_smul (c : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    cosinePartialSum01 (fun t ↦ c * f t) N x = c * cosinePartialSum01 f N x := by
  by_cases hN : N = 0
  · simp [hN]
  · simp only [cosinePartialSum01_apply, ite_eq_right hN, cosineCoeff01_smul, mul_assoc,
      ← Finset.mul_sum]
    ring

@[fun_prop]
lemma continuous_cosinePartialSum01 (f : ℝ → ℝ) (N : ℕ) : Continuous (cosinePartialSum01 f N) := by
  rw [cosinePartialSum01_def]
  split_ifs <;> fun_prop

/-- Orthogonality of `cosineHalfMode` on `[0, 1]`:
`∫₀¹ cos(m π x) cos(n π x) dx` is `1` when `m = n = 0`, `1/2` when `m = n ≥ 1`, and `0`
otherwise. -/
theorem integral_cosineHalfMode_mul (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, cosineHalfMode m x * cosineHalfMode n x =
      if m = n then (if m = 0 then 1 else 1 / 2) else 0 := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun θ ↦ TauCeti.chebyshevCosine m θ * TauCeti.chebyshevCosine n θ) Real.pi_ne_zero
    (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have hfun : (fun x ↦ cosineHalfMode m x * cosineHalfMode n x) =
      fun x ↦ TauCeti.chebyshevCosine m (Real.pi * x) *
        TauCeti.chebyshevCosine n (Real.pi * x) := by
    ext x
    simp only [cosineHalfMode_apply, TauCeti.chebyshevCosine_def]
    ring_nf
  rw [hfun, hsub, TauCeti.integral_chebyshevCosine_mul_chebyshevCosine_eq_ite]
  split_ifs with hmn hm0
  · subst hmn hm0; simp [field]
  · subst hmn; simp [TauCeti.chebyshevTNormSq_of_ne_zero hm0, field]
  · simp

/-- Cosine Fourier coefficients of a single `cosineHalfMode`. -/
@[simp]
theorem cosineCoeff01_cosineHalfMode (m l : ℕ) :
    cosineCoeff01 (cosineHalfMode m) l = if m = l then (if m = 0 then 2 else 1) else 0 := by
  rw [cosineCoeff01_def, integral_cosineHalfMode_mul]
  split_ifs <;> ring

/-- Cosine partial sums of a single `cosineHalfMode`. -/
theorem cosinePartialSum01_cosineHalfMode (m N : ℕ) (x : ℝ) :
    cosinePartialSum01 (cosineHalfMode m) N x = if m < N then cosineHalfMode m x else 0 := by
  by_cases hN : N = 0
  · subst hN; simp
  · rw [cosinePartialSum01_apply, ite_eq_right hN]
    simp_rw [cosineCoeff01_cosineHalfMode]
    by_cases hm0 : m = 0
    · subst hm0
      have hpos : 0 < N := Nat.pos_of_ne_zero hN
      have hsum0 : ∑ l ∈ Finset.Icc 1 (N - 1),
          (if (0 : ℕ) = l then (if (0 : ℕ) = 0 then (2 : ℝ) else 1) else 0) *
            cosineHalfMode l x = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have := (Finset.mem_Icc.mp hl).1
          simp [show (0 : ℕ) ≠ l by omega]
      rw [ite_eq_left hpos, hsum0]; simp
    · simp only [hm0, ↓reduceIte, zero_div, zero_add]
      by_cases hmN : m < N
      · rw [ite_eq_left hmN, Finset.sum_eq_single m
          (fun l _ hlm ↦ by simp [Ne.symm hlm])
          (fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, by omega⟩) hm)]
        simp
      · rw [ite_eq_right hmN]
        exact Finset.sum_eq_zero fun l hl ↦ by
          have := (Finset.mem_Icc.mp hl).2
          simp [show m ≠ l by omega]

/-- **Cosine truncation counterexample**: for every `N ≥ 1`, the smooth mean-zero potential
`q(x) = 2 cos(N π x)` has zero `N`-term cosine partial sum and $L^2([0, 1])$ truncation error
`√2 > 1 / N`. -/
theorem erratum_cosineTruncation_counterexample {N : ℕ} (hN : 1 ≤ N) :
    let q : ℝ → ℝ := fun x ↦ 2 * Real.cos (N * Real.pi * x)
    ContDiff ℝ ⊤ q ∧
      (∫ x in (0 : ℝ)..1, q x = 0) ∧
      cosinePartialSum01 q N = 0 ∧
      Real.sqrt (∫ x in (0 : ℝ)..1, (q x - cosinePartialSum01 q N x) ^ 2) = Real.sqrt 2 ∧
      1 / (N : ℝ) < Real.sqrt (∫ x in (0 : ℝ)..1, (q x - cosinePartialSum01 q N x) ^ 2) := by
  intro q
  have hq_mode : q = fun x ↦ 2 * cosineHalfMode N x := rfl
  have hcont : ContDiff ℝ ⊤ q :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hmean : ∫ x in (0 : ℝ)..1, q x = 0 := by
    rw [hq_mode, intervalIntegral.integral_const_mul]
    have h0 := integral_cosineHalfMode_mul N 0
    simp only [cosineHalfMode_zero, mul_one, show N ≠ 0 by omega, ↓reduceIte] at h0
    rw [h0, mul_zero]
  have hpart : cosinePartialSum01 q N = 0 := by
    ext x
    rw [hq_mode, cosinePartialSum01_smul, cosinePartialSum01_cosineHalfMode,
      ite_eq_right (lt_irrefl N), mul_zero, Pi.zero_apply]
  have herr :
      Real.sqrt (∫ x in (0 : ℝ)..1, (q x - cosinePartialSum01 q N x) ^ 2) = Real.sqrt 2 := by
    rw [hpart]
    have hsq : ∫ x in (0 : ℝ)..1, (q x - (0 : ℝ → ℝ) x) ^ 2 = 2 := by
      have heq : (fun x ↦ (q x - (0 : ℝ → ℝ) x) ^ 2) =
          fun x ↦ 4 * (cosineHalfMode N x * cosineHalfMode N x) := by
        ext x; simp only [Pi.zero_apply, sub_zero, hq_mode]; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_cosineHalfMode_mul]
      simp [show N ≠ 0 by omega]; norm_num
    rw [hsq]
  have hlt : 1 / (N : ℝ) < Real.sqrt 2 := by
    have h1N : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)
    have h1lt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact lt_of_le_of_lt h1N h1lt
  exact ⟨hcont, hmean, hpart, herr, herr ▸ hlt⟩

private def sineHalfMode (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)

private lemma continuous_sineHalfMode (k : ℕ) : Continuous (sineHalfMode k) := by
  rw [show sineHalfMode k = fun x ↦ Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)
    from rfl]
  fun_prop

private lemma integral_sineHalfMode_mul (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, sineHalfMode m x * sineHalfMode n x = if m = n then 1 else 0 := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun θ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)) Real.pi_ne_zero
    (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have hfun : (fun x ↦ sineHalfMode m x * sineHalfMode n x) =
      fun x ↦ 2 * (Real.sin (((m : ℝ) + 1) * (Real.pi * x)) *
        Real.sin (((n : ℝ) + 1) * (Real.pi * x))) := by
    ext x
    simp only [sineHalfMode, Nat.cast_add, Nat.cast_one]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num), mul_assoc, mul_assoc]
  rw [hfun, intervalIntegral.integral_const_mul, hsub, ← mul_assoc, ← div_eq_mul_inv,
    TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ]

private noncomputable def sineHalfModeLp (k : ℕ) :
    Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  toL2Icc01 (sineHalfMode k) (continuous_sineHalfMode k).continuousOn

private lemma orthonormal_sineHalfModeLp : Orthonormal ℝ sineHalfModeLp :=
  orthonormal_toL2Icc01 (fun k ↦ (continuous_sineHalfMode k).continuousOn)
    integral_sineHalfMode_mul

private lemma cosineCoeff01_eq_ibp {q q' : ℝ → ℝ}
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q (q' t) t)
    (hq' : IntervalIntegrable q' volume 0 1) {l : ℕ} (hl : 1 ≤ l) :
    cosineCoeff01 q l =
      -(2 / ((l : ℝ) * Real.pi)) * ∫ x in (0 : ℝ)..1, q' x * Real.sin (l * Real.pi * x) := by
  have hlpi : (l : ℝ) * Real.pi ≠ 0 := by positivity
  have hsin_d : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin (l * Real.pi * t) / (l * Real.pi))
        (cosineHalfMode l x) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t ↦ (l : ℝ) * Real.pi * t) ((l : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((l : ℝ) * Real.pi)
    refine (((Real.hasDerivAt_sin _).comp x hlin).div_const _).congr_deriv ?_
    rw [cosineHalfMode_apply]
    field_simp [hlpi]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hq t (by rwa [uIcc_of_le zero_le_one] at ht)) hsin_d hq'
    ((continuous_cosineHalfMode l).intervalIntegrable 0 1)
  have h1 : Real.sin ((l : ℝ) * Real.pi * 1) = 0 := by
    simpa only [mul_one] using Real.sin_nat_mul_pi l
  have h0 : Real.sin ((l : ℝ) * Real.pi * 0) = 0 := by simp
  rw [h1, h0, zero_div, mul_zero, mul_zero, sub_self] at hibp
  have hsplit : ∫ x in (0 : ℝ)..1, q' x * (Real.sin (l * Real.pi * x) / (l * Real.pi)) =
      (l * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..1, q' x * Real.sin (l * Real.pi * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hsplit] at hibp
  rw [cosineCoeff01_def]
  have hmul : ∫ x in (0 : ℝ)..1, q x * cosineHalfMode l x =
      -((l * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..1, q' x * Real.sin (l * Real.pi * x)) := by
    linarith
  rw [hmul]; ring

private lemma chebyshev_inner_cosineHalf {q : ℝ → ℝ} (hq_cont : ContinuousOn q (Icc (0 : ℝ) 1)) :
    let F : ℝ → ℝ := fun θ ↦ q (θ / Real.pi)
    ∃ hF_mem : MemLp F 2 TauCeti.chebyshevAngleMeasure,
      let F_Lp := hF_mem.toLp F
      let b := TauCeti.chebyshevCosineHilbertBasis ℝ
      ⟪F_Lp, b 0⟫_ℝ = Real.sqrt Real.pi * (cosineCoeff01 q 0 / 2) ∧
      (∀ {l : ℕ}, l ≠ 0 → ⟪F_Lp, b l⟫_ℝ = Real.sqrt (Real.pi / 2) * cosineCoeff01 q l) := by
  intro F
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) Real.pi) :=
    hq_cont.comp (continuous_id.div_const Real.pi).continuousOn fun θ hθ ↦
      ⟨div_nonneg hθ.1 Real.pi_pos.le, (div_le_one Real.pi_pos).mpr hθ.2⟩
  have hF_mem : MemLp F 2 TauCeti.chebyshevAngleMeasure := by
    rw [TauCeti.chebyshevAngleMeasure_def]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) Real.pi)) :=
      isFiniteMeasure_restrict.2 (by simp)
    exact (hF_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top
  have hb_repr (l : ℕ) :
      ⟪hF_mem.toLp F, TauCeti.chebyshevCosineHilbertBasis ℝ l⟫_ℝ =
        Real.pi * ∫ x in (0 : ℝ)..1,
          TauCeti.normalizedChebyshevCosine l (Real.pi * x) * q x := by
    rw [real_inner_comm, ← (TauCeti.chebyshevCosineHilbertBasis ℝ).repr_apply_apply,
      TauCeti.chebyshevCosineHilbertBasis_repr_apply]
    have hae :
        (fun θ ↦ (algebraMap ℝ ℝ) (TauCeti.normalizedChebyshevCosine l θ) *
            (hF_mem.toLp F) θ) =ᵐ[TauCeti.chebyshevAngleMeasure]
          fun θ ↦ TauCeti.normalizedChebyshevCosine l θ * F θ := by
      filter_upwards [hF_mem.coeFn_toLp] with θ hθ; simp [hθ]
    rw [integral_congr_ae hae, TauCeti.integral_chebyshevAngleMeasure]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun θ ↦ TauCeti.normalizedChebyshevCosine l θ * F θ) Real.pi_ne_zero
      (a := (0 : ℝ)) (b := 1)
    have hF_eval (x : ℝ) : F (Real.pi * x) = q x := by
      dsimp [F]; rw [mul_div_cancel_left₀ _ Real.pi_ne_zero]
    simp only [mul_zero, mul_one, smul_eq_mul, hF_eval] at hsub
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  refine ⟨hF_mem, ?_, ?_⟩
  · rw [hb_repr 0]
    simp only [TauCeti.normalizedChebyshevCosine_zero, one_div, cosineCoeff01_zero_index]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc]
    have hpi : Real.pi * (Real.sqrt Real.pi)⁻¹ = Real.sqrt Real.pi := by
      field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]; rw [Real.sq_sqrt Real.pi_pos.le]
    rw [hpi]; ring
  · intro l hl
    rw [hb_repr l]
    have heq : (fun x ↦ TauCeti.normalizedChebyshevCosine l (Real.pi * x) * q x) =
        fun x ↦ (Real.sqrt (Real.pi / 2))⁻¹ * (q x * cosineHalfMode l x) := by
      ext x
      rw [TauCeti.normalizedChebyshevCosine_of_ne_zero hl, cosineHalfMode_apply, div_eq_mul_inv]
      ring_nf
    rw [heq, intervalIntegral.integral_const_mul, cosineCoeff01_def]
    have hpi : Real.pi * (Real.sqrt (Real.pi / 2))⁻¹ = 2 * Real.sqrt (Real.pi / 2) := by
      have hpos : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
      field_simp [Real.sqrt_ne_zero'.mpr hpos]; rw [Real.sq_sqrt hpos.le]; ring
    rw [← mul_assoc, hpi]; ring

private lemma integral_sub_cosinePartialSum01_sq_eq_tail {q : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Icc (0 : ℝ) 1)) {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in (0 : ℝ)..1, (q x - cosinePartialSum01 q N x) ^ 2 =
      ∑' k : ℕ, (cosineCoeff01 q (N + k)) ^ 2 / 2 := by
  obtain ⟨hF_mem, hb_zero, hb_pos⟩ := chebyshev_inner_cosineHalf hq_cont
  let F : ℝ → ℝ := fun θ ↦ q (θ / Real.pi)
  let F_Lp := hF_mem.toLp F
  let b := TauCeti.chebyshevCosineHilbertBasis ℝ
  have hproj_ae :
      (⇑(orthoProj (Finset.range N) b F_Lp) : ℝ → ℝ) =ᵐ[TauCeti.chebyshevAngleMeasure]
        fun θ ↦ cosinePartialSum01 q N (θ / Real.pi) := by
    have hsum_ae := coeFn_finset_sum_smul (Finset.range N) (fun l ↦ ⟪F_Lp, b l⟫_ℝ) b
      TauCeti.normalizedChebyshevCosine fun l ↦ by
        simpa using TauCeti.coeFn_chebyshevCosineHilbertBasis (𝕜 := ℝ) l
    refine hsum_ae.mono fun θ hθ ↦ ?_
    dsimp only at hθ
    rw [orthoProj_apply, hθ]
    have hN0 : N ≠ 0 := by omega
    have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    dsimp only
    rw [hrange, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      hb_zero, TauCeti.normalizedChebyshevCosine_zero, cosinePartialSum01_apply,
      ite_eq_right hN0]
    have h0term : Real.sqrt Real.pi * (cosineCoeff01 q 0 / 2) * (1 / Real.sqrt Real.pi) =
        cosineCoeff01 q 0 / 2 := by
      field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
    rw [h0term]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl0 : l ≠ 0 := by have := (Finset.mem_Icc.mp hl).1; omega
    rw [hb_pos hl0, TauCeti.normalizedChebyshevCosine_of_ne_zero hl0, cosineHalfMode_apply,
      show (l : ℝ) * θ = (l : ℝ) * Real.pi * (θ / Real.pi) by field_simp [Real.pi_ne_zero]]
    field_simp [Real.sqrt_ne_zero'.mpr (half_pos Real.pi_pos)]
  have herr_eq :
      ∫ x in (0 : ℝ)..1, (q x - cosinePartialSum01 q N x) ^ 2 =
        Real.pi⁻¹ * ‖F_Lp - orthoProj (Finset.range N) b F_Lp‖ ^ 2 := by
    have hnorm : ‖F_Lp - orthoProj (Finset.range N) b F_Lp‖ ^ 2 =
        ∫ θ in (0 : ℝ)..Real.pi, (F θ - cosinePartialSum01 q N (θ / Real.pi)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have hae : (fun θ ↦ ⟪(F_Lp - orthoProj (Finset.range N) b F_Lp) θ,
            (F_Lp - orthoProj (Finset.range N) b F_Lp) θ⟫_ℝ) =ᵐ[TauCeti.chebyshevAngleMeasure]
          fun θ ↦ (F θ - cosinePartialSum01 q N (θ / Real.pi)) ^ 2 := by
        filter_upwards [Lp.coeFn_sub F_Lp (orthoProj (Finset.range N) b F_Lp),
          hF_mem.coeFn_toLp, hproj_ae] with θ hsub hFθ hSθ
        rw [hsub, Pi.sub_apply, hFθ, hSθ, RCLike.inner_apply, conj_trivial, sq]
      rw [integral_congr_ae hae, TauCeti.integral_chebyshevAngleMeasure]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun θ ↦ (F θ - cosinePartialSum01 q N (θ / Real.pi)) ^ 2) Real.pi_ne_zero
      (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have hcongr : (fun x ↦ (F (Real.pi * x) - cosinePartialSum01 q N (Real.pi * x / Real.pi)) ^ 2) =
        fun x ↦ (q x - cosinePartialSum01 q N x) ^ 2 := by
      ext x; dsimp [F]; rw [mul_div_cancel_left₀ _ Real.pi_ne_zero]
    rw [hcongr] at hsub
    rw [hnorm, hsub]
  have hhasSum : HasSum (fun l : ℕ ↦ ⟪F_Lp, b l⟫_ℝ ^ 2) (‖F_Lp‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using b.hasSum_norm_sq_inner F_Lp
  have htail_hasSum : HasSum (fun k : ℕ ↦ ⟪F_Lp, b (N + k)⟫_ℝ ^ 2)
      (‖F_Lp - orthoProj (Finset.range N) b F_Lp‖ ^ 2) := by
    rw [norm_sub_orthoProj_sq_eq b.orthonormal F_Lp]
    simpa only [add_comm] using (hasSum_nat_add_iff' N).mpr hhasSum
  rw [herr_eq, ← htail_hasSum.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hNk0 : N + k ≠ 0 := by omega
  rw [hb_pos hNk0, mul_pow, Real.sq_sqrt (half_pos Real.pi_pos).le]
  field_simp [Real.pi_ne_zero]

/-- **Repaired sharp cosine truncation error bound**: if `q` has a square-integrable derivative `q'`
on `[0, 1]`, then for every `N ≥ 1`,
`√(∫₀¹ (q(x) - q_N(x))² dx) ≤ √(∫₀¹ (q'(x))² dx) / (N π)`. -/
theorem sqrt_integral_sub_cosinePartialSum01_le {q q' : ℝ → ℝ}
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q (q' t) t)
    (hq' : MemLp q' 2 (volume.restrict (Icc (0 : ℝ) 1))) {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (q x - cosinePartialSum01 q N x) ^ 2) ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, (q' x) ^ 2) / (N * Real.pi) := by
  have hq_cont : ContinuousOn q (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hq t ht).continuousAt.continuousWithinAt
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  have hq'_int : IntervalIntegrable q' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (IntegrableOn.mono_set (hq'.integrable one_le_two) Ioc_subset_Icc_self)
  let q'_Lp : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := hq'.toLp q'
  have hq'_norm_sq : ‖q'_Lp‖ ^ 2 = ∫ x in (0 : ℝ)..1, (q' x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_Icc01 hq' hq']
    exact intervalIntegral.integral_congr fun x _ ↦ (sq (q' x)).symm
  have hterm_le (k : ℕ) :
      (cosineCoeff01 q (N + k)) ^ 2 / 2 ≤
        ⟪q'_Lp, sineHalfModeLp (N + k - 1)⟫_ℝ ^ 2 / ((N : ℝ) * Real.pi) ^ 2 := by
    rw [cosineCoeff01_eq_ibp hq hq'_int (by omega : 1 ≤ N + k)]
    have hsin_inner :
        ⟪q'_Lp, sineHalfModeLp (N + k - 1)⟫_ℝ =
          Real.sqrt 2 * ∫ x in (0 : ℝ)..1, q' x * Real.sin ((N + k : ℕ) * Real.pi * x) := by
      rw [sineHalfModeLp, toL2Icc01,
        inner_toLp_Icc01 hq' (memLp_Icc01_of_continuousOn (continuous_sineHalfMode _).continuousOn),
        show (fun x ↦ q' x * sineHalfMode (N + k - 1) x) =
            fun x ↦ Real.sqrt 2 * (q' x * Real.sin ((N + k : ℕ) * Real.pi * x)) by
          ext x; simp only [sineHalfMode, show N + k - 1 + 1 = N + k by omega]; ring,
        intervalIntegral.integral_const_mul]
    have hsq_eq :
        (-(2 / (((N + k : ℕ) : ℝ) * Real.pi)) *
            ∫ x in (0 : ℝ)..1, q' x * Real.sin ((N + k : ℕ) * Real.pi * x)) ^ 2 / 2 =
          ⟪q'_Lp, sineHalfModeLp (N + k - 1)⟫_ℝ ^ 2 / (((N + k : ℕ) : ℝ) * Real.pi) ^ 2 := by
      rw [hsin_inner]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpi_ne : (((N + k : ℕ) : ℝ) * Real.pi) ≠ 0 := by positivity
      field_simp [hpi_ne]; rw [h2, mul_comm]
    rw [hsq_eq]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N ≤ N + k)) Real.pi_pos.le) 2
  have hsum_le (M : ℕ) :
      ∑ k ∈ Finset.range M, (cosineCoeff01 q (N + k)) ^ 2 / 2 ≤
        (∫ x in (0 : ℝ)..1, (q' x) ^ 2) / ((N : ℝ) * Real.pi) ^ 2 := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range M) ↦ hterm_le k
    have hinj : Set.InjOn (fun k : ℕ ↦ N + k - 1) (Finset.range M) := fun a _ b _ hab ↦ by
      dsimp only at hab; omega
    have h2 : ∑ k ∈ Finset.range M, ⟪q'_Lp, sineHalfModeLp (N + k - 1)⟫_ℝ ^ 2 =
        ∑ j ∈ (Finset.range M).image (fun k ↦ N + k - 1),
          ‖⟪sineHalfModeLp j, q'_Lp⟫_ℝ‖ ^ 2 := by
      rw [Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
    have hbessel :
        ∑ j ∈ (Finset.range M).image (fun k ↦ N + k - 1),
          ‖⟪sineHalfModeLp j, q'_Lp⟫_ℝ‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, (q' x) ^ 2 := by
      rw [← hq'_norm_sq]; exact orthonormal_sineHalfModeLp.sum_inner_products_le q'_Lp
    refine h1.trans ?_
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, h2]
    exact mul_le_mul_of_nonneg_right hbessel (by positivity)
  have htsum_le :
      ∫ x in (0 : ℝ)..1, (q x - cosinePartialSum01 q N x) ^ 2 ≤
        (∫ x in (0 : ℝ)..1, (q' x) ^ 2) / ((N : ℝ) * Real.pi) ^ 2 := by
    rw [integral_sub_cosinePartialSum01_sq_eq_tail hq_cont hN]
    exact Real.tsum_le_of_sum_range_le (fun k ↦ by positivity) hsum_le
  calc Real.sqrt (∫ x in (0 : ℝ)..1, (q x - cosinePartialSum01 q N x) ^ 2)
      ≤ Real.sqrt ((∫ x in (0 : ℝ)..1, (q' x) ^ 2) / ((N : ℝ) * Real.pi) ^ 2) :=
        Real.sqrt_le_sqrt htsum_le
    _ = Real.sqrt (∫ x in (0 : ℝ)..1, (q' x) ^ 2) / Real.sqrt (((N : ℝ) * Real.pi) ^ 2) :=
        Real.sqrt_div (intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _) _
    _ = Real.sqrt (∫ x in (0 : ℝ)..1, (q' x) ^ 2) / (N * Real.pi) := by
        rw [Real.sqrt_sq (by positivity)]

/-- Repaired cosine truncation bound under `ContinuousOn q' (Icc 0 1)`. -/
theorem sqrt_integral_sub_cosinePartialSum01_le_of_continuousOn {q q' : ℝ → ℝ}
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q (q' t) t)
    (hq' : ContinuousOn q' (Icc (0 : ℝ) 1)) {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (q x - cosinePartialSum01 q N x) ^ 2) ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, (q' x) ^ 2) / (N * Real.pi) :=
  sqrt_integral_sub_cosinePartialSum01_le hq (memLp_Icc01_of_continuousOn hq') hN

/-- Sharpness witness for `sqrt_integral_sub_cosinePartialSum01_le`: on
`q(x) = 2 cos(N π x)` (`N ≥ 1`), equality holds (`√2 = √(2 (N π)²) / (N π)`). -/
theorem sqrt_integral_sub_cosinePartialSum01_eq_sharp {N : ℕ} (hN : 1 ≤ N) :
    let q : ℝ → ℝ := fun x ↦ 2 * Real.cos (N * Real.pi * x)
    let q' : ℝ → ℝ := fun x ↦ -2 * N * Real.pi * Real.sin (N * Real.pi * x)
    (∀ t, HasDerivAt q (q' t) t) ∧
      Real.sqrt (∫ x in (0 : ℝ)..1, (q x - cosinePartialSum01 q N x) ^ 2) =
        Real.sqrt (∫ x in (0 : ℝ)..1, (q' x) ^ 2) / (N * Real.pi) := by
  intro q q'
  have hd (t : ℝ) : HasDerivAt q (q' t) t := by
    have hlin : HasDerivAt (fun s ↦ (N : ℝ) * Real.pi * s) ((N : ℝ) * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul ((N : ℝ) * Real.pi)
    refine (((Real.hasDerivAt_cos _).comp t hlin).const_mul 2).congr_deriv ?_
    dsimp [q']; ring
  have hce := (erratum_cosineTruncation_counterexample hN).2.2.2.1
  have hq'_sq : ∫ x in (0 : ℝ)..1, (q' x) ^ 2 = 2 * ((N : ℝ) * Real.pi) ^ 2 := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have heq : (fun x ↦ (q' x) ^ 2) =
        fun x ↦ (2 * ((N : ℝ) * Real.pi) ^ 2) * (sineHalfMode m x * sineHalfMode m x) := by
      ext x
      simp only [q', sineHalfMode, hm, Nat.cast_add, Nat.cast_one]
      calc (-2 * (↑m + 1) * Real.pi * Real.sin ((↑m + 1) * Real.pi * x)) ^ 2
          = 2 * ((↑m + 1) * Real.pi) ^ 2 * (2 * Real.sin ((↑m + 1) * Real.pi * x) ^ 2) := by ring
        _ = 2 * ((↑m + 1) * Real.pi) ^ 2 *
              ((Real.sqrt 2 * Real.sqrt 2) * Real.sin ((↑m + 1) * Real.pi * x) ^ 2) := by rw [h2]
        _ = 2 * ((↑m + 1) * Real.pi) ^ 2 *
              (Real.sqrt 2 * Real.sin ((↑m + 1) * Real.pi * x) *
                (Real.sqrt 2 * Real.sin ((↑m + 1) * Real.pi * x))) := by ring
    rw [heq, intervalIntegral.integral_const_mul, integral_sineHalfMode_mul]
    simp
  refine ⟨hd, ?_⟩
  rw [hce, hq'_sq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity),
    mul_div_cancel_right₀ _ (by positivity)]

end CosineTruncation

/-! ### 4. Concrete Orthonormal Basis Families on `[0, 1]` -/

section ConcreteBases

/-- Unnormalized even cosine mode `cos(2 l π x)` on `[0, 1]` (matching `cos(2(l-1)π x)` for
1-based `l`). -/
def evenCosineUnnorm (l : ℕ) (x : ℝ) : ℝ :=
  Real.cos (2 * l * Real.pi * x)

/-- Definitional equality for `evenCosineUnnorm`. -/
lemma evenCosineUnnorm_def (l : ℕ) :
    evenCosineUnnorm l = fun x ↦ Real.cos (2 * l * Real.pi * x) := rfl

@[grind =]
lemma evenCosineUnnorm_apply (l : ℕ) (x : ℝ) :
    evenCosineUnnorm l x = Real.cos (2 * l * Real.pi * x) := rfl

@[simp, grind =]
lemma evenCosineUnnorm_zero (x : ℝ) : evenCosineUnnorm 0 x = 1 := by simp [evenCosineUnnorm_apply]

@[fun_prop]
lemma continuous_evenCosineUnnorm (l : ℕ) : Continuous (evenCosineUnnorm l) := by
  rw [evenCosineUnnorm_def]; fun_prop

lemma evenCosineUnnorm_eq_cosineHalfMode (l : ℕ) (x : ℝ) :
    evenCosineUnnorm l x = cosineHalfMode (2 * l) x := by
  simp [evenCosineUnnorm_apply, cosineHalfMode_apply, mul_assoc]

/-- Even unnormalized cosine modes are symmetric about `1 / 2`. -/
lemma evenCosineUnnorm_one_sub (l : ℕ) (x : ℝ) :
    evenCosineUnnorm l (1 - x) = evenCosineUnnorm l x := by
  rw [evenCosineUnnorm_apply, evenCosineUnnorm_apply,
    show 2 * (l : ℝ) * Real.pi * (1 - x) =
      -(2 * (l : ℝ) * Real.pi * x) + (l : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_neg]

/-- $L^2([0, 1])$-normalized even cosine mode: `1` for `l = 0` and `√2 cos(2 l π x)` for
`l ≥ 1`. -/
def evenCosineMode (l : ℕ) (x : ℝ) : ℝ :=
  if l = 0 then 1 else Real.sqrt 2 * Real.cos (2 * l * Real.pi * x)

/-- Definitional equality for `evenCosineMode`. -/
lemma evenCosineMode_def (l : ℕ) :
    evenCosineMode l = fun x ↦
      if l = 0 then 1 else Real.sqrt 2 * Real.cos (2 * l * Real.pi * x) := rfl

@[grind =]
lemma evenCosineMode_apply (l : ℕ) (x : ℝ) :
    evenCosineMode l x = if l = 0 then 1 else Real.sqrt 2 * Real.cos (2 * l * Real.pi * x) := rfl

@[simp, grind =]
lemma evenCosineMode_zero (x : ℝ) : evenCosineMode 0 x = 1 := by simp [evenCosineMode_apply]

@[simp, grind =]
lemma evenCosineMode_succ (l : ℕ) (x : ℝ) :
    evenCosineMode (l + 1) x = Real.sqrt 2 * Real.cos (2 * ((l + 1 : ℕ) : ℝ) * Real.pi * x) := by
  simp [evenCosineMode_apply]

lemma evenCosineMode_of_ne_zero {l : ℕ} (hl : l ≠ 0) (x : ℝ) :
    evenCosineMode l x = Real.sqrt 2 * Real.cos (2 * l * Real.pi * x) := by
  simp [evenCosineMode_apply, hl]

@[fun_prop]
lemma continuous_evenCosineMode (l : ℕ) : Continuous (evenCosineMode l) := by
  rw [evenCosineMode_def]; split_ifs <;> fun_prop

/-- Reflection symmetry of `evenCosineMode` about `1 / 2`: `φ_l(1 - x) = φ_l(x)`. -/
lemma evenCosineMode_one_sub (l : ℕ) (x : ℝ) :
    evenCosineMode l (1 - x) = evenCosineMode l x := by
  by_cases hl : l = 0
  · subst hl; simp
  · rw [evenCosineMode_of_ne_zero hl, evenCosineMode_of_ne_zero hl]
    exact congr_arg (Real.sqrt 2 * ·) (evenCosineUnnorm_one_sub l x)

/-- $L^2([0, 1])$-orthonormality of `evenCosineMode`. -/
theorem integral_evenCosineMode_mul (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, evenCosineMode m x * evenCosineMode n x = if m = n then 1 else 0 := by
  by_cases hm : m = 0 <;> by_cases hn : n = 0
  · subst hm hn; simp
  · subst hm
    have heq : (fun x ↦ evenCosineMode 0 x * evenCosineMode n x) =
        fun x ↦ Real.sqrt 2 * (cosineHalfMode 0 x * cosineHalfMode (2 * n) x) := by
      ext x; rw [evenCosineMode_zero, evenCosineMode_of_ne_zero hn,
        ← evenCosineUnnorm_apply, evenCosineUnnorm_eq_cosineHalfMode, cosineHalfMode_zero]; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_cosineHalfMode_mul]
    simp [hn, Ne.symm hn]
  · subst hn
    have heq : (fun x ↦ evenCosineMode m x * evenCosineMode 0 x) =
        fun x ↦ Real.sqrt 2 * (cosineHalfMode (2 * m) x * cosineHalfMode 0 x) := by
      ext x; rw [evenCosineMode_zero, evenCosineMode_of_ne_zero hm,
        ← evenCosineUnnorm_apply, evenCosineUnnorm_eq_cosineHalfMode, cosineHalfMode_zero]; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_cosineHalfMode_mul]
    simp [hm]
  · have heq : (fun x ↦ evenCosineMode m x * evenCosineMode n x) =
        fun x ↦ 2 * (cosineHalfMode (2 * m) x * cosineHalfMode (2 * n) x) := by
      ext x
      rw [evenCosineMode_of_ne_zero hm, evenCosineMode_of_ne_zero hn,
        ← evenCosineUnnorm_apply, ← evenCosineUnnorm_apply,
        evenCosineUnnorm_eq_cosineHalfMode, evenCosineUnnorm_eq_cosineHalfMode,
        mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]
    rw [heq, intervalIntegral.integral_const_mul, integral_cosineHalfMode_mul]
    have hm2 : 2 * m ≠ 0 := by omega
    have hmul : 2 * m = 2 * n ↔ m = n := by omega
    simp [hm2, hmul]

/-- The `l`-th orthonormal even cosine mode as an element of
`Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
def evenCosineModeLp (l : ℕ) : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  toL2Icc01 (evenCosineMode l) (continuous_evenCosineMode l).continuousOn

/-- Almost-everywhere representative of `evenCosineModeLp l`. -/
theorem coeFn_evenCosineModeLp (l : ℕ) :
    ⇑(evenCosineModeLp l) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] evenCosineMode l :=
  coeFn_toL2Icc01 _

/-- Orthonormality inner-product identity for `evenCosineModeLp`. -/
@[simp]
theorem inner_evenCosineModeLp (m n : ℕ) :
    ⟪evenCosineModeLp m, evenCosineModeLp n⟫_ℝ = if m = n then 1 else 0 := by
  rw [evenCosineModeLp, evenCosineModeLp, inner_toL2Icc01, integral_evenCosineMode_mul]

/-- The even cosine modes form an `Orthonormal ℝ` family in
`Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
theorem orthonormal_evenCosineModeLp : Orthonormal ℝ evenCosineModeLp :=
  orthonormal_toL2Icc01 (fun l ↦ (continuous_evenCosineMode l).continuousOn)
    integral_evenCosineMode_mul

/-- Full 1-periodic trigonometric orthonormal basis on `[0, 1]`:
`0 ↦ 1`, `2*m+1 ↦ √2 cos(2(m+1)π x)`, `2*m+2 ↦ √2 sin(2(m+1)π x)`. -/
def trigBasisMode (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1
  else if k % 2 = 1 then Real.sqrt 2 * Real.cos (2 * (((k + 1) / 2 : ℕ) : ℝ) * Real.pi * x)
  else Real.sqrt 2 * Real.sin (2 * ((k / 2 : ℕ) : ℝ) * Real.pi * x)

/-- Definitional equality for `trigBasisMode`. -/
lemma trigBasisMode_def (k : ℕ) :
    trigBasisMode k = fun x ↦
      if k = 0 then 1
      else if k % 2 = 1 then Real.sqrt 2 * Real.cos (2 * (((k + 1) / 2 : ℕ) : ℝ) * Real.pi * x)
      else Real.sqrt 2 * Real.sin (2 * ((k / 2 : ℕ) : ℝ) * Real.pi * x) := rfl

@[grind =]
lemma trigBasisMode_apply (k : ℕ) (x : ℝ) :
    trigBasisMode k x =
      if k = 0 then 1
      else if k % 2 = 1 then Real.sqrt 2 * Real.cos (2 * (((k + 1) / 2 : ℕ) : ℝ) * Real.pi * x)
      else Real.sqrt 2 * Real.sin (2 * ((k / 2 : ℕ) : ℝ) * Real.pi * x) := rfl

@[simp, grind =]
lemma trigBasisMode_zero (x : ℝ) : trigBasisMode 0 x = 1 := by simp [trigBasisMode_apply]

@[simp, grind =]
lemma trigBasisMode_odd (m : ℕ) (x : ℝ) :
    trigBasisMode (2 * m + 1) x =
      Real.sqrt 2 * Real.cos (2 * ((m + 1 : ℕ) : ℝ) * Real.pi * x) := by
  rw [trigBasisMode_apply, ite_eq_right (by omega), ite_eq_left (by omega)]
  have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hdiv]

@[simp, grind =]
lemma trigBasisMode_even_succ (m : ℕ) (x : ℝ) :
    trigBasisMode (2 * m + 2) x =
      Real.sqrt 2 * Real.sin (2 * ((m + 1 : ℕ) : ℝ) * Real.pi * x) := by
  rw [trigBasisMode_apply, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
  rw [hdiv]

@[fun_prop]
lemma continuous_trigBasisMode (k : ℕ) : Continuous (trigBasisMode k) := by
  rw [trigBasisMode_def]
  split_ifs <;> fun_prop

/-- Every `trigBasisMode k` is `1`-periodic on `ℝ`. -/
lemma trigBasisMode_periodic (k : ℕ) : Function.Periodic (trigBasisMode k) 1 := fun x ↦ by
  rw [trigBasisMode_apply, trigBasisMode_apply]
  split_ifs with h0 hmod
  · rfl
  · congr 1
    rw [show 2 * (((k + 1) / 2 : ℕ) : ℝ) * Real.pi * (x + 1) =
        2 * (((k + 1) / 2 : ℕ) : ℝ) * Real.pi * x + ((k + 1) / 2 : ℕ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  · congr 1
    rw [show 2 * ((k / 2 : ℕ) : ℝ) * Real.pi * (x + 1) =
        2 * ((k / 2 : ℕ) : ℝ) * Real.pi * x + (k / 2 : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]

private lemma integral_sin_two_mul_pi_int (k : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * (k : ℝ) * Real.pi * x) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hc : 2 * (k : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk)) Real.pi_ne_zero
    have hsub := intervalIntegral.integral_comp_mul_left Real.sin hc (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul, integral_sin, Real.cos_zero] at hsub
    rw [hsub, show 2 * (k : ℝ) * Real.pi = 0 + (k : ℤ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero, sub_self, mul_zero]

private lemma integral_cos_two_pi_mul_sin_two_pi (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * x) *
        Real.sin (2 * (n : ℝ) * Real.pi * x) = 0 := by
  have hprod (x : ℝ) :
      Real.cos (2 * (m : ℝ) * Real.pi * x) * Real.sin (2 * (n : ℝ) * Real.pi * x) =
        (Real.sin (2 * ((m + n : ℤ) : ℝ) * Real.pi * x) -
          Real.sin (2 * ((m - n : ℤ) : ℝ) * Real.pi * x)) / 2 := by
    push_cast
    rw [show 2 * ((m : ℝ) + n) * Real.pi * x =
        2 * m * Real.pi * x + 2 * n * Real.pi * x by ring,
      show 2 * ((m : ℝ) - n) * Real.pi * x =
        2 * m * Real.pi * x - 2 * n * Real.pi * x by ring,
      Real.sin_add, Real.sin_sub]
    ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_sin_two_mul_pi_int, integral_sin_two_mul_pi_int, sub_self, zero_div]

private lemma trigBasisMode_cases (k : ℕ) :
    k = 0 ∨ (∃ m, k = 2 * m + 1) ∨ (∃ m, k = 2 * m + 2) := by
  rcases k with _ | k
  · exact Or.inl rfl
  · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr ⟨m, by omega⟩)

/-- $L^2([0, 1])$-orthonormality of `trigBasisMode`. -/
theorem integral_trigBasisMode_mul (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, trigBasisMode m x * trigBasisMode n x = if m = n then 1 else 0 := by
  have heven_sin (a : ℕ) : trigBasisMode (2 * a + 2) = sineHalfMode (2 * a + 1) := by
    ext x; rw [trigBasisMode_even_succ, sineHalfMode]; push_cast; ring_nf
  have heven_cos (a : ℕ) : trigBasisMode (2 * a + 1) = evenCosineMode (a + 1) := by
    ext x; rw [trigBasisMode_odd, evenCosineMode_succ]
  have hcos_sin (a b : ℕ) :
      ∫ x in (0 : ℝ)..1, (Real.sqrt 2 * Real.cos (2 * (a : ℝ) * Real.pi * x)) *
          (Real.sqrt 2 * Real.sin (2 * (b : ℝ) * Real.pi * x)) = 0 := by
    have heq :
        (fun x ↦ (Real.sqrt 2 * Real.cos (2 * (a : ℝ) * Real.pi * x)) *
          (Real.sqrt 2 * Real.sin (2 * (b : ℝ) * Real.pi * x))) =
        fun x ↦ 2 * (Real.cos (2 * (a : ℝ) * Real.pi * x) *
          Real.sin (2 * (b : ℝ) * Real.pi * x)) := by
      ext x; rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]
    rw [heq, intervalIntegral.integral_const_mul, integral_cos_two_pi_mul_sin_two_pi, mul_zero]
  rcases trigBasisMode_cases m with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases trigBasisMode_cases n with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · simp
  · rw [show trigBasisMode 0 = evenCosineMode 0 from rfl, heven_cos, integral_evenCosineMode_mul]
    exact if_congr (by omega) rfl rfl
  · rw [ite_eq_right (by omega : (0 : ℕ) ≠ 2 * b + 2)]
    simpa [trigBasisMode_zero, trigBasisMode_even_succ, intervalIntegral.integral_const_mul] using
      congr_arg (Real.sqrt 2 * ·) (integral_cos_two_pi_mul_sin_two_pi 0 (b + 1))
  · rw [show trigBasisMode 0 = evenCosineMode 0 from rfl, heven_cos, integral_evenCosineMode_mul]
    exact if_congr (by omega) rfl rfl
  · rw [heven_cos, heven_cos, integral_evenCosineMode_mul]
    exact if_congr (by omega) rfl rfl
  · rw [ite_eq_right (by omega : (2 * a + 1 : ℕ) ≠ 2 * b + 2)]
    simpa only [trigBasisMode_odd, trigBasisMode_even_succ] using hcos_sin (a + 1) (b + 1)
  · rw [ite_eq_right (by omega : (2 * a + 2 : ℕ) ≠ 0)]
    simpa [trigBasisMode_zero, trigBasisMode_even_succ, intervalIntegral.integral_const_mul] using
      congr_arg (Real.sqrt 2 * ·) (integral_cos_two_pi_mul_sin_two_pi 0 (a + 1))
  · rw [ite_eq_right (by omega : (2 * a + 2 : ℕ) ≠ 2 * b + 1)]
    rw [show (fun x ↦ trigBasisMode (2 * a + 2) x * trigBasisMode (2 * b + 1) x) =
        fun x ↦ trigBasisMode (2 * b + 1) x * trigBasisMode (2 * a + 2) x by ext x; ring]
    simpa only [trigBasisMode_odd, trigBasisMode_even_succ] using hcos_sin (b + 1) (a + 1)
  · rw [heven_sin, heven_sin, integral_sineHalfMode_mul]
    exact if_congr (by omega) rfl rfl

/-- The `k`-th orthonormal 1-periodic trigonometric basis vector in
`Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
def trigBasisModeLp (k : ℕ) : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  toL2Icc01 (trigBasisMode k) (continuous_trigBasisMode k).continuousOn

/-- Almost-everywhere representative of `trigBasisModeLp k`. -/
theorem coeFn_trigBasisModeLp (k : ℕ) :
    ⇑(trigBasisModeLp k) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] trigBasisMode k :=
  coeFn_toL2Icc01 _

/-- Orthonormality inner-product identity for `trigBasisModeLp`. -/
@[simp]
theorem inner_trigBasisModeLp (m n : ℕ) :
    ⟪trigBasisModeLp m, trigBasisModeLp n⟫_ℝ = if m = n then 1 else 0 := by
  rw [trigBasisModeLp, trigBasisModeLp, inner_toL2Icc01, integral_trigBasisMode_mul]

/-- The 1-periodic trigonometric basis modes form an `Orthonormal ℝ` family in
`Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
theorem orthonormal_trigBasisModeLp : Orthonormal ℝ trigBasisModeLp :=
  orthonormal_toL2Icc01 (fun k ↦ (continuous_trigBasisMode k).continuousOn)
    integral_trigBasisMode_mul

/-- The 1-periodic trigonometric `HilbertBasis` of `Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
def trigBasisHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_trigBasisModeLp <| by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    have hcoeff (k : ℕ) : ∫ x in (0 : ℝ)..1, (f x) * trigBasisMode k x = 0 := by
      have hfk := hf (trigBasisModeLp k) (Submodule.subset_span ⟨k, rfl⟩)
      rw [MeasureTheory.L2.inner_def] at hfk
      have hae : (fun x ↦ ⟪trigBasisModeLp k x, f x⟫_ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun x ↦ f x * trigBasisMode k x := by
        filter_upwards [coeFn_trigBasisModeLp k] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial]
      rwa [integral_congr_ae hae, setIntegral_Icc01_eq_interval] at hfk
    have hf_mem : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact Lp.memLp f
    have ha0 : FourierSeries.realFourierCosCoeff 1 (f : ℝ → ℝ) 0 = 0 := by
      rw [FourierSeries.realFourierCosCoeff_zero_index]
      simpa [trigBasisMode_zero] using hcoeff 0
    have han (m : ℕ) : FourierSeries.realFourierCosCoeff 1 (f : ℝ → ℝ) (m + 1) = 0 := by
      rw [FourierSeries.realFourierCosCoeff_def, FourierSeries.fourierFreq_def]
      have h2 := hcoeff (2 * m + 1)
      simp only [trigBasisMode_odd] at h2
      rw [show (fun t ↦ f t * (Real.sqrt 2 * Real.cos (2 * ((m + 1 : ℕ) : ℝ) * Real.pi * t))) =
          fun t ↦ Real.sqrt 2 * (f t * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / 1 * t)) by
            ext t
            rw [show 2 * ((m + 1 : ℕ) : ℝ) * Real.pi * t =
              2 * Real.pi * ((m + 1 : ℕ) : ℝ) / 1 * t by ring]; ring,
        intervalIntegral.integral_const_mul] at h2
      rw [(mul_eq_zero.mp h2).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num)), mul_zero]
    have hbn (m : ℕ) : FourierSeries.realFourierSinCoeff 1 (f : ℝ → ℝ) (m + 1) = 0 := by
      rw [FourierSeries.realFourierSinCoeff_def, FourierSeries.fourierFreq_def]
      have h2 := hcoeff (2 * m + 2)
      simp only [trigBasisMode_even_succ] at h2
      rw [show (fun t ↦ f t * (Real.sqrt 2 * Real.sin (2 * ((m + 1 : ℕ) : ℝ) * Real.pi * t))) =
          fun t ↦ Real.sqrt 2 * (f t * Real.sin (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / 1 * t)) by
            ext t
            rw [show 2 * ((m + 1 : ℕ) : ℝ) * Real.pi * t =
              2 * Real.pi * ((m + 1 : ℕ) : ℝ) / 1 * t by ring]; ring,
        intervalIntegral.integral_const_mul] at h2
      rw [(mul_eq_zero.mp h2).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num)), mul_zero]
    have hsum := FourierSeries.hasSum_l2_error_realFourierPartialSum (T := 1) zero_lt_one hf_mem 0
    have hzero_fun : (fun n : ℕ ↦ if n ≤ 0 then 0 else
        (1 / 2 : ℝ) * (FourierSeries.realFourierCosCoeff 1 (f : ℝ → ℝ) n ^ 2 +
          FourierSeries.realFourierSinCoeff 1 (f : ℝ → ℝ) n ^ 2)) = fun _ ↦ 0 := by
      ext n
      rcases n with _ | m
      · simp
      · simp [han m, hbn m]
    rw [hzero_fun] at hsum
    have hint0 :
        ∫ t in (0 : ℝ)..1, (f t - FourierSeries.realFourierPartialSum 1 (f : ℝ → ℝ) 0 t) ^ 2 =
          0 := (hasSum_zero.unique hsum).symm
    have hS0 : (fun t ↦ (f t - FourierSeries.realFourierPartialSum 1 (f : ℝ → ℝ) 0 t) ^ 2) =
        fun t ↦ (f t) ^ 2 := by
      ext t; rw [FourierSeries.realFourierPartialSum_zero, ha0, zero_div, sub_zero]
    rw [hS0] at hint0
    have hnorm_sq : ‖f‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have hae : (fun x ↦ ⟪f x, f x⟫_ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ (f x) ^ 2 :=
        Eventually.of_forall fun x ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq]
      rw [integral_congr_ae hae, setIntegral_Icc01_eq_interval]
      exact hint0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

/-- Reflection parity of `Polynomial.shiftedLegendreOrthonormal` about `1 / 2`:
`φ_m(1 - x) = (-1)^m φ_m(x)`. -/
theorem shiftedLegendreOrthonormal_one_sub (m : ℕ) (x : ℝ) :
    Polynomial.shiftedLegendreOrthonormal m (1 - x) =
      (-1 : ℝ) ^ m * Polynomial.shiftedLegendreOrthonormal m x := by
  rw [Polynomial.shiftedLegendreOrthonormal_apply, Polynomial.shiftedLegendreOrthonormal_apply,
    show 2 * (1 - x) - 1 = -(2 * x - 1) by ring, Polynomial.legendre_eval_neg]
  ring

/-- The `m`-th orthonormal shifted Legendre polynomial as an element of
`Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
def shiftedLegendreLp (m : ℕ) : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  toL2Icc01 (Polynomial.shiftedLegendreOrthonormal m)
    (Polynomial.continuous_shiftedLegendreOrthonormal m).continuousOn

/-- Almost-everywhere representative of `shiftedLegendreLp m`. -/
theorem coeFn_shiftedLegendreLp (m : ℕ) :
    ⇑(shiftedLegendreLp m) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      Polynomial.shiftedLegendreOrthonormal m :=
  coeFn_toL2Icc01 _

/-- Orthonormality inner-product identity for `shiftedLegendreLp`. -/
@[simp]
theorem inner_shiftedLegendreLp (m n : ℕ) :
    ⟪shiftedLegendreLp m, shiftedLegendreLp n⟫_ℝ = if m = n then 1 else 0 := by
  rw [shiftedLegendreLp, shiftedLegendreLp, inner_toL2Icc01,
    Polynomial.integral_shiftedLegendreOrthonormal_mul]

/-- The shifted Legendre polynomials form an `Orthonormal ℝ` family in
`Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
theorem orthonormal_shiftedLegendreLp : Orthonormal ℝ shiftedLegendreLp :=
  orthonormal_toL2Icc01 (fun m ↦ (Polynomial.continuous_shiftedLegendreOrthonormal m).continuousOn)
    Polynomial.integral_shiftedLegendreOrthonormal_mul

/-- The shifted Legendre `HilbertBasis` of `Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
def shiftedLegendreHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :=
  HilbertBasis.mk orthonormal_shiftedLegendreLp <| by
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 (by simp)
    have hd := MeasureTheory.Lp.boundedContinuousFunction_dense ℝ
      (volume.restrict (Icc (0 : ℝ) 1)) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    have hsub : (MeasureTheory.Lp.boundedContinuousFunction ℝ 2
          (volume.restrict (Icc (0 : ℝ) 1)) : Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))) ⊆
        closure (Submodule.span ℝ (Set.range shiftedLegendreLp) :
          Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))) := by
      rintro u ⟨f₀, hf₀⟩
      have hu_eq : u = toL2Icc01 f₀ f₀.continuous.continuousOn := by
        refine Lp.ext ?_
        have h1 : (u : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f₀ :=
          (AEEqFun.ext_iff.mp hf₀.symm).trans (f₀.toContinuousMap.coeFn_toAEEqFun _)
        exact h1.trans (coeFn_toL2Icc01 f₀.continuous.continuousOn).symm
      rw [hu_eq]
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      have htend := Polynomial.tendsto_integral_sub_legendreProj_sq f₀.continuous.continuousOn
      rw [Metric.tendsto_atTop] at htend
      obtain ⟨n, hn⟩ := htend (ε ^ 2) (sq_pos_of_pos hε)
      have hn_lt := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one
        fun x _ ↦ sq_nonneg _)] at hn_lt
      let p_Lp : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
        ∑ m ∈ Finset.range n, Polynomial.legendreCoeff f₀ m • shiftedLegendreLp m
      have hp_mem : p_Lp ∈ Submodule.span ℝ (Set.range shiftedLegendreLp) :=
        Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
      have hp_ae : (p_Lp : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          Polynomial.legendreProj n f₀ := by
        have hsum_ae := coeFn_finset_sum_smul (Finset.range n) (Polynomial.legendreCoeff f₀)
          shiftedLegendreLp Polynomial.shiftedLegendreOrthonormal coeFn_shiftedLegendreLp
        refine hsum_ae.mono fun x hx ↦ ?_
        rw [hx, Polynomial.legendreProj_apply]
      have hdist_sq : dist (toL2Icc01 f₀ f₀.continuous.continuousOn) p_Lp ^ 2 =
          ∫ x in (0 : ℝ)..1, (f₀ x - Polynomial.legendreProj n f₀ x) ^ 2 := by
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        have hae :
            (fun x ↦ ⟪(toL2Icc01 f₀ f₀.continuous.continuousOn - p_Lp) x,
                (toL2Icc01 f₀ f₀.continuous.continuousOn - p_Lp) x⟫_ℝ) =ᵐ[volume.restrict (Icc 0 1)]
              fun x ↦ (f₀ x - Polynomial.legendreProj n f₀ x) ^ 2 := by
          filter_upwards [Lp.coeFn_sub (toL2Icc01 f₀ f₀.continuous.continuousOn) p_Lp,
            coeFn_toL2Icc01 f₀.continuous.continuousOn, hp_ae] with x hsub hf hp
          rw [hsub, Pi.sub_apply, hf, hp, RCLike.inner_apply, conj_trivial, sq]
        rw [integral_congr_ae hae, setIntegral_Icc01_eq_interval]
      refine ⟨p_Lp, hp_mem, ?_⟩
      rw [← sq_lt_sq₀ dist_nonneg hε.le, hdist_sq]
      exact hn_lt
    rw [top_le_iff, SetLike.ext'_iff, Submodule.topologicalClosure_coe]
    refine Set.univ_subset_iff.mp ?_
    calc (Set.univ : Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))))
        = closure (MeasureTheory.Lp.boundedContinuousFunction ℝ 2
            (volume.restrict (Icc (0 : ℝ) 1)) : Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))) :=
          hd.closure_eq.symm
      _ ⊆ closure (closure (Submodule.span ℝ (Set.range shiftedLegendreLp) :
            Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))))) := closure_mono hsub
      _ = closure (Submodule.span ℝ (Set.range shiftedLegendreLp) :
            Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))) := closure_closure

/-- Even orthonormal shifted Legendre polynomial `φ_{2l}(x)` on `[0, 1]`. -/
def evenShiftedLegendre (l : ℕ) (x : ℝ) : ℝ :=
  Polynomial.shiftedLegendreOrthonormal (2 * l) x

/-- Definitional equality for `evenShiftedLegendre`. -/
lemma evenShiftedLegendre_def (l : ℕ) :
    evenShiftedLegendre l = fun x ↦ Polynomial.shiftedLegendreOrthonormal (2 * l) x := rfl

@[grind =]
lemma evenShiftedLegendre_apply (l : ℕ) (x : ℝ) :
    evenShiftedLegendre l x = Polynomial.shiftedLegendreOrthonormal (2 * l) x := rfl

@[simp, grind =]
lemma evenShiftedLegendre_zero (x : ℝ) : evenShiftedLegendre 0 x = 1 := by
  simp [evenShiftedLegendre_apply]

@[fun_prop]
lemma continuous_evenShiftedLegendre (l : ℕ) : Continuous (evenShiftedLegendre l) := by
  rw [evenShiftedLegendre_def]; fun_prop

/-- Reflection symmetry of `evenShiftedLegendre` about `1 / 2`: `φ_{2l}(1 - x) = φ_{2l}(x)`. -/
theorem evenShiftedLegendre_one_sub (l : ℕ) (x : ℝ) :
    evenShiftedLegendre l (1 - x) = evenShiftedLegendre l x := by
  rw [evenShiftedLegendre_apply, evenShiftedLegendre_apply,
    shiftedLegendreOrthonormal_one_sub (2 * l) x,
    show (-1 : ℝ) ^ (2 * l) = 1 by rw [pow_mul]; norm_num, one_mul]

/-- $L^2([0, 1])$-orthonormality of `evenShiftedLegendre`. -/
theorem integral_evenShiftedLegendre_mul (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, evenShiftedLegendre m x * evenShiftedLegendre n x =
      if m = n then 1 else 0 := by
  simp only [evenShiftedLegendre_apply]
  rw [Polynomial.integral_shiftedLegendreOrthonormal_mul]
  exact if_congr (by omega) rfl rfl

/-- The `l`-th orthonormal even shifted Legendre mode as an element of
`Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
def evenShiftedLegendreLp (l : ℕ) : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  toL2Icc01 (evenShiftedLegendre l) (continuous_evenShiftedLegendre l).continuousOn

/-- Almost-everywhere representative of `evenShiftedLegendreLp l`. -/
theorem coeFn_evenShiftedLegendreLp (l : ℕ) :
    ⇑(evenShiftedLegendreLp l) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] evenShiftedLegendre l :=
  coeFn_toL2Icc01 _

/-- Orthonormality inner-product identity for `evenShiftedLegendreLp`. -/
@[simp]
theorem inner_evenShiftedLegendreLp (m n : ℕ) :
    ⟪evenShiftedLegendreLp m, evenShiftedLegendreLp n⟫_ℝ = if m = n then 1 else 0 := by
  rw [evenShiftedLegendreLp, evenShiftedLegendreLp, inner_toL2Icc01,
    integral_evenShiftedLegendre_mul]

/-- The even shifted Legendre modes form an `Orthonormal ℝ` family in
`Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
theorem orthonormal_evenShiftedLegendreLp : Orthonormal ℝ evenShiftedLegendreLp :=
  orthonormal_toL2Icc01 (fun l ↦ (continuous_evenShiftedLegendre l).continuousOn)
    integral_evenShiftedLegendre_mul

end ConcreteBases

end Papers.arxiv_2202_08191

end
end
