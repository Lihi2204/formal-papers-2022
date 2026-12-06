module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2208_06934.MoebiusNormalization
public import Papers.arxiv_2208_06934.RestrictedFamilies
public import Papers.arxiv_2208_06934.SchwarzianNorm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2208_06934.PolydiskFamilies
import Papers.arxiv_2208_06934.Preliminaries
import Papers.arxiv_2208_06934.SchwarzianIntegrability

/-!
# Section 4 Lipschitz Continuity of Restricted Order and Asymptotic Order Bound

This module formalizes Theorem 4.1, its power-law growth corollary `(4.3)`,
the exact zero-Schwarzian order `λ_0 = n + 1`, right-continuity of `λ_α` at `α = 0`, and
Theorem 4.2 (`λ_α ≤ 2(n + 1) + m(σ, n) α^{1 + σ}`) from Section 4 of Martin Chuaqui and
Rodrigo Hernández, *Families of Homomorphic Mappings in the Polydisk* (`arXiv:2208.06934`),
proved in Lean under standard Lean axioms.

## Main declarations

* `lipschitzDerivConst`, `restrictedFamilyOrder_sub_le_of_le`,
  `locallyLipschitzOn_restrictedFamilyOrder`, `hasDerivWithinAt_restrictedFamilyOrder_le`,
  `hasDerivAt_restrictedFamilyOrder_le`, `restrictedFamilyOrder_le_mul_rpow`,
  `familyOrder_le_mul_rpow`: Theorem 4.1 and power-law bound `(4.3)`.
* `familyOrder_zero_eq`: exact order `λ_0 = n + 1` for `2 ≤ n`.
* `tendsto_familyOrder_nhdsWithin_zero`: right-continuity `lim_{α → 0⁺} λ_α = n + 1` for `2 ≤ n`.
* `exists_familyOrder_le_add_rpow`: Theorem 4.2 asymptotic order bound
  `λ_α ≤ 2(n + 1) + m(σ, n) α^{1 + σ}` for `2 ≤ n` and `σ > 0`.

## Source correspondence

* Section 4 (lines 878–940): Theorem 4.1, `(4.3)`,
  `λ_0 = n + 1`, and Theorem 4.2.

## Formalization Notes

* Theorems 4.1 and 4.2 require `2 ≤ n`; see `README.md#formalization-notes` for the compiling
  `n = 1` counterexample.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2208_06934

/-! ### 1. Local Lipschitz Continuity and Power-Law Growth Bound -/

section LipschitzGrowth

/-- The differential-inequality constant `C(r) = (1 - r^2) / (1 - 5 r^2)` in the Lipschitz
order bound. -/
@[nolint defsWithUnderscore]
def lipschitzDerivConst (r : ℝ) : ℝ := (1 - r ^ 2) / (1 - 5 * r ^ 2)

/-- Definitional unfolding of `lipschitzDerivConst`. -/
lemma lipschitzDerivConst_def (r : ℝ) :
    lipschitzDerivConst r = (1 - r ^ 2) / (1 - 5 * r ^ 2) := by rfl

/-- Positivity and `1 < C(r)` when `0 < r` and `r^2 < 1/5`. -/
lemma one_lt_lipschitzDerivConst {r : ℝ} (hr0 : 0 < r) (hr5 : r ^ 2 < 1 / 5) :
    1 < lipschitzDerivConst r := by
  have : 0 < r ^ 2 := sq_pos_of_pos hr0
  rw [lipschitzDerivConst_def, one_lt_div (by linarith)]; linarith

private lemma r_lt_one_of_sq_lt_one_fifth {r : ℝ} (hr0 : 0 < r) (hr5 : r ^ 2 < 1 / 5) : r < 1 := by
  nlinarith

private lemma bergmanNorm_smul_le {n : ℕ} {r s : ℝ} (hr1 : r ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {z : Fin n → ℂ} (hz : z ∈ polydiskR n r) (v : Fin n → ℂ) :
    bergmanNorm ((s : ℂ) • z) v ≤ bergmanNorm z v := by
  have hz_poly : z ∈ polydisk n := polydiskR_subset_polydisk hr1 hz
  rw [bergmanNorm_def, bergmanNorm_def, bergmanNormSq_def, bergmanNormSq_def]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two)
  have hden_pos : 0 < 1 - ‖z i‖ ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_polydisk_iff.mp hz_poly i) two_ne_zero)
  have hsn : ‖((s : ℂ) • z) i‖ = s * ‖z i‖ := by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hle : 1 - ‖z i‖ ^ 2 ≤ 1 - ‖((s : ℂ) • z) i‖ ^ 2 := by
    rw [hsn, mul_pow]; nlinarith [sq_nonneg ‖z i‖]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hden_pos)
    (pow_le_pow_left₀ hden_pos.le hle 2)

private lemma bergmanNorm_le_ratio_mul_bergmanNorm_smul {n : ℕ} {r s : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {z : Fin n → ℂ} (hz : z ∈ polydiskR n r) (w : Fin n → ℂ) :
    bergmanNorm z w ≤ ((1 - s ^ 2 * r ^ 2) / (1 - r ^ 2)) * bergmanNorm ((s : ℂ) • z) w := by
  let q : ℝ := (1 - s ^ 2 * r ^ 2) / (1 - r ^ 2)
  have hr2_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 two_ne_zero)
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hq_ge1 : 1 ≤ q := by dsimp only [q]; rw [one_le_div hr2_pos]; nlinarith [sq_nonneg r]
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge1
  have hsq : bergmanNorm z w ^ 2 ≤ (q * bergmanNorm ((s : ℂ) • z) w) ^ 2 := by
    rw [bergmanNorm_sq, mul_pow, bergmanNorm_sq, bergmanNormSq_def, bergmanNormSq_def]
    calc 2 * ∑ i, ‖w i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2
        ≤ 2 * ∑ i, q ^ 2 * (‖w i‖ ^ 2 / (1 - ‖((s : ℂ) • z) i‖ ^ 2) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
          have hzi_lt : ‖z i‖ < r := (norm_le_pi_norm z i).trans_lt
            (by simpa [polydiskR_def, mem_ball_zero_iff] using hz)
          have hzi_pos : 0 < 1 - ‖z i‖ ^ 2 := by nlinarith [hr1, hzi_lt, norm_nonneg (z i)]
          have hsn : ‖((s : ℂ) • z) i‖ = s * ‖z i‖ := by
            rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hs0]
          have hsz_pos : 0 < 1 - ‖((s : ℂ) • z) i‖ ^ 2 := by
            rw [hsn, mul_pow]; nlinarith [sq_nonneg ‖z i‖]
          have hratio : 1 - ‖((s : ℂ) • z) i‖ ^ 2 ≤ q * (1 - ‖z i‖ ^ 2) := by
            rw [hsn, mul_pow]; dsimp only [q]; rw [div_mul_eq_mul_div, le_div_iff₀ hr2_pos]
            have hdiff : (1 - s ^ 2 * r ^ 2) * (1 - ‖z i‖ ^ 2) -
                (1 - s ^ 2 * ‖z i‖ ^ 2) * (1 - r ^ 2) = (1 - s ^ 2) * (r ^ 2 - ‖z i‖ ^ 2) := by ring
            have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
            have hrzi : 0 ≤ r ^ 2 - ‖z i‖ ^ 2 := by nlinarith [norm_nonneg (z i)]
            linarith [mul_nonneg h1s hrzi]
          have hdiv : 1 / (1 - ‖z i‖ ^ 2) ^ 2 ≤ q ^ 2 / (1 - ‖((s : ℂ) • z) i‖ ^ 2) ^ 2 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hzi_pos) (sq_pos_of_pos hsz_pos), one_mul, ← mul_pow]
            exact pow_le_pow_left₀ hsz_pos.le hratio 2
          calc ‖w i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2 = ‖w i‖ ^ 2 * (1 / (1 - ‖z i‖ ^ 2) ^ 2) := by ring
            _ ≤ ‖w i‖ ^ 2 * (q ^ 2 / (1 - ‖((s : ℂ) • z) i‖ ^ 2) ^ 2) :=
                mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
            _ = q ^ 2 * (‖w i‖ ^ 2 / (1 - ‖((s : ℂ) • z) i‖ ^ 2) ^ 2) := by ring
      _ = q ^ 2 * (2 * ∑ i, ‖w i‖ ^ 2 / (1 - ‖((s : ℂ) • z) i‖ ^ 2) ^ 2) := by
          rw [← Finset.mul_sum]; ring
  exact (sq_le_sq₀ (bergmanNorm_nonneg _ _) (mul_nonneg hq_pos.le (bergmanNorm_nonneg _ _))).mp hsq

private lemma dilation_mem_polydiskFamilyR {n : ℕ} {r s α : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : f ∈ polydiskFamilyR n r α) :
    let g : (Fin n → ℂ) → (Fin n → ℂ) := fun z ↦ (s : ℂ)⁻¹ • f ((s : ℂ) • z)
    let β : ℝ := s * ((1 - s ^ 2 * r ^ 2) / (1 - r ^ 2)) ^ 2 * α
    g ∈ polydiskFamilyR n r β ∧
      euclidNorm (cGrad (complexJacobian g) 0) = s * euclidNorm (cGrad (complexJacobian f) 0) := by
  intro g β
  obtain ⟨hf_bih, hf0, hjac0, hα, hbound⟩ := mem_polydiskFamilyR_iff.mp hf
  have hf_diff := ((isLocallyBiholomorphicOn_iff _ _).mp hf_bih).1
  have hf_Jne := ((isLocallyBiholomorphicOn_iff _ _).mp hf_bih).2
  have hΩ := isOpen_polydiskR n r; have h0_mem := zero_mem_polydiskR (n := n) hr0
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hmaps : MapsTo (fun z : Fin n → ℂ ↦ (s : ℂ) • z) (polydiskR n r) (polydiskR n r) := by
    intro z hz; rw [polydiskR_def, Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; nlinarith [norm_nonneg z]
  have hg_diff : DifferentiableOn ℂ g (polydiskR n r) :=
    (hf_diff.comp (differentiable_id.const_smul (s : ℂ)).differentiableOn hmaps).const_smul
      (s : ℂ)⁻¹
  have hg_fderiv : ∀ z ∈ polydiskR n r, fderiv ℂ g z = fderiv ℂ f ((s : ℂ) • z) := fun z hz ↦ by
    have hcomp := (((hf_diff.differentiableAt (hΩ.mem_nhds (hmaps hz))).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (s : ℂ))).const_smul (s : ℂ)⁻¹).fderiv
    have hsimp : (s : ℂ)⁻¹ • (fderiv ℂ f ((s : ℂ) • z)).comp
        ((s : ℂ) • ContinuousLinearMap.id ℂ (Fin n → ℂ)) = fderiv ℂ f ((s : ℂ) • z) := by
      ext v x; simp [hs_ne]
    have hcomp' : fderiv ℂ g z = (s : ℂ)⁻¹ • (fderiv ℂ f ((s : ℂ) • z)).comp
        ((s : ℂ) • ContinuousLinearMap.id ℂ (Fin n → ℂ)) := by
      change fderiv ℂ ((s : ℂ)⁻¹ • (f ∘ fun w : Fin n → ℂ ↦ (s : ℂ) • w)) z = _
      exact hcomp
    exact hcomp'.trans hsimp
  have hg_jac : ∀ z ∈ polydiskR n r, jacMatrix g z = jacMatrix f ((s : ℂ) • z) := fun z hz ↦ by
    ext l m; rw [jacMatrix_apply, jacMatrix_apply,
      cPartial_apply_coord (hg_diff.differentiableAt (hΩ.mem_nhds hz)) l m,
      cPartial_apply_coord (hf_diff.differentiableAt (hΩ.mem_nhds (hmaps hz))) l m, hg_fderiv z hz]
  have hg_J : ∀ z ∈ polydiskR n r, complexJacobian g z = complexJacobian f ((s : ℂ) • z) :=
    fun z hz ↦ by rw [complexJacobian_def, complexJacobian_def, hg_jac z hz]
  have hg_bih : IsLocallyBiholomorphicOn g (polydiskR n r) :=
    (isLocallyBiholomorphicOn_iff g (polydiskR n r)).mpr
      ⟨hg_diff, fun z hz ↦ by rw [hg_J z hz]; exact hf_Jne ((s : ℂ) • z) (hmaps hz)⟩
  have hr2_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 two_ne_zero)
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hq_ge1 : 1 ≤ (1 - s ^ 2 * r ^ 2) / (1 - r ^ 2) := by
    rw [one_le_div hr2_pos]; nlinarith [sq_nonneg r]
  have hg_bound : ∀ z ∈ polydiskR n r, ∀ v : Fin n → ℂ,
      bergmanNorm z (schwarzianQuad g z v) ≤ β * bergmanNorm z v ^ 2 := fun z hz v ↦ by
    have hquad_eq : schwarzianQuad g z v = (s : ℂ) • schwarzianQuad f ((s : ℂ) • z) v := by
      ext k; rw [schwarzianQuad_apply_eq_sum, Pi.smul_apply, smul_eq_mul,
        schwarzianQuad_apply_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show schwarzianCoeff g k i j z = (s : ℂ) * schwarzianCoeff f k i j ((s : ℂ) • z) from
        schwarzianCoeff_dilation hΩ hf_bih hs_ne (hmaps hz) k i j]; ring
    rw [hquad_eq, bergmanNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    let q : ℝ := (1 - s ^ 2 * r ^ 2) / (1 - r ^ 2)
    have h1 := bergmanNorm_le_ratio_mul_bergmanNorm_smul hr0 hr1 hs0 hs1 hz
      (schwarzianQuad f ((s : ℂ) • z) v)
    have h2 := hbound ((s : ℂ) • z) (hmaps hz) v
    have h3 : bergmanNorm ((s : ℂ) • z) v ^ 2 ≤ bergmanNorm z v ^ 2 :=
      pow_le_pow_left₀ (bergmanNorm_nonneg _ _) (bergmanNorm_smul_le hr1.le hs0 hs1 hz v) 2
    calc s * bergmanNorm z (schwarzianQuad f ((s : ℂ) • z) v)
        ≤ s * (q * (α * bergmanNorm z v ^ 2)) := mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hα))
            (by positivity))) hs0.le
      _ ≤ s * (q ^ 2 * (α * bergmanNorm z v ^ 2)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by nlinarith [hq_ge1]) (mul_nonneg hα (sq_nonneg _))) hs0.le
      _ = β * bergmanNorm z v ^ 2 := by dsimp only [β, q]; ring
  have hg_grad : cGrad (complexJacobian g) 0 = (s : ℂ) • cGrad (complexJacobian f) 0 := by
    have hev : complexJacobian g =ᶠ[𝓝 (0 : Fin n → ℂ)]
        fun w ↦ complexJacobian f ((s : ℂ) • w) := by
      filter_upwards [hΩ.mem_nhds h0_mem] with w hw; exact hg_J w hw
    have hf_at : HasFDerivAt (complexJacobian f)
        (fderiv ℂ (complexJacobian f) 0) ((s : ℂ) • 0) := by
      rw [smul_zero]
      exact ((differentiableOn_complexJacobian hΩ hf_diff).differentiableAt
        (hΩ.mem_nhds h0_mem)).hasFDerivAt
    have hcomp := hf_at.comp (0 : Fin n → ℂ) ((hasFDerivAt_id (0 : Fin n → ℂ)).const_smul (s : ℂ))
    ext i; rw [cGrad_apply, cPartial_def, hev.fderiv_eq]
    rw [show (fun w : Fin n → ℂ ↦ complexJacobian f ((s : ℂ) • w)) =
        complexJacobian f ∘ fun w : Fin n → ℂ ↦ (s : ℂ) • w from rfl, hcomp.fderiv]
    simp [cGrad_apply, cPartial_def]
  refine ⟨mem_polydiskFamilyR_iff.mpr ⟨hg_bih, by simp [g, hf0],
    by simpa using (hg_jac 0 h0_mem).trans (by simp [hjac0]), by positivity, hg_bound⟩, ?_⟩
  rw [hg_grad, euclidNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]

private lemma exists_dilation_param {r α β : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hβ : 0 < β) (hβα : β ≤ α) :
    ∃ s ∈ Set.Ioc (0 : ℝ) 1, β = s * ((1 - s ^ 2 * r ^ 2) / (1 - r ^ 2)) ^ 2 * α := by
  let φ : ℝ → ℝ := fun s ↦ s * ((1 - s ^ 2 * r ^ 2) / (1 - r ^ 2)) ^ 2
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by
    simp [φ, div_self (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 two_ne_zero)).ne']
  have hα : 0 < α := lt_of_lt_of_le hβ hβα
  obtain ⟨s, hs_icc, hs_eq⟩ := intermediate_value_Icc zero_le_one
    (by fun_prop : Continuous φ).continuousOn
    (by rw [hφ0, hφ1]; exact ⟨div_nonneg hβ.le hα.le, (div_le_one hα).mpr hβα⟩)
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    subst h0; rw [hφ0] at hs_eq; exact (div_pos hβ hα).ne' hs_eq.symm
  refine ⟨s, ⟨lt_of_le_of_ne hs_icc.1 hs_ne.symm, hs_icc.2⟩, ?_⟩
  have hmul := congrArg (· * α) hs_eq
  dsimp only [φ] at hmul; rw [div_mul_cancel₀ _ hα.ne'] at hmul; exact hmul.symm

private lemma one_sub_le_lipschitzDerivConst_mul {r s α β : ℝ}
    (hr0 : 0 < r) (hr5 : r ^ 2 < 1 / 5) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hα : 0 < α) (hβ_eq : β = s * ((1 - s ^ 2 * r ^ 2) / (1 - r ^ 2)) ^ 2 * α) :
    1 - s ≤ lipschitzDerivConst r * (1 - β / α) := by
  let a : ℝ := r ^ 2; have ha_pos : 0 < a := sq_pos_of_pos hr0
  have h1a : 0 < 1 - a := by linarith [hr5]
  have h15a : 0 < 1 - 5 * a := by linarith [hr5]
  have hid : (1 - a) ^ 2 - s * (1 - s ^ 2 * a) ^ 2 - (1 - s) * (1 - a) * (1 - 5 * a) =
      a * (1 - s) ^ 2 * (4 + 2 * s - a * (4 + 3 * s + 2 * s ^ 2 + s ^ 3)) := by ring
  have hpoly_le : 4 + 3 * s + 2 * s ^ 2 + s ^ 3 ≤ 10 := by
    have : s ^ 2 ≤ 1 := by nlinarith
    have : s ^ 3 ≤ 1 := by nlinarith
    linarith
  have ha_mul : a * (4 + 3 * s + 2 * s ^ 2 + s ^ 3) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hpoly_le ha_pos.le).trans
      ((mul_le_mul_of_nonneg_right hr5.le (by norm_num)).trans_eq (by norm_num))
  have hnonneg : 0 ≤ a * (1 - s) ^ 2 * (4 + 2 * s - a * (4 + 3 * s + 2 * s ^ 2 + s ^ 3)) :=
    mul_nonneg (mul_nonneg ha_pos.le (sq_nonneg _)) (by linarith)
  have hineq : (1 - s) * (1 - a) * (1 - 5 * a) ≤ (1 - a) ^ 2 - s * (1 - s ^ 2 * a) ^ 2 := by
    linarith
  have hba : (1 - a) ^ 2 * (1 - β / α) = (1 - a) ^ 2 - s * (1 - s ^ 2 * a) ^ 2 := by
    rw [hβ_eq]; have hr1 : 1 - r ^ 2 ≠ 0 := h1a.ne'; dsimp only [a]; field_simp [hα.ne', hr1]
  rw [← hba] at hineq
  rw [lipschitzDerivConst_def, div_mul_eq_mul_div, le_div_iff₀ h15a]
  exact le_of_mul_le_mul_left (by linarith) h1a

/-- Quantitative difference bound for `restrictedFamilyOrder`: for `2 ≤ n`, `0 < r`, `r^2 < 1/5`,
and `0 < β ≤ α`, `0 ≤ μ_r(α) - μ_r(β) ≤ C(r) * (μ_r(α) / α) * (α - β)`. -/
theorem restrictedFamilyOrder_sub_le_of_le {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr5 : r ^ 2 < 1 / 5) {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α) :
    0 ≤ restrictedFamilyOrder n r α - restrictedFamilyOrder n r β ∧
      restrictedFamilyOrder n r α - restrictedFamilyOrder n r β ≤
        lipschitzDerivConst r * (restrictedFamilyOrder n r α / α) * (α - β) := by
  have hr1 : r < 1 := r_lt_one_of_sq_lt_one_fifth hr0 hr5
  have hα : 0 < α := lt_of_lt_of_le hβ hβα
  refine ⟨sub_nonneg.mpr (restrictedFamilyOrder_mono hn hr0 hr1.le hβα), ?_⟩
  obtain ⟨s, ⟨hs0, hs1⟩, hβ_eq⟩ := exists_dilation_param hr0 hr1 hβ hβα
  obtain ⟨f, hf_mem, hf_eq⟩ := exists_extremal_polydiskFamilyR hn hr0 hr1.le hα.le
  obtain ⟨hg_mem, hg_eq⟩ := dilation_mem_polydiskFamilyR hr0 hr1 hs0 hs1 hf_mem
  have hμ_ge : s * restrictedFamilyOrder n r α ≤ restrictedFamilyOrder n r β := by
    rw [← hf_eq, ← hg_eq]; rw [← hβ_eq] at hg_mem
    exact euclidNorm_cGrad_complexJacobian_le_restrictedFamilyOrder hg_mem
      (restrictedFamilyOrder_bddAbove hn hr0 hr1.le β)
  have h1s := one_sub_le_lipschitzDerivConst_mul hr0 hr5 hs0 hs1 hα hβ_eq
  calc restrictedFamilyOrder n r α - restrictedFamilyOrder n r β
      ≤ (1 - s) * restrictedFamilyOrder n r α := by linarith
    _ ≤ (lipschitzDerivConst r * (1 - β / α)) * restrictedFamilyOrder n r α :=
        mul_le_mul_of_nonneg_right h1s (restrictedFamilyOrder_nonneg n r α)
    _ = lipschitzDerivConst r * (restrictedFamilyOrder n r α / α) * (α - β) := by
        field_simp [hα.ne']

/-- For `2 ≤ n`, `0 < r`, and `r^2 < 1/5`, the restricted order `α ↦ μ_r(α)` is locally
Lipschitz on `(0, ∞)`. -/
theorem locallyLipschitzOn_restrictedFamilyOrder {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr5 : r ^ 2 < 1 / 5) :
    LocallyLipschitzOn (Set.Ioi (0 : ℝ)) (restrictedFamilyOrder n r) := by
  have hr1 : r < 1 := r_lt_one_of_sq_lt_one_fifth hr0 hr5
  have hC_pos : 0 < lipschitzDerivConst r :=
    lt_trans zero_lt_one (one_lt_lipschitzDerivConst hr0 hr5)
  intro α₀ hα₀; have hα₀_pos : 0 < α₀ := hα₀
  let K₀ : ℝ := lipschitzDerivConst r * (restrictedFamilyOrder n r (2 * α₀) / (α₀ / 2))
  have hK₀_nonneg : 0 ≤ K₀ :=
    mul_nonneg hC_pos.le (div_nonneg (restrictedFamilyOrder_nonneg _ _ _) (by positivity))
  let K : ℝ≥0 := ⟨K₀, hK₀_nonneg⟩
  refine ⟨K, Set.Ioo (α₀ / 2) (2 * α₀),
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  have hdiff_le : ∀ {u v : ℝ}, u ∈ Set.Ioo (α₀ / 2) (2 * α₀) →
      v ∈ Set.Ioo (α₀ / 2) (2 * α₀) → v ≤ u →
      restrictedFamilyOrder n r u - restrictedFamilyOrder n r v ≤ (K : ℝ) * (u - v) :=
    fun hu hv hvu ↦ (restrictedFamilyOrder_sub_le_of_le hn hr0 hr5
      (lt_trans (half_pos hα₀_pos) hv.1) hvu).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div₀ (restrictedFamilyOrder_nonneg n r (2 * α₀))
          (restrictedFamilyOrder_mono hn hr0 hr1.le hu.2.le) (half_pos hα₀_pos) hu.1.le)
        hC_pos.le) (sub_nonneg.mpr hvu))
  rcases le_total y x with hyx | hxy
  · have h0 := (restrictedFamilyOrder_sub_le_of_le hn hr0 hr5
      (lt_trans (half_pos hα₀_pos) hy.1) hyx).1
    rw [Real.dist_eq, abs_of_nonneg h0, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hdiff_le hx hy hyx
  · have h0 := (restrictedFamilyOrder_sub_le_of_le hn hr0 hr5
      (lt_trans (half_pos hα₀_pos) hx.1) hxy).1
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h0, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hdiff_le hy hx hxy

/-- Differential inequality `α d ≤ C(r) μ_r(α)` whenever `restrictedFamilyOrder n r` has a
within-`(0, ∞)` derivative `d` at `α > 0`. -/
theorem hasDerivWithinAt_restrictedFamilyOrder_le {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr5 : r ^ 2 < 1 / 5) {α d : ℝ} (hα : 0 < α)
    (hd : HasDerivWithinAt (restrictedFamilyOrder n r) d (Set.Ioi 0) α) :
    α * d ≤ lipschitzDerivConst r * restrictedFamilyOrder n r α := by
  let β : ℕ → ℝ := fun k ↦ α - α / ((k : ℝ) + 2)
  have hβ_mem : ∀ k : ℕ, β k ∈ Set.Ioi (0 : ℝ) \ {α} := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < α / ((k : ℝ) + 2) := div_pos hα (by positivity)
    refine ⟨sub_pos.mpr (div_lt_self hα (by linarith)), fun h ↦ ?_⟩
    linarith [Set.mem_singleton_iff.mp h]
  have hβ_tend : Tendsto β Filter.atTop (𝓝[Set.Ioi (0 : ℝ) \ {α}] α) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hβ_mem⟩
    have h0 : Tendsto (fun k : ℕ ↦ α / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [β] using tendsto_const_nhds.sub h0
  have hd_tend := ((hasDerivWithinAt_iff_tendsto_slope).mp hd).comp hβ_tend
  have hbound : ∀ k : ℕ, (slope (restrictedFamilyOrder n r) α ∘ β) k ≤
      lipschitzDerivConst r * (restrictedFamilyOrder n r α / α) := fun k ↦ by
    have hβ_lt : β k < α := by
      have : 0 < α / ((k : ℝ) + 2) := div_pos hα (by positivity); dsimp only [β]; linarith
    have hsub := (restrictedFamilyOrder_sub_le_of_le hn hr0 hr5 (hβ_mem k).1 hβ_lt.le).2
    rw [Function.comp_apply, slope_def_field]
    have heq : (restrictedFamilyOrder n r (β k) - restrictedFamilyOrder n r α) / (β k - α) =
        (restrictedFamilyOrder n r α - restrictedFamilyOrder n r (β k)) / (α - β k) := by
      have hne : α - β k ≠ 0 := sub_ne_zero.mpr hβ_lt.ne'
      field_simp [hne, sub_ne_zero.mpr hβ_lt.ne]; ring
    rw [heq]; exact (div_le_iff₀ (sub_pos.mpr hβ_lt)).mpr hsub
  calc α * d ≤ α * (lipschitzDerivConst r * (restrictedFamilyOrder n r α / α)) :=
        mul_le_mul_of_nonneg_left (le_of_tendsto hd_tend (Eventually.of_forall hbound)) hα.le
    _ = lipschitzDerivConst r * restrictedFamilyOrder n r α := by field_simp [hα.ne']

/-- Differential inequality `α d ≤ C(r) μ_r(α)` whenever `restrictedFamilyOrder n r` is
differentiable at `α > 0` with derivative `d`. -/
theorem hasDerivAt_restrictedFamilyOrder_le {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr5 : r ^ 2 < 1 / 5) {α d : ℝ} (hα : 0 < α)
    (hd : HasDerivAt (restrictedFamilyOrder n r) d α) :
    α * d ≤ lipschitzDerivConst r * restrictedFamilyOrder n r α :=
  hasDerivWithinAt_restrictedFamilyOrder_le hn hr0 hr5 hα hd.hasDerivWithinAt

/-- Power-law growth bound `μ_r(α) ≤ μ_r(α₁) * (α / α₁) ^ C(r)` for `2 ≤ n`, `0 < r`,
`r^2 < 1/5`, and `0 < α₁ ≤ α`. -/
theorem restrictedFamilyOrder_le_mul_rpow {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr5 : r ^ 2 < 1 / 5) {α₁ α : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α) :
    restrictedFamilyOrder n r α ≤
      restrictedFamilyOrder n r α₁ * (α / α₁) ^ lipschitzDerivConst r := by
  let C : ℝ := lipschitzDerivConst r
  have hC_pos : 0 < C := lt_trans zero_lt_one (one_lt_lipschitzDerivConst hr0 hr5)
  let L : ℝ := Real.log (α / α₁)
  have hL_nonneg : 0 ≤ L := Real.log_nonneg ((one_le_div hα₁).mpr hα)
  have hstep_ev : ∀ᶠ N : ℕ in Filter.atTop,
      restrictedFamilyOrder n r α ≤
        ((1 + (-C * L) / (N : ℝ)) ^ N)⁻¹ * restrictedFamilyOrder n r α₁ := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C * L)),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with N hCL hN_pos
    let q : ℝ := Real.exp (L / (N : ℝ)); let x : ℕ → ℝ := fun k ↦ α₁ * q ^ k
    have hx_pos : ∀ k, 0 < x k := fun k ↦ mul_pos hα₁ (pow_pos (Real.exp_pos _) k)
    have hx_step : ∀ k, x k ≤ x (k + 1) := fun k ↦ by
      dsimp only [x]; rw [pow_succ]
      nlinarith [hx_pos k, Real.one_le_exp (div_nonneg hL_nonneg hN_pos.le)]
    have hxN : x N = α := by
      dsimp only [x, q]; rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hN_pos.ne',
        Real.exp_log (div_pos (lt_of_lt_of_le hα₁ hα) hα₁)]; field_simp [hα₁.ne']
    let θ : ℝ := 1 + (-C * L) / (N : ℝ)
    have hθ_pos : 0 < θ := by
      dsimp only [θ]; rw [add_div_eq_mul_add_div _ _ hN_pos.ne']; exact div_pos (by linarith) hN_pos
    have h_ind : ∀ k, restrictedFamilyOrder n r (x k) ≤
        (θ⁻¹) ^ k * restrictedFamilyOrder n r α₁ := fun k ↦ by
      induction k with
      | zero => simp [x]
      | succ k ih =>
          have hsub := (restrictedFamilyOrder_sub_le_of_le hn hr0 hr5 (hx_pos k) (hx_step k)).2
          have hratio : 1 - x k / x (k + 1) ≤ L / (N : ℝ) := by
            have hdiv_eq : x k / x (k + 1) = Real.exp (-(L / (N : ℝ))) := by
              dsimp only [x, q]; rw [pow_succ, Real.exp_neg]
              field_simp [hα₁.ne', (pow_ne_zero k (Real.exp_ne_zero _))]
            rw [hdiv_eq]; linarith [Real.add_one_le_exp (-(L / (N : ℝ)))]
          have hrew : C * (restrictedFamilyOrder n r (x (k + 1)) / x (k + 1)) * (x (k + 1) - x k) =
              C * restrictedFamilyOrder n r (x (k + 1)) * (1 - x k / x (k + 1)) := by
            field_simp [(hx_pos (k + 1)).ne']
          rw [hrew] at hsub
          have hsub' := hsub.trans (mul_le_mul_of_nonneg_left hratio
            (mul_nonneg hC_pos.le (restrictedFamilyOrder_nonneg n r (x (k + 1)))))
          have hθ_mul : θ * restrictedFamilyOrder n r (x (k + 1)) ≤
              restrictedFamilyOrder n r (x k) := by
            have hθ_eq : θ * restrictedFamilyOrder n r (x (k + 1)) =
                restrictedFamilyOrder n r (x (k + 1)) -
                  C * restrictedFamilyOrder n r (x (k + 1)) * (L / (N : ℝ)) := by
              dsimp only [θ]; ring
            linarith
          have hstep1 : restrictedFamilyOrder n r (x (k + 1)) ≤
              θ⁻¹ * restrictedFamilyOrder n r (x k) := by
            calc restrictedFamilyOrder n r (x (k + 1))
                = θ⁻¹ * (θ * restrictedFamilyOrder n r (x (k + 1))) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul]
              _ ≤ θ⁻¹ * restrictedFamilyOrder n r (x k) :=
                  mul_le_mul_of_nonneg_left hθ_mul (inv_nonneg.mpr hθ_pos.le)
          calc restrictedFamilyOrder n r (x (k + 1))
              ≤ θ⁻¹ * ((θ⁻¹) ^ k * restrictedFamilyOrder n r α₁) :=
                hstep1.trans (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hθ_pos.le))
            _ = (θ⁻¹) ^ (k + 1) * restrictedFamilyOrder n r α₁ := by rw [pow_succ']; ring
    simpa [hxN, θ, inv_pow] using h_ind N
  have htend : Tendsto (fun N : ℕ ↦ ((1 + (-C * L) / (N : ℝ)) ^ N)⁻¹ *
        restrictedFamilyOrder n r α₁) Filter.atTop
      (𝓝 ((Real.exp (-C * L))⁻¹ * restrictedFamilyOrder n r α₁)) :=
    ((Real.tendsto_one_add_div_pow_exp (-C * L)).inv₀ (Real.exp_ne_zero _)).mul_const _
  refine (le_of_tendsto_of_tendsto tendsto_const_nhds htend hstep_ev).trans_eq ?_
  rw [Real.rpow_def_of_pos (div_pos (lt_of_lt_of_le hα₁ hα) hα₁), mul_comm L C, neg_mul,
    Real.exp_neg, inv_inv, mul_comm]

/-- Power-law growth bound `λ_α ≤ μ_r(α₁) * (α / α₁) ^ C(r)` for `2 ≤ n`, `0 < r`,
`r^2 < 1/5`, and `0 < α₁ ≤ α`. -/
theorem familyOrder_le_mul_rpow {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr5 : r ^ 2 < 1 / 5) {α₁ α : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α) :
    familyOrder n α ≤ restrictedFamilyOrder n r α₁ * (α / α₁) ^ lipschitzDerivConst r :=
  (familyOrder_le_restrictedFamilyOrder hn hr0
    (r_lt_one_of_sq_lt_one_fifth hr0 hr5).le α).trans
    (restrictedFamilyOrder_le_mul_rpow hn hr0 hr5 hα₁ hα)

end LipschitzGrowth

/-! ### 2. Exact Zero-Schwarzian Order `λ_0 = n + 1` and Asymptotic Order Bound -/

section ZeroAndAsymptoticOrder

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {u : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) : ∑ i ∈ s, u i ^ 2 ≤ (∑ i ∈ s, u i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      nlinarith [hu a (Finset.mem_insert_self a s),
        Finset.sum_nonneg fun i hi ↦ hu i (Finset.mem_insert_of_mem hi),
        ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)]

private lemma moebiusNormMap_mem_polydiskFamily_zero {n : ℕ} {a : Fin n → ℂ}
    (ha : ∑ i : Fin n, ‖a i‖ ≤ 1) : moebiusNormMap a ∈ polydiskFamily n 0 := by
  have hden : ∀ z ∈ polydisk n, 1 + ∑ i : Fin n, a i * z i ≠ 0 := fun z hz h0 ↦ by
    have hnorm : ‖∑ i : Fin n, a i * z i‖ < 1 := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha0
        have hsum_lt : ∑ i : Fin n, ‖a i * z i‖ < ∑ i : Fin n, ‖a i‖ :=
          Finset.sum_lt_sum (fun i _ ↦ by
            rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
              (mem_polydisk_iff.mp hz i).le)
            ⟨i₀, Finset.mem_univ i₀, by
              rw [norm_mul]; exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hi₀)
                (mem_polydisk_iff.mp hz i₀)⟩
        exact (norm_sum_le _ _).trans_lt (hsum_lt.trans_le ha)
    have hnorm1 : ‖∑ i : Fin n, a i * z i‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith
  have hmoeb_bih : IsLocallyBiholomorphicOn (moebiusNormMap a) (polydisk n) := by
    have hb := isLocallyBiholomorphicOn_moebiusNormMap a
    rw [isLocallyBiholomorphicOn_iff] at hb ⊢
    exact ⟨hb.1.mono (fun z hz ↦ hden z hz), fun z hz ↦ hb.2 z (hden z hz)⟩
  rw [mem_polydiskFamily_iff_bound]
  refine ⟨hmoeb_bih, moebiusNormMap_zero a, jacMatrix_moebiusNormMap_zero a, le_rfl,
    fun z hz v ↦ ?_⟩
  have hquad : schwarzianQuad (moebiusNormMap a) z v = 0 := by
    ext k; rw [schwarzianQuad_apply_eq_sum]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [schwarzianCoeff_moebiusNormMap_eq_zero a z (hden z hz) k i j, mul_zero]
  rw [hquad, bergmanNorm_zero_right, zero_mul]

private lemma schwarzianCoeff_eq_zero_of_polydiskFamily_zero {n : ℕ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n 0) :
    ∀ z ∈ polydisk n, ∀ k i j, schwarzianCoeff f k i j z = 0 := by
  obtain ⟨hf_bih, _, _, _, hbound⟩ := mem_polydiskFamily_iff_bound.mp hf
  have hf_diff := ((isLocallyBiholomorphicOn_iff f (polydisk n)).mp hf_bih).1
  have hquad0 : ∀ z ∈ polydisk n, ∀ v : Fin n → ℂ, schwarzianQuad f z v = 0 := fun z hz v ↦ by
    have hle := hbound z hz v; rw [zero_mul] at hle
    exact (bergmanNorm_eq_zero_iff hz _).mp (le_antisymm hle (bergmanNorm_nonneg _ _))
  intro z hz k i j
  by_cases hij : i = j
  · subst hij; rw [← schwarzianQuad_single_apply f z k i, hquad0 z hz _, Pi.zero_apply]
  · have hpol := schwarzianQuad_polarize (isOpen_polydisk n) hf_diff hz k i j
    rw [hquad0 z hz _, hquad0 z hz _, Pi.zero_apply, sub_self] at hpol
    exact (mul_eq_zero.mp hpol.symm).resolve_left (by norm_num)

/-- Exact zero-Schwarzian order `λ_0 = n + 1` in dimension `2 ≤ n`. -/
theorem familyOrder_zero_eq {n : ℕ} (hn : 2 ≤ n) : familyOrder n 0 = (n : ℝ) + 1 := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  let i₀ : Fin n := ⟨0, hn_pos⟩; let a₀ : Fin n → ℂ := Pi.single i₀ (-1 : ℂ)
  have hf₀_mem : moebiusNormMap a₀ ∈ polydiskFamily n 0 :=
    moebiusNormMap_mem_polydiskFamily_zero <| by
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [a₀, hi])
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]; simp [a₀]
  have hf₀_norm : euclidNorm (cGrad (complexJacobian (moebiusNormMap a₀)) 0) = (n : ℝ) + 1 := by
    rw [cGrad_complexJacobian_moebiusNormMap_zero, euclidNorm_smul]
    have hc : ‖-((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [norm_neg, hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hc, show euclidNorm a₀ = 1 by simp [a₀], mul_one]
  have hlower : (n : ℝ) + 1 ≤ familyOrder n 0 := by
    rw [← hf₀_norm]; exact euclidNorm_cGrad_complexJacobian_le_familyOrder hf₀_mem
      (familyOrder_bddAbove hn 0)
  have hupper : familyOrder n 0 ≤ (n : ℝ) + 1 := by
    refine ((familyOrder_le_iff 0 ((n : ℝ) + 1)).mpr ⟨by positivity, ?_⟩).2
    intro f hf
    obtain ⟨hf_bih, hf0, hjac0, _, _⟩ := mem_polydiskFamily_iff_bound.mp hf
    obtain ⟨A, _, hden, hfeq⟩ :=
      (schwarzianCoeff_eq_zero_iff_moebiusTransform hn (isOpen_polydisk n)
        (convex_polydisk n).isPreconnected ⟨0, zero_mem_polydisk n⟩ hf_bih).mp
        (schwarzianCoeff_eq_zero_of_polydiskFamily_zero hf)
    have h0_mem := zero_mem_polydisk n
    have hA00_ne : A 0 0 ≠ 0 := by simpa [moebiusLinearForm_def] using hden 0 h0_mem
    have hAm0 : ∀ m : Fin n, A m.succ 0 = 0 := fun m ↦ by
      have hfm := congrFun (hfeq 0 h0_mem) m
      rw [hf0, Pi.zero_apply, moebiusTransform_apply] at hfm
      simp only [moebiusLinearForm_def, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero] at hfm
      exact (div_eq_zero_iff.mp hfm.symm).resolve_right hA00_ne
    have hjac_M : jacMatrix (moebiusTransform A) 0 = 1 := by
      ext l j; rw [jacMatrix_apply]
      have hev : (fun w ↦ moebiusTransform A w l) =ᶠ[𝓝 (0 : Fin n → ℂ)] fun w ↦ f w l := by
        filter_upwards [(isOpen_polydisk n).mem_nhds h0_mem] with w hw
        exact congrFun (hfeq w hw).symm l
      rw [cPartial_def, hev.fderiv_eq, ← cPartial_def, ← jacMatrix_apply, hjac0]
    have hA_diag : ∀ m j : Fin n, A m.succ j.succ = if m = j then A 0 0 else 0 := fun m j ↦ by
      have hl_eq : ∀ α : Fin (n + 1), moebiusLinearForm A α =
          fun w ↦ A α 0 + ∑ k : Fin n, A α k.succ * w k :=
        fun α ↦ funext fun w ↦ moebiusLinearForm_def A α w
      have hdiff_lin : ∀ α : Fin (n + 1), DifferentiableAt ℂ (moebiusLinearForm A α) 0 := fun α ↦ by
        rw [hl_eq α]; exact (differentiableAt_const _).add (DifferentiableAt.fun_sum fun k _ ↦
          (differentiableAt_const _).mul (differentiable_apply k 0))
      have hc_m : cPartial j (moebiusLinearForm A m.succ) 0 = A m.succ j.succ := by
        let p : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := fun k ↦
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k
        have hfd : HasFDerivAt (moebiusLinearForm A m.succ)
            (∑ k : Fin n, A m.succ k.succ • p k) 0 := by
          rw [hl_eq m.succ]
          exact (HasFDerivAt.fun_sum fun k _ ↦ (p k).hasFDerivAt.const_mul _).const_add _
        rw [cPartial_def, hfd.fderiv, sum_apply]; simp [p, Pi.single_apply, smul_eq_mul]
      have h00 : moebiusLinearForm A 0 0 = A 0 0 := by simp [moebiusLinearForm_def]
      have hinv : HasFDerivAt (fun w ↦ (moebiusLinearForm A 0 w)⁻¹)
          (-(A 0 0 ^ 2)⁻¹ • fderiv ℂ (moebiusLinearForm A 0) 0) 0 := by
        refine ((hasFDerivAt_inv (by rw [h00]; exact hA00_ne)).comp 0
          (hdiff_lin 0).hasFDerivAt).congr_fderiv ?_
        ext v; simp [h00, smul_eq_mul, mul_comm]
      have hdiv_fd : HasFDerivAt (fun w ↦ moebiusTransform A w m)
          (moebiusLinearForm A m.succ 0 •
            (-(A 0 0 ^ 2)⁻¹ • fderiv ℂ (moebiusLinearForm A 0) 0) +
            (moebiusLinearForm A 0 0)⁻¹ • fderiv ℂ (moebiusLinearForm A m.succ) 0) 0 := by
        simpa only [moebiusTransform_apply, div_eq_mul_inv] using
          (hdiff_lin m.succ).hasFDerivAt.fun_mul hinv
      have hmj : jacMatrix (moebiusTransform A) 0 m j = A m.succ j.succ / A 0 0 := by
        rw [jacMatrix_apply, cPartial_def]
        change fderiv ℂ (fun w ↦ moebiusTransform A w m) 0 (Pi.single j 1) = _
        rw [hdiv_fd.fderiv]
        have hm0 : moebiusLinearForm A m.succ 0 = 0 := by simp [moebiusLinearForm_def, hAm0 m]
        simp only [add_apply, smul_apply, hm0, smul_eq_mul, zero_mul, zero_add, h00,
          ← cPartial_def, hc_m]; ring
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M m j) hjac_M
      rw [hmj, Matrix.one_apply] at h1
      by_cases hmj' : m = j
      · simp only [hmj', ↓reduceIte] at h1 ⊢; exact ((div_eq_iff hA00_ne).mp h1).trans (one_mul _)
      · simp only [hmj', ↓reduceIte] at h1 ⊢; exact (div_eq_zero_iff.mp h1).resolve_right hA00_ne
    let a : Fin n → ℂ := fun j ↦ A 0 j.succ / A 0 0
    have ha_den : ∀ z ∈ polydisk n, 1 + ∑ j : Fin n, a j * z j ≠ 0 := fun z hz h0 ↦ by
      apply hden z hz; rw [moebiusLinearForm_def]
      have hmul : A 0 0 + ∑ j : Fin n, A 0 j.succ * z j =
          A 0 0 * (1 + ∑ j : Fin n, a j * z j) := by
        rw [mul_add, mul_one, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [a]; field_simp [hA00_ne]
      rw [hmul, h0, mul_zero]
    have hf_moeb : EqOn f (moebiusNormMap a) (polydisk n) := fun z hz ↦ by
      ext m; rw [hfeq z hz, moebiusTransform_apply, moebiusNormMap_apply]
      have hnum : moebiusLinearForm A m.succ z = A 0 0 * z m := by
        rw [moebiusLinearForm_def, hAm0 m, zero_add]; simp_rw [hA_diag m, ite_mul, zero_mul]; simp
      have hden_z : moebiusLinearForm A 0 z = A 0 0 * (1 + ∑ j : Fin n, a j * z j) := by
        rw [moebiusLinearForm_def, mul_add, mul_one, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [a]; field_simp [hA00_ne]
      rw [hnum, hden_z]; exact mul_div_mul_left _ _ hA00_ne
    have ha_sum : ∑ j : Fin n, ‖a j‖ ≤ 1 := by
      by_contra hgt; push Not at hgt; let S : ℝ := ∑ j : Fin n, ‖a j‖
      have ht_pos : 0 < S⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hgt)
      have ht_lt1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      let z : Fin n → ℂ := fun j ↦
        if a j = 0 then 0 else -(((S⁻¹ : ℝ) : ℂ) * ((‖a j‖ : ℝ) : ℂ) / a j)
      have hz_mem : z ∈ polydisk n := by
        rw [mem_polydisk_iff]; intro j; by_cases hj : a j = 0
        · simp [z, hj]
        · simp only [z, hj, ↓reduceIte, norm_neg, norm_div, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos ht_pos, abs_of_nonneg (norm_nonneg (a j))]
          rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hj)]; exact ht_lt1
      have hsum_zero : 1 + ∑ j : Fin n, a j * z j = 0 := by
        have hterm : ∀ j : Fin n, a j * z j = -((S⁻¹ : ℂ) * (‖a j‖ : ℂ)) := fun j ↦ by
          by_cases hj : a j = 0
          · simp [z, hj]
          · simp only [z, hj, ↓reduceIte, mul_neg]; congr 1
            rw [Complex.ofReal_inv]; field_simp [hj]
        simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
        rw [show (∑ x : Fin n, ‖a x‖) = S from rfl, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (lt_trans zero_lt_one hgt).ne']; norm_num
      exact ha_den z hz_mem hsum_zero
    have hgrad_eq : cGrad (complexJacobian f) 0 =
        cGrad (complexJacobian (moebiusNormMap a)) 0 := by
      have hev : complexJacobian f =ᶠ[𝓝 (0 : Fin n → ℂ)] complexJacobian (moebiusNormMap a) := by
        filter_upwards [(isOpen_polydisk n).mem_nhds h0_mem] with w hw
        rw [complexJacobian_def, complexJacobian_def]; congr 1; ext l m
        rw [jacMatrix_apply, jacMatrix_apply]
        exact cPartial_congr (isOpen_polydisk n) (fun x hx ↦ congrFun (hf_moeb hx) l) hw m
      ext i; rw [cGrad_apply, cGrad_apply, cPartial_def, cPartial_def, hev.fderiv_eq]
    rw [hgrad_eq, cGrad_complexJacobian_moebiusNormMap_zero, euclidNorm_smul]
    have hc : ‖-((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [norm_neg, hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have heuc_le : euclidNorm a ≤ ∑ j : Fin n, ‖a j‖ := by
      rw [euclidNorm_def]; exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
        sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦ norm_nonneg (a j)⟩
    rw [hc]
    exact (mul_le_mul_of_nonneg_left (heuc_le.trans ha_sum) (by positivity)).trans_eq (mul_one _)
  exact le_antisymm hupper hlower

/-- Right-continuity of the order `α ↦ familyOrder n α` at `α = 0` (`2 ≤ n`):
`lim_{α → 0⁺} λ_α = λ_0 = n + 1`. -/
theorem tendsto_familyOrder_nhdsWithin_zero {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (familyOrder n) (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℝ) + 1)) := by
  let S : Set ℝ := familyOrder n '' Set.Ioi (0 : ℝ)
  have hS_ne : S.Nonempty := (Set.nonempty_Ioi (a := (0 : ℝ))).image _
  have hbdd : BddBelow S :=
    ⟨(n : ℝ) + 1, by
      rintro _ ⟨α, hα, rfl⟩
      rw [← familyOrder_zero_eq hn]
      exact familyOrder_mono (le_of_lt hα) (familyOrder_bddAbove hn α)⟩
  let L : ℝ := sInf S
  have hL_tend : Tendsto (familyOrder n) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlt_L : sInf S < L + ε := by change L < L + ε; linarith
    obtain ⟨y, ⟨δ, hδ, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_L
    refine ⟨δ, hδ, fun {α} hα hdist ↦ ?_⟩
    have hα_pos : 0 < α := hα
    have hα_lt : α < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos] at hdist; exact hdist
    have hL_le : L ≤ familyOrder n α := csInf_le hbdd ⟨α, hα_pos, rfl⟩
    have hα_le : familyOrder n α ≤ familyOrder n δ :=
      familyOrder_mono hα_lt.le (familyOrder_bddAbove hn δ)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hL_le)]
    linarith
  suffices hL_eq : L = (n : ℝ) + 1 by rwa [← hL_eq]
  have hge : (n : ℝ) + 1 ≤ L := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨α, hα, rfl⟩
    rw [← familyOrder_zero_eq hn]
    exact familyOrder_mono (le_of_lt hα) (familyOrder_bddAbove hn α)
  -- Sequence α_k = 1 / (k + 1) → 0⁺
  let α_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hα_pos : ∀ k, 0 < α_seq k := fun k ↦ by dsimp [α_seq]; positivity
  have hα_le1 : ∀ k, α_seq k ≤ 1 := fun k ↦ by
    dsimp [α_seq]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hα_tend0 : Tendsto α_seq Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF_mem hF_eq using fun k ↦ exists_extremal_polydiskFamily hn (hα_pos k).le
  have hF_in1 : ∀ k, F k ∈ polydiskFamily n 1 := fun k ↦ polydiskFamily_mono (hα_le1 k) (hF_mem k)
  obtain ⟨φ, hφ, f_lim, hf_lim_in1, hf_conv, hgrad_tend⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_polydiskFamily hn hF_in1
  obtain ⟨hf_lim_bih, hf_lim_0, hf_lim_jac0, _, _⟩ := mem_polydiskFamily_iff_bound.mp hf_lim_in1
  have hFk_diff : ∀ k, DifferentiableOn ℂ (F (φ k)) (polydisk n) := fun k ↦
    ((isLocallyBiholomorphicOn_iff _ _).mp (mem_polydiskFamily_iff_bound.mp (hF_in1 (φ k))).1).1
  have hsum_tend : ∀ {F : ℕ → Fin n → ℂ} {f : Fin n → ℂ},
      (∀ i, Tendsto (fun k ↦ F k i) Filter.atTop (𝓝 (f i))) →
      Tendsto (fun k ↦ ∑ i : Fin n, F k i) Filter.atTop (𝓝 (∑ i : Fin n, f i)) := fun hF ↦
    (show Continuous (fun g : Fin n → ℂ ↦ ∑ i, g i) by fun_prop).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hF)
  have hf_lim_in0 : f_lim ∈ polydiskFamily n 0 := by
    rw [mem_polydiskFamily_iff_bound]
    refine ⟨hf_lim_bih, hf_lim_0, hf_lim_jac0, le_rfl, fun z hz v ↦ ?_⟩
    rw [zero_mul]
    have hquad_tend : Tendsto (fun k ↦ schwarzianQuad (F (φ k)) z v) Filter.atTop
        (𝓝 (schwarzianQuad f_lim z v)) := by
      rw [tendsto_pi_nhds]; intro c; simp_rw [schwarzianQuad_apply_eq_sum]
      exact hsum_tend fun i ↦ hsum_tend fun j ↦
        tendsto_const_nhds.mul (tendsto_schwarzianCoeff_of_tendstoLocallyUniformlyOn
          (isOpen_polydisk n) hFk_diff hf_conv hz
          (((isLocallyBiholomorphicOn_iff _ _).mp hf_lim_bih).2 z hz) c i j)
    have hcont : Continuous (fun w : Fin n → ℂ ↦ bergmanNorm z w) := by
      simp_rw [bergmanNorm_def, bergmanNormSq_def]; fun_prop
    have hrhs_tend : Tendsto (fun k ↦ α_seq (φ k) * bergmanNorm z v ^ 2) Filter.atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_apply] using
        (hα_tend0.comp hφ.tendsto_atTop).mul_const (bergmanNorm z v ^ 2)
    exact le_of_tendsto_of_tendsto (hcont.continuousAt.tendsto.comp hquad_tend) hrhs_tend
      (Eventually.of_forall fun k ↦ (mem_polydiskFamily_iff_bound.mp (hF_mem (φ k))).2.2.2.2 z hz v)
  have hf_lim_le : euclidNorm (cGrad (complexJacobian f_lim) 0) ≤ (n : ℝ) + 1 := by
    rw [← familyOrder_zero_eq hn]
    exact euclidNorm_cGrad_complexJacobian_le_familyOrder hf_lim_in0 (familyOrder_bddAbove hn 0)
  have hcont_euc : Continuous (fun v : Fin n → ℂ ↦ euclidNorm v) := by
    simp_rw [euclidNorm_def]; fun_prop
  have ht_norm : Tendsto (fun k ↦ familyOrder n (α_seq (φ k))) Filter.atTop
      (𝓝 (euclidNorm (cGrad (complexJacobian f_lim) 0))) := by
    have heq : (fun k ↦ familyOrder n (α_seq (φ k))) =
        fun k ↦ euclidNorm (cGrad (complexJacobian (F (φ k))) 0) :=
      funext fun k ↦ (hF_eq (φ k)).symm
    rw [heq]; exact hcont_euc.continuousAt.tendsto.comp hgrad_tend
  have hα_nhds : Tendsto (fun k ↦ α_seq (φ k)) Filter.atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hα_tend0.comp hφ.tendsto_atTop,
      Eventually.of_forall fun k ↦ hα_pos (φ k)⟩
  have hL_eq_norm : L = euclidNorm (cGrad (complexJacobian f_lim) 0) :=
    tendsto_nhds_unique (hL_tend.comp hα_nhds) ht_norm
  linarith [hge, hf_lim_le, hL_eq_norm]

/-- **Asymptotic upper bound for the order `λ_α`**: for every `2 ≤ n` and `σ > 0`, there exists
`m > 0` (depending on `σ` and `n`) such that `familyOrder n α ≤ 2 * (n + 1) + m * α ^ (1 + σ)` for
all `0 ≤ α`. -/
theorem exists_familyOrder_le_add_rpow {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    ∃ m > 0, ∀ {α : ℝ}, 0 ≤ α →
      familyOrder n α ≤ 2 * ((n : ℝ) + 1) + m * α ^ (1 + σ) := by
  let r : ℝ := Real.sqrt (σ / (4 + 5 * σ))
  have hden_pos : 0 < 4 + 5 * σ := by positivity
  have hr_sq : r ^ 2 = σ / (4 + 5 * σ) := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos hσ hden_pos)
  have hr5 : r ^ 2 < 1 / 5 := by
    rw [hr_sq, div_lt_div_iff₀ hden_pos (by norm_num)]; linarith
  have hCr : lipschitzDerivConst r = 1 + σ := by
    rw [lipschitzDerivConst_def, hr_sq]; field_simp [hden_pos.ne']; ring
  -- Choose α₁ > 0 so that λ_{α₁} ≤ 2 (n + 1)
  have htend := tendsto_familyOrder_nhdsWithin_zero hn
  obtain ⟨δ, hδ, hδ_prop⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp htend ((n : ℝ) + 1) (by positivity)
  let α₁ : ℝ := δ / 2
  have hα₁_pos : 0 < α₁ := half_pos hδ
  have hα₁_lt : familyOrder n α₁ < 2 * ((n : ℝ) + 1) := by
    have hd : dist (familyOrder n α₁) ((n : ℝ) + 1) < (n : ℝ) + 1 :=
      hδ_prop hα₁_pos (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hα₁_pos]; dsimp only [α₁]; linarith)
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  let m : ℝ := max 1 (restrictedFamilyOrder n r α₁ / α₁ ^ (1 + σ))
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨m, hm_pos, fun {α} hα ↦ ?_⟩
  have hm_term_nonneg : 0 ≤ m * α ^ (1 + σ) := mul_nonneg hm_pos.le (Real.rpow_nonneg hα _)
  by_cases hle : α ≤ α₁
  · have hmon : familyOrder n α ≤ familyOrder n α₁ :=
      familyOrder_mono hle (familyOrder_bddAbove hn α₁)
    linarith
  · push Not at hle
    have hpow_pos : 0 < α₁ ^ (1 + σ) := Real.rpow_pos_of_pos hα₁_pos _
    have hgrowth := familyOrder_le_mul_rpow hn hr0 hr5 hα₁_pos hle.le
    rw [hCr, Real.div_rpow hα hα₁_pos.le] at hgrowth
    have hrew : restrictedFamilyOrder n r α₁ * (α ^ (1 + σ) / α₁ ^ (1 + σ)) =
        (restrictedFamilyOrder n r α₁ / α₁ ^ (1 + σ)) * α ^ (1 + σ) := by ring
    rw [hrew] at hgrowth
    have hle_m : (restrictedFamilyOrder n r α₁ / α₁ ^ (1 + σ)) * α ^ (1 + σ) ≤
        m * α ^ (1 + σ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hα _)
    have hn_pos : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by positivity
    linarith

end ZeroAndAsymptoticOrder

end Papers.arxiv_2208_06934

end
