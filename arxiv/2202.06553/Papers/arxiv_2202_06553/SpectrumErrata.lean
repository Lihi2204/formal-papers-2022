module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, A. Ebadian, S. Esmaeili,
   "Composition operators on Harmonic Bloch-type spaces", arXiv:2202.06553,
   https://arxiv.org/abs/2202.06553. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HarmonicBloch.Basic
public import PaperLib.Analysis.Complex.HarmonicBloch.Defs
public import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
public import Papers.arxiv_2202_06553.Defs

import PaperLib.Analysis.Complex.HarmonicBloch.WeakNull
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Section 1 Spectrum Refutations and Partial Repairs for `arxiv-2202.06553`

Formalizes the Case-2 disproofs and sound partial results for Section 1 of
`main.tex` (`arXiv:2202.06553`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* Non-harmonicity of `z * star z` (`not_harmonicOnNhd_z_mul_conj`).
* Refutation of the `m`-uniform evaluation estimate (`lemma1_1_refuted`) and true fixed-`m` bound
  (`lemma1_1_fixed_m_bound`).
* Refutation of the lower evaluation comparison at `w = 0` (`lemma1_2_refuted`).
* Spectrum inclusions (`lemma1_4_spectrum_subset`, `lemma1_4_conj_spectrum_subset`), eigenvalue
  classification (`lemma1_4_eigenvalue_classification`), and refutations (`lemma1_4_refuted`,
  `theorem1_5_refuted`, `corollary1_6_refuted`).
* Joint non-vacuity of the Section 1 hypotheses (`section1_standing_hypotheses_nonvacuous`).

## Main declarations

* `Papers.arxiv_2202_06553.not_harmonicOnNhd_z_mul_conj`
* `Papers.arxiv_2202_06553.lemma1_1_refuted`, `Papers.arxiv_2202_06553.lemma1_1_fixed_m_bound`
* `Papers.arxiv_2202_06553.lemma1_2_refuted`
* `Papers.arxiv_2202_06553.lemma1_4_spectrum_subset`,
  `Papers.arxiv_2202_06553.lemma1_4_conj_spectrum_subset`,
  `Papers.arxiv_2202_06553.lemma1_4_eigenvalue_classification`,
  `Papers.arxiv_2202_06553.lemma1_4_refuted`
* `Papers.arxiv_2202_06553.theorem1_5_refuted`,
  `Papers.arxiv_2202_06553.corollary1_6_refuted`,
  `Papers.arxiv_2202_06553.section1_standing_hypotheses_nonvacuous`

## Source correspondence & errata

Corresponds to `main.tex` lines 156–306 (,
, ,  at L182,  at L302). Errata:
`main.tex:156` (`z^m HB(α)` is non-harmonic), `lem11` (`lemma1_1_refuted`, repaired for fixed
`m ≥ 1` in `lemma1_1_fixed_m_bound`), `lem12` (`lemma1_2_refuted`), and `lem14`/`t15`/`t7`
(`lemma1_4_refuted`, `theorem1_5_refuted`, `corollary1_6_refuted`).
-/

public section

namespace Papers.arxiv_2202_06553

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate Real

section PrivateHelpers

private lemma eventuallyEq_on_ball' {f g : ℂ → ℂ} (heq : EqOn f g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f =ᶠ[𝓝 z] g :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩

private lemma planarWirtingerDeriv_id_mul_star (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ w * star w) z = star z := by
  have hid : HasFDerivAt (fun w : ℂ ↦ w) (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
  have hconj : HasFDerivAt (fun w : ℂ ↦ star w) conjCLE.toContinuousLinearMap z :=
    conjCLE.toContinuousLinearMap.hasFDerivAt
  have hfun : ((fun w : ℂ ↦ w) * fun w : ℂ ↦ star w) = fun w ↦ w * star w := rfl
  rw [planarWirtingerDeriv_eq_fderiv, ← hfun, (hid.mul hconj).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_one, mul_one, Complex.conj_I, mul_neg]
  ring_nf; simp only [I_sq]; ring

private lemma conjMonomial_mem_harmonicBlochOrderSubspace {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    HarmonicBlochSpace.conjMonomial hα m ∈ harmonicBlochOrderSubspace α m := by
  refine mem_harmonicBlochOrderSubspace_iff.mpr ⟨fun hm ↦ ?_, fun k hk ↦ ?_⟩
  · rw [HarmonicBlochSpace.conjMonomial_apply_of_mem hα m (mem_ball_self one_pos),
      star_zero, zero_pow (by omega)]
  · have hev1 : planarWirtingerDeriv (HarmonicBlochSpace.conjMonomial hα m) =ᶠ[𝓝 0] 0 := by
      filter_upwards [ball_mem_nhds 0 one_pos] with z hz
      exact HarmonicBlochSpace.planarWirtingerDeriv_conjMonomial_of_mem hα m hz
    have hev2 : (fun z ↦ star (planarWirtingerDerivBar
        (HarmonicBlochSpace.conjMonomial hα m) z)) =ᶠ[𝓝 0]
        fun z : ℂ ↦ (m : ℂ) * z ^ (m - 1) := by
      filter_upwards [ball_mem_nhds 0 one_pos] with z hz
      rw [HarmonicBlochSpace.planarWirtingerDerivBar_conjMonomial_of_mem hα m hz, star_mul',
        star_natCast, star_pow, star_star]
    refine ⟨by rw [hev1.iteratedDeriv_eq, iteratedDeriv_const_zero], ?_⟩
    rw [hev2.iteratedDeriv_eq, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs with heq
    · exact absurd heq (by omega)
    · simp

private lemma symmMonomial_mem_harmonicBlochOrderSubspace {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    HarmonicBlochSpace.symmMonomial hα m ∈ harmonicBlochOrderSubspace α m := by
  rw [HarmonicBlochSpace.symmMonomial_def]
  exact Submodule.add_mem _ (monomial_mem_harmonicBlochOrderSubspace hα m)
    (conjMonomial_mem_harmonicBlochOrderSubspace hα m)

private lemma analytic_zero_order_bound {α : ℝ} (hα : 1 < α) (m : ℕ)
    {φ : ℂ → ℂ} (hφ_an : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1)) (hφ0 : φ 0 = 0)
    (hφ_order : ∀ k : ℕ, k < m → iteratedDeriv k φ 0 = 0) {B : ℝ} (hB_nn : 0 ≤ B)
    (hφ_deriv : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv φ z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-α) * B)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖φ w‖ ≤ (4 / 3 : ℝ) ^ m * ((3 / 4 : ℝ) * (16 / 7 : ℝ) ^ α) * B * ‖w‖ ^ m := by
  obtain ⟨F, hF0, hF_eq⟩ := (hφ_an 0 (mem_ball_self one_pos)).exists_eq_sum_add_pow_mul m
  have hF_mul : ∀ z : ℂ, φ z = z ^ m * F z := fun z ↦ by
    have hsum : ∑ i ∈ Finset.range m, (z ^ i / i.factorial) • iteratedDeriv i φ 0 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hφ_order i (Finset.mem_range.mp hi), smul_zero]
    have hz := hF_eq z; rwa [hsum, zero_add, smul_eq_mul] at hz
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; exact hF0
    · refine ((hφ_an z hz).div (analyticAt_id.pow m) (pow_ne_zero m hz0)).congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with u hu
      exact (eq_div_of_mul_eq (pow_ne_zero m hu) ((mul_comm _ _).trans (hF_mul u).symm)).symm
  have hcl_sub : closedBall (0 : ℂ) (3 / 4) ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (by norm_num)
  have hcl : closure (ball (0 : ℂ) (3 / 4)) = closedBall (0 : ℂ) (3 / 4) :=
    closure_ball 0 (by norm_num)
  have hF_dc : DiffContOnCl ℂ F (ball (0 : ℂ) (3 / 4)) :=
    ⟨fun z hz ↦ (hF_an z (hcl_sub (ball_subset_closedBall hz))).differentiableAt
      |>.differentiableWithinAt,
     fun z hz ↦ (hF_an z (hcl_sub (by rwa [hcl] at hz))).continuousAt.continuousWithinAt⟩
  have hφ_lip : ∀ ζ ∈ closedBall (0 : ℂ) (3 / 4),
      ‖φ ζ‖ ≤ (3 / 4 : ℝ) * (16 / 7 : ℝ) ^ α * B := fun ζ hζ ↦ by
    have hbd : ∀ z ∈ closedBall (0 : ℂ) (3 / 4), ‖deriv φ z‖ ≤ (16 / 7 : ℝ) ^ α * B :=
      fun z hz ↦ by
        have hz34 : ‖z‖ ≤ 3 / 4 := mem_closedBall_zero_iff.mp hz
        have hrpow : (1 - ‖z‖ ^ 2) ^ (-α) ≤ (16 / 7 : ℝ) ^ α := by
          calc (1 - ‖z‖ ^ 2) ^ (-α) ≤ (7 / 16 : ℝ) ^ (-α) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith [norm_nonneg z])
                  (by linarith)
            _ = (16 / 7 : ℝ) ^ α := by
                rw [show (7 / 16 : ℝ) = (16 / 7 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
                  Real.rpow_neg (by norm_num), inv_inv]
        exact (hφ_deriv z (hcl_sub hz)).trans (mul_le_mul_of_nonneg_right hrpow hB_nn)
    have hmv := (convex_closedBall (0 : ℂ) (3 / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hφ_an z (hcl_sub hz)).differentiableAt) hbd
      (mem_closedBall_self (by norm_num)) hζ
    rw [hφ0, sub_zero, sub_zero] at hmv
    nlinarith [mem_closedBall_zero_iff.mp hζ,
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hζ)
        (show 0 ≤ (16 / 7 : ℝ) ^ α * B by positivity)]
  have hF_bd : ‖F w‖ ≤ (4 / 3 : ℝ) ^ m * ((3 / 4 : ℝ) * (16 / 7 : ℝ) ^ α) * B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hF_dc (fun ζ hζ ↦ ?_)
      (by rw [hcl, mem_closedBall_zero_iff]; linarith)
    have hζ_sph : ζ ∈ sphere (0 : ℂ) (3 / 4) := by
      rwa [frontier_ball (0 : ℂ) (by norm_num)] at hζ
    have h1 := congrArg norm (hF_mul ζ)
    rw [norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hζ_sph] at h1
    have hF_eq_div : ‖F ζ‖ = ‖φ ζ‖ / (3 / 4 : ℝ) ^ m :=
      eq_div_of_mul_eq (by positivity) ((mul_comm _ _).trans h1.symm)
    rw [hF_eq_div, div_eq_mul_inv, ← inv_pow, show ((3 / 4 : ℝ)⁻¹) = (4 / 3 : ℝ) by norm_num]
    nlinarith [hφ_lip ζ (sphere_subset_closedBall hζ_sph),
      show (0 : ℝ) ≤ (4 / 3 : ℝ) ^ m by positivity]
  calc ‖φ w‖ = ‖w‖ ^ m * ‖F w‖ := by rw [hF_mul w, norm_mul, norm_pow]
    _ ≤ ‖w‖ ^ m * ((4 / 3 : ℝ) ^ m * ((3 / 4 : ℝ) * (16 / 7 : ℝ) ^ α) * B) :=
        mul_le_mul_of_nonneg_left hF_bd (pow_nonneg (norm_nonneg w) m)
    _ = (4 / 3 : ℝ) ^ m * ((3 / 4 : ℝ) * (16 / 7 : ℝ) ^ α) * B * ‖w‖ ^ m := by ring

private lemma analyticAt_zero_factor {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ (∀ z : ℂ, φ z = z * ψ z) ∧ ψ 0 = deriv φ 0 := by
  obtain ⟨ψ, hψ_an, hψ_eq⟩ := hφ.exists_eq_sum_add_pow_mul 1
  have hφ_mul : ∀ z : ℂ, φ z = z * ψ z := fun z ↦ by simpa [hφ0] using hψ_eq z
  have hψ0 : ψ 0 = deriv φ 0 := by
    have hd : HasDerivAt (fun z : ℂ ↦ z * ψ z) (1 * ψ 0 + 0 * deriv ψ 0) 0 :=
      (hasDerivAt_id 0).mul hψ_an.differentiableAt.hasDerivAt
    rw [show φ = fun z : ℂ ↦ z * ψ z from funext hφ_mul, hd.deriv]; simp
  exact ⟨ψ, hψ_an, hφ_mul, hψ0⟩

private lemma analytic_zero_comp_pow {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0)
    (m : ℕ) : ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧
      ∀ z : ℂ, φ z ^ m = deriv φ 0 ^ m * z ^ m + z ^ (m + 1) * Q z := by
  obtain ⟨ψ, hψ_an, hφ_mul, hψ0⟩ := analyticAt_zero_factor hφ hφ0
  obtain ⟨Q, hQ_an, hQ_eq⟩ := (hψ_an.pow m).exists_eq_sum_add_pow_mul 1
  refine ⟨Q, hQ_an, fun z ↦ ?_⟩
  have h1 : ψ z ^ m = deriv φ 0 ^ m + z * Q z := by simpa [hψ0] using hQ_eq z
  rw [hφ_mul z, mul_pow, h1, pow_succ]; ring

private lemma analytic_zero_comp_pow_mul_deriv {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = 0) (i : ℕ) : ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧
      ∀ z : ℂ, φ z ^ i * deriv φ z = deriv φ 0 ^ (i + 1) * z ^ i + z ^ (i + 1) * U z := by
  obtain ⟨ψ, hψ_an, hφ_mul, hψ0⟩ := analyticAt_zero_factor hφ hφ0
  obtain ⟨U, hU_an, hU_eq⟩ := ((hψ_an.pow i).mul hφ.deriv).exists_eq_sum_add_pow_mul 1
  refine ⟨U, hU_an, fun z ↦ ?_⟩
  have h1 : ψ z ^ i * deriv φ z = deriv φ 0 ^ (i + 1) + z * U z := by
    simpa [hψ0, pow_succ] using hU_eq z
  rw [hφ_mul z, mul_pow, mul_assoc, h1, pow_succ]; ring

private lemma iteratedDeriv_pow_mul_analyticAt_eq_zero {T : ℂ → ℂ} (hT : AnalyticAt ℂ T 0)
    {k p : ℕ} (hk : k < p) : iteratedDeriv k (fun z : ℂ ↦ z ^ p * T z) 0 = 0 := by
  have han : AnalyticAt ℂ (fun z : ℂ ↦ z ^ p * T z) 0 := (analyticAt_id.pow p).mul hT
  have hle : (p : ℕ∞) ≤ analyticOrderAt (fun z : ℂ ↦ z ^ p * T z) 0 :=
    natCast_le_analyticOrderAt han |>.mpr ⟨T, hT, Eventually.of_forall fun z ↦ by simp⟩
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).mp hle k hk

private lemma iteratedDeriv_const_mul_pow_self (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ c * z ^ k) 0 = c * (k.factorial : ℂ) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]; simp

private lemma iteratedDeriv_add_analyticAt {f g : ℂ → ℂ} (k : ℕ) (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    iteratedDeriv k (fun z ↦ f z + g z) 0 = iteratedDeriv k f 0 + iteratedDeriv k g 0 :=
  iteratedDeriv_add (f := f) (g := g) (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top)

private lemma iteratedDeriv_sum_analyticAt {s : Finset ℕ} {f : ℕ → ℂ → ℂ} (k : ℕ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    iteratedDeriv k (fun z ↦ ∑ i ∈ s, f i z) 0 = ∑ i ∈ s, iteratedDeriv k (f i) 0 :=
  iteratedDeriv_fun_sum (fun i hi ↦ (hf i hi).contDiffAt.of_le le_top)

private lemma analyticOnNhd_comp_eigenvalue {φ ψ : ℂ → ℂ}
    (hφ_an : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1)) (hφ0 : φ 0 = 0)
    (hψ_an : AnalyticOnNhd ℂ ψ (ball (0 : ℂ) 1)) (hψ_ne : ¬ EqOn ψ 0 (ball (0 : ℂ) 1))
    {lam : ℂ} (hcomp : EqOn (fun z ↦ ψ (φ z)) (fun z ↦ lam * ψ z) (ball (0 : ℂ) 1)) :
    ∃ n : ℕ, lam = deriv φ 0 ^ n := by
  obtain ⟨n, hn_ord⟩ := WithTop.ne_top_iff_exists.mp
    ((analyticOrderAt_eq_top (f := ψ) (z₀ := 0)).not.mpr fun hev ↦ hψ_ne <|
      hψ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) hev)
  have hψ_deriv := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (hψ_an 0 (mem_ball_self one_pos))).mp hn_ord.symm
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hψ0 : ψ 0 ≠ 0 := by simpa using hψ_deriv.2
    have h0 := hcomp (mem_ball_self one_pos); dsimp only at h0; rw [hφ0] at h0
    exact ⟨0, by rw [pow_zero]; exact mul_right_cancel₀ hψ0 (by simpa using h0.symm)⟩
  · obtain ⟨R, hR_an, hR_eq⟩ :=
      (hψ_an 0 (mem_ball_self one_pos)).exists_eq_sum_add_pow_mul (n + 1)
    set c : ℂ := ((n.factorial : ℂ)⁻¹) * iteratedDeriv n ψ 0
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hψ_deriv.2
    have hψ_form : ∀ z : ℂ, ψ z = c * z ^ n + z ^ (n + 1) * R z := fun z ↦ by
      have hsum : ∑ i ∈ Finset.range (n + 1), (z ^ i / i.factorial) • iteratedDeriv i ψ 0 =
          c * z ^ n := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
          rw [hψ_deriv.1 i (Finset.mem_range.mp hi), smul_zero], zero_add, smul_eq_mul]
        dsimp only [c]; ring
      have hz := hR_eq z; rwa [hsum, smul_eq_mul] at hz
    have hφ_at0 : AnalyticAt ℂ φ 0 := hφ_an 0 (mem_ball_self one_pos)
    obtain ⟨Q, hQ_an, hQ_eq⟩ := analytic_zero_comp_pow hφ_at0 hφ0 n
    obtain ⟨P, hP_an, hP_eq⟩ := analytic_zero_comp_pow hφ_at0 hφ0 (n + 1)
    have hRφ_an : AnalyticAt ℂ (fun z : ℂ ↦ R (φ z)) 0 :=
      (by rwa [hφ0] : AnalyticAt ℂ R (φ 0)).comp hφ_at0
    let T : ℂ → ℂ := fun z ↦ c * Q z + deriv φ 0 ^ (n + 1) * R (φ z) + z * P z * R (φ z)
    have hT_an : AnalyticAt ℂ T 0 := ((analyticAt_const.mul hQ_an).add
      (analyticAt_const.mul hRφ_an)).add ((analyticAt_id.mul hP_an).mul hRφ_an)
    have hL_deriv : iteratedDeriv n (fun z ↦ ψ (φ z)) 0 =
        (c * deriv φ 0 ^ n) * (n.factorial : ℂ) := by
      rw [show (fun z : ℂ ↦ ψ (φ z)) = fun z : ℂ ↦ (c * deriv φ 0 ^ n) * z ^ n + z ^ (n + 1) * T z
          from funext fun z ↦ by
            rw [hψ_form (φ z), hQ_eq z, hP_eq z]; dsimp only [T]; rw [pow_succ z (n + 1)]; ring,
        iteratedDeriv_add_analyticAt n, iteratedDeriv_const_mul_pow_self,
        iteratedDeriv_pow_mul_analyticAt_eq_zero hT_an (Nat.lt_succ_self n), add_zero]
      · exact analyticAt_const.mul (analyticAt_id.pow n)
      · exact (analyticAt_id.pow (n + 1)).mul hT_an
    have hR_deriv : iteratedDeriv n (fun z ↦ lam * ψ z) 0 = (lam * c) * (n.factorial : ℂ) := by
      have hlamR : AnalyticAt ℂ (fun z : ℂ ↦ lam * R z) 0 := analyticAt_const.mul hR_an
      rw [show (fun z : ℂ ↦ lam * ψ z) = fun z : ℂ ↦ (lam * c) * z ^ n + z ^ (n + 1) * (lam * R z)
          from funext fun z ↦ by rw [hψ_form z]; ring,
        iteratedDeriv_add_analyticAt n, iteratedDeriv_const_mul_pow_self,
        iteratedDeriv_pow_mul_analyticAt_eq_zero hlamR (Nat.lt_succ_self n), add_zero]
      · exact analyticAt_const.mul (analyticAt_id.pow n)
      · exact (analyticAt_id.pow (n + 1)).mul hlamR
    have h_eq : (c * deriv φ 0 ^ n) * (n.factorial : ℂ) = (lam * c) * (n.factorial : ℂ) := by
      rw [← hL_deriv, ← hR_deriv,
        (eventuallyEq_on_ball' hcomp (mem_ball_self one_pos)).iteratedDeriv_eq]
    have h_eq' := mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) h_eq
    exact ⟨n, mul_right_cancel₀ hc_ne (by linear_combination h_eq'.symm)⟩

private noncomputable def halfIMap : ℂ → ℂ := fun z ↦ (Complex.I / 2) * z

private lemma halfIMap_apply (z : ℂ) : halfIMap z = (Complex.I / 2) * z := rfl

private lemma differentiableOn_halfIMap : DifferentiableOn ℂ halfIMap (ball (0 : ℂ) 1) :=
  (differentiable_id.const_mul (Complex.I / 2)).differentiableOn

private lemma mapsTo_halfIMap : MapsTo halfIMap (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  fun z hz ↦ by
    rw [halfIMap_apply, mem_ball_zero_iff, norm_mul, norm_div, Complex.norm_I, norm_ofNat]
    linarith [mem_ball_zero_iff.mp hz]

private lemma halfIMap_zero : halfIMap 0 = 0 := by simp [halfIMap_apply]

private lemma deriv_halfIMap_zero : deriv halfIMap 0 = Complex.I / 2 :=
  (show HasDerivAt halfIMap (Complex.I / 2) 0 by
    rw [show halfIMap = fun z : ℂ ↦ (Complex.I / 2) * z from rfl]
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Complex.I / 2)).deriv

private lemma not_isDiscAutomorphism_halfIMap : ¬ IsDiscAutomorphism halfIMap := fun hauto ↦ by
  have hnorm1 : ‖deriv halfIMap 0‖ = 1 :=
    (isDiscRotation_of_isDiscAutomorphism_of_map_zero hauto halfIMap_zero).norm_deriv_zero
  rw [deriv_halfIMap_zero, norm_div, Complex.norm_I, norm_ofNat] at hnorm1; norm_num at hnorm1

private lemma neg_half_I_notMem_range_pow :
    -Complex.I / 2 ∉ Set.range (fun n : ℕ ↦ deriv halfIMap 0 ^ n) := by
  rintro ⟨n, hn⟩; rw [deriv_halfIMap_zero] at hn
  have hnorm : ‖(Complex.I / 2) ^ n‖ = ‖-Complex.I / 2‖ := congrArg norm hn
  rw [norm_pow, norm_div, Complex.norm_I, norm_ofNat, norm_div, norm_neg, Complex.norm_I,
    norm_ofNat] at hnorm
  rcases n with _ | _ | k
  · norm_num at hnorm
  · have him := congrArg Complex.im hn; norm_num [pow_one] at him
  · have hle : ((1 / 2 : ℝ) ^ (k + 2)) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]

private lemma conjMonomial_one_ne_zero {α : ℝ} (hα : 0 ≤ α) :
    HarmonicBlochSpace.conjMonomial hα 1 ≠ 0 := fun h0 ↦ by
  have hn : ‖HarmonicBlochSpace.conjMonomial hα 1‖ = 1 :=
    HarmonicBlochSpace.norm_conjMonomial_one hα
  rw [h0, norm_zero] at hn; exact zero_ne_one hn

private lemma conjMonomial_one_halfIMap {α : ℝ} (hα : 0 ≤ α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HarmonicBlochSpace.conjMonomial hα 1 ((Complex.I / 2) * z) =
      (-Complex.I / 2) * HarmonicBlochSpace.conjMonomial hα 1 z := by
  have hIz : (Complex.I / 2) * z ∈ ball (0 : ℂ) 1 := mapsTo_halfIMap hz
  rw [HarmonicBlochSpace.conjMonomial_apply_of_mem hα 1 hIz,
    HarmonicBlochSpace.conjMonomial_apply_of_mem hα 1 hz,
    pow_one, pow_one, star_mul', star_div₀, star_ofNat, Complex.star_def, Complex.conj_I]

private lemma hasEigenvalue_halfIComp {α : ℝ} (hα : 1 < α) :
    Module.End.HasEigenvalue (HarmonicBlochSpace.compCLMOfOneLe hα.le differentiableOn_halfIMap
      mapsTo_halfIMap : Module.End ℂ (HarmonicBlochSpace α)) (-Complex.I / 2) := by
  have hα0 : 0 ≤ α := by linarith
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, conjMonomial_one_ne_zero hα0⟩
  rw [Module.End.mem_eigenspace_iff]
  refine HarmonicBlochSpace.ext_on_ball fun z hz ↦ ?_
  change HarmonicBlochSpace.compCLMOfOneLe hα.le differentiableOn_halfIMap
    mapsTo_halfIMap (HarmonicBlochSpace.conjMonomial hα0 1) z =
    ((-Complex.I / 2) • HarmonicBlochSpace.conjMonomial hα0 1) z
  rw [HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem hα.le differentiableOn_halfIMap
      mapsTo_halfIMap _ hz, HarmonicBlochSpace.smul_apply, halfIMap_apply,
    conjMonomial_one_halfIMap hα0 hz]

private lemma neg_half_I_notMem_spec_rhs {r : ℝ} (hr : r = 0) :
    -Complex.I / 2 ∉
      {μ : ℂ | ‖μ‖ ≤ r} ∪ Set.range (fun n : ℕ ↦ deriv halfIMap 0 ^ n) := by
  rintro (hnorm | hrange)
  · change ‖-Complex.I / 2‖ ≤ r at hnorm
    rw [hr, norm_div, norm_neg, Complex.norm_I, norm_ofNat] at hnorm; norm_num at hnorm
  · exact neg_half_I_notMem_range_pow hrange

end PrivateHelpers

/-! ### 1. Non-Harmonicity and Evaluation-Bound Errata (`lem11`, `lem12`) -/

/-- `z ↦ z * star z` is not harmonic on the unit disc, showing that `z^m HB(α)` fails to be a
harmonic subspace for `m ≥ 1`. -/
theorem not_harmonicOnNhd_z_mul_conj :
    ¬ HarmonicOnNhd (fun z : ℂ ↦ z * star z) (ball (0 : ℂ) 1) := by
  intro hf
  obtain ⟨h, g, hh, hg, _, hdecomp⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have heq : EqOn (deriv h) (star : ℂ → ℂ) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have h1 := (eventuallyEq_on_ball' hdecomp hz).planarWirtingerDeriv
    rw [planarWirtingerDeriv_id_mul_star,
      planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt] at h1
    exact h1.symm
  have hdiff : DifferentiableAt ℂ (star : ℂ → ℂ) 0 :=
    ((hh.deriv 0 (mem_ball_self one_pos)).differentiableAt).congr_of_eventuallyEq
      (eventuallyEq_on_ball' heq (mem_ball_self one_pos)).symm
  have hbar := planarWirtingerDerivBar_of_differentiableAt hdiff
  change planarWirtingerDerivBar conj 0 = 0 at hbar
  rw [planarWirtingerDerivBar_conj] at hbar; exact one_ne_zero hbar

/-- Refutation of the `m`-uniform evaluation estimate on `harmonicBlochOrderSubspace α m` for
`α > 1` using symmetric harmonic monomials at `w = 1 / 2`. -/
theorem lemma1_1_refuted {α : ℝ} (hα : 1 < α) (c : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ f ∈ harmonicBlochOrderSubspace α m, ∃ w ∈ ball (0 : ℂ) 1,
      c * (‖w‖ ^ m / (1 - ‖w‖ ^ 2) ^ (α - 1)) * ‖(f : HarmonicBlochSpace α)‖ <
        ‖(f : HarmonicBlochSpace α) w‖ := by
  have hα_pos : 0 < α := by linarith
  have hα0 : 0 ≤ α := hα_pos.le
  have hlim_prod : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(α - 1)) *
      ((n : ℝ) ^ (α - 1) * ‖HarmonicBlochSpace.symmMonomial hα0 n‖)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop).mul
      (HarmonicBlochSpace.tendsto_rpow_mul_norm_symmMonomial hα_pos)
  have hev_norm : (fun n : ℕ ↦ (n : ℝ) ^ (-(α - 1)) * ((n : ℝ) ^ (α - 1) *
      ‖HarmonicBlochSpace.symmMonomial hα0 n‖)) =ᶠ[atTop]
      (fun n : ℕ ↦ ‖HarmonicBlochSpace.symmMonomial hα0 n‖) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  let K : ℝ := max c 0 / (3 / 4 : ℝ) ^ (α - 1)
  have hlim_K : Tendsto (fun n : ℕ ↦ K * ‖HarmonicBlochSpace.symmMonomial hα0 n‖)
      atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul (hlim_prod.congr' hev_norm)
  obtain ⟨m, hm, hm_lt⟩ :=
    ((eventually_ge_atTop 1).and (hlim_K.eventually (gt_mem_nhds two_pos))).exists
  refine ⟨m, hm, HarmonicBlochSpace.symmMonomial hα0 m,
    symmMonomial_mem_harmonicBlochOrderSubspace hα0 m, (1 / 2 : ℂ),
    by rw [mem_ball_zero_iff]; norm_num, ?_⟩
  have hw_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hf_norm : ‖HarmonicBlochSpace.symmMonomial hα0 m (1 / 2 : ℂ)‖ = 2 * (1 / 2 : ℝ) ^ m := by
    rw [show HarmonicBlochSpace.symmMonomial hα0 m (1 / 2 : ℂ) = (2 : ℂ) * (1 / 2 : ℂ) ^ m by
        rw [HarmonicBlochSpace.symmMonomial_apply_of_mem hα0 m
          (by rw [mem_ball_zero_iff]; norm_num), show star (1 / 2 : ℂ) = 1 / 2 by simp]; ring,
      norm_mul, norm_pow, hw_norm, norm_ofNat]
  rw [hf_norm, hw_norm, show 1 - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num]
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  calc c * ((1 / 2 : ℝ) ^ m / (3 / 4 : ℝ) ^ (α - 1)) * ‖HarmonicBlochSpace.symmMonomial hα0 m‖
      ≤ max c 0 * ((1 / 2 : ℝ) ^ m / (3 / 4 : ℝ) ^ (α - 1)) *
          ‖HarmonicBlochSpace.symmMonomial hα0 m‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c 0)
          (by positivity)) (norm_nonneg _)
    _ = (K * ‖HarmonicBlochSpace.symmMonomial hα0 m‖) * (1 / 2 : ℝ) ^ m := by
        dsimp only [K]; ring
    _ < 2 * (1 / 2 : ℝ) ^ m := mul_lt_mul_of_pos_right hm_lt hpow_pos

/-- True fixed-`m` evaluation bound on `harmonicBlochOrderSubspace α m` for `α > 1` and `m ≥ 1`.
-/
theorem lemma1_1_fixed_m_bound {α : ℝ} (hα : 1 < α) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, ∀ f ∈ harmonicBlochOrderSubspace α m, ∀ w ∈ ball (0 : ℂ) 1,
      ‖(f : HarmonicBlochSpace α) w‖ ≤
        C * (‖w‖ ^ m / (1 - ‖w‖ ^ 2) ^ (α - 1)) * ‖(f : HarmonicBlochSpace α)‖ := by
  let C₁ : ℝ := 2 * (4 / 3 : ℝ) ^ m * ((3 / 4 : ℝ) * (16 / 7 : ℝ) ^ α)
  let C₂ : ℝ := (2 ^ (α - 1) / (α - 1)) * (2 : ℝ) ^ m
  refine ⟨max C₁ C₂, fun f hf w hw ↦ ?_⟩
  have hmem := mem_harmonicBlochOrderSubspace_iff.mp hf
  have hf0 : f 0 = 0 := hmem.1 hm
  have hα_pos : 0 < α := by linarith
  have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
  have hpow1w2_pos : 0 < (1 - ‖w‖ ^ 2) ^ (α - 1) := Real.rpow_pos_of_pos h1w2_pos _
  have hwt_nn : 0 ≤ ‖w‖ ^ m / (1 - ‖w‖ ^ 2) ^ (α - 1) :=
    div_nonneg (pow_nonneg (norm_nonneg w) m) hpow1w2_pos.le
  by_cases hw_half : ‖w‖ ≤ 1 / 2
  · obtain ⟨h, g, hh, hg, hh0, hdecomp, hdh, hdg⟩ := f.exists_analyticOnNhd_add_conj
    have hg0 : g 0 = 0 := by
      have h0 := hdecomp 0 (mem_ball_self one_pos)
      rw [hf0, hh0, zero_add] at h0; exact (map_eq_zero (starRingEnd ℂ)).mp h0.symm
    have hh_ord : ∀ k : ℕ, k < m → iteratedDeriv k h 0 = 0 := fun k hk ↦ by
      rcases k with _ | j
      · simpa using hh0
      · have hev := eventuallyEq_on_ball' hdh (mem_ball_self one_pos)
        rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]; exact (hmem.2 j hk).1
    have hg_ord : ∀ k : ℕ, k < m → iteratedDeriv k g 0 = 0 := fun k hk ↦ by
      rcases k with _ | j
      · simpa using hg0
      · have hev := eventuallyEq_on_ball' hdg (mem_ball_self one_pos)
        rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]; exact (hmem.2 j hk).2
    have hh_bd := analytic_zero_order_bound hα m hh hh0 hh_ord (norm_nonneg f)
      (fun z hz ↦ by rw [hdh z hz]; exact f.norm_planarWirtingerDeriv_le hz) hw_half
    have hg_bd := analytic_zero_order_bound hα m hg hg0 hg_ord (norm_nonneg f)
      (fun z hz ↦ by rw [hdg z hz, Complex.norm_conj]; exact f.norm_planarWirtingerDerivBar_le hz)
      hw_half
    have htri : ‖f w‖ ≤ ‖h w‖ + ‖g w‖ := by
      rw [hdecomp w hw]; exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])
    have hwm_le : ‖w‖ ^ m ≤ ‖w‖ ^ m / (1 - ‖w‖ ^ 2) ^ (α - 1) :=
      (le_div_iff₀ hpow1w2_pos).mpr (mul_le_of_le_one_right (pow_nonneg (norm_nonneg w) m)
        (Real.rpow_le_one h1w2_pos.le (by nlinarith [sq_nonneg ‖w‖]) (by linarith)))
    calc ‖f w‖ ≤ C₁ * ‖f‖ * ‖w‖ ^ m := by dsimp only [C₁]; linarith
      _ ≤ C₁ * (‖w‖ ^ m / (1 - ‖w‖ ^ 2) ^ (α - 1)) * ‖f‖ := by
          rw [show C₁ * (‖w‖ ^ m / (1 - ‖w‖ ^ 2) ^ (α - 1)) * ‖f‖ =
            C₁ * ‖f‖ * (‖w‖ ^ m / (1 - ‖w‖ ^ 2) ^ (α - 1)) by ring]
          exact mul_le_mul_of_nonneg_left hwm_le (by dsimp only [C₁]; positivity)
      _ ≤ max C₁ C₂ * (‖w‖ ^ m / (1 - ‖w‖ ^ 2) ^ (α - 1)) * ‖f‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hwt_nn) (norm_nonneg f)
  · have hw_gt : 1 / 2 < ‖w‖ := not_le.mp hw_half
    have hsub := f.norm_sub_zero_le_rpow_mul_seminorm hα_pos hα.ne' hw
    rw [hf0, sub_zero] at hsub
    have h1mw_pos : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
    have hrpow_le : (1 - ‖w‖) ^ (1 - α) ≤ 2 ^ (α - 1) / (1 - ‖w‖ ^ 2) ^ (α - 1) := by
      have hdiv_le : 1 / (1 - ‖w‖) ≤ 2 / (1 - ‖w‖ ^ 2) := by
        rw [div_le_div_iff₀ h1mw_pos h1w2_pos]; nlinarith [norm_nonneg w]
      calc (1 - ‖w‖) ^ (1 - α) = (1 / (1 - ‖w‖)) ^ (α - 1) := by
              rw [one_div, Real.inv_rpow h1mw_pos.le, ← Real.rpow_neg h1mw_pos.le]; ring_nf
        _ ≤ (2 / (1 - ‖w‖ ^ 2)) ^ (α - 1) :=
              Real.rpow_le_rpow (one_div_nonneg.mpr h1mw_pos.le) hdiv_le (by linarith)
        _ = 2 ^ (α - 1) / (1 - ‖w‖ ^ 2) ^ (α - 1) := Real.div_rpow zero_le_two h1w2_pos.le (α - 1)
    have hrpow_ge_one : 1 ≤ (1 - ‖w‖) ^ (1 - α) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1mw_pos (by linarith [norm_nonneg w])
        (by linarith)
    have hcoeff : ((1 - ‖w‖) ^ (1 - α) - 1) / (α - 1) ≤
        (2 ^ (α - 1) / (α - 1)) / (1 - ‖w‖ ^ 2) ^ (α - 1) := by
      rw [show (2 ^ (α - 1) / (α - 1)) / (1 - ‖w‖ ^ 2) ^ (α - 1) =
          (2 ^ (α - 1) / (1 - ‖w‖ ^ 2) ^ (α - 1)) / (α - 1) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hsem_le : f.seminorm ≤ ‖f‖ := by
      rw [HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm]; linarith [norm_nonneg (f 0)]
    have h1_le_wm : 1 ≤ (2 : ℝ) ^ m * ‖w‖ ^ m := by
      calc (1 : ℝ) = (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        _ ≤ (2 : ℝ) ^ m * ‖w‖ ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hw_gt.le m) (by positivity)
    calc ‖f w‖ ≤ ((2 ^ (α - 1) / (α - 1)) / (1 - ‖w‖ ^ 2) ^ (α - 1)) * ‖f‖ :=
          hsub.trans (mul_le_mul hcoeff hsem_le f.seminorm_nonneg (by positivity))
      _ ≤ ((2 ^ (α - 1) / (α - 1)) / (1 - ‖w‖ ^ 2) ^ (α - 1) * ‖f‖) *
            ((2 : ℝ) ^ m * ‖w‖ ^ m) := by
          simpa using mul_le_mul_of_nonneg_left h1_le_wm (show 0 ≤
            (2 ^ (α - 1) / (α - 1)) / (1 - ‖w‖ ^ 2) ^ (α - 1) * ‖f‖ by positivity)
      _ ≤ max C₁ C₂ * (‖w‖ ^ m / (1 - ‖w‖ ^ 2) ^ (α - 1)) * ‖f‖ := by
          rw [show ((2 ^ (α - 1) / (α - 1)) / (1 - ‖w‖ ^ 2) ^ (α - 1) * ‖f‖) *
            ((2 : ℝ) ^ m * ‖w‖ ^ m) = C₂ * (‖w‖ ^ m / (1 - ‖w‖ ^ 2) ^ (α - 1)) * ‖f‖ by
              dsimp only [C₂]; ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hwt_nn) (norm_nonneg f)

/-- Refutation of the lower evaluation-norm inequality at `w = 0` for `m ≥ 1`. -/
theorem lemma1_2_refuted (α : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1), ‖w‖ ≤ 1 / 2 ∧
      (2 : ℝ) ^ m * ‖evalSubspaceCLM α m hw‖ <
        ‖HarmonicBlochSpace.evalCLM (α := α) hw‖ := by
  have hw : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨0, hw, by norm_num, ?_⟩
  have heval_zero : evalSubspaceCLM α m hw = 0 := by
    ext f; rw [evalSubspaceCLM_apply, zero_apply]
    exact (mem_harmonicBlochOrderSubspace_iff.mp f.2).1 hm
  have h1_le : 1 ≤ ‖HarmonicBlochSpace.evalCLM (α := α) hw‖ := by
    have hbd := (HarmonicBlochSpace.evalCLM (α := α) hw).le_opNorm (HarmonicBlochSpace.const α 1)
    rw [HarmonicBlochSpace.evalCLM_apply, HarmonicBlochSpace.const_apply_of_mem α 1 hw,
      HarmonicBlochSpace.norm_const, norm_one, mul_one] at hbd; exact hbd
  rw [heval_zero, norm_zero, mul_zero]; linarith

/-! ### 2. Spectral Inclusions, Eigenvalue Classification, and Spectrum Errata (`lem14`, `t15`) -/

/-- For `1 ≤ α` and `φ 0 = 0`, every power `φ'(0)^n` (`n : ℕ`) lies in the spectrum of
`compCLMOfOneLe hα hφ_diff hφ_maps`. -/
theorem lemma1_4_spectrum_subset {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hφ0 : φ 0 = 0) :
    Set.range (fun n : ℕ ↦ deriv φ 0 ^ n) ⊆
      spectrum ℂ (HarmonicBlochSpace.compCLMOfOneLe hα hφ_diff hφ_maps) := by
  rintro _ ⟨n, rfl⟩
  set T := HarmonicBlochSpace.compCLMOfOneLe hα hφ_diff hφ_maps
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · dsimp only; rw [pow_zero]
    have hconst_ne : HarmonicBlochSpace.const α 1 ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun f : HarmonicBlochSpace α ↦ f 0) h0
      rw [HarmonicBlochSpace.const_apply_of_mem α 1 (mem_ball_self one_pos),
        HarmonicBlochSpace.zero_apply] at h1; exact one_ne_zero h1
    have hconst_eig : (T : Module.End ℂ (HarmonicBlochSpace α))
        (HarmonicBlochSpace.const α 1) = (1 : ℂ) • HarmonicBlochSpace.const α 1 := by
      rw [one_smul]; refine HarmonicBlochSpace.ext_on_ball fun z hz ↦ ?_
      change T (HarmonicBlochSpace.const α 1) z = HarmonicBlochSpace.const α 1 z
      rw [HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem hα hφ_diff hφ_maps _ hz,
        HarmonicBlochSpace.const_apply_of_mem α 1 (hφ_maps hz),
        HarmonicBlochSpace.const_apply_of_mem α 1 hz]
    rw [ContinuousLinearMap.spectrum_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector ⟨by
      rw [Module.End.mem_eigenspace_iff]; exact hconst_eig, hconst_ne⟩).mem_spectrum
  · by_contra hnot
    obtain ⟨U, hU⟩ : IsUnit (deriv φ 0 ^ n •
        (1 : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) - T) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot
    have hsurj : Function.Surjective
        (T - deriv φ 0 ^ n • (1 : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α)) := fun y ↦ by
      refine ⟨-U.inv y, ?_⟩
      have hUval := congrArg (fun A : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α ↦ A y)
        U.val_inv
      change (U : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) (U.inv y) = y at hUval
      rw [hU] at hUval
      calc (T - deriv φ 0 ^ n • 1) (-U.inv y)
          = (deriv φ 0 ^ n • 1 - T) (U.inv y) := by rw [map_neg, sub_apply, sub_apply]; abel
        _ = y := hUval
    let L : HarmonicBlochSpace α →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun f i ↦ iteratedDeriv i.1 (planarWirtingerDeriv f) 0
        map_add' := fun f g ↦ by
          ext i
          have hev : planarWirtingerDeriv (⇑(f + g)) =ᶠ[𝓝 0]
              fun z ↦ planarWirtingerDeriv f z + planarWirtingerDeriv g z := by
            filter_upwards [ball_mem_nhds 0 one_pos] with z hz
            rw [show (⇑(f + g) : ℂ → ℂ) = fun w ↦ f w + g w from
              funext fun w ↦ HarmonicBlochSpace.add_apply f g w]
            exact planarWirtingerDeriv_add (f.differentiableAt_real hz)
              (g.differentiableAt_real hz)
          rw [hev.iteratedDeriv_eq, iteratedDeriv_add_analyticAt i.1
            (f.analyticOnNhd_planarWirtingerDeriv 0 (mem_ball_self one_pos))
            (g.analyticOnNhd_planarWirtingerDeriv 0 (mem_ball_self one_pos))]; rfl
        map_smul' := fun c f ↦ by
          ext i
          have hev : planarWirtingerDeriv (⇑(c • f)) =ᶠ[𝓝 0]
              fun z ↦ c * planarWirtingerDeriv f z := by
            filter_upwards [ball_mem_nhds 0 one_pos] with z _
            rw [show (⇑(c • f) : ℂ → ℂ) = fun w ↦ c * f w from
              funext fun w ↦ HarmonicBlochSpace.smul_apply c f w,
              Complex.planarWirtingerDeriv_const_mul_apply]
          rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field]; rfl }
    have hL_surj : Function.Surjective L := fun y ↦ by
      have hα_nn : 0 ≤ α := by linarith
      refine ⟨∑ j : Fin n,
          (y j / ((j.1 + 1).factorial : ℂ)) • HarmonicBlochSpace.monomial hα_nn (j.1 + 1), ?_⟩
      ext i
      have hterm : ∀ j : Fin n, L ((y j / ((j.1 + 1).factorial : ℂ)) •
          HarmonicBlochSpace.monomial hα_nn (j.1 + 1)) i = if i = j then y j else 0 := fun j ↦ by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        have hev : planarWirtingerDeriv (HarmonicBlochSpace.monomial hα_nn (j.1 + 1)) =ᶠ[𝓝 0]
            fun z : ℂ ↦ ((j.1 + 1 : ℕ) : ℂ) * z ^ j.1 := by
          filter_upwards [ball_mem_nhds 0 one_pos] with z hz
          simpa using HarmonicBlochSpace.planarWirtingerDeriv_monomial_of_mem hα_nn (j.1 + 1) hz
        change (y j / ((j.1 + 1).factorial : ℂ)) * iteratedDeriv i.1
            (planarWirtingerDeriv (HarmonicBlochSpace.monomial hα_nn (j.1 + 1))) 0 = _
        rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
        by_cases hij : i = j
        · subst hij; simp only [ite_true]
          have hfac : ((i.1 + 1).factorial : ℂ) = ((i.1 + 1 : ℕ) : ℂ) * (i.1.factorial : ℂ) := by
            exact_mod_cast Nat.factorial_succ i.1
          rw [← hfac]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i.1 + 1))]
        · simp [hij, Fin.val_ne_of_ne hij]
      rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl fun j _ ↦ hterm j]; simp
    let M : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun v k ↦ ∑ i : Fin n,
          ((i.1.factorial : ℂ)⁻¹ * iteratedDeriv k.1 (fun z ↦ φ z ^ i.1 * deriv φ z) 0) * v i
        map_add' := fun v w ↦ by ext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
    have hφ_an0 : AnalyticAt ℂ φ 0 :=
      (hφ_diff.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)
    have hcomm : ∀ f : HarmonicBlochSpace α, L (T f) = M (L f) := fun f ↦ by
      ext k
      obtain ⟨R, hR_an, hR_eq⟩ := (f.analyticOnNhd_planarWirtingerDeriv 0
        (mem_ball_self one_pos)).exists_eq_sum_add_pow_mul n
      obtain ⟨ψ, hψ_an, hφ_mul, _⟩ := analyticAt_zero_factor hφ_an0 hφ0
      let rem : ℂ → ℂ := fun z ↦ z ^ n * (ψ z ^ n * deriv φ z * R (φ z))
      have hrem_an : AnalyticAt ℂ (fun z : ℂ ↦ ψ z ^ n * deriv φ z * R (φ z)) 0 :=
        ((hψ_an.pow n).mul hφ_an0.deriv).mul
          ((by rwa [hφ0] : AnalyticAt ℂ R (φ 0)).comp hφ_an0)
      have hev_Tf : planarWirtingerDeriv (T f) =ᶠ[𝓝 0]
          fun z : ℂ ↦ (∑ i ∈ Finset.range n, ((i.factorial : ℂ)⁻¹ *
            iteratedDeriv i (planarWirtingerDeriv f) 0) * (φ z ^ i * deriv φ z)) + rem z := by
        filter_upwards [ball_mem_nhds 0 one_pos, hφ_an0.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds
            (by rw [hφ0]; exact mem_ball_self one_pos : φ 0 ∈ ball (0 : ℂ) 1))] with z hz hφz
        have hcongr : (T f : ℂ → ℂ) =ᶠ[𝓝 z] fun w ↦ f (φ w) := eventuallyEq_on_ball'
          (fun w hw ↦ HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem hα hφ_diff hφ_maps f hw) hz
        rw [hcongr.planarWirtingerDeriv]; change planarWirtingerDeriv (⇑f ∘ φ) z = _
        rw [planarWirtingerDeriv_comp_of_differentiableAt_right (f.differentiableAt_real hφz)
          (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)), hR_eq (φ z), add_mul,
          Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_eq_mul, div_eq_mul_inv]; ring
        · dsimp only [rem]; rw [hφ_mul z, mul_pow]; ring
      change iteratedDeriv k.1 (planarWirtingerDeriv (T f)) 0 = M (L f) k
      rw [hev_Tf.iteratedDeriv_eq, iteratedDeriv_add_analyticAt k.1,
        iteratedDeriv_pow_mul_analyticAt_eq_zero hrem_an k.2, add_zero,
        iteratedDeriv_sum_analyticAt k.1]
      · dsimp only [M, L, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i.factorial : ℂ)⁻¹ *
          iteratedDeriv k.1 (fun z ↦ φ z ^ i * deriv φ z) 0) *
          iteratedDeriv i (planarWirtingerDeriv f) 0)]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_const_mul_field]; ring
      · exact fun i _ ↦ analyticAt_const.mul ((hφ_an0.pow i).mul hφ_an0.deriv)
      · exact Finset.analyticAt_fun_sum _ fun i _ ↦
          analyticAt_const.mul ((hφ_an0.pow i).mul hφ_an0.deriv)
      · exact (analyticAt_id.pow n).mul hrem_an
    let j₀ : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
    let v₀ : Fin n → ℂ := Pi.single j₀ 1
    have hv₀_ne : v₀ ≠ 0 :=
      fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v₀] using congrFun h0 j₀)
    have hMv₀ : M v₀ = (deriv φ 0 ^ n) • v₀ := by
      ext k; dsimp only [M, v₀, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j₀ (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero])
        (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem), Pi.single_eq_same, mul_one, Pi.smul_apply,
        smul_eq_mul]
      obtain ⟨U, hU_an, hU_eq⟩ := analytic_zero_comp_pow_mul_deriv hφ_an0 hφ0 j₀.1
      rw [show (fun z : ℂ ↦ φ z ^ j₀.1 * deriv φ z) =
          fun z : ℂ ↦ deriv φ 0 ^ n * z ^ j₀.1 + z ^ n * U z from funext fun z ↦ by
            have hj : j₀.1 + 1 = n := Nat.sub_add_cancel hn_pos; simpa [hj] using hU_eq z,
        iteratedDeriv_add_analyticAt k.1, iteratedDeriv_pow_mul_analyticAt_eq_zero hU_an k.2,
        add_zero, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      · by_cases hkj : k = j₀
        · subst hkj; simp [Pi.single_eq_same]
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j₀.1)]
        · simp [hkj, Fin.val_ne_of_ne hkj]
      · exact analyticAt_const.mul (analyticAt_id.pow j₀.1)
      · exact (analyticAt_id.pow n).mul hU_an
    have hcomm_sub : ∀ f : HarmonicBlochSpace α, L ((T - deriv φ 0 ^ n • 1) f) =
        (M - deriv φ 0 ^ n • (1 : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))) (L f) := fun f ↦ by
      simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, hcomm f]
    have hinj_M : Function.Injective (M - deriv φ 0 ^ n • (1 : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))) :=
      LinearMap.injective_iff_surjective.mpr fun y ↦ by
        obtain ⟨f, rfl⟩ := hL_surj y; obtain ⟨g, hg⟩ := hsurj f
        exact ⟨L g, by rw [← hcomm_sub g, hg]⟩
    exact hv₀_ne (hinj_M (by
      simp [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hMv₀]))

/-- For `1 ≤ α` and `φ 0 = 0`, every conjugate power `(star (φ'(0)))^n` (`n : ℕ`) also lies in
the spectrum of `compCLMOfOneLe hα hφ_diff hφ_maps`. -/
theorem lemma1_4_conj_spectrum_subset {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hφ0 : φ 0 = 0) :
    Set.range (fun n : ℕ ↦ star (deriv φ 0) ^ n) ⊆
      spectrum ℂ (HarmonicBlochSpace.compCLMOfOneLe hα hφ_diff hφ_maps) := by
  rintro _ ⟨n, rfl⟩; dsimp only; rw [← star_pow]
  set T := HarmonicBlochSpace.compCLMOfOneLe hα hφ_diff hφ_maps
  have hspec : deriv φ 0 ^ n ∈ spectrum ℂ T :=
    lemma1_4_spectrum_subset hα hφ_diff hφ_maps hφ0 ⟨n, rfl⟩
  by_contra hnot
  obtain ⟨U, hU⟩ : IsUnit (star (deriv φ 0 ^ n) •
      (1 : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) - T) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot
  let J : HarmonicBlochSpace α ≃ₗᵢ⋆[ℂ] HarmonicBlochSpace α := HarmonicBlochSpace.conjMap α
  have hT_conj : ∀ f : HarmonicBlochSpace α, T (J f) = J (T f) := fun f ↦
    HarmonicBlochSpace.ext_on_ball fun z hz ↦ by
      rw [HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem hα hφ_diff hφ_maps _ hz]
      change (HarmonicBlochSpace.conjMap α f) (φ z) = (HarmonicBlochSpace.conjMap α (T f)) z
      rw [HarmonicBlochSpace.conjMap_apply, HarmonicBlochSpace.conjMap_apply,
        HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem hα hφ_diff hφ_maps _ hz]
  have hJ_op : ∀ (lam : ℂ) (f : HarmonicBlochSpace α),
      (lam • (1 : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) - T) (J f) =
        J ((star lam • (1 : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) - T) f) :=
    fun lam f ↦ by
      simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smulₛₗ,
        starRingEnd_apply, star_star, hT_conj]
  have hJJ : ∀ v : HarmonicBlochSpace α, J (J v) = v := fun v ↦
    HarmonicBlochSpace.ext_on_ball fun z _ ↦ by
      change (HarmonicBlochSpace.conjMap α (HarmonicBlochSpace.conjMap α v)) z = v z
      rw [HarmonicBlochSpace.conjMap_apply, HarmonicBlochSpace.conjMap_apply, star_star]
  let R : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ J (U.inv (J f))
        map_add' := fun _ _ ↦ by simp only [map_add]
        map_smul' := fun _ _ ↦ by
          simp only [map_smulₛₗ, starRingEnd_apply, RingHom.id_apply, star_star] }
      ‖U.inv‖ (fun f ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, J.norm_map]
        exact (U.inv.le_opNorm (J f)).trans_eq (by rw [J.norm_map]))
  have hright : (deriv φ 0 ^ n • (1 : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) - T) * R =
      1 := ContinuousLinearMap.ext fun f ↦ by
    have hJu := congrArg (fun A : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α ↦ A (J f))
      U.val_inv
    change (U : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) (U.inv (J f)) = J f at hJu
    rw [hU] at hJu
    change (deriv φ 0 ^ n • 1 - T) (J (U.inv (J f))) = f
    rw [hJ_op (deriv φ 0 ^ n) (U.inv (J f)), hJu, hJJ]
  have hleft : R * (deriv φ 0 ^ n • (1 : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) - T) =
      1 := ContinuousLinearMap.ext fun f ↦ by
    have hJu := congrArg (fun A : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α ↦ A (J f))
      U.inv_val
    change U.inv ((U : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) (J f)) = J f at hJu
    rw [hU] at hJu
    change J (U.inv (J ((deriv φ 0 ^ n • 1 - T) f))) = f
    have hstep := congrArg J (hJ_op (star (deriv φ 0 ^ n)) f)
    rw [star_star, hJJ] at hstep; rw [← hstep, hJJ, hJu, hJJ]
  exact (by rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not]; exact ⟨⟨_, R, hright,
    hleft⟩, rfl⟩ : ¬ deriv φ 0 ^ n ∈ spectrum ℂ T) hspec

/-- Every eigenvalue of `compCLMOfOneLe hα hφ_diff hφ_maps` (for `1 ≤ α`, `φ 0 = 0`) equals either
`φ'(0)^n` or `(star (φ'(0)))^n` for some `n : ℕ` (generalizing to all `μ : ℂ`, including `0`). -/
theorem lemma1_4_eigenvalue_classification {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hφ0 : φ 0 = 0) {μ : ℂ}
    (heig : Module.End.HasEigenvalue (HarmonicBlochSpace.compCLMOfOneLe hα hφ_diff hφ_maps :
      Module.End ℂ (HarmonicBlochSpace α)) μ) :
    ∃ n : ℕ, μ = deriv φ 0 ^ n ∨ μ = star (deriv φ 0) ^ n := by
  obtain ⟨f, hfv⟩ := heig.exists_hasEigenvector
  have hf_eq : ∀ z ∈ ball (0 : ℂ) 1, f (φ z) = μ * f z := fun z hz ↦ by
    have h1 := congrArg (fun g : HarmonicBlochSpace α ↦ g z) hfv.apply_eq_smul
    simpa [HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem hα hφ_diff hφ_maps f hz] using h1
  obtain ⟨h, g, hh, hg, _, hdecomp, _, _⟩ := f.exists_analyticOnNhd_add_conj
  let h₁ : ℂ → ℂ := fun z ↦ h z + conj (g 0)
  let g₁ : ℂ → ℂ := fun z ↦ g z - g 0
  have hh₁ : AnalyticOnNhd ℂ h₁ (ball (0 : ℂ) 1) := hh.add analyticOnNhd_const
  have hg₁ : AnalyticOnNhd ℂ g₁ (ball (0 : ℂ) 1) := hg.sub analyticOnNhd_const
  have hf_decomp : ∀ z ∈ ball (0 : ℂ) 1, f z = h₁ z + conj (g₁ z) := fun z hz ↦ by
    rw [hdecomp z hz]; simp [h₁, g₁]
  have hφ_an : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := hφ_diff.analyticOnNhd isOpen_ball
  have hsplit : EqOn (fun z ↦ h₁ (φ z)) (fun z ↦ μ * h₁ z) (ball (0 : ℂ) 1) ∧
      EqOn (fun z ↦ g₁ (φ z)) (fun z ↦ star μ * g₁ z) (ball (0 : ℂ) 1) :=
    eqOn_of_add_conj_eqOn_ball (c := 0) (R := 1) one_pos (hh₁.comp hφ_an hφ_maps)
      (hg₁.comp hφ_an hφ_maps) (analyticOnNhd_const.mul hh₁) (analyticOnNhd_const.mul hg₁)
      (by simp [hφ0, g₁]) (fun z hz ↦ by
        have h1 := hf_eq z hz
        rw [hf_decomp (φ z) (hφ_maps hz), hf_decomp z hz] at h1
        simpa [map_mul, Complex.star_def, mul_add] using h1)
  by_cases hh₁_zero : EqOn h₁ 0 (ball (0 : ℂ) 1)
  · have hg₁_ne : ¬ EqOn g₁ 0 (ball (0 : ℂ) 1) := fun hg₁_zero ↦ hfv.2 <|
      HarmonicBlochSpace.ext_on_ball fun z hz ↦ by
        rw [hf_decomp z hz, hh₁_zero hz, hg₁_zero hz, Pi.zero_apply, map_zero, add_zero,
          HarmonicBlochSpace.zero_apply]
    obtain ⟨n, hn⟩ := analyticOnNhd_comp_eigenvalue hφ_an hφ0 hg₁ hg₁_ne hsplit.2
    exact ⟨n, Or.inr (by calc μ = star (star μ) := (star_star μ).symm
      _ = star (deriv φ 0 ^ n) := congrArg star hn
      _ = star (deriv φ 0) ^ n := star_pow _ n)⟩
  · obtain ⟨n, hn⟩ := analyticOnNhd_comp_eigenvalue hφ_an hφ0 hh₁ hh₁_zero hsplit.1
    exact ⟨n, Or.inl hn⟩

/-- Refutation of the holomorphic-only eigenvalue claim on `HarmonicBlochSpace α` (`1 < α`) via
`φ(z) = (I / 2) * z` and the antiholomorphic eigenfunction `conjMonomial` for `-I / 2`. -/
theorem lemma1_4_refuted {α : ℝ} (hα : 1 < α) :
    ∃ (φ : ℂ → ℂ) (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
      (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)),
      φ 0 = 0 ∧ ∃ μ : ℂ, μ ≠ 0 ∧
        Module.End.HasEigenvalue (HarmonicBlochSpace.compCLMOfOneLe hα.le hφ_diff hφ_maps :
          Module.End ℂ (HarmonicBlochSpace α)) μ ∧
        μ ∉ Set.range (fun n : ℕ ↦ deriv φ 0 ^ n) :=
  ⟨halfIMap, differentiableOn_halfIMap, mapsTo_halfIMap, halfIMap_zero, -Complex.I / 2,
    by simp [div_eq_zero_iff], hasEigenvalue_halfIComp hα, neg_half_I_notMem_range_pow⟩

/-- Refutation of the spectrum formula on `HarmonicBlochSpace α` (`1 < α`) using `halfICompCLM`
for `φ(z) = (I / 2) * z`. -/
theorem theorem1_5_refuted {α : ℝ} (hα : 1 < α) :
    ∃ (φ : ℂ → ℂ) (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
      (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)),
      φ 0 = 0 ∧ ¬ IsDiscAutomorphism φ ∧
      spectrum ℂ (HarmonicBlochSpace.compCLMOfOneLe hα.le hφ_diff hφ_maps) ≠
        {μ : ℂ | ‖μ‖ ≤
          (HarmonicBlochSpace.compCLMOfOneLe hα.le hφ_diff hφ_maps).essentialSpectralRadiusReal} ∪
          Set.range (fun n : ℕ ↦ deriv φ 0 ^ n) := by
  refine ⟨halfIMap, differentiableOn_halfIMap, mapsTo_halfIMap, halfIMap_zero,
    not_isDiscAutomorphism_halfIMap, fun heq ↦ ?_⟩
  have hα_pos : 0 < α := by linarith
  have hT_cpt : IsCompactOperator
      (HarmonicBlochSpace.compCLMOfOneLe hα.le differentiableOn_halfIMap mapsTo_halfIMap) :=
    (halfICompCLM_eq_compCLMOfOneLe hα differentiableOn_halfIMap mapsTo_halfIMap) ▸
      isCompactOperator_halfICompCLM hα_pos
  have hmem_spec : -Complex.I / 2 ∈
      spectrum ℂ (HarmonicBlochSpace.compCLMOfOneLe hα.le differentiableOn_halfIMap
        mapsTo_halfIMap) := by
    rw [ContinuousLinearMap.spectrum_eq]; exact (hasEigenvalue_halfIComp hα).mem_spectrum
  exact neg_half_I_notMem_spec_rhs
    (ContinuousLinearMap.essentialSpectralRadiusReal_of_isCompactOperator hT_cpt)
    (heq ▸ hmem_spec)

/-- Refutation of the spectrum formula on `LittleHarmonicBlochSpace α` (`1 < α`) using
`halfILittleCompCLM` for `φ(z) = (I / 2) * z`. -/
theorem corollary1_6_refuted {α : ℝ} (hα : 1 < α) :
    ∃ (φ : ℂ → ℂ), DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧ φ 0 = 0 ∧ ¬ IsDiscAutomorphism φ ∧
      ∃ (T : HarmonicBlochSpace.LittleHarmonicBlochSpace α →L[ℂ]
        HarmonicBlochSpace.LittleHarmonicBlochSpace α),
        (∀ f, ∀ z ∈ ball (0 : ℂ) 1,
          (T f : HarmonicBlochSpace α) z = (f : HarmonicBlochSpace α) (φ z)) ∧
        spectrum ℂ T ≠
          {μ : ℂ | ‖μ‖ ≤ T.essentialSpectralRadiusReal} ∪
            Set.range (fun n : ℕ ↦ deriv φ 0 ^ n) := by
  have hα_pos : 0 < α := by linarith
  have hα0 : 0 ≤ α := hα_pos.le
  refine ⟨halfIMap, differentiableOn_halfIMap, mapsTo_halfIMap, halfIMap_zero,
    not_isDiscAutomorphism_halfIMap, halfILittleCompCLM hα_pos,
    fun f z hz ↦ coe_halfILittleCompCLM_apply_of_mem hα_pos f hz, fun heq ↦ ?_⟩
  let v : HarmonicBlochSpace.LittleHarmonicBlochSpace α :=
    ⟨HarmonicBlochSpace.conjMonomial hα0 1,
      HarmonicBlochSpace.conjMonomial_mem_littleHarmonicBlochSubmodule hα_pos 1⟩
  have hv_eig : (halfILittleCompCLM hα_pos : Module.End ℂ
      (HarmonicBlochSpace.LittleHarmonicBlochSpace α)) v = (-Complex.I / 2) • v := by
    refine Subtype.ext (HarmonicBlochSpace.ext_on_ball fun z hz ↦ ?_)
    change (halfILittleCompCLM hα_pos v : HarmonicBlochSpace α) z =
      ((-Complex.I / 2) • (v : HarmonicBlochSpace α)) z
    rw [coe_halfILittleCompCLM_apply_of_mem hα_pos v hz, HarmonicBlochSpace.smul_apply]
    exact conjMonomial_one_halfIMap hα0 hz
  have hmem_spec : -Complex.I / 2 ∈ spectrum ℂ (halfILittleCompCLM hα_pos) := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector ⟨by
      rw [Module.End.mem_eigenspace_iff]; exact hv_eig,
      fun h0 ↦ conjMonomial_one_ne_zero hα0 (congrArg Subtype.val h0)⟩).mem_spectrum
  exact neg_half_I_notMem_spec_rhs
    (ContinuousLinearMap.essentialSpectralRadiusReal_of_isCompactOperator
      (isCompactOperator_halfILittleCompCLM hα_pos))
    (heq ▸ hmem_spec)

/-- Joint non-vacuity witness showing `α = 2` and `φ(z) = (I / 2) * z` simultaneously satisfy
the standing spectral hypotheses (`1 < α`, holomorphic self-map fixing `0` that is not a
disk automorphism, with bounded induced composition operators on `HB(α)` and `HB₀(α)`). -/
theorem section1_standing_hypotheses_nonvacuous :
    ∃ (α : ℝ) (φ : ℂ → ℂ),
      1 < α ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      φ 0 = 0 ∧
      ¬ IsDiscAutomorphism φ ∧
      (∃ T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α,
        ∀ f : HarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1, T f z = f (φ z)) ∧
      (∃ T₀ : HarmonicBlochSpace.LittleHarmonicBlochSpace α →L[ℂ]
        HarmonicBlochSpace.LittleHarmonicBlochSpace α,
        ∀ f : HarmonicBlochSpace.LittleHarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1,
          (T₀ f : HarmonicBlochSpace α) z = (f : HarmonicBlochSpace α) (φ z)) :=
  ⟨2, halfIMap, by norm_num, differentiableOn_halfIMap, mapsTo_halfIMap, halfIMap_zero,
    not_isDiscAutomorphism_halfIMap,
    ⟨HarmonicBlochSpace.compCLMOfOneLe (by norm_num : (1 : ℝ) ≤ 2) differentiableOn_halfIMap
      mapsTo_halfIMap, fun f z hz ↦ HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem _ _ _ f hz⟩,
    ⟨halfILittleCompCLM (by norm_num : (0 : ℝ) < 2),
      fun f z hz ↦ coe_halfILittleCompCLM_apply_of_mem _ f hz⟩⟩

end Papers.arxiv_2202_06553
