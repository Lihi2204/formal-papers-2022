module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ScalingDelta1
public import Papers.arxiv_2208_07996.ScalingBias
public import Papers.arxiv_2208_07996.ScalingCounterexampleBase

import Papers.arxiv_2208_07996.ScalingDelta1Rem
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lower Bound on the Leading First-Order Scaling Term for the Counterexample

This module establishes the pointwise linearization remainder bound and the asymptotic lower bound
$\mathbb{E}[\alpha] \ge \frac{9}{n^2} - \frac{C}{n^{5/2}}$ for the leading first-order
bootstrap scaling term `scaleAlpha ceF ceLaw` on the two-dimensional Rademacher-quadratic
counterexample `(ceF, ceLaw)`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.est_scaleDelta1_alpha_ceLaw_lower`:
  asymptotic lower bound on `jointExpect ceLaw` of `scaleAlpha ceF ceLaw`.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{thm:main_scaling}`, `\label{eqn:thm_cond_scaling}` (§3):
  `est_scaleDelta1_alpha_ceLaw_lower`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Lower Bound on `jointExpect ceLaw (scaleAlpha ceF ceLaw)` -/

private lemma ceF_scale_g_rem_bound {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hx : ∀ i : Fin n, ‖x i‖ ≤ 2) (k₀ : Fin n → Fin n) :
    |ceF (bootstrapMean x k₀) *
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (ceF (bootstrapMean x k₁)) ^ 2) -
      (ceF (bootstrapMean x k₀)) ^ 2 *
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ ceF (bootstrapMean x k₁)) +
      (5 / 2 : ℝ) ^ 2 * ⟪gradVec ceF 0, bootstrapMean x k₀ - sampleAvg x⟫_ℝ| ≤
      40000 * (‖sampleAvg x‖ ^ 2 + ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 2 +
        bootstrapSingleExpect
          (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxbar_le : ‖sampleAvg x‖ ≤ 2 := by
    rw [sampleAvg_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]
    have hsum : ‖∑ i : Fin n, x i‖ ≤ (n : ℝ) * 2 := by
      calc ‖∑ i : Fin n, x i‖ ≤ ∑ i : Fin n, ‖x i‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hx i
        _ = (n : ℝ) * 2 := by simp
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by field_simp [hn_pos.ne'])
  have hbm_le : ∀ k₁ : Fin n → Fin n, ‖bootstrapMean x k₁‖ ≤ 2 := fun k₁ ↦ by
    rw [bootstrapMean_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]
    have hsum : ‖∑ i : Fin n, x (k₁ i)‖ ≤ (n : ℝ) * 2 := by
      calc ‖∑ i : Fin n, x (k₁ i)‖ ≤ ∑ i : Fin n, ‖x (k₁ i)‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hx (k₁ i)
        _ = (n : ℝ) * 2 := by simp
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by field_simp [hn_pos.ne'])
  have hv_le : ∀ k₁ : Fin n → Fin n, ‖bootstrapMean x k₁ - sampleAvg x‖ ≤ 4 := fun k₁ ↦
    (norm_sub_le _ _).trans (by linarith [hbm_le k₁, hxbar_le])
  let F₀ := ceF (sampleAvg x)
  let Δ : (Fin n → Fin n) → ℝ := fun k₁ ↦ ceF (bootstrapMean x k₁) - F₀
  let e₁ := bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ ceF (bootstrapMean x k₁)) - F₀
  let v₂ := bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (Δ k₁) ^ 2)
  let L := ⟪gradVec ceF 0, bootstrapMean x k₀ - sampleAvg x⟫_ℝ
  let u := ‖sampleAvg x‖
  let v : (Fin n → Fin n) → ℝ := fun k₁ ↦ ‖bootstrapMean x k₁ - sampleAvg x‖
  let V₂ := bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (v k₁) ^ 2)
  have halg := scale_g_algebraic_eq hn ceF x k₀ (5 / 2) L
  change |ceF (bootstrapMean x k₀) *
      bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (ceF (bootstrapMean x k₁)) ^ 2) -
    (ceF (bootstrapMean x k₀)) ^ 2 *
      bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ ceF (bootstrapMean x k₁)) +
    (5 / 2 : ℝ) ^ 2 * L| ≤ _
  rw [halg]
  obtain ⟨hF₀_le, hΔ_le0, htay₀, hgd₀⟩ := ceF_pointwise_bounds hxbar_le (hbm_le k₀)
  have hΔ_le : ∀ k₁, |Δ k₁| ≤ 19 * v k₁ := fun k₁ ↦
    (ceF_pointwise_bounds hxbar_le (hbm_le k₁)).2.1
  have hΔ_sq_le : ∀ k₁, (Δ k₁) ^ 2 ≤ 361 * (v k₁) ^ 2 := fun k₁ ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hΔ_le k₁) 2
    rw [sq_abs] at h1; linarith
  have hΔ₀_bound : |Δ k₀| ≤ 76 := (hΔ_le k₀).trans (by linarith [hv_le k₀])
  have hΔL : |Δ k₀ - L| ≤ 3 * u ^ 2 + 6 * (v k₀) ^ 2 := by
    have hsplit : Δ k₀ - L =
        (ceF (bootstrapMean x k₀) - ceF (sampleAvg x) -
          ⟪gradVec ceF (sampleAvg x), bootstrapMean x k₀ - sampleAvg x⟫_ℝ) +
        ⟪gradVec ceF (sampleAvg x) - gradVec ceF 0, bootstrapMean x k₀ - sampleAvg x⟫_ℝ := by
      dsimp [Δ, F₀, L]; rw [inner_sub_left]; ring
    rw [hsplit]
    have h1 := (abs_add_le _ _).trans (add_le_add htay₀ hgd₀)
    nlinarith [sq_nonneg (u - v k₀)]
  have hL_le : |L| ≤ 3 * v k₀ := by
    have hgn0 : ‖gradVec ceF 0‖ = 3 := by
      have hsq : ‖gradVec ceF 0‖ ^ 2 = 9 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [gradVec_ceF_zero, gradVec_ceF_one, PiLp.zero_apply, Real.norm_eq_abs]
        norm_num
      nlinarith [norm_nonneg (gradVec ceF 0)]
    simpa [hgn0] using abs_real_inner_le_norm (gradVec ceF 0) (bootstrapMean x k₀ - sampleAvg x)
  have hFsq_sub : |F₀ ^ 2 - (5 / 2 : ℝ) ^ 2| ≤ 600 * u := by
    have h0 : |F₀ - 5 / 2| ≤ 19 * u := by
      have h := (ceF_pointwise_bounds (by simp : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 2) hxbar_le).2.1
      have hF00 : ceF 0 = 5 / 2 := ceF_zero
      simpa [F₀, u, hF00] using h
    have hsum : |F₀ + 5 / 2| ≤ 28 := by
      linarith [abs_add_le F₀ (5 / 2 : ℝ), hF₀_le, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
    rw [show F₀ ^ 2 - (5 / 2 : ℝ) ^ 2 = (F₀ - 5 / 2) * (F₀ + 5 / 2) by ring, abs_mul]
    nlinarith [abs_nonneg (F₀ - 5 / 2), abs_nonneg (F₀ + 5 / 2), norm_nonneg (sampleAvg x)]
  have he1_le : |e₁| ≤ 3 * V₂ := by
    have hlin0 : bootstrapSingleExpect
        (fun k₁ : Fin n → Fin n ↦ ⟪gradVec ceF (sampleAvg x),
          bootstrapMean x k₁ - sampleAvg x⟫_ℝ) = 0 :=
      bootstrapSingleExpect_inner_sub_sampleAvg hn hn x (gradVec ceF (sampleAvg x))
    have he1_eq : e₁ = bootstrapSingleExpect
        (fun k₁ : Fin n → Fin n ↦ ceF (bootstrapMean x k₁) - ceF (sampleAvg x) -
          ⟪gradVec ceF (sampleAvg x), bootstrapMean x k₁ - sampleAvg x⟫_ℝ) := by
      dsimp [e₁]
      rw [bootstrapSingleExpect_sub, bootstrapSingleExpect_sub, bootstrapSingleExpect_const hn,
        hlin0, sub_zero]
    rw [he1_eq]
    have habs : |bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦
        ceF (bootstrapMean x k₁) - ceF (sampleAvg x) -
          ⟪gradVec ceF (sampleAvg x), bootstrapMean x k₁ - sampleAvg x⟫_ℝ)| ≤
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦
          |ceF (bootstrapMean x k₁) - ceF (sampleAvg x) -
            ⟪gradVec ceF (sampleAvg x), bootstrapMean x k₁ - sampleAvg x⟫_ℝ|) := by
      rw [bootstrapSingleExpect_def, bootstrapSingleExpect_def, abs_mul,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    refine habs.trans ?_
    dsimp [V₂]; rw [← bootstrapSingleExpect_const_mul]
    exact bootstrapSingleExpect_mono fun k₁ ↦ (ceF_pointwise_bounds hxbar_le (hbm_le k₁)).2.2.1
  have hV2_le : V₂ ≤ 16 := by
    calc V₂ ≤ bootstrapSingleExpect (fun _ : Fin n → Fin n ↦ (16 : ℝ)) :=
          bootstrapSingleExpect_mono fun k₁ ↦ by
            nlinarith [hv_le k₁, norm_nonneg (bootstrapMean x k₁ - sampleAvg x)]
      _ = 16 := bootstrapSingleExpect_const hn 16
  have hv2_nn : 0 ≤ v₂ := by
    dsimp [v₂]; rw [bootstrapSingleExpect_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hv2_le : v₂ ≤ 361 * V₂ := by
    dsimp [v₂, V₂]; rw [← bootstrapSingleExpect_const_mul]
    exact bootstrapSingleExpect_mono hΔ_sq_le
  have hF₀_sq : F₀ ^ 2 ≤ 625 := by nlinarith [abs_le.mp hF₀_le]
  have ht1 : |-F₀ ^ 2 * (Δ k₀ - L)| ≤ 625 * (3 * u ^ 2 + 6 * (v k₀) ^ 2) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg F₀)]
    exact mul_le_mul hF₀_sq hΔL (abs_nonneg _) (by norm_num)
  have ht2 : |-(F₀ ^ 2 - (5 / 2 : ℝ) ^ 2) * L| ≤ 900 * (u ^ 2 + (v k₀) ^ 2) := by
    rw [abs_mul, abs_neg]
    have hmul := mul_le_mul hFsq_sub hL_le (abs_nonneg _) (by positivity)
    nlinarith [sq_nonneg (u - v k₀)]
  have ht3 : |F₀ ^ 2 * e₁| ≤ 1875 * V₂ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg F₀)]
    exact (mul_le_mul hF₀_sq he1_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht4 : |F₀ * v₂| ≤ 9025 * V₂ := by
    rw [abs_mul, abs_of_nonneg hv2_nn]
    exact (mul_le_mul hF₀_le hv2_le hv2_nn (by norm_num)).trans_eq (by ring)
  have ht5 : |Δ k₀ * v₂| ≤ 27436 * V₂ := by
    rw [abs_mul, abs_of_nonneg hv2_nn]
    exact (mul_le_mul hΔ₀_bound hv2_le hv2_nn (by norm_num)).trans_eq (by ring)
  have ht6 : |-F₀ * (Δ k₀) ^ 2| ≤ 9025 * (v k₀) ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (Δ k₀))]
    exact (mul_le_mul hF₀_le (hΔ_sq_le k₀) (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht7 : |-(Δ k₀) ^ 2 * e₁| ≤ 17328 * (v k₀) ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (Δ k₀))]
    have he1_48 : |e₁| ≤ 48 := he1_le.trans (by linarith [hV2_le])
    exact (mul_le_mul (hΔ_sq_le k₀) he1_48 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hV2_nn : 0 ≤ V₂ := by
    dsimp [V₂]; rw [bootstrapSingleExpect_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have htri : |-F₀ ^ 2 * (Δ k₀ - L) - (F₀ ^ 2 - (5 / 2 : ℝ) ^ 2) * L +
      F₀ ^ 2 * e₁ + F₀ * v₂ + Δ k₀ * v₂ - F₀ * (Δ k₀) ^ 2 - (Δ k₀) ^ 2 * e₁| ≤
      |-F₀ ^ 2 * (Δ k₀ - L)| + |-(F₀ ^ 2 - (5 / 2 : ℝ) ^ 2) * L| +
      |F₀ ^ 2 * e₁| + |F₀ * v₂| + |Δ k₀ * v₂| + |-F₀ * (Δ k₀) ^ 2| + |-(Δ k₀) ^ 2 * e₁| := by
    have heq : -F₀ ^ 2 * (Δ k₀ - L) - (F₀ ^ 2 - (5 / 2 : ℝ) ^ 2) * L +
        F₀ ^ 2 * e₁ + F₀ * v₂ + Δ k₀ * v₂ - F₀ * (Δ k₀) ^ 2 - (Δ k₀) ^ 2 * e₁ =
        ((((((-F₀ ^ 2 * (Δ k₀ - L) + -(F₀ ^ 2 - (5 / 2 : ℝ) ^ 2) * L) +
          F₀ ^ 2 * e₁) + F₀ * v₂) + Δ k₀ * v₂) + -F₀ * (Δ k₀) ^ 2) + -(Δ k₀) ^ 2 * e₁) := by ring
    rw [heq]
    linarith [abs_add_le (((((-F₀ ^ 2 * (Δ k₀ - L) + -(F₀ ^ 2 - (5 / 2 : ℝ) ^ 2) * L) +
        F₀ ^ 2 * e₁) + F₀ * v₂) + Δ k₀ * v₂) + -F₀ * (Δ k₀) ^ 2) (-(Δ k₀) ^ 2 * e₁),
      abs_add_le ((((-F₀ ^ 2 * (Δ k₀ - L) + -(F₀ ^ 2 - (5 / 2 : ℝ) ^ 2) * L) +
        F₀ ^ 2 * e₁) + F₀ * v₂) + Δ k₀ * v₂) (-F₀ * (Δ k₀) ^ 2),
      abs_add_le (((-F₀ ^ 2 * (Δ k₀ - L) + -(F₀ ^ 2 - (5 / 2 : ℝ) ^ 2) * L) +
        F₀ ^ 2 * e₁) + F₀ * v₂) (Δ k₀ * v₂),
      abs_add_le ((-F₀ ^ 2 * (Δ k₀ - L) + -(F₀ ^ 2 - (5 / 2 : ℝ) ^ 2) * L) + F₀ ^ 2 * e₁) (F₀ * v₂),
      abs_add_le (-F₀ ^ 2 * (Δ k₀ - L) + -(F₀ ^ 2 - (5 / 2 : ℝ) ^ 2) * L) (F₀ ^ 2 * e₁),
      abs_add_le (-F₀ ^ 2 * (Δ k₀ - L)) (-(F₀ ^ 2 - (5 / 2 : ℝ) ^ 2) * L)]
  linarith [sq_nonneg u, sq_nonneg (v k₀), hV2_nn]

private noncomputable def ceScaleG {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (k₀ : Fin n → Fin n) : ℝ :=
  ceF (bootstrapMean x k₀) *
      bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (ceF (bootstrapMean x k₁)) ^ 2) -
    (ceF (bootstrapMean x k₀)) ^ 2 *
      bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ ceF (bootstrapMean x k₁))

private noncomputable def ceScaleA {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (k₀ : Fin n → Fin n) : ℝ :=
  -((5 / 2 : ℝ) ^ 2) * ⟪gradVec ceF 0, bootstrapMean x k₀ - sampleAvg x⟫_ℝ

private noncomputable def ceScaleR {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (k₀ : Fin n → Fin n) : ℝ :=
  ceScaleG x k₀ - ceScaleA x k₀

private lemma continuous_ceScaleG (n : ℕ) (k₀ : Fin n → Fin n) :
    Continuous (fun x ↦ ceScaleG x k₀) := by
  have hF_cont : Continuous ceF := contDiff_ceF.continuous
  rcases continuous_bootstrapExpect_pair (n := n) hF_cont with ⟨hE1_c, hE2_c⟩
  dsimp only [ceScaleG]
  exact ((hF_cont.comp (continuous_bootstrapMean k₀)).mul hE2_c).sub
    (((hF_cont.comp (continuous_bootstrapMean k₀)).pow 2).mul hE1_c)

private lemma continuous_ceScaleA (n : ℕ) (k₀ : Fin n → Fin n) :
    Continuous (fun x ↦ ceScaleA x k₀) := by
  dsimp only [ceScaleA]
  exact continuous_const.mul (continuous_const.inner
    ((continuous_bootstrapMean k₀).sub continuous_sampleAvg))

private lemma continuous_ceScaleR (n : ℕ) (k₀ : Fin n → Fin n) :
    Continuous (fun x ↦ ceScaleR x k₀) := by
  dsimp only [ceScaleR]
  exact (continuous_ceScaleG n k₀).sub (continuous_ceScaleA n k₀)

private lemma bootstrapMultiExpect_scaleAlpha_ceLaw_eq {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    bootstrapMultiExpect (fun k : Fin n → Fin n → Fin n ↦ scaleAlpha ceF ceLaw x k) =
      ((n : ℝ) * (5 / 2 : ℝ) ^ 4)⁻¹ *
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (ceScaleG x k₀) ^ 2) := by
  have hg0 : bootstrapSingleExpect (ceScaleG x) = 0 := by
    have hpt : ceScaleG x = fun k₀ : Fin n → Fin n ↦
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (ceF (bootstrapMean x k₁)) ^ 2) *
          ceF (bootstrapMean x k₀) -
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ ceF (bootstrapMean x k₁)) *
          (ceF (bootstrapMean x k₀)) ^ 2 := funext fun k₀ ↦ by
      dsimp only [ceScaleG]; ring
    rw [hpt, bootstrapSingleExpect_sub, bootstrapSingleExpect_const_mul,
      bootstrapSingleExpect_const_mul, mul_comm (bootstrapSingleExpect _), sub_self]
  have hmean_eq : (fun k : Fin n → Fin n → Fin n ↦
      (scalingS1 ceF x k *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (ceF (bootstrapMean x k₀)) ^ 2) -
        scalingS2 ceF x k *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ceF (bootstrapMean x k₀))) ^ 2) =
      fun k ↦ ((n : ℝ)⁻¹ * ∑ r : Fin n, ceScaleG x (k r) -
        bootstrapSingleExpect (ceScaleG x)) ^ 2 := by
    funext k
    rw [hg0, sub_zero, scalingS1_def, scalingS2_def]
    have hs : ∑ r : Fin n, ceScaleG x (k r) =
        (∑ r : Fin n, ceF (bootstrapMean x (k r))) *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (ceF (bootstrapMean x k₀)) ^ 2) -
        (∑ r : Fin n, (ceF (bootstrapMean x (k r))) ^ 2) *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ceF (bootstrapMean x k₀)) := by
      dsimp only [ceScaleG]; simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hs]; ring
  have hF_star : ceF (xStar ceLaw) = (5 / 2 : ℝ) := ceF_xStar_ceLaw
  have hpull : bootstrapMultiExpect
      (fun k : Fin n → Fin n → Fin n ↦ scaleAlpha ceF ceLaw x k) =
      ((5 / 2 : ℝ) ^ 4)⁻¹ * bootstrapMultiExpect (fun k : Fin n → Fin n → Fin n ↦
        (scalingS1 ceF x k *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (ceF (bootstrapMean x k₀)) ^ 2) -
          scalingS2 ceF x k *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ceF (bootstrapMean x k₀))) ^ 2) := by
    simp_rw [scaleAlpha_def, hF_star, div_eq_inv_mul, bootstrapMultiExpect_const_mul]
  rw [hpull, hmean_eq, bootstrapMultiExpect_mean_sub_expect_sq_eq hn hn (ceScaleG x)]
  simp_rw [hg0, sub_zero]
  rw [← mul_assoc, ← mul_inv, mul_comm ((5 / 2 : ℝ) ^ 4)]

private lemma ceScaleR_sq_integral_le {n : ℕ} (hn : 1 ≤ n) {C_u4 C_v4 : ℝ}
    (hu4_le : ∫ x : Fin n → EuclideanSpace ℝ (Fin 2),
      ‖sampleAvg x‖ ^ 4 ∂sampleLaw ceLaw n ≤ C_u4 / (n : ℝ) ^ 2)
    (hv4_le : ∫ x : Fin n → EuclideanSpace ℝ (Fin 2),
      bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4)
      ∂sampleLaw ceLaw n ≤ C_v4 / (n : ℝ) ^ 2) :
    ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleR x k₀) ^ 2) ∂sampleLaw ceLaw n ≤
      (3 * 40000 ^ 2 * (C_u4 + 2 * C_v4)) / (n : ℝ) ^ 2 := by
  have hR2_int : Integrable (fun x ↦ bootstrapSingleExpect (fun k₀ ↦ (ceScaleR x k₀) ^ 2))
      (sampleLaw ceLaw n) :=
    integrable_of_continuous_sampleLaw_ceLaw (continuous_bootstrapSingleExpect fun k₀ ↦
      (continuous_ceScaleR n k₀).pow 2)
  have hu4_int : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin 2) ↦ ‖sampleAvg x‖ ^ 4)
      (sampleLaw ceLaw n) :=
    integrable_of_continuous_sampleLaw_ceLaw ((continuous_sampleAvg.norm).pow 4)
  have hv4_int : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4)) (sampleLaw ceLaw n) :=
    integrable_of_continuous_sampleLaw_ceLaw (continuous_bootstrapSingleExpect fun k₀ ↦
      (((continuous_bootstrapMean k₀).sub continuous_sampleAvg).norm).pow 4)
  have hdom_int := (scaleDelta_integrable_add_fn hu4_int (hv4_int.const_mul 2)).const_mul
    (3 * 40000 ^ 2)
  have hmono : ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleR x k₀) ^ 2) ∂sampleLaw ceLaw n ≤
      ∫ x, 3 * 40000 ^ 2 * (‖sampleAvg x‖ ^ 4 + 2 * bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4))
        ∂sampleLaw ceLaw n := by
    refine integral_mono_ae hR2_int hdom_int ?_
    filter_upwards [ae_sampleLaw_ceLaw_norm_le n] with x hx
    let V₂ := bootstrapSingleExpect
      (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 2)
    let V₄ := bootstrapSingleExpect
      (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 4)
    have hV2_sq : V₂ ^ 2 ≤ V₄ := by
      have hj := bootstrapSingleExpect_pow_two_pow_le hn 1
        (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 2)
      simpa only [pow_one, ← pow_mul] using hj
    have hpt : ∀ k₀, (ceScaleR x k₀) ^ 2 ≤ 3 * 40000 ^ 2 *
        (‖sampleAvg x‖ ^ 4 + ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4 + V₂ ^ 2) := by
      intro k₀
      have hrem : |ceScaleR x k₀| ≤ 40000 * (‖sampleAvg x‖ ^ 2 +
          ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 2 + V₂) := by
        have h := ceF_scale_g_rem_bound hn hx k₀
        dsimp only [ceScaleR, ceScaleG, ceScaleA]
        rw [neg_mul, sub_neg_eq_add]
        exact h
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hrem 2
      rw [sq_abs, mul_pow] at hsq
      nlinarith [sq_nonneg (‖sampleAvg x‖ ^ 2 - ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 2),
        sq_nonneg (‖bootstrapMean x k₀ - sampleAvg x‖ ^ 2 - V₂),
        sq_nonneg (V₂ - ‖sampleAvg x‖ ^ 2)]
    calc bootstrapSingleExpect (fun k₀ ↦ (ceScaleR x k₀) ^ 2)
        ≤ bootstrapSingleExpect (fun k₀ ↦ 3 * 40000 ^ 2 *
            ((‖sampleAvg x‖ ^ 4 + ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4) + V₂ ^ 2)) :=
          bootstrapSingleExpect_mono hpt
      _ = 3 * 40000 ^ 2 * (‖sampleAvg x‖ ^ 4 + V₄ + V₂ ^ 2) := by
          rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add,
            bootstrapSingleExpect_add, bootstrapSingleExpect_const hn,
            bootstrapSingleExpect_const hn]
      _ ≤ 3 * 40000 ^ 2 * (‖sampleAvg x‖ ^ 4 + 2 * V₄) := by linarith
  rw [integral_const_mul, integral_add hu4_int (hv4_int.const_mul 2), integral_const_mul] at hmono
  calc ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleR x k₀) ^ 2) ∂sampleLaw ceLaw n
      ≤ 3 * 40000 ^ 2 * (C_u4 / (n : ℝ) ^ 2 + 2 * (C_v4 / (n : ℝ) ^ 2)) :=
        hmono.trans (mul_le_mul_of_nonneg_left (add_le_add hu4_le
          (mul_le_mul_of_nonneg_left hv4_le zero_le_two)) (by positivity))
    _ = (3 * 40000 ^ 2 * (C_u4 + 2 * C_v4)) / (n : ℝ) ^ 2 := by ring

private lemma ceScaleA_sq_integral_bounds {n : ℕ} (hn : 1 ≤ n) {C_in : ℝ} (hCin_0 : 0 ≤ C_in)
    (hCin : |∫ x : Fin n → EuclideanSpace ℝ (Fin 2),
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        ⟪gradVec ceF 0, bootstrapMean x k₀ - sampleAvg x⟫_ℝ ^ 2) ∂sampleLaw ceLaw n -
      (n : ℝ)⁻¹ * quadForm (moment2Matrix ceLaw) (gradVec ceF 0)| ≤ C_in / (n : ℝ) ^ 2) :
    (5 / 2 : ℝ) ^ 4 * (9 / (n : ℝ) - C_in / (n : ℝ) ^ 2) ≤
        ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleA x k₀) ^ 2) ∂sampleLaw ceLaw n ∧
      ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleA x k₀) ^ 2) ∂sampleLaw ceLaw n ≤
        ((5 / 2 : ℝ) ^ 4 * (9 + C_in)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hA2_eq : ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleA x k₀) ^ 2) ∂sampleLaw ceLaw n =
      (5 / 2 : ℝ) ^ 4 * ∫ x, bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        ⟪gradVec ceF 0, bootstrapMean x k₀ - sampleAvg x⟫_ℝ ^ 2) ∂sampleLaw ceLaw n := by
    rw [← integral_const_mul]
    congr 1; funext x; rw [← bootstrapSingleExpect_const_mul]
    congr 1; funext k₀; dsimp only [ceScaleA]; ring
  have hCin_n := abs_le.mp hCin
  have hq_eq : quadForm (moment2Matrix ceLaw) (gradVec ceF 0) = 9 := by
    rw [← xStar_ceLaw, ← sigma1_eq_quadForm ceF ceLaw, sigma1_ceF_ceLaw]
  rw [hq_eq, inv_mul_eq_div] at hCin_n
  refine ⟨?_, ?_⟩
  · rw [hA2_eq]
    exact mul_le_mul_of_nonneg_left (by linarith [hCin_n.1]) (by positivity)
  · rw [hA2_eq]
    have h1 : C_in / (n : ℝ) ^ 2 ≤ C_in / (n : ℝ) :=
      div_le_div_of_nonneg_left hCin_0 hn_pos (by nlinarith [hn1])
    calc (5 / 2 : ℝ) ^ 4 * _
        ≤ (5 / 2 : ℝ) ^ 4 * (9 / (n : ℝ) + C_in / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [hCin_n.2, h1]) (by positivity)
      _ = ((5 / 2 : ℝ) ^ 4 * (9 + C_in)) / (n : ℝ) := by ring

private lemma ceScaleAR_abs_integral_le {n : ℕ} (hn : 1 ≤ n) {C_A C_R2 : ℝ}
    (hCA : 0 ≤ C_A) (hCR2 : 0 ≤ C_R2)
    (hA2_up : ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleA x k₀) ^ 2) ∂sampleLaw ceLaw n ≤
      C_A / (n : ℝ))
    (hR2_le : ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleR x k₀) ^ 2) ∂sampleLaw ceLaw n ≤
      C_R2 / (n : ℝ) ^ 2) :
    ∫ x, bootstrapSingleExpect (fun k₀ ↦ |ceScaleA x k₀ * ceScaleR x k₀|) ∂sampleLaw ceLaw n ≤
      Real.sqrt C_A * Real.sqrt C_R2 / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA2_int : Integrable (fun x ↦ bootstrapSingleExpect (fun k₀ ↦ (ceScaleA x k₀) ^ 2))
      (sampleLaw ceLaw n) :=
    integrable_of_continuous_sampleLaw_ceLaw (continuous_bootstrapSingleExpect fun k₀ ↦
      (continuous_ceScaleA n k₀).pow 2)
  have hR2_int : Integrable (fun x ↦ bootstrapSingleExpect (fun k₀ ↦ (ceScaleR x k₀) ^ 2))
      (sampleLaw ceLaw n) :=
    integrable_of_continuous_sampleLaw_ceLaw (continuous_bootstrapSingleExpect fun k₀ ↦
      (continuous_ceScaleR n k₀).pow 2)
  have hcs := jointSingleExpect_abs_mul_le_sqrt ceLaw (continuous_ceScaleA n)
    (continuous_ceScaleR n) hA2_int hR2_int
  have hsA : Real.sqrt (∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleA x k₀) ^ 2)
      ∂sampleLaw ceLaw n) ≤ Real.sqrt C_A / Real.sqrt (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hA2_up
    rwa [Real.sqrt_div hCA] at h
  have hsR : Real.sqrt (∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleR x k₀) ^ 2)
      ∂sampleLaw ceLaw n) ≤ Real.sqrt C_R2 / (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hR2_le
    rwa [Real.sqrt_div hCR2, Real.sqrt_sq hn_pos.le] at h
  have hrpow : Real.sqrt (n : ℝ) * (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; norm_num
  calc ∫ x, bootstrapSingleExpect (fun k₀ ↦ |ceScaleA x k₀ * ceScaleR x k₀|) ∂sampleLaw ceLaw n
      ≤ (Real.sqrt C_A / Real.sqrt (n : ℝ)) * (Real.sqrt C_R2 / (n : ℝ)) :=
        hcs.trans (mul_le_mul hsA hsR (Real.sqrt_nonneg _) (by positivity))
    _ = Real.sqrt C_A * Real.sqrt C_R2 / (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [← hrpow]; ring

/-- Asymptotic lower bound $\mathbb{E}[\alpha] \ge \frac{9}{n^2} - \frac{C}{n^{5/2}}$ for the
leading linearized term `scaleAlpha` on the two-dimensional counterexample `(ceF, ceLaw)`. -/
lemma est_scaleDelta1_alpha_ceLaw_lower :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      9 / (n : ℝ) ^ 2 - C / (n : ℝ) ^ ((5 : ℝ) / 2) ≤
        jointExpect ceLaw
          (fun x (k : Fin n → Fin n → Fin n) ↦ scaleAlpha ceF ceLaw x k) := by
  have : IsProbabilityMeasure ceLaw := isProbabilityMeasure_ceLaw
  have hμ := hasFiniteMomentsAllOrders_ceLaw
  obtain ⟨C_in, hCin_0, hCin⟩ :=
    bootstrap_inner_sq_expect_approx ceLaw hμ.hasFiniteMomentsUpTo8 (gradVec ceF 0)
  obtain ⟨C_u4, hCu4_0, hCu4⟩ := sampleAvg_sub_xStar_pow_two_mul_bound (m := 2) (by omega) ceLaw hμ
  obtain ⟨C_v4, hCv4_0, hCv4⟩ := bootstrap_diff_pow_two_mul_bound (m := 2) (by omega) ceLaw hμ
  let Fstar : ℝ := 5 / 2
  let C_A : ℝ := Fstar ^ 4 * (9 + C_in)
  let C_R2 : ℝ := 3 * 40000 ^ 2 * (C_u4 + 2 * C_v4)
  let C : ℝ := C_in + 2 * Real.sqrt C_A * Real.sqrt C_R2 / Fstar ^ 4
  refine ⟨C, by dsimp [C, C_A, C_R2, Fstar]; positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hCA_0 : 0 ≤ C_A := by dsimp [C_A, Fstar]; positivity
  have hCR2_0 : 0 ≤ C_R2 := by dsimp [C_R2]; positivity
  have halpha_eq : (fun x : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      bootstrapMultiExpect (fun k : Fin n → Fin n → Fin n ↦ scaleAlpha ceF ceLaw x k)) =
      fun x ↦ ((n : ℝ) * Fstar ^ 4)⁻¹ *
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (ceScaleG x k₀) ^ 2) :=
    funext fun x ↦ bootstrapMultiExpect_scaleAlpha_ceLaw_eq hn x
  have hg2_int : Integrable (fun x ↦ bootstrapSingleExpect (fun k₀ ↦ (ceScaleG x k₀) ^ 2))
      (sampleLaw ceLaw n) :=
    integrable_of_continuous_sampleLaw_ceLaw (continuous_bootstrapSingleExpect fun k₀ ↦
      (continuous_ceScaleG n k₀).pow 2)
  have hA2_int : Integrable (fun x ↦ bootstrapSingleExpect (fun k₀ ↦ (ceScaleA x k₀) ^ 2))
      (sampleLaw ceLaw n) :=
    integrable_of_continuous_sampleLaw_ceLaw (continuous_bootstrapSingleExpect fun k₀ ↦
      (continuous_ceScaleA n k₀).pow 2)
  have hAR_int : Integrable (fun x ↦ bootstrapSingleExpect
      (fun k₀ ↦ |ceScaleA x k₀ * ceScaleR x k₀|)) (sampleLaw ceLaw n) :=
    integrable_of_continuous_sampleLaw_ceLaw (continuous_bootstrapSingleExpect fun k₀ ↦
      ((continuous_ceScaleA n k₀).mul (continuous_ceScaleR n k₀)).abs)
  have hu4_le : ∫ x : Fin n → EuclideanSpace ℝ (Fin 2),
      ‖sampleAvg x‖ ^ 4 ∂sampleLaw ceLaw n ≤ C_u4 / (n : ℝ) ^ 2 := by
    simpa only [xStar_ceLaw, sub_zero] using hCu4 n hn
  have hv4_le : ∫ x : Fin n → EuclideanSpace ℝ (Fin 2),
      bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4)
      ∂sampleLaw ceLaw n ≤ C_v4 / (n : ℝ) ^ 2 := hCv4 n hn
  have hR2_le : ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleR x k₀) ^ 2) ∂sampleLaw ceLaw n ≤
      C_R2 / (n : ℝ) ^ 2 :=
    ceScaleR_sq_integral_le hn hu4_le hv4_le
  have hA2_bounds := ceScaleA_sq_integral_bounds hn hCin_0 (hCin n hn)
  have hA2_low : Fstar ^ 4 * (9 / (n : ℝ) - C_in / (n : ℝ) ^ 2) ≤
      ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleA x k₀) ^ 2) ∂sampleLaw ceLaw n :=
    hA2_bounds.1
  have hA2_up : ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleA x k₀) ^ 2) ∂sampleLaw ceLaw n ≤
      C_A / (n : ℝ) :=
    hA2_bounds.2
  have hAR_le := ceScaleAR_abs_integral_le hn hCA_0 hCR2_0 hA2_up hR2_le
  have hg_low : ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleA x k₀) ^ 2) ∂sampleLaw ceLaw n -
      2 * ∫ x, bootstrapSingleExpect (fun k₀ ↦ |ceScaleA x k₀ * ceScaleR x k₀|)
        ∂sampleLaw ceLaw n ≤
      ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleG x k₀) ^ 2) ∂sampleLaw ceLaw n := by
    have hmono : ∫ x, (bootstrapSingleExpect (fun k₀ ↦ (ceScaleA x k₀) ^ 2) -
          2 * bootstrapSingleExpect (fun k₀ ↦ |ceScaleA x k₀ * ceScaleR x k₀|))
          ∂sampleLaw ceLaw n ≤
        ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleG x k₀) ^ 2) ∂sampleLaw ceLaw n := by
      refine integral_mono (hA2_int.sub (hAR_int.const_mul 2)) hg2_int fun x ↦ ?_
      dsimp only
      rw [← bootstrapSingleExpect_const_mul, ← bootstrapSingleExpect_sub]
      refine bootstrapSingleExpect_mono fun k₀ ↦ ?_
      have heq : ceScaleG x k₀ = ceScaleA x k₀ + ceScaleR x k₀ := by
        dsimp only [ceScaleR]; ring
      rw [heq]
      nlinarith [neg_abs_le (ceScaleA x k₀ * ceScaleR x k₀), sq_nonneg (ceScaleR x k₀)]
    rwa [integral_sub hA2_int (hAR_int.const_mul 2), integral_const_mul] at hmono
  rw [jointExpect_def, halpha_eq, integral_const_mul]
  have hcomb : ((n : ℝ) * Fstar ^ 4)⁻¹ *
      (Fstar ^ 4 * (9 / (n : ℝ) - C_in / (n : ℝ) ^ 2) -
        2 * (Real.sqrt C_A * Real.sqrt C_R2 / (n : ℝ) ^ ((3 : ℝ) / 2))) ≤
      ((n : ℝ) * Fstar ^ 4)⁻¹ *
        ∫ x, bootstrapSingleExpect (fun k₀ ↦ (ceScaleG x k₀) ^ 2) ∂sampleLaw ceLaw n :=
    mul_le_mul_of_nonneg_left (by linarith [hA2_low, hAR_le, hg_low]) (by positivity)
  have h52 : (n : ℝ) ^ ((5 : ℝ) / 2) ≤ (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast (n : ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hC1 : C_in / (n : ℝ) ^ 3 ≤ C_in / (n : ℝ) ^ ((5 : ℝ) / 2) :=
    div_le_div_of_nonneg_left hCin_0 (Real.rpow_pos_of_pos hn_pos _) h52
  have hrpow5 : (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ ((5 : ℝ) / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; norm_num
  have halg_out : ((n : ℝ) * Fstar ^ 4)⁻¹ *
      (Fstar ^ 4 * (9 / (n : ℝ) - C_in / (n : ℝ) ^ 2) -
        2 * (Real.sqrt C_A * Real.sqrt C_R2 / (n : ℝ) ^ ((3 : ℝ) / 2))) =
      9 / (n : ℝ) ^ 2 - C_in / (n : ℝ) ^ 3 -
        (2 * Real.sqrt C_A * Real.sqrt C_R2 / Fstar ^ 4) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [← hrpow5]
    have hFs_ne : Fstar ^ 4 ≠ 0 := by dsimp [Fstar]; norm_num
    have hr3_ne : (n : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hn_pos.ne', hFs_ne, hr3_ne]
    ring
  rw [halg_out] at hcomb
  linarith [show C / (n : ℝ) ^ ((5 : ℝ) / 2) =
    C_in / (n : ℝ) ^ ((5 : ℝ) / 2) +
      (2 * Real.sqrt C_A * Real.sqrt C_R2 / Fstar ^ 4) / (n : ℝ) ^ ((5 : ℝ) / 2) by
    dsimp [C]; ring]

end Papers.arxiv_2208_07996
