module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Jeremias Knoblauch,
   François-Xavier Briol, Chris. J. Oates, "Generalised Bayesian Inference for Discrete
   Intractable Likelihood", arXiv:2206.08420 (v2), https://arxiv.org/abs/2206.08420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08420.DFDBayesAsymptotics
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.SuccPred.Fin
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian

/-!
# Three-State Discrete Counterexample to Unguarded Theorem 1 (`thm:bvm`)

Formalizes the 3-state discrete exponential-like model `threeStatePModel` on `Fin 3` over `ℝ²`
with heavy-tailed prior `threeStatePrior` (and its normalized probability density
`threeStateProbPrior`), proving all hypotheses of `thm:bvm` except outside-`U` separation while
showing the DFD-Bayes posterior mass on `Metric.ball 0 (1 / 2)` converges almost surely to `0`
(`## Formalization Notes` Item 2) under standard Lean axioms for `arXiv:2206.08420v2`.
-/

public section

namespace Papers.arxiv_2206_08420

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
/-! ### 3-State Discrete Counterexample (`thm_bvm_counterexample`) -/

section Counterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev S3 : Fin 1 → Type := fun _ ↦ Fin 3
private abbrev X3 := X S3
private def pt0 : X3 := fun _ ↦ 0
private def pt1 : X3 := fun _ ↦ 1
private def pt2 : X3 := fun _ ↦ 2

/-- Three-state discrete family on `Fin 3` over `ℝ²` for `thm_bvm_counterexample`: on
`Metric.ball 0 1` it covers an open neighborhood of the uniform PMF `(1/3, 1/3, 1/3)`, while on
`2 < ‖θ‖` it returns along an irrational `(1, √2)` ray as `(1 + ‖θ‖ ^ 4)⁻¹`. -/
noncomputable def threeStatePModel (θ : EuclideanSpace ℝ (Fin 2))
    (x : X (fun _ : Fin 1 ↦ Fin 3)) : ℝ :=
  let a : ℝ := if ‖θ‖ < 1 then (1 / 10 : ℝ) * θ 0 else (1 / 10 : ℝ) / (1 + ‖θ‖ ^ 4)
  let b : ℝ := if ‖θ‖ < 1 then (1 / 10 : ℝ) * θ 1 else
    ((1 / 10 : ℝ) * Real.sqrt 2) / (1 + ‖θ‖ ^ 4)
  if x 0 = 0 then 1 / 3 + a else if x 0 = 1 then 1 / 3 + b else 1 / 3 - a - b

/-- Unfolding equation for `threeStatePModel`. -/
theorem threeStatePModel_def :
    threeStatePModel = fun (θ : EuclideanSpace ℝ (Fin 2))
      (x : X (fun _ : Fin 1 ↦ Fin 3)) ↦
      let a : ℝ := if ‖θ‖ < 1 then (1 / 10 : ℝ) * θ 0 else (1 / 10 : ℝ) / (1 + ‖θ‖ ^ 4)
      let b : ℝ := if ‖θ‖ < 1 then (1 / 10 : ℝ) * θ 1 else
        ((1 / 10 : ℝ) * Real.sqrt 2) / (1 + ‖θ‖ ^ 4)
      if x 0 = 0 then 1 / 3 + a else if x 0 = 1 then 1 / 3 + b else 1 / 3 - a - b := by rfl

/-- Pointwise evaluation of `threeStatePModel`. -/
@[simp] theorem threeStatePModel_apply (θ : EuclideanSpace ℝ (Fin 2))
    (x : X (fun _ : Fin 1 ↦ Fin 3)) :
    threeStatePModel θ x =
      let a : ℝ := if ‖θ‖ < 1 then (1 / 10 : ℝ) * θ 0 else (1 / 10 : ℝ) / (1 + ‖θ‖ ^ 4)
      let b : ℝ := if ‖θ‖ < 1 then (1 / 10 : ℝ) * θ 1 else
        ((1 / 10 : ℝ) * Real.sqrt 2) / (1 + ‖θ‖ ^ 4)
      if x 0 = 0 then 1 / 3 + a else if x 0 = 1 then 1 / 3 + b else 1 / 3 - a - b := by rfl

/-- Heavy-tailed integrable prior supported on `Metric.ball 0 1 ∪ {θ | 2 < ‖θ‖}` for
`thm_bvm_counterexample`. -/
noncomputable def threeStatePrior (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖θ‖ < 1 ∨ 2 < ‖θ‖ then (1 + ‖θ‖ ^ 2)⁻¹ * (1 + √(1 + ‖θ‖))⁻¹ else 0

/-- Unfolding equation for `threeStatePrior`. -/
theorem threeStatePrior_def :
    threeStatePrior = fun (θ : EuclideanSpace ℝ (Fin 2)) ↦
      if ‖θ‖ < 1 ∨ 2 < ‖θ‖ then (1 + ‖θ‖ ^ 2)⁻¹ * (1 + √(1 + ‖θ‖))⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `threeStatePrior`. -/
@[simp] theorem threeStatePrior_apply (θ : EuclideanSpace ℝ (Fin 2)) :
    threeStatePrior θ =
      if ‖θ‖ < 1 ∨ 2 < ‖θ‖ then (1 + ‖θ‖ ^ 2)⁻¹ * (1 + √(1 + ‖θ‖))⁻¹ else 0 := by rfl

private lemma x3_cases (x : X3) : x = pt0 ∨ x = pt1 ∨ x = pt2 := by
  have : (x 0).val = 0 ∨ (x 0).val = 1 ∨ (x 0).val = 2 := by have := (x 0).isLt; omega
  rcases this with h | h | h <;> [left; (right; left); (right; right)] <;>
    exact funext fun i ↦ Fin.ext (by rw [Fin.eq_zero i]; exact h)

private lemma pt_ne : pt0 ≠ pt1 ∧ pt0 ≠ pt2 ∧ pt1 ≠ pt2 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congr_fun h 0 <;> simp [pt0, pt1, pt2] at this

private lemma coordMinus_pts :
    coordMinus (0 : Fin 1) (embedX pt0) = embedX pt2 ∧
    coordMinus (0 : Fin 1) (embedX pt1) = embedX pt0 ∧
    coordMinus (0 : Fin 1) (embedX pt2) = embedX pt1 := by
  have hm : IsMin (0 : Fin 3) := isMin_bot; have hM : IsMax (2 : Fin 3) := isMax_top
  have mk (a b : Fin 3) (h : axisPlusX a = b) :
      coordMinus (0 : Fin 1) (embedX (fun _ ↦ b)) = embedX (fun _ ↦ a) := by
    rw [← show coordPlusX (0 : Fin 1) (fun _ ↦ a) = fun _ ↦ b from funext fun i ↦ by
      rw [Fin.eq_zero i, coordPlusX_apply_self, h], coordMinus_embedX_coordPlusX]
  exact ⟨mk 2 0 (axisPlusX_of_isMin_isMax_of_isMax hm hM hM),
    mk 0 1 ((axisPlusX_of_isMin_isMax_of_not_isMax hm hM
      (not_isMax_of_lt (by decide : (0 : Fin 3) < 2))).trans (by decide)),
    mk 1 2 ((axisPlusX_of_isMin_isMax_of_not_isMax hm hM
      (not_isMax_of_lt (by decide : (1 : Fin 3) < 2))).trans (by decide))⟩

private lemma ce_tsum_x3 (f : X3 → ℝ) : (∑' x : X3, f x) = f pt0 + f pt1 + f pt2 :=
  let e : X3 ≃ Fin 3 :=
    ⟨fun x ↦ x 0, fun j _ ↦ j, fun _ ↦ funext fun i ↦ by rw [Fin.eq_zero i], fun _ ↦ rfl⟩
  by rw [tsum_fintype, ← Equiv.sum_comp e.symm, Fin.sum_univ_three]; rfl

private lemma ce_p_posDist : IsPosProbDist (fun _ : X3 ↦ (1 / 3 : ℝ)) :=
  (isPosProbDist_iff _).mpr ⟨fun _ ↦ by norm_num, (hasSum_fintype _).summable, by
    rw [ce_tsum_x3]; norm_num⟩

private lemma ce_inL2 (p : X3 → ℝ) (g : X3 → Fin 1 → ℝ) : InL2Vec p g :=
  (inL2Vec_iff _ _).mpr fun _ ↦ (hasSum_fintype _).summable

private lemma ce_int (f : X3 → ℝ) : Integrable f (posProbMeasure fun _ : X3 ↦ 1 / 3) :=
  (integrable_posProbMeasure_iff ce_p_posDist.nonneg).mpr (hasSum_fintype _).summable

private lemma ce_p_scoreRatio (x : X3) (i : Fin 1) :
    scoreRatio (fun _ : X3 ↦ (1 / 3 : ℝ)) x i = 0 := by
  rw [Fin.eq_zero i, scoreRatio_apply, bwdDiff_apply]
  rcases x3_cases x with rfl | rfl | rfl <;>
    simp [coordMinus_pts.1, coordMinus_pts.2.1, coordMinus_pts.2.2]

private lemma cePModel_sub_abs_le (θ : E2) (x : X3) : |threeStatePModel θ x - 1 / 3| ≤
    if ‖θ‖ < 1 then (1 / 4 : ℝ) else (1 / 4 : ℝ) * (1 + ‖θ‖ ^ 4)⁻¹ := by
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hne : (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by decide
  by_cases hθ : ‖θ‖ < 1
  · have hi (i : Fin 2) : |θ i| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le θ i).trans hθ.le
    rcases abs_le.mp (hi 0) with ⟨_, _⟩; rcases abs_le.mp (hi 1) with ⟨_, _⟩
    rw [abs_le]; constructor <;> rcases x3_cases x with rfl | rfl | rfl <;>
      simp [threeStatePModel_apply, pt0, pt1, pt2, hθ, hne.1, hne.2.1, hne.2.2] <;> linarith
  · have hpos : (0 : ℝ) ≤ (1 + ‖θ‖ ^ 4)⁻¹ := by positivity
    rw [abs_le]; constructor <;> rcases x3_cases x with rfl | rfl | rfl <;>
      simp [threeStatePModel_apply, pt0, pt1, pt2, hθ, hne.1, hne.2.1, hne.2.2,
        div_eq_mul_inv] <;> nlinarith [Real.sqrt_nonneg 2]

private lemma cePModel_bounds (θ : E2) (x : X3) :
    (1 / 12 : ℝ) ≤ threeStatePModel θ x ∧ threeStatePModel θ x ≤ (7 / 12 : ℝ) := by
  have h1 : (if ‖θ‖ < 1 then (1 / 4 : ℝ) else (1 / 4 : ℝ) * (1 + ‖θ‖ ^ 4)⁻¹) ≤ 1 / 4 := by
    split_ifs <;> [exact le_rfl; exact mul_le_of_le_one_right (by norm_num)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (pow_nonneg (norm_nonneg θ) 4)))]
  rcases abs_le.mp ((cePModel_sub_abs_le θ x).trans h1) with ⟨_, _⟩
  exact ⟨by linarith, by linarith⟩

private lemma cePModel_isPosProbDist (θ : E2) : IsPosProbDist (threeStatePModel θ) :=
  (isPosProbDist_iff _).mpr ⟨fun x ↦ lt_of_lt_of_le (by norm_num) (cePModel_bounds θ x).1,
    (hasSum_fintype _).summable,
    by rw [ce_tsum_x3]; simp [threeStatePModel_apply, pt0, pt1, pt2]; ring⟩

private lemma cePModel_measurable (x : X3) : Measurable (fun θ : E2 ↦ threeStatePModel θ x) := by
  have hp c₁ c₂ (i : Fin 2) :
      Measurable fun θ : E2 ↦ if ‖θ‖ < 1 then c₁ * θ i else c₂ / (1 + ‖θ‖ ^ 4) :=
    Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable
      (measurable_const.div (by fun_prop))
  simp only [threeStatePModel_def]; split_ifs <;>
    [exact measurable_const.add (hp _ _ 0); exact measurable_const.add (hp _ _ 1);
     exact (measurable_const.sub (hp _ _ 0)).sub (hp _ _ 1)]

private noncomputable def cePModelLin (θ : E2) (x : X3) : ℝ :=
  if x 0 = 0 then 1 / 3 + (1 / 10 : ℝ) * θ 0 else if x 0 = 1 then 1 / 3 + (1 / 10 : ℝ) * θ 1
  else 1 / 3 - (1 / 10 : ℝ) * θ 0 - (1 / 10 : ℝ) * θ 1

private lemma cePModel_eq_lin_on {θ : E2} (hθ : ‖θ‖ < 1) (x : X3) :
    threeStatePModel θ x = cePModelLin θ x := by
  simp only [threeStatePModel_apply, cePModelLin, hθ, ↓reduceIte]

private lemma cePModelLin_contDiff (x : X3) : ContDiff ℝ 3 (fun θ : E2 ↦ cePModelLin θ x) := by
  have h0 : ContDiff ℝ 3 (fun θ : E2 ↦ θ 0) := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ 3 (fun θ : E2 ↦ θ 1) := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  dsimp only [cePModelLin]; split_ifs <;> fun_prop

private lemma ce_hasDerivative :
    HasDerivativeAssumption (fun _ : X3 ↦ (1 / 3 : ℝ)) threeStatePModel (Metric.ball 0 1) := by
  have hm {θ} (hθ : θ ∈ Metric.ball (0 : E2) 1) : ‖θ‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hθ
  have hc y : ContDiffOn ℝ 3 (fun θ ↦ cePModelLin θ y) (Metric.ball 0 (3 / 2)) :=
    (cePModelLin_contDiff y).contDiffOn
  have hp y θ (hθ : θ ∈ Metric.ball (0 : E2) (3 / 2)) : 0 < cePModelLin θ y := by
    rw [Metric.mem_ball, dist_zero_right] at hθ
    rcases abs_lt.mp ((PiLp.norm_apply_le θ 0).trans_lt hθ) with ⟨_, _⟩
    rcases abs_lt.mp ((PiLp.norm_apply_le θ 1).trans_lt hθ) with ⟨_, _⟩
    dsimp only [cePModelLin]; split_ifs <;> linarith
  have hbd (s : Fin 3) (f g : E2 → ℝ) (hf : ContDiffOn ℝ 3 f (Metric.ball (0 : E2) (3 / 2)))
      (heq : ∀ θ ∈ Metric.ball (0 : E2) 1, g =ᶠ[𝓝 θ] f) :
      ∃ M : ℝ, ∀ θ ∈ Metric.ball (0 : E2) 1, ‖iteratedFDeriv ℝ (s.val + 1) g θ‖ ≤ M :=
    let ⟨M, hM⟩ := (isCompact_closedBall (0 : E2) 1).bddAbove_image
      (((ContinuousOn.continuousOn_iteratedFDeriv hf Metric.isOpen_ball
        (by exact_mod_cast (by omega : s.val + 1 ≤ 3))).norm).mono
        (Metric.closedBall_subset_ball (by norm_num)))
    ⟨M, fun θ hθ ↦ ((heq θ hθ).iteratedFDeriv ℝ (s.val + 1)).eq_of_nhds ▸
      hM ⟨θ, Metric.ball_subset_closedBall hθ, rfl⟩⟩
  refine (hasDerivativeAssumption_iff _ _ _).mpr
    ⟨fun x ↦ (cePModelLin_contDiff x).contDiffOn.congr fun _ hθ ↦
      cePModel_eq_lin_on (hm hθ) x,
    fun x θ _ ↦ lt_of_lt_of_le (by norm_num) (cePModel_bounds θ x).1, fun j s ↦ ⟨?_, ?_⟩⟩
  · choose M1 hM1 using fun x : X3 ↦ hbd s
      (fun ϑ ↦ rPlus cePModelLin j x ϑ) (rPlus threeStatePModel j x)
      (rPlus_contDiffOn hc hp j x) fun _ hθ ↦ Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds hθ) fun _ hϑ ↦ by
        simp only [rPlus_apply, cePModel_eq_lin_on (hm hϑ)]
    exact ⟨M1, ce_int _, hM1⟩
  · choose M2 hM2 using fun x : X3 ↦ hbd s
      (fun ϑ ↦ rMinus cePModelLin j x ϑ ^ 2)
      (fun ϑ ↦ rMinus threeStatePModel j x ϑ ^ 2) (rMinus_sq_contDiffOn hc hp j x)
      fun _ hθ ↦ Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hθ) fun _ hϑ ↦ by
        by_cases hall : ∀ i, (coordMinus j (embedX x) i).isSome
        · simp only [rMinus_apply, extZero_def, hall, cePModel_eq_lin_on (hm hϑ)]
        · simp [rMinus_apply, extZero_def, hall]
    exact ⟨M2, ce_int _, hM2⟩

private lemma ce_dfd_p_eq (θ : E2) :
    discreteFisherDiv (threeStatePModel θ) (fun _ ↦ (1 / 3 : ℝ)) = (1 / 3 : ℝ) *
      (scoreRatio (threeStatePModel θ) pt0 0 ^ 2 + scoreRatio (threeStatePModel θ) pt1 0 ^ 2 +
        scoreRatio (threeStatePModel θ) pt2 0 ^ 2) := by
  rw [discreteFisherDiv_apply, ce_tsum_x3]
  simp only [Fin.sum_univ_one, ce_p_scoreRatio, sub_zero]; ring

private lemma ce_scoreRatio_lin {θ : E2} (hθ : ‖θ‖ < 1) :
    scoreRatio (threeStatePModel θ) pt0 0 = ((2 * θ 0 + θ 1) / 10) / cePModelLin θ pt0 ∧
    scoreRatio (threeStatePModel θ) pt1 0 = ((θ 1 - θ 0) / 10) / cePModelLin θ pt1 ∧
    scoreRatio (threeStatePModel θ) pt2 0 = ((-θ 0 - 2 * θ 1) / 10) / cePModelLin θ pt2 := by
  refine ⟨?_, ?_, ?_⟩ <;> [rw [scoreRatio_apply, bwdDiff_apply, coordMinus_pts.1];
    rw [scoreRatio_apply, bwdDiff_apply, coordMinus_pts.2.1];
    rw [scoreRatio_apply, bwdDiff_apply, coordMinus_pts.2.2]] <;>
    simp only [extZero_embedX, cePModel_eq_lin_on hθ, cePModelLin, pt0, pt1, pt2] <;>
    norm_num <;> ring_nf

private lemma ce_dfd_ball_ge {θ : E2} (hθ : ‖θ‖ < 1) :
    ‖θ‖ ^ 2 / 100 ≤ discreteFisherDiv (threeStatePModel θ) (fun _ ↦ (1 / 3 : ℝ)) := by
  obtain ⟨hs0, hs1, hs2⟩ := ce_scoreRatio_lin hθ
  have hsq u x : u ^ 2 ≤ (u / cePModelLin θ x) ^ 2 := by
    have hb := cePModel_eq_lin_on hθ x ▸ cePModel_bounds θ x
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos (by linarith [hb.1]))]
    exact mul_le_of_le_one_right (sq_nonneg u) (by nlinarith [hb.1, hb.2])
  have hnorm : ‖θ‖ ^ 2 = (θ 0) ^ 2 + (θ 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
  rw [ce_dfd_p_eq, hs0, hs1, hs2, hnorm]
  nlinarith [sq_nonneg (θ 0 + θ 1), hsq ((2 * θ 0 + θ 1) / 10) pt0,
    hsq ((θ 1 - θ 0) / 10) pt1, hsq ((-θ 0 - 2 * θ 1) / 10) pt2]

private lemma ce_fderiv_sq_div {N : E2 →L[ℝ] ℝ} (x : X3) :
    let f : E2 → ℝ := fun θ ↦ (N θ / cePModelLin θ x) ^ 2
    ContDiffAt ℝ 2 f 0 ∧ HasFDerivAt (fderiv ℝ f)
      (ContinuousLinearMap.smulRight ((6 : ℝ) • N) ((3 : ℝ) • N)) 0 := by
  intro f; let r : E2 → ℝ := fun θ ↦ N θ / cePModelLin θ x
  have hden0 : cePModelLin 0 x = 1 / 3 := by
    rcases x3_cases x with rfl | rfl | rfl <;> simp [cePModelLin, pt0, pt1, pt2]
  have hcd_lin : ContDiffAt ℝ 2 (fun θ ↦ cePModelLin θ x) 0 :=
    ((cePModelLin_contDiff x).of_le (by norm_num)).contDiffAt
  have hr_cd : ContDiffAt ℝ 2 r 0 :=
    (N.contDiff (n := 2)).contDiffAt.div hcd_lin (by rw [hden0]; norm_num)
  have hL : HasFDerivAt r ((3 : ℝ) • N) 0 := by
    convert N.hasFDerivAt.mul ((hasFDerivAt_inv' (by rw [hden0]; norm_num :
      cePModelLin 0 x ≠ 0)).comp 0 (hcd_lin.differentiableAt (by norm_num)).hasFDerivAt)
      using 1 <;> [ext θ; ext v] <;> simp [r, div_eq_mul_inv, hden0, N.map_zero]
  have h_ev : fderiv ℝ f =ᶠ[𝓝 0] fun θ ↦ (2 * r θ) • fderiv ℝ r θ := by
    filter_upwards [hr_cd.eventually (by simp)] with θ hθ
    change fderiv ℝ (fun ϑ ↦ r ϑ ^ 2) θ = (2 * r θ) • fderiv ℝ r θ
    rw [((hθ.differentiableAt (by norm_num)).hasFDerivAt.pow 2).fderiv]
    ext v; simp
  have hr0 : r 0 = 0 := by simp [r, N.map_zero]
  have h2r : HasFDerivAt (fun θ ↦ 2 * r θ) ((6 : ℝ) • N) 0 := by
    convert hL.const_mul (2 : ℝ) using 1; ext v; simp; ring
  have h_smul := (h2r.smul ((hr_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt).congr_of_eventuallyEq h_ev
  refine ⟨hr_cd.pow 2, ?_⟩
  convert h_smul using 1
  simp [hr0, hL.fderiv]

private lemma ce_hessian_det_unit :
    let HStar := (1 / 10000 : ℝ) •
      euclideanHessian (fun θ ↦ discreteFisherDiv (threeStatePModel θ) (fun _ ↦ 1 / 3)) 0
    IsUnit HStar.det := by
  intro HStar
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  let N : Fin 3 → E2 →L[ℝ] ℝ := ![
    (2 / 10 : ℝ) • p0 + (1 / 10 : ℝ) • p1,
    (-(1 / 10 : ℝ)) • p0 + (1 / 10 : ℝ) • p1,
    (-(1 / 10 : ℝ)) • p0 - (2 / 10 : ℝ) • p1]
  let pts : Fin 3 → X3 := ![pt0, pt1, pt2]
  let f (k : Fin 3) (θ : E2) : ℝ := (N k θ / cePModelLin θ (pts k)) ^ 2
  have hf k := ce_fderiv_sq_div (N := N k) (pts k)
  have hev : (fun θ ↦ discreteFisherDiv (threeStatePModel θ) (fun _ ↦ (1 / 3 : ℝ))) =ᶠ[𝓝 0]
      fun θ ↦ (1 / 3 : ℝ) * ∑ k : Fin 3, f k θ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun θ hθ ↦ by
      obtain ⟨s0, s1, s2⟩ := ce_scoreRatio_lin
        (by simpa [Metric.mem_ball, dist_zero_right] using hθ)
      dsimp only; rw [ce_dfd_p_eq, s0, s1, s2, Fin.sum_univ_three]
      simp only [f, N, pts, p0, p1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, add_apply, smul_apply, smul_eq_mul,
        EuclideanSpace.proj, PiLp.proj_apply]
      norm_num; ring_nf
  have hfd_sum : HasFDerivAt (fderiv ℝ (fun θ ↦ (1 / 3 : ℝ) * ∑ k : Fin 3, f k θ))
      ((1 / 3 : ℝ) • ∑ k : Fin 3,
        ContinuousLinearMap.smulRight ((6 : ℝ) • N k) ((3 : ℝ) • N k)) 0 :=
    ((HasFDerivAt.fun_sum fun k _ ↦ (hf k).2).const_smul (1 / 3 : ℝ)).congr_of_eventuallyEq <|
      by
        filter_upwards [eventually_all.mpr fun k ↦ (hf k).1.eventually (by simp)] with θ hθ
        exact ((HasFDerivAt.fun_sum fun k _ ↦
          ((hθ k).differentiableAt (by norm_num)).hasFDerivAt).const_mul (1 / 3 : ℝ)).fderiv
  have hev_fd : fderiv ℝ (fun θ ↦ discreteFisherDiv (threeStatePModel θ) (fun _ ↦ 1 / 3)) =ᶠ[𝓝 0]
      fderiv ℝ (fun θ ↦ (1 / 3 : ℝ) * ∑ k : Fin 3, f k θ) :=
    (eventually_eventually_nhds.mpr hev).mono fun _ h ↦ Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) h
  have h_hess (i j : Fin 2) :
      euclideanHessian (fun θ ↦ discreteFisherDiv (threeStatePModel θ) (fun _ ↦ 1 / 3)) 0 i j =
        6 * ∑ k : Fin 3, N k (EuclideanSpace.single i 1) * N k (EuclideanSpace.single j 1) := by
    rw [euclideanHessian_apply, hev_fd.fderiv_eq, hfd_sum.fderiv]
    simp only [smul_apply, sum_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdet : HStar.det = (1 / 10000 : ℝ) ^ 2 * (243 / 2500 : ℝ) := by
    dsimp only [HStar]; rw [Matrix.det_fin_two]
    simp only [Matrix.smul_apply, smul_eq_mul, h_hess, Fin.sum_univ_three, N, p0, p1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, add_apply,
      smul_apply, EuclideanSpace.proj, PiLp.proj_apply]
    norm_num
  rw [hdet, isUnit_iff_ne_zero]; norm_num

private lemma cePrior_nonneg (θ : E2) : 0 ≤ threeStatePrior θ := by
  rw [threeStatePrior_apply]; split_ifs <;> positivity

private lemma cePrior_le_one (θ : E2) : threeStatePrior θ ≤ 1 := by
  rw [threeStatePrior_apply]; split_ifs
  · exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀
      (by linarith [Real.sqrt_nonneg (1 + ‖θ‖)]))).trans
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖θ‖]))
  · norm_num

private lemma cePrior_base_continuous :
    Continuous (fun θ : E2 ↦ (1 + ‖θ‖ ^ 2)⁻¹ * (1 + √(1 + ‖θ‖))⁻¹) :=
  ((continuous_const.add (continuous_norm.pow 2)).inv₀
    (fun _ ↦ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')).mul
    ((continuous_const.add (continuous_const.add continuous_norm).sqrt).inv₀
      (fun _ ↦ (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'))

private lemma cePrior_measurable : Measurable threeStatePrior :=
  (show threeStatePrior = {θ : E2 | ‖θ‖ < 1 ∨ 2 < ‖θ‖}.indicator
      (fun θ : E2 ↦ (1 + ‖θ‖ ^ 2)⁻¹ * (1 + √(1 + ‖θ‖))⁻¹) from
    funext fun θ ↦ by simp [threeStatePrior_apply, Set.indicator]) ▸
  cePrior_base_continuous.measurable.indicator ((isOpen_lt continuous_norm continuous_const).union
    (isOpen_lt continuous_const continuous_norm)).measurableSet

private lemma cePrior_integrable : Integrable threeStatePrior volume := by
  refine ((integrable_one_add_norm (E := E2) (μ := volume) (r := 5 / 2)
    (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul 2).mono'
    cePrior_measurable.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (cePrior_nonneg θ), threeStatePrior_apply]
  split_ifs
  · have hpos : (0 : ℝ) < 1 + ‖θ‖ := by positivity
    have h4 : (1 + ‖θ‖) ^ 2 ≤ 2 * (1 + ‖θ‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖θ‖)]
    have h1 : (1 + ‖θ‖ ^ 2)⁻¹ ≤ 2 * ((1 + ‖θ‖) ^ 2)⁻¹ :=
      (le_mul_inv_iff₀ (by positivity : (0 : ℝ) < (1 + ‖θ‖) ^ 2)).mpr
        ((inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 1 + ‖θ‖ ^ 2)).mpr (by linarith))
    have h2 : (1 + √(1 + ‖θ‖))⁻¹ ≤ (√(1 + ‖θ‖))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hpos) (le_add_of_nonneg_left zero_le_one)
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, ← Real.rpow_natCast, ← Real.rpow_neg hpos.le,
      mul_assoc, ← Real.rpow_add hpos]; norm_num
  · positivity

private lemma ce_exp_prior_integrable {D : E2 → ℝ} (hD_nn : ∀ θ, 0 ≤ D θ)
    (hD_meas : Measurable D) {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun θ ↦ Real.exp (-(β * (n : ℝ) * D θ)) * threeStatePrior θ) volume :=
  cePrior_integrable.mono' ((Real.continuous_exp.measurable.comp
    ((measurable_const.mul hD_meas).neg)).aestronglyMeasurable.mul
    cePrior_measurable.aestronglyMeasurable) (ae_of_all _ fun θ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (cePrior_nonneg θ))]
      exact mul_le_of_le_one_left (cePrior_nonneg θ)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (hD_nn θ)))))

private noncomputable def ceP : Measure (ℕ → X3) :=
  Measure.infinitePi (fun _ : ℕ ↦ posProbMeasure (fun _ ↦ (1 / 3 : ℝ)))
private noncomputable def ceEps (n : ℕ) : ℝ := √(8 * Real.log (n : ℝ) / (n : ℝ))
private noncomputable def ceEmpFreq (n : ℕ) (ω : ℕ → X3) (x : X3) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, if ω k = x then 1 else 0

private lemma ce_sum_range_eq (n : ℕ) (ω : ℕ → X3) (g : X3 → ℝ) :
    ∑ k ∈ Finset.range n, g (ω k) = (∑ k ∈ Finset.range n, if ω k = pt0 then 1 else 0) * g pt0 +
      (∑ k ∈ Finset.range n, if ω k = pt1 then 1 else 0) * g pt1 +
      (∑ k ∈ Finset.range n, if ω k = pt2 then 1 else 0) * g pt2 := by
  simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rcases x3_cases (ω k) with h | h | h <;>
      simp [h, pt_ne.1, pt_ne.2.1, pt_ne.2.2, pt_ne.1.symm, pt_ne.2.1.symm, pt_ne.2.2.symm]

private lemma ce_empFreq_pos {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → X3)
    (hge : ∀ x, (1 / 4 : ℝ) ≤ ceEmpFreq n ω x) : IsPosProbDist (ceEmpFreq n ω) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  refine (isPosProbDist_iff _).mpr ⟨fun x ↦ by linarith [hge x], (hasSum_fintype _).summable, ?_⟩
  have h1 := (ce_sum_range_eq n ω (fun _ ↦ (1 : ℝ))).symm
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  rw [ce_tsum_x3]; simp only [ceEmpFreq]; rw [← mul_add, ← mul_add, h1, inv_mul_cancel₀ hn_pos.ne']

private lemma ce_empiricalDFDLoss_eq (n : ℕ) (ω : ℕ → X3)
    (hf : IsPosProbDist (ceEmpFreq n ω)) (θ : E2) :
    empiricalDFDLoss (threeStatePModel θ) ω n =
      discreteFisherDiv (threeStatePModel θ) (ceEmpFreq n ω) -
        ∑' x : X3, ceEmpFreq n ω x * ∑ i : Fin 1, scoreRatio (ceEmpFreq n ω) x i ^ 2 := by
  rw [← dfdPopLoss_eq_discreteFisherDiv_sub (cePModel_isPosProbDist θ).ne_zero hf
    (ce_inL2 _ _) (ce_inL2 _ _)]
  simp only [dfdPopLoss_apply, ce_tsum_x3, dfdLossPointwise_apply, ceEmpFreq,
    empiricalDFDLoss_apply, ce_sum_range_eq]; ring

private lemma ce_chernoff_side {φ : X3 → ℝ} (hφ_bd : ∀ x, |φ x| ≤ 1)
    (hφ_zero : ∫ x, φ x ∂posProbMeasure (fun _ : X3 ↦ 1 / 3) = 0) {n : ℕ} (hn : 2 ≤ n) :
    ceP {ω | ceEps n ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ (ω k)} ≤
      ENNReal.ofReal (((n : ℝ) ^ 2)⁻¹) := by
  let μ₃ := posProbMeasure (fun _ : X3 ↦ (1 / 3 : ℝ))
  have : IsProbabilityMeasure μ₃ := isProbabilityMeasure_posProbMeasure ce_p_posDist
  have : IsProbabilityMeasure ceP := by dsimp only [ceP]; infer_instance
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm : Measurable φ := measurable_of_countable φ
  have h_ind : iIndepFun (fun k ω ↦ φ (ω k)) ceP :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₃) (X := fun _ (x : X3) ↦ x)
      fun _ ↦ measurable_id).comp (fun _ ↦ φ) fun _ ↦ hm
  have h_sg k : HasSubgaussianMGF (fun ω ↦ φ (ω k)) 1 ceP := by
    have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (X := fun ω : ℕ → X3 ↦ φ (ω k)) (hm.comp (measurable_pi_apply k)).aemeasurable
      (ae_of_all _ fun ω ↦ abs_le.mp (hφ_bd (ω k)))
      (((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₃) k).hasLaw.integral_comp
        hm.aestronglyMeasurable).trans hφ_zero)
    rwa [show ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 1 from by
      ext; push_cast; rw [Real.norm_of_nonneg (by norm_num)]; norm_num] at hsub
  have hsq : ((n : ℝ) * ceEps n) ^ 2 = 8 * (n : ℝ) * Real.log (n : ℝ) := by
    dsimp only [ceEps]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']
  have h_hoeff : ceP.real {ω | (n : ℝ) * ceEps n ≤ ∑ k ∈ Finset.range n, φ (ω k)} ≤
      ((n : ℝ) ^ 2)⁻¹ :=
    (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun h_ind (c := 1) (n := n)
      (ε := (n : ℝ) * ceEps n) (fun k _ ↦ h_sg k)
      (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))).trans <| by
      rw [hsq, NNReal.coe_one, mul_one, show -((8 : ℝ) * n * Real.log n) / (2 * n) =
        -(4 * Real.log n) by field_simp [hn_pos.ne']; ring]
      calc Real.exp (-(4 * Real.log (n : ℝ)))
          ≤ Real.exp (-Real.log ((n : ℝ) ^ 2)) := Real.exp_le_exp.mpr (by
            rw [Real.log_pow]; push_cast; linarith [Real.log_natCast_nonneg n])
        _ = ((n : ℝ) ^ 2)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  rw [← ofReal_measureReal,
    show {ω : ℕ → X3 | ceEps n ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ (ω k)} =
      {ω : ℕ → X3 | (n : ℝ) * ceEps n ≤ ∑ k ∈ Finset.range n, φ (ω k)} from
      Set.ext fun ω ↦ by simp only [Set.mem_ofPred_eq, le_inv_mul_iff₀ hn_pos]]
  exact ENNReal.ofReal_le_ofReal h_hoeff

private lemma ce_empFreq_ae :
    ∀ᵐ ω ∂ceP, ∀ x : X3, ∀ᶠ n in atTop, |ceEmpFreq n ω x - 1 / 3| < ceEps n := by
  rw [ae_all_iff]; intro x
  have : IsProbabilityMeasure (posProbMeasure (fun _ : X3 ↦ (1 / 3 : ℝ))) :=
    isProbabilityMeasure_posProbMeasure ce_p_posDist
  have : IsProbabilityMeasure ceP := by dsimp only [ceP]; infer_instance
  let φ : X3 → ℝ := fun y ↦ (if y = x then 1 else 0) - 1 / 3
  have hφ_bd y : |φ y| ≤ 1 := by dsimp only [φ]; split_ifs <;> norm_num
  have hφ_zero : ∫ y, φ y ∂posProbMeasure (fun _ : X3 ↦ 1 / 3) = 0 := by
    rw [integral_posProbMeasure_eq_tsum ce_p_posDist.nonneg (ce_int _), ce_tsum_x3]
    rcases x3_cases x with rfl | rfl | rfl <;>
      simp [φ, pt_ne.1, pt_ne.2.1, pt_ne.2.2, pt_ne.1.symm, pt_ne.2.1.symm, pt_ne.2.2.symm] <;>
      norm_num
  have hbd (n : ℕ) : ceP {ω | ceEps n ≤ |ceEmpFreq n ω x - 1 / 3|} ≤
      (if n < 2 then (1 : ℝ≥0∞) else 0) + ENNReal.ofReal (2 / (n : ℝ) ^ 2) := by
    by_cases hn : n < 2
    · exact prob_le_one.trans (by simp [hn])
    · have hn2 : 2 ≤ n := not_lt.mp hn; have hn_pos : (0 : ℝ) < n := by positivity
      have hsub : {ω : ℕ → X3 | ceEps n ≤ |ceEmpFreq n ω x - 1 / 3|} ⊆
          {ω | ceEps n ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ (ω k)} ∪
          {ω | ceEps n ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (-φ (ω k))} := fun ω hω ↦ by
        have heq : ceEmpFreq n ω x - 1 / 3 = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ (ω k) := by
          simp only [ceEmpFreq, φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
        rw [Set.mem_ofPred_eq, heq, le_abs] at hω
        exact hω.imp id fun h ↦ by simpa [Finset.sum_neg_distrib, mul_neg] using h
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
        (ce_chernoff_side hφ_bd hφ_zero hn2)
        (ce_chernoff_side (φ := fun y ↦ -φ y) (fun y ↦ (abs_neg (φ y)).symm ▸ hφ_bd y)
          (by rw [integral_neg, hφ_zero, neg_zero]) hn2)).trans ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_add]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  have htsum : (∑' n : ℕ, ((if n < 2 then (1 : ℝ≥0∞) else 0) +
      ENNReal.ofReal (2 / (n : ℝ) ^ 2))) < ⊤ := by
    rw [tsum_add, tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by
        simp [Finset.mem_range.not.mp hn], ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2).congr fun k ↦ by ring)]
    exact ENNReal.add_lt_top.mpr ⟨by simp, ENNReal.ofReal_lt_top⟩
  exact (ae_eventually_notMem ((tsum_le_tsum hbd).trans_lt htsum).ne).mono
    fun ω hω ↦ hω.mono fun n hn ↦ by simpa using hn

private lemma ce_2d_gaussian_integrable :
    Integrable (fun u : E2 ↦ Real.exp (-‖u‖ ^ 2 / 2)) volume := by
  have hprob : (stdGaussian E2) Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.stdGaussian_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at hprob
  have hint : Integrable (fun u : E2 ↦ (2 * Real.pi)⁻¹ * Real.exp (-‖u‖ ^ 2 / 2)) volume :=
    ⟨by fun_prop, (lintegral_congr fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]).trans_lt
      (by simpa [Real.rpow_neg_one] using hprob.le.trans_lt ENNReal.one_lt_top)⟩
  exact (hint.const_mul (2 * Real.pi)).congr
    (ae_of_all _ fun _ ↦ by field_simp [show (2 : ℝ) * Real.pi ≠ 0 by positivity])

private lemma ce_gibbs_ball_real_eq {D : E2 → ℝ} (hD_nn : ∀ θ, 0 ≤ D θ) (hD_meas : Measurable D)
    {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    let ψ₀ := volume.withDensity (fun θ : E2 ↦ ENNReal.ofReal (threeStatePrior θ))
    (gibbsPosterior ψ₀ (fun θ ↦ β * (n : ℝ) * D θ)).real (Metric.ball 0 (1 / 2)) =
      (∫ θ in Metric.ball (0 : E2) (1 / 2),
        Real.exp (-(β * (n : ℝ) * D θ)) * threeStatePrior θ ∂volume) /
      ∫ θ : E2, Real.exp (-(β * (n : ℝ) * D θ)) * threeStatePrior θ ∂volume := by
  intro ψ₀; let V : E2 → ℝ := fun θ ↦ β * (n : ℝ) * D θ
  have hL := ce_exp_prior_integrable hD_nn hD_meas (n := n) hβ
  have hZ : gibbsPartition ψ₀ V = ∫ θ, Real.exp (-V θ) * threeStatePrior θ ∂volume := by
    rw [gibbsPartition_eq_integral, TauCeti.Probability.integral_withDensity_ofReal
      cePrior_measurable.aemeasurable (ae_of_all _ cePrior_nonneg)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [smul_eq_mul, mul_comm])
  have hdn θ : 0 ≤ gibbsDensity ψ₀ V θ := by
    rw [gibbsDensity_apply, hZ]
    exact mul_nonneg (inv_nonneg.mpr (integral_nonneg fun ϑ ↦
      mul_nonneg (Real.exp_nonneg _) (cePrior_nonneg ϑ))) (Real.exp_nonneg _)
  have heq : (fun θ ↦ gibbsDensity ψ₀ V θ * threeStatePrior θ) =
      fun θ ↦ (gibbsPartition ψ₀ V)⁻¹ * (Real.exp (-V θ) * threeStatePrior θ) :=
    funext fun θ ↦ by simp [gibbsDensity_apply, mul_assoc]
  rw [Measure.real_def, gibbsPosterior_apply _ _ Metric.isOpen_ball.measurableSet]
  dsimp only [ψ₀]; rw [setLIntegral_withDensity_eq_setLIntegral_mul volume
    cePrior_measurable.ennreal_ofReal (measurable_gibbsDensity ψ₀
      (hD_meas.const_mul _)).ennreal_ofReal Metric.isOpen_ball.measurableSet]
  simp only [Pi.mul_apply]
  rw [show (fun θ ↦ ENNReal.ofReal (threeStatePrior θ) * ENNReal.ofReal (gibbsDensity ψ₀ V θ)) =
      fun θ ↦ ENNReal.ofReal (gibbsDensity ψ₀ V θ * threeStatePrior θ) from
      funext fun θ ↦ by rw [mul_comm, ← ENNReal.ofReal_mul (hdn θ)],
    ← ofReal_integral_eq_lintegral_ofReal (heq ▸ (hL.const_mul _).integrableOn)
      (ae_of_all _ fun θ ↦ mul_nonneg (hdn θ) (cePrior_nonneg θ)),
    ENNReal.toReal_ofReal (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun θ _ ↦
      mul_nonneg (hdn θ) (cePrior_nonneg θ)), heq, integral_const_mul, hZ, mul_comm,
    ← div_eq_mul_inv]

private noncomputable def ceThetaN (n : ℕ) (ω : ℕ → X3) : E2 :=
  WithLp.toLp 2 ![10 * (ceEmpFreq n ω pt0 - 1 / 3), 10 * (ceEmpFreq n ω pt1 - 1 / 3)]
private noncomputable def ceI2 : ℝ := ∫ u : E2, Real.exp (-‖u‖ ^ 2 / 2) ∂volume
private noncomputable def ceC0 : ℝ := volume.real (Metric.ball (0 : E2) 1)
private noncomputable def ceConst : ℝ :=
  (ceI2 / (2 * ((1 / 10000 : ℝ) * (3 / 800)))) * (Real.exp 1 * (40 / (3 * ceC0)))

private lemma ce_min_at {n : ℕ} {ω : ℕ → X3}
    (hbd : ∀ x : X3, |ceEmpFreq n ω x - 1 / 3| < ceEps n)
    (hsmall : 8 * Real.log (n : ℝ) / (n : ℝ) ≤ (1 / 20 : ℝ) ^ 2) :
    ceThetaN n ω ∈ Metric.ball (0 : E2) 1 ∧
      (∀ θ : E2, empiricalDFDLoss (threeStatePModel (ceThetaN n ω)) (fun k ↦ ω k) n ≤
        empiricalDFDLoss (threeStatePModel θ) (fun k ↦ ω k) n) ∧
      (∀ θ : E2, empiricalDFDLoss (threeStatePModel θ) (fun k ↦ ω k) n =
        empiricalDFDLoss (threeStatePModel (ceThetaN n ω)) (fun k ↦ ω k) n →
        θ = ceThetaN n ω) := by
  have h_lt20 x : |ceEmpFreq n ω x - 1 / 3| < 1 / 20 :=
    (hbd x).trans_le (Real.sqrt_le_iff.mpr ⟨by norm_num, hsmall⟩)
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h ↦ by
    have := h_lt20 pt0; simp [h, ceEmpFreq] at this; norm_num at this
  have hf_pos := ce_empFreq_pos hn1 ω fun x ↦ by linarith [(abs_lt.mp (h_lt20 x)).1]
  have hθn_n1 : ‖ceThetaN n ω‖ < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [ceThetaN, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (ceEmpFreq n ω pt0 - 1 / 3), sq_abs (ceEmpFreq n ω pt1 - 1 / 3),
      abs_lt.mp (h_lt20 pt0), abs_lt.mp (h_lt20 pt1)]
  have hmod_eq : threeStatePModel (ceThetaN n ω) = ceEmpFreq n ω := funext fun x ↦ by
    have hsum := (ce_tsum_x3 _).symm.trans hf_pos.tsum_eq_one
    rw [cePModel_eq_lin_on hθn_n1]; rcases x3_cases x with rfl | rfl | rfl <;>
      simp [cePModelLin, ceThetaN, pt0, pt1, pt2]; linarith
  have h0 : discreteFisherDiv (ceEmpFreq n ω) (ceEmpFreq n ω) = 0 :=
    (discreteFisherDiv_eq_zero_iff hf_pos hf_pos (ce_inL2 _ _) (ce_inL2 _ _)).mpr rfl
  refine ⟨Metric.mem_ball.mpr ((dist_zero_right (ceThetaN n ω)).symm ▸ hθn_n1), fun θ ↦ by
      rw [ce_empiricalDFDLoss_eq n ω hf_pos θ, ce_empiricalDFDLoss_eq n ω hf_pos _, hmod_eq, h0]
      linarith [discreteFisherDiv_nonneg (p := threeStatePModel θ) hf_pos.nonneg], fun θ h_eq ↦ ?_⟩
  rw [ce_empiricalDFDLoss_eq n ω hf_pos θ, ce_empiricalDFDLoss_eq n ω hf_pos _, hmod_eq, h0] at h_eq
  have hp_eq := (discreteFisherDiv_eq_zero_iff (cePModel_isPosProbDist θ) hf_pos
    (ce_inL2 _ _) (ce_inL2 _ _)).mp (by linarith)
  have h0' := congr_fun hp_eq pt0; have h1' := congr_fun hp_eq pt1
  by_cases hθU : ‖θ‖ < 1
  · rw [cePModel_eq_lin_on hθU pt0] at h0'; rw [cePModel_eq_lin_on hθU pt1] at h1'
    simp [cePModelLin, pt0, pt1] at h0' h1'
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [ceThetaN] <;> linarith
  · have ha : 1 / 3 + (1 / 10 : ℝ) / (1 + ‖θ‖ ^ 4) = ceEmpFreq n ω pt0 := by
      simpa [threeStatePModel_apply, hθU, pt0] using h0'
    have hb : 1 / 3 + ((1 / 10 : ℝ) * Real.sqrt 2) / (1 + ‖θ‖ ^ 4) = ceEmpFreq n ω pt1 := by
      simpa [threeStatePModel_apply, hθU, pt1] using h1'
    have hrat x : ∃ q : ℚ, ceEmpFreq n ω x - 1 / 3 = q :=
      ⟨((Finset.range n).filter (fun k ↦ ω k = x)).card / (n : ℚ) - 1 / 3, by
        simp only [ceEmpFreq, Finset.sum_boole]; push_cast; ring⟩
    obtain ⟨q₀, hq₀⟩ := hrat pt0; obtain ⟨q₁, hq₁⟩ := hrat pt1
    have hq₀_ne : q₀ ≠ 0 := fun hq ↦ by
      rw [hq, Rat.cast_zero] at hq₀
      linarith [show (0 : ℝ) < (1 / 10) / (1 + ‖θ‖ ^ 4) by positivity]
    exact False.elim (irrational_sqrt_two.ne_rat (q₁ / q₀) (by
      push_cast; rw [← hq₀, ← hq₁, show ceEmpFreq n ω pt0 - 1 / 3 = (1 / 10 : ℝ) / (1 + ‖θ‖ ^ 4)
        by linarith, show ceEmpFreq n ω pt1 - 1 / 3 = ((1 / 10 : ℝ) * Real.sqrt 2) /
        (1 + ‖θ‖ ^ 4) by linarith]; field_simp [show 1 + ‖θ‖ ^ 4 ≠ 0 by positivity]))

private lemma ce_scoreRatio_sq_le {q : X3 → ℝ} {c δ : ℝ} (hc : 0 < c)
    (hq_low : ∀ x, c ≤ q x) (hq_close : ∀ x, |q x - 1 / 3| ≤ δ) (x : X3) :
    scoreRatio q x 0 ^ 2 ≤ (2 * δ / c) ^ 2 := by
  have hbw : |bwdDiff q x 0| ≤ 2 * δ := by
    have htri a b : |q a - q b| ≤ 2 * δ := (abs_sub_le _ (1 / 3) _).trans
      (by rw [abs_sub_comm (1 / 3 : ℝ)]; linarith [hq_close a, hq_close b])
    rw [bwdDiff_apply]; rcases x3_cases x with rfl | rfl | rfl <;>
      simp only [coordMinus_pts.1, coordMinus_pts.2.1, coordMinus_pts.2.2, extZero_embedX] <;>
      apply htri
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (by
    rw [scoreRatio_apply, abs_div, abs_of_pos (lt_of_lt_of_le hc (hq_low x))]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hc (hq_low x)).trans
      (div_le_div_of_nonneg_right hbw hc.le)) 2)

private lemma ce_ball_real_le {n : ℕ} {ω : ℕ → X3}
    (hbd : ∀ x : X3, |ceEmpFreq n ω x - 1 / 3| < ceEps n)
    (hsmall : 8 * Real.log (n : ℝ) / (n : ℝ) ≤ (1 / 20 : ℝ) ^ 2) (hn4 : 4 ≤ n) :
    (dfdBayesPosterior (volume.withDensity fun θ ↦ ENNReal.ofReal (threeStatePrior θ))
      threeStatePModel (fun k ↦ ω k) n (1 / 10000 : ℝ)).real (Metric.ball 0 (1 / 2)) ≤
      ceConst * (n : ℝ) ^ (-(3 / 10 : ℝ)) := by
  let β : ℝ := 1 / 10000; let C_num : ℝ := ceI2 / (2 * (β * (3 / 800)))
  let C_den : ℝ := Real.exp 1 * (40 / (3 * ceC0))
  let D_f : E2 → ℝ := fun θ ↦ discreteFisherDiv (threeStatePModel θ) (ceEmpFreq n ω)
  let E_n : ℝ := discreteFisherDiv (fun _ : X3 ↦ 1 / 3) (ceEmpFreq n ω)
  have hc₀_pos : 0 < ceC0 := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hn_pos : (0 : ℝ) < n := by positivity
  have hf_ge x : (1 / 4 : ℝ) ≤ ceEmpFreq n ω x := by
    linarith [(abs_lt.mp ((hbd x).trans_le (Real.sqrt_le_iff.mpr ⟨by norm_num, hsmall⟩))).1]
  have hf_pos := ce_empFreq_pos (n := n) (by omega) ω hf_ge
  have hsum1 : ceEmpFreq n ω pt0 + ceEmpFreq n ω pt1 + ceEmpFreq n ω pt2 = 1 :=
    (ce_tsum_x3 _).symm.trans hf_pos.tsum_eq_one
  have hD_f_meas : Measurable D_f := by
    have hsr x : Measurable (fun θ : E2 ↦ scoreRatio (threeStatePModel θ) x 0) := by
      rcases x3_cases x with rfl | rfl | rfl <;> simp only [scoreRatio_apply, bwdDiff_apply,
        coordMinus_pts.1, coordMinus_pts.2.1, coordMinus_pts.2.2, extZero_embedX] <;>
        exact ((cePModel_measurable _).sub (cePModel_measurable _)).div (cePModel_measurable _)
    let mk x := (((hsr x).sub_const (scoreRatio (ceEmpFreq n ω) x 0)).pow_const 2).const_mul
      (ceEmpFreq n ω x)
    simp only [D_f, discreteFisherDiv_def, ce_tsum_x3, Fin.sum_univ_one]
    exact ((mk pt0).add (mk pt1)).add (mk pt2)
  have hE_n_le : E_n ≤ 512 * Real.log (n : ℝ) / (n : ℝ) := by
    have hpt x : scoreRatio (ceEmpFreq n ω) x 0 ^ 2 ≤ 512 * Real.log (n : ℝ) / (n : ℝ) :=
      (ce_scoreRatio_sq_le (by norm_num) hf_ge (fun y ↦ (hbd y).le) x).trans_eq (by
        simp only [ceEps]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring)
    simp only [E_n, discreteFisherDiv_apply, Fin.sum_univ_one, ce_p_scoreRatio, zero_sub, neg_sq,
      ce_tsum_x3]
    nlinarith [hpt pt0, hpt pt1, hpt pt2, hf_pos.nonneg pt0, hf_pos.nonneg pt1, hf_pos.nonneg pt2]
  have h_int_exp := ce_exp_prior_integrable (fun θ ↦ discreteFisherDiv_nonneg hf_pos.nonneg)
    hD_f_meas (n := n) (by norm_num : (0 : ℝ) ≤ β)
  have hNum_le : ∫ θ in Metric.ball (0 : E2) (1 / 2),
      Real.exp (-(β * (n : ℝ) * D_f θ)) * threeStatePrior θ ∂volume ≤
      Real.exp (β * (n : ℝ) * E_n) * (C_num / (n : ℝ)) := by
    let c : ℝ := β * (3 / 800 : ℝ); let R : ℝ := √(2 * (n : ℝ) * c)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hgauss := (ce_2d_gaussian_integrable.comp_smul hR_pos.ne').const_mul
      (Real.exp (β * (n : ℝ) * E_n))
    have h_low θ (hθ : θ ∈ Metric.ball (0 : E2) (1 / 2)) :
        (3 / 800 : ℝ) * ‖θ‖ ^ 2 - E_n ≤ D_f θ := by
      have hθ1 : ‖θ‖ < 1 := by rw [Metric.mem_ball, dist_zero_right] at hθ; linarith
      have hsq x : (1 / 8 : ℝ) * scoreRatio (threeStatePModel θ) x 0 ^ 2 -
          ceEmpFreq n ω x * scoreRatio (ceEmpFreq n ω) x 0 ^ 2 ≤ ceEmpFreq n ω x *
          (scoreRatio (threeStatePModel θ) x 0 - scoreRatio (ceEmpFreq n ω) x 0) ^ 2 := by
        let u := scoreRatio (threeStatePModel θ) x 0; let v := scoreRatio (ceEmpFreq n ω) x 0
        nlinarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u - 2 * v)] :
          (1 / 2 : ℝ) * u ^ 2 - v ^ 2 ≤ (u - v) ^ 2) (hf_pos.nonneg x),
          mul_le_mul_of_nonneg_right (hf_ge x) (sq_nonneg u)]
      simp only [D_f, E_n, discreteFisherDiv_apply, ce_tsum_x3, Fin.sum_univ_one,
        ce_p_scoreRatio, zero_sub, neg_sq]
      linarith [hsq pt0, hsq pt1, hsq pt2, ce_dfd_ball_ge hθ1, ce_dfd_p_eq θ]
    refine (setIntegral_mono_on h_int_exp.integrableOn hgauss.integrableOn
      Metric.isOpen_ball.measurableSet fun θ hθ ↦
        (mul_le_of_le_one_right (Real.exp_nonneg _) (cePrior_le_one θ)).trans <| by
          rw [show Real.exp (-‖R • θ‖ ^ 2 / 2) = Real.exp (-(n : ℝ) * c * ‖θ‖ ^ 2) from by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mul_pow,
              Real.sq_sqrt (by positivity)]; congr 1; ring, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by dsimp only [c]; nlinarith [h_low θ hθ])).trans <|
      (setIntegral_le_integral hgauss
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).trans_eq ?_
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
        (fun u : E2 ↦ Real.exp (-‖u‖ ^ 2 / 2)) R (hR := hR_pos.le),
      finrank_euclideanSpace_fin, Real.sq_sqrt (by positivity), smul_eq_mul,
      show (∫ u : E2, Real.exp (-‖u‖ ^ 2 / 2) ∂volume) = ceI2 from rfl]
    dsimp only [C_num]; rw [show c = β * (3 / 800 : ℝ) from rfl]; field_simp [hn_pos.ne']
  let A : Set E2 := Metric.ball (0 : E2) (2 * (n : ℝ)) \ Metric.ball (0 : E2) (n : ℝ)
  have hDen_ge : Real.exp (-1) * Real.exp (-(2 * β * (n : ℝ) * E_n)) *
      ((3 * ceC0 / 40) / √(n : ℝ)) ≤
      ∫ θ : E2, Real.exp (-(β * (n : ℝ) * D_f θ)) * threeStatePrior θ ∂volume := by
    have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have h72 : 72 * β / (n : ℝ) ≤ 1 := by dsimp only [β]; rw [div_le_one hn_pos]; linarith
    have hA_vol :
        volume A = ENNReal.ofReal (3 * (n : ℝ) ^ 2) * volume (Metric.ball (0 : E2) 1) := by
      rw [measure_sdiff (Metric.ball_subset_ball (by linarith))
          Metric.isOpen_ball.nullMeasurableSet measure_ball_lt_top.ne,
        Measure.addHaar_ball_of_pos volume 0 (by positivity : (0 : ℝ) < 2 * n),
        Measure.addHaar_ball_of_pos volume 0 hn_pos, finrank_euclideanSpace_fin,
        ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 2; ring
    have h_prior θ (hθ : θ ∈ A) : (20 * (n : ℝ) ^ 2 * √(n : ℝ))⁻¹ ≤ threeStatePrior θ := by
      have hge : (n : ℝ) ≤ ‖θ‖ :=
        not_lt.mp fun h ↦ hθ.2 (Metric.mem_ball.mpr (by simpa [dist_zero_right] using h))
      have hlt : ‖θ‖ < 2 * (n : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hθ.1
      rw [threeStatePrior_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by linarith)) h]
      have h4k : 1 + ‖θ‖ ^ 2 ≤ 5 * (n : ℝ) ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hlt.le 2, hn4r]
      have hsq : 1 + √(1 + ‖θ‖) ≤ 4 * √(n : ℝ) := by
        have h1 : √(1 + ‖θ‖) ≤ 3 * √(n : ℝ) := Real.sqrt_le_iff.mpr
          ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hn_pos.le]; linarith⟩
        linarith [Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ n)]
      rw [show 20 * (n : ℝ) ^ 2 * √(n : ℝ) = (5 * (n : ℝ) ^ 2) * (4 * √(n : ℝ)) by ring, mul_inv]
      exact mul_le_mul (inv_anti₀ (by positivity) h4k) (inv_anti₀ (by positivity) hsq)
        (by positivity) (by positivity)
    have h_pt θ (hθ : θ ∈ A) :
        Real.exp (-1) * Real.exp (-(2 * β * (n : ℝ) * E_n)) * threeStatePrior θ ≤
          Real.exp (-(β * (n : ℝ) * D_f θ)) * threeStatePrior θ := by
      have hge : (n : ℝ) ≤ ‖θ‖ :=
        not_lt.mp fun h ↦ hθ.2 (Metric.mem_ball.mpr (by simpa [dist_zero_right] using h))
      have hmod_close y : |threeStatePModel θ y - 1 / 3| ≤ (1 / 4 : ℝ) * (n : ℝ)⁻¹ :=
        (cePModel_sub_abs_le θ y).trans (by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by linarith))]
          have hpow := (le_self_pow₀ (by linarith : (1 : ℝ) ≤ n) (by norm_num : 4 ≠ 0)).trans
            (pow_le_pow_left₀ hn_pos.le hge 4)
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hn_pos (by linarith)) (by norm_num))
      have hsr_sq x : scoreRatio (threeStatePModel θ) x 0 ^ 2 ≤ 36 / (n : ℝ) ^ 2 :=
        (ce_scoreRatio_sq_le (by norm_num) (fun y ↦ (cePModel_bounds θ y).1)
          hmod_close x).trans_eq (by ring)
      have hu x : ceEmpFreq n ω x * (scoreRatio (threeStatePModel θ) x 0 -
          scoreRatio (ceEmpFreq n ω) x 0) ^ 2 ≤ 2 * ceEmpFreq n ω x * (36 / (n : ℝ) ^ 2) +
          2 * (ceEmpFreq n ω x * scoreRatio (ceEmpFreq n ω) x 0 ^ 2) := by
        nlinarith [mul_nonneg (hf_pos.nonneg x)
            (sq_nonneg (scoreRatio (threeStatePModel θ) x 0 + scoreRatio (ceEmpFreq n ω) x 0)),
          mul_le_mul_of_nonneg_right (hsr_sq x) (hf_pos.nonneg x)]
      have hDf_le : D_f θ ≤ 72 / (n : ℝ) ^ 2 + 2 * E_n := by
        simp only [D_f, E_n, discreteFisherDiv_apply, ce_tsum_x3, Fin.sum_univ_one,
          ce_p_scoreRatio, zero_sub, neg_sq]
        have h72s : 2 * ceEmpFreq n ω pt0 * (36 / (n : ℝ) ^ 2) + 2 * ceEmpFreq n ω pt1 *
            (36 / (n : ℝ) ^ 2) + 2 * ceEmpFreq n ω pt2 * (36 / (n : ℝ) ^ 2) = 72 / (n : ℝ) ^ 2 := by
          linear_combination (72 / (n : ℝ) ^ 2) * hsum1
        linarith [hu pt0, hu pt1, hu pt2]
      exact mul_le_mul_of_nonneg_right ((Real.exp_add _ _).symm ▸ Real.exp_le_exp.mpr
        (by rw [← neg_add]; exact neg_le_neg (((mul_le_mul_of_nonneg_left hDf_le
          (by dsimp only [β]; positivity)).trans_eq (by field_simp [hn_pos.ne'])).trans
          (add_le_add h72 le_rfl)))) (cePrior_nonneg θ)
    have hann_ge : (3 * ceC0 / 40) / √(n : ℝ) ≤ ∫ θ in A, threeStatePrior θ ∂volume := by
      have hm := setIntegral_mono_on (integrableOn_const (hs := by
        rw [hA_vol]; exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne))
        cePrior_integrable.integrableOn
        (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet) h_prior
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hA_vol, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)] at hm
      refine le_trans ?_ hm
      have hvol_pos : 0 < (volume (Metric.ball (0 : E2) 1)).toReal := hc₀_pos
      rw [show ceC0 = (volume (Metric.ball (0 : E2) 1)).toReal from rfl,
        show (3 * (n : ℝ) ^ 2 * (volume (Metric.ball (0 : E2) 1)).toReal) *
          (20 * (n : ℝ) ^ 2 * √(n : ℝ))⁻¹ =
          (3 * (volume (Metric.ball (0 : E2) 1)).toReal / 20) / √(n : ℝ) by
          field_simp [hn_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith [hvol_pos]) (Real.sqrt_nonneg _)
    refine (((mul_le_mul_of_nonneg_left hann_ge (by positivity)).trans_eq
      (integral_const_mul _ _).symm).trans (setIntegral_mono_on
        (cePrior_integrable.integrableOn.const_mul _) h_int_exp.integrableOn
        (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet) h_pt)).trans
      (setIntegral_le_integral h_int_exp
        (ae_of_all _ fun θ ↦ mul_nonneg (Real.exp_nonneg _) (cePrior_nonneg θ)))
  have h_exp3 : Real.exp (3 * β * (n : ℝ) * E_n) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have h1 : (n : ℝ) * E_n ≤ 512 * Real.log (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hE_n_le hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
    rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
    have := Real.log_natCast_nonneg n; dsimp only [β] at h1 ⊢; linarith
  have hCnum_nn : 0 ≤ C_num :=
    div_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _) (by positivity)
  rw [show dfdBayesPosterior (volume.withDensity fun θ ↦ ENNReal.ofReal (threeStatePrior θ))
      threeStatePModel (fun k ↦ ω k) n β =
      gibbsPosterior (volume.withDensity fun θ ↦ ENNReal.ofReal (threeStatePrior θ))
        (fun θ ↦ β * (n : ℝ) * D_f θ) from by
    let Cfn := ∑' x : X3, ceEmpFreq n ω x * ∑ i : Fin 1, scoreRatio (ceEmpFreq n ω) x i ^ 2
    rw [← dfdBayesPosterior_add_const _ threeStatePModel (fun k ↦ ω k) n β Cfn]
    congr 1; ext θ; rw [ce_empiricalDFDLoss_eq n ω hf_pos θ]; dsimp only [D_f, Cfn]; ring,
    ce_gibbs_ball_real_eq (fun _ ↦ discreteFisherDiv_nonneg hf_pos.nonneg)
      hD_f_meas (n := n) (by norm_num : (0 : ℝ) ≤ β)]
  refine (div_le_div₀ (mul_nonneg (Real.exp_nonneg _) (div_nonneg hCnum_nn hn_pos.le)) hNum_le
    (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
      (div_pos (by linarith) (Real.sqrt_pos.mpr hn_pos))) hDen_ge).trans ?_
  calc (Real.exp (β * (n : ℝ) * E_n) * (C_num / (n : ℝ))) /
        (Real.exp (-1) * Real.exp (-(2 * β * (n : ℝ) * E_n)) * ((3 * ceC0 / 40) / √(n : ℝ)))
      = (C_num * C_den) * (Real.exp (3 * β * (n : ℝ) * E_n) * (√(n : ℝ) * (n : ℝ)⁻¹)) := by
        dsimp only [C_den]
        rw [Real.exp_neg, show Real.exp (3 * β * (n : ℝ) * E_n) =
          Real.exp (β * (n : ℝ) * E_n) / Real.exp (-(2 * β * (n : ℝ) * E_n)) from by
          rw [Real.exp_neg, div_inv_eq_mul, ← Real.exp_add]; congr 1; ring]
        field_simp [hc₀_pos.ne', hn_pos.ne', (Real.exp_pos 1).ne',
          (Real.exp_pos (-(2 * β * (n : ℝ) * E_n))).ne']
    _ ≤ ceConst * (n : ℝ) ^ (-(3 / 10 : ℝ)) := by
        rw [show (n : ℝ) ^ (-(3 / 10 : ℝ)) = (n : ℝ) ^ (1 / 5 : ℝ) * (√(n : ℝ) * (n : ℝ)⁻¹) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos,
            ← Real.rpow_add hn_pos]; congr 1; norm_num]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_exp3 (by positivity))
          (mul_nonneg hCnum_nn (by positivity))

private lemma cePrior_integral_pos : 0 < ∫ θ : E2, threeStatePrior θ ∂volume := by
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ cePrior_nonneg) cePrior_integrable]
  have hsub : Metric.ball (0 : E2) 1 ⊆ Function.support threeStatePrior := fun θ hθ ↦ by
    have h1 : ‖θ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hθ
    simp only [Function.mem_support, threeStatePrior_apply, h1, true_or, ↓reduceIte]
    exact mul_ne_zero (inv_ne_zero (by positivity)) (inv_ne_zero (by positivity))
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one) (measure_mono hsub)

/-- Normalized probability prior density obtained by dividing `threeStatePrior` by its total
integral over `ℝ²`. -/
noncomputable def threeStateProbPrior (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ ϑ : EuclideanSpace ℝ (Fin 2), threeStatePrior ϑ ∂volume)⁻¹ * threeStatePrior θ

/-- Unfolding equation for `threeStateProbPrior`. -/
theorem threeStateProbPrior_def :
    threeStateProbPrior = fun θ : EuclideanSpace ℝ (Fin 2) ↦
      (∫ ϑ : EuclideanSpace ℝ (Fin 2), threeStatePrior ϑ ∂volume)⁻¹ * threeStatePrior θ := by rfl

/-- Pointwise evaluation of `threeStateProbPrior`. -/
@[simp] theorem threeStateProbPrior_apply (θ : EuclideanSpace ℝ (Fin 2)) :
    threeStateProbPrior θ =
      (∫ ϑ : EuclideanSpace ℝ (Fin 2), threeStatePrior ϑ ∂volume)⁻¹ * threeStatePrior θ := by rfl

/-- `threeStateProbPrior` integrates to `1` over `ℝ²`. -/
theorem threeStateProbPrior_integral_eq_one :
    ∫ θ : EuclideanSpace ℝ (Fin 2), threeStateProbPrior θ ∂volume = 1 := by
  rw [threeStateProbPrior_def, integral_const_mul, inv_mul_cancel₀ cePrior_integral_pos.ne']

/-- **Discrete 3-state counterexample to unguarded `thm:bvm` (`## Formalization Notes`
Item 2)**: `threeStatePModel` on `X (fun _ : Fin 1 ↦ Fin 3)` with
`Θ = Metric.ball 0 1 ∪ {θ | 2 < ‖θ‖}`, `U = Metric.ball 0 1`, uniform `p ≡ 1/3`, `β = 1/10000`,
and heavy-tailed prior `threeStatePrior` satisfies Standing Assumption 2 (with `iIndepFun`),
`HasDerivativeAssumption`, measurability, prior positivity and integrability
(`0 < ∫ threeStatePrior`), strictly unique global population minimizer `0` on `Θ`,
`U`-separation, nonsingular `H_*`, and a strictly unique global minimizer `θ_n ∈ U` converging
a.s. to `0`, yet without outside-`U` separation the DFD-Bayes posterior mass on
`Metric.ball 0 (1 / 2)` converges almost surely to `0` (hence not `1`). -/
theorem thm_bvm_counterexample :
    let S : Fin 1 → Type := fun _ ↦ Fin 3
    let p : X S → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball 0 1 ∪ {θ : EuclideanSpace ℝ (Fin 2) | 2 < ‖θ‖}
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let P : Measure (ℕ → X S) := Measure.infinitePi (fun _ : ℕ ↦ posProbMeasure p)
    let Xsamp : ℕ → (ℕ → X S) → X S := fun k ω ↦ ω k
    let β : ℝ := (1 / 10000 : ℝ)
    let HStar : Matrix (Fin 2) (Fin 2) ℝ :=
      β • euclideanHessian (fun θ ↦ discreteFisherDiv (threeStatePModel θ) p) 0
    MeasurableSet Θ ∧ U ⊆ Θ ∧ Bornology.IsBounded U ∧ Convex ℝ U ∧ IsOpen U ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ U ∧
    HasStandingAssumptions p threeStatePModel Θ P Xsamp ∧
    iIndepFun Xsamp P ∧
    HasDerivativeAssumption p threeStatePModel U ∧
    (∀ x : X S, AEStronglyMeasurable (fun θ ↦ threeStatePModel θ x) (volume.restrict Θ)) ∧
    (∀ θ, 0 ≤ threeStatePrior θ) ∧ (∀ θ ∉ Θ, threeStatePrior θ = 0) ∧
    Integrable threeStatePrior volume ∧ 0 < ∫ θ, threeStatePrior θ ∂volume ∧
    ContinuousAt threeStatePrior 0 ∧ 0 < threeStatePrior 0 ∧
    (discreteFisherDiv (threeStatePModel 0) p = 0 ∧
      ∀ θ ∈ Θ, θ ≠ 0 → discreteFisherDiv (threeStatePModel 0) p <
        discreteFisherDiv (threeStatePModel θ) p) ∧
    (∃ θ_n : ℕ → (ℕ → X S) → EuclideanSpace ℝ (Fin 2),
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, θ_n n ω ∈ U ∧
        (∀ θ ∈ Θ, empiricalDFDLoss (threeStatePModel (θ_n n ω)) (fun k ↦ Xsamp k ω) n ≤
          empiricalDFDLoss (threeStatePModel θ) (fun k ↦ Xsamp k ω) n) ∧
        (∀ θ ∈ Θ, empiricalDFDLoss (threeStatePModel θ) (fun k ↦ Xsamp k ω) n =
          empiricalDFDLoss (threeStatePModel (θ_n n ω)) (fun k ↦ Xsamp k ω) n →
          θ = θ_n n ω)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_n n ω) atTop (𝓝 0))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ θ ∈ U, ε ≤ ‖θ - 0‖ →
      discreteFisherDiv (threeStatePModel 0) p + δ ≤ discreteFisherDiv (threeStatePModel θ) p) ∧
    0 < β ∧ IsUnit HStar.det ∧
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (dfdBayesPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (threeStatePrior θ)))
        threeStatePModel (fun k ↦ Xsamp k ω) n β).real (Metric.ball 0 (1 / 2)))
      atTop (𝓝 0)) := by
  intro S p Θ U P Xsamp β HStar
  have : IsProbabilityMeasure (posProbMeasure p) :=
    isProbabilityMeasure_posProbMeasure ce_p_posDist
  have : IsProbabilityMeasure P := inferInstance
  have hInd : iIndepFun Xsamp P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ posProbMeasure p)
      (X := fun (_ : ℕ) (x : X S) ↦ x) fun _ ↦ measurable_id
  have hStand : HasStandingAssumptions p threeStatePModel Θ P Xsamp :=
    (hasStandingAssumptions_iff _ _ _ _ _).mpr
      ⟨ce_p_posDist, ce_inL2 _ _, fun θ _ ↦ ⟨cePModel_isPosProbDist θ, ce_inL2 _ _⟩,
        fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ posProbMeasure p) k).hasLaw,
        hInd⟩
  have hlog_tend : Tendsto (fun n : ℕ ↦ 8 * Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Real.rpow_one, mul_div_assoc] using ((isLittleO_log_rpow_atTop
      one_pos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 8
  have h_emp_ev : ∀ᵐ ω ∂ceP, ∀ᶠ n in atTop,
      (∀ x : X3, |ceEmpFreq n ω x - 1 / 3| < ceEps n) ∧
      (8 * Real.log (n : ℝ) / (n : ℝ) ≤ (1 / 20 : ℝ) ^ 2) ∧ 4 ≤ n :=
    ce_empFreq_ae.mono fun ω hω ↦ (eventually_all.mpr hω).and
      ((hlog_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < (1 / 20 : ℝ) ^ 2))).and
        (eventually_ge_atTop 4))
  have hp0_eq : discreteFisherDiv (threeStatePModel 0) p = 0 :=
    (discreteFisherDiv_eq_zero_iff (cePModel_isPosProbDist 0) ce_p_posDist
      (ce_inL2 _ _) (ce_inL2 _ _)).mpr (funext fun x ↦ by
        rcases x3_cases x with rfl | rfl | rfl <;>
          simp [threeStatePModel_apply, pt0, pt1, pt2])
  have huniq_global : discreteFisherDiv (threeStatePModel 0) p = 0 ∧
      ∀ θ ∈ Θ, θ ≠ 0 → discreteFisherDiv (threeStatePModel 0) p <
        discreteFisherDiv (threeStatePModel θ) p := by
    refine ⟨hp0_eq, fun θ _ hne ↦ hp0_eq.symm ▸ ?_⟩
    refine lt_of_le_of_ne (discreteFisherDiv_nonneg ce_p_posDist.nonneg) fun h0 ↦ hne ?_
    have hpeq : threeStatePModel θ = p :=
      (discreteFisherDiv_eq_zero_iff (cePModel_isPosProbDist θ) ce_p_posDist
        (ce_inL2 _ _) (ce_inL2 _ _)).mp h0.symm
    have hpt0 := congr_fun hpeq pt0
    have hpt1 := congr_fun hpeq pt1
    by_cases hlt : ‖θ‖ < 1
    · ext i; fin_cases i
      · simp only [threeStatePModel_apply, hlt, ↓reduceIte, pt0, p] at hpt0; simp; linarith
      · simp only [threeStatePModel_apply, hlt, ↓reduceIte, pt1, p,
          show (1 : Fin 3) ≠ 0 by decide] at hpt1; simp; linarith
    · exfalso
      have ha_pos : (0 : ℝ) < (1 / 10 : ℝ) / (1 + ‖θ‖ ^ 4) := by positivity
      simp only [threeStatePModel_apply, hlt, ↓reduceIte, pt0, p] at hpt0
      linarith
  refine ⟨(Metric.isOpen_ball.union (isOpen_lt continuous_const continuous_norm)).measurableSet,
    Set.subset_union_left, Metric.isBounded_ball, convex_ball 0 1, Metric.isOpen_ball,
    Metric.mem_ball_self zero_lt_one, hStand, hInd, ce_hasDerivative,
    fun x ↦ (cePModel_measurable x).aestronglyMeasurable, cePrior_nonneg, fun θ hθ ↦ by
      have hnot : ¬ (‖θ‖ < 1 ∨ 2 < ‖θ‖) := fun h ↦ hθ (h.elim
        (fun h1 ↦ Or.inl (Metric.mem_ball.mpr (by simpa [dist_zero_right] using h1))) Or.inr)
      simp [threeStatePrior_apply, hnot],
    cePrior_integrable, cePrior_integral_pos, cePrior_base_continuous.continuousAt.congr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : E2) zero_lt_one) fun θ hθ ↦ by
        simp [threeStatePrior_apply, show ‖θ‖ < 1 by simpa [dist_zero_right] using hθ]),
    by simp [threeStatePrior_apply], huniq_global, ⟨ceThetaN,
      h_emp_ev.mono fun _ hω ↦ hω.mono fun _ ⟨hbd, hsmall, _⟩ ↦
        let ⟨h1, h2, h3⟩ := ce_min_at hbd hsmall; ⟨h1, fun θ _ ↦ h2 θ, fun θ _ ↦ h3 θ⟩,
      h_emp_ev.mono fun ω hω ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
        (g := fun n : ℕ ↦ √(200 * (8 * Real.log (n : ℝ) / (n : ℝ))))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hω.mono fun n ⟨hbd, _, _⟩ ↦ by
          rw [sub_zero, ← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [ceThetaN, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have hlog_nn := Real.log_natCast_nonneg n
          have hpt x : (ceEmpFreq n ω x - 1 / 3) ^ 2 ≤ 8 * Real.log (n : ℝ) / (n : ℝ) :=
            (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _)
              (hbd x).le 2).trans_eq (Real.sq_sqrt (by positivity)))
          nlinarith [hpt pt0, hpt pt1])
        (by simpa only [Real.sqrt_zero, mul_zero] using (hlog_tend.const_mul 200).sqrt))⟩,
    fun ε hε ↦ ⟨ε ^ 2 / 100, by positivity, fun θ hθU hdist ↦ by
      rw [hp0_eq, zero_add]; rw [sub_zero] at hdist
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hε.le hdist 2) (by norm_num)).trans
        (ce_dfd_ball_ge (by simpa [dist_zero_right] using Metric.mem_ball.mp hθU))⟩,
    by norm_num, ce_hessian_det_unit, h_emp_ev.mono fun _ hω ↦
      squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (hω.mono fun _ ⟨hbd, hsmall, hn4⟩ ↦ ce_ball_real_le hbd hsmall hn4) <| by
          simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop
            (by norm_num : (0 : ℝ) < 3 / 10)).comp tendsto_natCast_atTop_atTop).const_mul ceConst⟩

/-- Normalized probability-prior version of `thm_bvm_counterexample` (`## Formalization Notes`
Item 2): replacing `threeStatePrior` by its normalized probability density `threeStateProbPrior`
(`∫ threeStateProbPrior = 1`) induces the identical DFD-Bayes posterior, whose mass on
`Metric.ball 0 (1 / 2)` still converges almost surely to `0`. -/
theorem thm_bvm_counterexample_probPrior :
    let S : Fin 1 → Type := fun _ ↦ Fin 3
    let p : X S → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball 0 1 ∪ {θ : EuclideanSpace ℝ (Fin 2) | 2 < ‖θ‖}
    let P : Measure (ℕ → X S) := Measure.infinitePi (fun _ : ℕ ↦ posProbMeasure p)
    let Xsamp : ℕ → (ℕ → X S) → X S := fun k ω ↦ ω k
    let β : ℝ := (1 / 10000 : ℝ)
    (∀ θ, 0 ≤ threeStateProbPrior θ) ∧ (∀ θ ∉ Θ, threeStateProbPrior θ = 0) ∧
    Integrable threeStateProbPrior volume ∧
    ∫ θ, threeStateProbPrior θ ∂volume = 1 ∧
    ContinuousAt threeStateProbPrior 0 ∧ 0 < threeStateProbPrior 0 ∧
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (dfdBayesPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (threeStateProbPrior θ)))
        threeStatePModel (fun k ↦ Xsamp k ω) n β).real (Metric.ball 0 (1 / 2)))
      atTop (𝓝 0)) := by
  intro S p Θ P Xsamp β
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hnn, hsupp, hint, hIpos, hcont, hpos0, _, _, _, _, _,
      hmass⟩ := thm_bvm_counterexample
  have hc_pos : 0 < (∫ ϑ : E2, threeStatePrior ϑ ∂volume)⁻¹ := inv_pos.mpr hIpos
  refine ⟨fun θ ↦ mul_nonneg hc_pos.le (hnn θ),
    fun θ hθ ↦ by rw [threeStateProbPrior_apply, hsupp θ hθ, mul_zero],
    hint.const_mul _, threeStateProbPrior_integral_eq_one,
    (continuousAt_const.mul hcont), mul_pos hc_pos hpos0,
    hmass.mono fun ω hω ↦ hω.congr fun n ↦ ?_⟩
  rw [show (fun θ ↦ ENNReal.ofReal (threeStateProbPrior θ)) =
      fun θ ↦ ENNReal.ofReal ((∫ ϑ : E2, threeStatePrior ϑ ∂volume)⁻¹ * threeStatePrior θ)
      from rfl, dfdBayesPosterior_withDensity_const_mul _ _ hc_pos]

end Counterexample

end Papers.arxiv_2206_08420
