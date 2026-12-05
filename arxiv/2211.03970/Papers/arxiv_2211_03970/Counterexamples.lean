module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Nguyen, Hai Pham, Sashank J. Reddi,
   Barnabás Póczos, "On the Algorithmic Stability and Generalization of Adaptive Optimization
   Methods", arXiv:2211.03970 (v1), https://arxiv.org/abs/2211.03970. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2211_03970.StepRecurrence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Genuine-Carrier Counterexamples for Compiled-Source Discrepancies

Concrete one-dimensional (`d = 1`) trajectory and algebraic counterexamples on the canonical
`EuclideanSpace ℝ (Fin 1)`, `aomTraj`, `adamwTraj`, and `aomIndexMeasure` carriers from `Defs.lean`
documenting the compiled-source statement discrepancies in `arXiv:2211.03970v1` (*On the
Algorithmic Stability and Generalization of Adaptive Optimization Methods*, Nguyen, Pham, Reddi,
and Póczos), proved under standard Lean axioms while verifying all standing assumptions of each
statement.

## Main declarations

- `counterexample_upperBoundedLoss_stability_decomp`: violation of the Section 4 loss-stability
  decomposition under the one-sided upper bound `IsUpperBoundedLoss` (`f(x, z) ≤ M`) when
  two-sided boundedness `|f(x, z)| ≤ M` is omitted.
- `counterexample_vecInvSqrtEps_sq_denom`: violation of the printed `(\lambda_1 + \epsilon)^2`
  denominator factor on `vecInvSqrtEps` along a genuine `aomTraj` trajectory.
- `counterexample_joint_state_norm_zeroParamDist`: violation of the Appendix F unrolled joint-norm
  bound on `H_T = \sqrt{\Delta_T^2 + \Sigma_T^2}` when conditioning only on parameter coincidence
  `zeroParamDistEvent` (`\delta_{t_0} = 0`) at `t₀ = 2, T = 3`.
- `counterexample_adagrad_cor3_printed_main`: trajectory violation of the main-text Adagrad-decay
  bound where `B` omits `\mu` and the second denominator exponent is `A^2 / (A + 1)`.
- `counterexample_cor3_appx_exponent_subst`: algebraic violation of the Appendix H `A^2 / (A + 1)`
  substitution step against `\inf_{x > 0} \frac{1}{n}(2 M x + B (T / x)^A)`.
- `counterexample_adamw_weight_decay_range`: simultaneous failure of the one-step AdamW parameter
  recurrence and of iteration-independent stability on a genuine `adamwTraj` instance satisfying
  all printed Frobenius-contraction conditions with `1 - \eta \lambda < 0 < 1 - \eta(\lambda - U)`.

## Source correspondence

Read against `main.tex` (`arXiv:2211.03970v1`):
- Section 4 Assumption (2) (`main.tex` line 524) & Lemma 2 (`\label{lem:stability}`,
  `main.tex` lines 538–543): `counterexample_upperBoundedLoss_stability_decomp`.
- Supportive Lemma 4 (`\label{lemma4}`, `main.tex` lines 2337–2341):
  `counterexample_vecInvSqrtEps_sq_denom`.
- Appendix F (`\label{appx:proof_theorem4}`, `main.tex` lines 2253–2277):
  `counterexample_joint_state_norm_zeroParamDist`.
- Section 4 Corollary 3 (`\label{corollary2}`, `main.tex` lines 882–896) & Appendix H
  (`\label{appx:proof_corollary2}`, `main.tex` lines 2324–2331):
  `counterexample_adagrad_cor3_printed_main`, `counterexample_cor3_appx_exponent_subst`.
- Section 5 Theorem 5 (`\label{theorem5}`, `main.tex` lines 942–948) & Frobenius contraction
  analysis (`main.tex` lines 1015–1045): `counterexample_adamw_weight_decay_range`.

## Formalization Notes

Documents five compiled-source statement discrepancies in `arXiv:2211.03970v1` whose repaired
versions are established in `ConditionalEvents.lean`, `StabilityBounds.lean`, and
`WeightDecay.lean`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2211_03970

open MeasureTheory ProbabilityTheory Finset Set BigOperators
open scoped ENNReal

/-! ### Shared one-dimensional calculus and `aomIndexMeasure 2` helpers -/

private def toVec1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ r)

@[simp]
private lemma toVec1_ofLp (r : ℝ) (j : Fin 1) : (toVec1 r).ofLp j = r := rfl

private lemma toVec1_zero : toVec1 0 = 0 := by ext j; rfl

private lemma sqrt_eq_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a = b ^ 2) : Real.sqrt a = b := by
  rw [h, Real.sqrt_sq hb]

private lemma norm_fin1_eq_abs (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u.ofLp 0| := by
  refine (sq_eq_sq₀ (norm_nonneg u) (abs_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]

private lemma norm_toVec1 (r : ℝ) : ‖toVec1 r‖ = |r| := by
  rw [norm_fin1_eq_abs, toVec1_ofLp]

private lemma aomStep_toVec1 {Z : Type*} (ηt βt ε : ℝ)
    (f : EuclideanSpace ℝ (Fin 1) → Z → ℝ) (z : Z) {x v g : ℝ}
    (hg : gradient (fun y ↦ f y z) (toVec1 x) = toVec1 g) :
    aomStep ηt βt ε f z (toVec1 x, toVec1 v) =
      (toVec1 (x - ηt * (g / Real.sqrt (βt * v + (1 - βt) * g ^ 2 + ε))),
       toVec1 (βt * v + (1 - βt) * g ^ 2)) := by
  ext j <;> simp [aomStep_def, hg]

private lemma adamwStep_toVec1 {Z : Type*} (ηt βt lam ε : ℝ)
    (f : EuclideanSpace ℝ (Fin 1) → Z → ℝ) (z : Z) {x v g : ℝ}
    (hg : gradient (fun y ↦ f y z) (toVec1 x) = toVec1 g) :
    adamwStep ηt βt lam ε f z (toVec1 x, toVec1 v) =
      (toVec1 ((1 - ηt * lam) * x - ηt * (g / Real.sqrt (βt * v + (1 - βt) * g ^ 2 + ε))),
       toVec1 (βt * v + (1 - βt) * g ^ 2)) := by
  ext j <;> simp [adamwStep_def, hg]

private lemma hasGradientAt_comp_ofLp_zero {g : ℝ → ℝ} {d : ℝ}
    (x : EuclideanSpace ℝ (Fin 1)) (hg : HasDerivAt g d (x.ofLp 0)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y.ofLp 0)) (toVec1 d) x := by
  let coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0
  have hfderiv : HasFDerivAt (g ∘ coord0) (d • coord0) x :=
    hg.comp_hasFDerivAt x coord0.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (toVec1 d) = d • coord0 := by
    ext v; simp [coord0, toVec1, PiLp.inner_apply, mul_comm]
  rw [hlin]
  exact hfderiv

private lemma gradient_comp_ofLp_zero {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u)
    (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y.ofLp 0)) x = toVec1 (g' (x.ofLp 0)) :=
  (hasGradientAt_comp_ofLp_zero x (hg (x.ofLp 0))).gradient

private lemma abs_sub_le_of_hasDerivAt_le {g g' : ℝ → ℝ} {C : ℝ}
    (hg : ∀ u, HasDerivAt g (g' u) u) (hb : ∀ u, |g' u| ≤ C) (u v : ℝ) :
    |g u - g v| ≤ C * |u - v| := by
  wlog huv : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]; exact this v u (le_of_not_ge huv)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := v) (b := u)
    (fun x _ ↦ (hg x).hasDerivWithinAt) (fun x _ ↦ (Real.norm_eq_abs _).trans_le (hb x))
    u ⟨huv, le_rfl⟩
  rw [Real.norm_eq_abs] at h
  rwa [abs_of_nonneg (sub_nonneg.mpr huv)]

private lemma isSmoothLipschitzLoss_of_second_deriv {Z : Type*} {g g' g'' : Z → ℝ → ℝ} {μ L : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hg : ∀ z u, HasDerivAt (g z) (g' z u) u)
    (hg' : ∀ z u, HasDerivAt (g' z) (g'' z u) u)
    (hb1 : ∀ z u, |g' z u| ≤ μ) (hb2 : ∀ z u, |g'' z u| ≤ L) :
    IsSmoothLipschitzLoss (fun (x : EuclideanSpace ℝ (Fin 1)) (z : Z) ↦ g z (x.ofLp 0)) μ L := by
  rw [isSmoothLipschitzLoss_iff]
  refine ⟨hμ, hL, fun z x ↦ (hasGradientAt_comp_ofLp_zero x (hg z (x.ofLp 0))).differentiableAt,
    fun z x y ↦ ?_, fun z x y ↦ ?_⟩
  · simpa [norm_fin1_eq_abs, PiLp.sub_apply] using
      abs_sub_le_of_hasDerivAt_le (hg z) (hb1 z) (x.ofLp 0) (y.ofLp 0)
  · rw [gradient_comp_ofLp_zero (hg z) x, gradient_comp_ofLp_zero (hg z) y]
    simpa [norm_fin1_eq_abs, PiLp.sub_apply] using
      abs_sub_le_of_hasDerivAt_le (hg' z) (hb2 z) (x.ofLp 0) (y.ofLp 0)

private noncomputable def scaledSinLoss (A κ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) : ℝ :=
  if b then A * Real.sin (κ * x.ofLp 0) else 0

private lemma hasDerivAt_scaledSin (A κ : ℝ) (b : Bool) (u : ℝ) :
    HasDerivAt (fun r ↦ if b then A * Real.sin (κ * r) else 0)
      (if b then A * κ * Real.cos (κ * u) else 0) u := by
  cases b
  · simpa using hasDerivAt_const u (0 : ℝ)
  · simp only [↓reduceIte]
    have h1 : HasDerivAt (fun r ↦ κ * r) κ u := by simpa using (hasDerivAt_id u).const_mul κ
    exact (h1.sin.const_mul A).congr_deriv (by ring)

private lemma gradient_scaledSinLoss (A κ : ℝ) (b : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y ↦ scaledSinLoss A κ y b) x =
      toVec1 (if b then A * κ * Real.cos (κ * x.ofLp 0) else 0) :=
  gradient_comp_ofLp_zero (hasDerivAt_scaledSin A κ b) x

private lemma isSmoothLipschitzLoss_scaledSinLoss {A κ μ L : ℝ} (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (hμ : A * κ ≤ μ) (hL : A * κ ^ 2 ≤ L) :
    IsSmoothLipschitzLoss (scaledSinLoss A κ) μ L := by
  have hμ0 : 0 ≤ μ := (mul_nonneg hA hκ).trans hμ
  have hL0 : 0 ≤ L := (mul_nonneg hA (sq_nonneg κ)).trans hL
  refine isSmoothLipschitzLoss_of_second_deriv hμ0 hL0 (hasDerivAt_scaledSin A κ)
    (g'' := fun b u ↦ if b then -(A * κ ^ 2) * Real.sin (κ * u) else 0)
    (fun b u ↦ ?_) (fun b u ↦ ?_) (fun b u ↦ ?_)
  · cases b
    · simpa using hasDerivAt_const u (0 : ℝ)
    · simp only [↓reduceIte]
      have h1 : HasDerivAt (fun r ↦ κ * r) κ u := by simpa using (hasDerivAt_id u).const_mul κ
      exact (h1.cos.const_mul (A * κ)).congr_deriv (by ring)
  · cases b
    · simpa using hμ0
    · simp only [↓reduceIte, abs_mul, abs_of_nonneg hA, abs_of_nonneg hκ]
      exact ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg hA hκ)).trans_eq
        (mul_one _)).trans hμ
  · cases b
    · simpa using hL0
    · simp only [↓reduceIte, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hA (sq_nonneg κ))]
      exact ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq
        (mul_one _)).trans hL

private lemma isBoundedLoss_scaledSinLoss {A κ M : ℝ} (hA : 0 ≤ A) (hM : 0 < M) (hAM : A ≤ M) :
    IsBoundedLoss (scaledSinLoss A κ) M := by
  rw [isBoundedLoss_iff]
  refine ⟨hM, fun x b ↦ ?_⟩
  cases b
  · simp [scaledSinLoss, hM.le]
  · simp only [scaledSinLoss, ↓reduceIte, abs_mul, abs_of_nonneg hA]
    exact ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hA).trans_eq (mul_one _)).trans hAM

private lemma hasSecondMomentBounds_zero_init {Z : Type*} {n : ℕ} (η β : ℕ → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin 1) → Z → ℝ} {μ L lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (hβ : ∀ t, 0 < β t ∧ β t < 1) (S S' : Fin n → Z)
    (hlam2 : μ ^ 2 = lam2) :
    HasSecondMomentBounds (aomTraj η β ε f (x₀, 0) S) (aomTraj η β ε f (x₀, 0) S') 0 lam2 := by
  rw [← hlam2]
  simpa [max_eq_right (sq_nonneg μ)] using
    hasSecondMomentBounds_aomTraj_zero (B := 0) (init := (x₀, 0)) η β ε hf le_rfl
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun t _ ↦ ⟨(hβ t).1.le, (hβ t).2.le⟩) S S'

private lemma all_false_fin2 (j : Fin 2) : (![false, false] : Fin 2 → Bool) j = false := by
  fin_cases j <;> rfl

private lemma differAtOne_bool_pair (b0 b0' b1 : Bool) :
    DifferAtOne (![b0, b1] : Fin 2 → Bool) ![b0', b1] 0 := by
  rw [differAtOne_iff]; intro j hj; fin_cases j
  · exact absurd rfl hj
  · rfl

private lemma aomTraj_scaledSinLoss_all_false (η β : ℕ → ℝ) (ε A κ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (ω : ℕ → Fin 2) :
    ∀ t : ℕ, aomTraj η β ε (scaledSinLoss A κ) (x₀, 0) ![false, false] ω t = (x₀, 0)
  | 0 => rfl
  | t + 1 => by
    rw [aomTraj_succ, aomTraj_scaledSinLoss_all_false η β ε A κ x₀ ω t, all_false_fin2,
      aomStep_def]
    have hg : gradient (fun y ↦ scaledSinLoss A κ y false) x₀ = 0 := by
      rw [gradient_scaledSinLoss]; simp [toVec1_zero]
    ext j <;> simp [hg]

private lemma integral_eval_zero_fin2 (G : Fin 2 → ℝ) :
    (∫ ω, G (ω 0) ∂aomIndexMeasure 2) = (1 / 2 : ℝ) * (G 0 + G 1) := by
  have h := integral_step_eq_sum_aomIndexMeasure (n := 2) two_pos (t := 0)
    (Φ := fun _ω j ↦ G j) (fun j ↦ dependsOnPrefix_const 0 (G j))
  rw [h, integral_const, probReal_univ, one_smul, Fin.sum_univ_two]
  push_cast; ring

private lemma integral_eval_zero_one_fin2 (G : Fin 2 → Fin 2 → ℝ) :
    (∫ ω, G (ω 0) (ω 1) ∂aomIndexMeasure 2) =
      (1 / 4 : ℝ) * (G 0 0 + G 0 1 + G 1 0 + G 1 1) := by
  have h1 := integral_step_eq_sum_aomIndexMeasure (n := 2) two_pos (t := 1)
    (Φ := fun ω j ↦ G (ω 0) j)
    (fun j ↦ (dependsOnPrefix_eval Nat.zero_lt_one).comp (fun i ↦ G i j))
  rw [h1]
  have h2 := integral_eval_zero_fin2 (fun i ↦ ((2 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 2, G i j)
  rw [h2, Fin.sum_univ_two, Fin.sum_univ_two]
  push_cast; ring

private lemma measureReal_prefixProj_singleton (T : ℕ) (u₀ : Fin T → Fin 2) :
    (aomIndexMeasure 2).real {ω | prefixProj T ω = u₀} = (1 / 2 : ℝ) ^ T := by
  have hpre : {ω : ℕ → Fin 2 | prefixProj T ω = u₀} =
      prefixProj T ⁻¹' ({u₀} : Set (Fin T → Fin 2)) := rfl
  have hmp := measurePreserving_prefixProj 2 T
  rw [hpre, ← map_measureReal_apply hmp.measurable MeasurableSet.of_discrete, hmp.map_eq]
  have hset : ({u₀} : Set (Fin T → Fin 2)) = Set.univ.pi (fun i ↦ {u₀ i}) := by
    ext v; simp [funext_iff]
  have hunif : ∀ j : Fin 2, uniformOn (Set.univ : Set (Fin 2)) {j} = (2 : ℝ≥0∞)⁻¹ := fun j ↦ by
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]; norm_num
  rw [measureReal_def, hset, Measure.pi_pi, Finset.prod_congr rfl fun i _ ↦ hunif (u₀ i),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  norm_num

/-! ### Counterexample 1: One-sided `IsUpperBoundedLoss` vs. Section 4 Lemma 2 -/

private noncomputable def ce1Sign (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def ce1Loss (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) : ℝ :=
  -Real.sqrt ((x.ofLp 0) ^ 2 + 1) + ce1Sign b * x.ofLp 0

private lemma hasDerivAt_ce1Scalar (b : Bool) (u : ℝ) :
    HasDerivAt (fun r ↦ -Real.sqrt (r ^ 2 + 1) + ce1Sign b * r)
      (-u / Real.sqrt (u ^ 2 + 1) + ce1Sign b) u := by
  have hpos : 0 < u ^ 2 + 1 := by positivity
  have hsp : Real.sqrt (u ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : HasDerivAt (fun r ↦ r ^ 2 + 1) (2 * u) u :=
    ((hasDerivAt_pow 2 u).add_const (1 : ℝ)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun r ↦ Real.sqrt (r ^ 2 + 1)) (u / Real.sqrt (u ^ 2 + 1)) u :=
    (hsq.sqrt hpos.ne').congr_deriv (by field_simp [hsp])
  have hlin : HasDerivAt (fun r ↦ ce1Sign b * r) (ce1Sign b) u := by
    simpa using (hasDerivAt_id u).const_mul (ce1Sign b)
  exact (hsqrt.neg.add hlin).congr_deriv (by ring)

private lemma isSmoothLipschitzLoss_ce1Loss : IsSmoothLipschitzLoss ce1Loss 2 1 := by
  refine isSmoothLipschitzLoss_of_second_deriv zero_le_two zero_le_one hasDerivAt_ce1Scalar
    (g'' := fun _b u ↦ -1 / (Real.sqrt (u ^ 2 + 1) * (u ^ 2 + 1)))
    (fun b u ↦ ?_) (fun b u ↦ ?_) (fun _b u ↦ ?_)
  · have hpos : 0 < u ^ 2 + 1 := by positivity
    have hsp : Real.sqrt (u ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : HasDerivAt (fun r ↦ r ^ 2 + 1) (2 * u) u :=
      ((hasDerivAt_pow 2 u).add_const (1 : ℝ)).congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun r ↦ Real.sqrt (r ^ 2 + 1)) (u / Real.sqrt (u ^ 2 + 1)) u :=
      (hsq.sqrt hpos.ne').congr_deriv (by field_simp [hsp])
    have hquot : HasDerivAt (fun r ↦ -r / Real.sqrt (r ^ 2 + 1))
        ((-1 * Real.sqrt (u ^ 2 + 1) - (-u) * (u / Real.sqrt (u ^ 2 + 1))) /
          Real.sqrt (u ^ 2 + 1) ^ 2) u :=
      ((hasDerivAt_id u).neg).div hsqrt hsp
    refine (hquot.add_const (ce1Sign b)).congr_deriv ?_
    rw [Real.sq_sqrt hpos.le]
    field_simp [hsp, hpos.ne']
    rw [Real.sq_sqrt hpos.le]
    ring
  · have hle : |u| ≤ Real.sqrt (u ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have h1 : |-u / Real.sqrt (u ^ 2 + 1)| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      exact (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr hle
    have h2 : |ce1Sign b| = 1 := by cases b <;> norm_num [ce1Sign]
    linarith [abs_add_le (-u / Real.sqrt (u ^ 2 + 1)) (ce1Sign b)]
  · have hs1 : 1 ≤ Real.sqrt (u ^ 2 + 1) :=
      (sqrt_eq_of_sq (a := 1) zero_le_one (by norm_num)).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u]))
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg u])

private lemma isUpperBoundedLoss_ce1Loss : IsUpperBoundedLoss ce1Loss 1 := by
  rw [isUpperBoundedLoss_iff]
  refine ⟨zero_lt_one, fun x b ↦ ?_⟩
  let u := x.ofLp 0
  have habs : |ce1Sign b * u| = |u| := by rw [abs_mul]; cases b <;> simp [ce1Sign]
  have hle : ce1Sign b * u ≤ Real.sqrt (u ^ 2 + 1) :=
    (le_abs_self _).trans ((by rw [habs, Real.sqrt_sq_eq_abs] : |ce1Sign b * u| = Real.sqrt (u ^ 2))
      ▸ Real.sqrt_le_sqrt (by linarith))
  change -Real.sqrt (u ^ 2 + 1) + ce1Sign b * u ≤ 1
  linarith

/-- Under the one-sided upper bound `IsUpperBoundedLoss f M` (`f(x, z) \le M`) alone, there exist a
smooth Lipschitz loss on `EuclideanSpace ℝ (Fin 1)` and neighboring two-point samples satisfying
all standing assumptions of the adaptive optimization model for which the expected absolute loss
gap strictly exceeds `2 M (t₀ / n) + \mu \cdot \mathrm{condParamDist}`. -/
theorem counterexample_upperBoundedLoss_stability_decomp :
    ∃ (n : ℕ) (η β : ℕ → ℝ) (ε μ L M lam1 lam2 : ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → Bool → ℝ)
      (init : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (S S' : Fin n → Bool) (iStar : Fin n) (t₀ T : ℕ) (z : Bool),
      0 < n ∧ (∀ t, 0 < η t) ∧ (∀ t, 0 < β t ∧ β t < 1) ∧ 0 < ε ∧ 0 < μ ∧ 0 < L ∧
      IsSmoothLipschitzLoss f μ L ∧
      IsUpperBoundedLoss f M ∧
      HasSecondMomentBounds (aomTraj η β ε f init S) (aomTraj η β ε f init S') lam1 lam2 ∧
      DifferAtOne S S' iStar ∧
      1 ≤ t₀ ∧ t₀ ≤ n ∧
      2 * M * ((t₀ : ℝ) / (n : ℝ)) +
          μ * condParamDist (aomTraj η β ε f init S) (aomTraj η β ε f init S') t₀ T <
        ∫ ω, |f (aomTraj η β ε f init S ω T).1 z - f (aomTraj η β ε f init S' ω T).1 z|
          ∂aomIndexMeasure n := by
  let η : ℕ → ℝ := fun _ ↦ 10
  let β : ℕ → ℝ := fun _ ↦ 1 / 5
  let ε : ℝ := 16 / 5
  let init : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (0, 0)
  let S : Fin 2 → Bool := ![true, true]
  let S' : Fin 2 → Bool := ![false, true]
  have hbnd : HasSecondMomentBounds (aomTraj η β ε ce1Loss init S)
      (aomTraj η β ε ce1Loss init S') 0 4 :=
    hasSecondMomentBounds_zero_init η β ε isSmoothLipschitzLoss_ce1Loss 0
      (fun _ ↦ ⟨by norm_num [β], by norm_num [β]⟩) S S' (by norm_num)
  have hstep : ∀ b : Bool, (aomStep 10 (1 / 5) (16 / 5) ce1Loss b (0, 0)).1 =
      toVec1 (-5 * ce1Sign b) := fun b ↦ by
    have hg : gradient (fun y ↦ ce1Loss y b) (toVec1 0) = toVec1 (ce1Sign b) := by
      simpa [ce1Loss, toVec1_zero] using gradient_comp_ofLp_zero (hasDerivAt_ce1Scalar b) 0
    have hsq : (ce1Sign b) ^ 2 = 1 := by cases b <;> norm_num [ce1Sign]
    have hsqrt4 : Real.sqrt (1 / 5 * 0 + (1 - 1 / 5) * (ce1Sign b) ^ 2 + 16 / 5) = 2 := by
      rw [hsq]; exact sqrt_eq_of_sq (by norm_num) (by norm_num)
    rw [show ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) =
        (toVec1 0, toVec1 0) by rw [toVec1_zero], aomStep_toVec1 _ _ _ _ _ hg, hsqrt4]
    exact congrArg toVec1 (by ring)
  refine ⟨2, η, β, ε, 2, 1, 1, 0, 4, ce1Loss, init, S, S', 0, 1, 1, false, two_pos,
    fun _ ↦ by norm_num [η], fun _ ↦ ⟨by norm_num [β], by norm_num [β]⟩, by norm_num [ε],
    two_pos, zero_lt_one, isSmoothLipschitzLoss_ce1Loss, isUpperBoundedLoss_ce1Loss, hbnd,
    differAtOne_bool_pair true false true, le_rfl, by omega, ?_⟩
  have hself : condParamDist (aomTraj η β ε ce1Loss init S)
      (aomTraj η β ε ce1Loss init S') 1 1 = 0 :=
    condParamDist_self (dependsOnPrefix_aomTraj η β ε ce1Loss init S 1)
      (dependsOnPrefix_aomTraj η β ε ce1Loss init S' 1)
  let G : Fin 2 → ℝ := fun i ↦
    |ce1Loss (toVec1 (-5 * ce1Sign (S i))) false - ce1Loss (toVec1 (-5 * ce1Sign (S' i))) false|
  have hcongr : ∀ ω, |ce1Loss (aomTraj η β ε ce1Loss init S ω 1).1 false -
      ce1Loss (aomTraj η β ε ce1Loss init S' ω 1).1 false| = G (ω 0) := fun ω ↦ by
    simp only [aomTraj_succ, aomTraj_zero, η, β, ε, init, hstep, G]
  rw [hself, integral_congr_ae (ae_of_all _ hcongr), integral_eval_zero_fin2]
  have hG0 : G 0 = 10 := by dsimp [G, S, S', ce1Loss, ce1Sign]; norm_num
  have hG1 : G 1 = 0 := by dsimp [G, S, S', ce1Loss, ce1Sign]; norm_num
  rw [hG0, hG1]; norm_num

/-! ### Counterexample 2: Printed `(\lambda_1 + \epsilon)^2` denominator in Supportive Lemma 4 -/

/-- Along a genuine `aomTraj` trajectory on `EuclideanSpace ℝ (Fin 1)` satisfying smoothness,
two-sided boundedness, and second-moment bounds `HasSecondMomentBounds`, the inverse square-root
difference `‖vecInvSqrtEps ε v₁ - vecInvSqrtEps ε v'₁‖` can strictly exceed the printed bound with
denominator `2 \sqrt{\lambda_1 + \epsilon} (\lambda_1 + \epsilon)^2`. -/
theorem counterexample_vecInvSqrtEps_sq_denom :
    ∃ (n : ℕ) (η β : ℕ → ℝ) (ε μ L M lam1 lam2 : ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → Bool → ℝ)
      (init : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (S S' : Fin n → Bool) (iStar : Fin n) (ω : ℕ → Fin n) (t : ℕ),
      0 < n ∧ (∀ s, 1 ≤ s → η s = 1 / (s : ℝ)) ∧ (∀ s, 0 < β s ∧ β s < 1) ∧
      0 < ε ∧ 0 < lam1 + ε ∧ 0 < μ ∧ 0 < L ∧
      IsSmoothLipschitzLoss f μ L ∧
      IsBoundedLoss f M ∧
      HasSecondMomentBounds (aomTraj η β ε f init S) (aomTraj η β ε f init S') lam1 lam2 ∧
      DifferAtOne S S' iStar ∧
      1 / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε) ^ 2) *
          ‖(aomTraj η β ε f init S ω (t + 1)).2 - (aomTraj η β ε f init S' ω (t + 1)).2‖ <
        ‖vecInvSqrtEps ε (aomTraj η β ε f init S ω (t + 1)).2 -
          vecInvSqrtEps ε (aomTraj η β ε f init S' ω (t + 1)).2‖ := by
  let f := scaledSinLoss 3 1
  let η : ℕ → ℝ := fun s ↦ 1 / (s : ℝ)
  let β : ℕ → ℝ := fun _ ↦ 4 / 9
  let ε : ℝ := 4
  let init : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (0, 0)
  let S : Fin 2 → Bool := ![false, false]
  let S' : Fin 2 → Bool := ![true, false]
  let ω₀ : ℕ → Fin 2 := fun _ ↦ 0
  have hf_lip : IsSmoothLipschitzLoss f 3 3 :=
    isSmoothLipschitzLoss_scaledSinLoss (by norm_num) zero_le_one (by norm_num) (by norm_num)
  have hf_bdd : IsBoundedLoss f 3 :=
    isBoundedLoss_scaledSinLoss (by norm_num) (by norm_num) le_rfl
  have hbnd : HasSecondMomentBounds (aomTraj η β ε f init S)
      (aomTraj η β ε f init S') 0 9 :=
    hasSecondMomentBounds_zero_init η β ε hf_lip 0
      (fun _ ↦ ⟨by norm_num [β], by norm_num [β]⟩) S S' (by norm_num)
  refine ⟨2, η, β, ε, 3, 3, 3, 0, 9, f, init, S, S', 0, ω₀, 0, two_pos,
    fun _ _ ↦ rfl, fun _ ↦ ⟨by norm_num [β], by norm_num [β]⟩, by norm_num [ε], by norm_num [ε],
    by norm_num, by norm_num, hf_lip, hf_bdd, hbnd, differAtOne_bool_pair false true false, ?_⟩
  have hvS : (aomTraj η β ε f init S ω₀ 1).2 = 0 :=
    congrArg Prod.snd (aomTraj_scaledSinLoss_all_false η β ε 3 1 0 ω₀ 1)
  have hvS' : (aomTraj η β ε f init S' ω₀ 1).2 = toVec1 5 := by
    have hg : gradient (fun y ↦ f y true) (toVec1 0) = toVec1 3 := by
      rw [gradient_scaledSinLoss]; simp
    have hstep := congrArg Prod.snd (aomStep_toVec1 (v := 0) (η 1) (4 / 9) 4 f true hg)
    simpa [aomTraj_succ, aomTraj_zero, init, S', ω₀, β, ε, toVec1_zero] using hstep.trans
      (congrArg toVec1 (by norm_num))
  rw [hvS, hvS', norm_fin1_eq_abs, norm_fin1_eq_abs]
  simp only [PiLp.sub_apply, PiLp.zero_apply, vecInvSqrtEps_ofLp, toVec1_ofLp, ε]
  have hs4 : Real.sqrt (0 + 4) = 2 := sqrt_eq_of_sq (by norm_num) (by norm_num)
  have hs9 : Real.sqrt (5 + 4) = 3 := sqrt_eq_of_sq (by norm_num) (by norm_num)
  rw [hs4, hs9]; norm_num

/-! ### Counterexample 3: Appendix F unrolling of `H_T` under `zeroParamDistEvent` alone -/

private lemma zetaTwoConst_le_two : zetaTwoConst ≤ 2 := by
  rw [zetaTwoConst_def]
  refine Real.tsum_le_of_sum_range_le (fun k ↦ by positivity) fun N ↦ ?_
  cases N with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    have hstep : ∀ k : ℕ, 1 / (((k + 1 : ℕ) + 1 : ℝ) ^ 2) ≤
        1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := fun k ↦ by
      push_cast
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      have hk2 : (0 : ℝ) < k + 1 + 1 := by positivity
      rw [div_sub_div _ _ hk1.ne' hk2.ne']
      have hden : (k + 1 : ℝ) * (k + 1 + 1) ≤ (k + 1 + 1 : ℝ) ^ 2 := by nlinarith
      simpa using div_le_div_of_nonneg_left zero_le_one (mul_pos hk1 hk2) hden
    have htel := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) m
    have hf0 : 1 / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
    have hsum_le : ∑ k ∈ Finset.range m, 1 / (((k + 1 : ℕ) + 1 : ℝ) ^ 2) ≤ 1 :=
      (Finset.sum_le_sum fun k _ ↦ hstep k).trans
        (htel.trans_le (by rw [hf0]; exact sub_le_self 1 (by positivity)))
    have h0 : 1 / (((0 : ℕ) + 1 : ℝ) ^ 2) = 1 := by norm_num
    linarith

private lemma exp_le_two_pow_of_le_half_nat {x : ℝ} (m : ℕ) (hx : x ≤ (m : ℝ) / 2) :
    Real.exp x ≤ (2 : ℝ) ^ m := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    exact ((le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h1).trans_eq (by norm_num)
  calc Real.exp x ≤ Real.exp ((m : ℝ) * (1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (1 / 2 : ℝ) ^ m := Real.exp_nat_mul (1 / 2 : ℝ) m
    _ ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half m

private lemma cond_integral_ge_of_prefix_subset {T : ℕ} {E : Set (ℕ → Fin 2)} {b : ℝ}
    (u₀ : Fin T → Fin 2) (hsub : {ω : ℕ → Fin 2 | prefixProj T ω = u₀} ⊆ E)
    {g : (ℕ → Fin 2) → ℝ} (hg_int : Integrable g (aomIndexMeasure 2))
    (hg_nn : ∀ ω, 0 ≤ g ω) (hpt : ∀ ω, prefixProj T ω = u₀ → b ≤ g ω) :
    (1 / 2 : ℝ) ^ T * b ≤ ∫ ω, g ω ∂(aomIndexMeasure 2)[|E] := by
  let ν := aomIndexMeasure 2
  have hA_meas : MeasurableSet {ω : ℕ → Fin 2 | prefixProj T ω = u₀} :=
    (MeasurableSet.of_discrete : MeasurableSet ({u₀} : Set (Fin T → Fin 2))).preimage
      (measurable_prefixProj T)
  have hAE : (1 / 2 : ℝ) ^ T ≤ ν.real E :=
    measureReal_prefixProj_singleton T u₀ ▸ measureReal_mono hsub
  have hE_ne : ν E ≠ 0 :=
    (measureReal_ne_zero_iff (by finiteness)).mp (lt_of_lt_of_le (by positivity) hAE).ne'
  have hinv_ge : 1 ≤ ((ν E)⁻¹).toReal := by
    have hinv : ν.real E * ((ν E)⁻¹).toReal = 1 := by
      rw [measureReal_def, ← ENNReal.toReal_mul, ENNReal.mul_inv_cancel hE_ne (measure_ne_top ν E),
        ENNReal.toReal_one]
    nlinarith [measureReal_le_one (μ := ν) (s := E), ENNReal.toReal_nonneg (a := (ν E)⁻¹)]
  have hset_ge : (1 / 2 : ℝ) ^ T * b ≤ ∫ ω in E, g ω ∂ν := by
    calc (1 / 2 : ℝ) ^ T * b
      _ = ∫ _ω in {ω | prefixProj T ω = u₀}, b ∂ν := by
          rw [setIntegral_const, smul_eq_mul, measureReal_prefixProj_singleton T u₀]
      _ ≤ ∫ ω in {ω | prefixProj T ω = u₀}, g ω ∂ν :=
          setIntegral_mono_on (integrable_const b).integrableOn hg_int.integrableOn hA_meas hpt
      _ ≤ ∫ ω in E, g ω ∂ν :=
          setIntegral_mono_set hg_int.integrableOn (ae_of_all _ hg_nn) hsub.eventuallySubset
  have hcond_eq : (∫ ω, g ω ∂ν[|E]) = ((ν E)⁻¹).toReal * ∫ ω in E, g ω ∂ν := by
    change (∫ ω, g ω ∂((ν E)⁻¹ • ν.restrict E)) = _; rw [integral_smul_measure, smul_eq_mul]
  rw [hcond_eq]
  exact hset_ge.trans ((one_mul _).symm.trans_le
    (mul_le_mul_of_nonneg_right hinv_ge (integral_nonneg hg_nn)))

private noncomputable def ce3Alpha : ℕ → ℝ
  | 1 => 15 / 16
  | 2 => 5 / 8
  | _ => 1 / (10 : ℝ) ^ 40

private lemma ce3Alpha_range (t : ℕ) : 0 < ce3Alpha t ∧ ce3Alpha t < 1 := by
  match t with
  | 0 => exact ⟨by norm_num [ce3Alpha], by norm_num [ce3Alpha]⟩
  | 1 => norm_num [ce3Alpha]
  | 2 => norm_num [ce3Alpha]
  | _ + 3 => exact ⟨by norm_num [ce3Alpha], by norm_num [ce3Alpha]⟩

private lemma ce3_branch_step2 (ω : ℕ → Fin 2) (hω : prefixProj 2 ω = ![0, 0]) :
    let κ : ℝ := (10 : ℝ) ^ 40
    let x₀ : ℝ := (1 / κ) * (-Real.pi / 2 + Real.arcsin (12 / 25))
    let c : ℝ := 5 * (1 / κ) * (Real.pi / 2 + Real.arcsin (12 / 25))
    aomTraj (fun t ↦ c / (t : ℝ)) (fun t ↦ 1 - ce3Alpha t) (693 / 125)
        (scaledSinLoss (1 / κ) κ) (toVec1 x₀, 0) ![true, false] ω 2 =
      (toVec1 x₀, toVec1 (353 / 500)) := by
  intro κ x₀ c
  have hκ_pos : 0 < κ := by positivity
  have hω0 : ω 0 = 0 := congrFun hω 0
  have hω1 : ω 1 = 0 := congrFun hω 1
  have hcos0 : Real.cos (κ * x₀) = 12 / 25 := by
    have hmul : κ * x₀ = -(Real.pi / 2 - Real.arcsin (12 / 25)) := by
      dsimp [x₀]; field_simp [hκ_pos.ne']; ring
    rw [hmul, Real.cos_neg, Real.cos_pi_div_two_sub, Real.sin_arcsin (by norm_num) (by norm_num)]
  have hg0 : gradient (fun y ↦ scaledSinLoss (1 / κ) κ y true) (toVec1 x₀) = toVec1 (12 / 25) := by
    rw [gradient_scaledSinLoss]; simp only [↓reduceIte, toVec1_ofLp, hcos0]
    congr 1; field_simp [hκ_pos.ne']
  have hstep1 : aomTraj (fun t ↦ c / (t : ℝ)) (fun t ↦ 1 - ce3Alpha t) (693 / 125)
      (scaledSinLoss (1 / κ) κ) (toVec1 x₀, 0) ![true, false] ω 1 =
      (toVec1 (-(Real.pi / κ)), toVec1 (27 / 125)) := by
    rw [aomTraj_succ, aomTraj_zero, hω0, Matrix.cons_val_zero, ← toVec1_zero,
      aomStep_toVec1 _ _ _ _ _ hg0]
    have hsq1 : Real.sqrt ((1 - ce3Alpha 1) * 0 + (1 - (1 - ce3Alpha 1)) * (12 / 25 : ℝ) ^ 2 +
        693 / 125) = 12 / 5 := sqrt_eq_of_sq (by norm_num) (by norm_num [ce3Alpha])
    rw [hsq1]
    refine Prod.ext (congrArg toVec1 ?_) (congrArg toVec1 (by norm_num [ce3Alpha]))
    dsimp [x₀, c]; field_simp [hκ_pos.ne']; ring
  have hcos1 : Real.cos (κ * -(Real.pi / κ)) = -1 := by
    rw [show κ * -(Real.pi / κ) = -Real.pi by field_simp [hκ_pos.ne'], Real.cos_neg, Real.cos_pi]
  have hg1 : gradient (fun y ↦ scaledSinLoss (1 / κ) κ y true) (toVec1 (-(Real.pi / κ))) =
      toVec1 (-1) := by
    rw [gradient_scaledSinLoss]; simp only [↓reduceIte, toVec1_ofLp, hcos1]
    congr 1; field_simp [hκ_pos.ne']
  rw [aomTraj_succ, hstep1, hω1, Matrix.cons_val_zero, aomStep_toVec1 _ _ _ _ _ hg1]
  have hsq2 : Real.sqrt ((1 - ce3Alpha 2) * (27 / 125) +
      (1 - (1 - ce3Alpha 2)) * (-1 : ℝ) ^ 2 + 693 / 125) = 5 / 2 :=
    sqrt_eq_of_sq (by norm_num) (by norm_num [ce3Alpha])
  rw [hsq2]
  refine Prod.ext (congrArg toVec1 ?_) (congrArg toVec1 (by norm_num [ce3Alpha]))
  dsimp [x₀, c]; field_simp [hκ_pos.ne']; ring

private lemma ce3_rhs_lt_one_eighth :
    let κ : ℝ := (10 : ℝ) ^ 40
    let ε : ℝ := 693 / 125
    let c : ℝ := 5 * (1 / κ) * (Real.pi / 2 + Real.arcsin (12 / 25))
    (1 / (2 : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * constD1 2 κ 1 0 ε / 2)) *
        ((1 / (3 : ℝ)) * c * constY 1 0 ε + ce3Alpha 3 * constZ 1) < 1 / 8 := by
  intro κ ε c
  have hκ_pos : 0 < κ := by positivity
  have hc_pos : 0 < c := by
    have : 0 < Real.pi / 2 + Real.arcsin (12 / 25) :=
      add_pos Real.pi_div_two_pos (Real.arcsin_pos.mpr (by norm_num))
    positivity
  have hc_le : c ≤ 20 / κ := by
    have hangle : Real.pi / 2 + Real.arcsin (12 / 25) ≤ 4 := by
      linarith [Real.arcsin_le_pi_div_two (12 / 25), Real.pi_le_four]
    calc 5 * (1 / κ) * (Real.pi / 2 + Real.arcsin (12 / 25))
      _ ≤ 5 * (1 / κ) * 4 := mul_le_mul_of_nonneg_left hangle (by positivity)
      _ = 20 / κ := by ring
  have hsq_eps : (2 : ℝ) ≤ Real.sqrt (0 + ε) := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num [ε])
  have hU_le : constU 2 κ 1 0 ε ≤ (5 / 16 : ℝ) * κ := by
    change (1 - 1 / (2 : ℝ)) * (κ / Real.sqrt (0 + ε)) * (1 + 1 ^ 2 / (0 + ε)) ≤ (5 / 16) * κ
    have h1 : κ / Real.sqrt (0 + ε) ≤ κ / 2 :=
      div_le_div_of_nonneg_left hκ_pos.le zero_lt_two hsq_eps
    have h2 : (1 : ℝ) + 1 ^ 2 / (0 + ε) ≤ 5 / 4 := by norm_num [ε]
    nlinarith
  have hV_le : constV 2 1 0 ε ≤ (1 / 16 : ℝ) * κ := by
    change (1 - 1 / (2 : ℝ)) * (1 / (2 * Real.sqrt (0 + ε) * (0 + ε))) ≤ (1 / 16) * κ
    have hden : (16 : ℝ) ≤ 2 * Real.sqrt (0 + ε) * (0 + ε) := by
      have : (4 : ℝ) ≤ 0 + ε := by norm_num [ε]
      nlinarith
    have h1 : 1 / (2 * Real.sqrt (0 + ε) * (0 + ε)) ≤ (1 / 16 : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
    have hk1 : (1 : ℝ) ≤ κ := by dsimp [κ]; norm_num
    nlinarith
  have hU0 : 0 ≤ constU 2 κ 1 0 ε := by
    change 0 ≤ (1 - 1 / (2 : ℝ)) * (κ / Real.sqrt (0 + ε)) * (1 + 1 ^ 2 / (0 + ε)); positivity
  have hV0 : 0 ≤ constV 2 1 0 ε := by
    change 0 ≤ (1 - 1 / (2 : ℝ)) * (1 / (2 * Real.sqrt (0 + ε) * (0 + ε))); positivity
  have hD1_le : constD1 2 κ 1 0 ε ≤ (9 / 64 : ℝ) * κ ^ 2 := by
    change (constU 2 κ 1 0 ε) ^ 2 + (constV 2 1 0 ε) ^ 2 ≤ (9 / 64 : ℝ) * κ ^ 2
    have hU2 := (sq_le_sq₀ hU0 (by positivity)).mpr hU_le
    have hV2 := (sq_le_sq₀ hV0 (by positivity)).mpr hV_le
    nlinarith
  have hexp_le : Real.exp (zetaTwoConst * (c ^ 2 * constD1 2 κ 1 0 ε / 2)) ≤ (2 : ℝ) ^ 114 := by
    refine exp_le_two_pow_of_le_half_nat 114 ?_
    have hD10 : 0 ≤ constD1 2 κ 1 0 ε := by
      change 0 ≤ (constU 2 κ 1 0 ε) ^ 2 + (constV 2 1 0 ε) ^ 2; positivity
    have hc2D1 : c ^ 2 * constD1 2 κ 1 0 ε ≤ 225 / 4 :=
      (mul_le_mul ((sq_le_sq₀ hc_pos.le (by positivity)).mpr hc_le) hD1_le hD10
        (by positivity)).trans_eq (by field_simp [hκ_pos.ne']; norm_num)
    have hz := mul_le_mul_of_nonneg_right zetaTwoConst_le_two
      (show 0 ≤ c ^ 2 * constD1 2 κ 1 0 ε / 2 by positivity)
    linarith
  have hY_le : constY 1 0 ε ≤ 1 := by
    change 2 * (1 : ℝ) / Real.sqrt (0 + ε) ≤ 1; exact (div_le_one (by positivity)).mpr (by linarith)
  have hZ_eq : constZ 1 = 2 := by change 2 * (1 : ℝ) ^ 2 = 2; norm_num
  have hY0 : 0 ≤ constY 1 0 ε := by change 0 ≤ 2 * (1 : ℝ) / Real.sqrt (0 + ε); positivity
  have hstep : (1 / (3 : ℝ)) * c * constY 1 0 ε + ce3Alpha 3 * constZ 1 ≤ 10 / κ := by
    rw [show ce3Alpha 3 = 1 / κ from rfl, hZ_eq]
    have hcy := mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by positivity : (0 : ℝ) ≤ 1 / 3))
      hY_le hY0 (by positivity)
    linarith
  have ht0 : 0 ≤ (1 / (3 : ℝ)) * c * constY 1 0 ε + ce3Alpha 3 * constZ 1 := by
    rw [hZ_eq]; have := (ce3Alpha_range 3).1; positivity
  calc (1 / (2 : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * constD1 2 κ 1 0 ε / 2)) *
          ((1 / (3 : ℝ)) * c * constY 1 0 ε + ce3Alpha 3 * constZ 1)
    _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ 114 * (10 / κ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hstep ht0 (by positivity)
    _ < 1 / 8 := by dsimp [κ]; norm_num

/-- Conditioning only on parameter coincidence `zeroParamDistEvent` (`\delta_{t_0} = 0`) at
`t₀ = 2` allows nonzero second-moment discrepancy `\Sigma_{t_0} > 0` on the conditioning event, so
at `T = 3` the joint norm `\sqrt{\Delta_T^2 + \Sigma_T^2}` strictly exceeds the unrolled sum
obtained by setting `H_{t_0} = 0`. -/
theorem counterexample_joint_state_norm_zeroParamDist :
    ∃ (n : ℕ) (c ε μ L M lam1 lam2 : ℝ) (α_sched : ℕ → ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → Bool → ℝ)
      (init : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (S S' : Fin n → Bool) (iStar : Fin n) (t₀ T : ℕ),
      let η : ℕ → ℝ := fun t ↦ c / (t : ℝ)
      let β : ℕ → ℝ := fun t ↦ 1 - α_sched t
      let traj := aomTraj η β ε f init S
      let traj' := aomTraj η β ε f init S'
      0 < n ∧ 0 < c ∧ 0 < ε ∧ 0 < lam1 + ε ∧ 0 < μ ∧ 0 < L ∧
      (∀ t, 0 < α_sched t ∧ α_sched t < 1) ∧
      IsSmoothLipschitzLoss f μ L ∧
      IsBoundedLoss f M ∧
      HasSecondMomentBounds traj traj' lam1 lam2 ∧
      DifferAtOne S S' iStar ∧
      1 ≤ t₀ ∧ t₀ ≤ n ∧ t₀ < T ∧
      (1 / (n : ℝ)) * Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) *
          (∑ t ∈ Finset.Icc (t₀ + 1) T,
            Real.exp (constD2 n L μ * ∑ k ∈ Finset.Icc (t + 1) T, α_sched k) *
              ((T : ℝ) / (t : ℝ)) ^ (c * Real.sqrt (constD1 n L μ lam1 ε)) *
              ((1 / (t : ℝ)) * c * constY μ lam1 ε + α_sched t * constZ μ)) <
        Real.sqrt (condParamDist traj traj' t₀ T ^ 2 +
          condSecondMomentDist traj traj' t₀ T ^ 2) := by
  let κ : ℝ := (10 : ℝ) ^ 40
  let f := scaledSinLoss (1 / κ) κ
  let x₀ : ℝ := (1 / κ) * (-Real.pi / 2 + Real.arcsin (12 / 25))
  let init : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (toVec1 x₀, 0)
  let ε : ℝ := 693 / 125
  let c : ℝ := 5 * (1 / κ) * (Real.pi / 2 + Real.arcsin (12 / 25))
  let η : ℕ → ℝ := fun t ↦ c / (t : ℝ)
  let β : ℕ → ℝ := fun t ↦ 1 - ce3Alpha t
  let S : Fin 2 → Bool := ![false, false]
  let S' : Fin 2 → Bool := ![true, false]
  let traj := aomTraj η β ε f init S
  let traj' := aomTraj η β ε f init S'
  have hκ_pos : 0 < κ := by positivity
  have hc_pos : 0 < c := by
    have : 0 < Real.pi / 2 + Real.arcsin (12 / 25) :=
      add_pos Real.pi_div_two_pos (Real.arcsin_pos.mpr (by norm_num))
    positivity
  have hf_lip : IsSmoothLipschitzLoss f 1 κ :=
    isSmoothLipschitzLoss_scaledSinLoss (by positivity) hκ_pos.le
      (by field_simp [hκ_pos.ne']; rfl) (by field_simp [hκ_pos.ne']; rfl)
  have hf_bdd : IsBoundedLoss f 1 :=
    isBoundedLoss_scaledSinLoss (by positivity) zero_lt_one (by dsimp [κ]; norm_num)
  have hbnd : HasSecondMomentBounds traj traj' 0 1 :=
    hasSecondMomentBounds_zero_init η β ε hf_lip (toVec1 x₀)
      (fun t ↦ ⟨by linarith [(ce3Alpha_range t).2], by linarith [(ce3Alpha_range t).1]⟩)
      S S' (by norm_num)
  refine ⟨2, c, ε, 1, κ, 1, 0, 1, ce3Alpha, f, init, S, S', 0, 2, 3, two_pos,
    hc_pos, by norm_num [ε], by norm_num [ε], zero_lt_one, hκ_pos, ce3Alpha_range, hf_lip, hf_bdd,
    hbnd, differAtOne_bool_pair false true false, by omega, le_rfl, by omega, ?_⟩
  have hS_step2 : ∀ ω, traj ω 2 = (toVec1 x₀, 0) := fun ω ↦
    aomTraj_scaledSinLoss_all_false η β ε (1 / κ) κ (toVec1 x₀) ω 2
  have hb2 : ∀ ω, prefixProj 2 ω = ![0, 0] → traj' ω 2 = (toVec1 x₀, toVec1 (353 / 500)) :=
    fun ω hω ↦ ce3_branch_step2 ω hω
  have hsub : {ω : ℕ → Fin 2 | prefixProj 2 ω = ![0, 0]} ⊆ zeroParamDistEvent traj traj' 2 := by
    intro ω hω
    rw [mem_zeroParamDistEvent, paramDist_def, hS_step2 ω, hb2 ω hω, sub_self, norm_zero]
  have hSigma2 : 353 / 2000 ≤ condSecondMomentDist traj traj' 2 2 := by
    rw [condSecondMomentDist_def]
    have hb := cond_integral_ge_of_prefix_subset (T := 2) (b := 353 / 500) ![0, 0] hsub
      (((dependsOnPrefix_aomTraj η β ε f init S 2).secondMomentDist
        (dependsOnPrefix_aomTraj η β ε f init S' 2)).integrable _)
      (fun ω ↦ secondMomentDist_def traj traj' ω 2 ▸ norm_nonneg _)
      (fun ω hω ↦ by
        rw [secondMomentDist_def]
        change 353 / 500 ≤ ‖(traj ω 2).2 - (traj' ω 2).2‖
        rw [hS_step2 ω, hb2 ω hω, zero_sub, norm_neg, norm_toVec1]
        norm_num)
    linarith
  have hSigma3_ge : (1 - 1 / κ) * (353 / 2000) ≤ condSecondMomentDist traj traj' 2 3 := by
    have hpt : ∀ ω, β 3 * secondMomentDist traj traj' ω 2 ≤ secondMomentDist traj traj' ω 3 := by
      intro ω
      have hS3 : (traj ω 3).2 = 0 :=
        congrArg Prod.snd (aomTraj_scaledSinLoss_all_false η β ε (1 / κ) κ (toVec1 x₀) ω 3)
      have hS2 : (traj ω 2).2 = 0 := congrArg Prod.snd (hS_step2 ω)
      have hv3 : (traj' ω 3).2 =
          β 3 • (traj' ω 2).2 + (1 - β 3) • vecSq (gradient (fun y ↦ f y (S' (ω 2)))
            (traj' ω 2).1) := by
        change (aomTraj η β ε f init S' ω (2 + 1)).2 = _
        rw [aomTraj_succ, aomStep_def]
      rw [secondMomentDist_def, secondMomentDist_def, hS3, hS2, zero_sub, zero_sub, norm_neg,
        norm_neg, norm_fin1_eq_abs, norm_fin1_eq_abs, hv3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecSq_ofLp]
      have hv0 := (hbnd.2.2 ω 2 0 (by omega)).2.2.1
      have hβ3_nn : 0 ≤ β 3 := by linarith [(ce3Alpha_range 3).2]
      have h1β3_nn : 0 ≤ 1 - β 3 := by linarith [(ce3Alpha_range 3).1]
      have hg_nn : 0 ≤ (1 - β 3) * ((gradient (fun y ↦ f y (S' (ω 2))) (traj' ω 2).1).ofLp 0) ^ 2 :=
        mul_nonneg h1β3_nn (sq_nonneg _)
      rw [abs_of_nonneg hv0, abs_of_nonneg (by positivity)]
      linarith
    rw [condSecondMomentDist_def]
    let ν₂ := (aomIndexMeasure 2)[|zeroParamDistEvent traj traj' 2]
    have hmono := integral_mono
      ((((dependsOnPrefix_aomTraj η β ε f init S 2).secondMomentDist
        (dependsOnPrefix_aomTraj η β ε f init S' 2)).integrable ν₂).const_mul (β 3))
      (((dependsOnPrefix_aomTraj η β ε f init S 3).secondMomentDist
        (dependsOnPrefix_aomTraj η β ε f init S' 3)).integrable ν₂) hpt
    rw [integral_const_mul, ← condSecondMomentDist_def] at hmono
    exact (mul_le_mul_of_nonneg_left hSigma2 (by dsimp [κ]; norm_num)).trans hmono
  have hlhs_gt : (1 / 8 : ℝ) < Real.sqrt (condParamDist traj traj' 2 3 ^ 2 +
      condSecondMomentDist traj traj' 2 3 ^ 2) := by
    have h18 : (1 / 8 : ℝ) < condSecondMomentDist traj traj' 2 3 :=
      (show (1 / 8 : ℝ) < (1 - 1 / κ) * (353 / 2000) by dsimp [κ]; norm_num).trans_le hSigma3_ge
    exact h18.trans_le ((Real.sqrt_sq (by linarith)).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (condParamDist traj traj' 2 3)])))
  rw [show Finset.Icc (2 + 1) 3 = {3} from rfl, Finset.sum_singleton,
    show Finset.Icc (3 + 1) 3 = ∅ from rfl, Finset.sum_empty, mul_zero, Real.exp_zero, one_mul,
    div_self (by norm_num : ((3 : ℕ) : ℝ) ≠ 0), Real.one_rpow, one_mul]
  exact ce3_rhs_lt_one_eighth.trans hlhs_gt

/-! ### Counterexample 4: Main-text Corollary 3 and Appendix H exponent substitution -/

private lemma ce4_rhs_lt_80000 :
    let M : ℝ := (10 : ℝ) ^ 8
    let c : ℝ := 2000
    let α : ℝ := 1 / 1000000
    let ε : ℝ := 10000
    let D1 := constD1 2 (1 / 100) 100 0 ε
    let D2 := constD2 2 (1 / 100) 100
    let A := c * Real.sqrt D1 + α * D2
    let B := (c * constY 100 0 ε + α * constZ 100) * Real.exp (zetaTwoConst * (c ^ 2 * D1 / 2)) *
      (1 / A)
    (1 / (2 : ℝ)) * (2 * M * (A * B / (2 * M)) ^ (1 / (A + 1)) +
      B / (A * B / (2 * M)) ^ (A ^ 2 / (A + 1))) < 80000 := by
  intro M c α ε D1 D2 A B
  have hs100 : Real.sqrt (0 + ε) = 100 := sqrt_eq_of_sq (by norm_num) (by norm_num [ε])
  have hD1_eq : D1 = 17 / 1600000000 := by
    change ((1 - 1 / (2 : ℝ)) * ((1 / 100) / Real.sqrt (0 + ε)) * (1 + 100 ^ 2 / (0 + ε))) ^ 2 +
      ((1 - 1 / (2 : ℝ)) * (100 / (2 * Real.sqrt (0 + ε) * (0 + ε)))) ^ 2 = 17 / 1600000000
    rw [hs100]; norm_num [ε]
  have hsqD1_lb : 1 / 10000 ≤ Real.sqrt D1 := by
    rw [hD1_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqD1_ub : Real.sqrt D1 ≤ 33 / 320000 := by
    rw [hD1_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 33 / 320000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hD2_pos : 0 < D2 := by
    change 0 < Real.sqrt ((constW 2 (1 / 100) 100) ^ 2 + 1) +
      ((constW 2 (1 / 100) 100) ^ 2 + 1) / 2; positivity
  have hD2_ub : D2 ≤ 3 := by
    have hW : constW 2 (1 / 100) 100 = 1 := by
      change 2 * (1 - 1 / (2 : ℝ)) * (1 / 100) * 100 = 1; norm_num
    change Real.sqrt ((constW 2 (1 / 100) 100) ^ 2 + 1) +
      ((constW 2 (1 / 100) 100) ^ 2 + 1) / 2 ≤ 3
    rw [hW, show (1 : ℝ) ^ 2 + 1 = 2 by norm_num]
    have hs2 : Real.sqrt 2 ≤ 2 :=
      (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq zero_le_two)
    linarith
  have hA_lb : 1 / 5 < A := by dsimp [A, c, α]; nlinarith
  have hA_ub : A < 21 / 100 := by dsimp [A, c, α]; nlinarith
  have hA_pos : 0 < A := by linarith
  have hY : constY 100 0 ε = 2 := by
    change 2 * (100 : ℝ) / Real.sqrt (0 + ε) = 2; rw [hs100]; norm_num
  have hZ : constZ 100 = 20000 := by change 2 * (100 : ℝ) ^ 2 = 20000; norm_num
  have hexp_ub : Real.exp (zetaTwoConst * (c ^ 2 * D1 / 2)) ≤ 20 / 19 := by
    have h1 : c ^ 2 * D1 / 2 = 17 / 800 := by rw [hD1_eq]; norm_num [c]
    have harg : zetaTwoConst * (c ^ 2 * D1 / 2) ≤ 1 / 20 := by
      rw [h1]; linarith [zetaTwoConst_le_two]
    have hinv : (19 / 20 : ℝ) ≤ (Real.exp (1 / 20 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
    have he20 : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 :=
      ((le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp hinv).trans_eq (by norm_num)
    exact (Real.exp_le_exp.mpr harg).trans he20
  have hAB_eq : A * B = (c * constY 100 0 ε + α * constZ 100) *
      Real.exp (zetaTwoConst * (c ^ 2 * D1 / 2)) := by
    dsimp [B]; field_simp [hA_pos.ne']
  have hAB_lb : 4000 ≤ A * B := by
    rw [hAB_eq, hY, hZ]
    have hexp1 : 1 ≤ Real.exp (zetaTwoConst * (c ^ 2 * D1 / 2)) :=
      Real.exp_zero ▸ Real.exp_le_exp.mpr
        (mul_nonneg zetaTwoConst_pos.le (by rw [hD1_eq]; positivity))
    dsimp [c, α]; nlinarith
  have hAB_ub : A * B ≤ 4211 := by
    rw [hAB_eq, hY, hZ]; dsimp [c, α]
    nlinarith [Real.exp_pos (zetaTwoConst * (c ^ 2 * D1 / 2))]
  have hB_ub : B ≤ 21055 := by
    have : (1 / 5 : ℝ) * B ≤ A * B :=
      mul_le_mul_of_nonneg_right hA_lb.le (by dsimp [B]; positivity)
    linarith
  let r := A * B / (2 * M)
  have hr_pos : 0 < r := by dsimp [r, M]; positivity
  have hr_lb : (1 / 10 : ℝ) ^ 5 ≤ r := by
    have : (1 / 10 : ℝ) ^ 5 * (2 * M) = 2000 := by dsimp [M]; norm_num
    dsimp [r]; rw [le_div_iff₀ (by dsimp [M]; positivity)]; linarith
  have hr_ub : r ≤ (1 / 8 : ℝ) ^ 5 := by
    have : 4211 ≤ (1 / 8 : ℝ) ^ 5 * (2 * M) := by dsimp [M]; norm_num
    dsimp [r]; rw [div_le_iff₀ (by dsimp [M]; positivity)]; linarith
  have hr_lt1 : r < 1 := hr_ub.trans_lt (by norm_num)
  have hterm1 : 2 * M * r ^ (1 / (A + 1)) ≤ 48829 := by
    have hrpow1 : r ^ (1 / (A + 1)) ≤ r ^ (4 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le
        ((div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith))
    have hrpow2 : r ^ (4 / 5 : ℝ) ≤ 1 / 4096 :=
      (Real.rpow_le_rpow hr_pos.le hr_ub (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast (1 / 8 : ℝ) 5, ← Real.rpow_mul (by norm_num)]; norm_num)
    exact (mul_le_mul_of_nonneg_left (hrpow1.trans hrpow2) (by positivity)).trans
      (by dsimp [M]; norm_num)
  have hterm2 : B / r ^ (A ^ 2 / (A + 1)) ≤ 70200 := by
    have hrpow1 : r ^ (1 / 10 : ℝ) ≤ r ^ (A ^ 2 / (A + 1)) :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le
        ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by nlinarith))
    have hrpow2 : ((1 / 10 : ℝ) ^ 5) ^ (1 / 10 : ℝ) ≤ r ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hr_lb (by norm_num)
    have hrpow3 : (3 / 10 : ℝ) ≤ ((1 / 10 : ℝ) ^ 5) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast (1 / 10 : ℝ) 5, ← Real.rpow_mul (by norm_num)]
      have h12 : (1 / 10 : ℝ) ^ (((5 : ℕ) : ℝ) * (1 / 10 : ℝ)) = Real.sqrt (1 / 10) := by
        rw [Real.sqrt_eq_rpow]; norm_num
      rw [h12, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 10)]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 21055) hB_ub (by norm_num)
      (hrpow3.trans (hrpow2.trans hrpow1))).trans (by norm_num)
  change (1 / (2 : ℝ)) * (2 * M * r ^ (1 / (A + 1)) + B / r ^ (A ^ 2 / (A + 1))) < 80000
  linarith

/-- Trajectory counterexample to the printed main-text Adagrad-decay bound (where `B` omits `\mu`
and the second denominator exponent is `A^2 / (A + 1)`): there exist a smooth bounded loss on
`EuclideanSpace ℝ (Fin 1)` and neighboring two-point samples satisfying all standing and schedule
assumptions whose expected absolute loss gap at `T = 1` strictly exceeds the printed right-hand
side. -/
theorem counterexample_adagrad_cor3_printed_main :
    ∃ (n : ℕ) (c α ε μ L M lam1 lam2 : ℝ) (α_sched : ℕ → ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → Bool → ℝ)
      (init : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (S S' : Fin n → Bool) (iStar : Fin n) (T : ℕ) (z : Bool),
      let η : ℕ → ℝ := fun t ↦ c / (t : ℝ)
      let β : ℕ → ℝ := fun t ↦ 1 - α_sched t
      let A : ℝ := c * Real.sqrt (constD1 n L μ lam1 ε) + α * constD2 n L μ
      let B : ℝ := (c * constY μ lam1 ε + α * constZ μ) *
        Real.exp (zetaTwoConst * (c ^ 2 * constD1 n L μ lam1 ε / 2)) * (1 / A)
      0 < n ∧ 0 < c ∧ 0 < α ∧ 0 < ε ∧ 0 < lam1 + ε ∧ 0 < μ ∧ 0 < L ∧ 1 ≤ T ∧
      (∀ t, 0 < α_sched t ∧ α_sched t < 1) ∧
      (∀ t, 1 ≤ t → α_sched t ≤ α / (t : ℝ)) ∧
      IsSmoothLipschitzLoss f μ L ∧
      IsBoundedLoss f M ∧
      HasSecondMomentBounds (aomTraj η β ε f init S) (aomTraj η β ε f init S') lam1 lam2 ∧
      DifferAtOne S S' iStar ∧
      (1 / (n : ℝ)) *
          (2 * M * (A * B / (2 * M)) ^ (1 / (A + 1)) +
            B / (A * B / (2 * M)) ^ (A ^ 2 / (A + 1))) *
          (T : ℝ) ^ (A / (A + 1)) <
        ∫ ω, |f (aomTraj η β ε f init S ω T).1 z - f (aomTraj η β ε f init S' ω T).1 z|
          ∂aomIndexMeasure n := by
  let M : ℝ := (10 : ℝ) ^ 8
  let κ : ℝ := (10 : ℝ) ^ (-6 : ℤ)
  let f := scaledSinLoss M κ
  let c : ℝ := 2000
  let α : ℝ := 1 / 1000000
  let ε : ℝ := 10000
  let α_sched : ℕ → ℝ := fun t ↦ if t = 0 then α else α / (t : ℝ)
  let η : ℕ → ℝ := fun t ↦ c / (t : ℝ)
  let β : ℕ → ℝ := fun t ↦ 1 - α_sched t
  let init : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (0, 0)
  let S : Fin 2 → Bool := ![false, false]
  let S' : Fin 2 → Bool := ![true, false]
  have hα_range : ∀ t, 0 < α_sched t ∧ α_sched t < 1 := fun t ↦ by
    by_cases ht : t = 0
    · simp only [α_sched, ht, ↓reduceIte, α]; norm_num
    · have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
      simp only [α_sched, ht, ↓reduceIte]
      exact ⟨by positivity, (div_le_div_of_nonneg_left (by positivity) zero_lt_one ht1).trans_lt
        (by norm_num [α])⟩
  have hf_lip : IsSmoothLipschitzLoss f 100 (1 / 100) :=
    isSmoothLipschitzLoss_scaledSinLoss (by positivity) (by positivity)
      (by norm_num [M, κ]) (by norm_num [M, κ])
  have hf_bdd : IsBoundedLoss f M :=
    isBoundedLoss_scaledSinLoss (by positivity) (by positivity) le_rfl
  have hbnd : HasSecondMomentBounds (aomTraj η β ε f init S)
      (aomTraj η β ε f init S') 0 10000 :=
    hasSecondMomentBounds_zero_init η β ε hf_lip 0
      (fun t ↦ ⟨by linarith [(hα_range t).2], by linarith [(hα_range t).1]⟩) S S' (by norm_num)
  refine ⟨2, c, α, ε, 100, 1 / 100, M, 0, 10000, α_sched, f, init, S, S', 0, 1, true, two_pos,
    by norm_num [c], by norm_num [α], by norm_num [ε], by norm_num [ε], by norm_num, by norm_num,
    le_rfl, hα_range, fun t ht ↦ by simp [α_sched, Nat.ne_of_gt ht],
    hf_lip, hf_bdd, hbnd, differAtOne_bool_pair false true false, ?_⟩
  let x1_0 := (aomStep (η 1) (β 1) ε f true init).1
  let G : Fin 2 → ℝ := fun i ↦ |f 0 true - f (aomStep (η 1) (β 1) ε f (S' i) init).1 true|
  have hcongr : ∀ ω, |f (aomTraj η β ε f init S ω 1).1 true -
      f (aomTraj η β ε f init S' ω 1).1 true| = G (ω 0) := fun ω ↦ by
    rw [congrArg Prod.fst (aomTraj_scaledSinLoss_all_false η β ε M κ 0 ω 1), aomTraj_succ,
      aomTraj_zero]
  have hx1_coord : x1_0.ofLp 0 = -(200000 / Real.sqrt (1000001 / 100)) := by
    have hg0 : gradient (fun y ↦ f y true) (toVec1 0) = toVec1 100 := by
      rw [gradient_scaledSinLoss]; simp [M, κ]; norm_num
    have hstep := congrArg Prod.fst (aomStep_toVec1 (v := 0) (η 1) (β 1) ε f true hg0)
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
      (show x1_0 = _ by simpa [x1_0, init, toVec1_zero] using hstep)
    simp only [toVec1_ofLp] at hc0
    have hrad : (1 - β 1) * (100 : ℝ) ^ 2 + ε = 1000001 / 100 := by
      norm_num [β, α_sched, α, ε]
    have hη1 : η 1 = 2000 := by norm_num [η, c]
    rw [hrad, hη1] at hc0
    exact hc0.trans (by ring)
  have hsq_lt : Real.sqrt (1000001 / 100 : ℝ) < 101 :=
    (Real.sqrt_lt_sqrt (by positivity) (by norm_num)).trans_eq (Real.sqrt_sq (by positivity))
  have hsq_gt : (100 : ℝ) < Real.sqrt (1000001 / 100 : ℝ) :=
    (Real.sqrt_sq (by positivity)).symm.trans_lt (Real.sqrt_lt_sqrt (by positivity) (by norm_num))
  let u := κ * (200000 / Real.sqrt (1000001 / 100))
  have hu_lb : 2 / 1010 < u := by
    dsimp [u, κ]
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 200000) (by positivity) hsq_lt]
  have hu_ub : u < 2 / 1000 := by
    dsimp [u, κ]
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 200000) (by norm_num) hsq_gt]
  have hsin_gt : (1 / 600 : ℝ) < Real.sin u := by
    have hu_pos : 0 < u := by linarith
    have hcube := Real.sin_gt_sub_cube hu_pos
    have hu2 : u ^ 2 ≤ (2 / 1000) ^ 2 := (sq_le_sq₀ hu_pos.le (by norm_num)).mpr hu_ub.le
    nlinarith
  have hG0 : 160000 < G 0 := by
    dsimp only [G, S', Matrix.cons_val_zero, f, scaledSinLoss]
    simp only [↓reduceIte, PiLp.zero_apply, mul_zero, Real.sin_zero, zero_sub, abs_neg]
    rw [show κ * x1_0.ofLp 0 = -u by rw [hx1_coord]; dsimp [u]; ring, Real.sin_neg, mul_neg,
      abs_neg, abs_of_pos (mul_pos (by positivity) ((by norm_num : (0 : ℝ) < 1 / 600).trans
        hsin_gt))]
    dsimp [M]; nlinarith
  have hlhs_gt : 80000 < ∫ ω, |f (aomTraj η β ε f init S ω 1).1 true -
      f (aomTraj η β ε f init S' ω 1).1 true| ∂aomIndexMeasure 2 := by
    rw [integral_congr_ae (ae_of_all _ hcongr), integral_eval_zero_fin2]
    linarith [abs_nonneg (f 0 true - f (aomStep (η 1) (β 1) ε f (S' 1) init).1 true)]
  rw [Nat.cast_one, Real.one_rpow, mul_one]
  exact ce4_rhs_lt_80000.trans hlhs_gt

/-- Algebraic counterexample to the Appendix H exponent substitution: for concrete positive
parameters `(n = 2, T = 1, M = 1, A = 2, B = 4)`, evaluating with the printed `A^2 / (A + 1)`
denominator exponent yields a strictly smaller value than `\frac{1}{n}(2 M x + B (T / x)^A)` at
every `x > 0` (and strictly smaller than the infimum over `{x : ℝ // 0 < x}`). -/
theorem counterexample_cor3_appx_exponent_subst :
    ∃ (n T : ℕ) (M A B : ℝ),
      0 < n ∧ 0 < T ∧ 0 < M ∧ 0 < A ∧ 0 < B ∧
      (∀ x : ℝ, 0 < x →
        (1 / (n : ℝ)) *
            (2 * M * (A * B / (2 * M)) ^ (1 / (A + 1)) +
              B / (A * B / (2 * M)) ^ (A ^ 2 / (A + 1))) *
            (T : ℝ) ^ (A / (A + 1)) <
          (1 / (n : ℝ)) * (2 * M * x + B * ((T : ℝ) / x) ^ A)) ∧
      (1 / (n : ℝ)) *
          (2 * M * (A * B / (2 * M)) ^ (1 / (A + 1)) +
            B / (A * B / (2 * M)) ^ (A ^ 2 / (A + 1))) *
          (T : ℝ) ^ (A / (A + 1)) <
        ⨅ x : {x : ℝ // 0 < x},
          (1 / (n : ℝ)) * (2 * M * (x : ℝ) + B * ((T : ℝ) / (x : ℝ)) ^ A) := by
  refine ⟨2, 1, 1, 2, 4, two_pos, zero_lt_one, zero_lt_one, two_pos, by norm_num, ?_⟩
  let x₀ : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hx₀_gt1 : 1 < x₀ := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hx₀_cube : x₀ ^ 3 = 4 := by
    rw [← Real.rpow_natCast x₀ 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hprinted : (1 / ((2 : ℕ) : ℝ)) *
      (2 * (1 : ℝ) * ((2 : ℝ) * 4 / (2 * 1)) ^ (1 / ((2 : ℝ) + 1)) +
        (4 : ℝ) / ((2 : ℝ) * 4 / (2 * 1)) ^ ((2 : ℝ) ^ 2 / (2 + 1))) *
      ((1 : ℕ) : ℝ) ^ ((2 : ℝ) / (2 + 1)) = (1 / 2 : ℝ) * (2 * x₀ + 1 / x₀) := by
    have h4 : (4 : ℝ) / (4 : ℝ) ^ (4 / 3 : ℝ) = 1 / x₀ := by
      have h43 : (4 : ℝ) ^ (4 / 3 : ℝ) = x₀ ^ 4 := by
        rw [← Real.rpow_natCast x₀ 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
      rw [h43, hx₀_cube.symm]; field_simp [hx₀_pos.ne']
    push_cast
    rw [Real.one_rpow, mul_one, show (2 : ℝ) * 4 / (2 * 1) = 4 by norm_num,
      show (1 : ℝ) / (2 + 1) = 1 / 3 by norm_num, show (2 : ℝ) ^ 2 / (2 + 1) = 4 / 3 by norm_num,
      h4]
    dsimp [x₀]; ring
  have hmin : ∀ x : ℝ, 0 < x →
      (3 / 2 : ℝ) * x₀ ≤
        (1 / ((2 : ℕ) : ℝ)) * (2 * (1 : ℝ) * x + (4 : ℝ) * (((1 : ℕ) : ℝ) / x) ^ (2 : ℝ)) := by
    intro x hx
    push_cast
    rw [Real.rpow_two, div_pow, one_pow]
    have hpoly : 3 * x₀ * x ^ 2 ≤ 2 * x ^ 3 + 4 := by
      nlinarith [sq_nonneg (x - x₀), hx₀_cube, mul_nonneg (sq_nonneg (x - x₀))
        (by linarith : 0 ≤ 2 * x + x₀)]
    have hclear : (3 / 2 : ℝ) * x₀ * x ^ 2 ≤
        (1 / 2 : ℝ) * (2 * 1 * x + 4 * (1 / x ^ 2)) * x ^ 2 := by
      rw [show (1 / 2 : ℝ) * (2 * 1 * x + 4 * (1 / x ^ 2)) * x ^ 2 = x ^ 3 + 2 by
        field_simp [hx.ne']; ring]
      linarith
    exact le_of_mul_le_mul_right hclear (sq_pos_of_pos hx)
  have hstrict : (1 / 2 : ℝ) * (2 * x₀ + 1 / x₀) < (3 / 2 : ℝ) * x₀ := by
    have hinv_lt : 1 / x₀ < x₀ := (div_lt_iff₀ hx₀_pos).mpr (by nlinarith)
    linarith
  rw [hprinted]
  exact ⟨fun x hx ↦ hstrict.trans_le (hmin x hx), hstrict.trans_le (le_ciInf fun x ↦ hmin x.1 x.2)⟩

/-! ### Counterexample 5: Section 5 AdamW `λ < U + 1/η` condition -/

private lemma hasAdamWSecondMomentBounds_zero {n : ℕ} (η β : ℕ → ℝ) (lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin 1) → Bool → ℝ} {μ L : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (hβ : ∀ t, 1 ≤ t → 0 ≤ β t ∧ β t ≤ 1)
    (S S' : Fin n → Bool) :
    HasAdamWSecondMomentBounds η β lam ε f (x₀, 0) S S' 0 (μ ^ 2) := by
  have hall : ∀ (S₀ : Fin n → Bool) (ω : ℕ → Fin n) (t : ℕ) (j : Fin 1),
      0 ≤ ((adamwTraj η β lam ε f (x₀, 0) S₀ ω t).2).ofLp j ∧
        ((adamwTraj η β lam ε f (x₀, 0) S₀ ω t).2).ofLp j ≤ μ ^ 2 := by
    intro S₀ ω t
    induction t with
    | zero => intro j; exact ⟨le_rfl, sq_nonneg μ⟩
    | succ t ih =>
      intro j
      obtain ⟨hβ0, hβ1⟩ := hβ (t + 1) (Nat.succ_le_succ (Nat.zero_le t))
      obtain ⟨hv0, hvB⟩ := ih j
      have hcoord : |(gradient (fun y ↦ f y (S₀ (ω t)))
          (adamwTraj η β lam ε f (x₀, 0) S₀ ω t).1).ofLp j| ≤ μ :=
        (PiLp.norm_apply_le _ j).trans (hf.norm_gradient_le _ _)
      have hsq : ((gradient (fun y ↦ f y (S₀ (ω t)))
          (adamwTraj η β lam ε f (x₀, 0) S₀ ω t).1).ofLp j) ^ 2 ≤ μ ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg hf.1])
      simp only [adamwTraj_succ, adamwStep_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vecSq_ofLp]
      refine ⟨add_nonneg (mul_nonneg hβ0 hv0) (mul_nonneg (sub_nonneg.mpr hβ1) (sq_nonneg _)), ?_⟩
      calc β (t + 1) * ((adamwTraj η β lam ε f (x₀, 0) S₀ ω t).2).ofLp j +
            (1 - β (t + 1)) * ((gradient (fun y ↦ f y (S₀ (ω t)))
              (adamwTraj η β lam ε f (x₀, 0) S₀ ω t).1).ofLp j) ^ 2
        _ ≤ β (t + 1) * μ ^ 2 + (1 - β (t + 1)) * μ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hvB hβ0)
              (mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hβ1))
        _ = μ ^ 2 := by ring
  exact ⟨le_rfl, sq_nonneg μ, fun ω t j _ ↦
    ⟨(hall S ω t j).1, (hall S ω t j).2, (hall S' ω t j).1, (hall S' ω t j).2⟩⟩

private lemma adamwTraj_scaledSinLoss_zero_all_false (η β : ℕ → ℝ) (lam ε A κ : ℝ)
    (ω : ℕ → Fin 2) :
    ∀ t : ℕ, adamwTraj η β lam ε (scaledSinLoss A κ) (0, 0) ![false, false] ω t = (0, 0)
  | 0 => rfl
  | t + 1 => by
    rw [adamwTraj_succ, adamwTraj_scaledSinLoss_zero_all_false η β lam ε A κ ω t, all_false_fin2,
      adamwStep_def]
    have hg : gradient (fun y ↦ scaledSinLoss A κ y false) 0 = 0 := by
      rw [gradient_scaledSinLoss]; simp [toVec1_zero]
    ext j <;> simp [hg]

private noncomputable def ce5X1Val : ℝ := -((4 / 5 : ℝ) / Real.sqrt (8110 / 901))

private lemma ce5X1Val_bounds : 8 / 31 < |ce5X1Val| ∧ |ce5X1Val| ≤ 4 / 15 := by
  dsimp [ce5X1Val]
  rw [abs_neg, abs_div, abs_of_pos (by norm_num), abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
  have hsq_ub : Real.sqrt (8110 / 901 : ℝ) < 31 / 10 :=
    (Real.sqrt_lt_sqrt (by positivity) (by norm_num)).trans_eq (Real.sqrt_sq (by positivity))
  have hsq_lb : (3 : ℝ) ≤ Real.sqrt (8110 / 901 : ℝ) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
  have h1 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4 / 5)
    (Real.sqrt_pos.mpr (by norm_num)) hsq_ub
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4 / 5)
    (by norm_num : (0 : ℝ) < 3) hsq_lb
  exact ⟨by linarith, by linarith⟩

private lemma ce5_unbounded_condParamDist :
    let f := scaledSinLoss (1 / 30) 30
    let η_sched : ℕ → ℝ := fun _ ↦ 4 / 5
    let β_sched : ℕ → ℝ := fun _ ↦ 900 / 901
    let traj := adamwTraj η_sched β_sched (25 / 4) 9 f (0, 0) ![false, false]
    let traj' := adamwTraj η_sched β_sched (25 / 4) 9 f (0, 0) ![true, false]
    ∀ C : ℝ, ∃ T : ℕ, C < condParamDist traj traj' 0 T := by
  intro f η_sched β_sched traj traj' C
  have hx1_lb : 8 / 31 < |ce5X1Val| := ce5X1Val_bounds.1
  have hexp_all1 : ∀ (k : ℕ) (ω : ℕ → Fin 2), ω 0 = 0 → (∀ s, 1 ≤ s → s < k + 1 → ω s = 1) →
      traj' ω (k + 1) =
        (toVec1 ((-4 : ℝ) ^ k * ce5X1Val), toVec1 ((900 / 901 : ℝ) ^ k * (1 / 901))) := by
    intro k
    induction k with
    | zero =>
      intro ω hω0 _
      have hg0 : gradient (fun y ↦ f y true) (toVec1 0) = toVec1 1 := by
        rw [gradient_scaledSinLoss]; simp
      have hst := adamwStep_toVec1 (v := 0) (4 / 5) (900 / 901) (25 / 4) 9 f true hg0
      have hrad : (900 / 901 : ℝ) * 0 + (1 - 900 / 901) * (1 : ℝ) ^ 2 + 9 = 8110 / 901 := by
        norm_num
      have hx0 : (1 - (4 / 5 : ℝ) * (25 / 4)) * 0 - 4 / 5 * (1 / Real.sqrt (8110 / 901)) =
          (-4 : ℝ) ^ 0 * ce5X1Val := by dsimp [ce5X1Val]; ring
      have hv0 : (900 / 901 : ℝ) * 0 + (1 - 900 / 901) * (1 : ℝ) ^ 2 =
          (900 / 901 : ℝ) ^ 0 * (1 / 901) := by norm_num
      rw [hrad, hx0, hv0] at hst
      simpa [traj', adamwTraj_succ, adamwTraj_zero, hω0, η_sched, β_sched, toVec1_zero] using hst
    | succ k ih =>
      intro ω hω0 hall
      have hprev := ih ω hω0 fun s hs1 hsk ↦ hall s hs1 (by omega)
      have hωk : ω (k + 1) = 1 := hall (k + 1) (by omega) (by omega)
      have hg0 : gradient (fun y ↦ f y false) (toVec1 ((-4 : ℝ) ^ k * ce5X1Val)) = toVec1 0 := by
        rw [gradient_scaledSinLoss]; simp
      change adamwStep (4 / 5) (900 / 901) (25 / 4) 9 f ((![true, false] : Fin 2 → Bool)
        (ω (k + 1))) (traj' ω (k + 1)) = _
      rw [hprev, hωk, Matrix.cons_val_one, Matrix.cons_val_zero,
        adamwStep_toVec1 _ _ _ _ _ _ hg0]
      refine Prod.ext (congrArg toVec1 ?_) (congrArg toVec1 ?_)
      · rw [zero_div, mul_zero, sub_zero, pow_succ']; ring
      · norm_num [pow_succ']; ring
  have huniv0 : zeroParamDistEvent traj traj' 0 = Set.univ := by
    ext ω; simp [mem_zeroParamDistEvent, paramDist_def, traj, traj']
  obtain ⟨k, hk⟩ := exists_nat_gt ((max C 0) * 8)
  refine ⟨k + 1, ?_⟩
  rw [condParamDist_def, huniv0, cond_univ]
  let u₀ : Fin (k + 1) → Fin 2 := fun i ↦ if i.val = 0 then 0 else 1
  let A := {ω : ℕ → Fin 2 | prefixProj (k + 1) ω = u₀}
  have hA_meas : MeasurableSet A :=
    (MeasurableSet.of_discrete : MeasurableSet ({u₀} : Set _)).preimage
      (measurable_prefixProj (k + 1))
  have hint := ((dependsOnPrefix_adamwTraj η_sched β_sched (25 / 4) 9 f (0, 0) ![false, false]
    (k + 1)).paramDist (dependsOnPrefix_adamwTraj η_sched β_sched (25 / 4) 9 f (0, 0) ![true, false]
    (k + 1))).integrable (aomIndexMeasure 2)
  have hpt : ∀ ω ∈ A, (4 : ℝ) ^ k * (8 / 31) ≤ paramDist traj traj' ω (k + 1) := by
    intro ω hω
    have hω0 : ω 0 = 0 := by simpa [u₀] using congrFun hω ⟨0, Nat.zero_lt_succ k⟩
    have hall : ∀ s, 1 ≤ s → s < k + 1 → ω s = 1 := fun s _ hsk ↦ by
      have hs0 : s ≠ 0 := by omega
      simpa [u₀, hs0] using congrFun hω ⟨s, hsk⟩
    have hSz := congrArg Prod.fst (adamwTraj_scaledSinLoss_zero_all_false η_sched β_sched (25 / 4) 9
      (1 / 30) 30 ω (k + 1))
    rw [paramDist_def, hSz, hexp_all1 k ω hω0 hall, zero_sub, norm_neg, norm_toVec1, abs_mul,
      abs_pow, show |(-4 : ℝ)| = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left hx1_lb.le (by positivity)
  have hlb : (4 / 31 : ℝ) * (2 : ℝ) ^ k ≤ ∫ ω, paramDist traj traj' ω (k + 1)
      ∂aomIndexMeasure 2 := by
    calc (4 / 31 : ℝ) * (2 : ℝ) ^ k
      _ = (1 / 2 : ℝ) ^ (k + 1) * ((4 : ℝ) ^ k * (8 / 31)) := by
          rw [pow_succ, show (1 / 2 : ℝ) ^ k * (1 / 2) * ((4 : ℝ) ^ k * (8 / 31)) =
            (4 / 31) * ((1 / 2 : ℝ) ^ k * (4 : ℝ) ^ k) by ring, ← mul_pow]
          norm_num
      _ = ∫ _ω in A, ((4 : ℝ) ^ k * (8 / 31)) ∂aomIndexMeasure 2 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_prefixProj_singleton (k + 1) u₀]
      _ ≤ ∫ ω in A, paramDist traj traj' ω (k + 1) ∂aomIndexMeasure 2 :=
          setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn hA_meas hpt
      _ ≤ ∫ ω, paramDist traj traj' ω (k + 1) ∂aomIndexMeasure 2 :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun ω ↦ by
            simp only [Pi.zero_apply, paramDist_def]; exact norm_nonneg _)
  have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
  linarith [le_max_left C 0, le_max_right C 0]

/-- When `1 - \eta \lambda < 0 < 1 - \eta(\lambda - U)` and the printed Frobenius norm bound
`(1 - \eta(\lambda - U))^2 + \eta^2 V^2 + (1 - \beta)^2 W^2 + \beta^2 < 1` holds on a genuine
one-dimensional `adamwTraj` instance satisfying all standing assumptions, both (i) the printed
one-step AdamW parameter recurrence with factor `(1 - \eta \lambda)` (as opposed to
`|1 - \eta \lambda|`) fails at `t₀ = 0, t = 1` and (ii) `condParamDist` grows unboundedly as
`T \to \infty`, refuting iteration-independent stability without `\lambda \le 1 / \eta`. -/
theorem counterexample_adamw_weight_decay_range :
    ∃ (n : ℕ) (η β lam ε μ L M lam1 lam2 : ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → Bool → ℝ)
      (init : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (S S' : Fin n → Bool) (iStar : Fin n),
      let η_sched : ℕ → ℝ := fun _ ↦ η
      let β_sched : ℕ → ℝ := fun _ ↦ β
      let traj := adamwTraj η_sched β_sched lam ε f init S
      let traj' := adamwTraj η_sched β_sched lam ε f init S'
      let U : ℝ := (1 - 1 / (n : ℝ)) * (L / Real.sqrt (lam1 + ε)) *
        (1 + μ * L * (1 - β) / (lam1 + ε))
      let V : ℝ := (1 - 1 / (n : ℝ)) * (μ * β / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε)))
      let W : ℝ := (1 - 1 / (n : ℝ)) * 2 * L * μ
      0 < n ∧ 0 < η ∧ η < 1 ∧ 0 < β ∧ β < 1 ∧ 0 < lam ∧ 0 < ε ∧ 0 < lam1 + ε ∧ 0 < μ ∧ 0 < L ∧
      IsSmoothLipschitzLoss f μ L ∧
      IsBoundedLoss f M ∧
      HasAdamWSecondMomentBounds η_sched β_sched lam ε f init S S' lam1 lam2 ∧
      DifferAtOne S S' iStar ∧
      (1 - β) ^ 2 * W ^ 2 + β ^ 2 < 1 ∧
      η ^ 2 * V ^ 2 + (1 - β) ^ 2 * W ^ 2 + β ^ 2 < 1 ∧
      0 < 1 - η * (lam - U) ∧ lam < U + 1 / η ∧
      U + (1 - Real.sqrt (1 - η ^ 2 * V ^ 2 - (1 - β) ^ 2 * W ^ 2 - β ^ 2)) / η < lam ∧
      (1 - η * (lam - U)) ^ 2 + η ^ 2 * V ^ 2 + (1 - β) ^ 2 * W ^ 2 + β ^ 2 < 1 ∧
      (1 - η * lam) * condParamDist traj traj' 0 1 +
          η * U * condParamDist traj traj' 0 1 +
          η * V * condSecondMomentDist traj traj' 0 1 +
          η * (1 / (n : ℝ)) * (2 / Real.sqrt (lam1 + ε) * μ) <
        condParamDist traj traj' 0 2 ∧
      (∀ C : ℝ, ∃ T : ℕ, C < condParamDist traj traj' 0 T) := by
  let f := scaledSinLoss (1 / 30) 30
  let η : ℝ := 4 / 5
  let β : ℝ := 900 / 901
  let lam : ℝ := 25 / 4
  let ε : ℝ := 9
  let η_sched : ℕ → ℝ := fun _ ↦ η
  let β_sched : ℕ → ℝ := fun _ ↦ β
  let init : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (0, 0)
  let S : Fin 2 → Bool := ![false, false]
  let S' : Fin 2 → Bool := ![true, false]
  let traj := adamwTraj η_sched β_sched lam ε f init S
  let traj' := adamwTraj η_sched β_sched lam ε f init S'
  let U : ℝ := (1 - 1 / ((2 : ℕ) : ℝ)) * (30 / Real.sqrt (0 + ε)) *
    (1 + 1 * 30 * (1 - β) / (0 + ε))
  let V : ℝ := (1 - 1 / ((2 : ℕ) : ℝ)) * (1 * β / (2 * Real.sqrt (0 + ε) * (0 + ε)))
  let W : ℝ := (1 - 1 / ((2 : ℕ) : ℝ)) * 2 * 30 * 1
  have hf_lip : IsSmoothLipschitzLoss f 1 30 :=
    isSmoothLipschitzLoss_scaledSinLoss (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf_bdd : IsBoundedLoss f 1 :=
    isBoundedLoss_scaledSinLoss (by norm_num) zero_lt_one (by norm_num)
  have hbnd : HasAdamWSecondMomentBounds η_sched β_sched lam ε f init S S' 0 1 := by
    convert hasAdamWSecondMomentBounds_zero η_sched β_sched lam ε hf_lip 0
      (fun _ _ ↦ ⟨by norm_num [β_sched, β], by norm_num [β_sched, β]⟩) S S' using 1
    norm_num
  have hs9 : Real.sqrt (0 + ε) = 3 := sqrt_eq_of_sq (by norm_num) (by norm_num [ε])
  have hU_val : U = 13565 / 2703 := by dsimp [U]; rw [hs9]; norm_num [ε, β]
  have hV_val : V = 25 / 2703 := by dsimp [V]; rw [hs9]; norm_num [ε, β]
  have hW_val : W = 30 := by norm_num [W]
  have hfrob : (1 - η * (lam - U)) ^ 2 + η ^ 2 * V ^ 2 + (1 - β) ^ 2 * W ^ 2 + β ^ 2 < 1 := by
    rw [hU_val, hV_val, hW_val]; norm_num [η, β, lam]
  have hlam_lb : U + (1 - Real.sqrt (1 - η ^ 2 * V ^ 2 - (1 - β) ^ 2 * W ^ 2 - β ^ 2)) / η <
      lam := by
    have hc1_pos : 0 < 1 - η * (lam - U) := by rw [hU_val]; norm_num [η, lam]
    have hlt_sqrt : 1 - η * (lam - U) <
        Real.sqrt (1 - η ^ 2 * V ^ 2 - (1 - β) ^ 2 * W ^ 2 - β ^ 2) :=
      (Real.lt_sqrt hc1_pos.le).mpr (by linarith)
    dsimp only [η] at hlt_sqrt ⊢; linarith
  have hcond0 : (aomIndexMeasure 2)[|zeroParamDistEvent traj traj' 0] = aomIndexMeasure 2 := by
    have huniv0 : zeroParamDistEvent traj traj' 0 = Set.univ := by
      ext ω; simp [mem_zeroParamDistEvent, paramDist_def, traj, traj']
    rw [huniv0, cond_univ]
  obtain ⟨hx1_lb, hx1_ub⟩ := ce5X1Val_bounds
  have hstep1_0 : ∀ ω : ℕ → Fin 2, ω 0 = 0 →
      traj' ω 1 = (toVec1 ce5X1Val, toVec1 (1 / 901)) := fun ω hω0 ↦ by
    have hg0 : gradient (fun y ↦ f y true) (toVec1 0) = toVec1 1 := by
      rw [gradient_scaledSinLoss]; simp
    have hst := adamwStep_toVec1 (v := 0) η β lam ε f true hg0
    have hrad : β * 0 + (1 - β) * (1 : ℝ) ^ 2 + ε = 8110 / 901 := by norm_num [β, ε]
    have hx0 : (1 - η * lam) * 0 - η * (1 / Real.sqrt (8110 / 901)) = ce5X1Val := by
      dsimp [ce5X1Val, η]; ring
    have hv0 : β * 0 + (1 - β) * (1 : ℝ) ^ 2 = 1 / 901 := by norm_num [β]
    rw [hrad, hx0, hv0] at hst
    simpa [traj', adamwTraj_succ, adamwTraj_zero, hω0, S', init, η_sched, β_sched,
      toVec1_zero] using hst
  have hstep1_1 : ∀ ω : ℕ → Fin 2, ω 0 = 1 → traj' ω 1 = (0, 0) := fun ω hω0 ↦ by
    have hg0 : gradient (fun y ↦ f y false) 0 = 0 := by
      rw [gradient_scaledSinLoss]; simp [toVec1_zero]
    ext j <;> simp [traj', adamwTraj_succ, adamwTraj_zero, hω0, S', adamwStep_def, init, hg0]
  have hDelta1_ub : condParamDist traj traj' 0 1 ≤ 2 / 15 := by
    rw [condParamDist_def, hcond0]
    let G : Fin 2 → ℝ := fun i ↦ if i = 0 then |ce5X1Val| else 0
    have hcongr : ∀ ω, paramDist traj traj' ω 1 = G (ω 0) := fun ω ↦ by
      rw [paramDist_def, congrArg Prod.fst (adamwTraj_scaledSinLoss_zero_all_false η_sched β_sched
        lam ε (1 / 30) 30 ω 1), zero_sub, norm_neg]
      rcases Fin.eq_zero_or_eq_succ (ω 0) with h0 | ⟨k, hk⟩
      · rw [hstep1_0 ω h0, norm_toVec1]; simp [G, h0]
      · have h1 : ω 0 = 1 := by fin_cases k; exact hk
        rw [hstep1_1 ω h1, norm_zero, h1]; simp [G]
    rw [integral_congr_ae (ae_of_all _ hcongr), integral_eval_zero_fin2]
    have hG : G 0 = |ce5X1Val| ∧ G 1 = 0 := ⟨rfl, rfl⟩
    rw [hG.1, hG.2]; linarith
  have hSigma1_eq : condSecondMomentDist traj traj' 0 1 = 1 / 1802 := by
    rw [condSecondMomentDist_def, hcond0]
    let G : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 901 else 0
    have hcongr : ∀ ω, secondMomentDist traj traj' ω 1 = G (ω 0) := fun ω ↦ by
      rw [secondMomentDist_def, congrArg Prod.snd (adamwTraj_scaledSinLoss_zero_all_false η_sched
        β_sched lam ε (1 / 30) 30 ω 1), zero_sub, norm_neg]
      rcases Fin.eq_zero_or_eq_succ (ω 0) with h0 | ⟨k, hk⟩
      · rw [hstep1_0 ω h0, norm_toVec1, h0]; dsimp [G]; norm_num
      · have h1 : ω 0 = 1 := by fin_cases k; exact hk
        rw [hstep1_1 ω h1, norm_zero, h1]; rfl
    rw [integral_congr_ae (ae_of_all _ hcongr), integral_eval_zero_fin2]
    have hG : G 0 = 1 / 901 ∧ G 1 = 0 := ⟨rfl, rfl⟩
    rw [hG.1, hG.2]; norm_num
  have hDelta2_gt : 209 / 465 < condParamDist traj traj' 0 2 := by
    rw [condParamDist_def, hcond0]
    let g00 := (gradient (fun y ↦ f y true) (toVec1 ce5X1Val)).ofLp 0
    let v2_00 := β * (1 / 901) + (1 - β) * g00 ^ 2
    let x2_00 := -4 * ce5X1Val - η * (g00 / Real.sqrt (v2_00 + ε))
    let G : Fin 2 → Fin 2 → ℝ := fun i j ↦
      if i = 0 then (if j = 0 then |x2_00| else 4 * |ce5X1Val|) else 0
    have hpt : ∀ ω, G (ω 0) (ω 1) ≤ paramDist traj traj' ω 2 := fun ω ↦ by
      rw [paramDist_def, congrArg Prod.fst (adamwTraj_scaledSinLoss_zero_all_false η_sched β_sched
        lam ε (1 / 30) 30 ω 2), zero_sub, norm_neg, norm_fin1_eq_abs]
      rcases Fin.eq_zero_or_eq_succ (ω 0) with h0 | ⟨k0, hk0⟩
      · rcases Fin.eq_zero_or_eq_succ (ω 1) with h1 | ⟨k1, hk1⟩
        · have hg00 : gradient (fun y ↦ f y true) (toVec1 ce5X1Val) = toVec1 g00 := by
            ext j; fin_cases j; rfl
          have hst := congrArg Prod.fst (adamwStep_toVec1 (v := 1 / 901) η β lam ε f true hg00)
          change G (ω 0) (ω 1) ≤
            |(adamwStep η β lam ε f (S' (ω 1)) (traj' ω 1)).1.ofLp 0|
          rw [hstep1_0 ω h0, h0, h1, show S' 0 = true from rfl, hst, toVec1_ofLp,
            show 1 - η * lam = -4 by norm_num [η, lam]]
          exact le_rfl
        · have hw1 : ω 1 = 1 := by fin_cases k1; exact hk1
          have hgf : gradient (fun y ↦ f y false) (toVec1 ce5X1Val) = toVec1 0 := by
            rw [gradient_scaledSinLoss]; simp
          have hst := congrArg Prod.fst (adamwStep_toVec1 (v := 1 / 901) η β lam ε f false hgf)
          change G (ω 0) (ω 1) ≤
            |(adamwStep η β lam ε f (S' (ω 1)) (traj' ω 1)).1.ofLp 0|
          rw [hstep1_0 ω h0, h0, hw1, show S' 1 = false from rfl, hst, toVec1_ofLp,
            show 1 - η * lam = -4 by norm_num [η, lam], zero_div, mul_zero, sub_zero, abs_mul]
          dsimp [G]; norm_num
      · have hw0 : ω 0 = 1 := by fin_cases k0; exact hk0
        rw [hw0]; exact abs_nonneg _
    have hG_dep : DependsOnPrefix 2 (fun ω ↦ G (ω 0) (ω 1)) :=
      (dependsOnPrefix_eval (by omega : 0 < 2)).comp₂ G (dependsOnPrefix_eval (by omega : 1 < 2))
    have hmono := integral_mono (hG_dep.integrable (aomIndexMeasure 2))
      (((dependsOnPrefix_adamwTraj η_sched β_sched lam ε f init S 2).paramDist
        (dependsOnPrefix_adamwTraj η_sched β_sched lam ε f init S' 2)).integrable
        (aomIndexMeasure 2)) hpt
    rw [integral_eval_zero_one_fin2] at hmono
    have hx2_lb : 356 / 465 < |x2_00| := by
      have hg_le1 : |g00| ≤ 1 :=
        (PiLp.norm_apply_le _ 0).trans (hf_lip.norm_gradient_le true (toVec1 ce5X1Val))
      have hsq_ge : (3 : ℝ) ≤ Real.sqrt (v2_00 + ε) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_le_sqrt (by dsimp [v2_00, β, ε]; nlinarith [sq_nonneg g00])
      have hstep_le : |η * (g00 / Real.sqrt (v2_00 + ε))| ≤ 4 / 15 := by
        rw [abs_mul, abs_of_pos (by norm_num [η] : 0 < η), abs_div,
          abs_of_pos ((by norm_num : (0 : ℝ) < 3).trans_le hsq_ge)]
        exact (mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one hg_le1 (by norm_num) hsq_ge)
          (by norm_num [η])).trans_eq (by norm_num [η])
      have hrev := abs_sub_abs_le_abs_sub (-4 * ce5X1Val) (η * (g00 / Real.sqrt (v2_00 + ε)))
      have h4 : |-4 * ce5X1Val| = 4 * |ce5X1Val| := by rw [abs_mul]; norm_num
      linarith
    have hG_vals : G 0 0 = |x2_00| ∧ G 0 1 = 4 * |ce5X1Val| ∧ G 1 0 = 0 ∧ G 1 1 = 0 :=
      ⟨rfl, rfl, rfl, rfl⟩
    rw [hG_vals.1, hG_vals.2.1, hG_vals.2.2.1, hG_vals.2.2.2] at hmono
    linarith
  refine ⟨2, η, β, lam, ε, 1, 30, 1, 0, 1, f, init, S, S', 0, two_pos,
    by norm_num [η], by norm_num [η], by norm_num [β], by norm_num [β], by norm_num [lam],
    by norm_num [ε], by norm_num [ε], zero_lt_one, by norm_num, hf_lip, hf_bdd, hbnd,
    differAtOne_bool_pair false true false, by norm_num [β],
    by rw [hs9]; norm_num [η, β, ε], by rw [hs9]; norm_num [η, β, lam, ε],
    by rw [hs9]; norm_num [η, β, lam, ε], hlam_lb, hfrob, ?_, ce5_unbounded_condParamDist⟩
  have hrhs_thm5 : (1 - η * lam) * condParamDist traj traj' 0 1 +
      η * U * condParamDist traj traj' 0 1 + η * V * condSecondMomentDist traj traj' 0 1 +
      η * (1 / ((2 : ℕ) : ℝ)) * (2 / Real.sqrt (0 + ε) * 1) ≤ 9813842 / 36531045 := by
    have hcoeff : (1 - η * lam) * condParamDist traj traj' 0 1 +
        η * U * condParamDist traj traj' 0 1 = (40 / 2703 : ℝ) * condParamDist traj traj' 0 1 := by
      rw [hU_val]; dsimp [η, lam]; ring
    rw [hcoeff, hV_val, hSigma1_eq, hs9]; push_cast; dsimp [η]; linarith
  exact (hrhs_thm5.trans_lt (by norm_num : (9813842 / 36531045 : ℝ) < 209 / 465)).trans hDelta2_gt

end Papers.arxiv_2211_03970
