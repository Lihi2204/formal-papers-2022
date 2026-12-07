module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei N. Soklakov, "Information Geometry
   of Risks and Returns", arXiv:2206.08753 (v3), https://arxiv.org/abs/2206.08753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08753.Basic
public import Papers.arxiv_2206_08753.Geometry
public import Papers.arxiv_2206_08753.Hedging
public import Papers.arxiv_2206_08753.Duality
public import Papers.arxiv_2206_08753.RiskRecycling
public import Papers.arxiv_2206_08753.PartiallyHedged
public import Papers.arxiv_2206_08753.CRRA

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Non-Degenerate Intended-Domain Witnesses

Unconditional non-degenerate joint-hypothesis witnesses in Lean 4 under standard Lean axioms for
the variational, geometric, hedging, duality, risk-recycling, partially hedged optimization, CRRA,
and Euler–Lagrange necessity theorems of Andrei N. Soklakov, *Information Geometry of Risks and
Returns* (`arXiv:2206.08753v3`).

## Main declarations

- `witness_parametricSensitivity_scoreProduct`, `witness_geometry`, `witness_cProjection`,
  `witness_pureHedging_duality_and_riskRecycling`, `witness_partiallyHedged_discrete`,
  `witness_partiallyHedged_elasticity`, `witness_crra`, `witness_lagrange_necessity`,
  `witness_pureHedge_value_envelope`, `witness_eGeodesic_rra_and_riskNeutral`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2206_08753

section Helpers

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ x, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private noncomputable def unif3 : Measure (Fin 3) :=
  (Measure.count : Measure (Fin 3)).withDensity (fun _ ↦ ENNReal.ofReal (1 / 3))

private lemma unif3_singleton (i : Fin 3) : unif3 {i} = (1 / 3 : ℝ≥0∞) := by
  rw [unif3, withDensity_apply _ (measurableSet_singleton i), Measure.restrict_singleton,
    Measure.count_singleton, one_smul, lintegral_dirac,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma unif3_dirac : unif3 = ((1 / 3 : ℝ≥0∞) • Measure.dirac 0) +
    ((1 / 3 : ℝ≥0∞) • Measure.dirac 1) + ((1 / 3 : ℝ≥0∞) • Measure.dirac 2) :=
  Measure.ext_of_singleton (forall_fin3 (by simp [unif3_singleton])
    (by simp [unif3_singleton]) (by simp [unif3_singleton]))

private lemma prob_unif3 : IsProbabilityMeasure unif3 := ⟨by
  rw [unif3_dirac]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [show (1 / 3 : ℝ≥0∞) + 1 / 3 + 1 / 3 = (3 : ℝ≥0∞) * (1 / 3) by ring,
    ENNReal.mul_div_cancel (by simp) (by simp)]⟩

private lemma int_unif3 (g : Fin 3 → ℝ) : ∫ x, g x ∂unif3 = (g 0 + g 1 + g 2) / 3 := by
  have hi : ∀ i : Fin 3, Integrable g ((1 / 3 : ℝ≥0∞) • Measure.dirac i) := fun _ ↦
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [unif3_dirac, integral_add_measure ((hi 0).add_measure (hi 1)) (hi 2),
    integral_add_measure (hi 0) (hi 1), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; ring

private lemma ae_unif3 {P : Fin 3 → Prop} (h : ∀ᵐ x ∂unif3, P x) (i : Fin 3) : P i := by
  by_contra hi
  exact not_lt_of_ge ((ae_iff.mp h) ▸ measure_mono (Set.singleton_subset_iff.mpr hi))
    (by rw [unif3_singleton]; simp)

private def v3 (a b c : ℝ) (x : Fin 3) : ℝ :=
  if x = 0 then a else if x = 1 then b else c

private lemma v3_0 (a b c : ℝ) : v3 a b c 0 = a := rfl
private lemma v3_1 (a b c : ℝ) : v3 a b c 1 = b := rfl
private lemma v3_2 (a b c : ℝ) : v3 a b c 2 = c := rfl

private lemma all_v3 {a b c : ℝ} {P : ℝ → Prop} (ha : P a) (hb : P b) (hc : P c) :
    ∀ x, P (v3 a b c x) :=
  forall_fin3 (by rw [v3_0]; exact ha) (by rw [v3_1]; exact hb) (by rw [v3_2]; exact hc)

private lemma ae_v3 {a b c : ℝ} {P : ℝ → Prop} (ha : P a) (hb : P b) (hc : P c) :
    ∀ᵐ x ∂unif3, P (v3 a b c x) := ae_of_all _ (all_v3 ha hb hc)

private lemma price_v3 {a b c : ℝ} (h : a + b + c = 3) : price unif3 (v3 a b c) = 1 := by
  rw [price_apply, int_unif3, v3_0, v3_1, v3_2, h]; norm_num

private noncomputable def S3 : Fin 3 → ℝ := v3 (3 / 7) (6 / 7) (12 / 7)
private noncomputable def H3p : Fin 3 → ℝ := v3 (1 / 2) 1 (3 / 2)
private noncomputable def H3n : Fin 3 → ℝ := v3 (3 / 2) 1 (1 / 2)
private noncomputable def H3a : Fin 3 → ℝ := v3 (3 / 4) (1 / 2) (7 / 4)

private lemma log_S3_0 : Real.log (S3 0) = Real.log (6 / 7) - Real.log 2 := by
  rw [show S3 0 = (6 / 7) / 2 by norm_num [S3, v3], Real.log_div (by norm_num) (by norm_num)]

private lemma log_S3_1 : Real.log (S3 1) = Real.log (6 / 7) := by simp [S3, v3]

private lemma log_S3_2 : Real.log (S3 2) = Real.log (6 / 7) + Real.log 2 := by
  rw [show S3 2 = (6 / 7) * 2 by norm_num [S3, v3], Real.log_mul (by norm_num) (by norm_num)]

private lemma risk_v3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 3) :
    specificRisk unif3 S3 (v3 a b c) = ((c - a) / 3) * Real.log 2 := by
  have := prob_unif3; have hc' : c = 3 - a - b := by linarith
  rw [specificRisk_apply, distRisk_apply, integral_impliedMeasure unif3
    Measurable.of_discrete.aemeasurable (ae_v3 ha hb hc), price_v3 hs, div_one,
    int_unif3, int_unif3, v3_0, v3_1, v3_2, log_S3_0, log_S3_1, log_S3_2, hc']
  ring

private lemma deriv_sq1 (y : ℝ) : deriv (fun t : ℝ ↦ (t - 1) ^ 2) y = 2 * (y - 1) := by
  have h : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (y - 1) ^ 1 * 1) y :=
    ((hasDerivAt_id y).sub_const 1).pow 2
  rw [h.deriv]; ring

private lemma mono_sq1 :
    StrictMonoOn (deriv fun t : ℝ ↦ (t - 1) ^ 2) (Set.Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ by
  rw [deriv_sq1, deriv_sq1]; linarith

private lemma diffOn_sq1 : DifferentiableOn ℝ (fun t : ℝ ↦ (t - 1) ^ 2) (Set.Ioi (0 : ℝ)) :=
  fun y _ ↦ (((hasDerivAt_id y).sub_const 1).pow 2).differentiableAt.differentiableWithinAt

private lemma cvx_sq1 : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ (t - 1) ^ 2) :=
  (StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) diffOn_sq1.continuousOn
    fun _ hx _ hy h ↦ mono_sq1 (interior_subset hx) (interior_subset hy) h).convexOn

private lemma diffOn_log_Ioi : DifferentiableOn ℝ Real.log (Set.Ioi (0 : ℝ)) :=
  fun _ hy ↦ (Real.hasDerivAt_log (ne_of_gt hy)).differentiableAt.differentiableWithinAt

private lemma hEL_H3 (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∀ᵐ x ∂unif3, deriv (fun t : ℝ ↦ (t - 1) ^ 2) ((if s = 1 then H3p else H3n) x) =
      (-s * Real.log (6 / 7) / Real.log 2) + (s / Real.log 2) * Real.log (S3 x) := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  refine ae_of_all _ (forall_fin3 ?_ ?_ ?_) <;> rw [deriv_sq1] <;> rcases hs with rfl | rfl
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), H3p, v3_0, log_S3_0]; field_simp [hl2]; ring
  · rw [ite_eq_right_iff.mpr (by norm_num), H3n, v3_0, log_S3_0]; field_simp [hl2]; ring
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), H3p, v3_1, log_S3_1]; field_simp [hl2]; ring
  · rw [ite_eq_right_iff.mpr (by norm_num), H3n, v3_1, log_S3_1]; field_simp [hl2]; ring
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), H3p, v3_2, log_S3_2]; field_simp [hl2]; ring
  · rw [ite_eq_right_iff.mpr (by norm_num), H3n, v3_2, log_S3_2]; field_simp [hl2]; ring

end Helpers

/-! ### 1. Parametric Sensitivity and Score Product (`Basic.lean`) -/

/-- Bernoulli-tilt witness on `Bool` instantiating
`specificRisk_scoreProduct_eq_specificSensitivity` and `tendsto_crraProduct_scoreProduct`. -/
theorem witness_parametricSensitivity_scoreProduct :
    ∃ (p : ℝ → Bool → ℝ) (F : Bool → ℝ), F true ≠ F false ∧
      specificRisk (marketMeasure Measure.count p 0) (scoreProduct Measure.count p 0) F ≠ 0 ∧
      specificRisk (marketMeasure Measure.count p 0) (scoreProduct Measure.count p 0) F =
        deriv (fun s ↦ price (marketMeasure Measure.count p s) F) 0 /
          price (marketMeasure Measure.count p 0) F ∧
      Tendsto (fun ε ↦ crraProduct Measure.count p 0 ε ε true) (𝓝[≠] 0)
        (𝓝 (scoreProduct Measure.count p 0 true)) := by
  let p : ℝ → Bool → ℝ := fun s b ↦
    if b then Real.exp s / (Real.exp s + 1) else 1 / (Real.exp s + 1)
  let F : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
  have hcb : (Measure.count : Measure Bool) = Measure.dirac true + Measure.dirac false :=
    Measure.ext_of_singleton fun x ↦ by cases x <;> simp
  have : IsFiniteMeasure (Measure.count : Measure Bool) := ⟨by rw [hcb]; simp⟩
  have hint : ∀ g : Bool → ℝ, ∫ x, g x ∂(Measure.count : Measure Bool) = g true + g false :=
    fun g ↦ by rw [hcb, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  have hp_pos : ∀ s b, 0 < p s b := fun s b ↦ by cases b <;> dsimp [p] <;> positivity
  have hp_hd : ∀ s b, HasDerivAt (fun t ↦ p t b)
      (if b then Real.exp s / (Real.exp s + 1) ^ 2 else -Real.exp s / (Real.exp s + 1) ^ 2) s := by
    intro s b; have hden : Real.exp s + 1 ≠ 0 := by positivity
    cases b
    · convert ((Real.hasDerivAt_exp s).add_const 1).inv hden using 1
      · ext t; simp [p]
      · simp [neg_div]
    · convert (Real.hasDerivAt_exp s).div ((Real.hasDerivAt_exp s).add_const 1) hden using 1
      · ext t; simp [p]
      · simp only [↓reduceIte]; ring
  have hp_one : ∀ s, ∫ x, p s x ∂(Measure.count : Measure Bool) = 1 := fun s ↦ by
    rw [hint]; dsimp [p]; have hden : Real.exp s + 1 ≠ 0 := by positivity
    field_simp [hden]
  have : IsProbabilityMeasure (marketMeasure Measure.count p 0) :=
    isProbabilityMeasure_marketMeasure Measure.count p 0
      (ae_of_all _ fun x ↦ (hp_pos 0 x).le) (hp_one 0)
  have hps : ∀ s, price (marketMeasure Measure.count p s) F = 1 / 2 + p s true := fun s ↦ by
    rw [price_apply, integral_marketMeasure Measure.count p s
      Measurable.of_discrete.aemeasurable (ae_of_all _ fun x ↦ (hp_pos s x).le), hint]
    dsimp [p, F]; have hden : Real.exp s + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hFp0 : price (marketMeasure Measure.count p 0) F = 1 := by rw [hps 0]; simp [p]; norm_num
  have hdp0 : deriv (fun s ↦ price (marketMeasure Measure.count p s) F) 0 = 1 / 4 := by
    rw [show (fun s ↦ price (marketMeasure Measure.count p s) F) = fun s ↦ 1 / 2 + p s true from
      funext hps, ((hp_hd 0 true).const_add (1 / 2 : ℝ)).deriv]; simp [Real.exp_zero]; norm_num
  have h_eq : specificRisk (marketMeasure Measure.count p 0) (scoreProduct Measure.count p 0) F =
      deriv (fun s ↦ price (marketMeasure Measure.count p s) F) 0 /
        price (marketMeasure Measure.count p 0) F := by
    have : IsProbabilityMeasure (impliedMeasure (marketMeasure Measure.count p 0) F) :=
      isProbabilityMeasure_impliedMeasure _ (ae_of_all _ fun x ↦ by cases x <;> norm_num [F])
        (by rw [hFp0]; norm_num)
    refine specificRisk_scoreProduct_eq_specificSensitivity (u := Set.univ) (bound := fun _ ↦ 1)
      Filter.univ_mem (Eventually.of_forall fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
      (ae_of_all _ fun x s _ ↦ (hp_pos s x).le)
      (ae_of_all _ fun x s _ ↦ (hp_hd s x).differentiableAt)
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun x s _ ↦ ?_)
      Integrable.of_finite (Eventually.of_forall hp_one) Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by cases x <;> norm_num [F]) Integrable.of_finite Integrable.of_finite
      (by rw [hFp0]; norm_num) Integrable.of_finite Integrable.of_finite
    rw [(hp_hd s x).deriv]
    have hsq : Real.exp s ≤ (Real.exp s + 1) ^ 2 := by nlinarith [Real.exp_pos s]
    cases x <;> simp only [↓reduceIte, Bool.false_eq_true, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (Real.exp_pos s), abs_of_pos (by positivity : (0 : ℝ) < (Real.exp s + 1) ^ 2)] <;>
      exact (div_le_one (by positivity)).mpr hsq
  refine ⟨p, F, by norm_num [F], by rw [h_eq, hdp0, hFp0]; norm_num, h_eq, ?_⟩
  refine tendsto_crraProduct_scoreProduct true
    (Eventually.of_forall fun _ ↦ Measurable.of_discrete.aemeasurable)
    (Eventually.of_forall fun s ↦ ae_of_all _ fun x ↦ (hp_pos s x).le)
    (ae_of_all _ fun x ↦ (hp_hd 0 x).differentiableAt) (hp_pos 0 true)
      (hp_hd 0 true).differentiableAt
    (bound := fun _ ↦ Real.exp 1) ?_ Integrable.of_finite
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := hε; have hden : 0 < Real.exp ε + 1 := by positivity
  have hlog : Real.log (2 / (Real.exp ε + 1)) / ε ≤ 0 := by
    rcases lt_or_gt_of_ne hε0 with hn | hp
    · exact div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg ((one_le_div hden).mpr
        (by linarith [Real.exp_lt_one_iff.mpr hn]))) hn.le
    · exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by positivity)
        ((div_le_one hden).mpr (by linarith [Real.one_lt_exp_iff.mpr hp]))) hp.le
  refine ae_of_all _ fun y ↦ ?_; cases y
  · rw [show p (0 + ε) false / p 0 false = 2 / (Real.exp ε + 1) by simp [p, Real.exp_zero]; ring,
      Real.rpow_def_of_pos (by positivity), mul_one_div]; exact Real.exp_le_exp.mpr (by linarith)
  · rw [show p (0 + ε) true / p 0 true = Real.exp ε * (2 / (Real.exp ε + 1)) by
        simp [p, Real.exp_zero]; ring,
      Real.rpow_def_of_pos (by positivity), Real.log_mul (Real.exp_pos ε).ne' (by positivity),
      Real.log_exp, add_mul, mul_one_div_cancel hε0, mul_one_div]
    exact Real.exp_le_exp.mpr (by linarith)

/-! ### 2. Information Geometry, Geodesics, and Iso-Risk Orthogonality (`Geometry.lean`) -/

/-- Non-degenerate `Fin 3` witness instantiating `specificRisk_eq_klDiv_pythagorean`,
`dualInner_eq_specificRisk`, `distRisk_eGeodesic_eq_intervalIntegral_variance`,
`strictMonoOn_distRisk_eGeodesic`, and `dualInner_eGeodesic_isoRisk_eq_zero`. -/
theorem witness_geometry :
    ∃ (m : Measure (Fin 3)) (_ : IsProbabilityMeasure m) (S Fp Fn : Fin 3 → ℝ)
      (β_F : Measure (Fin 3)) (r : ℝ),
      S 0 ≠ S 2 ∧ ¬ (S =ᵐ[m] fun _ ↦ 1) ∧ Fp 0 ≠ Fp 2 ∧ Fn 0 ≠ Fn 2 ∧
      price m S = 1 ∧ price m Fp = 1 ∧ price m Fn = 1 ∧
      0 < specificRisk m S Fp ∧ specificRisk m S Fn < 0 ∧
      specificRisk m S Fp = (klDiv (impliedMeasure m Fp) m).toReal +
        (klDiv m (impliedMeasure m S)).toReal -
          (klDiv (impliedMeasure m Fp) (impliedMeasure m S)).toReal ∧
      dualInner m (impliedMeasure m Fp) (impliedMeasure m S) = specificRisk m S Fp ∧
      distRisk m S (eGeodesic m S 1) = ∫ τ in (0 : ℝ)..1,
        ProbabilityTheory.variance (fun x ↦ Real.log (S x)) (eGeodesic m S τ) ∧
      StrictMonoOn (fun τ ↦ distRisk m S (eGeodesic m S τ))
        (interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m)) ∧
      0 < r ∧ β_F ≠ eGeodesic m S 1 ∧ β_F ∈ isoRiskSurface m S r ∧
      dualInner (eGeodesic m S 1) β_F (impliedMeasure m S) = 0 ∧
      dualInner (eGeodesic m S 1) β_F m = 0 := by
  have := prob_unif3
  let Fiso : Fin 3 → ℝ := v3 (9 / 14) (3 / 7) (27 / 14)
  have hS : ∀ x, 0 < S3 x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hFp : ∀ x, 0 < H3p x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hFi : ∀ x, 0 ≤ Fiso x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have pS : price unif3 S3 = 1 := price_v3 (by norm_num)
  have pFp : price unif3 H3p = 1 := price_v3 (by norm_num)
  have pFi : price unif3 Fiso = 1 := price_v3 (by norm_num)
  have : IsProbabilityMeasure (impliedMeasure unif3 H3p) :=
    isProbabilityMeasure_impliedMeasure unif3 (ae_of_all _ fun x ↦ (hFp x).le)
      (by rw [pFp]; norm_num)
  have : IsProbabilityMeasure (impliedMeasure unif3 Fiso) :=
    isProbabilityMeasure_impliedMeasure unif3 (ae_of_all _ hFi) (by rw [pFi]; norm_num)
  have he1 := eGeodesic_one unif3 (ae_of_all _ hS)
  have hrS3 : specificRisk unif3 S3 S3 = (3 / 7 : ℝ) * Real.log 2 := by
    have h := risk_v3 (a := 3 / 7) (b := 6 / 7) (c := 12 / 7) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    change specificRisk unif3 S3 (v3 (3 / 7) (6 / 7) (12 / 7)) = _
    rw [h]; ring
  have hrS : distRisk unif3 S3 (eGeodesic unif3 S3 1) = (3 / 7 : ℝ) * Real.log 2 := by
    rw [he1, ← specificRisk_apply, hrS3]
  have hβ : impliedMeasure unif3 Fiso ∈ isoRiskSurface unif3 S3 ((3 / 7 : ℝ) * Real.log 2) :=
    ⟨inferInstance, impliedMeasure_absolutelyContinuous unif3 Fiso, Integrable.of_finite, by
      rw [← specificRisk_apply, risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      ring⟩
  have hne : impliedMeasure unif3 Fiso ≠ eGeodesic unif3 S3 1 := fun heq ↦ by
    have hv := congrArg (fun μ : Measure (Fin 3) ↦ μ {1}) (he1 ▸ heq)
    rw [impliedMeasure_def, impliedMeasure_def, pFi, pS,
      withDensity_apply _ (measurableSet_singleton 1),
      withDensity_apply _ (measurableSet_singleton 1), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      unif3_singleton] at hv
    have hof := (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp
      (by simpa [smul_eq_mul] using hv :
        (1 / 3 : ℝ≥0∞) * ENNReal.ofReal (Fiso 1 / 1) = (1 / 3 : ℝ≥0∞) * ENNReal.ofReal (S3 1 / 1))
    have hr := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (hFi 1) zero_le_one)
      (div_nonneg (hS 1).le zero_le_one)).mp hof
    norm_num [Fiso, S3, v3] at hr
  have hexp : ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S3 x)) unif3 = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ Integrable.of_finite
  have hnc : ¬ ∃ c : ℝ, (fun x ↦ Real.log (S3 x)) =ᵐ[unif3] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have h0 := ae_unif3 hc 0; have h2 := ae_unif3 hc 2
    simp only [log_S3_0, log_S3_2] at h0 h2
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  obtain ⟨ho1, ho2⟩ := dualInner_eGeodesic_isoRisk_eq_zero unif3 (ae_of_all _ hS)
    Integrable.of_finite pS (by rw [hexp, interior_univ]; trivial) hrS hβ
  exact ⟨unif3, inferInstance, S3, H3p, H3n, impliedMeasure unif3 Fiso, (3 / 7 : ℝ) * Real.log 2,
    by norm_num [S3, v3], fun h ↦ by have := ae_unif3 h 0; norm_num [S3, v3] at this,
    by norm_num [H3p, v3], by norm_num [H3n, v3], pS, pFp, price_v3 (by norm_num),
    by rw [show H3p = v3 (1 / 2) 1 (3 / 2) from rfl,
         risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
       exact mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    by rw [show H3n = v3 (3 / 2) 1 (1 / 2) from rfl,
         risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
       exact mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num)),
    specificRisk_eq_klDiv_pythagorean unif3 (ae_of_all _ fun x ↦ (hFp x).le) Integrable.of_finite
      (by rw [pFp]; norm_num) (ae_of_all _ hS) Integrable.of_finite pS
      Integrable.of_finite Integrable.of_finite Integrable.of_finite,
    dualInner_eq_specificRisk unif3 H3p (ae_of_all _ hS) Integrable.of_finite pS,
    distRisk_eGeodesic_eq_intervalIntegral_variance unif3 S3
      (by rw [hexp, interior_univ]; exact Set.subset_univ _),
    strictMonoOn_distRisk_eGeodesic unif3 hnc,
    mul_pos (by norm_num) (Real.log_pos (by norm_num)), hne, hβ, ho1, ho2⟩

/-! ### 3. Cost-Optimal `c`-Projection, Pure Hedging, and Risk Recycling -/

/-- Quadratic-cost `c`-projection witness on `Fin 3` instantiating
`cProjection_isMin_of_eulerLagrange`, `cProjection_unique_of_strictConvex`, and
`cProjection_payoff_diff_eq`. -/
theorem witness_cProjection :
    ∃ (m : Measure (Fin 3)) (_ : IsProbabilityMeasure m) (S F F' F'' : Fin 3 → ℝ) (lc μc : ℝ),
      m = (Measure.count : Measure (Fin 3)).withDensity (fun _ ↦ ENNReal.ofReal (1 / 3)) ∧
      S 0 ≠ S 2 ∧ F 0 ≠ F 2 ∧ F' 0 ≠ F' 1 ∧ F' ≠ F ∧ F'' ≠ F' ∧
      price m F' = 1 ∧ specificRisk m S F' = 0 ∧ price m F'' = 1 ∧ specificRisk m S F'' = 0 ∧
      transportCost Measure.count (fun _ ↦ 1 / 3) (fun _ y ↦ y ^ 2) F F' ≤
        transportCost Measure.count (fun _ ↦ 1 / 3) (fun _ y ↦ y ^ 2) F F'' ∧
      (∀ G : Fin 3 → ℝ, (∀ x, 0 ≤ G x) → price m G = 1 → specificRisk m S G = 0 →
        transportCost Measure.count (fun _ ↦ 1 / 3) (fun _ y ↦ y ^ 2) F G ≤
          transportCost Measure.count (fun _ ↦ 1 / 3) (fun _ y ↦ y ^ 2) F F' →
        G =ᵐ[Measure.count] F') ∧
      ∀ x : Fin 3, F' x - F x = cProjMap (fun _ ↦ 1 / 3) (fun _ y ↦ y ^ 2) lc μc x (S x) := by
  have := prob_unif3
  have : IsFiniteMeasure (Measure.count : Measure (Fin 3)) :=
    ⟨by rw [show (Measure.count : Measure (Fin 3)) =
      Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 from
      Measure.ext_of_singleton (forall_fin3 (by simp) (by simp) (by simp))]; simp⟩
  let F : Fin 3 → ℝ := v3 1 (3 / 2) (1 / 2)
  let F' : Fin 3 → ℝ := v3 (3 / 4) (3 / 2) (3 / 4)
  let F'' : Fin 3 → ℝ := v3 (5 / 4) (1 / 2) (5 / 4)
  let lc : ℝ := -Real.log (6 / 7) / (6 * Real.log 2); let μc : ℝ := 1 / (6 * Real.log 2)
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1 : ∀ x, 0 ≤ F' x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have h2 : ∀ x, 0 ≤ F'' x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have p1 : price unif3 F' = 1 := price_v3 (by norm_num)
  have p2 : price unif3 F'' = 1 := price_v3 (by norm_num)
  have r1 : specificRisk unif3 S3 F' = 0 := by
    rw [risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
  have r2 : specificRisk unif3 S3 F'' = 0 := by
    rw [risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
  have hd : ∀ y : ℝ, deriv (fun t : ℝ ↦ t ^ 2) y = 2 * y := fun y ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y ^ 1 * 1) y := (hasDerivAt_id y).pow 2
    rw [h.deriv]; ring
  have hst : StrictMono (deriv fun t : ℝ ↦ t ^ 2) := fun _ _ h ↦ by rw [hd, hd]; linarith
  have hsc : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
    (hst.strictMonoOn _).strictConvexOn_of_deriv convex_univ (by fun_prop)
  have hEL : ∀ x : Fin 3,
      deriv (fun t : ℝ ↦ t ^ 2) ((F' x - F x) * (1 / 3)) = lc + μc * Real.log (S3 x) := by
    refine forall_fin3 ?_ ?_ ?_ <;> rw [hd]
    · rw [show F' 0 = 3 / 4 by rfl, show F 0 = 1 by rfl, log_S3_0]; dsimp [lc, μc]
      field_simp [hl2]; ring
    · rw [show F' 1 = 3 / 2 by rfl, show F 1 = 3 / 2 by rfl, log_S3_1]; dsimp [lc, μc]
      field_simp [hl2]; ring
    · rw [show F' 2 = 3 / 4 by rfl, show F 2 = 1 / 2 by rfl, log_S3_2]; dsimp [lc, μc]
      field_simp [hl2]; ring
  have hm : unif3 =
    (Measure.count : Measure (Fin 3)).withDensity (fun _ ↦ ENNReal.ofReal (1 / 3)) :=
    rfl
  exact ⟨unif3, inferInstance, S3, F, F', F'', lc, μc, hm,
    by norm_num [S3, v3], by norm_num [F, v3], by norm_num [F', v3],
    fun h ↦ by have := congrFun h 0; norm_num [F, F', v3] at this,
    fun h ↦ by have := congrFun h 0; norm_num [F', F'', v3] at this, p1, r1, p2, r2,
    cProjection_isMin_of_eulerLagrange hm aemeasurable_const
      (ae_of_all _ fun _ ↦ by norm_num) (ae_of_all _ fun _ ↦ hsc.convexOn)
      (ae_of_all _ fun _ ↦ by fun_prop) (ae_of_all _ hEL) (ae_of_all _ h1) (ae_of_all _ h2)
      p1 p2 r1 r2 Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite,
    fun G hG pG rG hle ↦ cProjection_unique_of_strictConvex hm
      aemeasurable_const (ae_of_all _ fun _ ↦ by norm_num) (ae_of_all _ fun _ ↦ hsc)
      (ae_of_all _ fun _ ↦ by fun_prop) (ae_of_all _ hEL) (ae_of_all _ h1) (ae_of_all _ hG)
      p1 pG r1 rG Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite hle,
    fun x ↦ cProjection_payoff_diff_eq hst (by norm_num) (hEL x)⟩

/-- Pure-hedging, risk-recycling, pure-investment, and duality witness on `Fin 3` instantiating
`toReal_fDiv_impliedMeasure_eq_phiDivergence`, `pureHedge_isMin_of_eulerLagrange`,
`pureHedge_mu_pos_of_risk_pos`, `pureHedge_mu_neg_of_risk_neg`, `riskRecycling_pos_isMax`,
`riskRecycling_neg_isMax`, `pureInvestment_isMax_of_eulerLagrange`,
`investment_to_pureHedge_isMin`, and `investment_to_pureHedge_unique`. -/
theorem witness_pureHedging_duality_and_riskRecycling :
    ∃ (m : Measure (Fin 3)) (_ : IsProbabilityMeasure m) (φ : ℝ → ℝ)
      (S Hp Hp' Hn Hn' Hinv : Fin 3 → ℝ) (lp μp ln μn : ℝ),
      S 0 ≠ S 2 ∧ Hp 0 ≠ Hp 2 ∧ Hp' ≠ Hp ∧ Hn 0 ≠ Hn 2 ∧ Hn' ≠ Hn ∧ Hinv ≠ Hp ∧
      0 < specificRisk m S Hp ∧ specificRisk m S Hn < 0 ∧ 0 < μp ∧ μn < 0 ∧
      (InformationTheory.fDiv φ (impliedMeasure m Hp) m).toReal = phiDivergence m φ Hp ∧
      phiDivergence m φ Hp ≤ phiDivergence m φ Hp' ∧ phiDivergence m φ Hn ≤ phiDivergence m φ Hn' ∧
      (0 < μp ∧ expectedUtility m S (recycledUtility φ lp μp) Hp' ≤
        expectedUtility m S (recycledUtility φ lp μp) Hp) ∧
      (0 < -μn ∧ expectedUtility m (reciprocalProduct m S)
          (recycledUtility φ (ln - μn * Real.log (price m fun y ↦ (S y)⁻¹)) (-μn)) Hp' ≤
        expectedUtility m (reciprocalProduct m S)
          (recycledUtility φ (ln - μn * Real.log (price m fun y ↦ (S y)⁻¹)) (-μn)) Hn) ∧
      0 < specificRisk m (dualRiskProduct m Hp) Hp ∧
      expectedUtility m Hp Real.log Hinv ≤ expectedUtility m Hp Real.log Hp ∧
      phiDivergence m (dualDiv Real.log) Hp ≤ phiDivergence m (dualDiv Real.log) Hinv ∧
      (∀ G : Fin 3 → ℝ, (∀ x, 0 < G x) → price m G = 1 →
        specificRisk m (dualRiskProduct m Hp) G = specificRisk m (dualRiskProduct m Hp) Hp →
        phiDivergence m (dualDiv Real.log) G ≤ phiDivergence m (dualDiv Real.log) Hp →
        G =ᵐ[m] Hp) := by
  have := prob_unif3
  let φ : ℝ → ℝ := fun y ↦ (y - 1) ^ 2
  let Hn' : Fin 3 → ℝ := v3 (7 / 4) (1 / 2) (3 / 4)
  let Hinv : Fin 3 → ℝ := v3 (1 / 4) 2 (3 / 4)
  have hS : ∀ x, 0 < S3 x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hHp : ∀ x, 0 < H3p x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hHn : ∀ x, 0 < H3n x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hHp' : ∀ x, 0 < H3a x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hHn' : ∀ x, 0 < Hn' x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hHi : ∀ x, 0 < Hinv x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have pHp : price unif3 H3p = 1 := price_v3 (by norm_num)
  have pHn : price unif3 H3n = 1 := price_v3 (by norm_num)
  have pHp' : price unif3 H3a = 1 := price_v3 (by norm_num)
  have pHn' : price unif3 Hn' = 1 := price_v3 (by norm_num)
  have pHi : price unif3 Hinv = 1 := price_v3 (by norm_num)
  have rHp : specificRisk unif3 S3 H3p = (1 / 3 : ℝ) * Real.log 2 := by
    rw [show H3p = v3 (1 / 2) 1 (3 / 2) from rfl,
      risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ring
  have rHn : specificRisk unif3 S3 H3n = -(1 / 3 : ℝ) * Real.log 2 := by
    rw [show H3n = v3 (3 / 2) 1 (1 / 2) from rfl,
      risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ring
  have rHp' : specificRisk unif3 S3 H3a = (1 / 3 : ℝ) * Real.log 2 := by
    rw [show H3a = v3 (3 / 4) (1 / 2) (7 / 4) from rfl,
      risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ring
  have rHn' : specificRisk unif3 S3 Hn' = -(1 / 3 : ℝ) * Real.log 2 := by
    rw [risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
  have hφ'c : ContinuousOn (deriv φ) (Set.Ioi 0) :=
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).congr fun y _ ↦ deriv_sq1 y
  have hrp : 0 < (1 / 3 : ℝ) * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hrn : -(1 / 3 : ℝ) * Real.log 2 < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num))
  have hELp := hEL_H3 1 (Or.inl rfl); have hELn := hEL_H3 (-1) (Or.inr rfl)
  simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hELp hELn
  have hELi : ∀ᵐ x ∂unif3, H3p x * deriv Real.log (H3p x) = 1 := ae_of_all _ fun x ↦ by
    rw [(Real.hasDerivAt_log (hHp x).ne').deriv, mul_inv_cancel₀ (hHp x).ne']
  have hdr : ∀ G : Fin 3 → ℝ, (∀ x, 0 ≤ G x) → price unif3 G = 1 →
      specificRisk unif3 (dualRiskProduct unif3 H3p) G =
        (-2 * G 0 - G 1 - (2 / 3) * G 2 + 11 / 3) / 3 := fun G hG pG ↦ by
    have hG2 : G 2 = 3 - G 0 - G 1 := by rw [price_apply, int_unif3] at pG; linarith
    rw [specificRisk_apply, distRisk_apply, integral_impliedMeasure unif3
      Measurable.of_discrete.aemeasurable (ae_of_all _ hG), pG, div_one, int_unif3, int_unif3]
    simp_rw [log_dualRiskProduct unif3 Integrable.of_finite]
    rw [hG2]; norm_num [H3p, v3]; ring
  have hrf : specificRisk unif3 (dualRiskProduct unif3 H3p) H3p = 2 / 9 := by
    rw [hdr _ (fun x ↦ (hHp x).le) pHp]; norm_num [H3p, v3]
  have hrHi : specificRisk unif3 (dualRiskProduct unif3 H3p) Hinv =
      specificRisk unif3 (dualRiskProduct unif3 H3p) H3p := by
    rw [hdr _ (fun x ↦ (hHi x).le) pHi, hrf]; norm_num [Hinv, v3]
  exact ⟨unif3, inferInstance, φ, S3, H3p, H3a, H3n, Hn', Hinv,
    -1 * Real.log (6 / 7) / Real.log 2, 1 / Real.log 2,
    -(-1) * Real.log (6 / 7) / Real.log 2, -1 / Real.log 2,
    by norm_num [S3, v3], by norm_num [H3p, v3],
    fun h ↦ by have := congrFun h 0; norm_num [H3p, H3a, v3] at this,
    by norm_num [H3n, v3], fun h ↦ by have := congrFun h 0; norm_num [H3n, Hn', v3] at this,
    fun h ↦ by have := congrFun h 0; norm_num [Hinv, H3p, v3] at this,
    rHp ▸ hrp, rHn ▸ hrn,
    pureHedge_mu_pos_of_risk_pos unif3 mono_sq1 (ae_of_all _ hHp) pHp rHp hrp
      Integrable.of_finite Integrable.of_finite hELp,
    pureHedge_mu_neg_of_risk_neg unif3 mono_sq1 (ae_of_all _ hHn) pHn rHn hrn
      Integrable.of_finite Integrable.of_finite hELn,
    (toReal_fDiv_impliedMeasure_eq_phiDivergence unif3 cvx_sq1 (by norm_num [φ]) (ae_of_all _ hHp)
      Integrable.of_finite pHp Integrable.of_finite).1,
    pureHedge_isMin_of_eulerLagrange unif3 cvx_sq1 diffOn_sq1 (ae_of_all _ hHp) (ae_of_all _ hHp')
      pHp pHp' rHp rHp' Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite hELp,
    pureHedge_isMin_of_eulerLagrange unif3 cvx_sq1 diffOn_sq1 (ae_of_all _ hHn) (ae_of_all _ hHn')
      pHn pHn' rHn rHn' Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite hELn,
    riskRecycling_pos_isMax unif3 hφ'c mono_sq1 (ae_of_all _ hS) (ae_of_all _ hHp)
      (ae_of_all _ hHp') pHp pHp' rHp hrp Integrable.of_finite Integrable.of_finite
      Integrable.of_finite Integrable.of_finite hELp,
    riskRecycling_neg_isMax unif3 hφ'c mono_sq1 (ae_of_all _ hS) Integrable.of_finite
      (ae_of_all _ hHn) (ae_of_all _ hHp') pHn pHp' rHn hrn Integrable.of_finite
      Integrable.of_finite Integrable.of_finite Integrable.of_finite hELn,
    by rw [hrf]; norm_num,
    pureInvestment_isMax_of_eulerLagrange unif3 strictConcaveOn_log_Ioi.concaveOn diffOn_log_Ioi
      (ae_of_all _ fun x ↦ (hHp x).le) (ae_of_all _ hHp) (ae_of_all _ hHi) pHp pHi
      Integrable.of_finite Integrable.of_finite hELi,
    investment_to_pureHedge_isMin unif3 strictConcaveOn_log_Ioi.concaveOn diffOn_log_Ioi
      Integrable.of_finite (ae_of_all _ hHp) (ae_of_all _ hHp) (ae_of_all _ hHi) pHp pHi hrHi
      Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite hELi,
    fun G hG pG rG hle ↦ investment_to_pureHedge_unique unif3 strictConcaveOn_log_Ioi diffOn_log_Ioi
      Integrable.of_finite (ae_of_all _ hHp) (ae_of_all _ hHp) (ae_of_all _ hG) pHp pG rG
      Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite hELi hle⟩

/-! ### 4. Partially Hedged Investment Products (`PartiallyHedged.lean`) -/

/-- Discrete partially hedged investment witness on `Fin 3` instantiating
`riskConstrainedInvestment_isMax_of_eulerLagrange`,
`riskConstrainedInvestment_unique_of_strictConcave`, `riskConstrainedInvestment_nu_pos`, and
`riskConstrainedInvestment_one_add_alpha_log_pos`. -/
theorem witness_partiallyHedged_discrete :
    ∃ (m : Measure (Fin 3)) (_ : IsProbabilityMeasure m) (S f F F' : Fin 3 → ℝ) (ν ρ : ℝ),
      (∀ x, 0 < S x) ∧ price m S = 1 ∧ (∀ x, 0 < f x) ∧ (∀ x, 0 < F x) ∧ (∀ x, 0 < F' x) ∧
      price m F = 1 ∧ price m F' = 1 ∧ specificRisk m S F' = specificRisk m S F ∧
      S 0 ≠ S 2 ∧ f 0 ≠ f 2 ∧ F 0 ≠ F 2 ∧ F' ≠ F ∧ 0 < ν ∧ ρ / ν ≠ 0 ∧
      (∀ x, f x * deriv Real.log (F x) = ν + ρ * Real.log (S x)) ∧
      (∀ᵐ x ∂m, 0 < 1 + (ρ / ν) * Real.log (S x)) ∧
      expectedUtility m f Real.log F' ≤ expectedUtility m f Real.log F ∧
      (∀ G : Fin 3 → ℝ, (∀ x, 0 < G x) → price m G = 1 →
        specificRisk m S G = specificRisk m S F →
        expectedUtility m f Real.log F ≤ expectedUtility m f Real.log G → G =ᵐ[m] F) := by
  have := prob_unif3
  let f : Fin 3 → ℝ := v3 (1 / 4) 1 (9 / 4)
  let ρ : ℝ := 1 / (2 * Real.log 2); let ν : ℝ := 1 - Real.log (6 / 7) / (2 * Real.log 2)
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hS : ∀ x, 0 < S3 x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hf : ∀ x, 0 < f x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hF : ∀ x, 0 < H3p x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hF' : ∀ x, 0 < H3a x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have pS : price unif3 S3 = 1 := price_v3 (by norm_num)
  have pF : price unif3 H3p = 1 := price_v3 (by norm_num)
  have pF' : price unif3 H3a = 1 := price_v3 (by norm_num)
  have rF : specificRisk unif3 S3 H3p = (1 / 3 : ℝ) * Real.log 2 := by
    rw [show H3p = v3 (1 / 2) 1 (3 / 2) from rfl,
      risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ring
  have rF' : specificRisk unif3 S3 H3a = (1 / 3 : ℝ) * Real.log 2 := by
    rw [show H3a = v3 (3 / 4) (1 / 2) (7 / 4) from rfl,
      risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ring
  have hEL_pt : ∀ x, f x * deriv Real.log (H3p x) = ν + ρ * Real.log (S3 x) := by
    refine forall_fin3 ?_ ?_ ?_
    · rw [(Real.hasDerivAt_log (hF 0).ne').deriv, show f 0 = 1 / 4 by rfl, H3p, v3_0, log_S3_0]
      dsimp [ν, ρ]; field_simp [hl2]; ring
    · rw [(Real.hasDerivAt_log (hF 1).ne').deriv, show f 1 = 1 by rfl, H3p, v3_1, log_S3_1]
      dsimp [ν, ρ]; field_simp [hl2]; ring
    · rw [(Real.hasDerivAt_log (hF 2).ne').deriv, show f 2 = 9 / 4 by rfl, H3p, v3_2, log_S3_2]
      dsimp [ν, ρ]; field_simp [hl2]; ring
  have hEL : ∀ᵐ x ∂unif3, f x * deriv Real.log (H3p x) = ν + ρ * Real.log (S3 x) :=
    ae_of_all _ hEL_pt
  have hpos : ∀ᵐ x ∂unif3, 0 < f x * deriv Real.log (H3p x) := ae_of_all _ fun x ↦ by
    rw [(Real.hasDerivAt_log (hF x).ne').deriv]; exact mul_pos (hf x) (inv_pos.mpr (hF x))
  have hν := riskConstrainedInvestment_nu_pos unif3 (ae_of_all _ hS) Integrable.of_finite
    pS hpos hEL
  exact ⟨unif3, inferInstance, S3, f, H3p, H3a, ν, ρ, hS, pS, hf, hF, hF', pF, pF',
    rF'.trans rF.symm, by norm_num [S3, v3], by norm_num [f, v3], by norm_num [H3p, v3],
    fun h ↦ by have := congrFun h 0; norm_num [H3p, H3a, v3] at this, hν,
    div_ne_zero (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hl2)) hν.ne', hEL_pt,
    riskConstrainedInvestment_one_add_alpha_log_pos unif3 (ae_of_all _ hS)
      Integrable.of_finite pS hpos hEL,
    riskConstrainedInvestment_isMax_of_eulerLagrange unif3 strictConcaveOn_log_Ioi.concaveOn
      diffOn_log_Ioi (ae_of_all _ fun x ↦ (hf x).le) (ae_of_all _ hF) (ae_of_all _ hF') pF pF'
      rF rF' Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite hEL,
    fun G hG pG rG hle ↦ riskConstrainedInvestment_unique_of_strictConcave unif3
      strictConcaveOn_log_Ioi diffOn_log_Ioi (ae_of_all _ hf) (ae_of_all _ hF) (ae_of_all _ hG)
      pF pG rF (rG.trans rF) Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite hEL hle⟩

/-- Smooth `ℝ → ℝ` witness instantiating
`riskConstrainedPayoffElasticity_eq` at `x = 0`. -/
theorem witness_partiallyHedged_elasticity :
    let f : ℝ → ℝ := Real.exp; let S : ℝ → ℝ := fun y ↦ Real.exp (2 * y)
    let F : ℝ → ℝ := fun y ↦ Real.exp y / (1 + y / 2)
    0 < F 0 ∧ 0 < f 0 ∧ 0 < S 0 ∧ 0 < 1 + (1 / 4 : ℝ) * Real.log (S 0) ∧ deriv f 0 ≠ 0 ∧
    (∀ᶠ y in 𝓝 (0 : ℝ), f y * deriv Real.log (F y) = 1 * (1 + (1 / 4 : ℝ) * Real.log (S y))) ∧
    deriv (fun y ↦ Real.log (1 + (1 / 4 : ℝ) * Real.log (S y))) 0 ≠
      deriv (fun y ↦ Real.log (f y)) 0 ∧
    deriv (fun y ↦ Real.log (F y)) 0 / deriv (fun y ↦ Real.log (f y)) 0 =
      (modifiedRRA Real.log S f F (1 / 4) 0)⁻¹ := by
  intro f S F
  have harg : (0 : ℝ) < 1 + (1 / 4 : ℝ) * Real.log (S 0) := by simp [S]
  have hdf0 : deriv f 0 ≠ 0 := by simp [f]
  have hlogf : deriv (fun y ↦ Real.log (f y)) 0 = 1 := by
    rw [show (fun y ↦ Real.log (f y)) = id from funext Real.log_exp]; simp
  have hlogarg : deriv (fun y ↦ Real.log (1 + (1 / 4 : ℝ) * Real.log (S y))) 0 = 1 / 2 := by
    rw [show (fun y ↦ Real.log (1 + (1 / 4 : ℝ) * Real.log (S y))) =
      fun y ↦ Real.log (1 + y / 2) from by ext y; simp only [S, Real.log_exp]; ring_nf]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y / 2) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y / 2))
        ((1 + (0 : ℝ) / 2)⁻¹ * (1 / 2)) 0 :=
      (Real.hasDerivAt_log (by norm_num)).comp 0 h1
    rw [h2.deriv]; norm_num
  have hdenom : deriv (fun y ↦ Real.log (1 + (1 / 4 : ℝ) * Real.log (S y))) 0 ≠
      deriv (fun y ↦ Real.log (f y)) 0 := by rw [hlogarg, hlogf]; norm_num
  have hU'_has : HasDerivAt (deriv Real.log) (-1 : ℝ) 1 := by
    have hev : deriv Real.log =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ t⁻¹ :=
      (eventually_gt_nhds zero_lt_one).mono fun _ ht ↦ (Real.hasDerivAt_log ht.ne').deriv
    rw [hev.hasDerivAt_iff]; simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hF0 : F 0 = 1 := by simp [F]
  have hEL : ∀ᶠ y in 𝓝 (0 : ℝ),
      f y * deriv Real.log (F y) = 1 * (1 + (1 / 4 : ℝ) * Real.log (S y)) := by
    filter_upwards [eventually_gt_nhds (by norm_num : (-2 : ℝ) < 0)] with y hy
    have hdp : 0 < 1 + y / 2 := by linarith
    rw [show F y = Real.exp y / (1 + y / 2) from rfl,
      (Real.hasDerivAt_log (div_pos (Real.exp_pos y) hdp).ne').deriv]
    simp only [f, S, Real.log_exp]; field_simp [(Real.exp_pos y).ne', hdp.ne']; ring
  exact ⟨by rw [hF0]; norm_num, by simp [f], by simp [S], harg, hdf0, hEL, hdenom,
    riskConstrainedPayoffElasticity_eq (by rw [hF0]; norm_num) (by simp [f]) (by simp [S]) harg
      (Real.differentiableAt_exp.div ((differentiableAt_const (1 : ℝ)).add
        (differentiableAt_id.div_const 2)) (by norm_num))
      Real.differentiableAt_exp
      (Real.differentiableAt_exp.comp 0 ((differentiableAt_const (2 : ℝ)).mul differentiableAt_id))
      hdf0 (by rw [hF0]; exact hU'_has.differentiableAt)
      (by rw [hF0, (Real.hasDerivAt_log one_ne_zero).deriv]; norm_num)
      (by rw [hF0, hU'_has.deriv]; norm_num) hdenom hEL⟩

/-! ### 5. Constant Relative Risk Aversion (`CRRA.lean`) -/

/-- Non-degenerate `Fin 3` CRRA witness instantiating `arrowPrattRRA_crraUtility`,
`price_crraPayoff`, `crraPayoff_isMax_expectedUtility`, `crraPayoff_unique_expectedUtility`,
`eGeodesicProduct_eq_crraPayoff`, `strictConcaveOn_crraUtility`, and
`differentiableOn_crraUtility`. -/
theorem witness_crra :
    ∃ (m : Measure (Fin 3)) (_ : IsProbabilityMeasure m) (S f F' : Fin 3 → ℝ) (R : ℝ),
      R ≠ 1 ∧ 0 < R ∧ (∀ x, 0 < S x) ∧ (∀ x, 0 < f x) ∧ (∀ x, 0 < F' x) ∧
      price m S = 1 ∧ price m F' = 1 ∧ S 0 ≠ S 2 ∧ f 0 ≠ f 2 ∧ F' 0 ≠ F' 1 ∧
      StrictConcaveOn ℝ (Set.Ioi 0) (crraUtility R) ∧
      DifferentiableOn ℝ (crraUtility R) (Set.Ioi 0) ∧
      arrowPrattRRA (crraUtility R) 1 = R ∧
      price m (crraPayoff m f R) = 1 ∧
      crraPayoff m f R ≠ F' ∧
      expectedUtility m f (crraUtility R) F' ≤
        expectedUtility m f (crraUtility R) (crraPayoff m f R) ∧
      expectedUtility m f (crraUtility R) F' <
        expectedUtility m f (crraUtility R) (crraPayoff m f R) ∧
      eGeodesicProduct m S (1 / R) = crraPayoff m S R := by
  have := prob_unif3
  let f : Fin 3 → ℝ := v3 (1 / 4) 1 (9 / 4)
  have hS : ∀ x, 0 < S3 x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hf : ∀ x, 0 < f x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hF' : ∀ x, 0 < H3a x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have pS : price unif3 S3 = 1 := price_v3 (by norm_num)
  have pF' : price unif3 H3a = 1 := price_v3 (by norm_num)
  have hr0 : (f 0) ^ (1 / (2 : ℝ)) = 1 / 2 := by
    rw [show f 0 = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num [f, v3],
      ← Real.rpow_natCast (1 / 2) 2, ← Real.rpow_mul (by norm_num),
      show (2 : ℕ) * (1 / (2 : ℝ)) = 1 by norm_num, Real.rpow_one]
  have hr1 : (f 1) ^ (1 / (2 : ℝ)) = 1 := by simp [f, v3]
  have hr2 : (f 2) ^ (1 / (2 : ℝ)) = 3 / 2 := by
    rw [show f 2 = (3 / 2 : ℝ) ^ (2 : ℕ) by norm_num [f, v3],
      ← Real.rpow_natCast (3 / 2) 2, ← Real.rpow_mul (by norm_num),
      show (2 : ℕ) * (1 / (2 : ℝ)) = 1 by norm_num, Real.rpow_one]
  have hp_rpow : price unif3 (fun y ↦ (f y) ^ (1 / (2 : ℝ))) = 1 := by
    rw [price_apply, int_unif3, hr0, hr1, hr2]; norm_num
  have hopt : crraPayoff unif3 f 2 = H3p := funext (forall_fin3
    (by rw [crraPayoff_apply, hp_rpow, div_one, hr0]; rfl)
    (by rw [crraPayoff_apply, hp_rpow, div_one, hr1]; rfl)
    (by rw [crraPayoff_apply, hp_rpow, div_one, hr2]; rfl))
  have hne : crraPayoff unif3 f 2 ≠ H3a := fun h ↦ by
    have := congrFun (hopt.symm.trans h) 0; norm_num [H3p, H3a, v3] at this
  have hle : expectedUtility unif3 f (crraUtility 2) H3a ≤
      expectedUtility unif3 f (crraUtility 2) (crraPayoff unif3 f 2) :=
    crraPayoff_isMax_expectedUtility unif3 (by norm_num) (ae_of_all _ hf) Integrable.of_finite
      (ae_of_all _ hF') pF' Integrable.of_finite Integrable.of_finite
  have hlt : expectedUtility unif3 f (crraUtility 2) H3a <
      expectedUtility unif3 f (crraUtility 2) (crraPayoff unif3 f 2) := by
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    have hae := crraPayoff_unique_expectedUtility unif3 (by norm_num) (ae_of_all _ hf)
      Integrable.of_finite (ae_of_all _ hF') pF' Integrable.of_finite Integrable.of_finite
      heq.symm.le
    exact funext fun x ↦ (ae_unif3 hae x).symm
  exact ⟨unif3, inferInstance, S3, f, H3a, 2, by norm_num, by norm_num, hS, hf, hF', pS, pF',
    by norm_num [S3, v3], by norm_num [f, v3], by norm_num [H3a, v3],
    strictConcaveOn_crraUtility (by norm_num), differentiableOn_crraUtility 2,
    arrowPrattRRA_crraUtility 2 zero_lt_one,
    price_crraPayoff unif3 (ae_of_all _ hf) Integrable.of_finite, hne, hle, hlt,
    by simpa only [one_div_one_div] using eGeodesicProduct_eq_crraPayoff unif3 S3 (1 / 2)⟩

/-! ### 6. Euler–Lagrange Necessity, Modified RRA, and KL Iso-Risk Projection -/

/-- Joint non-degenerate `Fin 3` witness instantiating the Euler–Lagrange necessity theorems
`exists_lagrangeMultipliers_cProjection`, `exists_lagrangeMultipliers_pureHedge`,
`exists_lagrangeMultiplier_pureInvestment`, and
`exists_lagrangeMultipliers_riskConstrainedInvestment`, together with `modifiedRRA_zero` and
`klDiv_eGeodesic_le_of_mem_isoRiskSurface`. -/
theorem witness_lagrange_necessity :
    ∃ (m : Measure (Fin 3)) (_ : IsProbabilityMeasure m)
      (C : Fin 3 → ℝ → ℝ) (φ U : ℝ → ℝ)
      (S H f F F' Fiso : Fin 3 → ℝ) (ε₀ : ℝ),
      m = (Measure.count : Measure (Fin 3)).withDensity (fun _ ↦ ENNReal.ofReal (1 / 3)) ∧
      0 < ε₀ ∧ ε₀ < 1 ∧
      (∀ x, 0 < S x) ∧ price m S = 1 ∧ S 0 ≠ S 2 ∧
      (∀ x, 0 < H x) ∧ price m H = 1 ∧ H 0 ≠ H 2 ∧
      (∀ x, 0 < f x) ∧ f 0 ≠ f 2 ∧
      (∀ x, 0 < F x) ∧ F 0 ≠ F 2 ∧
      (∀ x, 0 < F' x) ∧ price m F' = 1 ∧ specificRisk m S F' = 0 ∧ F' 0 ≠ F' 1 ∧ F' ≠ F ∧
      (∀ x, 0 < Fiso x) ∧ price m Fiso = 1 ∧
      (∃ lc μc : ℝ, ∀ᵐ x ∂(Measure.count : Measure (Fin 3)),
        deriv (C x) ((F' x - F x) * (1 / 3)) = lc + μc * Real.log (S x)) ∧
      (∃ lh μh : ℝ, ∀ᵐ x ∂m, deriv φ (H x) = lh + μh * Real.log (S x)) ∧
      (∃ lam₀ : ℝ, ∀ᵐ x ∂m, H x * deriv U (H x) = lam₀) ∧
      (∃ ν ρ : ℝ, ∀ᵐ x ∂m, f x * deriv U (H x) = ν + ρ * Real.log (S x)) ∧
      modifiedRRA U Real.exp Real.exp Real.exp 0 0 = arrowPrattRRA U (Real.exp 0) ∧
      (∃ t_r r : ℝ,
        t_r ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m) ∧
        distRisk m S (eGeodesic m S t_r) = r ∧
        impliedMeasure m Fiso ∈ isoRiskSurface m S r ∧
        impliedMeasure m Fiso ≠ eGeodesic m S t_r ∧
        klDiv (eGeodesic m S t_r) m ≤ klDiv (impliedMeasure m Fiso) m) := by
  have := prob_unif3
  have : IsFiniteMeasure (Measure.count : Measure (Fin 3)) :=
    ⟨by rw [show (Measure.count : Measure (Fin 3)) =
      Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 from
      Measure.ext_of_singleton (forall_fin3 (by simp) (by simp) (by simp))]; simp⟩
  let C : Fin 3 → ℝ → ℝ := fun _ y ↦ y ^ 2
  let φ : ℝ → ℝ := fun y ↦ (y - 1) ^ 2
  let f : Fin 3 → ℝ := v3 (1 / 4) 1 (9 / 4)
  let F : Fin 3 → ℝ := v3 1 (3 / 2) (1 / 2)
  let F' : Fin 3 → ℝ := v3 (3 / 4) (3 / 2) (3 / 4)
  let Fiso : Fin 3 → ℝ := v3 (9 / 14) (3 / 7) (27 / 14)
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hS : ∀ x, 0 < S3 x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hH : ∀ x, 0 < H3p x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hH_lb : ∀ x, 1 / 2 ≤ H3p x :=
    all_v3 (P := fun y : ℝ ↦ 1 / 2 ≤ y) (by norm_num) (by norm_num) (by norm_num)
  have hH_ub : ∀ x, H3p x ≤ 3 / 2 :=
    all_v3 (P := fun y : ℝ ↦ y ≤ 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hf : ∀ x, 0 < f x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hf_ub : ∀ x, f x ≤ 9 / 4 :=
    all_v3 (P := fun y : ℝ ↦ y ≤ 9 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hF : ∀ x, 0 < F x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hF_lb : ∀ x, 1 / 2 ≤ F x :=
    all_v3 (P := fun y : ℝ ↦ 1 / 2 ≤ y) (by norm_num) (by norm_num) (by norm_num)
  have hF_ub : ∀ x, F x ≤ 3 / 2 :=
    all_v3 (P := fun y : ℝ ↦ y ≤ 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hF' : ∀ x, 0 < F' x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hF'_lb : ∀ x, 3 / 4 ≤ F' x :=
    all_v3 (P := fun y : ℝ ↦ 3 / 4 ≤ y) (by norm_num) (by norm_num) (by norm_num)
  have hF'_ub : ∀ x, F' x ≤ 3 / 2 :=
    all_v3 (P := fun y : ℝ ↦ y ≤ 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hFi : ∀ x, 0 < Fiso x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have pS : price unif3 S3 = 1 := price_v3 (by norm_num)
  have pH : price unif3 H3p = 1 := price_v3 (by norm_num)
  have pF' : price unif3 F' = 1 := price_v3 (by norm_num)
  have pFi : price unif3 Fiso = 1 := price_v3 (by norm_num)
  have rF' : specificRisk unif3 S3 F' = 0 := by
    rw [risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
  have rH : specificRisk unif3 S3 H3p = (1 / 3 : ℝ) * Real.log 2 := by
    rw [show H3p = v3 (1 / 2) 1 (3 / 2) from rfl,
      risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
  have hdC : ∀ (x : Fin 3) (y : ℝ), deriv (C x) y = 2 * y := fun _ y ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y ^ 1 * 1) y := (hasDerivAt_id y).pow 2
    rw [h.deriv]; ring
  have hst : StrictMono (deriv fun t : ℝ ↦ t ^ 2) := fun _ _ h ↦ by
    rw [hdC 0, hdC 0]; linarith
  have hsc : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
    (hst.strictMonoOn _).strictConvexOn_of_deriv convex_univ (by fun_prop)
  have hEL_c : ∀ x : Fin 3, deriv (C x) ((F' x - F x) * (1 / 3)) =
      (-Real.log (6 / 7) / (6 * Real.log 2)) + (1 / (6 * Real.log 2)) * Real.log (S3 x) := by
    refine forall_fin3 ?_ ?_ ?_
    · rw [hdC 0, show F' 0 = 3 / 4 by rfl, show F 0 = 1 by rfl, log_S3_0]
      field_simp [hl2]; ring
    · rw [hdC 1, show F' 1 = 3 / 2 by rfl, show F 1 = 3 / 2 by rfl, log_S3_1]
      field_simp [hl2]; ring
    · rw [hdC 2, show F' 2 = 3 / 4 by rfl, show F 2 = 1 / 2 by rfl, log_S3_2]
      field_simp [hl2]; ring
  have hnec_c : ∃ lc μc : ℝ, ∀ᵐ x ∂(Measure.count : Measure (Fin 3)),
      deriv (C x) ((F' x - F x) * (1 / 3)) = lc + μc * Real.log (S3 x) := by
    refine exists_lagrangeMultipliers_cProjection (μ := Measure.count) (m := unif3)
      (p_m := fun _ ↦ 1 / 3) (C := C) (F := F) (F' := F') (S := S3) (ε₀ := 1 / 2)
      rfl aemeasurable_const (ae_of_all _ fun _ ↦ by norm_num) (by norm_num) (by norm_num)
      Measurable.of_discrete (ae_of_all _ hF') pF' rF' Integrable.of_finite
      Integrable.of_finite (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
      (fun F'' _ hF''_pos _ _ pF'' rF'' ↦ cProjection_isMin_of_eulerLagrange
        (μ := Measure.count) (m := unif3) (p_m := fun _ ↦ 1 / 3)
        rfl aemeasurable_const (ae_of_all _ fun _ ↦ by norm_num)
        (ae_of_all _ fun _ ↦ hsc.convexOn) (ae_of_all _ fun _ ↦ by fun_prop)
        (ae_of_all _ hEL_c) (ae_of_all _ fun x ↦ (hF' x).le)
        (withDensity_absolutelyContinuous _ _ (hF''_pos.mono fun _ hx ↦ hx.le))
        pF' pF'' rF' rF'' Integrable.of_finite Integrable.of_finite
        Integrable.of_finite Integrable.of_finite)
      (ae_of_all _ fun x y _ ↦ by
        have hd_y : HasDerivAt (C x) (2 * ((y - F x) * (1 / 3)) ^ 1 * 1)
            ((y - F x) * (1 / 3)) := (hasDerivAt_id _).pow 2
        rw [hdC x]; convert hd_y using 1; ring)
      Measurable.of_discrete.aestronglyMeasurable
      (bound := fun _ ↦ (1 : ℝ)) Integrable.of_finite (ae_of_all _ fun x y hy ↦ by
        rw [hdC x, abs_le]
        constructor <;> nlinarith [hy.1, hy.2, hF'_lb x, hF'_ub x, hF_lb x, hF_ub x])
  have hEL_h := hEL_H3 1 (Or.inl rfl)
  simp only [↓reduceIte] at hEL_h
  have hnec_h : ∃ lh μh : ℝ, ∀ᵐ x ∂unif3, deriv φ (H3p x) = lh + μh * Real.log (S3 x) := by
    refine exists_lagrangeMultipliers_pureHedge unif3 (φ := φ) (S := S3) (H := H3p)
      (r := (1 / 3 : ℝ) * Real.log 2) (ε₀ := 1 / 2) (by norm_num) (by norm_num)
      Measurable.of_discrete (ae_of_all _ hH) pH rH Integrable.of_finite
      Integrable.of_finite
      (fun H' _ hH'_pos _ _ pH' rH' ↦ pureHedge_isMin_of_eulerLagrange unif3
        cvx_sq1 diffOn_sq1 (ae_of_all _ hH) hH'_pos pH pH' rH rH'
        Integrable.of_finite Integrable.of_finite Integrable.of_finite
        Integrable.of_finite hEL_h)
      (ae_of_all _ fun x y _ ↦ by
        have hd_y : HasDerivAt φ (2 * (y - 1) ^ 1 * 1) y :=
          ((hasDerivAt_id y).sub_const 1).pow 2
        rw [deriv_sq1]; convert hd_y using 1; ring)
      Measurable.of_discrete.aestronglyMeasurable
      (bound := fun _ ↦ (6 : ℝ)) Integrable.of_finite (ae_of_all _ fun x y hy ↦ by
        rw [deriv_sq1, abs_le]; constructor <;> nlinarith [hy.1, hy.2, hH_lb x, hH_ub x])
  have hEL_i : ∀ᵐ x ∂unif3, H3p x * deriv Real.log (H3p x) = 1 := ae_of_all _ fun x ↦ by
    rw [(Real.hasDerivAt_log (hH x).ne').deriv, mul_inv_cancel₀ (hH x).ne']
  have hnec_i : ∃ lam₀ : ℝ, ∀ᵐ x ∂unif3, H3p x * deriv Real.log (H3p x) = lam₀ := by
    refine exists_lagrangeMultiplier_pureInvestment unif3 (U := Real.log)
      (f := H3p) (F := H3p) (ε₀ := 1 / 2) (by norm_num) (by norm_num)
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete
      (ae_of_all _ hH) pH Integrable.of_finite
      (fun F'' _ hF''_pos _ _ pF'' ↦ pureInvestment_isMax_of_eulerLagrange unif3
        strictConcaveOn_log_Ioi.concaveOn diffOn_log_Ioi
        (ae_of_all _ fun x ↦ (hH x).le) (ae_of_all _ hH) hF''_pos pH pF''
        Integrable.of_finite Integrable.of_finite hEL_i)
      (ae_of_all _ fun x y hy ↦ by
        have hy_pos : 0 < y := by linarith [hy.1, hH_lb x]
        have hd_y := Real.hasDerivAt_log hy_pos.ne'
        rw [hd_y.deriv]; exact hd_y)
      Measurable.of_discrete.aestronglyMeasurable
      (bound := fun _ ↦ (4 : ℝ)) Integrable.of_finite (ae_of_all _ fun x y hy ↦ by
        have hy_pos : 0 < y := by linarith [hy.1, hH_lb x]
        have hinv : y⁻¹ ≤ ((1 / 2) * H3p x)⁻¹ :=
          inv_anti₀ (by linarith [hH_lb x]) (by linarith [hy.1])
        have h1 : H3p x * y⁻¹ * H3p x ≤ H3p x * ((1 / 2) * H3p x)⁻¹ * H3p x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (hH x).le) (hH x).le
        have h2 : H3p x * ((1 / 2) * H3p x)⁻¹ * H3p x = 2 * H3p x := by
          field_simp [(hH x).ne']
        rw [(Real.hasDerivAt_log hy_pos.ne').deriv,
          abs_of_nonneg (mul_nonneg (mul_nonneg (hH x).le (inv_nonneg.mpr hy_pos.le)) (hH x).le)]
        linarith [h1, h2, hH_ub x])
  have hEL_rc : ∀ᵐ x ∂unif3, f x * deriv Real.log (H3p x) =
      (1 - Real.log (6 / 7) / (2 * Real.log 2)) + (1 / (2 * Real.log 2)) * Real.log (S3 x) := by
    refine ae_of_all _ (forall_fin3 ?_ ?_ ?_)
    · rw [(Real.hasDerivAt_log (hH 0).ne').deriv, show f 0 = 1 / 4 by rfl, H3p, v3_0, log_S3_0]
      field_simp [hl2]; ring
    · rw [(Real.hasDerivAt_log (hH 1).ne').deriv, show f 1 = 1 by rfl, H3p, v3_1, log_S3_1]
      field_simp [hl2]; ring
    · rw [(Real.hasDerivAt_log (hH 2).ne').deriv, show f 2 = 9 / 4 by rfl, H3p, v3_2, log_S3_2]
      field_simp [hl2]; ring
  have hnec_rc : ∃ ν ρ : ℝ, ∀ᵐ x ∂unif3, f x * deriv Real.log (H3p x) =
    ν + ρ * Real.log (S3 x) := by
    refine exists_lagrangeMultipliers_riskConstrainedInvestment unif3 (U := Real.log)
      (f := f) (S := S3) (F := H3p) (r := (1 / 3 : ℝ) * Real.log 2) (ε₀ := 1 / 2)
      (by norm_num) (by norm_num) Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete (ae_of_all _ hH) pH rH Integrable.of_finite
      Integrable.of_finite
      (fun F'' _ hF''_pos _ _ pF'' rF'' ↦ riskConstrainedInvestment_isMax_of_eulerLagrange
        unif3 strictConcaveOn_log_Ioi.concaveOn diffOn_log_Ioi
        (ae_of_all _ fun x ↦ (hf x).le) (ae_of_all _ hH) hF''_pos pH pF'' rH rF''
        Integrable.of_finite Integrable.of_finite Integrable.of_finite
        Integrable.of_finite hEL_rc)
      (ae_of_all _ fun x y hy ↦ by
        have hy_pos : 0 < y := by linarith [hy.1, hH_lb x]
        have hd_y := Real.hasDerivAt_log hy_pos.ne'
        rw [hd_y.deriv]; exact hd_y)
      Measurable.of_discrete.aestronglyMeasurable
      (bound := fun _ ↦ (6 : ℝ)) Integrable.of_finite (ae_of_all _ fun x y hy ↦ by
        have hy_pos : 0 < y := by linarith [hy.1, hH_lb x]
        have hinv : y⁻¹ ≤ ((1 / 2) * H3p x)⁻¹ :=
          inv_anti₀ (by linarith [hH_lb x]) (by linarith [hy.1])
        have h1 : f x * y⁻¹ * H3p x ≤ f x * ((1 / 2) * H3p x)⁻¹ * H3p x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (hf x).le) (hH x).le
        have h2 : f x * ((1 / 2) * H3p x)⁻¹ * H3p x = 2 * f x := by field_simp [(hH x).ne']
        rw [(Real.hasDerivAt_log hy_pos.ne').deriv,
          abs_of_nonneg (mul_nonneg (mul_nonneg (hf x).le (inv_nonneg.mpr hy_pos.le)) (hH x).le)]
        linarith [h1, h2, hf_ub x])
  have he1 := eGeodesic_one unif3 (ae_of_all _ hS)
  have hrS : distRisk unif3 S3 (eGeodesic unif3 S3 1) = (3 / 7 : ℝ) * Real.log 2 := by
    have h := risk_v3 (a := 3 / 7) (b := 6 / 7) (c := 12 / 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [he1, ← specificRisk_apply]
    change specificRisk unif3 S3 (v3 (3 / 7) (6 / 7) (12 / 7)) = _
    rw [h]; ring
  have : IsProbabilityMeasure (impliedMeasure unif3 Fiso) :=
    isProbabilityMeasure_impliedMeasure unif3 (ae_of_all _ fun x ↦ (hFi x).le)
      (by rw [pFi]; norm_num)
  have hβ : impliedMeasure unif3 Fiso ∈ isoRiskSurface unif3 S3 ((3 / 7 : ℝ) * Real.log 2) :=
    ⟨inferInstance, impliedMeasure_absolutelyContinuous unif3 Fiso, Integrable.of_finite, by
      rw [← specificRisk_apply, risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      ring⟩
  have hne_iso : impliedMeasure unif3 Fiso ≠ eGeodesic unif3 S3 1 := fun heq ↦ by
    have hv := congrArg (fun μ : Measure (Fin 3) ↦ μ {1}) (he1 ▸ heq)
    rw [impliedMeasure_def, impliedMeasure_def, pFi, pS,
      withDensity_apply _ (measurableSet_singleton 1),
      withDensity_apply _ (measurableSet_singleton 1), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      unif3_singleton] at hv
    have hof := (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp
      (by simpa [smul_eq_mul] using hv :
        (1 / 3 : ℝ≥0∞) * ENNReal.ofReal (Fiso 1 / 1) = (1 / 3 : ℝ≥0∞) * ENNReal.ofReal (S3 1 / 1))
    have hr := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (hFi 1).le zero_le_one)
      (div_nonneg (hS 1).le zero_le_one)).mp hof
    norm_num [Fiso, S3, v3] at hr
  have hexp : ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S3 x)) unif3 = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ Integrable.of_finite
  have ht_r : (1 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet
      (fun x ↦ Real.log (S3 x)) unif3) := by rw [hexp, interior_univ]; trivial
  exact ⟨unif3, inferInstance, C, φ, Real.log, S3, H3p, f, F, F', Fiso, 1 / 2, rfl,
    by norm_num, by norm_num, hS, pS, by norm_num [S3, v3], hH, pH, by norm_num [H3p, v3],
    hf, by norm_num [f, v3], hF, by norm_num [F, v3], hF', pF', rF', by norm_num [F', v3],
    fun h ↦ by have := congrFun h 0; norm_num [F', F, v3] at this,
    hFi, pFi, hnec_c, hnec_h, hnec_i, hnec_rc,
    modifiedRRA_zero Real.log Real.exp Real.exp Real.exp 0,
    1, (3 / 7 : ℝ) * Real.log 2, ht_r, hrS, hβ, hne_iso,
    klDiv_eGeodesic_le_of_mem_isoRiskSurface unif3 S3 ht_r hrS hβ⟩

/-! ### 7. Pure-Hedge Value Envelope, `e`-Geodesic RRA Scaling, and Risk Neutralization -/

/-- Non-degenerate `Fin 3` witness instantiating `pureHedge_unconstrained_isMin_one`,
`phiDivergence_eq_zero_iff_ae_eq_one`, `pureHedge_value_strictMono_pos`,
`pureHedge_value_strictAnti_neg`, and `pureHedge_value_hasDerivAt`. -/
theorem witness_pureHedge_value_envelope :
    ∃ (m : Measure (Fin 3)) (_ : IsProbabilityMeasure m) (φ : ℝ → ℝ)
      (S Hp Hn : Fin 3 → ℝ) (V : ℝ → ℝ) (H' : ℝ → Fin 3 → ℝ) (r μ_h : ℝ),
      (∀ x, 0 < S x) ∧ price m S = 1 ∧ S 0 ≠ S 2 ∧
      (∀ x, 0 < Hp x) ∧ price m Hp = 1 ∧ Hp 0 ≠ Hp 2 ∧
      (∀ x, 0 < Hn x) ∧ price m Hn = 1 ∧ Hn 0 ≠ Hn 2 ∧
      0 < r ∧ 0 < μ_h ∧
      specificRisk m S Hp = r ∧ specificRisk m S Hn = -r ∧
      phiDivergence m φ (fun _ ↦ 1) = 0 ∧
      phiDivergence m φ (fun _ ↦ 1) ≤ phiDivergence m φ Hp ∧
      specificRisk m S (fun _ ↦ 1) = 0 ∧
      (∀ G : Fin 3 → ℝ, (∀ x, 0 < G x) → price m G = 1 →
        (phiDivergence m φ G = 0 ↔ G =ᵐ[m] fun _ ↦ 1)) ∧
      phiDivergence m φ (fun _ ↦ 1) < phiDivergence m φ Hp ∧
      phiDivergence m φ (fun _ ↦ 1) < phiDivergence m φ Hn ∧
      V r = phiDivergence m φ Hp ∧ H' r = Hp ∧
      (∀ r' ∈ Metric.ball r r, (∀ x, 0 < H' r' x) ∧ price m (H' r') = 1 ∧
        specificRisk m S (H' r') = r' ∧ phiDivergence m φ (H' r') = V r') ∧
      HasDerivAt V μ_h r := by
  have := prob_unif3
  let φ : ℝ → ℝ := fun y ↦ (y - 1) ^ 2
  let l2 : ℝ := Real.log 2
  have hl2_pos : 0 < l2 := Real.log_pos (by norm_num)
  have hl2_ne : l2 ≠ 0 := hl2_pos.ne'
  let r : ℝ := (1 / 3 : ℝ) * l2
  let μ_h : ℝ := 1 / l2
  let V : ℝ → ℝ := fun r' ↦ (3 / (2 * l2 ^ 2)) * r' ^ 2
  let H' : ℝ → Fin 3 → ℝ :=
    fun r' ↦ v3 (1 - 3 * r' / (2 * l2)) 1 (1 + 3 * r' / (2 * l2))
  have hS : ∀ x, 0 < S3 x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hHp : ∀ x, 0 < H3p x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hHn : ∀ x, 0 < H3n x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have pS : price unif3 S3 = 1 := price_v3 (by norm_num)
  have pHp : price unif3 H3p = 1 := price_v3 (by norm_num)
  have pHn : price unif3 H3n = 1 := price_v3 (by norm_num)
  have hr_pos : 0 < r := mul_pos (by norm_num) hl2_pos
  have hμ_pos : 0 < μ_h := one_div_pos.mpr hl2_pos
  have rHp : specificRisk unif3 S3 H3p = r := by
    rw [show H3p = v3 (1 / 2) 1 (3 / 2) from rfl,
      risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    dsimp [r, l2]; ring
  have rHn : specificRisk unif3 S3 H3n = -r := by
    rw [show H3n = v3 (3 / 2) 1 (1 / 2) from rfl,
      risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    dsimp [r, l2]; ring
  have hφ1 : φ 1 = 0 := by norm_num [φ]
  have hscvx : StrictConvexOn ℝ (Set.Ioi 0) φ :=
    StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) diffOn_sq1.continuousOn
      fun _ hx _ hy h ↦ mono_sq1 (interior_subset hx) (interior_subset hy) h
  have h1_pos : ∀ᵐ x ∂unif3, (0 : ℝ) < (fun _ ↦ 1) x := ae_of_all _ fun _ ↦ zero_lt_one
  have hEL1 : ∀ᵐ x ∂unif3,
      deriv φ ((fun _ : Fin 3 ↦ (1 : ℝ)) x) = 0 + 0 * Real.log (S3 x) :=
    ae_of_all _ fun _ ↦ by rw [deriv_sq1]; ring
  have hELp := hEL_H3 1 (Or.inl rfl)
  simp only [↓reduceIte] at hELp
  obtain ⟨hunc1, hunc2, hunc3⟩ :=
    pureHedge_unconstrained_isMin_one unif3 cvx_sq1 hφ1 (S := S3) (ae_of_all _ hHp) pHp
      Integrable.of_finite
  have hphi_Hp : phiDivergence unif3 φ H3p = 1 / 6 := by
    rw [phiDivergence_apply, int_unif3]; norm_num [φ, H3p, v3]
  have hVr : V r = phiDivergence unif3 φ H3p := by
    rw [hphi_Hp]; dsimp [V, r, l2]; field_simp [hl2_ne]; ring
  have hH'r : H' r = H3p := funext (forall_fin3
    (by dsimp [H', H3p, r]; rw [v3_0, v3_0]; field_simp [hl2_ne]; ring)
    rfl
    (by dsimp [H', H3p, r]; rw [v3_2, v3_2]; field_simp [hl2_ne]; ring))
  have hball : ∀ r' ∈ Metric.ball r r, (∀ x, 0 < H' r' x) ∧ price unif3 (H' r') = 1 ∧
      specificRisk unif3 S3 (H' r') = r' ∧ phiDivergence unif3 φ (H' r') = V r' := by
    intro r' hr'
    have hr'_bounds : 0 < r' ∧ r' < 2 * r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr'
      exact ⟨by linarith, by linarith⟩
    have hd_pos : 0 < 3 * r' / (2 * l2) := div_pos (by linarith) (by positivity)
    have hd_lt : 3 * r' / (2 * l2) < 1 :=
      (div_lt_one (by positivity)).mpr (by dsimp [r] at hr'_bounds; linarith)
    have hH'_pos : ∀ x, 0 < H' r' x := all_v3 (by linarith) zero_lt_one (by linarith)
    have hH'_price : price unif3 (H' r') = 1 := price_v3 (by ring)
    have hH'_risk : specificRisk unif3 S3 (H' r') = r' := by
      have h := risk_v3 (a := 1 - 3 * r' / (2 * l2)) (b := 1) (c := 1 + 3 * r' / (2 * l2))
        (by linarith) (by norm_num) (by linarith) (by ring)
      change specificRisk unif3 S3 (v3 (1 - 3 * r' / (2 * l2)) 1 (1 + 3 * r' / (2 * l2))) = r'
      rw [h]; dsimp [l2]; field_simp [hl2_ne]; ring
    have hH'_div : phiDivergence unif3 φ (H' r') = V r' := by
      rw [phiDivergence_apply, int_unif3]
      dsimp [H', φ, V]; rw [v3_0, v3_1, v3_2]
      field_simp [hl2_ne]; ring
    exact ⟨hH'_pos, hH'_price, hH'_risk, hH'_div⟩
  have hV_att : ∀ᶠ r' in 𝓝 r, ∃ H'' : Fin 3 → ℝ, (∀ᵐ x ∂unif3, 0 < H'' x) ∧
      price unif3 H'' = 1 ∧ specificRisk unif3 S3 H'' = r' ∧
      Integrable (fun x ↦ φ (H'' x)) unif3 ∧
      Integrable (fun x ↦ H'' x * Real.log (S3 x)) unif3 ∧
      phiDivergence unif3 φ H'' ≤ V r' :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds r hr_pos) fun r' hr' ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hball r' hr'
      exact ⟨H' r', ae_of_all _ h1, h2, h3, Integrable.of_finite, Integrable.of_finite, h4.le⟩
  have hV_diff : DifferentiableAt ℝ V r :=
    (((hasDerivAt_id r).pow 2).const_mul (3 / (2 * l2 ^ 2))).differentiableAt
  have hV_hd : HasDerivAt V μ_h r :=
    pureHedge_value_hasDerivAt unif3 cvx_sq1 diffOn_sq1 (ae_of_all _ hHp) pHp rHp
      Integrable.of_finite Integrable.of_finite hELp hVr hV_att hV_diff
  exact ⟨unif3, inferInstance, φ, S3, H3p, H3n, V, H', r, μ_h,
    hS, pS, by norm_num [S3, v3], hHp, pHp, by norm_num [H3p, v3],
    hHn, pHn, by norm_num [H3n, v3], hr_pos, hμ_pos, rHp, rHn, hunc1, hunc2, hunc3,
    fun G hG pG ↦ phiDivergence_eq_zero_iff_ae_eq_one unif3 hscvx hφ1 (ae_of_all _ hG) pG
      Integrable.of_finite,
    pureHedge_value_strictMono_pos unif3 hscvx diffOn_sq1 h1_pos (ae_of_all _ hHp)
      (price_one unif3) pHp (specificRisk_one unif3 S3) rHp le_rfl hr_pos
      Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite Integrable.of_finite hEL1,
    pureHedge_value_strictAnti_neg unif3 hscvx diffOn_sq1 (ae_of_all _ hHn) h1_pos
      pHn (price_one unif3) rHn (specificRisk_one unif3 S3) (neg_lt_zero.mpr hr_pos) le_rfl
      Integrable.of_finite Integrable.of_finite Integrable.of_finite
      Integrable.of_finite Integrable.of_finite hEL1,
    hVr, hH'r, hball, hV_hd⟩

/-- Joint witness instantiating `arrowPrattRRA_div_eq_of_eGeodesicProduct`,
`eq_of_isMinOn_klDiv_jointIsoRiskSurface`, `portfolioRisk_add_smul_eq_zero`,
`portfolioRisk_add_smul_eGeodesicProduct_eq_zero` (both `t = 1 > 0` and `t = -1 < 0`),
`portfolioRisk_add_smul_reciprocalProduct_eq_zero`, and `hedged_position_risk_neutral`. -/
theorem witness_eGeodesic_rra_and_riskNeutral :
    let mℝ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)
    let Sℝ : ℝ → ℝ := Real.exp
    ∃ (m : Measure (Fin 3)) (_ : IsProbabilityMeasure m) (S Hp Hn Ha : Fin 3 → ℝ)
      (β_iso : Measure (Fin 3)),
      let S_fam : Fin 2 → Fin 3 → ℝ := fun i ↦ if i = 0 then S else reciprocalProduct m S
      let r_fam : Fin 2 → ℝ :=
        fun i ↦ if i = 0 then (3 / 7 : ℝ) * Real.log 2 else -(3 / 7 : ℝ) * Real.log 2
      let β₁ : Measure (Fin 3) := eGeodesic m S 1
      NeZero mℝ ∧ Sℝ 0 ≠ Sℝ 1 ∧
      0 < arrowPrattRRA Real.log (Sℝ 0) ∧
      0 < arrowPrattRRA (crraUtility 2) (eGeodesicProduct mℝ Sℝ (1 / 2) 0) ∧
      arrowPrattRRA Real.log (Sℝ 0) /
        arrowPrattRRA (crraUtility 2) (eGeodesicProduct mℝ Sℝ (1 / 2) 0) = 1 / 2 ∧
      (∀ x, 0 < S x) ∧ price m S = 1 ∧ S 0 ≠ S 2 ∧
      (∀ x, 0 < Hp x) ∧ price m Hp = 1 ∧ Hp 0 ≠ Hp 2 ∧
      (∀ x, 0 < Hn x) ∧ price m Hn = 1 ∧ Hn 0 ≠ Hn 2 ∧
      (∀ x, 0 < Ha x) ∧ price m Ha = 1 ∧ Ha ≠ Hp ∧
      0 < portfolioRisk m S Hp ∧ portfolioRisk m S Hn < 0 ∧
      β₁ ∈ jointIsoRiskSurface m S_fam r_fam ∧
      β_iso ∈ jointIsoRiskSurface m S_fam r_fam ∧ β_iso ≠ β₁ ∧
      klDiv β₁ m ≠ ⊤ ∧
      (∀ β₂ ∈ jointIsoRiskSurface m S_fam r_fam,
        (∀ β ∈ jointIsoRiskSurface m S_fam r_fam, klDiv β₂ m ≤ klDiv β m) → β₁ = β₂) ∧
      (let α := -portfolioRisk m S Hn / specificRisk m S S
       0 ≤ α ∧ portfolioRisk m S (fun x ↦ Hn x + α * S x) = 0 ∧
         impliedMeasure m (fun x ↦ Hn x + α * S x) =
           mGeodesic (impliedMeasure m Hn) (impliedMeasure m S) (α / (price m Hn + α))) ∧
      (let α := -portfolioRisk m S Hn / specificRisk m S (eGeodesicProduct m S 1)
       0 ≤ α ∧ portfolioRisk m S (fun x ↦ Hn x + α * eGeodesicProduct m S 1 x) = 0 ∧
         impliedMeasure m (fun x ↦ Hn x + α * eGeodesicProduct m S 1 x) =
           mGeodesic (impliedMeasure m Hn) (eGeodesic m S 1) (α / (price m Hn + α))) ∧
      (let α := -portfolioRisk m S Hp / specificRisk m S (eGeodesicProduct m S (-1))
       0 ≤ α ∧ portfolioRisk m S (fun x ↦ Hp x + α * eGeodesicProduct m S (-1) x) = 0 ∧
         impliedMeasure m (fun x ↦ Hp x + α * eGeodesicProduct m S (-1) x) =
           mGeodesic (impliedMeasure m Hp) (eGeodesic m S (-1)) (α / (price m Hp + α))) ∧
      (let α := -portfolioRisk m S Hp / specificRisk m S (reciprocalProduct m S)
       0 ≤ α ∧ portfolioRisk m S (fun x ↦ Hp x + α * reciprocalProduct m S x) = 0 ∧
         impliedMeasure m (fun x ↦ Hp x + α * reciprocalProduct m S x) =
           mGeodesic (impliedMeasure m Hp) (eGeodesic m S (-1)) (α / (price m Hp + α))) ∧
      (specificRisk m S Hp = specificRisk m S Ha ∧
       price m (fun x ↦ Ha x - price m Ha * Hp x) = 0 ∧
       ∫ x, (Ha x - price m Ha * Hp x) * Real.log (S x) ∂m = 0) := by
  let mℝ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)
  let Sℝ : ℝ → ℝ := Real.exp
  have hmℝ_ne : NeZero mℝ := ⟨fun h ↦ by
    have hu := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h
    simp [mℝ] at hu⟩
  have h_intℝ : Integrable (fun z ↦ (Sℝ z) ^ (1 / 2 : ℝ)) mℝ :=
    (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  have hZℝ_pos : 0 < price mℝ (fun z ↦ (Sℝ z) ^ (1 / 2 : ℝ)) :=
    price_pos mℝ h_intℝ (ae_of_all _ fun z ↦ Real.rpow_pos_of_pos (Real.exp_pos z) _)
  have h_log_ev : deriv Real.log =ᶠ[𝓝 (1 : ℝ)] fun y : ℝ ↦ y⁻¹ :=
    (eventually_gt_nhds zero_lt_one).mono fun _ hy ↦ (Real.hasDerivAt_log hy.ne').deriv
  have h_log_hd : HasDerivAt (deriv Real.log) (-1 : ℝ) 1 := by
    rw [h_log_ev.hasDerivAt_iff]
    simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hu_pos : ∀ y : ℝ, 0 < eGeodesicProduct mℝ Sℝ (1 / 2) y := fun y ↦
    div_pos (Real.rpow_pos_of_pos (Real.exp_pos y) _) hZℝ_pos
  have hEL_Sℝ : ∀ᶠ y in 𝓝 (0 : ℝ), Sℝ y * deriv Real.log (Sℝ y) = 1 :=
    Eventually.of_forall fun y ↦ by
      rw [(Real.hasDerivAt_log (Real.exp_pos y).ne').deriv, mul_inv_cancel₀ (Real.exp_pos y).ne']
  have hEL_tℝ : ∀ᶠ y in 𝓝 (0 : ℝ),
      Sℝ y * deriv (crraUtility 2) (eGeodesicProduct mℝ Sℝ (1 / 2) y) =
        (price mℝ (fun z ↦ (Sℝ z) ^ (1 / 2 : ℝ))) ^ (2 : ℝ) :=
    Eventually.of_forall fun y ↦ by
      rw [deriv_crraUtility 2 (hu_pos y), eGeodesicProduct_apply,
        Real.div_rpow (Real.rpow_pos_of_pos (Real.exp_pos y) _).le hZℝ_pos.le,
        ← Real.rpow_mul (Real.exp_pos y).le,
        show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
        Real.rpow_neg hZℝ_pos.le, div_inv_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Real.exp_pos y).ne', one_mul]
  have h_rra_div : arrowPrattRRA Real.log (Sℝ 0) /
      arrowPrattRRA (crraUtility 2) (eGeodesicProduct mℝ Sℝ (1 / 2) 0) = 1 / 2 :=
    arrowPrattRRA_div_eq_of_eGeodesicProduct mℝ (ae_of_all _ Real.exp_pos) h_intℝ
      (Real.exp_pos 0) (Real.exp_pos 0) Real.differentiableAt_exp Real.differentiableAt_exp
      (by simp) (by dsimp only [Sℝ]; simp)
      (by rw [show Sℝ 0 = 1 from Real.exp_zero]; exact h_log_hd.differentiableAt)
      (hasDerivAt_deriv_crraUtility 2 (hu_pos 0)).differentiableAt
      (by rw [show Sℝ 0 = 1 from Real.exp_zero, (Real.hasDerivAt_log one_ne_zero).deriv]
          norm_num)
      (by rw [deriv_crraUtility 2 (hu_pos 0)]; exact (Real.rpow_pos_of_pos (hu_pos 0) _).ne')
      (by rw [show Sℝ 0 = 1 from Real.exp_zero, h_log_hd.deriv]; norm_num)
      (by rw [deriv_deriv_crraUtility 2 (hu_pos 0)]
          exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (hu_pos 0) _).ne')
      hEL_Sℝ hEL_tℝ
  have h_rra_S : 0 < arrowPrattRRA Real.log (Sℝ 0) := by
    rw [arrowPrattRRA_apply, show Sℝ 0 = 1 from Real.exp_zero,
      (Real.hasDerivAt_log one_ne_zero).deriv, h_log_hd.deriv]
    norm_num
  have h_rra_t : 0 < arrowPrattRRA (crraUtility 2) (eGeodesicProduct mℝ Sℝ (1 / 2) 0) := by
    rw [arrowPrattRRA_crraUtility 2 (hu_pos 0)]; norm_num
  have := prob_unif3
  let Fiso : Fin 3 → ℝ := v3 (9 / 14) (3 / 7) (27 / 14)
  let S_fam : Fin 2 → Fin 3 → ℝ := fun i ↦ if i = 0 then S3 else reciprocalProduct unif3 S3
  let r_fam : Fin 2 → ℝ :=
    fun i ↦ if i = 0 then (3 / 7 : ℝ) * Real.log 2 else -(3 / 7 : ℝ) * Real.log 2
  have hS : ∀ x, 0 < S3 x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hHp : ∀ x, 0 < H3p x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hHn : ∀ x, 0 < H3n x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hHa : ∀ x, 0 < H3a x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have hFi : ∀ x, 0 < Fiso x := all_v3 (by norm_num) (by norm_num) (by norm_num)
  have pS : price unif3 S3 = 1 := price_v3 (by norm_num)
  have pHp : price unif3 H3p = 1 := price_v3 (by norm_num)
  have pHn : price unif3 H3n = 1 := price_v3 (by norm_num)
  have pHa : price unif3 H3a = 1 := price_v3 (by norm_num)
  have pFi : price unif3 Fiso = 1 := price_v3 (by norm_num)
  have : IsProbabilityMeasure (impliedMeasure unif3 S3) :=
    isProbabilityMeasure_impliedMeasure unif3 (ae_of_all _ fun x ↦ (hS x).le)
      (by rw [pS]; norm_num)
  have : IsProbabilityMeasure (impliedMeasure unif3 Fiso) :=
    isProbabilityMeasure_impliedMeasure unif3 (ae_of_all _ fun x ↦ (hFi x).le)
      (by rw [pFi]; norm_num)
  have : IsProbabilityMeasure (eGeodesic unif3 S3 1) :=
    isProbabilityMeasure_eGeodesic unif3 Integrable.of_finite
  have rHp : specificRisk unif3 S3 H3p = (1 / 3 : ℝ) * Real.log 2 := by
    rw [show H3p = v3 (1 / 2) 1 (3 / 2) from rfl,
      risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ring
  have rHn : specificRisk unif3 S3 H3n = -(1 / 3 : ℝ) * Real.log 2 := by
    rw [show H3n = v3 (3 / 2) 1 (1 / 2) from rfl,
      risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ring
  have rHa : specificRisk unif3 S3 H3a = (1 / 3 : ℝ) * Real.log 2 := by
    rw [show H3a = v3 (3 / 4) (1 / 2) (7 / 4) from rfl,
      risk_v3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ring
  have hpr_p : 0 < portfolioRisk unif3 S3 H3p := by
    rw [portfolioRisk_apply, pHp, one_mul, rHp]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hpr_n : portfolioRisk unif3 S3 H3n < 0 := by
    rw [portfolioRisk_apply, pHn, one_mul, rHn]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num))
  have he1 := eGeodesic_one unif3 (ae_of_all _ hS)
  have hrS : distRisk unif3 S3 (eGeodesic unif3 S3 1) = (3 / 7 : ℝ) * Real.log 2 := by
    have h := risk_v3 (a := 3 / 7) (b := 6 / 7) (c := 12 / 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [he1, ← specificRisk_apply]
    change specificRisk unif3 S3 (v3 (3 / 7) (6 / 7) (12 / 7)) = _
    rw [h]; ring
  have hfin2 : ∀ {P : Fin 2 → Prop}, P 0 → P 1 → ∀ i, P i := fun h0 h1 i ↦
    match i with
    | ⟨0, _⟩ => h0
    | ⟨1, _⟩ => h1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hβ₁_mem : eGeodesic unif3 S3 1 ∈ jointIsoRiskSurface unif3 S_fam r_fam := by
    refine ⟨inferInstance, eGeodesic_absolutelyContinuous unif3 S3 1,
      fun _ ↦ Integrable.of_finite, hfin2 ?_ ?_⟩
    · simp only [S_fam, r_fam, ↓reduceIte]; exact hrS
    · simp only [S_fam, r_fam, h10, ↓reduceIte]
      rw [distRisk_reciprocalProduct unif3 (eGeodesic unif3 S3 1) (ae_of_all _ hS)
        (ae_of_all _ hS) Integrable.of_finite Integrable.of_finite Integrable.of_finite, hrS]
      ring
  have hrFi : distRisk unif3 S3 (impliedMeasure unif3 Fiso) = (3 / 7 : ℝ) * Real.log 2 := by
    have h := risk_v3 (a := 9 / 14) (b := 3 / 7) (c := 27 / 14)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← specificRisk_apply]
    change specificRisk unif3 S3 (v3 (9 / 14) (3 / 7) (27 / 14)) = _
    rw [h]; ring
  have hβiso_mem : impliedMeasure unif3 Fiso ∈ jointIsoRiskSurface unif3 S_fam r_fam := by
    refine ⟨inferInstance, impliedMeasure_absolutelyContinuous unif3 Fiso,
      fun _ ↦ Integrable.of_finite, hfin2 ?_ ?_⟩
    · simp only [S_fam, r_fam, ↓reduceIte]; exact hrFi
    · simp only [S_fam, r_fam, h10, ↓reduceIte]
      rw [distRisk_reciprocalProduct unif3 (impliedMeasure unif3 Fiso) (ae_of_all _ hS)
        (ae_of_all _ hS) Integrable.of_finite Integrable.of_finite Integrable.of_finite, hrFi]
      ring
  have hβiso_ne : impliedMeasure unif3 Fiso ≠ eGeodesic unif3 S3 1 := fun heq ↦ by
    have hv := congrArg (fun μ : Measure (Fin 3) ↦ ∫ x, v3 0 1 0 x ∂μ) (heq.trans he1)
    rw [integral_impliedMeasure unif3 Measurable.of_discrete.aemeasurable
        (ae_of_all _ fun x ↦ (hFi x).le),
      integral_impliedMeasure unif3 Measurable.of_discrete.aemeasurable
        (ae_of_all _ fun x ↦ (hS x).le),
      pFi, pS, div_one, div_one, int_unif3, int_unif3] at hv
    norm_num [Fiso, S3, v3] at hv
  have hexp : ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S3 x)) unif3 = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ Integrable.of_finite
  have ht0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet
      (fun x ↦ Real.log (S3 x)) unif3) := by rw [hexp, interior_univ]; trivial
  have ht1 : (1 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet
      (fun x ↦ Real.log (S3 x)) unif3) := by rw [hexp, interior_univ]; trivial
  have ht_neg1 : (-1 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet
      (fun x ↦ Real.log (S3 x)) unif3) := by rw [hexp, interior_univ]; trivial
  have hβ₁_fin : klDiv (eGeodesic unif3 S3 1) unif3 ≠ ⊤ :=
    klDiv_ne_top (eGeodesic_absolutelyContinuous unif3 S3 1) Integrable.of_finite
  have hβ₁_min : ∀ β ∈ jointIsoRiskSurface unif3 S_fam r_fam,
      klDiv (eGeodesic unif3 S3 1) unif3 ≤ klDiv β unif3 := fun β hβ ↦ by
    rcases hβ with ⟨hβ_prob, hβ_ac, hβ_int, hβ_risk⟩
    have hi0 := hβ_int 0
    have hr0 := hβ_risk 0
    simp only [S_fam, ↓reduceIte] at hi0
    simp only [S_fam, r_fam, ↓reduceIte] at hr0
    exact klDiv_eGeodesic_le_of_mem_isoRiskSurface unif3 S3 ht1 hrS ⟨hβ_prob, hβ_ac, hi0, hr0⟩
  have hS_ne_one : ¬ (S3 =ᵐ[unif3] fun _ ↦ 1) := fun h ↦ by
    have := ae_unif3 h 0; norm_num [S3, v3] at this
  have hS_not_const : ¬ ∃ c : ℝ, S3 =ᵐ[unif3] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have h0 := ae_unif3 hc 0; have h2 := ae_unif3 hc 2
    norm_num [S3, v3] at h0 h2; linarith
  have hlogS_not_const : ¬ ∃ c : ℝ, (fun x ↦ Real.log (S3 x)) =ᵐ[unif3] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have h0 := ae_unif3 hc 0; have h2 := ae_unif3 hc 2
    simp only [log_S3_0, log_S3_2] at h0 h2
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hd := portfolioRisk_add_smul_eq_zero unif3 (P := H3n) (S := S3)
    Integrable.of_finite Integrable.of_finite
    (ae_of_all _ fun x ↦ (hHn x).le) (ae_of_all _ hS) pS
    Integrable.of_finite Integrable.of_finite Integrable.of_finite
    Integrable.of_finite Integrable.of_finite hS_ne_one hpr_n.le
  have he_pos := portfolioRisk_add_smul_eGeodesicProduct_eq_zero unif3 (P := H3n) (S := S3)
    (t := 1) Integrable.of_finite (ae_of_all _ fun x ↦ (hHn x).le) (ae_of_all _ hS)
    hlogS_not_const ht0 ht1 Integrable.of_finite (Or.inl ⟨zero_lt_one, hpr_n.le⟩)
  have he_neg := portfolioRisk_add_smul_eGeodesicProduct_eq_zero unif3 (P := H3p) (S := S3)
    (t := -1) Integrable.of_finite (ae_of_all _ fun x ↦ (hHp x).le) (ae_of_all _ hS)
    hlogS_not_const ht0 ht_neg1 Integrable.of_finite (Or.inr ⟨by norm_num, hpr_p.le⟩)
  have hrec := portfolioRisk_add_smul_reciprocalProduct_eq_zero unif3 (P := H3p) (S := S3)
    Integrable.of_finite Integrable.of_finite (ae_of_all _ fun x ↦ (hHp x).le)
    (ae_of_all _ hS) Integrable.of_finite Integrable.of_finite Integrable.of_finite
    hS_not_const hpr_p.le
  have h_risk_eq : specificRisk unif3 S3 H3p = specificRisk unif3 S3 H3a :=
    rHp.trans rHa.symm
  have hh := hedged_position_risk_neutral unif3 (ae_of_all _ fun x ↦ (hHa x).le)
    Integrable.of_finite (ae_of_all _ fun x ↦ (hHp x).le) Integrable.of_finite pHp
    Integrable.of_finite Integrable.of_finite h_risk_eq
  exact ⟨unif3, inferInstance, S3, H3p, H3n, H3a, impliedMeasure unif3 Fiso,
    hmℝ_ne, Real.exp_injective.ne zero_ne_one, h_rra_S, h_rra_t, h_rra_div,
    hS, pS, by norm_num [S3, v3], hHp, pHp, by norm_num [H3p, v3],
    hHn, pHn, by norm_num [H3n, v3], hHa, pHa,
    fun h ↦ by have := congrFun h 0; norm_num [H3a, H3p, v3] at this,
    hpr_p, hpr_n, hβ₁_mem, hβiso_mem, hβiso_ne, hβ₁_fin,
    fun β₂ hβ₂_mem hβ₂_min ↦
      eq_of_isMinOn_klDiv_jointIsoRiskSurface unif3 S_fam r_fam hβ₁_mem hβ₂_mem hβ₁_min hβ₂_min
        hβ₁_fin,
    ⟨hd.1, hd.2.1, hd.2.2 (by rw [pHn]; exact zero_lt_one)⟩,
    ⟨he_pos.1, he_pos.2.1, he_pos.2.2 (by rw [pHn]; exact zero_lt_one)⟩,
    ⟨he_neg.1, he_neg.2.1, he_neg.2.2 (by rw [pHp]; exact zero_lt_one)⟩,
    ⟨hrec.1, hrec.2.1, hrec.2.2 (by rw [pHp]; exact zero_lt_one)⟩,
    ⟨h_risk_eq, hh.1, hh.2⟩⟩

end Papers.arxiv_2206_08753

end
