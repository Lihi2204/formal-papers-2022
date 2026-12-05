module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Michael Gastpar,
   "From Generalisation Error to Transportation-cost Inequalities and Back", arXiv:2202.03956
   (v1), https://arxiv.org/abs/2202.03956. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03956.Duality
public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import PaperLib.InformationTheory.KullbackLeibler.Transport

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Formal Counterexamples to Compiled-Source Discrepancies (`arXiv:2202.03956v1`)

This module provides self-contained Lean 4 counterexamples on canonical carriers for the five
compiled-source statements in Amedeo Roberto Esposito and Michael Gastpar,
*From Generalisation Error to Transportation-cost Inequalities and Back* (`arXiv:2202.03956v1`),
that fail as printed without their repaired hypotheses:

1. `Papers.arxiv_2202_03956.erratum1_theorem1_primal_genInv_counterexample`: Theorem 1
   (, line 235) prints `inf {s : φ(s) ≥ t}` instead of
   `inf {s ≥ 0 : φ⋆(s) ≥ t}`.
2. `Papers.arxiv_2202_03956.erratum2_corollary1_unnormalized_measure_counterexample`: Corollary 1
   (, lines 288–295) omits the normalization hypothesis that `ν` is a
   probability measure.
3. `Papers.arxiv_2202_03956.erratum3_theoremDiamond_uncentered_lipschitz_counterexample`:
   Theorem$^\diamond$ (Eq. `(4)`, lines 174–184) omits centering `∫ f dμ = 0` for `1`-Lipschitz
   functions.
4. `Papers.arxiv_2202_03956.erratum4_theorem2_negative_psi_counterexample`: Theorem 2
   (, lines 402–417) omits nonnegativity `0 ≤ ψ(ν)`.
5. `Papers.arxiv_2202_03956.erratum5_theorem3_fixed_const_converse_counterexample`: Theorem 3
   (, Eqs. `(25)`–`(27)`, lines 498–522) omits `∫ f dμ = 0` and `0 < lam`,
   and fails the fixed-`c` converse from Eq. `(26)` (resp. Eq. `(27)`) to Eq. `(25)`.

## Source correspondence

* `conference_041818.tex`:
  - Eq. `(4)` (lines 174–184), Theorem 1 (, line 235),
    Corollary 1 (, lines 288–295),
    Theorem 2 (, lines 402–417),
    Theorem 3 (, Eqs. `(25)`–`(27)`, lines 498–522).

## Formalization Notes

All five theorems in this module are formal counterexamples to the unamended statements in
`arXiv:2202.03956v1`, paired with the repaired results in `Duality.lean`, `Transport.lean`, and
`HellingerTransport.lean`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace Papers.arxiv_2202_03956

/-! ### Private Helpers on `Bool` and `rademacherMeasure` -/

section Helpers

private noncomputable def boolUniform : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false

private lemma isProbabilityMeasure_boolUniform : IsProbabilityMeasure boolUniform where
  measure_univ := by
    rw [boolUniform, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
      ← one_div]
    exact ENNReal.add_halves 1

private lemma boolUniform_singleton (b : Bool) : boolUniform {b} = 2⁻¹ := by
  cases b <;>
    simp [boolUniform, add_apply, smul_apply, Measure.dirac_apply', ENNReal.smul_def]

private lemma boolUniform_real_singleton (b : Bool) : boolUniform.real {b} = 1 / 2 := by
  rw [Measure.real, boolUniform_singleton]
  norm_num

private lemma integral_boolUniform (g : Bool → ℝ) :
    ∫ x, g x ∂boolUniform = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  have : IsProbabilityMeasure boolUniform := isProbabilityMeasure_boolUniform
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul, boolUniform_real_singleton]

private lemma cosh_le_exp_half_sq (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  have : IsProbabilityMeasure boolUniform := isProbabilityMeasure_boolUniform
  let Y : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hsub :=
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := Y) (a := -1) (b := 1)
      (μ := boolUniform) AEMeasurable.of_discrete
      (ae_of_all _ fun b ↦ by cases b <;> simp [Y])
      (by rw [integral_boolUniform]; norm_num [Y])
  have hmgf := hsub.mgf_le t
  rw [mgf, integral_boolUniform] at hmgf
  have hcosh : (1 / 2 : ℝ) * Real.exp (t * Y true) + (1 / 2 : ℝ) * Real.exp (t * Y false) =
      Real.cosh t := by simp [Y, Real.cosh_eq]; ring
  have hparam : (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 = 1 := by
    ext; simp; norm_num
  rw [hcosh, hparam, NNReal.coe_one, one_mul] at hmgf
  exact hmgf

private lemma rademacherMeasure_real_singleton_one : rademacherMeasure.real {1} = 1 / 2 := by
  rw [Measure.real, rademacherMeasure_singleton_one]
  norm_num

private lemma integral_rademacherMeasure (g : ℝ → ℝ) :
    ∫ x, g x ∂rademacherMeasure = (1 / 2 : ℝ) * g 1 + (1 / 2 : ℝ) * g (-1) := by
  have hi (x : ℝ) : Integrable g ((2⁻¹ : ℝ≥0) • Measure.dirac x) := by
    rw [ENNReal.smul_def]
    exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [rademacherMeasure_def, integral_add_measure (hi 1) (hi (-1)),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac]
  simp only [NNReal.smul_def]
  norm_num

end Helpers

/-! ### Erratum 1: Primal vs. Conjugate Generalized Inverse in Theorem 1 -/

/-- Counterexample showing that replacing the conjugate generalized inverse
`halfLineGenInv (youngConjugate φ)` with the primal generalized inverse `halfLineGenInv φ` in the
variational expectation bound fails: on `Bool` with `φ(lam) = 2 * lam ^ 2` (`1`-strongly convex),
`μ = (1/2) δ_true + (1/2) δ_false`, `ψ(g) = log (∫ exp g dμ)`, `f(true) = 1`, `f(false) = -1`, and
`ν = δ_true`, all hypotheses hold with `ψ⋆(ν) = log 2`, yet
`halfLineGenInv φ (log 2) = √(log 2 / 2) < 1 = ccSignedPairing f ν`, whereas
`halfLineGenInv (youngConjugate φ) (log 2) = √(8 * log 2) ≥ 1`. -/
theorem erratum1_theorem1_primal_genInv_counterexample :
    let φ : ℝ → ℝ := fun lam ↦ 2 * lam ^ 2
    let μ : Measure Bool :=
      (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false
    let ψ : C_c(Bool, ℝ) → ℝ := fun g ↦ Real.log (∫ x, Real.exp (g x) ∂μ)
    let f : C_c(Bool, ℝ) :=
      ⟨⟨fun b ↦ if b then 1 else -1, continuous_of_discreteTopology⟩,
        HasCompactSupport.of_compactSpace _⟩
    let ν : Measure Bool := Measure.dirac true
    StrongConvexOn Set.univ 1 φ ∧
      (∀ lam : ℝ, 0 < lam → ψ (lam • f) ≤ φ lam) ∧
      TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν.toSignedMeasure =
        ((Real.log 2 : ℝ) : EReal) ∧
      halfLineGenInv φ (Real.log 2) = √(Real.log 2 / 2) ∧
      ccSignedPairing f ν.toSignedMeasure = 1 ∧
      halfLineGenInv φ (Real.log 2) < ccSignedPairing f ν.toSignedMeasure ∧
      halfLineGenInv (youngConjugate φ) (Real.log 2) = √(8 * Real.log 2) ∧
      ccSignedPairing f ν.toSignedMeasure ≤ halfLineGenInv (youngConjugate φ) (Real.log 2) := by
  let φ : ℝ → ℝ := fun lam ↦ 2 * lam ^ 2
  let ψ : C_c(Bool, ℝ) → ℝ := fun g ↦ Real.log (∫ x, Real.exp (g x) ∂boolUniform)
  let f : C_c(Bool, ℝ) :=
    ⟨⟨fun b ↦ if b then 1 else -1, continuous_of_discreteTopology⟩,
      HasCompactSupport.of_compactSpace _⟩
  let ν : Measure Bool := Measure.dirac true
  have hconv : StrongConvexOn Set.univ 1 φ := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun x : ℝ ↦ φ x - 1 / 2 * ‖x‖ ^ 2) = fun x ↦ (3 / 2 : ℝ) * x ^ 2 := by
      ext x; simp [φ, Real.norm_eq_abs, sq_abs]; ring
    rw [heq]
    exact (Even.convexOn_pow (by decide : Even 2)).smul (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hbound : ∀ lam : ℝ, 0 < lam → ψ (lam • f) ≤ φ lam := by
    intro lam _
    dsimp [ψ]
    rw [integral_boolUniform]
    have hcosh : (1 / 2 : ℝ) * Real.exp (lam * f true) +
        (1 / 2 : ℝ) * Real.exp (lam * f false) = Real.cosh lam := by
      simp [f, Real.cosh_eq]; ring
    rw [hcosh, Real.log_le_iff_le_exp (Real.cosh_pos lam)]
    exact (cosh_le_exp_half_sq lam).trans
      (Real.exp_le_exp.2 (by dsimp [φ]; nlinarith [sq_nonneg lam]))
  have hpair (g : C_c(Bool, ℝ)) : ccSignedPairing g ν.toSignedMeasure = g true := by
    rw [ccSignedPairing_toSignedMeasure g ν, integral_dirac]
  have hfc_le :
      TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν.toSignedMeasure ≤
        ((Real.log 2 : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le ccSignedPairing fun g ↦ ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hpair g]
    dsimp [ψ]
    rw [integral_boolUniform]
    have hpos1 : 0 < (1 / 2 : ℝ) * Real.exp (g true) := by positivity
    have hpos2 : 0 < (1 / 2 : ℝ) * Real.exp (g false) := by positivity
    have hlog : Real.log ((1 / 2 : ℝ) * Real.exp (g true)) ≤
        Real.log ((1 / 2 : ℝ) * Real.exp (g true) + (1 / 2 : ℝ) * Real.exp (g false)) :=
      Real.log_le_log hpos1 (by linarith)
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at hlog
    linarith
  have hfc :
      TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν.toSignedMeasure =
        ((Real.log 2 : ℝ) : EReal) := by
    refine le_antisymm hfc_le ?_
    have hF_top : TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal))
        ν.toSignedMeasure ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hfc_le
    have hF_bot : TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal))
        ν.toSignedMeasure ≠ ⊥ := by
      have hsub0 := TauCeti.sub_le_fenchelConjugate ccSignedPairing
        (fun g ↦ (ψ g : EReal)) (0 : C_c(Bool, ℝ)) ν.toSignedMeasure
      exact ne_bot_of_le_ne_bot (by rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _) hsub0
    rw [← EReal.coe_toReal hF_top hF_bot, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hε)
    let M : ℝ := max 0 (-Real.log (Real.exp ε - 1))
    let g₀ : C_c(Bool, ℝ) :=
      ⟨⟨fun b ↦ if b then 0 else -M, continuous_of_discreteTopology⟩,
        HasCompactSupport.of_compactSpace _⟩
    have hsub := TauCeti.sub_le_fenchelConjugate ccSignedPairing
      (fun g ↦ (ψ g : EReal)) g₀ ν.toSignedMeasure
    have hM_le : Real.exp (-M) ≤ Real.exp ε - 1 :=
      (Real.le_log_iff_exp_le hexp_pos).1
        (by linarith [le_max_right (0 : ℝ) (-Real.log (Real.exp ε - 1))])
    have hψ_le : ψ g₀ ≤ ε - Real.log 2 := by
      dsimp [ψ]
      rw [integral_boolUniform]
      have hg0 : (1 / 2 : ℝ) * Real.exp (g₀ true) + (1 / 2 : ℝ) * Real.exp (g₀ false) =
          (1 + Real.exp (-M)) / 2 := by simp [g₀]; ring
      rw [hg0, Real.log_le_iff_le_exp (by positivity), Real.exp_sub, Real.exp_log (by norm_num)]
      linarith
    have hval : ((Real.log 2 - ε : ℝ) : EReal) ≤
        ((ccSignedPairing g₀ ν.toSignedMeasure : EReal) - (ψ g₀ : EReal)) := by
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hpair g₀]
      simp only [g₀, ContinuousMap.coe_mk, CompactlySupportedContinuousMap.coe_mk, ↓reduceIte]
      linarith
    have hle := hval.trans hsub
    rw [← EReal.coe_toReal hF_top hF_bot, EReal.coe_le_coe_iff] at hle
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
    have h2 : Real.log (1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) :=
      (Real.log_le_iff_le_exp (by norm_num)).2 (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h2
    linarith
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).2
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hprimal_inv : halfLineGenInv φ (Real.log 2) = √(Real.log 2 / 2) := by
    have hφ_eq : φ = fun y : ℝ ↦ y ^ 2 / (2 * (1 / 4 : ℝ)) := by ext y; dsimp [φ]; ring
    rw [hφ_eq, halfLineGenInv_quadratic (by norm_num) hlog2_pos.le]
    congr 1; ring
  have hf_val : ccSignedPairing f ν.toSignedMeasure = 1 := by rw [hpair f]; simp [f]
  have hlt_primal : halfLineGenInv φ (Real.log 2) < ccSignedPairing f ν.toSignedMeasure := by
    rw [hprimal_inv, hf_val, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hconj_inv : halfLineGenInv (youngConjugate φ) (Real.log 2) = √(8 * Real.log 2) := by
    have hφ_eq : φ = fun x : ℝ ↦ x ^ 2 * 4 / 2 := by ext x; dsimp [φ]; ring
    have hset : {s : ℝ | 0 ≤ s ∧ Real.log 2 ≤ youngConjugate φ s} =
        {s : ℝ | 0 ≤ s ∧ Real.log 2 ≤ s ^ 2 / (2 * 4)} := by
      ext s
      refine and_congr_right fun hs0 ↦ ?_
      rw [hφ_eq, youngConjugate_quadratic (by norm_num) hs0]
    rw [halfLineGenInv_def, hset, ← halfLineGenInv_def,
      halfLineGenInv_quadratic (by norm_num) hlog2_pos.le]
    congr 1; ring
  have hle_conj : ccSignedPairing f ν.toSignedMeasure ≤
      halfLineGenInv (youngConjugate φ) (Real.log 2) := by
    rw [hf_val, hconj_inv, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨hconv, hbound, hfc, hprimal_inv, hf_val, hlt_primal, hconj_inv, hle_conj⟩

/-! ### Erratum 2: Unnormalized Measure Failure in Sub-Gaussian KL Bound -/

/-- Counterexample showing that the sub-Gaussian Kullback–Leibler expectation bound requires `ν` to
be a probability measure (`IsProbabilityMeasure ν`): on `Bool` with
`μ = (1/2) δ_true + (1/2) δ_false`, `X(true) = 1`, `X(false) = -1` (zero-mean and `1`-sub-Gaussian
under `μ`), and the unnormalized measure `ν = 10 • δ_true`, one has `ν ≪ μ` and `klDiv ν μ ≠ ∞`,
yet `∫ X dν = 10` exceeds both `√(2 * (1 / 4) * (klDiv ν μ).toReal)` and
`√(2 * 1 * (klDiv ν μ).toReal)`. -/
theorem erratum2_corollary1_unnormalized_measure_counterexample :
    let μ : Measure Bool :=
      (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false
    let X : Bool → ℝ := fun b ↦ if b then 1 else -1
    let ν : Measure Bool := (10 : ℝ≥0) • Measure.dirac true
    IsProbabilityMeasure μ ∧
      (∫ x, X x ∂μ = 0) ∧
      HasSubgaussianMGF X 1 μ ∧
      ν ≪ μ ∧
      klDiv ν μ ≠ ∞ ∧
      √(2 * (1 / 4) * (klDiv ν μ).toReal) < ∫ x, X x ∂ν ∧
      √(2 * (1 : ℝ) * (klDiv ν μ).toReal) < ∫ x, X x ∂ν := by
  let X : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ν : Measure Bool := (10 : ℝ≥0) • Measure.dirac true
  have : IsProbabilityMeasure boolUniform := isProbabilityMeasure_boolUniform
  have hmean : ∫ x, X x ∂boolUniform = 0 := by rw [integral_boolUniform]; norm_num [X]
  have hsub : HasSubgaussianMGF X 1 boolUniform := by
    refine ⟨fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    rw [mgf, integral_boolUniform]
    have hcosh : (1 / 2 : ℝ) * Real.exp (t * X true) + (1 / 2 : ℝ) * Real.exp (t * X false) =
        Real.cosh t := by simp [X, Real.cosh_eq]; ring
    rw [hcosh]
    simpa using cosh_le_exp_half_sq t
  have hac : ν ≪ boolUniform := by
    refine TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦ ?_
    rw [boolUniform_singleton]; simp
  have hllr_int : Integrable (llr ν boolUniform) ν := Integrable.of_finite
  have hkl_ne_top : klDiv ν boolUniform ≠ ∞ := klDiv_ne_top hac hllr_int
  have hν_int : ∫ x, X x ∂ν = 10 := by
    rw [integral_smul_nnreal_measure, integral_dirac]
    simp [X, NNReal.smul_def]
  have hkl_le : (klDiv ν boolUniform).toReal ≤ 41 := by
    rw [toReal_klDiv hac hllr_int, integral_smul_nnreal_measure, integral_dirac, probReal_univ]
    have hν_univ : ν.real Set.univ = 10 := by
      rw [Measure.real, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
      norm_num
    have hν_true : ν.real {true} = 10 := by
      rw [Measure.real, smul_apply, Measure.dirac_apply_of_mem (mem_singleton true),
        ENNReal.smul_def, smul_eq_mul, mul_one]
      norm_num
    rw [hν_univ, Measure.llr_eq_log_real_div_real_singleton ν boolUniform true
      (by rw [boolUniform_singleton]; simp) (measure_ne_top boolUniform _),
      hν_true, boolUniform_real_singleton]
    have hlog20 : Real.log (10 / (1 / 2 : ℝ)) < 5 := by
      rw [show (10 / (1 / 2 : ℝ)) = 20 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (20 : ℝ) < (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    simp only [NNReal.smul_def]
    norm_num at *
    linarith
  have hkl_nonneg : 0 ≤ (klDiv ν boolUniform).toReal := ENNReal.toReal_nonneg
  have hlt_quarter : √(2 * (1 / 4) * (klDiv ν boolUniform).toReal) < ∫ x, X x ∂ν := by
    rw [hν_int, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hlt_one : √(2 * (1 : ℝ) * (klDiv ν boolUniform).toReal) < ∫ x, X x ∂ν := by
    rw [hν_int, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact ⟨isProbabilityMeasure_boolUniform, hmean, hsub, hac, hkl_ne_top, hlt_quarter, hlt_one⟩

/-! ### Erratum 3: Uncentered `1`-Lipschitz Failure in Bobkov–Götze Equivalence -/

/-- Counterexample showing that sub-Gaussian concentration of `1`-Lipschitz functions in the
Bobkov–Götze equivalence requires centering `∫ f dμ = 0`: for every metric space `X`, every
probability measure `μ` on `X`, and every `c : ℝ`, the constant `1`-Lipschitz function `f x = 1`
violates `log (∫ exp (lam * f) dμ) ≤ c * lam ^ 2 / 2` for suitable `lam`. -/
theorem erratum3_theoremDiamond_uncentered_lipschitz_counterexample
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (c : ℝ) :
    let f : X → ℝ := fun _ ↦ 1
    LipschitzWith 1 f ∧ ∃ lam : ℝ, c * lam ^ 2 / 2 < Real.log (∫ x, Real.exp (lam * f x) ∂μ) := by
  let f : X → ℝ := fun _ ↦ 1
  refine ⟨(LipschitzWith.const 1).weaken zero_le_one, ?_⟩
  have hlog (lam : ℝ) : Real.log (∫ x, Real.exp (lam * f x) ∂μ) = lam := by
    simp [f, integral_const, probReal_univ, Real.log_exp]
  rcases le_or_gt c 0 with hc | hc
  · refine ⟨1, ?_⟩; rw [hlog 1]; nlinarith
  · refine ⟨1 / c, ?_⟩
    rw [hlog (1 / c)]
    have hcalc : c * (1 / c) ^ 2 / 2 = 1 / (2 * c) := by field_simp
    rw [hcalc, one_div_lt_one_div (by positivity) hc]
    linarith

/-! ### Erratum 4: Negative `ψ(ν)` Failure in Converse Duality -/

/-- Counterexample showing that the converse duality bound requires nonnegativity `0 ≤ ψ(ν)`: on
`Bool` with `φ(lam) = lam ^ 2 / 2`, `f = 0`, and `ψ(ν) = -1`, every signed measure `ν` satisfies
`ccSignedPairing f ν ≤ halfLineGenInv (youngConjugate φ) (ψ ν)`, yet
`φ 1 = 1 / 2 < 1 ≤ ψ⋆(1 • f)`. -/
theorem erratum4_theorem2_negative_psi_counterexample :
    let φ : ℝ → ℝ := fun lam ↦ lam ^ 2 / 2
    let f : C_c(Bool, ℝ) := 0
    let ψ : SignedMeasure Bool → ℝ := fun _ ↦ -1
    (∀ ν : SignedMeasure Bool, ccSignedPairing f ν ≤ halfLineGenInv (youngConjugate φ) (ψ ν)) ∧
      ((φ 1 : ℝ) : EReal) <
        TauCeti.fenchelConjugate ccSignedPairing.flip (fun ν ↦ (ψ ν : EReal)) ((1 : ℝ) • f) := by
  let φ : ℝ → ℝ := fun lam ↦ lam ^ 2 / 2
  let f : C_c(Bool, ℝ) := 0
  let ψ : SignedMeasure Bool → ℝ := fun _ ↦ -1
  refine ⟨fun ν ↦ ?_, ?_⟩
  · simpa [f] using halfLineGenInv_nonneg (youngConjugate φ) (ψ ν)
  · have hsub :=
      TauCeti.sub_le_fenchelConjugate ccSignedPairing.flip (fun ν ↦ (ψ ν : EReal))
        (0 : SignedMeasure Bool) ((1 : ℝ) • f)
    have hval : ((ccSignedPairing.flip (0 : SignedMeasure Bool) ((1 : ℝ) • f) : ℝ) : EReal) -
        (ψ 0 : EReal) = ((1 : ℝ) : EReal) := by
      rw [← EReal.coe_sub]; simp [f, ψ]
    rw [hval] at hsub
    exact (EReal.coe_lt_coe_iff.2 (by norm_num [φ])).trans_le hsub

/-! ### Erratum 5: Fixed-Constant Converse Failure in Hellinger / $\chi^2$ Transport -/

/-- Counterexample showing that the fixed-constant converse from $\chi^2$ transportation-cost
inequalities to $L^2$ Lipschitz moment bounds fails without the factor `2`: on `rademacherMeasure`
over `ℝ` with `c = 1 / √2`, every probability measure `ν ≪ rademacherMeasure` satisfies both
`W₁(μ, ν) ≤ (c ^ 2 * (χ²(ν ‖ μ) + 1)) ^ (1 / 2)` and
`W₁(μ, ν) ≤ (c ^ 2 * 2 * (χ²(ν ‖ μ) + 1)) ^ (1 / 2)`, whereas the centered `1`-Lipschitz
function `id : ℝ → ℝ` has `∫ (1 * id)^2 dμ = 1 > 1 / 2 = (c * 1) ^ 2`. -/
theorem erratum5_theorem3_fixed_const_converse_counterexample :
    let c : ℝ := 1 / √2
    (∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν ≪ rademacherMeasure →
      TauCeti.wassersteinEDist 1 rademacherMeasure ν ≤
        (ENNReal.ofReal (c ^ 2) * (chiSqDiv ν rademacherMeasure + 1)) ^ (1 / 2 : ℝ) ∧
      TauCeti.wassersteinEDist 1 rademacherMeasure ν ≤
        (ENNReal.ofReal (c ^ 2 * 2) * (chiSqDiv ν rademacherMeasure + 1)) ^ (1 / 2 : ℝ)) ∧
      LipschitzWith 1 (id : ℝ → ℝ) ∧
      (∫ x, id x ∂rademacherMeasure = 0) ∧
      (c * 1) ^ 2 < ∫ x, (1 * id x) ^ 2 ∂rademacherMeasure := by
  let c : ℝ := 1 / √2
  have hc_sq : c ^ 2 = 1 / 2 := by
    dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hw_le (ν : Measure ℝ) (hν : IsProbabilityMeasure ν) (hνμ : ν ≪ rademacherMeasure) :
      TauCeti.wassersteinEDist 1 rademacherMeasure ν ≤
        (ENNReal.ofReal (c ^ 2) * (chiSqDiv ν rademacherMeasure + 1)) ^ (1 / 2 : ℝ) := by
    by_cases hχ : chiSqDiv ν rademacherMeasure = ∞
    · rw [hχ, top_add, ENNReal.mul_top (by rw [hc_sq]; norm_num),
        ENNReal.top_rpow_of_pos (by positivity)]
      exact le_top
    · have hunion : ({1, -1} : Set ℝ) = {1} ∪ {-1} := by ext x; simp [or_comm]
      have hrad_compl : rademacherMeasure ({1, -1} : Set ℝ)ᶜ = 0 := by
        rw [hunion, rademacherMeasure_apply
          ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1))).compl]
        simp
      have hsupp_rad : ∀ᵐ x ∂rademacherMeasure, x ∈ ({1, -1} : Finset ℝ) := by
        rw [ae_iff]; convert hrad_compl using 2; ext a; simp
      have hν_compl : ν ({1, -1} : Set ℝ)ᶜ = 0 := hνμ hrad_compl
      have hsupp_ν : ∀ᵐ x ∂ν, x ∈ ({1, -1} : Finset ℝ) := by
        rw [ae_iff]; convert hν_compl using 2; ext a; simp
      have hmom_rad := TauCeti.hasFiniteMoment_of_ae_mem_finset (p := 1) (0 : ℝ) hsupp_rad
      have hmom_ν := TauCeti.hasFiniteMoment_of_ae_mem_finset (p := 1) (0 : ℝ) hsupp_ν
      have hpert :=
        abs_measureReal_sub_measureReal_le_half_sqrt_chiSqDiv (measurableSet_singleton (1 : ℝ)) hχ
      rw [rademacherMeasure_real_singleton_one] at hpert
      have hp_nonneg : 0 ≤ ν.real {1} := measureReal_nonneg
      have hp_le_one : ν.real {1} ≤ 1 := by simp
      have h4sq_le_one : 4 * (ν.real {1} - 1 / 2) ^ 2 ≤ 1 := by nlinarith
      have h4sq_le_chi : 4 * (ν.real {1} - 1 / 2) ^ 2 ≤ (chiSqDiv ν rademacherMeasure).toReal := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hpert 2
        rw [sq_abs, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
        linarith
      have h4sq_le_avg : 4 * (ν.real {1} - 1 / 2) ^ 2 ≤
          c ^ 2 * ((chiSqDiv ν rademacherMeasure).toReal + 1) := by rw [hc_sq]; linarith
      rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_rad hmom_ν]
      refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_of_le_toReal ?_
      have hχ_add_top : chiSqDiv ν rademacherMeasure + 1 ≠ ∞ :=
        ENNReal.add_ne_top.2 ⟨hχ, ENNReal.one_ne_top⟩
      have hmul_top : ENNReal.ofReal (c ^ 2) * (chiSqDiv ν rademacherMeasure + 1) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ_add_top
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hχ ENNReal.one_ne_top,
        ENNReal.toReal_one, ← Real.sqrt_eq_rpow]
      have hν_sum : ν.real {1} + ν.real {-1} = 1 := by
        have hadd := measureReal_add_measureReal_compl
          ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1))) (μ := ν)
        rw [probReal_univ, ← hunion] at hadd
        have hrc : ν.real ({1, -1} : Set ℝ)ᶜ = 0 := by simp [Measure.real, hν_compl]
        have h1 : ν.real ({1} ∪ {-1}) = 1 := by rw [← hunion]; linarith
        rwa [measureReal_union (disjoint_singleton.2 (by norm_num)) (measurableSet_singleton (-1))]
          at h1
      have hν_int : ∫ x, f x ∂ν = ν.real {1} * f 1 + ν.real {-1} * f (-1) := by
        have hfin_int : IntegrableOn f (({1, -1} : Finset ℝ) : Set ℝ) ν :=
          IntegrableOn.of_finite (Finset.finite_toSet ({1, -1} : Finset ℝ))
        have hae_set : (Set.univ : Set ℝ) =ᵐ[ν] (({1, -1} : Finset ℝ) : Set ℝ) := by
          rw [ae_eq_set]
          refine ⟨?_, by simp⟩
          convert hν_compl using 2; ext x; simp
        rw [← setIntegral_univ,
          setIntegral_congr_set (s := Set.univ) (t := (({1, -1} : Finset ℝ) : Set ℝ)) hae_set,
          Finset.coe_pair, hunion,
          setIntegral_union (disjoint_singleton.2 (by norm_num)) (measurableSet_singleton (-1))
            (by simp) (by simp),
          MeasureTheory.integral_singleton, MeasureTheory.integral_singleton]
        simp only [smul_eq_mul]
      have hdiff_eq : ∫ x, f x ∂rademacherMeasure - ∫ x, f x ∂ν =
          (1 / 2 - ν.real {1}) * (f 1 - f (-1)) := by
        rw [integral_rademacherMeasure, hν_int]
        have hneg1 : ν.real {-1} = 1 - ν.real {1} := by linarith
        rw [hneg1]; ring
      have hLip_f : |f 1 - f (-1)| ≤ 2 := by
        have hdist := hf.dist_le_mul 1 (-1)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
          show |(1 : ℝ) - -1| = 2 by norm_num] at hdist
        exact hdist
      have habs_le : |∫ x, f x ∂rademacherMeasure - ∫ x, f x ∂ν| ≤
          2 * |ν.real {1} - 1 / 2| := by
        rw [hdiff_eq, abs_mul, abs_sub_comm, mul_comm 2]
        exact mul_le_mul_of_nonneg_left hLip_f (abs_nonneg _)
      have hsq_le : (∫ x, f x ∂rademacherMeasure - ∫ x, f x ∂ν) ^ 2 ≤
          c ^ 2 * ((chiSqDiv ν rademacherMeasure).toReal + 1) := by
        calc (∫ x, f x ∂rademacherMeasure - ∫ x, f x ∂ν) ^ 2
            = |∫ x, f x ∂rademacherMeasure - ∫ x, f x ∂ν| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * |ν.real {1} - 1 / 2|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
          _ = 4 * (ν.real {1} - 1 / 2) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
          _ ≤ c ^ 2 * ((chiSqDiv ν rademacherMeasure).toReal + 1) := h4sq_le_avg
      calc ∫ x, f x ∂rademacherMeasure - ∫ x, f x ∂ν
          ≤ √((∫ x, f x ∂rademacherMeasure - ∫ x, f x ∂ν) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
        _ ≤ √(c ^ 2 * ((chiSqDiv ν rademacherMeasure).toReal + 1)) := Real.sqrt_le_sqrt hsq_le
  refine ⟨fun ν hν hνμ ↦ ⟨hw_le ν hν hνμ, (hw_le ν hν hνμ).trans ?_⟩,
    LipschitzWith.id, ?_, ?_⟩
  · gcongr; linarith [sq_nonneg c]
  · rw [integral_rademacherMeasure]; norm_num
  · rw [integral_rademacherMeasure]; norm_num

end Papers.arxiv_2202_03956

end
