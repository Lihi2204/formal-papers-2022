module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Hong Wang, Yaru Fu, Guanghua
   Yang, Shaodan Ma, Xinrong Ye, "Outage Performance and Optimal Design of MIMO-NOMA Enhanced
   Small Cell Networks With Imperfect Channel-State Information", arXiv:2209.11390 (v1),
   https://arxiv.org/abs/2209.11390. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2209_11390.Defs
public import Papers.arxiv_2209_11390.GaussianLaplace
public import Papers.arxiv_2209_11390.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Asymptotic Outage Analysis for MIMO-NOMA Enhanced Small Cell Networks

Formalization of Section IV (Theorems 5 & 6, eqs. (61)–(71), and the inter-cell interference floor
remark for `λ_b > 0`) of Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang, Shaodan Ma, and Xinrong Ye,
*Outage Performance and Optimal Design of MIMO-NOMA Enhanced Small Cell Networks With Imperfect
Channel-State Information* (`arXiv:2209.11390v1`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11390

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped Matrix ENNReal ComplexOrder

/-! ### 1. Far-User Chernoff Upper Bounds for `λ_b = 0` (eqs. (62)–(64)) -/

private lemma smul_covBase_spec {K : ℕ} {covBase Ψ : Matrix (Fin K) (Fin K) ℂ}
    {υ : Fin K → ℝ} (hspec : covBase = Ψ * Matrix.diagonal (fun i ↦ (υ i : ℂ)) * Ψᴴ)
    (σhSq : ℝ) :
    (σhSq : ℂ) • covBase =
      Ψ * Matrix.diagonal (fun i ↦ ((σhSq * υ i : ℝ) : ℂ)) * Ψᴴ := by
  rw [hspec, show Matrix.diagonal (fun i : Fin K ↦ ((σhSq * υ i : ℝ) : ℂ)) =
      (σhSq : ℂ) • Matrix.diagonal (fun i ↦ (υ i : ℂ)) by
    ext i j; by_cases hij : i = j <;> simp [hij], Matrix.mul_smul, Matrix.smul_mul]

private lemma effNoiseVar_pos_of_projMean_ne_zero {N M K : ℕ} {σSq : ℝ} (hσSq : 0 < σSq)
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} (hμ : projMean u Hhat V k ≠ 0) :
    0 < effNoiseVar σSq u := by
  rw [effNoiseVar_apply]
  have hu : ∃ j : Fin N, u j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hμ
    simp [projMean_apply, dotProduct, hall]
  obtain ⟨j, hj⟩ := hu
  have hsum : 0 < ∑ i : Fin N, ‖u i‖ ^ 2 :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hj) 2)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u i‖) (Finset.mem_univ j))
  exact mul_pos hσSq hsum

private lemma sinrFarMessage_denom_pos {N M K : ℕ} {P α d βk βtk Ival σSq : ℝ}
    (hP : 0 < P) (hd : 0 < d) (hI : 0 ≤ Ival) (hσSq : 0 < σSq)
    {k : Fin K} {u : Fin N → ℂ} {Hhat E : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} (hμ : projMean u Hhat V k ≠ 0) :
    0 < P * pathLoss α d *
      (‖projError u E V k‖ ^ 2 * βtk ^ 2 +
        ‖projMean u (Hhat + E) V k‖ ^ 2 * βk ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E) V i‖ ^ 2) +
      Ival + effNoiseVar σSq u := by
  have hpl : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]; exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  have hintra : 0 ≤ ‖projError u E V k‖ ^ 2 * βtk ^ 2 +
      ‖projMean u (Hhat + E) V k‖ ^ 2 * βk ^ 2 +
      ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E) V i‖ ^ 2 := by
    refine add_nonneg (add_nonneg (by positivity) (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
  linarith [mul_nonneg hpl.le hintra, effNoiseVar_pos_of_projMean_ne_zero hσSq hμ]

private lemma sinrNearOwn_denom_pos {N M K : ℕ} {P α d Ival σSq : ℝ}
    (hP : 0 < P) (hd : 0 < d) (hI : 0 ≤ Ival) (hσSq : 0 < σSq)
    {k : Fin K} {u : Fin N → ℂ} {Hhat E : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} (hμ : projMean u Hhat V k ≠ 0) :
    0 < P * pathLoss α d *
      (‖projError u E V k‖ ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E) V i‖ ^ 2) +
      Ival + effNoiseVar σSq u := by
  have hpl : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]; exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  have hintra : 0 ≤ ‖projError u E V k‖ ^ 2 +
      ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E) V i‖ ^ 2 :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  linarith [mul_nonneg hpl.le hintra, effNoiseVar_pos_of_projMean_ne_zero hσSq hμ]

private lemma sinrFarMessage_nonneg {N M K : ℕ} {P α d βk βtk Ival σSq : ℝ}
    (hP : 0 < P) (hd : 0 < d) (hI : 0 ≤ Ival) (hσSq : 0 < σSq)
    {k : Fin K} {u : Fin N → ℂ} {Hhat E : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} (hμ : projMean u Hhat V k ≠ 0) :
    0 ≤ sinrFarMessage P α d βk βtk Ival σSq k u Hhat E V := by
  rw [sinrFarMessage_def]
  have hpl : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]; exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  exact div_nonneg (by positivity)
    (sinrFarMessage_denom_pos hP hd hI hσSq hμ).le

private lemma sinrNearOwn_nonneg {N M K : ℕ} {P α d βk Ival σSq : ℝ}
    (hP : 0 < P) (hd : 0 < d) (hI : 0 ≤ Ival) (hσSq : 0 < σSq)
    {k : Fin K} {u : Fin N → ℂ} {Hhat E : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} (hμ : projMean u Hhat V k ≠ 0) :
    0 ≤ sinrNearOwn P α d βk Ival σSq k u Hhat E V := by
  rw [sinrNearOwn_def]
  have hpl : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]; exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  exact div_nonneg (by positivity)
    (sinrNearOwn_denom_pos hP hd hI hσSq hμ).le

/-- Strict Chernoff upper bound on the upper tail of a shifted proper complex Gaussian quadratic
form (eqs. (62)–(64), `eqn:chernb_kt`, `eqn:pkh_rew`, `eqn:pkh_rew1`, and eq. (69)). -/
theorem chernoff_quadForm_tail_lt {K : ℕ} {covBase Ψ : Matrix (Fin K) (Fin K) ℂ}
    {υ : Fin K → ℝ} (hυ : ∀ i, 0 < υ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covBase = Ψ * Matrix.diagonal (fun i ↦ (υ i : ℂ)) * Ψᴴ)
    {σhSq : ℝ} (hσ : 0 < σhSq) (ν : Fin K → ℂ) (τ : ℝ)
    {sBar : ℝ} (hsBar : 0 < sBar) (hsBar_lt : ∀ i, sBar * υ i < 1) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)).real
        {x : Fin K → ℂ | τ < ∑ i : Fin K, ‖x i + ν i‖ ^ 2} <
      Real.exp (-(sBar / σhSq) *
          (τ + ∑ i : Fin K, ‖(Ψᴴ *ᵥ ν) i‖ ^ 2 / (sBar * υ i - 1))) *
        Real.exp (-(∑ i : Fin K, Real.log (1 - sBar * υ i))) := by
  set μ := TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)
  set s : ℝ := sBar / σhSq
  have hs_pos : 0 < s := div_pos hsBar hσ
  have hδ_pos : ∀ i, 0 < σhSq * υ i := fun i ↦ mul_pos hσ (hυ i)
  have hspec' := smul_covBase_spec hspec σhSq
  have hsδ_eq : ∀ i, s * (σhSq * υ i) = sBar * υ i := fun i ↦ by
    dsimp only [s]; field_simp [hσ.ne']
  have hsδ_lt : ∀ i, s * (σhSq * υ i) < 1 := fun i ↦ by rw [hsδ_eq]; exact hsBar_lt i
  set S : Set (Fin K → ℂ) := {x | τ < ∑ i : Fin K, ‖x i + ν i‖ ^ 2}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  let f : (Fin K → ℂ) → ℝ := fun x ↦ Real.exp (s * ∑ i : Fin K, ‖x i + ν i‖ ^ 2)
  let g : (Fin K → ℂ) → ℝ := S.indicator (fun _ ↦ Real.exp (s * τ))
  have hf_int : Integrable f μ :=
    complexGaussian_quadForm_mgf_integrable hδ_pos hΨ hspec' ν hsδ_lt
  have hg_int : Integrable g μ := (integrable_const (Real.exp (s * τ))).indicator hS_meas
  have hdiff_pos : ∀ x : Fin K → ℂ, 0 < f x - g x := fun x ↦ by
    dsimp only [f, g]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, sub_pos]
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx hs_pos)
    · rw [Set.indicator_of_notMem hx, sub_zero]
      exact Real.exp_pos _
  have hint_pos : 0 < ∫ x, (f x - g x) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hdiff_pos x).le) (hf_int.sub hg_int)]
    have hsupp : Function.support (fun x ↦ f x - g x) = Set.univ := by
      ext x; simp [(hdiff_pos x).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hg_lt_hf : ∫ x, g x ∂μ < ∫ x, f x ∂μ := by
    rw [integral_sub hf_int hg_int] at hint_pos; linarith
  have hg_eq : ∫ x, g x ∂μ = Real.exp (s * τ) * μ.real S := by
    dsimp only [g]
    rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm]
  have hf_eq : ∫ x, f x ∂μ =
      Real.exp (-(∑ i : Fin K, Real.log (1 - sBar * υ i) +
        ∑ i : Fin K, s * ‖(Ψᴴ *ᵥ ν) i‖ ^ 2 / (sBar * υ i - 1))) := by
    simpa only [hsδ_eq] using complexGaussian_quadForm_mgf hδ_pos hΨ hspec' ν hsδ_lt
  rw [hg_eq, hf_eq] at hg_lt_hf
  have hlt := mul_lt_mul_of_pos_left hg_lt_hf (Real.exp_pos (-(s * τ)))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hlt
  refine hlt.trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hsum_mul : ∑ i : Fin K, s * ‖(Ψᴴ *ᵥ ν) i‖ ^ 2 / (sBar * υ i - 1) =
      s * ∑ i : Fin K, ‖(Ψᴴ *ᵥ ν) i‖ ^ 2 / (sBar * υ i - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_mul]; dsimp only [s]; ring

/-- Non-strict Chernoff upper bound on the upper tail of a shifted proper complex Gaussian quadratic
form (eq. (64), `eqn:pkh_rew1`). -/
theorem chernoff_quadForm_tail_bound {K : ℕ} {covBase Ψ : Matrix (Fin K) (Fin K) ℂ}
    {υ : Fin K → ℝ} (hυ : ∀ i, 0 < υ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covBase = Ψ * Matrix.diagonal (fun i ↦ (υ i : ℂ)) * Ψᴴ)
    {σhSq : ℝ} (hσ : 0 < σhSq) (ν : Fin K → ℂ) (τ : ℝ)
    {sBar : ℝ} (hsBar : 0 < sBar) (hsBar_lt : ∀ i, sBar * υ i < 1) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)).real
        {x : Fin K → ℂ | τ < ∑ i : Fin K, ‖x i + ν i‖ ^ 2} ≤
      Real.exp (-(sBar / σhSq) *
          (τ + ∑ i : Fin K, ‖(Ψᴴ *ᵥ ν) i‖ ^ 2 / (sBar * υ i - 1))) *
        Real.exp (-(∑ i : Fin K, Real.log (1 - sBar * υ i))) :=
  (chernoff_quadForm_tail_lt hυ hΨ hspec hσ ν τ hsBar hsBar_lt).le

private lemma farOutageProb_eq_quadForm_tail {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : Measure Ω} {N M K : ℕ} {P α d βk βtk σSq Rtk σhSq : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : Ω → Matrix (Fin N) (Fin M) ℂ}
    {covBase : Matrix (Fin K) (Fin K) ℂ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq) (hR : 0 < Rtk)
    (hμ : projMean u Hhat V k ≠ 0)
    (hLaw : HasLaw (fun ω ↦ projError u (E ω) V)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)) Pmeas) :
    farOutageProb Pmeas (fun ω ↦ sinrFarMessage P α d βk βtk 0 σSq k u Hhat (E ω) V) Rtk =
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)).real
        {x : Fin K → ℂ |
          tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) <
            ∑ i : Fin K, ‖x i + nuShift1 k βk (projMean u Hhat V) i‖ ^ 2} := by
  set S : Set (Fin K → ℂ) :=
    {x | tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) <
      ∑ i : Fin K, ‖x i + nuShift1 k βk (projMean u Hhat V) i‖ ^ 2}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  have hset : {ω | Real.logb 2 (1 + sinrFarMessage P α d βk βtk 0 σSq k u Hhat (E ω) V) < Rtk} =
      (fun ω ↦ projError u (E ω) V) ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, ← not_le]
    rw [sinrFarMessage_ge_iff hβ hP hd hR k u Hhat (E ω) V
      (sinrFarMessage_denom_pos hP hd le_rfl hσSq hμ)]
    simp [zero_div, sub_zero]
  rw [farOutageProb_def, hset, Measure.real_def, Measure.real_def, ← hLaw.map_eq,
    Measure.map_apply_of_aemeasurable hLaw.aemeasurable hS_meas]

private lemma nearOwnOutageProb_eq_quadForm_tail {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : Measure Ω} {N M K : ℕ} {P α d βk σSq Rk σhSq : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : Ω → Matrix (Fin N) (Fin M) ℂ}
    {covBase : Matrix (Fin K) (Fin K) ℂ}
    (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq) (hR : 0 < Rk)
    (hμ : projMean u Hhat V k ≠ 0)
    (hLaw : HasLaw (fun ω ↦ projError u (E ω) V)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)) Pmeas) :
    farOutageProb Pmeas (fun ω ↦ sinrNearOwn P α d βk 0 σSq k u Hhat (E ω) V) Rk =
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)).real
        {x : Fin K → ℂ |
          thetaCond Rk βk P α d (effNoiseVar σSq u) (projMean u Hhat V k) <
            ∑ i : Fin K, ‖x i + nuShift2 k (projMean u Hhat V) i‖ ^ 2} := by
  set S : Set (Fin K → ℂ) :=
    {x | thetaCond Rk βk P α d (effNoiseVar σSq u) (projMean u Hhat V k) <
      ∑ i : Fin K, ‖x i + nuShift2 k (projMean u Hhat V) i‖ ^ 2}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  have hset : {ω | Real.logb 2 (1 + sinrNearOwn P α d βk 0 σSq k u Hhat (E ω) V) < Rk} =
      (fun ω ↦ projError u (E ω) V) ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, ← not_le]
    rw [sinrNearOwn_ge_iff hP hd hR k u Hhat (E ω) V
      (sinrNearOwn_denom_pos hP hd le_rfl hσSq hμ)]
    simp [zero_div, sub_zero]
  rw [farOutageProb_def, hset, Measure.real_def, Measure.real_def, ← hLaw.map_eq,
    Measure.map_apply_of_aemeasurable hLaw.aemeasurable hS_meas]

/-- Strict Chernoff upper bound for the conditional far-user outage probability `p_{k̃|H}` with
`λ_b = 0` (`I = 0`) (eqs. (62)–(64), `eqn:pkh_rew1`). -/
theorem farOutageProb_chernoff_lt {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {N M K : ℕ} {P α d βk βtk σSq Rtk σhSq sBar : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : Ω → Matrix (Fin N) (Fin M) ℂ}
    {covBase Ψ : Matrix (Fin K) (Fin K) ℂ} {υ : Fin K → ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq) (hR : 0 < Rtk)
    (hμ : projMean u Hhat V k ≠ 0) (hυ : ∀ i, 0 < υ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covBase = Ψ * Matrix.diagonal (fun i ↦ (υ i : ℂ)) * Ψᴴ)
    (hσ : 0 < σhSq) (hsBar : 0 < sBar) (hsBar_lt : ∀ i, sBar * υ i < 1)
    (hLaw : HasLaw (fun ω ↦ projError u (E ω) V)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)) Pmeas) :
    farOutageProb Pmeas (fun ω ↦ sinrFarMessage P α d βk βtk 0 σSq k u Hhat (E ω) V) Rtk <
      Real.exp (-(sBar / σhSq) *
          (tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) +
            ∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) i‖ ^ 2 /
              (sBar * υ i - 1))) *
        Real.exp (-(∑ i : Fin K, Real.log (1 - sBar * υ i))) := by
  rw [farOutageProb_eq_quadForm_tail hβ hP hd hσSq hR hμ hLaw]
  exact chernoff_quadForm_tail_lt hυ hΨ hspec hσ _ _ hsBar hsBar_lt

/-- Non-strict Chernoff upper bound for the conditional far-user outage probability `p_{k̃|H}` with
`λ_b = 0` (`I = 0`) (eq. (64), `eqn:pkh_rew1`). -/
theorem farOutageProb_chernoff_bound {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {N M K : ℕ} {P α d βk βtk σSq Rtk σhSq sBar : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : Ω → Matrix (Fin N) (Fin M) ℂ}
    {covBase Ψ : Matrix (Fin K) (Fin K) ℂ} {υ : Fin K → ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq) (hR : 0 < Rtk)
    (hμ : projMean u Hhat V k ≠ 0) (hυ : ∀ i, 0 < υ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covBase = Ψ * Matrix.diagonal (fun i ↦ (υ i : ℂ)) * Ψᴴ)
    (hσ : 0 < σhSq) (hsBar : 0 < sBar) (hsBar_lt : ∀ i, sBar * υ i < 1)
    (hLaw : HasLaw (fun ω ↦ projError u (E ω) V)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)) Pmeas) :
    farOutageProb Pmeas (fun ω ↦ sinrFarMessage P α d βk βtk 0 σSq k u Hhat (E ω) V) Rtk ≤
      Real.exp (-(sBar / σhSq) *
          (tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) +
            ∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) i‖ ^ 2 /
              (sBar * υ i - 1))) *
        Real.exp (-(∑ i : Fin K, Real.log (1 - sBar * υ i))) :=
  (farOutageProb_chernoff_lt hβ hP hd hσSq hR hμ hυ hΨ hspec hσ hsBar hsBar_lt hLaw).le

/-! ### 2. Theorem 5: Asymptotic Outage of the Far User (`the:asyt`, eq. (65)) -/

private lemma continuousAt_fin_sum {K : ℕ} {f : Fin K → ℝ → ℝ} {a : ℝ}
    (hf : ∀ i, ContinuousAt (f i) a) : ContinuousAt (fun x ↦ ∑ i : Fin K, f i x) a := by
  have haux : ∀ s : Finset (Fin K), ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (hf j).add ih
  exact haux Finset.univ

/-- General vanishing of the shifted complex Gaussian quadratic-form upper tail as `σ_h^2 → 0+`
whenever the threshold strictly exceeds the squared norm `∑ i, ‖(Ψᴴ ν)_i‖^2`. -/
theorem quadForm_tail_tendsto_zero {K : ℕ} {covBase Ψ : Matrix (Fin K) (Fin K) ℂ}
    {υ : Fin K → ℝ} (hυ : ∀ i, 0 < υ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covBase = Ψ * Matrix.diagonal (fun i ↦ (υ i : ℂ)) * Ψᴴ)
    (ν : Fin K → ℂ) {τ : ℝ} (hτ : ∑ i : Fin K, ‖(Ψᴴ *ᵥ ν) i‖ ^ 2 < τ) :
    Tendsto
      (fun σhSq : ℝ ↦
        (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)).real
          {x : Fin K → ℂ | τ < ∑ i : Fin K, ‖x i + ν i‖ ^ 2})
      (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun s ↦ τ + ∑ i : Fin K, ‖(Ψᴴ *ᵥ ν) i‖ ^ 2 / (s * υ i - 1)
  have hg0 : 0 < g 0 := by
    have : g 0 = τ - ∑ i : Fin K, ‖(Ψᴴ *ᵥ ν) i‖ ^ 2 := by
      simp [g, div_neg, div_one, Finset.sum_neg_distrib, sub_eq_add_neg]
    linarith
  have hg_cont : ContinuousAt g 0 :=
    continuousAt_const.add (continuousAt_fin_sum fun i ↦
      continuousAt_const.div
        ((continuousAt_id.mul continuousAt_const).sub continuousAt_const) (by norm_num))
  have hgt_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < g s := hg_cont.eventually (Ioi_mem_nhds hg0)
  rw [Metric.eventually_nhds_iff] at hgt_ev
  obtain ⟨ε, hε, hε_pos⟩ := hgt_ev
  let δ : ℝ := (1 + ∑ i : Fin K, υ i)⁻¹
  have hsum_nn : 0 ≤ ∑ i : Fin K, υ i := Finset.sum_nonneg fun i _ ↦ (hυ i).le
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  set sBar : ℝ := min (ε / 2) δ
  have hsBar_pos : 0 < sBar := lt_min (half_pos hε) hδ_pos
  have hsBar_lt : ∀ i, sBar * υ i < 1 := fun i ↦ by
    have hle : sBar ≤ δ := min_le_right _ _
    have hυ_lt : υ i < 1 + ∑ j : Fin K, υ j :=
      lt_of_le_of_lt (Finset.single_le_sum (fun j _ ↦ (hυ j).le) (Finset.mem_univ i))
        (by linarith)
    calc sBar * υ i ≤ δ * υ i := mul_le_mul_of_nonneg_right hle (hυ i).le
      _ < δ * (1 + ∑ j : Fin K, υ j) := mul_lt_mul_of_pos_left hυ_lt hδ_pos
      _ = 1 := inv_mul_cancel₀ (by linarith)
  have hg_sBar : 0 < g sBar := hε_pos (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hsBar_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  set c : ℝ := sBar * g sBar
  have hc_pos : 0 < c := mul_pos hsBar_pos hg_sBar
  set C : ℝ := Real.exp (-(∑ i : Fin K, Real.log (1 - sBar * υ i)))
  have htend_rhs : Tendsto (fun σhSq : ℝ ↦ Real.exp (-(c / σhSq)) * C) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun σhSq : ℝ ↦ σhSq⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun σhSq : ℝ ↦ c * σhSq⁻¹) (𝓝[>] 0) atTop :=
      hinv.const_mul_atTop hc_pos
    have hneg : Tendsto (fun σhSq : ℝ ↦ -(c / σhSq)) (𝓝[>] 0) atBot := by
      simpa only [Function.comp_def, div_eq_mul_inv] using tendsto_neg_atTop_atBot.comp hmul
    have hexp : Tendsto (fun σhSq : ℝ ↦ Real.exp (-(c / σhSq))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa only [zero_mul] using hexp.mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with σhSq hσ
  have hbd := chernoff_quadForm_tail_bound hυ hΨ hspec hσ ν τ hsBar_pos hsBar_lt
  simpa only [c, g, C, neg_mul, mul_div_right_comm] using hbd

private lemma rate_lt_logb_iff_tauFar_gt {N M K : ℕ} {P α d βk βtk σSq Rtk : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {Ψ : Matrix (Fin K) (Fin K) ℂ}
    (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq) (hR : 0 < Rtk)
    (hμ : projMean u Hhat V k ≠ 0)
    (hRate : Rtk < Real.logb 2 (1 + (βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2) /
      (∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) i‖ ^ 2 +
        βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 +
        effNoiseVar σSq u / (P * pathLoss α d)))) :
    ∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) i‖ ^ 2 <
      tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) := by
  have hpl : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]; exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  have heff : 0 < effNoiseVar σSq u := effNoiseVar_pos_of_projMean_ne_zero hσSq hμ
  set Sζ : ℝ := ∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) i‖ ^ 2
  set D : ℝ := Sζ + βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 +
    effNoiseVar σSq u / (P * pathLoss α d)
  have hSζ_nn : 0 ≤ Sζ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD_pos : 0 < D := by
    have h1 : 0 ≤ βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 := by positivity
    have h2 : 0 < effNoiseVar σSq u / (P * pathLoss α d) := div_pos heff hpl
    linarith
  have h2R_pos : 0 < (2 : ℝ) ^ Rtk - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have h1add_pos : 0 < 1 + (βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2) / D := by positivity
  have hrpow : (2 : ℝ) ^ Rtk < 1 + (βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2) / D :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) h1add_pos).mp hRate
  have hsub : (2 : ℝ) ^ Rtk - 1 < (βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2) / D := by linarith
  have hmul : ((2 : ℝ) ^ Rtk - 1) * D < βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 :=
    (lt_div_iff₀ hD_pos).mp hsub
  have hD_lt : D < (1 / ((2 : ℝ) ^ Rtk - 1)) * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 := by
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, lt_div_iff₀' h2R_pos]
    linarith
  rw [tauFar_apply, tauBarFar_apply]
  dsimp only [D] at hD_lt
  linarith

private lemma rate_lt_logb_iff_thetaCond_gt {N M K : ℕ} {P α d βk σSq Rk : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {Ψ : Matrix (Fin K) (Fin K) ℂ}
    (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq) (hR : 0 < Rk)
    (hμ : projMean u Hhat V k ≠ 0)
    (hRate : Rk < Real.logb 2 (1 + (‖projMean u Hhat V k‖ ^ 2 * βk ^ 2) /
      (∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift2 k (projMean u Hhat V)) i‖ ^ 2 +
        effNoiseVar σSq u / (P * pathLoss α d)))) :
    ∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift2 k (projMean u Hhat V)) i‖ ^ 2 <
      thetaCond Rk βk P α d (effNoiseVar σSq u) (projMean u Hhat V k) := by
  have hpl : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]; exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  have heff : 0 < effNoiseVar σSq u := effNoiseVar_pos_of_projMean_ne_zero hσSq hμ
  set Sζ : ℝ := ∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift2 k (projMean u Hhat V)) i‖ ^ 2
  set D : ℝ := Sζ + effNoiseVar σSq u / (P * pathLoss α d)
  have hSζ_nn : 0 ≤ Sζ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD_pos : 0 < D := by linarith [div_pos heff hpl]
  have h2R_pos : 0 < (2 : ℝ) ^ Rk - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have h1add_pos : 0 < 1 + (‖projMean u Hhat V k‖ ^ 2 * βk ^ 2) / D := by positivity
  have hrpow : (2 : ℝ) ^ Rk < 1 + (‖projMean u Hhat V k‖ ^ 2 * βk ^ 2) / D :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) h1add_pos).mp hRate
  have hsub : (2 : ℝ) ^ Rk - 1 < (‖projMean u Hhat V k‖ ^ 2 * βk ^ 2) / D := by linarith
  have hmul : ((2 : ℝ) ^ Rk - 1) * D < ‖projMean u Hhat V k‖ ^ 2 * βk ^ 2 :=
    (lt_div_iff₀ hD_pos).mp hsub
  have hD_lt : D < ‖projMean u Hhat V k‖ ^ 2 * βk ^ 2 / ((2 : ℝ) ^ Rk - 1) := by
    rw [lt_div_iff₀' h2R_pos]; linarith
  rw [thetaCond_apply, thetaBar_apply]
  dsimp only [D] at hD_lt
  linarith

/-- Theorem 5 (`the:asyt`, eq. (65) `eqn:rtk_thre`), quadratic-form tail formulation: for positive
target rate `R_{k̃}` below the asymptotic threshold (40), the far-user shifted Gaussian tail
probability decays to `0` as `σ_h^2 → 0+`. -/
theorem theorem5_far_quadForm_asymptotic_vanishing {N M K : ℕ} {P α d βk βtk σSq Rtk : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ}
    {covBase Ψ : Matrix (Fin K) (Fin K) ℂ} {υ : Fin K → ℝ}
    (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq) (hR : 0 < Rtk)
    (hμ : projMean u Hhat V k ≠ 0) (hυ : ∀ i, 0 < υ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covBase = Ψ * Matrix.diagonal (fun i ↦ (υ i : ℂ)) * Ψᴴ)
    (hRate : Rtk < Real.logb 2 (1 + (βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2) /
      (∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) i‖ ^ 2 +
        βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 +
        effNoiseVar σSq u / (P * pathLoss α d)))) :
    Tendsto
      (fun σhSq : ℝ ↦
        (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)).real
          {x : Fin K → ℂ |
            tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) <
              ∑ i : Fin K, ‖x i + nuShift1 k βk (projMean u Hhat V) i‖ ^ 2})
      (𝓝[>] 0) (𝓝 0) :=
  quadForm_tail_tendsto_zero hυ hΨ hspec _
    (rate_lt_logb_iff_tauFar_gt hP hd hσSq hR hμ hRate)

/-- Theorem 5 (`the:asyt`, eq. (65) `eqn:rtk_thre`): for a family of interference-free (`λ_b = 0`)
error channels with `projError u (E σ_h^2) V ~ CN(0, σ_h^2 Σ₀)`, the conditional far-user outage
probability `p_{k̃|H}` vanishes as `σ_h^2 → 0+` whenever `R_{k̃}` satisfies eq. (65). -/
theorem theorem5_far_asymptotic_vanishing {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : ℝ → Measure Ω} {N M K : ℕ} {P α d βk βtk σSq Rtk : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : ℝ → Ω → Matrix (Fin N) (Fin M) ℂ}
    {covBase Ψ : Matrix (Fin K) (Fin K) ℂ} {υ : Fin K → ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq)
    (hμ : projMean u Hhat V k ≠ 0) (hυ : ∀ i, 0 < υ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covBase = Ψ * Matrix.diagonal (fun i ↦ (υ i : ℂ)) * Ψᴴ)
    (hLaw : ∀ σhSq > 0, HasLaw (fun ω ↦ projError u (E σhSq ω) V)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)) (Pmeas σhSq))
    (hRate : Rtk < Real.logb 2 (1 + (βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2) /
      (∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) i‖ ^ 2 +
        βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 +
        effNoiseVar σSq u / (P * pathLoss α d)))) :
    Tendsto
      (fun σhSq : ℝ ↦
        farOutageProb (Pmeas σhSq)
          (fun ω ↦ sinrFarMessage P α d βk βtk 0 σSq k u Hhat (E σhSq ω) V) Rtk)
      (𝓝[>] 0) (𝓝 0) := by
  by_cases hR : 0 < Rtk
  · refine (theorem5_far_quadForm_asymptotic_vanishing hP hd hσSq hR hμ hυ hΨ hspec hRate).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σhSq hσ
    exact (farOutageProb_eq_quadForm_tail hβ hP hd hσSq hR hμ (hLaw σhSq hσ)).symm
  · push Not at hR
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σhSq _
    have hempty :
        {ω | Real.logb 2 (1 + sinrFarMessage P α d βk βtk 0 σSq k u Hhat (E σhSq ω) V) < Rtk} =
          ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hnn := sinrFarMessage_nonneg (α := α) (βk := βk) (βtk := βtk) (E := E σhSq ω)
        hP hd le_rfl hσSq hμ
      exact hR.trans (Real.logb_nonneg (by norm_num) (by linarith))
    simp [farOutageProb_def, hempty]

private lemma trace_re_pos_of_posDef {N : ℕ} [Nonempty (Fin N)]
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef) :
    0 < (R.trace).re := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hsingle : (Pi.single i (1 : ℂ) : Fin N → ℂ) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 i
    simp at this
  have hpos := hR.re_dotProduct_pos hsingle
  simpa [Matrix.diag, dotProduct, Matrix.mulVec, Pi.single_apply] using hpos

private lemma frobeniusNormSq_pos_of_projMean_ne_zero {N M K : ℕ} {k : Fin K}
    {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ} {V : Matrix (Fin M) (Fin K) ℂ}
    (hμ : projMean u Hhat V k ≠ 0) :
    0 < frobeniusNormSq Hhat := by
  have hH : ∃ r : Fin N, ∃ c : Fin M, Hhat r c ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hμ
    simp [projMean_apply, dotProduct, Matrix.mulVec, hall]
  obtain ⟨r, c, hrc⟩ := hH
  rw [frobeniusNormSq_def]
  refine lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hrc) 2) ?_
  calc ‖Hhat r c‖ ^ 2
      ≤ ∑ c' : Fin M, ‖Hhat r c'‖ ^ 2 :=
        Finset.single_le_sum (f := fun c' : Fin M ↦ ‖Hhat r c'‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)
    _ ≤ ∑ r' : Fin N, ∑ c' : Fin M, ‖Hhat r' c'‖ ^ 2 :=
        Finset.single_le_sum (f := fun r' : Fin N ↦ ∑ c' : Fin M, ‖Hhat r' c'‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)

/-- Equivalence between `channelKFactor → +∞` and `σ_h^2 → 0+` along any filter for positive
definite spatial correlation matrices and nonzero projected channel mean. -/
theorem tendsto_sigmaSq_nhdsGT_zero_of_channelKFactor_atTop {ι : Type*} {l : Filter ι}
    {N M K : ℕ} {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ}
    {R_t : Matrix (Fin M) (Fin M) ℂ} {R_r : Matrix (Fin N) (Fin N) ℂ}
    {σhSq : ι → ℝ} (hμ : projMean u Hhat V k ≠ 0) (hRt : R_t.PosDef) (hRr : R_r.PosDef)
    (hσ_pos : ∀ᶠ t in l, 0 < σhSq t)
    (hK : Tendsto (fun t ↦ channelKFactor Hhat (σhSq t) R_t R_r) l atTop) :
    Tendsto σhSq l (𝓝[>] 0) := by
  have hN : Nonempty (Fin N) := by
    by_contra h
    have : IsEmpty (Fin N) := not_nonempty_iff.mp h
    exact hμ (by simp [projMean_apply, dotProduct])
  have hM : Nonempty (Fin M) := by
    by_contra h
    have : IsEmpty (Fin M) := not_nonempty_iff.mp h
    exact hμ (by simp [projMean_apply, dotProduct, Matrix.mulVec])
  have hF_pos : 0 < frobeniusNormSq Hhat := frobeniusNormSq_pos_of_projMean_ne_zero hμ
  have hTrt_pos : 0 < (R_t.trace).re := trace_re_pos_of_posDef hRt
  have hTrr_pos : 0 < (R_r.trace).re := trace_re_pos_of_posDef hRr
  set cK : ℝ := frobeniusNormSq Hhat / ((R_t.trace).re * (R_r.trace).re)
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ hσ_pos
  have hinv : Tendsto (fun t ↦ cK * (channelKFactor Hhat (σhSq t) R_t R_r)⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp hK).const_mul cK
  refine hinv.congr' ?_
  filter_upwards [hσ_pos] with t ht
  rw [channelKFactor_def]
  dsimp only [cK]
  field_simp [ht.ne', hTrt_pos.ne', hTrr_pos.ne', hF_pos.ne']

/-- Theorem 5 (`the:asyt`, eq. (65)), `channelKFactor → +∞` formulation: as the channel K-factor
diverges to `+∞`, the interference-free conditional far-user outage probability vanishes whenever
`R_{k̃}` satisfies eq. (65). -/
theorem theorem5_far_asymptotic_vanishing_channelKFactor {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {Pmeas : ℝ → Measure Ω} {N M K : ℕ} {P α d βk βtk σSq Rtk : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : ℝ → Ω → Matrix (Fin N) (Fin M) ℂ}
    {R_t : Matrix (Fin M) (Fin M) ℂ} {R_r : Matrix (Fin N) (Fin N) ℂ}
    {covBase Ψ : Matrix (Fin K) (Fin K) ℂ} {υ : Fin K → ℝ} {σhSq : ι → ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq)
    (hμ : projMean u Hhat V k ≠ 0) (hRt : R_t.PosDef) (hRr : R_r.PosDef)
    (hυ : ∀ i, 0 < υ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covBase = Ψ * Matrix.diagonal (fun i ↦ (υ i : ℂ)) * Ψᴴ)
    (hLaw : ∀ s > 0, HasLaw (fun ω ↦ projError u (E s ω) V)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((s : ℂ) • covBase)) (Pmeas s))
    (hRate : Rtk < Real.logb 2 (1 + (βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2) /
      (∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) i‖ ^ 2 +
        βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 +
        effNoiseVar σSq u / (P * pathLoss α d))))
    (hσ_pos : ∀ᶠ t in l, 0 < σhSq t)
    (hK : Tendsto (fun t ↦ channelKFactor Hhat (σhSq t) R_t R_r) l atTop) :
    Tendsto
      (fun t : ι ↦
        farOutageProb (Pmeas (σhSq t))
          (fun ω ↦ sinrFarMessage P α d βk βtk 0 σSq k u Hhat (E (σhSq t) ω) V) Rtk)
      l (𝓝 0) :=
  (theorem5_far_asymptotic_vanishing hβ hP hd hσSq hμ hυ hΨ hspec hLaw hRate).comp
    (tendsto_sigmaSq_nhdsGT_zero_of_channelKFactor_atTop hμ hRt hRr hσ_pos hK)

/-! ### 3. Inter-Cell Interference Floor for `λ_b > 0` (Section IV.A, line 707) -/

/-- For a planar homogeneous PPP of density `λ_b > 0` and path-loss exponent `α > 2`, the
normalized inter-cell interference `I / (P ℓ(d))` exceeds any positive level `τ` with probability
at least `1 - exp(-λ_b π r^2) > 0`, where `r = (ρ_I |uᴴ 1_N|^2 / (P ℓ(d) τ))^(1/α)`. -/
theorem interCellInterference_gt_prob_ge {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {N : ℕ} {Φ : Ω → Measure ℂ} {lamB α ρI P d τ : ℝ} {u : Fin N → ℂ} {o : ℂ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure Pmeas Φ
      ((ENNReal.ofReal lamB) • (volume : Measure ℂ)))
    (hlam : 0 < lamB) (hα : 2 < α) (hρ : 0 < ρI) (hc : 0 < interferenceCoupling ρI u)
    (hP : 0 < P) (hd : 0 < d) (hτ : 0 < τ) :
    let r := (interferenceCoupling ρI u / (P * pathLoss α d * τ)) ^ (1 / α)
    0 < 1 - Real.exp (-(lamB * Real.pi * r ^ 2)) ∧
      1 - Real.exp (-(lamB * Real.pi * r ^ 2)) ≤
        Pmeas.real {ω | τ < interCellInterference Φ ρI α u ω o / (P * pathLoss α d)} := by
  intro r
  have : IsProbabilityMeasure Pmeas := hΦ.isProbabilityMeasure
  have hα0 : 0 < α := by linarith
  have hpl : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]; exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hc (mul_pos hpl hτ)) _
  have hfloor_pos : 0 < 1 - Real.exp (-(lamB * Real.pi * r ^ 2)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    have hprod : 0 < lamB * Real.pi * r ^ 2 := by positivity
    linarith
  refine ⟨hfloor_pos, ?_⟩
  set Λ : Measure ℂ := (ENNReal.ofReal lamB) • (volume : Measure ℂ)
  set B : Set ℂ := Metric.ball o r \ {o}
  have hB_meas : MeasurableSet B := measurableSet_ball.diff (measurableSet_singleton o)
  have hvol_B : (volume : Measure ℂ) B = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [measure_sdiff (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr_pos))
      (measurableSet_singleton o).nullMeasurableSet (by simp),
      measure_singleton, tsub_zero, Complex.volume_ball]
    rw [← ENNReal.ofReal_pow hr_pos.le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]
  have hΛ_B : Λ B = ENNReal.ofReal (lamB * Real.pi * r ^ 2) := by
    simp only [Λ, smul_apply, smul_eq_mul, hvol_B,
      ← ENNReal.ofReal_mul hlam.le, mul_assoc]
  have hΛ_B_lt : Λ B < ⊤ := by rw [hΛ_B]; exact ENNReal.ofReal_lt_top
  let rn : ℕ → ℝ := fun n ↦ r * (1 - 1 / ((n : ℝ) + 2))
  have hrn_pos : ∀ n, 0 < rn n := fun n ↦ by
    dsimp only [rn]
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr hn
    exact mul_pos hr_pos (sub_pos.mpr h1)
  have hrn_lt : ∀ n, rn n < r := fun n ↦ by
    dsimp only [rn]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  let A : ℕ → Set ℂ := fun n ↦ Metric.closedBall o (rn n) \ {o}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    measurableSet_closedBall.diff (measurableSet_singleton o)
  have hA_sub : ∀ n, A n ⊆ B := fun n x hx ↦
    ⟨lt_of_le_of_lt hx.1 (hrn_lt n), hx.2⟩
  have hA_mono : Monotone A := fun m n hmn x hx ↦ by
    refine ⟨?_, hx.2⟩
    have hx1 : dist x o ≤ rn m := Metric.mem_closedBall.mp hx.1
    rw [Metric.mem_closedBall]
    refine le_trans hx1 ?_
    dsimp only [rn]
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hle
    nlinarith
  have hA_union : ⋃ n : ℕ, A n = B := by
    refine Set.Subset.antisymm (Set.iUnion_subset hA_sub) fun x hx ↦ ?_
    have hdist : ‖x - o‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx.1
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - ‖x - o‖))
    refine Set.mem_iUnion.mpr ⟨n, ?_, hx.2⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp only [rn]
    have hgap : 0 < r - ‖x - o‖ := sub_pos.mpr hdist
    have hn2 : r / (r - ‖x - o‖) < (n : ℝ) + 2 := by linarith
    have hmul : r < ((n : ℝ) + 2) * (r - ‖x - o‖) := (div_lt_iff₀ hgap).mp hn2
    have hdiv : r / ((n : ℝ) + 2) < r - ‖x - o‖ := by
      rw [div_lt_iff₀' (by positivity)]; exact hmul
    linarith [show r * (1 - 1 / ((n : ℝ) + 2)) = r - r / ((n : ℝ) + 2) by ring]
  have hae_fin : ∀ᵐ ω ∂Pmeas, interCellInterferenceENNReal Φ ρI α u ω o < ⊤ :=
    ae_interCellInterferenceENNReal_lt_top hΦ hlam.le hα hρ.le
  have hae_nat_A : ∀ᵐ ω ∂Pmeas, ∀ n : ℕ, ∃ k : ℕ, Φ ω (A n) = k :=
    ae_all_iff.mpr fun n ↦
      hΦ.ae_exists_eq_natCast (hA_meas n) (lt_of_le_of_lt (measure_mono (hA_sub n)) hΛ_B_lt)
  have hae_floor_B : ∀ᵐ ω ∂Pmeas, (⌊(Φ ω B).toNNReal⌋₊ : ℝ≥0∞) = Φ ω B :=
    hΦ.ae_natCast_natFloor_eq hB_meas hΛ_B_lt
  set E1 : Set Ω := {ω | ⌊(Φ ω B).toNNReal⌋₊ ≠ 0}
  set E2 : Set Ω := {ω | τ < interCellInterference Φ ρI α u ω o / (P * pathLoss α d)}
  have hLaw_B := hΦ.hasLaw_natFloor hB_meas hΛ_B_lt
  have hP_E1 : Pmeas.real E1 = 1 - Real.exp (-(lamB * Real.pi * r ^ 2)) := by
    have hset_eq : E1 = (fun ω ↦ ⌊(Φ ω B).toNNReal⌋₊) ⁻¹' ({0}ᶜ : Set ℕ) := by
      ext ω; simp [E1]
    rw [hset_eq, Measure.real_def, ← Measure.map_apply_of_aemeasurable hLaw_B.aemeasurable
      (measurableSet_singleton 0).compl, hLaw_B.map_eq, ← Measure.real_def,
      probReal_compl_eq_one_sub (measurableSet_singleton 0),
      TauCeti.Probability.poissonMeasure_real_singleton_zero, hΛ_B,
      ENNReal.ofReal, ENNReal.toNNReal_coe, Real.coe_toNNReal _ (by positivity)]
  have hae_imp : ∀ᵐ ω ∂Pmeas, ω ∈ E1 → ω ∈ E2 := by
    filter_upwards [hae_fin, hae_nat_A, hae_floor_B] with ω hfin hnat hfl hE1
    have hΦB_ne : Φ ω B ≠ 0 := by
      rw [← hfl]; exact_mod_cast hE1
    have hsup_ne : ⨆ n : ℕ, Φ ω (A n) ≠ 0 := by
      rwa [← hA_mono.measure_iUnion, hA_union]
    have hex : ∃ n : ℕ, Φ ω (A n) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hsup_ne (by simp [hall])
    obtain ⟨n, hn_ne⟩ := hex
    obtain ⟨k, hk⟩ := hnat n
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hn_ne (by simp [hk, h0])
    have h1_le : (1 : ℝ≥0∞) ≤ Φ ω (A n) := by rw [hk]; exact_mod_cast hk_pos
    have hval_gt : P * pathLoss α d * τ < interferenceCoupling ρI u * (rn n) ^ (-α) := by
      have hr_rpow : r ^ α = interferenceCoupling ρI u / (P * pathLoss α d * τ) := by
        dsimp only [r]
        rw [← Real.rpow_mul (div_pos hc (mul_pos hpl hτ)).le, one_div_mul_cancel hα0.ne',
          Real.rpow_one]
      have hrn_rpow_lt : (rn n) ^ α < r ^ α :=
        Real.rpow_lt_rpow (hrn_pos n).le (hrn_lt n) hα0
      rw [Real.rpow_neg (hrn_pos n).le, ← div_eq_mul_inv,
        lt_div_iff₀ (Real.rpow_pos_of_pos (hrn_pos n) α)]
      have h1 : P * pathLoss α d * τ * r ^ α = interferenceCoupling ρI u := by
        rw [hr_rpow, mul_div_cancel₀ _ (mul_pos hpl hτ).ne']
      nlinarith [mul_pos hpl hτ]
    have hker_ge : ∀ x ∈ A n,
        ENNReal.ofReal (interferenceCoupling ρI u * (rn n) ^ (-α)) ≤
          interferenceKernel ρI α u x o := fun x hx ↦ by
      rw [interferenceKernel_apply, pathLoss_apply]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc.le)
      have hx_pos : 0 < ‖x - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.2)
      have hx_le : ‖x - o‖ ≤ rn n := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
      rw [Real.rpow_neg (hrn_pos n).le, Real.rpow_neg hx_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos α)
        (Real.rpow_le_rpow hx_pos.le hx_le hα0.le)
    have hlint_ge : ENNReal.ofReal (interferenceCoupling ρI u * (rn n) ^ (-α)) ≤
        interCellInterferenceENNReal Φ ρI α u ω o := by
      rw [interCellInterferenceENNReal_def, ProbabilityTheory.ennrealShotNoise_def]
      calc ENNReal.ofReal (interferenceCoupling ρI u * (rn n) ^ (-α))
          = ENNReal.ofReal (interferenceCoupling ρI u * (rn n) ^ (-α)) * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal (interferenceCoupling ρI u * (rn n) ^ (-α)) * Φ ω (A n) := by
            gcongr
        _ = ∫⁻ _ in A n, ENNReal.ofReal (interferenceCoupling ρI u * (rn n) ^ (-α)) ∂(Φ ω) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in A n, interferenceKernel ρI α u x o ∂(Φ ω) :=
            setLIntegral_mono' (hA_meas n) hker_ge
        _ ≤ ∫⁻ x, interferenceKernel ρI α u x o ∂(Φ ω) := setLIntegral_le_lintegral _ _
    have hreal_ge : interferenceCoupling ρI u * (rn n) ^ (-α) ≤
        interCellInterference Φ ρI α u ω o := by
      have hnn : 0 ≤ interferenceCoupling ρI u * (rn n) ^ (-α) :=
        mul_nonneg hc.le (Real.rpow_nonneg (hrn_pos n).le _)
      rw [interCellInterference_def, ← ENNReal.toReal_ofReal hnn]
      exact ENNReal.toReal_mono hfin.ne hlint_ge
    change τ < interCellInterference Φ ρI α u ω o / (P * pathLoss α d)
    rw [lt_div_iff₀' hpl]
    linarith
  rw [← hP_E1, Measure.real_def, Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top Pmeas E2) (measure_mono_ae hae_imp)

/-- Uniform positive outage floor for `λ_b > 0` (Section IV.A, line 707): for any positive
threshold `τ = tauFar ... > 0` and ANY channel estimation error random matrix `E`, the far-user
outage probability is bounded below by `1 - exp(-λ_b π r^2) > 0`. -/
theorem farOutageProb_interference_floor_pos {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {N M K : ℕ} {Φ : Ω → Measure ℂ} {lamB α ρI P d βk βtk σSq Rtk : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {o : ℂ}
    {Hhat : Matrix (Fin N) (Fin M) ℂ} {V : Matrix (Fin M) (Fin K) ℂ}
    (E : Ω → Matrix (Fin N) (Fin M) ℂ)
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure Pmeas Φ
      ((ENNReal.ofReal lamB) • (volume : Measure ℂ)))
    (hlam : 0 < lamB) (hα : 2 < α) (hρ : 0 < ρI) (hc : 0 < interferenceCoupling ρI u)
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq) (hR : 0 < Rtk)
    (hμ : projMean u Hhat V k ≠ 0)
    (hτ : 0 < tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k)) :
    let τ := tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k)
    let r := (interferenceCoupling ρI u / (P * pathLoss α d * τ)) ^ (1 / α)
    0 < 1 - Real.exp (-(lamB * Real.pi * r ^ 2)) ∧
      1 - Real.exp (-(lamB * Real.pi * r ^ 2)) ≤
        farOutageProb Pmeas
          (fun ω ↦ sinrFarMessage P α d βk βtk
            (interCellInterference Φ ρI α u ω o) σSq k u Hhat (E ω) V) Rtk := by
  intro τ r
  have : IsProbabilityMeasure Pmeas := hΦ.isProbabilityMeasure
  obtain ⟨hpos, hprob⟩ := interCellInterference_gt_prob_ge (u := u) (o := o)
    hΦ hlam hα hρ hc hP hd hτ
  refine ⟨hpos, hprob.trans ?_⟩
  rw [farOutageProb_def]
  refine measureReal_mono fun ω hω ↦ ?_
  have hI_nn : 0 ≤ interCellInterference Φ ρI α u ω o := by
    rw [interCellInterference_def]; exact ENNReal.toReal_nonneg
  change Real.logb 2 (1 + sinrFarMessage P α d βk βtk
    (interCellInterference Φ ρI α u ω o) σSq k u Hhat (E ω) V) < Rtk
  rw [← not_le, sinrFarMessage_ge_iff hβ hP hd hR k u Hhat (E ω) V
    (sinrFarMessage_denom_pos hP hd hI_nn hσSq hμ)]
  have hsum_nn : 0 ≤ ∑ i : Fin K, ‖projError u (E ω) V i +
      nuShift1 k βk (projMean u Hhat V) i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgt : τ < interCellInterference Φ ρI α u ω o / (P * pathLoss α d) := hω
  linarith

/-- Non-vanishing of the far-user outage probability for `λ_b > 0` and ANY positive target rate
`R_{k̃} > 0` (Section IV.A, line 707): arbitrarily low outage cannot be attained as `σ_h^2 → 0+`. -/
theorem farOutageProb_interference_floor_not_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : ℝ → Measure Ω} {N M K : ℕ} {Φ : ℝ → Ω → Measure ℂ}
    {lamB α ρI P d βk βtk σSq Rtk : ℝ} {k : Fin K} {u : Fin N → ℂ} {o : ℂ}
    {Hhat : Matrix (Fin N) (Fin M) ℂ} {V : Matrix (Fin M) (Fin K) ℂ}
    (E : ℝ → Ω → Matrix (Fin N) (Fin M) ℂ)
    (hΦ : ∀ σhSq > 0, TauCeti.Probability.IsPoissonRandomMeasure (Pmeas σhSq) (Φ σhSq)
      ((ENNReal.ofReal lamB) • (volume : Measure ℂ)))
    (hlam : 0 < lamB) (hα : 2 < α) (hρ : 0 < ρI) (hc : 0 < interferenceCoupling ρI u)
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq) (hR : 0 < Rtk)
    (hμ : projMean u Hhat V k ≠ 0) :
    ¬ Tendsto
      (fun σhSq : ℝ ↦
        farOutageProb (Pmeas σhSq)
          (fun ω ↦ sinrFarMessage P α d βk βtk
            (interCellInterference (Φ σhSq) ρI α u ω o) σSq k u Hhat (E σhSq ω) V) Rtk)
      (𝓝[>] 0) (𝓝 0) := by
  intro htend
  set τ := tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k)
  set τ' := max τ 1
  have hτ'_pos : 0 < τ' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set r' := (interferenceCoupling ρI u / (P * pathLoss α d * τ')) ^ (1 / α)
  set cFloor := 1 - Real.exp (-(lamB * Real.pi * r' ^ 2))
  have hcFloor_pos : 0 < cFloor := by
    dsimp only [cFloor]
    rw [sub_pos, Real.exp_lt_one_iff]
    have hpl : 0 < P * pathLoss α d := by
      rw [pathLoss_apply]; exact mul_pos hP (Real.rpow_pos_of_pos hd _)
    have hr'_pos : 0 < r' := Real.rpow_pos_of_pos (div_pos hc (mul_pos hpl hτ'_pos)) _
    have hprod : 0 < lamB * Real.pi * r' ^ 2 := by positivity
    linarith
  have hge_ev : ∀ᶠ σhSq in 𝓝[>] (0 : ℝ),
      cFloor ≤ farOutageProb (Pmeas σhSq)
        (fun ω ↦ sinrFarMessage P α d βk βtk
          (interCellInterference (Φ σhSq) ρI α u ω o) σSq k u Hhat (E σhSq ω) V) Rtk := by
    filter_upwards [self_mem_nhdsWithin] with σhSq hσ
    have : IsProbabilityMeasure (Pmeas σhSq) := (hΦ σhSq hσ).isProbabilityMeasure
    have hprob := (interCellInterference_gt_prob_ge (u := u) (o := o)
      (hΦ σhSq hσ) hlam hα hρ hc hP hd hτ'_pos).2
    refine hprob.trans ?_
    rw [farOutageProb_def]
    refine measureReal_mono fun ω hω ↦ ?_
    have hI_nn : 0 ≤ interCellInterference (Φ σhSq) ρI α u ω o := by
      rw [interCellInterference_def]; exact ENNReal.toReal_nonneg
    change Real.logb 2 (1 + sinrFarMessage P α d βk βtk
      (interCellInterference (Φ σhSq) ρI α u ω o) σSq k u Hhat (E σhSq ω) V) < Rtk
    rw [← not_le, sinrFarMessage_ge_iff hβ hP hd hR k u Hhat (E σhSq ω) V
      (sinrFarMessage_denom_pos hP hd hI_nn hσSq hμ)]
    have hsum_nn : 0 ≤ ∑ i : Fin K, ‖projError u (E σhSq ω) V i +
        nuShift1 k βk (projMean u Hhat V) i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hgt : τ' < interCellInterference (Φ σhSq) ρI α u ω o / (P * pathLoss α d) := hω
    have hle : τ ≤ τ' := le_max_left _ _
    linarith
  have h0_ge : cFloor ≤ 0 := ge_of_tendsto htend hge_ev
  linarith

/-! ### 4. Near-User Union and Chernoff Bounds (eqs. (66)–(69)) -/

/-- Union upper bound on the conditional near-user outage probability `p_{k|H}` (eq. (66),
`eqn:plcalHup`). -/
theorem nearOutageProb_le_union_bound {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    (sinrNearToFar sinrOwn : Ω → ℝ) (Rtk Rk : ℝ) :
    nearOutageProb Pmeas sinrNearToFar sinrOwn Rtk Rk ≤
      farOutageProb Pmeas sinrNearToFar Rtk + farOutageProb Pmeas sinrOwn Rk := by
  rw [nearOutageProb_def, farOutageProb_def, farOutageProb_def,
    show {ω | Real.logb 2 (1 + sinrNearToFar ω) < Rtk ∨ Real.logb 2 (1 + sinrOwn ω) < Rk} =
        {ω | Real.logb 2 (1 + sinrNearToFar ω) < Rtk} ∪
          {ω | Real.logb 2 (1 + sinrOwn ω) < Rk} by ext ω; simp]
  exact measureReal_union_le _ _

/-- Strict Chernoff upper bound on the interference-free (`λ_b = 0`) conditional near-user outage
probability `p_{k|H}` (eq. (69), `eqn:pkh_bdfinaexp`). -/
theorem nearOutageProb_chernoff_lt {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {N M K : ℕ} {P α d βk βtk σSq Rtk Rk σhSq sHat : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : Ω → Matrix (Fin N) (Fin M) ℂ}
    {covBase Ψ : Matrix (Fin K) (Fin K) ℂ} {υ : Fin K → ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq)
    (hRtk : 0 < Rtk) (hRk : 0 < Rk) (hμ : projMean u Hhat V k ≠ 0)
    (hυ : ∀ i, 0 < υ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covBase = Ψ * Matrix.diagonal (fun i ↦ (υ i : ℂ)) * Ψᴴ)
    (hσ : 0 < σhSq) (hsHat : 0 < sHat) (hsHat_lt : ∀ i, sHat * υ i < 1)
    (hLaw : HasLaw (fun ω ↦ projError u (E ω) V)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)) Pmeas) :
    nearOutageProb Pmeas
        (fun ω ↦ sinrFarMessage P α d βk βtk 0 σSq k u Hhat (E ω) V)
        (fun ω ↦ sinrNearOwn P α d βk 0 σSq k u Hhat (E ω) V) Rtk Rk <
      Real.exp (-(∑ i : Fin K, Real.log (1 - sHat * υ i))) *
        (Real.exp (-(sHat / σhSq) *
            (thetaCond Rtk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) -
              βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 +
              ∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) i‖ ^ 2 /
                (sHat * υ i - 1))) +
          Real.exp (-(sHat / σhSq) *
            (thetaCond Rk βk P α d (effNoiseVar σSq u) (projMean u Hhat V k) +
              ∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift2 k (projMean u Hhat V)) i‖ ^ 2 /
                (sHat * υ i - 1)))) := by
  have h1 := farOutageProb_chernoff_lt (α := α) hβ hP hd hσSq hRtk hμ hυ hΨ hspec hσ hsHat
    hsHat_lt hLaw
  have htau_eq : tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) =
      thetaCond Rtk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) -
        βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 := by
    simp only [tauFar_apply, tauBarFar_apply, thetaCond_apply, thetaBar_apply]; ring
  rw [htau_eq] at h1
  have h2 : farOutageProb Pmeas (fun ω ↦ sinrNearOwn P α d βk 0 σSq k u Hhat (E ω) V) Rk <
      Real.exp (-(sHat / σhSq) *
          (thetaCond Rk βk P α d (effNoiseVar σSq u) (projMean u Hhat V k) +
            ∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift2 k (projMean u Hhat V)) i‖ ^ 2 /
              (sHat * υ i - 1))) *
        Real.exp (-(∑ i : Fin K, Real.log (1 - sHat * υ i))) := by
    rw [nearOwnOutageProb_eq_quadForm_tail hP hd hσSq hRk hμ hLaw]
    exact chernoff_quadForm_tail_lt hυ hΨ hspec hσ _ _ hsHat hsHat_lt
  have hunion := nearOutageProb_le_union_bound Pmeas
    (fun ω ↦ sinrFarMessage P α d βk βtk 0 σSq k u Hhat (E ω) V)
    (fun ω ↦ sinrNearOwn P α d βk 0 σSq k u Hhat (E ω) V) Rtk Rk
  linarith [add_lt_add h1 h2]

/-! ### 5. Theorem 6: Asymptotic Outage of the Near User (`the:upp2`, eqs. (70)–(71)) -/

/-- Theorem 6 (`the:upp2`, eqs. (70)–(71) `eqn:rtk_thre1`, `eqn:rk_bound`): for a family of
interference-free (`λ_b = 0`) error channels with `projError u (E σ_h^2) V ~ CN(0, σ_h^2 Σ₀)`,
the conditional near-user outage probability `p_{k|H}` vanishes as `σ_h^2 → 0+` whenever `R_{k̃}`
and `R_k` satisfy eqs. (70)–(71). -/
theorem theorem6_near_asymptotic_vanishing {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : ℝ → Measure Ω} {N M K : ℕ} {P α d βk βtk σSq Rtk Rk : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : ℝ → Ω → Matrix (Fin N) (Fin M) ℂ}
    {covBase Ψ : Matrix (Fin K) (Fin K) ℂ} {υ : Fin K → ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq)
    (hμ : projMean u Hhat V k ≠ 0) (hυ : ∀ i, 0 < υ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covBase = Ψ * Matrix.diagonal (fun i ↦ (υ i : ℂ)) * Ψᴴ)
    (hLaw : ∀ σhSq > 0, HasLaw (fun ω ↦ projError u (E σhSq ω) V)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • covBase)) (Pmeas σhSq))
    (hRate1 : Rtk < Real.logb 2 (1 + (βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2) /
      (∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) i‖ ^ 2 +
        βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 +
        effNoiseVar σSq u / (P * pathLoss α d))))
    (hRate2 : Rk < Real.logb 2 (1 + (‖projMean u Hhat V k‖ ^ 2 * βk ^ 2) /
      (∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift2 k (projMean u Hhat V)) i‖ ^ 2 +
        effNoiseVar σSq u / (P * pathLoss α d)))) :
    Tendsto
      (fun σhSq : ℝ ↦
        nearOutageProb (Pmeas σhSq)
          (fun ω ↦ sinrFarMessage P α d βk βtk 0 σSq k u Hhat (E σhSq ω) V)
          (fun ω ↦ sinrNearOwn P α d βk 0 σSq k u Hhat (E σhSq ω) V) Rtk Rk)
      (𝓝[>] 0) (𝓝 0) := by
  have ht1 := theorem5_far_asymptotic_vanishing hβ hP hd hσSq hμ hυ hΨ hspec hLaw hRate1
  have ht2 : Tendsto
      (fun σhSq : ℝ ↦
        farOutageProb (Pmeas σhSq)
          (fun ω ↦ sinrNearOwn P α d βk 0 σSq k u Hhat (E σhSq ω) V) Rk)
      (𝓝[>] 0) (𝓝 0) := by
    by_cases hR : 0 < Rk
    · refine (quadForm_tail_tendsto_zero hυ hΨ hspec _
        (rate_lt_logb_iff_thetaCond_gt hP hd hσSq hR hμ hRate2)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σhSq hσ
      exact (nearOwnOutageProb_eq_quadForm_tail hP hd hσSq hR hμ (hLaw σhSq hσ)).symm
    · push Not at hR
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σhSq _
      have hempty :
          {ω | Real.logb 2 (1 + sinrNearOwn P α d βk 0 σSq k u Hhat (E σhSq ω) V) < Rk} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hnn := sinrNearOwn_nonneg (α := α) (βk := βk) (E := E σhSq ω) hP hd le_rfl hσSq hμ
        exact hR.trans (Real.logb_nonneg (by norm_num) (by linarith))
      simp [farOutageProb_def, hempty]
  have hsum : Tendsto
      (fun σhSq : ℝ ↦
        farOutageProb (Pmeas σhSq)
            (fun ω ↦ sinrFarMessage P α d βk βtk 0 σSq k u Hhat (E σhSq ω) V) Rtk +
          farOutageProb (Pmeas σhSq)
            (fun ω ↦ sinrNearOwn P α d βk 0 σSq k u Hhat (E σhSq ω) V) Rk)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using ht1.add ht2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ by rw [nearOutageProb_def]; exact measureReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with σhSq _
  exact nearOutageProb_le_union_bound (Pmeas σhSq) _ _ Rtk Rk

/-- Theorem 6 (`the:upp2`, eqs. (70)–(71)), `channelKFactor → +∞` formulation: as the channel
K-factor diverges to `+∞`, the interference-free conditional near-user outage probability vanishes
whenever `R_{k̃}` and `R_k` satisfy eqs. (70)–(71). -/
theorem theorem6_near_asymptotic_vanishing_channelKFactor {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {Pmeas : ℝ → Measure Ω} {N M K : ℕ} {P α d βk βtk σSq Rtk Rk : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : ℝ → Ω → Matrix (Fin N) (Fin M) ℂ}
    {R_t : Matrix (Fin M) (Fin M) ℂ} {R_r : Matrix (Fin N) (Fin N) ℂ}
    {covBase Ψ : Matrix (Fin K) (Fin K) ℂ} {υ : Fin K → ℝ} {σhSq : ι → ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq)
    (hμ : projMean u Hhat V k ≠ 0) (hRt : R_t.PosDef) (hRr : R_r.PosDef)
    (hυ : ∀ i, 0 < υ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : covBase = Ψ * Matrix.diagonal (fun i ↦ (υ i : ℂ)) * Ψᴴ)
    (hLaw : ∀ s > 0, HasLaw (fun ω ↦ projError u (E s ω) V)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((s : ℂ) • covBase)) (Pmeas s))
    (hRate1 : Rtk < Real.logb 2 (1 + (βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2) /
      (∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) i‖ ^ 2 +
        βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 +
        effNoiseVar σSq u / (P * pathLoss α d))))
    (hRate2 : Rk < Real.logb 2 (1 + (‖projMean u Hhat V k‖ ^ 2 * βk ^ 2) /
      (∑ i : Fin K, ‖(Ψᴴ *ᵥ nuShift2 k (projMean u Hhat V)) i‖ ^ 2 +
        effNoiseVar σSq u / (P * pathLoss α d))))
    (hσ_pos : ∀ᶠ t in l, 0 < σhSq t)
    (hK : Tendsto (fun t ↦ channelKFactor Hhat (σhSq t) R_t R_r) l atTop) :
    Tendsto
      (fun t : ι ↦
        nearOutageProb (Pmeas (σhSq t))
          (fun ω ↦ sinrFarMessage P α d βk βtk 0 σSq k u Hhat (E (σhSq t) ω) V)
          (fun ω ↦ sinrNearOwn P α d βk 0 σSq k u Hhat (E (σhSq t) ω) V) Rtk Rk)
      l (𝓝 0) :=
  (theorem6_near_asymptotic_vanishing hβ hP hd hσSq hμ hυ hΨ hspec hLaw hRate1 hRate2).comp
    (tendsto_sigmaSq_nhdsGT_zero_of_channelKFactor_atTop hμ hRt hRr hσ_pos hK)

end Papers.arxiv_2209_11390
