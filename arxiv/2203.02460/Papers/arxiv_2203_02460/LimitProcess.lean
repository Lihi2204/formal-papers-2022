module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.ForcingConvergence
public import Papers.arxiv_2203_02460.DiscreteApproximation
public import Papers.arxiv_2203_02460.LimitSVE
public import Papers.arxiv_2203_02460.ModifiedError
public import Papers.arxiv_2203_02460.Defs
public import Papers.arxiv_2203_02460.VolterraSolution
public import Papers.arxiv_2203_02460.EulerScheme
public import PaperLib.Probability.CentralLimitTheorem.StableConvergence
public import PaperLib.Probability.CentralLimitTheorem.StableSlutsky
public import PaperLib.Probability.StochasticCalculus.StableMartingaleTransfer
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Papers.arxiv_2203_02460.VolterraSVE
import Papers.arxiv_2203_02460.VolterraKernel
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Limit Error Process Convergence: `L^2` Perturbation and Fixed-`m` Discrete Convergence

This module proves:
- `L^2` perturbation and Billingsley 3-epsilon approximation theorems for stable convergence and
  convergence in distribution on `EuclideanSpace ℝ ι`;
- Fixed-`m` discrete stable convergence via filtration enlargement and conditional Gaussian laws
  for `limitForcing`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02460

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped Topology NNReal ENNReal

/-! ### 1. Stable-convergence `L^2`-perturbation and Billingsley 3-epsilon lemmas -/

section L2Approx

private lemma integrable_finset_sum_lp {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_lp {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_lp s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma tendsto_finset_sum_zero_lp {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa only [add_zero] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_cexp_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let x : ℝ := a - b
  have hexp : Complex.exp ((x : ℂ) * Complex.I) - 1 =
      (((Real.cos x - 1 : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    push_cast
    ring
  rw [hexp]
  have hsq : ‖(((Real.cos x - 1 : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (Real.cos x - 1) ^ 2 + Real.sin x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    ring
  have htrig : (Real.cos x - 1) ^ 2 + Real.sin x ^ 2 = 4 * Real.sin (x / 2) ^ 2 := by
    have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul' (x / 2)
      rw [mul_div_cancel₀ x two_ne_zero] at this
      have hsc := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq x
    nlinarith
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsin_sq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hle_sq : ‖(((Real.cos x - 1 : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      |x| ^ 2 := by
    rw [hsq, htrig, sq_abs]
    linarith
  nlinarith [norm_nonneg (((Real.cos x - 1 : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I),
    abs_nonneg x]

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have hf_int : Integrable (fun ω ↦ |f ω|) P := (hf.integrable one_le_two).norm
  have hf_sq : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  let c : ℝ := ∫ ω, |f ω| ∂P
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
  have h_nn : 0 ≤ ∫ ω, (|f ω| - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hcalc : ∫ ω, (|f ω| - c) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - 2 * c * c + c ^ 2 := by
    have hexp : (fun ω ↦ (|f ω| - c) ^ 2) =
        fun ω ↦ (f ω ^ 2 - (2 * c) * |f ω|) + c ^ 2 := funext fun ω ↦ by
      rw [sub_sq, sq_abs]; ring
    have hsub : Integrable (fun ω ↦ f ω ^ 2 - (2 * c) * |f ω|) P :=
      hf_sq.sub (hf_int.const_mul (2 * c))
    rw [hexp, integral_add hsub (integrable_const _),
      integral_sub hf_sq (hf_int.const_mul (2 * c)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  have hsq : c ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by linarith
  exact (Real.le_sqrt hc_nn (integral_nonneg fun _ ↦ sq_nonneg _)).mpr hsq

private lemma norm_charFun_cond_map_sub_le {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → EuclideanSpace ℝ ι}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hdiff : ∀ i : ι, MemLp (fun ω ↦ (X ω).ofLp i - (Y ω).ofLp i) 2 P)
    {F : Set Ω} (hFP : P F ≠ 0) (u : EuclideanSpace ℝ ι) :
    ‖charFun ((P[|F]).map X) u - charFun ((P[|F]).map Y) u‖ ≤
      (P.real F)⁻¹ * ∑ i : ι, |u.ofLp i| *
        Real.sqrt (∫ ω, ((X ω).ofLp i - (Y ω).ofLp i) ^ 2 ∂P) := by
  let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
  have hcont : Continuous (fun y : EuclideanSpace ℝ ι ↦
      Complex.exp ((inner ℝ y u : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  have hX_c : AEMeasurable X (P[|F]) := hX.mono_ac cond_absolutelyContinuous
  have hY_c : AEMeasurable Y (P[|F]) := hY.mono_ac cond_absolutelyContinuous
  have hI_X : Integrable (fun ω ↦ Complex.exp ((inner ℝ (X ω) u : ℂ) * Complex.I)) (P[|F]) :=
    Integrable.of_bound (hcont.measurable.comp_aemeasurable hX_c).aestronglyMeasurable 1
      (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hI_Y : Integrable (fun ω ↦ Complex.exp ((inner ℝ (Y ω) u : ℂ) * Complex.I)) (P[|F]) :=
    Integrable.of_bound (hcont.measurable.comp_aemeasurable hY_c).aestronglyMeasurable 1
      (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [charFun_apply, charFun_apply, integral_map hX_c hcont.aestronglyMeasurable,
    integral_map hY_c hcont.aestronglyMeasurable, ← integral_sub hI_X hI_Y]
  have h_pt : ∀ ω, ‖Complex.exp ((inner ℝ (X ω) u : ℂ) * Complex.I) -
      Complex.exp ((inner ℝ (Y ω) u : ℂ) * Complex.I)‖ ≤
      ∑ i : ι, |u.ofLp i| * |(X ω).ofLp i - (Y ω).ofLp i| := fun ω ↦ by
    refine (norm_cexp_mul_I_sub_le _ _).trans ?_
    rw [← inner_sub_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul, PiLp.sub_apply]
  have h_int_i : ∀ i : ι, Integrable (fun ω ↦ |u.ofLp i| * |(X ω).ofLp i - (Y ω).ofLp i|) P :=
    fun i ↦ (((hdiff i).integrable one_le_two).norm).const_mul _
  have h_int_sum : Integrable (fun ω ↦ ∑ i : ι, |u.ofLp i| * |(X ω).ofLp i - (Y ω).ofLp i|) P :=
    integrable_finset_sum_lp _ fun i _ ↦ h_int_i i
  have h_int_cond : Integrable
      (fun ω ↦ ∑ i : ι, |u.ofLp i| * |(X ω).ofLp i - (Y ω).ofLp i|) (P[|F]) := by
    unfold ProbabilityTheory.cond
    exact (h_int_sum.restrict).smul_measure (ENNReal.inv_ne_top.mpr hFP)
  have h1 : ‖∫ ω, (Complex.exp ((inner ℝ (X ω) u : ℂ) * Complex.I) -
      Complex.exp ((inner ℝ (Y ω) u : ℂ) * Complex.I)) ∂(P[|F])‖ ≤
      ∫ ω, ∑ i : ι, |u.ofLp i| * |(X ω).ofLp i - (Y ω).ofLp i| ∂(P[|F]) :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono (hI_X.sub hI_Y).norm h_int_cond h_pt)
  refine h1.trans ?_
  unfold ProbabilityTheory.cond
  rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
  have hle_univ : ∫ ω in F, (∑ i : ι, |u.ofLp i| * |(X ω).ofLp i - (Y ω).ofLp i|) ∂P ≤
      ∫ ω, (∑ i : ι, |u.ofLp i| * |(X ω).ofLp i - (Y ω).ofLp i|) ∂P :=
    setIntegral_le_integral h_int_sum (.of_forall fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  refine hle_univ.trans ?_
  rw [integral_finset_sum_lp _ fun i _ ↦ h_int_i i]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_integral_sq (hdiff i)) (abs_nonneg _)

lemma tendstoStably_iff_forall_cond_charFun {ι Ω E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [mE : MeasurableSpace E] [BorelSpace E]
    {X : ι → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {Z : Ω → E}
    {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] :
    TendstoStably X l Z mG P ↔
      mG ≤ m₀ ∧ (∀ i, AEMeasurable (X i) P) ∧ AEMeasurable Z P ∧
        ∀ F : Set Ω, MeasurableSet[mG] F → P F ≠ 0 → ∀ u : E,
          Tendsto (fun i ↦ charFun ((P[|F]).map (X i)) u) l
            (𝓝 (charFun ((P[|F]).map Z) u)) := by
  rw [tendstoStably_iff_forall_cond]
  refine ⟨fun ⟨hm, hX, hZ, hcond⟩ ↦ ⟨hm, hX, hZ, fun F hF hFP u ↦ ?_⟩,
    fun ⟨hm, hX, hZ, hcf⟩ ↦ ⟨hm, hX, hZ, fun F hF hFP ↦ ?_⟩⟩
  · let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
    have hcont : Tendsto (fun i ↦ ∫ x, BoundedContinuousFunction.innerProbChar u x
        ∂((P[|F]).map (X i))) l
        (𝓝 (∫ x, BoundedContinuousFunction.innerProbChar u x ∂((P[|F]).map Z))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp (hcond F hF hFP)
        (BoundedContinuousFunction.innerProbChar u)
    simpa [charFun_eq_integral_innerProbChar] using hcont
  · let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
    rw [tendsto_iff_seq_tendsto]
    intro s hs
    exact ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ (hcf F hF hFP u).comp hs

private lemma tendsto_charFun_cond_sub_zero {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : ℕ → Ω → EuclideanSpace ℝ ι}
    (hX_m : ∀ n, AEMeasurable (X n) P) (hZ_m : ∀ n, AEMeasurable (Z n) P)
    (hdiff_lp : ∀ᶠ n in atTop, ∀ i : ι, MemLp (fun ω ↦ (Z n ω).ofLp i - (X n ω).ofLp i) 2 P)
    (hdiff : ∀ i : ι,
      Tendsto (fun n ↦ ∫ ω, ((Z n ω).ofLp i - (X n ω).ofLp i) ^ 2 ∂P) atTop (𝓝 0))
    {F : Set Ω} (hFP : P F ≠ 0) (u : EuclideanSpace ℝ ι) :
    Tendsto (fun n ↦ charFun ((P[|F]).map (Z n)) u - charFun ((P[|F]).map (X n)) u)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrhs : Tendsto (fun n ↦ (P.real F)⁻¹ * ∑ i : ι, |u.ofLp i| *
      Real.sqrt (∫ ω, ((Z n ω).ofLp i - (X n ω).ofLp i) ^ 2 ∂P)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ∑ i : ι, |u.ofLp i| *
        Real.sqrt (∫ ω, ((Z n ω).ofLp i - (X n ω).ofLp i) ^ 2 ∂P)) atTop (𝓝 0) :=
      tendsto_finset_sum_zero_lp (Finset.univ : Finset ι) fun i _ ↦ by
        simpa using ((Real.continuous_sqrt.tendsto 0).comp (hdiff i)).const_mul |u.ofLp i|
    simpa using hsum.const_mul (P.real F)⁻¹
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
  filter_upwards [hdiff_lp] with n hlp
  exact norm_charFun_cond_map_sub_le (hZ_m n) (hX_m n) hlp hFP u

/-- `L^2`-perturbation invariance of `TendstoStablyKernel` on `EuclideanSpace ℝ ι`. -/
theorem tendstoStablyKernel_of_L2_sub_tendsto {Ω ι : Type*} [Finite ι]
    {mG : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : ℕ → Ω → EuclideanSpace ℝ ι} {κ : Ω → Measure (EuclideanSpace ℝ ι)}
    (hX : TendstoStablyKernel X atTop κ mG P)
    (hZ_m : ∀ n, AEMeasurable (Z n) P)
    (hdiff_lp : ∀ᶠ n in atTop, ∀ i : ι, MemLp (fun ω ↦ (Z n ω).ofLp i - (X n ω).ofLp i) 2 P)
    (hdiff : ∀ i : ι,
      Tendsto (fun n ↦ ∫ ω, ((Z n ω).ofLp i - (X n ω).ofLp i) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoStablyKernel Z atTop κ mG P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [tendstoStablyKernel_iff_forall_cond_charFun] at hX ⊢
  obtain ⟨hm, hX_m, hκp, hκm, hcf⟩ := hX
  refine ⟨hm, hZ_m, hκp, hκm, fun F hF hFP u ↦ ?_⟩
  simpa using (tendsto_charFun_cond_sub_zero hX_m hZ_m hdiff_lp hdiff hFP u).add (hcf F hF hFP u)

/-- `L^2`-perturbation invariance of `TendstoStably` on `EuclideanSpace ℝ ι`. -/
theorem tendstoStably_of_L2_sub_tendsto {Ω ι : Type*} [Finite ι]
    {mG : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : ℕ → Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ ι}
    (hX : TendstoStably X atTop Y mG P)
    (hZ_m : ∀ n, AEMeasurable (Z n) P)
    (hdiff_lp : ∀ᶠ n in atTop, ∀ i : ι, MemLp (fun ω ↦ (Z n ω).ofLp i - (X n ω).ofLp i) 2 P)
    (hdiff : ∀ i : ι,
      Tendsto (fun n ↦ ∫ ω, ((Z n ω).ofLp i - (X n ω).ofLp i) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoStably Z atTop Y mG P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [tendstoStably_iff_forall_cond_charFun] at hX ⊢
  obtain ⟨hm, hX_m, hY_m, hcf⟩ := hX
  refine ⟨hm, hZ_m, hY_m, fun F hF hFP u ↦ ?_⟩
  simpa using (tendsto_charFun_cond_sub_zero hX_m hZ_m hdiff_lp hdiff hFP u).add (hcf F hF hFP u)

/-- Billingsley 3-epsilon theorem for `TendstoStably` on `EuclideanSpace ℝ ι` under uniform `L^2`
approximation. -/
theorem tendstoStably_of_L2_approx {Ω ι : Type*} [Finite ι]
    {mG : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {X_m : ℕ → ℕ → Ω → EuclideanSpace ℝ ι}
    {Y_m : ℕ → Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ ι}
    (hmG : mG ≤ mΩ) (hX_m : ∀ n, AEMeasurable (X n) P) (hY_m : AEMeasurable Y P)
    (h_fixed : ∀ {m : ℕ}, 0 < m → TendstoStably (fun n ↦ X_m n m) atTop (Y_m m) mG P)
    (hX_lp : ∀ {m : ℕ}, 0 < m → ∀ n, ∀ i : ι,
      MemLp (fun ω ↦ (X n ω).ofLp i - (X_m n m ω).ofLp i) 2 P)
    (hY_lp : ∀ {m : ℕ}, 0 < m → ∀ i : ι,
      MemLp (fun ω ↦ (Y_m m ω).ofLp i - (Y ω).ofLp i) 2 P)
    (h_unif : ∀ ε > 0, ∃ M : ℕ, ∀ {m : ℕ}, M ≤ m → 0 < m → ∀ n, ∀ i : ι,
      ∫ ω, ((X n ω).ofLp i - (X_m n m ω).ofLp i) ^ 2 ∂P < ε)
    (h_lim : ∀ i : ι,
      Tendsto (fun m ↦ ∫ ω, ((Y_m m ω).ofLp i - (Y ω).ofLp i) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoStably X atTop Y mG P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [tendstoStably_iff_forall_cond_charFun]
  refine ⟨hmG, hX_m, hY_m, fun F hF hFP u ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C_u : ℝ := (P.real F)⁻¹ * (∑ i : ι, |u.ofLp i|) + 1
  have hCu_pos : 0 < C_u := by
    have : 0 ≤ (P.real F)⁻¹ * (∑ i : ι, |u.ofLp i|) :=
      mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    linarith
  let δ : ℝ := (ε / (4 * C_u)) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (by positivity)
  have hsqrt_δ : Real.sqrt δ = ε / (4 * C_u) := Real.sqrt_sq (by positivity)
  have hbd_step : ∀ {U V : Ω → EuclideanSpace ℝ ι}, AEMeasurable U P → AEMeasurable V P →
      (∀ i : ι, MemLp (fun ω ↦ (U ω).ofLp i - (V ω).ofLp i) 2 P) →
      (∀ i : ι, ∫ ω, ((U ω).ofLp i - (V ω).ofLp i) ^ 2 ∂P < δ) →
      ‖charFun ((P[|F]).map U) u - charFun ((P[|F]).map V) u‖ ≤ ε / 4 := by
    intro U V hU hV hlp hlt
    refine (norm_charFun_cond_map_sub_le hU hV hlp hFP u).trans ?_
    have hsum : ∑ i : ι, |u.ofLp i| *
        Real.sqrt (∫ ω, ((U ω).ofLp i - (V ω).ofLp i) ^ 2 ∂P) ≤
        (∑ i : ι, |u.ofLp i|) * Real.sqrt δ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlt i).le) (abs_nonneg _)
    calc (P.real F)⁻¹ * _ ≤ (P.real F)⁻¹ * ((∑ i : ι, |u.ofLp i|) * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr measureReal_nonneg)
      _ = ((P.real F)⁻¹ * ∑ i : ι, |u.ofLp i|) * (ε / (4 * C_u)) := by rw [hsqrt_δ, mul_assoc]
      _ ≤ C_u * (ε / (4 * C_u)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_u]; linarith) (by positivity)
      _ = ε / 4 := by field_simp [hCu_pos.ne']
  obtain ⟨M₁, hM₁⟩ := h_unif δ hδ_pos
  have hM₂_ex : ∀ i : ι, ∃ M_i : ℕ, ∀ m ≥ M_i,
      ∫ ω, ((Y_m m ω).ofLp i - (Y ω).ofLp i) ^ 2 ∂P < δ := fun i ↦
    eventually_atTop.mp ((h_lim i).eventually (gt_mem_nhds hδ_pos))
  choose M_i hM_i using hM₂_ex
  let m : ℕ := max (max M₁ 1) (Finset.univ.sup M_i)
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_right M₁ 1) (le_max_left _ _))
  have hm_M₁ : M₁ ≤ m := le_trans (le_max_left M₁ 1) (le_max_left _ _)
  have hm_Mi : ∀ i : ι, M_i i ≤ m := fun i ↦
    le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
  obtain ⟨_, hXm_meas, hYm_meas, hcf_m⟩ := tendstoStably_iff_forall_cond_charFun.mp (h_fixed hm_pos)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcf_m F hF hFP u) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hbd_step (hX_m n) (hXm_meas n) (hX_lp hm_pos n) (hM₁ hm_M₁ hm_pos n)
  have h2 : ‖charFun ((P[|F]).map (X_m n m)) u - charFun ((P[|F]).map (Y_m m)) u‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN n hn
  have h3 := hbd_step hYm_meas hY_m (hY_lp hm_pos) (fun i ↦ hM_i i m (hm_Mi i))
  have htri : dist (charFun ((P[|F]).map (X n)) u) (charFun ((P[|F]).map Y) u) ≤
      dist (charFun ((P[|F]).map (X n)) u) (charFun ((P[|F]).map (X_m n m)) u) +
      dist (charFun ((P[|F]).map (X_m n m)) u) (charFun ((P[|F]).map (Y_m m)) u) +
      dist (charFun ((P[|F]).map (Y_m m)) u) (charFun ((P[|F]).map Y) u) :=
    (dist_triangle _ (charFun ((P[|F]).map (Y_m m)) u) _).trans
      (add_le_add_left (dist_triangle _ (charFun ((P[|F]).map (X_m n m)) u) _) _)
  simp only [dist_eq_norm] at htri ⊢
  linarith

lemma tendstoInDistribution_of_L2_sub_tendsto {Ω Ω' ι : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X Z : ℕ → Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
    (hX : TendstoInDistribution X atTop Y (fun _ ↦ P) Q)
    (hZ_m : ∀ n, AEMeasurable (Z n) P)
    (hdiff_lp : ∀ᶠ n in atTop, ∀ i : ι, MemLp (fun ω ↦ (Z n ω).ofLp i - (X n ω).ofLp i) 2 P)
    (hdiff : ∀ i : ι,
      Tendsto (fun n ↦ ∫ ω, ((Z n ω).ofLp i - (X n ω).ofLp i) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInDistribution Z atTop Y (fun _ ↦ P) Q := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨hZ_m, hX.aemeasurable_limit, ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ ?_⟩
  have hcf_X : Tendsto (fun n ↦ charFun (P.map (X n)) u) atTop (𝓝 (charFun (Q.map Y) u)) := by
    have hcont := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      hX.tendsto (BoundedContinuousFunction.innerProbChar u)
    simpa [charFun_eq_integral_innerProbChar] using hcont
  have hcond_univ : P[|Set.univ] = P := by unfold ProbabilityTheory.cond; simp
  have hsub := tendsto_charFun_cond_sub_zero hX.forall_aemeasurable hZ_m hdiff_lp hdiff
    (by simp : P Set.univ ≠ 0) u
  simp only [hcond_univ] at hsub
  simpa using hsub.add hcf_X

end L2Approx

/-! ### 2. Conditional Gaussian law for `limitForcing` and fixed-$m$ discrete convergence -/

section DiscreteFixedM

private lemma filtration_natural_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_sm : ∀ t, StronglyMeasurable (W t)) :
    Filtration.natural W hW_sm ≤ ℱ :=
  fun _ ↦ iSup₂_le fun s hst ↦ le_trans (hW.adapted s).comap_le (ℱ.mono hst)

private lemma timeMeasure_eq_nnvolume_restrict_lp (T : ℝ≥0) :
    timeMeasure T = TauCeti.nnvolume.restrict (Set.Ioc 0 T) := by
  rw [timeMeasure_def, TauCeti.nnvolume_def]

private lemma timeMeasure_eq_comap_restrict_lp (T : ℝ≥0) :
    timeMeasure T = Measure.comap NNReal.toReal (volume.restrict (Set.Ioc 0 (T : ℝ))) := by
  ext s hs
  rw [timeMeasure_apply T hs, (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply,
    Measure.restrict_apply
      (NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs),
    show Set.Ioc (0 : ℝ) (T : ℝ) = ((↑) : ℝ≥0 → ℝ) '' Set.Ioc 0 T from
      (NNReal.image_coe_Ioc (0 : ℝ≥0) T).symm, ← Set.image_inter NNReal.coe_injective]

private lemma continuous_finset_sum_lp {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma measurable_finset_sum_lp {ι X : Type*} {mX : MeasurableSpace X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Measurable[mX] (f i)) :
    Measurable[mX] (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using @measurable_const ℝ X _ mX (0 : ℝ)
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma measurable_itoIntegral_always {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    Measurable (hW.itoIntegral H t) := by
  classical
  by_cases h : (∀ᵐ ω ∂P, Continuous fun s ↦ W s ω) ∧ TauCeti.BrownianIntegrable ℱ P H
  · exact (((hW.isStronglyPredictable_itoIntegral h.1 h.2).stronglyAdapted t).mono
      (ℱ.le t)).measurable
  · have h0 : hW.itoIntegral H t = 0 := by
      rw [IsFilteredPreBrownianReal.itoIntegral_def,
        dite_eq_right_iff.mpr fun h' ↦ absurd h' h]; rfl
    rw [h0]; exact measurable_const

private lemma measurable_trunc_prod_lp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} (T : ℝ≥0) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsStronglyPredictable 𝒢 Z) :
    @Measurable (ℝ≥0 × Ω) ℝ ((inferInstance : MeasurableSpace ℝ≥0).prod (𝒢 T)) _
      (fun q : ℝ≥0 × Ω ↦ if q.1 ≤ T then Z q.1 q.2 else 0) := by
  classical
  let mProd : MeasurableSpace (ℝ≥0 × Ω) := (inferInstance : MeasurableSpace ℝ≥0).prod (𝒢 T)
  let φ : ℝ≥0 × Ω → ℝ≥0 × Ω := fun q ↦ (if q.1 ≤ T then q.1 else 0, q.2)
  have hφ : @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) mProd 𝒢.predictable φ := by
    rw [Filtration.predictable_eq_generateFrom_elementarySets]
    refine @measurable_generateFrom (ℝ≥0 × Ω) (ℝ≥0 × Ω) mProd _ _ fun u hu ↦ ?_
    rw [Filtration.mem_elementarySets_iff] at hu
    rcases hu with ⟨A, hA, rfl⟩ | ⟨a, b, A, hA, rfl⟩
    · have hset : φ ⁻¹' (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ A) =
          (({(0 : ℝ≥0)} ∪ Set.Ioi T) : Set ℝ≥0) ×ˢ A := by
        ext ⟨s, ω⟩; simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_union, Set.mem_Ioi]
        by_cases hs : s ≤ T
        · simp [hs, hs.not_gt]
        · simp [hs, lt_of_not_ge hs]
      rw [show (⊥ : ℝ≥0) = 0 from rfl, hset]
      exact @MeasurableSet.prod ℝ≥0 Ω _ (𝒢 T) _ _
        ((measurableSet_singleton (0 : ℝ≥0)).union measurableSet_Ioi)
        (𝒢.mono (bot_le : (0 : ℝ≥0) ≤ T) A hA)
    · by_cases ha : a < T
      · have hset : φ ⁻¹' (Set.Ioc a b ×ˢ A) = (Set.Ioc a b ∩ Set.Iic T) ×ˢ A := by
          ext ⟨s, ω⟩; simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_Ioc,
            Set.mem_Iic]; by_cases hs : s ≤ T <;> simp [hs]
        rw [hset]
        exact @MeasurableSet.prod ℝ≥0 Ω _ (𝒢 T) _ _ (measurableSet_Ioc.inter measurableSet_Iic)
          (𝒢.mono ha.le A hA)
      · have hset : φ ⁻¹' (Set.Ioc a b ×ˢ A) = ∅ := by
          ext ⟨s, ω⟩; simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc,
            Set.mem_empty_iff_false, iff_false, not_and]; intro hs _
          by_cases hT : s ≤ T
          · simp only [hT, ↓reduceIte] at hs; exact not_le.mpr hs.1 (le_trans hT (not_lt.mp ha))
          · simp only [hT, ↓reduceIte] at hs; exact not_le.mpr hs.1 (bot_le : (0 : ℝ≥0) ≤ a)
        rw [hset]; exact @MeasurableSet.empty _ mProd
  have h2 : @Measurable (ℝ≥0 × Ω) ℝ mProd _
      (fun q : ℝ≥0 × Ω ↦ if q.1 ≤ T then Z (φ q).1 (φ q).2 else 0) :=
    @Measurable.ite (ℝ≥0 × Ω) ℝ _ _ mProd _ _ _
      ((@measurable_fst ℝ≥0 Ω _ (𝒢 T)) measurableSet_Iic)
      (hZ.measurable.comp hφ) (@measurable_const ℝ (ℝ≥0 × Ω) _ mProd 0)
  have h_eq : (fun q : ℝ≥0 × Ω ↦ if q.1 ≤ T then Z (φ q).1 (φ q).2 else 0) =
      fun q : ℝ≥0 × Ω ↦ if q.1 ≤ T then Z q.1 q.2 else 0 := by
    ext q; by_cases hq : q.1 ≤ T <;> simp [φ, hq]
  rwa [← h_eq]

private lemma cond_map_comp_prod_eq_bind {Ω E E' F' : Type*}
    [MeasurableSpace E] [MeasurableSpace E'] [MeasurableSpace F']
    {mG : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmG : mG ≤ mΩ) {L : Ω → E} {Z : Ω → E'} {κ : Ω → Measure E} {Φ : E × E' → F'}
    (hL : AEMeasurable L P) (hZ : Measurable[mG] Z) (hΦ : Measurable Φ)
    (hκm : ∀ s : Set E, MeasurableSet s → Measurable[mG] fun ω ↦ κ ω s)
    (hκ_prod_m : ∀ s : Set (E × E'), MeasurableSet s →
      Measurable[mG] fun ω ↦ ((κ ω).map (fun x ↦ (x, Z ω))) s)
    (hcond : ∀ F : Set Ω, MeasurableSet[mG] F → P F ≠ 0 → (P[|F]).map L = (P[|F]).bind κ)
    {F : Set Ω} (hF : MeasurableSet[mG] F) (hFP : P F ≠ 0) :
    (P[|F]).map (fun ω ↦ Φ (L ω, Z ω)) =
      (P[|F]).bind (fun ω ↦ (κ ω).map (fun x ↦ Φ (x, Z ω))) := by
  let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
  have hZ_amb : Measurable Z := hZ.mono hmG le_rfl
  have hLZ_c : AEMeasurable (fun ω ↦ (L ω, Z ω)) (P[|F]) :=
    (hL.mono_ac cond_absolutelyContinuous).prodMk hZ_amb.aemeasurable
  have hκ_prod_meas : Measurable (fun ω ↦ (κ ω).map (fun x ↦ (x, Z ω))) :=
    (@Measure.measurable_of_measurable_coe (E × E') Ω _ mG
      (fun ω ↦ (κ ω).map (fun x ↦ (x, Z ω))) hκ_prod_m).mono hmG le_rfl
  have hprod : (P[|F]).map (fun ω ↦ (L ω, Z ω)) =
      (P[|F]).bind (fun ω ↦ (κ ω).map (fun x ↦ (x, Z ω))) := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.map_apply_of_aemeasurable hLZ_c (hA.prod hB),
      Measure.bind_apply (hA.prod hB) hκ_prod_meas.aemeasurable]
    have hker : ∀ ω, ((κ ω).map (fun x ↦ (x, Z ω))) (A ×ˢ B) =
        Set.indicator (Z ⁻¹' B) (fun ω' ↦ κ ω' A) ω := fun ω ↦ by
      have hm_mk : Measurable (fun x : E ↦ (x, Z ω)) := measurable_id.prodMk measurable_const
      rw [Measure.map_apply hm_mk (hA.prod hB)]
      by_cases hBω : Z ω ∈ B
      · have hmem : ω ∈ Z ⁻¹' B := hBω
        rw [show (fun x ↦ (x, Z ω)) ⁻¹' (A ×ˢ B) = A by ext x; simp [hBω],
          Set.indicator_of_mem hmem]
      · have hnot : ω ∉ Z ⁻¹' B := hBω
        rw [show (fun x ↦ (x, Z ω)) ⁻¹' (A ×ˢ B) = ∅ by ext x; simp [hBω], measure_empty,
          Set.indicator_of_notMem hnot]
    simp_rw [show (fun ω ↦ (L ω, Z ω)) ⁻¹' (A ×ˢ B) = L ⁻¹' A ∩ Z ⁻¹' B from rfl, hker]
    unfold ProbabilityTheory.cond
    rw [smul_apply, Measure.restrict_apply' (hmG F hF), smul_eq_mul, lintegral_smul_measure,
      lintegral_indicator (hZ_amb hB), Measure.restrict_restrict (hZ_amb hB), smul_eq_mul]
    congr 1
    let F' : Set Ω := F ∩ Z ⁻¹' B
    have hF' : MeasurableSet[mG] F' := hF.inter (hZ hB)
    rw [show (L ⁻¹' A ∩ Z ⁻¹' B) ∩ F =
      F' ∩ L ⁻¹' A by ext ω; simp only [F', Set.mem_inter_iff]; tauto,
      Set.inter_comm (Z ⁻¹' B) F]
    by_cases hF'0 : P F' = 0
    · rw [le_antisymm ((measure_mono Set.inter_subset_left).trans hF'0.le) bot_le,
        Measure.restrict_eq_zero.mpr hF'0, lintegral_zero_measure]
    · have hcF' := congrArg (fun μ : Measure E ↦ μ A) (hcond F' hF' hF'0)
      have hκ_amb : Measurable κ :=
        (@Measure.measurable_of_measurable_coe E Ω _ mG κ hκm).mono hmG le_rfl
      rw [Measure.map_apply_of_aemeasurable (hL.mono_ac cond_absolutelyContinuous) hA,
        Measure.bind_apply hA hκ_amb.aemeasurable] at hcF'
      unfold ProbabilityTheory.cond at hcF'
      rw [smul_apply, Measure.restrict_apply' (hmG F' hF'), smul_eq_mul, lintegral_smul_measure,
        smul_eq_mul, Set.inter_comm (L ⁻¹' A) F'] at hcF'
      have hmul := congrArg (fun x : ENNReal ↦ P F' * x) hcF'
      rw [← mul_assoc, ENNReal.mul_inv_cancel hF'0 (measure_ne_top P F'), one_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel hF'0 (measure_ne_top P F'), one_mul] at hmul
      exact hmul
  change Measure.map (Φ ∘ fun ω ↦ (L ω, Z ω)) P[|F] = _
  rw [(AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hLZ_c).symm, hprod,
    Measure.map_bind hκ_prod_meas.aemeasurable hΦ.aemeasurable]
  congr 1; funext ω
  exact Measure.map_map hΦ (measurable_id.prodMk measurable_const)

private lemma map_cond_vec_limitForcing_eq_bind_multivariateGaussian
    {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hInd : Indep
      (⨆ s, Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s)
      (⨆ s, Filtration.natural B
        (fun t ↦ ((hB.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s) P)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_nat : ℝ≥0 → Ω → ℝ}
    (hX_nat : IsVolterraSolution
      (Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable))
      P
      (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable))
      α T X₀ σ X_nat)
    {τ : κ → ℝ≥0} (hτ : ∀ a, τ a ≤ T) {F : Set Ω}
    (hF : MeasurableSet[Filtration.natural W
      (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) T] F)
    (hFP : P F ≠ 0) :
    (P[|F]).map (fun ω ↦ WithLp.toLp 2 fun a : κ ↦
        limitForcing hB (kappa2True α) α σ σ' X_nat (τ a) ω) =
      (P[|F]).bind (fun ω ↦ multivariateGaussian 0
        (Matrix.of fun a b ↦
          kappa2TrueSq α * ∫ s in (0 : ℝ)..(min (τ a : ℝ) (τ b : ℝ)),
            ((τ a : ℝ) - s) ^ α * ((τ b : ℝ) - s) ^ α *
              (σ' (X_nat s.toNNReal ω) * σ (X_nat s.toNNReal ω)) ^ 2)) := by
  classical
  let hW_sm : ∀ t, StronglyMeasurable (W t) :=
    fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable
  let hB_sm : ∀ t, StronglyMeasurable (B t) :=
    fun t ↦ ((hB.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable
  let ℱ_W := Filtration.natural W hW_sm
  let ℱ_B := Filtration.natural B hB_sm
  let hW_nat := hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hW_sm
  let hB_nat := hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hB_sm
  have hFW_le : ℱ_W ≤ 𝒢 := filtration_natural_le hW hW_sm
  let 𝒥 := ℱ_B.join₂ ℱ_W
  have hJ_le_G : 𝒥 ≤ 𝒢 := Filtration.join₂_le (filtration_natural_le hB hB_sm) hFW_le
  have hFW_le_J : ℱ_W ≤ 𝒥 := Filtration.le_join₂_right ℱ_B ℱ_W
  let ℋ : Filtration ℝ≥0 mΩ :=
    ⟨fun t ↦ ℱ_B t ⊔ (⨆ s, ℱ_W s), fun _ _ hst ↦ sup_le_sup_right (ℱ_B.mono hst) _,
      fun t ↦ sup_le (ℱ_B.le t) (iSup_le ℱ_W.le)⟩
  have hJ_le_H : 𝒥 ≤ ℋ := fun t ↦ sup_le_sup_left (le_iSup (fun s ↦ ℱ_W s) t) (ℱ_B t)
  have hFW_le_H0 : ℱ_W T ≤ ℋ 0 := le_trans (le_iSup (fun s ↦ ℱ_W s) T) le_sup_right
  have hB_join := hB_nat.enlarge_join₂_left hInd.symm
  have hB_enl : IsFilteredPreBrownianReal ℋ B P :=
    hB_nat.enlarge_sup_left (iSup_le ℱ_W.le) hInd.symm
  let K : κ → ℝ≥0 → Ω → ℝ := fun a s ω ↦
    volterraKernel α (τ a : ℝ) (s : ℝ) * (σ' (X_nat s ω) * σ (X_nat s ω))
  let H : κ → ℝ≥0 → Ω → ℝ := fun a s ω ↦ kappa2True α * K a s ω
  have hK_bi_W : ∀ a, TauCeti.BrownianIntegrable ℱ_W P (K a) := fun a ↦
    brownianIntegrable_limitForcing_integrand hW_nat hcW hα_lo hα_hi hσ hσ' hX_nat (hτ a)
  have hH_bi_W : ∀ a, TauCeti.BrownianIntegrable ℱ_W P (H a) := fun a ↦
    ⟨(hK_bi_W a).isStronglyPredictable.const_mul (kappa2True α),
      fun t ↦ ((hK_bi_W a).memLp t).const_mul (kappa2True α)⟩
  have hH_bi_J := fun a ↦ brownianIntegrable_mono hFW_le_J (hH_bi_W a)
  have hH_bi_enl := fun a ↦ brownianIntegrable_mono hJ_le_H (hH_bi_J a)
  have hH_ae_eq : ∀ a : κ, hB_enl.localItoIntegral (H a) T =ᵐ[P]
      fun ω ↦ limitForcing hB (kappa2True α) α σ σ' X_nat (τ a) ω := fun a ↦ by
    have h1 := (hB_enl.localItoIntegral_eq_itoIntegral_indist hcB (hH_bi_enl a)).ae_eq_eval T
    have h2 : hB_enl.itoIntegral (H a) T =ᵐ[P] hB_enl.itoIntegral (H a) (τ a) := by
      have hind := (hB_enl.itoIntegral_indicator_Iic_indist hcB (hH_bi_enl a) (τ a)).ae_eq_eval T
      have hfun : (fun s ω ↦ if s ≤ τ a then H a s ω else 0) = H a := by
        ext s ω; by_cases hs : s ≤ τ a
        · simp [hs]
        · have hle : ¬ ((s : ℝ) < (τ a : ℝ)) :=
            not_lt.mpr (NNReal.coe_le_coe.mpr (lt_of_not_ge hs).le)
          simp only [H, K, volterraKernel_def, hs, hle, ↓reduceIte, zero_mul, mul_zero]
      rwa [hfun, min_eq_right (hτ a)] at hind
    have h3 := (hB_join.itoIntegral_mono_filtration_indist hB_enl hJ_le_H hcB
      (hH_bi_J a)).ae_eq_eval (τ a)
    have h4 := (hB_join.itoIntegral_mono_filtration_indist hB hJ_le_G hcB
      (hH_bi_J a)).ae_eq_eval (τ a)
    have h5 := (hB.itoIntegral_const_mul_indist hcB
      (brownianIntegrable_mono hFW_le (hK_bi_W a)) (kappa2True α)).ae_eq_eval (τ a)
    filter_upwards [h1, h2, h3, h4, h5] with ω e1 e2 e3 e4 e5
    rw [limitForcing_def]; exact e1.trans (e2.trans (e3.trans (e4.symm.trans e5)))
  let S_nn : Ω → Matrix κ κ ℝ := fun ω ↦ Matrix.of fun a b ↦ itoCovariation (H a) (H b) T ω
  have hS_nn_m : Measurable[ℱ_W T] S_nn := by
    refine @Measurable.of_eval _ _ _ (ℱ_W T) _ _ fun a ↦
      @Measurable.of_eval _ _ _ (ℱ_W T) _ _ fun b ↦ ?_
    let Ha_t : ℝ≥0 × Ω → ℝ := fun q ↦ if q.1 ≤ T then H a q.1 q.2 else 0
    let Hb_t : ℝ≥0 × Ω → ℝ := fun q ↦ if q.1 ≤ T then H b q.1 q.2 else 0
    have hint_m : StronglyMeasurable[ℱ_W T] fun ω ↦
        ∫ s in Set.Ioc 0 T, Ha_t (s, ω) * Hb_t (s, ω) ∂TauCeti.nnvolume :=
      @StronglyMeasurable.integral_prod_left ℝ≥0 Ω ℝ _ (ℱ_W T)
        (TauCeti.nnvolume.restrict (Set.Ioc 0 T)) _ _ _ _
        ((measurable_trunc_prod_lp T (hH_bi_W a).isStronglyPredictable).mul
          (measurable_trunc_prod_lp T (hH_bi_W b).isStronglyPredictable)).stronglyMeasurable
    have heq : (fun ω ↦ S_nn ω a b) =
        fun ω ↦ ∫ s in Set.Ioc 0 T, Ha_t (s, ω) * Hb_t (s, ω) ∂TauCeti.nnvolume := by
      ext ω; simp only [S_nn, Matrix.of_apply, itoCovariation_def]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [Ha_t, Hb_t, hs.2]
    rw [heq]; exact hint_m.measurable
  let goodSet : Set Ω :=
    {ω | ∀ q : κ → ℚ, 0 ≤ ∑ a : κ, ∑ b : κ, (q a : ℝ) * S_nn ω a b * (q b : ℝ)}
  have hgood_m : MeasurableSet[ℱ_W T] goodSet := by
    rw [show goodSet = ⋂ q : κ → ℚ,
        {ω | 0 ≤ ∑ a : κ, ∑ b : κ, (q a : ℝ) * S_nn ω a b * (q b : ℝ)} by ext ω; simp [goodSet]]
    refine @MeasurableSet.iInter Ω (κ → ℚ) (ℱ_W T) _ _ fun q ↦
      (measurable_finset_sum_lp Finset.univ fun a _ ↦
        measurable_finset_sum_lp Finset.univ fun b _ ↦
          ((@measurable_const ℝ Ω _ (ℱ_W T) (q a : ℝ)).mul
            (((measurable_pi_apply b).comp (measurable_pi_apply a)).comp hS_nn_m)).mul
            (@measurable_const ℝ Ω _ (ℱ_W T) (q b : ℝ))) measurableSet_Ici
  let S : Ω → Matrix κ κ ℝ := fun ω ↦ if ω ∈ goodSet then S_nn ω else 0
  have hS_m : Measurable[ℱ_W T] S :=
    @Measurable.ite Ω (Matrix κ κ ℝ) _ _ (ℱ_W T) _ _ _ hgood_m hS_nn_m
      (@measurable_const (Matrix κ κ ℝ) Ω _ (ℱ_W T) 0)
  have hS_psd : ∀ ω, (S ω).PosSemidef := fun ω ↦ by
    by_cases hω : ω ∈ goodSet
    · simp only [S, hω, ↓reduceIte]; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun u ↦ ?_⟩
      · ext a b; simp only [Matrix.conjTranspose_apply, star_trivial, S_nn, Matrix.of_apply,
          itoCovariation_def]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_comm _ _
      · let f : (κ → ℝ) → ℝ := fun v ↦ star v ⬝ᵥ (S_nn ω).mulVec v
        have hf_eq : ∀ v : κ → ℝ, f v = ∑ a : κ, ∑ b : κ, v a * S_nn ω a b * v b := fun v ↦ by
          simp only [f, dotProduct, Matrix.mulVec_apply, star_trivial, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            change v a * (S_nn ω a b * v b) = _; ring
        have hf_cont : Continuous f := by
          rw [show f = fun v ↦ ∑ a : κ, ∑ b : κ, v a * S_nn ω a b * v b from funext hf_eq]
          exact continuous_finset_sum_lp _ fun a _ ↦ continuous_finset_sum_lp _ fun b _ ↦
            ((continuous_apply a).mul continuous_const).mul (continuous_apply b)
        have hdense : DenseRange (Pi.map fun (_ : κ) (q : ℚ) ↦ (q : ℝ)) :=
          DenseRange.piMap fun _ ↦ (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ))
        have hsub : Set.range (Pi.map fun (_ : κ) (q : ℚ) ↦ (q : ℝ)) ⊆ {v : κ → ℝ | 0 ≤ f v} := by
          rintro _ ⟨q, rfl⟩; change 0 ≤ f (fun a ↦ (q a : ℝ)); rw [hf_eq]; exact hω q
        have huniv : (Set.univ : Set (κ → ℝ)) ⊆ {v : κ → ℝ | 0 ≤ f v} := by
          rw [← hdense.closure_eq]
          exact (isClosed_le continuous_const hf_cont).closure_subset_iff.mpr hsub
        exact huniv (Set.mem_univ u)
    · simp only [S, hω, ↓reduceIte]; exact Matrix.PosSemidef.zero
  have hH_ae_sq : ∀ᵐ ω ∂P, ∀ a : κ, Integrable (fun s ↦ H a s ω ^ 2) (timeMeasure T) :=
    ae_all_iff.mpr fun a ↦ by
      have hlp := (hH_bi_W a).memLp T; rw [← timeMeasure_eq_comap_restrict_lp T] at hlp
      exact hlp.integrable_sq.prod_left_ae
  have hS_ae_nn : S =ᵐ[P] S_nn := by
    filter_upwards [hH_ae_sq] with ω hω
    have hmem : ω ∈ goodSet := fun q ↦ by
      have hint_ab : ∀ a b : κ, Integrable (fun s ↦ (q a : ℝ) * H a s ω * ((q b : ℝ) * H b s ω))
          (timeMeasure T) := fun a b ↦ by
        have hsm : ∀ c : κ, AEStronglyMeasurable (fun s ↦ H c s ω) (timeMeasure T) := fun c ↦
          (((hH_bi_W c).isStronglyPredictable.mono ℱ_W.predictable_le_prod).comp_measurable
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        refine (((((hω a).add (hω b)).div_const 2).const_mul |(q a : ℝ) * (q b : ℝ)|).mono'
          ((hsm a |>.const_mul _).mul (hsm b |>.const_mul _)) (.of_forall fun s ↦ ?_))
        rw [Real.norm_eq_abs, show |(q a : ℝ) * H a s ω * ((q b : ℝ) * H b s ω)| =
          |(q a : ℝ) * (q b : ℝ)| * |H a s ω * H b s ω| by rw [← abs_mul]; congr 1; ring]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|H a s ω| - |H b s ω|), sq_abs (H a s ω), sq_abs (H b s ω),
          abs_mul (H a s ω) (H b s ω)]
      have hquad : ∑ a : κ, ∑ b : κ, (q a : ℝ) * S_nn ω a b * (q b : ℝ) =
          ∫ s, (∑ a : κ, (q a : ℝ) * H a s ω) ^ 2 ∂(timeMeasure T) := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        rw [integral_finset_sum_lp _ fun a _ ↦ integrable_finset_sum_lp _ fun b _ ↦ hint_ab a b]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finset_sum_lp _ fun b _ ↦ hint_ab a b]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [show (fun s ↦ (q a : ℝ) * H a s ω * ((q b : ℝ) * H b s ω)) =
          fun s ↦ ((q a : ℝ) * (q b : ℝ)) * (H a s ω * H b s ω) by ext s; ring,
          integral_const_mul]
        simp only [S_nn, Matrix.of_apply, itoCovariation_def, timeMeasure_eq_nnvolume_restrict_lp]
        ring
      rw [hquad]; exact integral_nonneg fun _ ↦ sq_nonneg _
    simp [S, hmem]
  have hmap_loc := map_cond_vec_localItoIntegral_eq_bind_multivariateGaussian
    hB_enl hcB (fun a ↦ (hH_bi_enl a).locallyBrownianIntegrable) T hFW_le_H0 hS_m hS_psd
    (fun a b ↦ by filter_upwards [hS_ae_nn] with ω hω; rw [hω]; rfl) hF hFP
  have hvec_ae : (fun ω ↦ WithLp.toLp 2 fun a : κ ↦ hB_enl.localItoIntegral (H a) T ω) =ᵐ[P[|F]]
      fun ω ↦ WithLp.toLp 2 fun a : κ ↦ limitForcing hB (kappa2True α) α σ σ' X_nat (τ a) ω :=
    cond_absolutelyContinuous.ae_eq <| by
      filter_upwards [ae_all_iff.mpr hH_ae_eq] with ω hω; congr 1; ext a; exact hω a
  let rawCov : Ω → Matrix κ κ ℝ := fun ω ↦ Matrix.of fun a b ↦
    kappa2TrueSq α * ∫ s in (0 : ℝ)..(min (τ a : ℝ) (τ b : ℝ)),
      ((τ a : ℝ) - s) ^ α * ((τ b : ℝ) - s) ^ α *
        (σ' (X_nat s.toNNReal ω) * σ (X_nat s.toNNReal ω)) ^ 2
  have hS_nn_eq_raw : S_nn = rawCov := by
    ext ω a b
    simp only [S_nn, rawCov, Matrix.of_apply, itoCovariation_def,
      setIntegral_Ioc_nnvolume_eq_intervalIntegral_cc]
    have hkappa_sq : kappa2True α ^ 2 = kappa2TrueSq α := by
      rw [kappa2True_def, Real.sq_sqrt (kappa2TrueSq_nonneg hα_lo)]
    rw [show (fun s : ℝ ↦ H a s.toNNReal ω * H b s.toNNReal ω) =
      fun s : ℝ ↦ kappa2TrueSq α * (K a s.toNNReal ω * K b s.toNNReal ω) by
        ext s; simp only [H]; rw [← hkappa_sq]; ring,
      intervalIntegral.integral_const_mul]
    congr 1
    let m := min (τ a : ℝ) (τ b : ℝ)
    have hmT : m ≤ (T : ℝ) := le_trans (min_le_left _ _) (NNReal.coe_le_coe.mpr (hτ a))
    rw [intervalIntegral.integral_of_le T.coe_nonneg,
      intervalIntegral.integral_of_le (le_min (τ a).coe_nonneg (τ b).coe_nonneg)]
    have hsplit : ∫ s in Set.Ioc 0 (T : ℝ), K a s.toNNReal ω * K b s.toNNReal ω =
        ∫ s in Set.Ioc 0 m, K a s.toNNReal ω * K b s.toNNReal ω := by
      rw [← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hmT),
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      by_cases hsm : s ≤ m
      · have hm_mem : s ∈ Set.Ioc 0 m := ⟨hs.1, hsm⟩
        exact (Set.indicator_of_mem hm_mem (fun s ↦ K a s.toNNReal ω * K b s.toNNReal ω)).symm
      · have hnot : s ∉ Set.Ioc 0 m := fun h ↦ hsm h.2
        have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
        rw [Set.indicator_of_notMem hnot]
        rcases min_le_iff.mp (lt_of_not_ge hsm).le with h1 | h2
        · have h1' : ¬ ((s.toNNReal : ℝ) < (τ a : ℝ)) := by rw [hs_coe]; exact not_lt.mpr h1
          simp only [K, volterraKernel_def, h1', ↓reduceIte, zero_mul]
        · have h2' : ¬ ((s.toNNReal : ℝ) < (τ b : ℝ)) := by rw [hs_coe]; exact not_lt.mpr h2
          simp only [K, volterraKernel_def, h2', ↓reduceIte, zero_mul, mul_zero]
    rw [hsplit]
    refine setIntegral_congr_ae₀ measurableSet_Ioc.nullMeasurableSet ?_
    have hnem : ∀ᵐ s ∂volume, s ≠ m := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using measure_singleton m
    filter_upwards [hnem] with s hsm hs_mem
    have hs_lt : s < m := lt_of_le_of_ne hs_mem.2 hsm
    have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs_mem.1.le
    simp only [K, volterraKernel_def, hs_coe, lt_of_lt_of_le hs_lt (min_le_left _ _),
      lt_of_lt_of_le hs_lt (min_le_right _ _), ↓reduceIte]
    ring
  rw [← Measure.map_congr hvec_ae, hmap_loc]
  refine Measure.bind_congr_right (cond_absolutelyContinuous.ae_eq ?_)
  filter_upwards [hS_ae_nn] with ω hω; rw [hω, hS_nn_eq_raw]

private lemma gridStepIntegral_ae_eq_nat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (T : ℝ≥0) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x) (hσ'_m : Measurable σ')
    {X X_nat : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable 𝒢 X)
    (hX_nat_pred : IsStronglyPredictable
      (Filtration.natural W (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable))
      X_nat)
    (hX_ae : ∀ s ≤ T, X s =ᵐ[P] X_nat s) (m j : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    let hW_sm : ∀ s, StronglyMeasurable (W s) :=
      fun s ↦ ((hW.adapted s).mono (𝒢.le s) le_rfl).stronglyMeasurable
    let hW_nat := hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hW_sm
    Measurable[Filtration.natural W hW_sm T] (gridStepIntegral hW_nat m j α σ' X_nat t) ∧
      gridStepIntegral hW m j α σ' X t =ᵐ[P] gridStepIntegral hW_nat m j α σ' X_nat t := by
  intro hW_sm hW_nat
  let ℱ_W := Filtration.natural W hW_sm
  have hle : ℱ_W ≤ 𝒢 := filtration_natural_le hW hW_sm
  let ind_s : ℝ → ℝ :=
    Set.indicator (Set.Ioc ((j : ℝ) / m) (min (t : ℝ) (((j + 1 : ℕ) : ℝ) / m)))
      (fun s ↦ volterraKernel α (t : ℝ) s)
  have hind_m : Measurable ind_s :=
    (measurable_volterraKernel α (t : ℝ)).indicator measurableSet_Ioc
  have hind_zero : ∀ s : ℝ, (t : ℝ) ≤ s → ind_s s = 0 := fun s hs ↦ by
    dsimp only [ind_s]
    by_cases hm : s ∈ Set.Ioc ((j : ℝ) / m) (min (t : ℝ) (((j + 1 : ℕ) : ℝ) / m))
    · rw [Set.indicator_of_mem hm]; simp [volterraKernel_def, hs.not_gt]
    · exact Set.indicator_of_notMem hm _
  have hind_int : IntervalIntegrable (fun s ↦ ind_s s ^ 2) volume 0 (t : ℝ) := by
    refine (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg).mono_fun'
      (hind_m.pow_const 2).aestronglyMeasurable (.of_forall fun s ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [ind_s]
    by_cases hm : s ∈ Set.Ioc ((j : ℝ) / m) (min (t : ℝ) (((j + 1 : ℕ) : ℝ) / m))
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm, zero_pow two_ne_zero]; exact sq_nonneg _
  have hderiv_bd : ∀ x, |σ' x| ≤ (L : ℝ) := fun x ↦ abs_deriv_le_of_lipschitz hσ (hσ' x)
  have hσ'_nat_pred : IsStronglyPredictable ℱ_W (fun s ω ↦ σ' (X_nat s ω)) :=
    (hσ'_m.comp hX_nat_pred.measurable).stronglyMeasurable
  have hσ'_pred : IsStronglyPredictable 𝒢 (fun s ω ↦ σ' (X s ω)) :=
    (hσ'_m.comp hX_pred.measurable).stronglyMeasurable
  have hbi_nat : TauCeti.BrownianIntegrable ℱ_W P (fun s ω ↦ ind_s (s : ℝ) * σ' (X_nat s ω)) :=
    brownianIntegrable_kernel_mul_const hind_m hind_zero hσ'_nat_pred le_rfl
      (fun s _ ↦ MemLp.of_bound
        ((hσ'_nat_pred.stronglyAdapted s).mono (ℱ_W.le s)).aestronglyMeasurable (L : ℝ)
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hderiv_bd _))
      (M := (L : ℝ))
      (fun s _ ↦ by
        have h1 : eLpNorm (fun ω ↦ σ' (X_nat s ω)) (2 * 1 : ℕ) P ≤ ENNReal.ofReal (L : ℝ) :=
          calc eLpNorm (fun ω ↦ σ' (X_nat s ω)) (2 * 1 : ℕ) P
              ≤ eLpNorm (fun _ : Ω ↦ (L : ℝ)) (2 * 1 : ℕ) P :=
                eLpNorm_mono_real
                  ((hσ'_nat_pred.stronglyAdapted s).mono (ℱ_W.le s)).aestronglyMeasurable
                  fun ω ↦ by rw [Real.norm_eq_abs]; exact hderiv_bd _
            _ = ENNReal.ofReal (L : ℝ) := by
                rw [eLpNorm_const (L : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero P)]
                simp [Real.eNorm_eq_ofReal L.coe_nonneg]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans
          (by rw [ENNReal.toReal_ofReal L.coe_nonneg]))
      hind_int
  have hfun_eq : ∀ Z : ℝ≥0 → Ω → ℝ,
      (fun (s : ℝ≥0) (ω' : Ω) ↦
        Set.indicator (Set.Ioc ((j : ℝ) / m) (min (t : ℝ) (((j + 1 : ℕ) : ℝ) / m)))
          (fun _ ↦ volterraKernel α (t : ℝ) (s : ℝ) * σ' (Z s ω')) (s : ℝ)) =
      fun (s : ℝ≥0) (ω' : Ω) ↦ ind_s (s : ℝ) * σ' (Z s ω') := fun Z ↦ by
    ext s ω'; dsimp only [ind_s]
    by_cases hm : (s : ℝ) ∈ Set.Ioc ((j : ℝ) / m) (min (t : ℝ) (((j + 1 : ℕ) : ℝ) / m))
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul]
  constructor
  · have heq : gridStepIntegral hW_nat m j α σ' X_nat t =
        hW_nat.itoIntegral (fun s ω' ↦ ind_s (s : ℝ) * σ' (X_nat s ω')) t := by
      ext ω; rw [gridStepIntegral_def, hfun_eq X_nat]
    rw [heq]
    exact ((hW_nat.isStronglyPredictable_itoIntegral hcW hbi_nat).stronglyAdapted t).measurable.mono
      (ℱ_W.mono ht) le_rfl
  · have hmono := (hW_nat.itoIntegral_mono_filtration_indist hW hle hcW hbi_nat).ae_eq_eval t
    have hpred_X : IsStronglyPredictable 𝒢 (fun s ω' ↦ ind_s (s : ℝ) * σ' (X s ω')) :=
      ((hind_m.comp (NNReal.continuous_coe.measurable.comp
        (Filtration.measurable_fst_predictable 𝒢))).mul hσ'_pred.measurable).stronglyMeasurable
    have hcongr := (hW.itoIntegral_congr_indist hcW (brownianIntegrable_mono hle hbi_nat)
      hpred_X fun S ↦ by
        change ∀ᵐ q ∂((timeMeasure S).prod P),
          ind_s (q.1 : ℝ) * σ' (X_nat q.1 q.2) = ind_s (q.1 : ℝ) * σ' (X q.1 q.2)
        rw [Measure.ae_prod_iff_ae_ae]
        · rw [timeMeasure_eq_nnvolume_restrict_lp]
          refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s _ ↦ ?_)
          by_cases hsT : s ≤ T
          · filter_upwards [hX_ae s hsT] with ω hω; rw [hω]
          · refine .of_forall fun ω ↦ ?_
            rw [hind_zero (s : ℝ) (NNReal.coe_le_coe.mpr (le_trans ht (lt_of_not_ge hsT).le)),
              zero_mul, zero_mul]
        · exact measurableSet_eq_fun
            (hbi_nat.isStronglyPredictable.mono ℱ_W.predictable_le_prod).measurable
            (hpred_X.mono 𝒢.predictable_le_prod).measurable).ae_eq_eval t
    filter_upwards [hmono, hcongr] with ω h1 h2
    simp only [gridStepIntegral_def, hfun_eq]; exact h2.symm.trans h1

lemma tendstoStably_vec_discrete_fixed_m
    {Ω ι : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hInd : Indep
      (⨆ s, Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s)
      (⨆ s, Filtration.natural B
        (fun t ↦ ((hB.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s) P)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {A_mod F_mod : ℕ → ℝ≥0 → Ω → ℝ}
    {F_inf : ℝ≥0 → Ω → ℝ} {Y_nm : ℕ → ℝ≥0 → Ω → ℝ} {Y_inf_m : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution 𝒢 P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable 𝒢 (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    (hF_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, F_mod n s =ᵐ[P] fun ω ↦
      tildeA1 hW α σ' X (A_mod n) s ω + tildeC hW n α σ' (X_n n) X s ω)
    (hF_inf_ae : ∀ s ≤ T, F_inf s =ᵐ[P] limitForcing hB (kappa2True α) α σ σ' X s)
    {m : ℕ} (hm : 0 < m)
    (hY_nm_eq : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T,
      let K : ℕ := Nat.floor ((m : ℝ) * (T : ℝ))
      Y_nm n t =ᵐ[P] fun ω ↦
        discreteVolterraEval K (fun j : Fin (K + 1) ↦ F_mod n ((j.1 : ℝ≥0) / m) ω)
          (fun i j : Fin (K + 1) ↦ gridStepIntegral hW m j.1 α σ' X ((i.1 : ℝ≥0) / m) ω)
          (F_mod n t ω) (fun j : Fin (K + 1) ↦ gridStepIntegral hW m j.1 α σ' X t ω))
    (hY_inf_m_eq : ∀ t ≤ T,
      let K : ℕ := Nat.floor ((m : ℝ) * (T : ℝ))
      Y_inf_m t =ᵐ[P] fun ω ↦
        discreteVolterraEval K (fun j : Fin (K + 1) ↦ F_inf ((j.1 : ℝ≥0) / m) ω)
          (fun i j : Fin (K + 1) ↦ gridStepIntegral hW m j.1 α σ' X ((i.1 : ℝ≥0) / m) ω)
          (F_inf t ω) (fun j : Fin (K + 1) ↦ gridStepIntegral hW m j.1 α σ' X t ω))
    (hY_inf_m_meas : ∀ t ≤ T, AEMeasurable (Y_inf_m t) P)
    {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T) :
    TendstoStably (fun n ω ↦ WithLp.toLp 2 fun i : ι ↦ Y_nm (n + 1) (ts i) ω) atTop
      (fun ω ↦ WithLp.toLp 2 fun i : ι ↦ Y_inf_m (ts i) ω)
      (Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) T) P := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let hW_sm : ∀ t, StronglyMeasurable (W t) :=
    fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable
  let ℱ_W := Filtration.natural W hW_sm
  let hW_nat := hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hW_sm
  have hFW_le : ℱ_W ≤ 𝒢 := filtration_natural_le hW hW_sm
  let K : ℕ := Nat.floor ((m : ℝ) * (T : ℝ))
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let g : Fin (K + 1) → ℝ≥0 := fun j ↦ (j.1 : ℝ≥0) / m
  have hg_le : ∀ j : Fin (K + 1), g j ≤ T := fun j ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      div_le_iff₀ hm_r, mul_comm (T : ℝ)]
    exact (by exact_mod_cast Nat.lt_succ_iff.mp j.2 : (j.1 : ℝ) ≤ K).trans
      (Nat.floor_le (mul_nonneg hm_r.le T.coe_nonneg))
  let τ : Fin (K + 1) ⊕ ι → ℝ≥0 := Sum.elim g ts
  have hτ : ∀ a, τ a ≤ T := fun a ↦ by cases a with | inl j => exact hg_le j | inr i => exact hts i
  obtain ⟨X_nat, hX_nat, hX_ae, hprop1⟩ := tendstoStablyKernel_vec_tildeA1_add_tildeC
    hW hcW hα_lo hα_hi T X₀ hσ hσ' hβ0 hβ1 hσ'_hol hX_n hX hA_pred hA_ae hτ
  have hσ'_m : Measurable σ' := (continuous_of_holder hβ0 hσ'_hol).measurable
  let E' := (Fin (K + 1) → Fin (K + 1) → ℝ) × (ι → Fin (K + 1) → ℝ)
  let Z_nat : Ω → E' := fun ω ↦
    (fun i j ↦ gridStepIntegral hW_nat m j.1 α σ' X_nat (g i) ω,
     fun r j ↦ gridStepIntegral hW_nat m j.1 α σ' X_nat (ts r) ω)
  have hgrid := fun {u : ℝ≥0} (hu : u ≤ T) (j : Fin (K + 1)) ↦
    gridStepIntegral_ae_eq_nat hW hcW hα_lo T hσ hσ' hσ'_m
      hX.stronglyPredictable hX_nat.stronglyPredictable hX_ae m j.1 hu
  have hZ_nat_m : Measurable[ℱ_W T] Z_nat :=
    @Measurable.prodMk Ω (ℱ_W T) _ _ _ _ _ _
      (@Measurable.of_eval _ _ _ (ℱ_W T) _ _ fun i ↦
        @Measurable.of_eval _ _ _ (ℱ_W T) _ _ fun j ↦ (hgrid (hg_le i) j).1)
      (@Measurable.of_eval _ _ _ (ℱ_W T) _ _ fun r ↦
        @Measurable.of_eval _ _ _ (ℱ_W T) _ _ fun j ↦ (hgrid (hts r) j).1)
  have hZ_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun _ : ℕ ↦ P.real {ω | ε ≤ dist (Z_nat ω) (Z_nat ω)}) atTop (𝓝 0) :=
    fun ε hε ↦ by
      rw [show {ω : Ω | ε ≤ dist (Z_nat ω) (Z_nat ω)} = ∅ by ext ω; simp [hε.not_ge],
        measureReal_empty]
      exact tendsto_const_nhds
  let Φ : EuclideanSpace ℝ (Fin (K + 1) ⊕ ι) × E' → EuclideanSpace ℝ ι := fun p ↦
    WithLp.toLp 2 fun r : ι ↦ discreteVolterraEval K
      (fun j ↦ p.1.ofLp (Sum.inl j)) p.2.1 (p.1.ofLp (Sum.inr r)) (p.2.2 r)
  have hΦ_cont : Continuous Φ := by
    refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun r ↦ ?_)
    have hcomp : Continuous (fun p : EuclideanSpace ℝ (Fin (K + 1) ⊕ ι) × E' ↦
        ((fun j ↦ p.1.ofLp (Sum.inl j)), p.2.1, p.1.ofLp (Sum.inr r), p.2.2 r)) :=
      (continuous_pi fun j ↦ (continuous_apply (Sum.inl j)).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).prodMk
      (continuous_snd.fst.prodMk
        (((continuous_apply (Sum.inr r)).comp
          ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).prodMk
          ((continuous_apply r).comp continuous_snd.snd)))
    exact (continuous_discreteVolterraEval K).comp hcomp
  have hprop1_shift := hprop1.comp_tendsto (tendsto_add_atTop_nat 1)
  have hZ_amb : AEMeasurable Z_nat P := (hZ_nat_m.mono (ℱ_W.le T) le_rfl).aemeasurable
  have hprod_st := hprop1_shift.prodMk_of_tendstoInMeasure (fun _ ↦ hZ_amb) hZ_nat_m hZ_prob
  have hcomp_st := hprop1_shift.continuous_comp_prodMk_of_tendstoInMeasure hΦ_cont
    (fun _ ↦ hZ_amb) hZ_nat_m hZ_prob
  have hG_all : ∀ᵐ ω ∂P, ∀ i j : Fin (K + 1),
      gridStepIntegral hW m j.1 α σ' X (g i) ω =
        gridStepIntegral hW_nat m j.1 α σ' X_nat (g i) ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hgrid (hg_le i) j).2
  have hT_all : ∀ᵐ ω ∂P, ∀ r : ι, ∀ j : Fin (K + 1),
      gridStepIntegral hW m j.1 α σ' X (ts r) ω =
        gridStepIntegral hW_nat m j.1 α σ' X_nat (ts r) ω :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun j ↦ (hgrid (hts r) j).2
  have hkern_st := hcomp_st.congr
    (Y := fun n ω ↦ WithLp.toLp 2 fun i : ι ↦ Y_nm (n + 1) (ts i) ω) fun n ↦ by
    filter_upwards [ae_all_iff.mpr fun a ↦ hF_ae (Nat.succ_pos n) (τ a) (hτ a),
      ae_all_iff.mpr fun r ↦ hY_nm_eq (Nat.succ_pos n) (ts r) (hts r),
      hG_all, hT_all] with ω hFω hYω hGω hTω
    ext r; simp only [Φ, Z_nat]; rw [hYω r]
    congr 1
    · ext j; exact (hFω (Sum.inl j)).symm
    · ext i j; exact (hGω i j).symm
    · exact (hFω (Sum.inr r)).symm
    · ext j; exact (hTω r j).symm
  refine hkern_st.tendstoStably_of_cond_map_eq_bind
    ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun r ↦ hY_inf_m_meas (ts r) (hts r))) fun F hF hFP ↦ ?_
  let L_vec : Ω → EuclideanSpace ℝ (Fin (K + 1) ⊕ ι) :=
    fun ω ↦ WithLp.toLp 2 fun a ↦ limitForcing hB (kappa2True α) α σ σ' X_nat (τ a) ω
  have hL_vec_m : AEMeasurable L_vec P :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin (K + 1) ⊕ ι ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun a ↦
        measurable_const.mul (measurable_itoIntegral_always hB _ (τ a)))).aemeasurable
  have hlim_congr : ∀ a : Fin (K + 1) ⊕ ι,
      limitForcing hB (kappa2True α) α σ σ' X (τ a) =ᵐ[P]
        limitForcing hB (kappa2True α) α σ σ' X_nat (τ a) := fun a ↦ by
    have hbi_nat := brownianIntegrable_mono hFW_le
      (brownianIntegrable_limitForcing_integrand hW_nat hcW hα_lo hα_hi hσ hσ' hX_nat (hτ a))
    have hbi_X := brownianIntegrable_limitForcing_integrand hW hcW hα_lo hα_hi hσ hσ' hX (hτ a)
    filter_upwards [(hB.itoIntegral_congr_indist hcB hbi_X hbi_nat.isStronglyPredictable fun S ↦ by
      change ∀ᵐ q ∂((timeMeasure S).prod P),
        volterraKernel α (τ a : ℝ) (q.1 : ℝ) * (σ' (X q.1 q.2) * σ (X q.1 q.2)) =
        volterraKernel α (τ a : ℝ) (q.1 : ℝ) * (σ' (X_nat q.1 q.2) * σ (X_nat q.1 q.2))
      rw [Measure.ae_prod_iff_ae_ae]
      · rw [timeMeasure_eq_nnvolume_restrict_lp]
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s _ ↦ ?_)
        by_cases hsT : s ≤ T
        · filter_upwards [hX_ae s hsT] with ω hω; rw [hω]
        · refine .of_forall fun ω ↦ ?_
          have hts : (τ a : ℝ) ≤ (s : ℝ) :=
            NNReal.coe_le_coe.mpr (le_trans (hτ a) (lt_of_not_ge hsT).le)
          simp [volterraKernel_def, hts.not_gt]
      · exact measurableSet_eq_fun
          (hbi_X.isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable
          (hbi_nat.isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable).ae_eq_eval
      (τ a)] with ω hω
    simp only [limitForcing_def, hω]
  have hY_inf_congr : (fun ω ↦ WithLp.toLp 2 fun r : ι ↦ Y_inf_m (ts r) ω) =ᵐ[P[|F]]
      fun ω ↦ Φ (L_vec ω, Z_nat ω) :=
    cond_absolutelyContinuous.ae_eq <| by
      filter_upwards [ae_all_iff.mpr fun a ↦ (hF_inf_ae (τ a) (hτ a)).trans (hlim_congr a),
        ae_all_iff.mpr fun r ↦ hY_inf_m_eq (ts r) (hts r), hG_all, hT_all] with ω hFω hYω hGω hTω
      ext r; simp only [Φ, L_vec, Z_nat]; rw [hYω r]
      congr 1
      · ext j; exact hFω (Sum.inl j)
      · ext i j; exact hGω i j
      · exact hFω (Sum.inr r)
      · ext j; exact hTω r j
  rw [Measure.map_congr hY_inf_congr]
  obtain ⟨_, _, _, hκm, _⟩ := tendstoStablyKernel_iff_forall_cond.mp hprop1_shift
  obtain ⟨_, _, _, hκ_prod_m, _⟩ := tendstoStablyKernel_iff_forall_cond.mp hprod_st
  exact cond_map_comp_prod_eq_bind (ℱ_W.le T) hL_vec_m hZ_nat_m hΦ_cont.measurable hκm hκ_prod_m
    (fun F' hF' hF'P ↦ map_cond_vec_limitForcing_eq_bind_multivariateGaussian
      hW hcW hB hcB hInd hα_lo hα_hi T X₀ hσ hσ' hX_nat hτ hF' hF'P) hF hFP

end DiscreteFixedM


end Papers.arxiv_2203_02460
