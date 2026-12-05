module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Yang, Xinqiao Liu, Haoyu Wei,
   "Concentration inequalities of MLE and robust MLE", arXiv:2210.09398,
   https://arxiv.org/abs/2210.09398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_09398.OrliczEntropyBounds
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Bounded-Difference Concentration Inequalities via Log-Moment Entropy

Formalizes Sections 2.1 and 3 of Yang, Liu, and Wei (`arXiv:2210.09398`, L133–173, L300–384):
Orlicz norm stability and product exponential integrability, Proposition 1 (`\label{cor:fxcon}`),
Corollary 1 (`\label{lem:maurer2021some}`, `\label{eq:SUBG}`, `\label{eq:SUBG1}`), Lemma 1
(`\label{lem1}`, Maurer–Pontil 2021 Theorems 3–4), Remark 1 (Gaussian/Laplace constants), and
Corollary 4 (`\label{cor:normsgse}`, `\label{eq:CSLC}`, `\label{eq6}`).

## Formalization notes

* In `main.tex` (`arXiv:2210.09398v2`, Lemma 1, L133–135), part (a) is stated under finite
  $\|\cdot\|_{\psi_2}$ norm and part (b) under finite $\|\cdot\|_{\psi_1}$ norm. Part (a) is
  formalized under finite $\psi_2$ norm
  (`measureReal_sub_integral_gt_le_maurer_pontil_subgaussian`),
  part (b) is proved under both finite $\psi_1$ and finite $\psi_2$ norms, and
  `exists_counterexample_literal_lem1_psi1_subgaussian` is an independent observation on
  `TauCeti.Probability.laplaceMeasure 0 1` showing that finite $\psi_1$ norm does not suffice for
  a sub-Gaussian tail (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2210_09398

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology

/-! ### 1. Orlicz Norm API, Monotonicity, and Product Exponential Integrability -/

section OrliczHelpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_of_hasFiniteTheta1Norm {μ : Measure Ω} {Y : Ω → ℝ}
    (hY_m : AEStronglyMeasurable Y μ) (hY : HasFiniteTheta1Norm Y μ) : Integrable Y μ :=
  (((hasFiniteTheta1Norm_iff _ _).mp hY).1 0).mono' hY_m (.of_forall fun _ ↦ by simp)

private lemma integrable_of_hasFiniteTheta2Norm {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_m : AEStronglyMeasurable Y μ) (hY : HasFiniteTheta2Norm Y μ) : Integrable Y μ :=
  ((integrable_const (1 : ℝ)).add (((hasFiniteTheta2Norm_iff _ _).mp hY).1 0)).mono' hY_m
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply, show 2 * (0 + 1) = 2 by rfl]
      nlinarith [sq_abs (Y ω), sq_nonneg (|Y ω| - 1)])

private lemma nonempty_of_prob {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] : Nonempty α := by
  by_contra h; rw [not_nonempty_iff] at h
  simpa [Set.univ_eq_empty_iff.mpr h] using measure_univ (μ := ν)

private lemma measurable_coordReplacementDiff {ι : Type*} [DecidableEq ι] {𝒳 : ι → Type*}
    [∀ i, MeasurableSpace (𝒳 i)] (μ : ∀ i, Measure (𝒳 i)) {f : (∀ i, 𝒳 i) → ℝ}
    (hf : Measurable f) (k : ι) (z : ∀ i, 𝒳 i) : Measurable (coordReplacementDiff μ f k z) := by
  simp_rw [coordReplacementDiff_def]; exact (hf.comp (measurable_update z)).sub measurable_const

private lemma integrable_slice_of_coordDiff {ι : Type*} [DecidableEq ι] {𝒳 : ι → Type*}
    [∀ i, MeasurableSpace (𝒳 i)] (μ : ∀ i, Measure (𝒳 i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, 𝒳 i) → ℝ} (k : ι) (z : ∀ i, 𝒳 i)
    (hdiff : Integrable (coordReplacementDiff μ f k z) (μ k)) :
    Integrable (fun w ↦ f (Function.update z k w)) (μ k) :=
  (hdiff.add (integrable_const (∫ w, f (Function.update z k w) ∂(μ k)))).congr
    (.of_forall fun _ ↦ by simp [coordReplacementDiff_apply])

private lemma rpow_natCast_one_div {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hm : m ≠ 0) :
    (C ^ m) ^ ((1 : ℝ) / (m : ℝ)) = C := by
  rw [← Real.rpow_natCast C, ← Real.rpow_mul hC, mul_one_div_cancel (Nat.cast_ne_zero.mpr hm),
    Real.rpow_one]

private lemma orlicz_eq_of_term_eq {T₁ T₂ : ℕ → ℝ} {P₁ P₂ : Prop} (hterm : ∀ k, T₁ k = T₂ k)
    (hiff : P₁ ↔ P₂) : ((P₁ ∧ BddAbove (Set.range T₁)) ↔ (P₂ ∧ BddAbove (Set.range T₂))) ∧
      sSup (Set.range T₁) = sSup (Set.range T₂) := by
  rw [show Set.range T₁ = Set.range T₂ from by ext r; simp [hterm]]
  exact ⟨and_congr hiff Iff.rfl, rfl⟩

private lemma hasFiniteTheta1Norm_of_term_le {μ : Measure Ω} {X : Ω → ℝ} {C : ℝ}
    (hint : ∀ k : ℕ, Integrable (fun ω ↦ |X ω| ^ (k + 1)) μ)
    (hterm : ∀ k : ℕ, theta1Term X μ k ≤ C) : HasFiniteTheta1Norm X μ ∧ orliczTheta1Norm X μ ≤ C :=
  ⟨(hasFiniteTheta1Norm_iff X μ).mpr ⟨hint, ⟨C, fun _ ⟨k, hk⟩ ↦ hk ▸ hterm k⟩⟩,
    orliczTheta1Norm_def X μ ▸ csSup_le (Set.range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸ hterm k⟩

private lemma hasFiniteTheta2Norm_of_term_le {μ : Measure Ω} {X : Ω → ℝ} {C : ℝ}
    (hint : ∀ k : ℕ, Integrable (fun ω ↦ X ω ^ (2 * (k + 1))) μ)
    (hterm : ∀ k : ℕ, theta2Term X μ k ≤ C) : HasFiniteTheta2Norm X μ ∧ orliczTheta2Norm X μ ≤ C :=
  ⟨(hasFiniteTheta2Norm_iff X μ).mpr ⟨hint, ⟨C, fun _ ⟨k, hk⟩ ↦ hk ▸ hterm k⟩⟩,
    orliczTheta2Norm_def X μ ▸ csSup_le (Set.range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸ hterm k⟩

/-- Almost-everywhere equality preserves finiteness and value of `orliczTheta1Norm`. -/
theorem hasFiniteTheta1Norm_congr_ae {μ : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[μ] Y) :
    (HasFiniteTheta1Norm X μ ↔ HasFiniteTheta1Norm Y μ) ∧
      orliczTheta1Norm X μ = orliczTheta1Norm Y μ := by
  simp only [hasFiniteTheta1Norm_iff, orliczTheta1Norm_def]
  exact orlicz_eq_of_term_eq (fun k ↦ by
    simp only [theta1Term_def]
    exact congrArg (fun a ↦ (a / _) ^ _) (integral_congr_ae (hXY.mono fun _ h ↦ by simp [h])))
    (forall_congr' fun _ ↦ integrable_congr (hXY.mono fun _ h ↦ by simp [h]))

/-- Almost-everywhere equality preserves finiteness and value of `orliczTheta2Norm`. -/
theorem hasFiniteTheta2Norm_congr_ae {μ : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[μ] Y) :
    (HasFiniteTheta2Norm X μ ↔ HasFiniteTheta2Norm Y μ) ∧
      orliczTheta2Norm X μ = orliczTheta2Norm Y μ := by
  simp only [hasFiniteTheta2Norm_iff, orliczTheta2Norm_def]
  exact orlicz_eq_of_term_eq (fun k ↦ by
    simp only [theta2Term_def]
    exact congrArg (fun a ↦ (a / _) ^ _) (integral_congr_ae (hXY.mono fun _ h ↦ by simp [h])))
    (forall_congr' fun _ ↦ integrable_congr (hXY.mono fun _ h ↦ by simp [h]))

/-- Negation preserves finiteness of the $\theta_1$-Orlicz norm. -/
theorem hasFiniteTheta1Norm_neg {μ : Measure Ω} {X : Ω → ℝ} (hX : HasFiniteTheta1Norm X μ) :
    HasFiniteTheta1Norm (-X) μ := (hasFiniteTheta1Norm_congr_ae (.of_forall fun _ ↦ by
      simp)).1.mp (hasFiniteTheta1Norm_const_mul hX (-1))

/-- Negation preserves finiteness of the $\theta_2$-Orlicz norm. -/
theorem hasFiniteTheta2Norm_neg {μ : Measure Ω} {X : Ω → ℝ} (hX : HasFiniteTheta2Norm X μ) :
    HasFiniteTheta2Norm (-X) μ := (hasFiniteTheta2Norm_congr_ae (.of_forall fun _ ↦ by
      simp)).1.mp (hasFiniteTheta2Norm_const_mul hX (-1))

/-- Pointwise a.e. absolute domination preserves finiteness and bounds `orliczTheta1Norm`. -/
theorem hasFiniteTheta1Norm_of_abs_le {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X μ) (hY : HasFiniteTheta1Norm Y μ)
    (hle : ∀ᵐ ω ∂μ, |X ω| ≤ |Y ω|) :
    HasFiniteTheta1Norm X μ ∧ orliczTheta1Norm X μ ≤ orliczTheta1Norm Y μ := by
  rw [hasFiniteTheta1Norm_iff] at hY
  have hint k : Integrable (fun ω ↦ |X ω| ^ (k + 1)) μ := (hY.1 k).mono'
    ((continuous_abs.pow (k + 1)).comp_aestronglyMeasurable hX_meas)
    (hle.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) h _)
  refine hasFiniteTheta1Norm_of_term_le hint fun k ↦ (le_trans ?_ (le_csSup hY.2 ⟨k, rfl⟩))
  rw [theta1Term_def, theta1Term_def]; exact Real.rpow_le_rpow
    (div_nonneg (integral_nonneg fun _ ↦ by positivity) (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right (integral_mono_ae (hint k) (hY.1 k)
      (hle.mono fun _ h ↦ pow_le_pow_left₀ (abs_nonneg _) h _)) (Nat.cast_nonneg _)) (by positivity)

/-- Pointwise a.e. absolute domination preserves finiteness and bounds `orliczTheta2Norm`. -/
theorem hasFiniteTheta2Norm_of_abs_le {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X μ) (hY : HasFiniteTheta2Norm Y μ)
    (hle : ∀ᵐ ω ∂μ, |X ω| ≤ |Y ω|) :
    HasFiniteTheta2Norm X μ ∧ orliczTheta2Norm X μ ≤ orliczTheta2Norm Y μ := by
  rw [hasFiniteTheta2Norm_iff] at hY
  have hle_p k : ∀ᵐ ω ∂μ, X ω ^ (2 * (k + 1)) ≤ Y ω ^ (2 * (k + 1)) := hle.mono fun _ h ↦
    ((even_two_mul (k + 1)).pow_abs _).symm.trans_le
      ((pow_le_pow_left₀ (abs_nonneg _) h _).trans_eq ((even_two_mul (k + 1)).pow_abs _))
  have hint k : Integrable (fun ω ↦ X ω ^ (2 * (k + 1))) μ := (hY.1 k).mono'
    ((continuous_pow (2 * (k + 1))).comp_aestronglyMeasurable hX_meas) ((hle_p k).mono fun _ h ↦ by
      rwa [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (even_two_mul _) _)])
  refine hasFiniteTheta2Norm_of_term_le hint fun k ↦ (le_trans ?_ (le_csSup hY.2 ⟨k, rfl⟩))
  rw [theta2Term_def, theta2Term_def]; exact Real.rpow_le_rpow
    (div_nonneg (integral_nonneg fun _ ↦ Even.pow_nonneg (even_two_mul _) _) (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right (integral_mono_ae (hint k) (hY.1 k)
      (hle_p k)) (Nat.cast_nonneg _)) (by positivity)

private lemma integrable_exp_mul_sub_const {P : Measure Ω} {f : Ω → ℝ} {s c : ℝ}
    (h : Integrable (fun z ↦ Real.exp (s * f z)) P) :
    Integrable (fun z ↦ Real.exp (s * (f z - c))) P := (h.const_mul (Real.exp (-s * c))).congr
  (.of_forall fun _ ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)

private lemma integrable_exp_mul_of_open_interval {μ : Measure Ω} {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_m : Measurable f)
    (hExp : ∀ s : ℝ, M * |s| < 1 → Integrable (fun z ↦ Real.exp (s * f z)) μ) :
    Integrable f μ ∧ ∀ s : ℝ, M * |s| < 1 → Integrable (fun z ↦ f z * Real.exp (s * f z)) μ := by
  have hmul s (hs : M * |s| < 1) : Integrable (fun z ↦ f z * Real.exp (s * f z)) μ := by
    set ε : ℝ := (1 - M * |s|) / (2 * (M + 1)); have hε : 0 < ε := by positivity
    have hs_pm δ (hδ : |δ| ≤ ε) : M * |s + δ| < 1 :=
      (mul_le_mul_of_nonneg_left ((abs_add_le s δ).trans (add_le_add le_rfl hδ)) hM).trans_lt (by
        have : 2 * (M + 1) * ε = 1 - M * |s| := by dsimp [ε]; field_simp
        rw [mul_add]; nlinarith)
    refine (((hExp (s + ε) (hs_pm ε (abs_of_pos hε).le)).add (hExp (s - ε) (sub_eq_add_neg s ε ▸
      hs_pm (-ε) (by rw [abs_neg, abs_of_pos hε])))).const_mul ε⁻¹).mono'
      (hf_m.mul (hf_m.const_mul s).exp).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have habs : ε * |f z| ≤ Real.exp (ε * f z) + Real.exp (-ε * f z) := by
      rcases le_total (f z) 0 with hz | hz <;> [rw [abs_of_nonpos hz]; rw [abs_of_nonneg hz]] <;>
        linarith [Real.add_one_le_exp (ε * f z), Real.add_one_le_exp (-ε * f z),
          Real.exp_pos (ε * f z), Real.exp_pos (-ε * f z)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left (habs.trans_eq
      (mul_inv_cancel_left₀ hε.ne' _).symm) hε) (Real.exp_pos _).le).trans_eq (by
        rw [Pi.add_apply, mul_assoc, add_mul, ← Real.exp_add, ← Real.exp_add]; congr 3 <;> ring)
  exact ⟨by simpa using hmul 0 (by simp), hmul⟩

private lemma integrable_exp_abs_of_lt_top {μ : Measure Ω} {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g μ) (hlt : ∫⁻ ω, ENNReal.ofReal (Real.exp |g ω|) ∂μ < ⊤) :
    Integrable (fun ω ↦ Real.exp |g ω|) μ :=
  (lintegral_ofReal_ne_top_iff_integrable ((Real.continuous_exp.comp
    continuous_abs).comp_aestronglyMeasurable hg) (.of_forall fun _ ↦ (Real.exp_pos _).le)).mp
    hlt.ne

private lemma integrable_exp_abs_of_hasFiniteTheta2Norm {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_m : AEStronglyMeasurable Y μ) (hY : HasFiniteTheta2Norm Y μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) (s : ℝ) : Integrable (fun ω ↦ Real.exp |s * Y ω|) μ ∧
      ∫ ω, Real.exp |s * Y ω| ∂μ ≤ 2 * Real.exp (s ^ 2 * orliczTheta2Norm Y μ ^ 2) := by
  have hp := integral_exp_mul_le_exp_sq_theta2Norm hY_m hY hmean s
  have hn := integral_exp_mul_le_exp_sq_theta2Norm hY_m hY hmean (-s)
  have hpt ω : Real.exp |s * Y ω| ≤ Real.exp (s * Y ω) + Real.exp ((-s) * Y ω) := by
    rcases le_total (s * Y ω) 0 with h | h <;> [rw [abs_of_nonpos h, neg_mul]; rw [abs_of_nonneg h]]
      <;> linarith [Real.exp_pos (s * Y ω), Real.exp_pos ((-s) * Y ω)]
  have hint := (hp.1.add hn.1).mono' ((Real.continuous_exp.comp
    continuous_abs).comp_aestronglyMeasurable (hY_m.const_mul s)) (.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs, Function.comp_apply, abs_of_pos (Real.exp_pos _)] using hpt ω)
  rw [neg_sq] at hn; exact ⟨hint, ((integral_mono hint (hp.1.add hn.1) hpt).trans_eq
    (integral_add hp.1 hn.1)).trans (by linarith [hp.2, hn.2])⟩

private lemma integrable_of_integrable_exp_abs {μ : Measure Ω} {F : Ω → ℝ}
    (hF_m : AEStronglyMeasurable F μ) (hExp : Integrable (fun ω ↦ Real.exp |F ω|) μ) :
    Integrable F μ := hExp.mono' hF_m (.of_forall fun ω ↦ by
  rw [Real.norm_eq_abs]; linarith [Real.add_one_le_exp |F ω|])

private lemma integrable_pow_of_integrable_exp_abs {μ : Measure Ω} {F : Ω → ℝ}
    (hF_m : AEStronglyMeasurable F μ) (hExp : Integrable (fun ω ↦ Real.exp |F ω|) μ) (m : ℕ) :
    Integrable (fun ω ↦ F ω ^ m) μ := (hExp.const_mul (m.factorial : ℝ)).mono'
  ((continuous_pow m).comp_aestronglyMeasurable hF_m) (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_pow, mul_comm]; exact (div_le_iff₀
      (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp (Real.pow_div_factorial_le_exp |F ω|
        (abs_nonneg _) m))

private lemma integrable_exp_abs_of_hasFiniteTheta1Norm {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_m : AEStronglyMeasurable Y μ) (hY : HasFiniteTheta1Norm Y μ)
    {u M : ℝ} (hu : |u| * M < 1) (hYM : orliczTheta1Norm Y μ ≤ M) :
    Integrable (fun ω ↦ Real.exp |u * Y ω|) μ ∧ ∫ ω, Real.exp |u * Y ω| ∂μ ≤ (1 - |u| * M)⁻¹ := by
  have hq_nn : 0 ≤ |u| * M := mul_nonneg (abs_nonneg u) ((orliczTheta1Norm_nonneg Y μ).trans hYM)
  let g k ω := |u * Y ω| ^ k / (k.factorial : ℝ)
  have hterm : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal (g k ω) ∂μ ≤ ENNReal.ofReal ((|u| * M) ^ k) := by
    rintro (_ | m); · simp [g]
    have hgeq ω : g (m + 1) ω = |u| ^ (m + 1) / ((m + 1).factorial : ℝ) * |Y ω| ^ (m + 1) := by
      dsimp only [g]; rw [abs_mul, mul_pow]; ring
    simp_rw [hgeq]; rw [← ofReal_integral_eq_lintegral_ofReal
      ((((hasFiniteTheta1Norm_iff _ _).mp hY).1 m).const_mul _) (.of_forall fun _ ↦ by positivity),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ((integral_abs_pow_succ_le_theta1
      hY m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (orliczTheta1Norm_nonneg _ _) hYM _)
        (Nat.cast_nonneg _))) (by positivity)).trans_eq (by
      rw [mul_pow]; field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']))
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp |u * Y ω|) ∂μ ≤ ENNReal.ofReal (1 - |u| * M)⁻¹ := by
    rw [show (fun ω ↦ ENNReal.ofReal (Real.exp |u * Y ω|)) = fun ω ↦ ∑' k, ENNReal.ofReal (g k ω)
      from funext fun ω ↦ by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (Real.summable_pow_div_factorial _)],
      lintegral_tsum (f := fun k ω ↦ ENNReal.ofReal (g k ω)) fun k ↦
        ENNReal.measurable_ofReal.comp_aemeasurable ((by continuity :
          Continuous fun x : ℝ ↦ |u * x| ^ k / _).comp_aestronglyMeasurable hY_m).aemeasurable]
    exact (tsum_le_tsum hterm).trans_eq (by rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ pow_nonneg hq_nn k) (summable_geometric_of_lt_one hq_nn hu),
      tsum_geometric_of_lt_one hq_nn hu])
  have hint :=
    integrable_exp_abs_of_lt_top (hY_m.const_mul u) (hlint.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (sub_nonneg.mpr hu.le))).mp
    ((ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦
      (Real.exp_pos _).le)).trans_le hlint)⟩

private lemma hasFiniteTheta1Norm_integral_prod_le {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (α : Measure A) (β : Measure B) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] {H : A × B → ℝ}
    (hg_m : AEStronglyMeasurable (fun b ↦ ∫ a, H (a, b) ∂α) β) (hH_int : Integrable H (α.prod β))
    (hpow : ∀ k : ℕ, Integrable (fun p ↦ |H p| ^ (k + 1)) (α.prod β)) {C : ℝ} (hC : 0 ≤ C)
    (hmom : ∀ k : ℕ, ∫ p, |H p| ^ (k + 1) ∂(α.prod β) ≤ ((k + 1).factorial : ℝ) * C ^ (k + 1)) :
    HasFiniteTheta1Norm (fun b ↦ ∫ a, H (a, b) ∂α) β ∧
      orliczTheta1Norm (fun b ↦ ∫ a, H (a, b) ∂α) β ≤ C := by
  have hae k : ∀ᵐ b ∂β, |∫ a, H (a, b) ∂α| ^ (k + 1) ≤ ∫ a, |H (a, b)| ^ (k + 1) ∂α :=
    (hH_int.prod_left_ae.and (hpow k).prod_left_ae).mono fun _ ⟨hb1, hb2⟩ ↦
      (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs _).trans ((convexOn_pow
        (k + 1)).map_integral_le (continuous_pow _).continuousOn isClosed_Ici
        (.of_forall fun _ ↦ abs_nonneg _) hb1.abs hb2)
  have hint k : Integrable (fun b ↦ |∫ a, H (a, b) ∂α| ^ (k + 1)) β := (hpow k).integral_prod_right
    |>.mono' ((continuous_abs.pow (k + 1)).comp_aestronglyMeasurable hg_m)
      ((hae k).mono fun _ hb ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  refine hasFiniteTheta1Norm_of_term_le hint fun k ↦ ?_; rw [theta1Term_def]
  exact (Real.rpow_le_rpow (div_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity))
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr
      (((integral_mono_ae (hint k) (hpow k).integral_prod_right (hae k)).trans
        ((integral_prod_symm _ (hpow k)).symm.trans_le (hmom k))).trans_eq (mul_comm _ _)))
    (by positivity)).trans_eq (rpow_natCast_one_div hC (Nat.succ_ne_zero k))

private lemma hasFiniteTheta2Norm_integral_prod_le {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (α : Measure A) (β : Measure B) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] {H : A × B → ℝ}
    (hg_m : AEStronglyMeasurable (fun b ↦ ∫ a, H (a, b) ∂α) β) (hH_int : Integrable H (α.prod β))
    (hpow : ∀ k : ℕ, Integrable (fun p ↦ H p ^ (2 * (k + 1))) (α.prod β)) {C : ℝ} (hC : 0 ≤ C)
    (hmom : ∀ k : ℕ, ∫ p, H p ^ (2 * (k + 1)) ∂(α.prod β) ≤
      (((2 * (k + 1)).factorial : ℝ) / (2 ^ (k + 1) * ((k + 1).factorial : ℝ))) *
        C ^ (2 * (k + 1))) : HasFiniteTheta2Norm (fun b ↦ ∫ a, H (a, b) ∂α) β ∧
      orliczTheta2Norm (fun b ↦ ∫ a, H (a, b) ∂α) β ≤ C := by
  have hae k : ∀ᵐ b ∂β, (∫ a, H (a, b) ∂α) ^ (2 * (k + 1)) ≤ ∫ a, H (a, b) ^ (2 * (k + 1)) ∂α :=
    (hH_int.prod_left_ae.and (hpow k).prod_left_ae).mono fun _ ⟨hb1, hb2⟩ ↦
      (even_two_mul (k + 1)).convexOn_pow.map_integral_le (continuous_pow _).continuousOn
        isClosed_univ (.of_forall fun _ ↦ mem_univ _) hb1 hb2
  have hint k : Integrable (fun b ↦ (∫ a, H (a, b) ∂α) ^ (2 * (k + 1))) β :=
    (hpow k).integral_prod_right.mono' ((continuous_pow _).comp_aestronglyMeasurable hg_m)
      ((hae k).mono fun _ hb ↦ by
        rwa [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (even_two_mul _) _)])
  refine hasFiniteTheta2Norm_of_term_le hint fun k ↦ ?_; rw [theta2Term_eq_factorial]
  have hm_le := (integral_mono_ae (hint k) (hpow k).integral_prod_right (hae k)).trans
    ((integral_prod_symm _ (hpow k)).symm.trans_le (hmom k))
  exact (Real.rpow_le_rpow (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Even.pow_nonneg
    (even_two_mul _) _)) ((mul_le_mul_of_nonneg_left hm_le (by positivity)).trans_eq (by
      field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
        (by positivity : (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) ≠ 0)]))
    (by positivity)).trans_eq (rpow_natCast_one_div hC (by omega))

private lemma integrable_of_exp_abs_mul {μ : Measure Ω} {u : ℝ} (hu : 0 < u) {H : Ω → ℝ}
    (hHm : AEStronglyMeasurable H μ) (hHe : Integrable (fun ω ↦ Real.exp |u * H ω|) μ) :
    Integrable H μ := ((integrable_of_integrable_exp_abs (hHm.const_mul u) hHe).const_mul u⁻¹).congr
  (.of_forall fun p ↦ by dsimp [Pi.mul_apply]; field_simp [hu.ne'])

section
universe u

private lemma integral_prod_const_le {A B : Type u} [MeasurableSpace A] [MeasurableSpace B]
    (α : Measure A) (β : Measure B) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {g : A × B → ℝ} (hg : Integrable g (α.prod β)) {C : ℝ} (hrow : ∀ a, ∫ b, g (a, b) ∂β ≤ C) :
    ∫ p, g p ∂(α.prod β) ≤ C := (integral_prod _ hg).trans_le ((integral_mono hg.integral_prod_left
  (integrable_const C) hrow).trans_eq (by simp [probReal_univ]))

section PiGen
variable {P : ∀ {α : Type u} [MeasurableSpace α], Measure α → (α → ℝ) → Prop} {u₀ K₀ : ℝ}
  (hu₀ : 0 < u₀) (hP_int : ∀ {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {Y : α → ℝ}, AEStronglyMeasurable Y ν → P ν Y → Integrable Y ν)
  (hP_exp0 : ∀ {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {Y : α → ℝ}, AEStronglyMeasurable Y ν → P ν Y → ∫ ω, Y ω ∂ν = 0 →
    Integrable (fun ω ↦ Real.exp |u₀ * Y ω|) ν ∧ ∫ ω, Real.exp |u₀ * Y ω| ∂ν ≤ K₀)
  (hP_jensen : ∀ {A B : Type u} [MeasurableSpace A] [MeasurableSpace B] (α : Measure A)
    (β : Measure B) [IsProbabilityMeasure α] [IsProbabilityMeasure β] {H : A × B → ℝ},
    Measurable H → (∀ a : A, P β (fun b ↦ H (a, b))) →
    Integrable (fun p : A × B ↦ Real.exp |u₀ * H p|) (α.prod β) → P β (fun b ↦ ∫ a, H (a, b) ∂α))
include hu₀ hP_int hP_exp0 hP_jensen

private lemma integrable_exp_abs_pi_step_coord_gen {n : ℕ} {𝒳 : Fin (n + 1) → Type u}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_m : Measurable f)
    (hfin : ∀ z k, P (μ k) (coordReplacementDiff μ f k z))
    (x' : ∀ j : Fin n, 𝒳 (Fin.succAbove 0 j)) (i : Fin n) :
    P (μ (Fin.succAbove 0 i)) (coordReplacementDiff (fun j ↦ μ (Fin.succAbove 0 j))
      (fun y' ↦ ∫ x₀, f ((MeasurableEquiv.piFinSuccAbove 𝒳 0).symm (x₀, y')) ∂(μ 0)) i x') := by
  let e := MeasurableEquiv.piFinSuccAbove 𝒳 0; let i' := Fin.succAbove 0 i
  let F : 𝒳 0 × 𝒳 i' → ℝ := fun p ↦ f (e.symm (p.1, Function.update x' i p.2))
  have hF_m : Measurable F := hf_m.comp (e.symm.measurable.comp
    (measurable_fst.prodMk ((measurable_update x' (a := i)).comp measurable_snd)))
  have := nonempty_of_prob (μ 0); let x₀_d := Classical.arbitrary (𝒳 0)
  let hm k z := (measurable_coordReplacementDiff μ hf_m k z).aestronglyMeasurable (μ := μ k)
  have hcol y : Integrable (fun x₀ ↦ F (x₀, y)) (μ 0) := (integrable_slice_of_coordDiff μ 0
    (e.symm (x₀_d, Function.update x' i y)) (hP_int _ (hm _ _) (hfin _ _))).congr
    (.of_forall fun x₀ ↦ congrArg f (Fin.update_insertNth 0 x₀_d x₀ (Function.update x' i y)))
  let H : 𝒳 0 × 𝒳 i' → ℝ := fun p ↦ coordReplacementDiff μ f i' (e.symm (p.1, x')) p.2
  have hH_eq x₀ y : H (x₀, y) = F (x₀, y) - ∫ w, F (x₀, w) ∂(μ i') := by
    dsimp only [H, F]; rw [coordReplacementDiff_apply]; congr 1
    · exact congrArg f (Fin.insertNth_update 0 x₀ i y x').symm
    · congr 1; ext w; exact congrArg f (Fin.insertNth_update 0 x₀ i w x').symm
  have hH_m : Measurable H := (show H = fun p ↦ F p - ∫ w, F (p.1, w) ∂(μ i') from
    funext fun p ↦ hH_eq p.1 p.2) ▸ hF_m.sub
    (hF_m.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)
  have hH_exp : Integrable (fun p ↦ Real.exp |u₀ * H p|) ((μ 0).prod (μ i')) :=
    integrable_exp_abs_of_lt_top (hH_m.const_mul u₀).aestronglyMeasurable (by
      rw [lintegral_prod (fun p ↦ ENNReal.ofReal (Real.exp |u₀ * H p|))
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          (hH_m.const_mul u₀)).exp).aemeasurable]
      refine ((lintegral_mono (g := fun _ ↦ ENNReal.ofReal K₀) fun x₀ ↦ ?_).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])).trans_lt ENNReal.ofReal_lt_top
      have hx := hP_exp0 _ (hm _ (e.symm (x₀, x'))) (hfin _ _)
        (integral_coordReplacementDiff_eq_zero μ _ _ (integrable_slice_of_coordDiff μ i'
          (e.symm (x₀, x')) (hP_int _ (hm _ _) (hfin _ _))))
      dsimp only [H]; rw [← ofReal_integral_eq_lintegral_ofReal hx.1
        (.of_forall fun _ ↦ (Real.exp_pos _).le)]; exact ENNReal.ofReal_le_ofReal hx.2)
  have hH_int := integrable_of_exp_abs_mul hu₀ hH_m.aestronglyMeasurable hH_exp
  obtain ⟨y₀, hy₀⟩ := hH_int.prod_left_ae.exists
  have hF_int : Integrable F ((μ 0).prod (μ i')) := (((hcol y₀).comp_fst (μ i')).add
    (hH_int.sub (hy₀.comp_fst (μ i')))).congr (.of_forall fun p ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, hH_eq p.1 p.2, hH_eq p.1 y₀]; ring)
  rw [show coordReplacementDiff (fun j ↦ μ (Fin.succAbove 0 j))
      (fun y' ↦ ∫ x₀, f (e.symm (x₀, y')) ∂(μ 0)) i x' = fun y ↦ ∫ x₀, H (x₀, y) ∂(μ 0) from
    funext fun y ↦ by
      rw [coordReplacementDiff_apply, ← integral_integral_swap hF_int,
        ← integral_sub (hcol y) hF_int.integral_prod_left]; simp_rw [← hH_eq]]
  exact hP_jensen (μ 0) (μ i') hH_m (fun x₀ ↦ hfin (e.symm (x₀, x')) i') hH_exp

private lemma integrable_exp_abs_pi_of_gen {u Ku : ℝ}
    (hP_exp_u : ∀ {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
      {Y : α → ℝ}, AEStronglyMeasurable Y ν → P ν Y → ∫ ω, Y ω ∂ν = 0 →
      Integrable (fun ω ↦ Real.exp |u * Y ω|) ν ∧ ∫ ω, Real.exp |u * Y ω| ∂ν ≤ Ku) :
    ∀ {m : ℕ} {𝒴 : Fin m → Type u} [∀ k, MeasurableSpace (𝒴 k)] (ν : ∀ k, Measure (𝒴 k))
      [∀ k, IsProbabilityMeasure (ν k)] {g : (∀ k, 𝒴 k) → ℝ}, Measurable g →
      (∀ z k, P (ν k) (coordReplacementDiff ν g k z)) →
      Integrable (fun z ↦ Real.exp |u * g z|) (Measure.pi ν) := by
  intro m; induction m with
  | zero => intro _ _ _ _ g _ _; exact (integrable_const (Real.exp |u * g (fun k ↦ Fin.elim0 k)|))
      |>.congr (.of_forall fun z ↦ by rw [show z = fun k ↦ Fin.elim0 k from funext fun k ↦ k.elim0])
  | succ m ih =>
    intro 𝒴 _ ν _ g hg_m hg_fin
    let e := MeasurableEquiv.piFinSuccAbove 𝒴 0; let ν' := fun i ↦ ν (Fin.succAbove 0 i)
    let g' : (∀ i : Fin m, 𝒴 (Fin.succAbove 0 i)) → ℝ := fun x' ↦ ∫ x₀, g (e.symm (x₀, x')) ∂(ν 0)
    have ih_g' : Integrable (fun z ↦ Real.exp |u * g' z|) (Measure.pi ν') :=
      ih ν' (hg_m.comp e.symm.measurable).stronglyMeasurable.integral_prod_left'.measurable
        (integrable_exp_abs_pi_step_coord_gen hu₀ hP_int hP_exp0 hP_jensen ν hg_m hg_fin)
    rw [← (measurePreserving_piFinSuccAbove ν 0).symm.integrable_comp_emb
      e.symm.measurableEmbedding]; refine integrable_exp_abs_of_lt_top
      ((hg_m.comp e.symm.measurable).const_mul u).aestronglyMeasurable (by
        rw [lintegral_prod_symm (fun p ↦ ENNReal.ofReal (Real.exp |u * g (e.symm p)|))
          (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            ((hg_m.comp e.symm.measurable).const_mul u)).exp).aemeasurable]
        refine (lintegral_mono (g := fun x' ↦ ENNReal.ofReal Ku *
            ENNReal.ofReal (Real.exp |u * g' x'|)) fun x' ↦ ?_).trans_lt (by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal ih_g' (.of_forall fun _ ↦ (Real.exp_pos _).le)]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        have := nonempty_of_prob (ν 0); let x₀_d := Classical.arbitrary (𝒴 0)
        let z₀ := e.symm (x₀_d, x'); have hcd_m := measurable_coordReplacementDiff ν hg_m 0 z₀
        have h1 := hP_exp_u (ν 0) hcd_m.aestronglyMeasurable (hg_fin z₀ 0)
          (integral_coordReplacementDiff_eq_zero ν 0 z₀ (integrable_slice_of_coordDiff ν 0 z₀
            (hP_int (ν 0) hcd_m.aestronglyMeasurable (hg_fin z₀ 0))))
        refine (lintegral_mono (g := fun x₀ ↦ ENNReal.ofReal (Real.exp |u * g' x'|) *
            ENNReal.ofReal (Real.exp |u * coordReplacementDiff ν g 0 z₀ x₀|)) fun x₀ ↦ ?_).trans (by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
            h1.1 (.of_forall fun _ ↦ (Real.exp_pos _).le), mul_comm]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h1.2) (by positivity))
        dsimp only; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        dsimp only [z₀]; rw [coordReplacementDiff_apply]
        have hupd w : g (Function.update (e.symm (x₀_d, x')) 0 w) = g (e.symm (w, x')) :=
          congrArg g (Fin.update_insertNth 0 x₀_d w x'); simp_rw [hupd]
        exact (show |u * g (e.symm (x₀, x'))| = |u * g' x' + u * (g (e.symm (x₀, x')) - g' x')|
          by congr 1; ring).trans_le (abs_add_le _ _))

end PiGen

private lemma integrable_exp_mul_of_exp_abs {n : ℕ} {𝒳 : Fin n → Type u}
    [∀ k, MeasurableSpace (𝒳 k)] {μ : ∀ k, Measure (𝒳 k)} {f : (∀ k, 𝒳 k) → ℝ}
    (hf : Measurable f) (s : ℝ) (h : Integrable (fun z ↦ Real.exp |s * f z|) (Measure.pi μ)) :
    Integrable (fun z ↦ Real.exp (s * f z)) (Measure.pi μ) := h.mono'
  (hf.const_mul s).exp.aestronglyMeasurable (.of_forall fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (le_abs_self _))

/-- Uniform $\theta_2$ Orlicz bounds on all coordinate replacement differences imply global
exponential integrability on `Measure.pi μ`. -/
theorem integrable_exp_mul_pi_of_theta2 {n : ℕ} {𝒳 : Fin n → Type u} [∀ k, MeasurableSpace (𝒳 k)]
    (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, HasFiniteTheta2Norm (coordReplacementDiff μ f k z) (μ k))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      orliczTheta2Norm (coordReplacementDiff μ f k z) (μ k) ≤ C) (s : ℝ) :
    Integrable (fun z ↦ Real.exp (s * f z)) (Measure.pi μ) := by
  let P : ∀ {α : Type u} [MeasurableSpace α], Measure α → (α → ℝ) → Prop :=
    fun ν Y ↦ HasFiniteTheta2Norm Y ν ∧ orliczTheta2Norm Y ν ≤ C
  let h_exp (v : ℝ) {α : Type u} (_ : MeasurableSpace α) (ν : Measure α)
      (_ : IsProbabilityMeasure ν) {Y : α → ℝ} hm (hP : P ν Y) h0 :=
    have h1 := integrable_exp_abs_of_hasFiniteTheta2Norm hm hP.1 h0 v
    And.intro h1.1 (h1.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (orliczTheta2Norm_nonneg _ _) hP.2 2)
        (sq_nonneg _))) zero_le_two))
  refine integrable_exp_mul_of_exp_abs hf_meas s (integrable_exp_abs_pi_of_gen (P := P) (u₀ := 1)
    (K₀ := 2 * Real.exp (1 ^ 2 * C ^ 2)) zero_lt_one (fun _ _ _ hm hP ↦
      integrable_of_hasFiniteTheta2Norm hm hP.1) (h_exp 1 _) (fun α β _ _ H hHm hrow hHe ↦ by
      have hHe' : Integrable (fun p ↦ Real.exp |H p|) (α.prod β) := by simpa [one_mul] using hHe
      have hm := hHm.aestronglyMeasurable (μ := α.prod β)
      have hpow k := integrable_pow_of_integrable_exp_abs hm hHe' (2 * (k + 1))
      exact hasFiniteTheta2Norm_integral_prod_le α β
        hHm.stronglyMeasurable.integral_prod_left'.measurable.aestronglyMeasurable
        (integrable_of_integrable_exp_abs hm hHe') hpow hC fun k ↦
          integral_prod_const_le α β (hpow k) fun a ↦ (integral_pow_two_mul_succ_le_theta2
            (hrow a).1 k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (orliczTheta2Norm_nonneg _ _) (hrow a).2 _) (by positivity)))
    (h_exp s _) μ hf_meas (fun z k ↦ ⟨hfin z k, hbound z k⟩))

/-- Uniform $\theta_1$ Orlicz bounds on all coordinate replacement differences imply exponential
integrability on `Measure.pi μ` inside the open radius `|s| * M < 1`. -/
theorem integrable_exp_mul_pi_of_theta1 {n : ℕ} {𝒳 : Fin n → Type u} [∀ k, MeasurableSpace (𝒳 k)]
    (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, HasFiniteTheta1Norm (coordReplacementDiff μ f k z) (μ k))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ≤ M)
    {s : ℝ} (hs : |s| * M < 1) : Integrable (fun z ↦ Real.exp (s * f z)) (Measure.pi μ) := by
  let u₀ : ℝ := (2 * (M + 1))⁻¹; have hu₀ : 0 < u₀ := by positivity
  have hu₀_M : |u₀| * M < 1 := by
    rw [abs_of_pos hu₀, inv_mul_eq_div, div_lt_one (by positivity)]; linarith
  let P : ∀ {α : Type u} [MeasurableSpace α], Measure α → (α → ℝ) → Prop :=
    fun ν Y ↦ HasFiniteTheta1Norm Y ν ∧ orliczTheta1Norm Y ν ≤ M
  refine integrable_exp_mul_of_exp_abs hf_meas s (integrable_exp_abs_pi_of_gen (P := P) (u₀ := u₀)
    (K₀ := (1 - |u₀| * M)⁻¹) hu₀ (fun _ _ _ hm hP ↦ integrable_of_hasFiniteTheta1Norm hm hP.1)
    (fun _ _ _ hm hP _ ↦ integrable_exp_abs_of_hasFiniteTheta1Norm hm hP.1 hu₀_M hP.2)
    (fun α β _ _ H hHm hrow hHe ↦ by
      have hpow k : Integrable (fun p ↦ |H p| ^ (k + 1)) (α.prod β) :=
        (((integrable_pow_of_integrable_exp_abs (hHm.const_mul u₀).aestronglyMeasurable
          hHe (k + 1)).abs).const_mul (u₀⁻¹ ^ (k + 1))).congr (.of_forall fun p ↦ by
            dsimp [Pi.mul_apply]; rw [abs_pow, abs_mul, abs_of_pos hu₀, mul_pow, ← mul_assoc,
              ← mul_pow, inv_mul_cancel₀ hu₀.ne', one_pow, one_mul])
      exact hasFiniteTheta1Norm_integral_prod_le α β
        hHm.stronglyMeasurable.integral_prod_left'.measurable.aestronglyMeasurable
        (integrable_of_exp_abs_mul hu₀ hHm.aestronglyMeasurable hHe) hpow hM fun k ↦
          integral_prod_const_le α β (hpow k) fun a ↦ (integral_abs_pow_succ_le_theta1
            (hrow a).1 k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (orliczTheta1Norm_nonneg _ _) (hrow a).2 _) (Nat.cast_nonneg _)))
    (fun _ _ _ hm hP _ ↦ integrable_exp_abs_of_hasFiniteTheta1Norm hm hP.1 hs hP.2)
    μ hf_meas (fun z k ↦ ⟨hfin z k, hbound z k⟩))

end

end OrliczHelpers

/-! ### 2. Sub-Gaussian Unbounded-Difference Concentration (Proposition 1) -/

private lemma sum_sq_nonneg_le {n : ℕ} {𝒳 : Fin n → Type*} [∀ k, MeasurableSpace (𝒳 k)]
    (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {N : (∀ k, 𝒳 k) → Fin n → ℝ} {V : ℝ} (hV : ∀ z, ∑ k : Fin n, N z k ^ 2 ≤ V) : 0 ≤ V :=
  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans
    (hV fun k ↦ Classical.choice (nonempty_of_prob (μ k)))

private lemma measurable_logMomentEntropy_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure B) [SFinite ν] {g : A × B → ℝ} (hg : Measurable g) :
    Measurable fun a ↦ logMomentEntropy (fun b ↦ g (a, b)) ν := by
  have hm := (hg.exp.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  simp_rw [logMomentEntropy_def, tiltedExpectation_def]
  exact (((hg.mul hg.exp).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.div hm).sub
    hm.log

private lemma mgf_sub_integral_le_of_entropy_bound {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_m : Measurable f) {t : ℝ} (ht : 0 < t)
    (hf_int : Integrable f (Measure.pi μ)) {g : ℝ → ℝ} (hg_int : IntervalIntegrable g volume 0 t)
    (hExp : ∀ s ∈ Icc (0 : ℝ) t, Integrable (fun z ↦ Real.exp (s * f z)) (Measure.pi μ))
    (hfExp : ∀ s ∈ Icc (0 : ℝ) t, Integrable (fun z ↦ f z * Real.exp (s * f z)) (Measure.pi μ))
    (hS_nn : ∀ γ ∈ Ioc (0 : ℝ) t, ∀ (z : ∀ k, 𝒳 k) (k : Fin n),
      0 ≤ logMomentEntropy (coordReplacementDiff μ (fun x ↦ γ * f x) k z) (μ k))
    (hS : ∀ γ ∈ Ioc (0 : ℝ) t, ∀ z : ∀ k, 𝒳 k,
      ∑ k, logMomentEntropy (coordReplacementDiff μ (fun x ↦ γ * f x) k z) (μ k) ≤ γ ^ 2 * g γ) :
    mgf (fun z ↦ f z - ∫ w, f w ∂(Measure.pi μ)) (Measure.pi μ) t ≤
      Real.exp (t * ∫ γ in (0 : ℝ)..t, g γ) := by
  set P := Measure.pi μ; let h : ℝ → ℝ := fun γ ↦ logMomentEntropy (fun z ↦ γ * f z) P / γ ^ 2
  have hh_bound γ (hγ : γ ∈ Ioc (0 : ℝ) t) : 0 ≤ h γ ∧ h γ ≤ g γ := by
    have hγ0 : γ ∈ Icc 0 t := ⟨hγ.1.le, hγ.2⟩
    have hγfE : Integrable (fun z ↦ (γ * f z) * Real.exp (γ * f z)) P :=
      ((hfExp γ hγ0).const_mul γ).congr (.of_forall fun _ ↦ by simp [mul_assoc])
    have hS_int : Integrable (fun z ↦ (∑ k : Fin n, logMomentEntropy
        (coordReplacementDiff μ (fun x ↦ γ * f x) k z) (μ k)) * Real.exp (γ * f z)) P :=
      ((hExp γ hγ0).const_mul (γ ^ 2 * g γ)).mono'
        (((Finset.measurable_sum Finset.univ fun k _ ↦ by
          simp_rw [coordReplacementDiff_def]
          have hfc := (hf_m.const_mul γ).comp (measurable_update' (a := k))
          exact measurable_logMomentEntropy_prod (μ k)
            (g := fun p : (∀ i, 𝒳 i) × 𝒳 k ↦
              γ * f (Function.update p.1 k p.2) - ∫ w, γ * f (Function.update p.1 k w) ∂(μ k))
            (hfc.sub ((hfc.stronglyMeasurable.integral_prod_right' (ν := μ k)).measurable.comp
              measurable_fst))).mul (hf_m.const_mul γ).exp).aestronglyMeasurable)
        (.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
            hS_nn γ hγ z k), abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hS γ hγ z) (Real.exp_pos _).le)
    refine ⟨div_nonneg (logMomentEntropy_nonneg (hExp γ hγ0) hγfE) (sq_nonneg γ),
      (div_le_iff₀ (sq_pos_of_pos hγ.1)).mpr
        ((logMomentEntropy_le_tiltedExpectation_sum_coordReplacementDiff μ (hf_m.const_mul γ)
          (hf_int.const_mul γ) (hExp γ hγ0) hγfE).trans ((tiltedExpectation_mono hS_int
            ((hExp γ hγ0).const_mul (g γ * γ ^ 2)) (.of_forall fun z ↦
              (hS γ hγ z).trans_eq (mul_comm _ _))).trans_eq
            (tiltedExpectation_const (hExp γ hγ0) _)))⟩
  have hh_int : IntervalIntegrable h volume 0 t := hg_int.mono_fun'
    ((measurable_logMomentEntropy_prod P (measurable_fst.mul
      (hf_m.comp measurable_snd))).div (measurable_id.pow_const 2)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with γ hγ; rw [Set.uIoc_of_le ht.le]
          at hγ; rw [Real.norm_eq_abs, abs_of_nonneg (hh_bound γ hγ).1]; exact (hh_bound γ hγ).2)
  exact (Real.exp_log (integral_exp_pos (integrable_exp_mul_sub_const
    (hExp t ⟨ht.le, le_rfl⟩)))).symm.trans_le (Real.exp_le_exp.mpr
    ((cgf_sub_integral_eq_mul_integral_logMomentEntropy ht fun s hs ↦
      ⟨hExp s hs, hfExp s hs⟩).trans_le (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on_of_le_Ioo ht.le hh_int hg_int
          fun γ hγ ↦ (hh_bound γ ⟨hγ.1, hγ.2.le⟩).2) ht.le)))

private lemma logMomentEntropy_const_mul_bounds_of_theta2 {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {g : (∀ k, 𝒳 k) → ℝ} (hg_m : Measurable g)
    (hg_fin : ∀ z k, HasFiniteTheta2Norm (coordReplacementDiff μ g k z) (μ k))
    (γ : ℝ) (z : ∀ k, 𝒳 k) (k : Fin n) :
    0 ≤ logMomentEntropy (coordReplacementDiff μ (fun x ↦ γ * g x) k z) (μ k) ∧
      logMomentEntropy (coordReplacementDiff μ (fun x ↦ γ * g x) k z) (μ k) ≤
        4 * γ ^ 2 * orliczTheta2Norm (coordReplacementDiff μ g k z) (μ k) ^ 2 := by
  have hm := (measurable_coordReplacementDiff μ hg_m k z).aestronglyMeasurable (μ := μ k)
  have hmean0 := integral_coordReplacementDiff_eq_zero μ k z
    (integrable_slice_of_coordDiff μ k z (integrable_of_hasFiniteTheta2Norm hm (hg_fin z k)))
  have h1 := integral_exp_mul_le_exp_sq_theta2Norm hm (hg_fin z k) hmean0 γ
  have h2 := integral_exp_mul_le_exp_sq_theta2Norm hm (hg_fin z k) hmean0 (2 * γ)
  have hm_γ : AEStronglyMeasurable (coordReplacementDiff μ (fun x ↦ γ * g x) k z) (μ k) :=
    (funext (coordReplacementDiff_const_mul μ g γ k z)) ▸ hm.const_mul γ
  refine ⟨logMomentEntropy_nonneg (h1.1.congr (.of_forall fun _ ↦ by
    dsimp only; rw [coordReplacementDiff_const_mul])) (((integrable_const (1 : ℝ)).add h2.1).mono'
      (hm_γ.mul (Real.continuous_exp.comp_aestronglyMeasurable hm_γ)) (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), coordReplacementDiff_const_mul,
          Pi.add_apply]; set u := γ * coordReplacementDiff μ g k z y
        rw [show (2 * γ) * coordReplacementDiff μ g k z y = u + u by dsimp [u]; ring]
        have hle : |u| ≤ Real.exp u + Real.exp (-u) := abs_le.mpr
          ⟨by linarith [Real.add_one_le_exp (-u), Real.exp_pos u],
           by linarith [Real.add_one_le_exp u, Real.exp_pos (-u)]⟩
        exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos u).le).trans_eq (by
          rw [add_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]))),
    (funext (coordReplacementDiff_const_mul μ g γ k z)) ▸
      logMomentEntropy_const_mul_le_four_mul_sq_theta2Norm hm (hg_fin z k) hmean0 γ⟩

/-- Sub-Gaussian MGF bound under uniform $\theta_2$ bounds (`arXiv:2210.09398` Prop. 1,
`\label{cor:fxcon}`). -/
theorem isSubGaussianMGF_sub_integral_of_theta2 {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, HasFiniteTheta2Norm (coordReplacementDiff μ f k z) (μ k))
    {V : ℝ} (hV : ∀ z : ∀ k, 𝒳 k,
      ∑ k : Fin n, orliczTheta2Norm (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V) :
    IsSubGaussianMGF (fun z ↦ f z - ∫ w, f w ∂(Measure.pi μ)) (8 * V) (Measure.pi μ) := by
  set P := Measure.pi μ; have hV_nn := sum_sq_nonneg_le μ hV
  have hExp_all s : Integrable (fun z ↦ Real.exp (s * f z)) P := integrable_exp_mul_pi_of_theta2
    μ hf_meas hfin (Real.sqrt_nonneg V) (fun z k ↦ Real.le_sqrt_of_sq_le ((Finset.single_le_sum
      (f := fun j ↦ orliczTheta2Norm (coordReplacementDiff μ f j z) (μ j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (hV z))) s
  have hf_all := integrable_exp_mul_of_open_interval (M := 0) le_rfl hf_meas (fun s _ ↦ hExp_all s)
  have hpos_mgf {g : (∀ k, 𝒳 k) → ℝ} (hg_m : Measurable g)
      (hg_fin : ∀ z k, HasFiniteTheta2Norm (coordReplacementDiff μ g k z) (μ k))
      (hg_V : ∀ z, ∑ k : Fin n, orliczTheta2Norm (coordReplacementDiff μ g k z) (μ k) ^ 2 ≤ V)
      (hg_Exp : ∀ s : ℝ, Integrable (fun z ↦ Real.exp (s * g z)) P) {s : ℝ} (hs : 0 < s) :
      mgf (fun z ↦ g z - ∫ w, g w ∂P) P s ≤ Real.exp (8 * V * s ^ 2 / 2) := by
    have hg_all := integrable_exp_mul_of_open_interval (M := 0) le_rfl hg_m fun u _ ↦ hg_Exp u
    refine (mgf_sub_integral_le_of_entropy_bound μ hg_m hs hg_all.1 (g := fun _ ↦ 4 * V)
      intervalIntegrable_const (fun u _ ↦ hg_Exp u) (fun u _ ↦ hg_all.2 u (by simp))
      (fun γ _ z k ↦ (logMomentEntropy_const_mul_bounds_of_theta2 μ hg_m hg_fin γ z k).1)
      fun γ _ z ↦ ((Finset.sum_le_sum fun k _ ↦ (logMomentEntropy_const_mul_bounds_of_theta2
        μ hg_m hg_fin γ z k).2).trans_eq (Finset.mul_sum _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_left (hg_V z) (by positivity)).trans_eq (by ring))).trans_eq
      (by rw [show ∫ _ in (0 : ℝ)..s, (4 * V : ℝ) = s * (4 * V) by simp; ring]; congr 1; ring)
  rw [isSubGaussianMGF_iff]
  refine ⟨by positivity, by simp [integral_sub hf_all.1 (integrable_const _), probReal_univ],
    ⟨fun s ↦ integrable_exp_mul_sub_const (hExp_all s), fun s ↦ ?_⟩⟩
  rw [Real.coe_toNNReal _ (by positivity)]; rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hcd_neg z k : coordReplacementDiff μ (-f) k z = -coordReplacementDiff μ f k z :=
      funext (coordReplacementDiff_neg μ f k z)
    have hneg := hpos_mgf hf_meas.neg
      (fun z k ↦ by rw [hcd_neg]; exact hasFiniteTheta2Norm_neg (hfin z k))
      (fun z ↦ by simpa only [hcd_neg, orliczTheta2Norm_neg] using hV z)
      (fun u ↦ (hExp_all (-u)).congr (.of_forall fun z ↦ by simp)) (neg_pos.mpr hs)
    rwa [show mgf (fun z ↦ (-f) z - ∫ w, (-f) w ∂P) P (-s) = mgf (fun z ↦ f z - ∫ w, f w ∂P) P s
      from by simp only [mgf, Pi.neg_apply, integral_neg]; congr 1; ext z; congr 1; ring,
      neg_sq] at hneg
  · simp [mgf, probReal_univ]
  · exact hpos_mgf hf_meas hfin hV hExp_all hs

/-- One-sided sub-Gaussian tail bound from Prop. 1 (`arXiv:2210.09398`, `\label{cor:fxcon}`). -/
theorem measureReal_sub_integral_gt_le_of_theta2 {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, HasFiniteTheta2Norm (coordReplacementDiff μ f k z) (μ k))
    {V : ℝ} (hV : ∀ z : ∀ k, 𝒳 k,
      ∑ k : Fin n, orliczTheta2Norm (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {z | t < f z - ∫ w, f w ∂(Measure.pi μ)} ≤
      Real.exp (-t ^ 2 / (16 * V)) := by
  have := sum_sq_nonneg_le μ hV
  refine (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
    (((isSubGaussianMGF_sub_integral_of_theta2 μ hf_meas hfin hV).2.2.measure_ge_le ht).trans_eq
      (by rw [Real.coe_toNNReal _ (by positivity)]; congr 1; ring))

/-- Two-sided sub-Gaussian tail bound from Prop. 1 (`arXiv:2210.09398`, `\label{cor:fxcon}`). -/
theorem measureReal_abs_sub_integral_gt_le_of_theta2 {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, HasFiniteTheta2Norm (coordReplacementDiff μ f k z) (μ k))
    {V : ℝ} (hV : ∀ z : ∀ k, 𝒳 k,
      ∑ k : Fin n, orliczTheta2Norm (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {z | t < |f z - ∫ w, f w ∂(Measure.pi μ)|} ≤
      2 * Real.exp (-t ^ 2 / (16 * V)) := by
  have := sum_sq_nonneg_le μ hV; have hsubG := (isSubGaussianMGF_sub_integral_of_theta2
    μ hf_meas hfin hV).2.2
  refine (measureReal_mono (fun _ hz ↦ (lt_abs.mp (Set.mem_ofPred.mp hz)).imp
    le_of_lt le_of_lt)).trans ((measureReal_union_le _ _).trans ((add_le_add
      (hsubG.measure_ge_le ht) (hsubG.neg.measure_ge_le ht)).trans_eq
        (by rw [Real.coe_toNNReal _ (by positivity)]; ring_nf)))

/-! ### 3. Sub-Gamma Unbounded-Difference Concentration (Corollary 1) -/

private lemma logMomentEntropy_const_mul_le_of_theta1 {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_m : Measurable f)
    (hfin : ∀ z k, HasFiniteTheta1Norm (coordReplacementDiff μ f k z) (μ k)) {γ : ℝ} (hγ : 0 < γ)
    (z : ∀ k, 𝒳 k) (k : Fin n)
    (hlt : γ * orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) < 1) :
    0 ≤ logMomentEntropy (coordReplacementDiff μ (fun x ↦ γ * f x) k z) (μ k) ∧
      logMomentEntropy (coordReplacementDiff μ (fun x ↦ γ * f x) k z) (μ k) ≤
        (γ * orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k)) ^ 2 /
          (1 - γ * orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k)) ^ 2 := by
  have hm := (measurable_coordReplacementDiff μ hf_m k z).aestronglyMeasurable (μ := μ k)
  have hmean0 := integral_coordReplacementDiff_eq_zero μ k z
    (integrable_slice_of_coordDiff μ k z (integrable_of_hasFiniteTheta1Norm hm (hfin z k)))
  have hnorm : orliczTheta1Norm (fun y ↦ γ * coordReplacementDiff μ f k z y) (μ k) =
      γ * orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) := by
    rw [orliczTheta1Norm_const_mul, abs_of_pos hγ]
  have hlt1 : |1| * orliczTheta1Norm (fun y ↦ γ * coordReplacementDiff μ f k z y) (μ k) < 1 := by
    rwa [abs_one, one_mul, hnorm]
  have hfinγ := hasFiniteTheta1Norm_const_mul (hfin z k) γ
  simp_rw [funext (coordReplacementDiff_const_mul μ f γ k z)]
  exact ⟨logMomentEntropy_nonneg ((integrable_sq_mul_exp_of_theta1Norm_lt_one (hm.const_mul γ) hfinγ
      hlt1).1.congr (.of_forall fun _ ↦ by simp)) ((integrable_mul_exp_of_theta1Norm_lt_one
      (hm.const_mul γ) hfinγ hlt1).congr (.of_forall fun _ ↦ by simp)),
    (logMomentEntropy_le_of_orliczTheta1Norm_lt_one (hm.const_mul γ) hfinγ
      (by rw [integral_const_mul, hmean0, mul_zero]) (hnorm ▸ hlt)).trans_eq (by rw [hnorm])⟩

private lemma hasSubGammaMGF_sub_integral_of_theta1 {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_m : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, HasFiniteTheta1Norm (coordReplacementDiff μ f k z) (μ k))
    {V M : ℝ} (hM_nn : 0 ≤ M)
    (hV : ∀ z : ∀ k, 𝒳 k, ∑ k, orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V)
    (hM : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ≤ M) :
    HasSubGammaMGF (fun z ↦ f z - ∫ w, f w ∂(Measure.pi μ))
      (Real.toNNReal (2 * V)) (Real.toNNReal M) (Measure.pi μ) := by
  have := sum_sq_nonneg_le μ hV
  have hExp_lt s (hs : |s| * M < 1) := integrable_exp_mul_pi_of_theta1 μ hf_m hfin hM_nn hM hs
  have hf_all :=
    integrable_exp_mul_of_open_interval hM_nn hf_m fun s hs ↦ hExp_lt s (mul_comm M |s| ▸ hs)
  rw [hasSubGammaMGF_iff]; refine ⟨fun t ht hMt ↦ ?_, fun t ht hMt ↦ ?_⟩
  · rw [Real.coe_toNNReal M hM_nn] at hMt
    exact integrable_exp_mul_sub_const (hExp_lt t (by rwa [abs_of_nonneg ht, mul_comm]))
  · rw [Real.coe_toNNReal M hM_nn] at hMt ⊢; rw [Real.coe_toNNReal (2 * V) (by positivity)]
    rcases ht.eq_or_lt with rfl | ht_pos; · simp [mgf, probReal_univ]
    have hle_t {γ} (hγ : γ ∈ Icc 0 t) : |γ| * M < 1 := (abs_of_nonneg hγ.1).symm ▸
      (mul_comm γ M).symm ▸ (mul_le_mul_of_nonneg_left hγ.2 hM_nn).trans_lt hMt
    have hden_pos γ (hγ : γ ∈ Icc 0 t) : 0 < 1 - M * γ :=
      sub_pos.mpr ((mul_le_mul_of_nonneg_left hγ.2 hM_nn).trans_lt hMt)
    have hlt_γ γ (hγ : γ ∈ Ioc 0 t) z k := (mul_le_mul_of_nonneg_left (hM z k) hγ.1.le).trans_lt
      (abs_of_nonneg hγ.1.le ▸ hle_t ⟨hγ.1.le, hγ.2⟩)
    have hG_int : IntervalIntegrable (fun γ ↦ V / (1 - M * γ) ^ 2) volume 0 t :=
      ((continuousOn_const.div ((continuousOn_const.sub (continuousOn_const.mul
        continuousOn_id)).pow 2) fun γ hγ ↦ pow_ne_zero 2 (hden_pos γ hγ).ne').mono
        (Set.uIcc_of_le ht |>.symm ▸ Subset.rfl)).intervalIntegrable
    have hftc : ∫ γ in (0 : ℝ)..t, V / (1 - M * γ) ^ 2 = V * t / (1 - M * t) := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun γ ↦ V * γ / (1 - M * γ))
        (fun γ hγ ↦ by rw [Set.uIcc_of_le ht] at hγ; have hne := (hden_pos γ hγ).ne'; exact
          (((hasDerivAt_id' γ).const_mul V).div (((hasDerivAt_id' γ).const_mul M).const_sub 1)
            hne).congr_deriv (by field_simp [hne]; ring)) hG_int
    have hS γ (hγ : γ ∈ Ioc 0 t) z k :=
      logMomentEntropy_const_mul_le_of_theta1 μ hf_m hfin hγ.1 z k (hlt_γ γ hγ z k)
    refine (mgf_sub_integral_le_of_entropy_bound μ hf_m ht_pos hf_all.1 hG_int
      (fun _ hs ↦ hExp_lt _ (hle_t hs)) (fun _ hs ↦ hf_all.2 _ (mul_comm _ M ▸ hle_t hs))
      (fun γ hγ z k ↦ (hS γ hγ z k).1) fun γ hγ z ↦ by
      refine ((Finset.sum_le_sum fun k _ ↦ (hS γ hγ z k).2.trans (show _ ≤ γ ^ 2 *
          (orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ^ 2 / (1 - M * γ) ^ 2) from by
          have hp := hden_pos γ ⟨hγ.1.le, hγ.2⟩; rw [mul_pow, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
            (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le (by nlinarith [hM z k, hγ.1]) 2))
            (sq_nonneg γ))).trans_eq (by rw [← Finset.mul_sum, ← Finset.sum_div])).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hV z) (sq_nonneg _))
          (sq_nonneg γ))).trans_eq
        (by rw [hftc]; congr 1; field_simp [(hden_pos t ⟨ht, le_rfl⟩).ne'])

/-- Two-sided sub-Gamma MGF bound under uniform $\theta_1$ bounds (`arXiv:2210.09398` Cor. 1,
`\label{lem:maurer2021some}`). -/
theorem hasTwoSidedSubGammaMGF_sub_integral_of_theta1 {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, HasFiniteTheta1Norm (coordReplacementDiff μ f k z) (μ k))
    {V M : ℝ} (hM_nn : 0 ≤ M)
    (hV : ∀ z : ∀ k, 𝒳 k,
      ∑ k : Fin n, orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V)
    (hM : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ≤ M) :
    HasTwoSidedSubGammaMGF (fun z ↦ f z - ∫ w, f w ∂(Measure.pi μ))
      (Real.toNNReal (2 * V)) (Real.toNNReal M) (Measure.pi μ) := by
  have hcd_neg z k : coordReplacementDiff μ (-f) k z = -coordReplacementDiff μ f k z :=
    funext (coordReplacementDiff_neg μ f k z)
  rw [hasTwoSidedSubGammaMGF_iff]
  exact ⟨hasSubGammaMGF_sub_integral_of_theta1 μ hf_meas hfin hM_nn hV hM,
    (hasSubGammaMGF_sub_integral_of_theta1 μ hf_meas.neg
      (fun z k ↦ by rw [hcd_neg]; exact hasFiniteTheta1Norm_neg (hfin z k)) hM_nn
      (fun z ↦ by simpa only [hcd_neg, orliczTheta1Norm_neg] using hV z)
      (fun z k ↦ by simpa only [hcd_neg, orliczTheta1Norm_neg] using hM z k)).congr
      (.of_forall fun _ ↦ by simp [integral_neg]; ring)⟩

/-- Paper `IsSubGammaMGF` classification from Corollary 1 (`arXiv:2210.09398`,
`\label{lem:maurer2021some}`). -/
theorem isSubGammaMGF_sub_integral_of_theta1 {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, HasFiniteTheta1Norm (coordReplacementDiff μ f k z) (μ k))
    {V M : ℝ} (hV_pos : 0 < V) (hM_pos : 0 < M)
    (hV : ∀ z : ∀ k, 𝒳 k,
      ∑ k : Fin n, orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V)
    (hM : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ≤ M) :
    IsSubGammaMGF (fun z ↦ f z - ∫ w, f w ∂(Measure.pi μ)) (2 * V) M (Measure.pi μ) := by
  have hsub := isSubGammaMGF_of_hasTwoSidedSubGammaMGF (Real.toNNReal_pos.mpr (by positivity))
    (Real.toNNReal_pos.mpr hM_pos)
    (hasTwoSidedSubGammaMGF_sub_integral_of_theta1 μ hf_meas hfin hM_pos.le hV hM)
  rwa [Real.coe_toNNReal (2 * V) (by positivity), Real.coe_toNNReal M hM_pos.le] at hsub

private lemma sqrt_four_mul (V t : ℝ) : √(2 * (2 * V) * t) = 2 * √(V * t) := by
  rw [show 2 * (2 * V) * t = 2 ^ 2 * (V * t) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq zero_le_two]

/-- One-sided sub-Gamma quantile tail bound from Cor. 1 (`arXiv:2210.09398`, `\label{eq:SUBG}`). -/
theorem measureReal_sub_integral_gt_quantile_le_of_theta1 {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, HasFiniteTheta1Norm (coordReplacementDiff μ f k z) (μ k))
    {V M : ℝ} (hM_nn : 0 ≤ M)
    (hV : ∀ z : ∀ k, 𝒳 k,
      ∑ k : Fin n, orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V)
    (hM : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {z | 2 * Real.sqrt (V * t) + M * t < f z - ∫ w, f w ∂(Measure.pi μ)} ≤
      Real.exp (-t) := by
  have := sum_sq_nonneg_le μ hV; have h := (hasTwoSidedSubGammaMGF_sub_integral_of_theta1
    μ hf_meas hfin hM_nn hV hM).right.measureReal_gt_quantile_le ht
  rwa [Real.coe_toNNReal (2 * V) (by positivity), Real.coe_toNNReal M hM_nn, sqrt_four_mul] at h

/-- Two-sided sub-Gamma quantile tail bound from Cor. 1 (`arXiv:2210.09398`, `\label{eq:SUBG}`). -/
theorem measureReal_abs_sub_integral_gt_quantile_le_of_theta1 {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, HasFiniteTheta1Norm (coordReplacementDiff μ f k z) (μ k))
    {V M : ℝ} (hM_nn : 0 ≤ M)
    (hV : ∀ z : ∀ k, 𝒳 k,
      ∑ k : Fin n, orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V)
    (hM : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {z | 2 * Real.sqrt (V * t) + M * t < |f z - ∫ w, f w ∂(Measure.pi μ)|} ≤
      2 * Real.exp (-t) := by
  have := sum_sq_nonneg_le μ hV; have h := (hasTwoSidedSubGammaMGF_sub_integral_of_theta1
    μ hf_meas hfin hM_nn hV hM).measureReal_abs_gt_quantile_le ht
  rwa [Real.coe_toNNReal (2 * V) (by positivity), Real.coe_toNNReal M hM_nn, sqrt_four_mul] at h

/-- One-sided Bernstein-form sub-Gamma tail bound from Corollary 1 (`arXiv:2210.09398`,
`\label{eq:SUBG1}`). -/
theorem measureReal_sub_integral_gt_le_of_theta1 {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, HasFiniteTheta1Norm (coordReplacementDiff μ f k z) (μ k))
    {V M : ℝ} (hM_nn : 0 ≤ M)
    (hV : ∀ z : ∀ k, 𝒳 k,
      ∑ k : Fin n, orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V)
    (hM : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {z | t < f z - ∫ w, f w ∂(Measure.pi μ)} ≤
      Real.exp (-t ^ 2 / (4 * V + 2 * M * t)) := by
  have := sum_sq_nonneg_le μ hV; refine (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦
    le_of_lt)).trans (((hasTwoSidedSubGammaMGF_sub_integral_of_theta1 μ hf_meas hfin hM_nn hV
      hM).right.measureReal_ge_le ht).trans_eq (by
        rw [Real.coe_toNNReal (2 * V) (by positivity), Real.coe_toNNReal M hM_nn]; congr 1; ring))

/-- Two-sided Bernstein-form sub-Gamma tail bound from Corollary 1 (`arXiv:2210.09398`,
`\label{eq:SUBG1}`). -/
theorem measureReal_abs_sub_integral_gt_le_of_theta1 {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n, HasFiniteTheta1Norm (coordReplacementDiff μ f k z) (μ k))
    {V M : ℝ} (hM_nn : 0 ≤ M)
    (hV : ∀ z : ∀ k, 𝒳 k,
      ∑ k : Fin n, orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V)
    (hM : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {z | t < |f z - ∫ w, f w ∂(Measure.pi μ)|} ≤
      2 * Real.exp (-t ^ 2 / (4 * V + 2 * M * t)) := by
  have := sum_sq_nonneg_le μ hV; refine (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦
    le_of_lt)).trans (((hasTwoSidedSubGammaMGF_sub_integral_of_theta1 μ hf_meas hfin hM_nn hV
      hM).measureReal_abs_ge_le ht).trans_eq (by
        rw [Real.coe_toNNReal (2 * V) (by positivity), Real.coe_toNNReal M hM_nn]; congr 3; ring))

/-! ### 4. Maurer–Pontil Concentration Inequalities (Lemma 1) -/

private lemma eLuxemburgNorm_expPowerYoung_one_ne_top_of_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ)
    (hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) Y μ ≠ ∞) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) Y μ ≠ ∞ := by
  set c2 : ℝ≥0 := Real.toNNReal (orliczPsiNorm 2 Y μ + 1)
  have hc2 : 0 < c2 := Real.toNNReal_pos.mpr (by linarith [orliczPsiNorm_nonneg 2 Y μ])
  have hlint2 := (MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung
    (by norm_num : (1 : ℝ) ≤ 2)) hY hc2).mp (by
      rw [← ENNReal.ofReal_toReal hfin, ← orliczPsiNorm_def, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ (by linarith [orliczPsiNorm_nonneg 2 Y μ])]
      exact ENNReal.ofReal_le_ofReal (lt_add_one _).le)
  have hpt ω : expPowerYoung 1 (‖Y ω‖₊ / (3 * c2)) ≤ ENNReal.ofReal (1 / 2) +
      ENNReal.ofReal (1 / 3) * expPowerYoung 2 (‖Y ω‖₊ / c2) := by
    simp only [expPowerYoung_apply, NNReal.coe_div, Real.rpow_one, Real.rpow_two]
    set u : ℝ := (‖Y ω‖₊ : ℝ) / (c2 : ℝ)
    rw [show (‖Y ω‖₊ : ℝ) / ((3 * c2 : ℝ≥0) : ℝ) = u / 3 by dsimp only [u]; push_cast; ring,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num)
        (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg u))))]
    refine ENNReal.ofReal_le_ofReal ?_; rcases le_total u 1 with hu1 | hu1
    · have h13 : Real.exp (u / 3) ≤ 3 / 2 := (Real.exp_le_exp.mpr (by linarith)).trans
        ((inv_le_inv₀ (by norm_num) (Real.exp_pos (1 / 3 : ℝ))).mp (by
          rw [← Real.exp_neg]; norm_num; linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]))
      linarith [sub_nonneg.mpr (Real.one_le_exp (sq_nonneg u))]
    · have hcube : 3 * (Real.exp (u ^ 2 / 3) - 1) ≤ Real.exp (u ^ 2) - 1 := by
        rw [show Real.exp (u ^ 2) = Real.exp (u ^ 2 / 3) ^ 3 from by
          rw [← Real.exp_nat_mul]; congr 1; ring]
        nlinarith [sq_nonneg (Real.exp (u ^ 2 / 3) - 1),
          Real.one_le_exp (by positivity : 0 ≤ u ^ 2 / 3)]
      linarith [Real.exp_le_exp.mpr (by nlinarith : u / 3 ≤ u ^ 2 / 3)]
  exact ((MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung le_rfl) hY
    (mul_pos (by norm_num) hc2)).mpr ((lintegral_mono hpt).trans (by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlint2 (by positivity))).trans (by
        rw [mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)))) |>.trans_lt ENNReal.coe_lt_top).ne

/-- Maurer–Pontil (2021) Theorem 3 sub-Gaussian concentration (`arXiv:2210.09398` Lemma 1(a)). -/
theorem measureReal_sub_integral_gt_le_maurer_pontil_subgaussian {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (coordReplacementDiff μ f k z) (μ k) ≠ ∞)
    {V : ℝ} (hV : ∀ z : ∀ k, 𝒳 k,
      ∑ k : Fin n, orliczPsiNorm 2 (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V)
    {t : ℝ} (ht : 0 < t) : (Measure.pi μ).real {z | t < f z - ∫ w, f w ∂(Measure.pi μ)} ≤
      Real.exp (-t ^ 2 / (32 * Real.exp 1 * V)) := by
  have hV_nn := sum_sq_nonneg_le μ hV; have hθ2 z k := orliczTheta2Norm_le_orliczPsiNorm_two
    (measurable_coordReplacementDiff μ hf_meas k z).aestronglyMeasurable (hfin z k)
  refine (measureReal_sub_integral_gt_le_of_theta2 μ hf_meas (fun z k ↦ (hθ2 z k).1)
    (fun z ↦ (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (orliczTheta2Norm_nonneg _ _)
      (hθ2 z k).2 2).trans (hV z)) ht.le).trans (Real.exp_le_exp.mpr ?_)
  rcases hV_nn.eq_or_lt with rfl | hV_pos; · simp
  · have := Real.one_le_exp zero_le_one; rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)

/-- Maurer–Pontil (2021) Theorem 4 sub-exponential concentration (`arXiv:2210.09398` Lemma 1(b)). -/
theorem measureReal_sub_integral_gt_le_maurer_pontil_subexponential {n : ℕ} {𝒳 : Fin n → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k)) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (coordReplacementDiff μ f k z) (μ k) ≠ ∞)
    {V M : ℝ} (hM_nn : 0 ≤ M)
    (hV : ∀ z : ∀ k, 𝒳 k,
      ∑ k : Fin n, orliczPsiNorm 1 (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V)
    (hM : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      orliczPsiNorm 1 (coordReplacementDiff μ f k z) (μ k) ≤ M) {t : ℝ} (ht : 0 < t) :
    (Measure.pi μ).real {z | t < f z - ∫ w, f w ∂(Measure.pi μ)} ≤
      Real.exp (-t ^ 2 / (4 * Real.exp 1 ^ 2 * V + 2 * Real.exp 1 * M * t)) := by
  have hV_nn := sum_sq_nonneg_le μ hV; have hθ1 z k := orliczTheta1Norm_le_orliczPsiNorm_one
    (measurable_coordReplacementDiff μ hf_meas k z).aestronglyMeasurable (hfin z k)
  refine (measureReal_sub_integral_gt_le_of_theta1 μ hf_meas (fun z k ↦ (hθ1 z k).1) hM_nn
    (fun z ↦ (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (orliczTheta1Norm_nonneg _ _)
      (hθ1 z k).2 2).trans (hV z)) (fun z k ↦ (hθ1 z k).2.trans (hM z k)) ht.le).trans
    (Real.exp_le_exp.mpr ?_); rcases eq_or_lt_of_le (add_nonneg (mul_nonneg zero_le_four hV_nn)
      (mul_nonneg (mul_nonneg zero_le_two hM_nn) ht.le)) with hzero | hpos
  · simp [show V = 0 by nlinarith, show M = 0 by nlinarith]
  · have he := Real.one_le_exp zero_le_one; rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) hpos (by
      nlinarith [le_mul_of_one_le_left hV_nn (one_le_pow₀ he (n := 2)),
        le_mul_of_one_le_left (mul_nonneg hM_nn ht.le) he])

/-- Strengthened-hypothesis version of Lemma 1(b) assuming finite $\psi_2$-norm
(`arXiv:2210.09398v2` Lemma 1(b), `\label{lem1}`). -/
theorem measureReal_sub_integral_gt_le_maurer_pontil_subexponential_of_psi2 {n : ℕ}
    {𝒳 : Fin n → Type*} [∀ k, MeasurableSpace (𝒳 k)] (μ : ∀ k, Measure (𝒳 k))
    [∀ k, IsProbabilityMeasure (μ k)] {f : (∀ k, 𝒳 k) → ℝ} (hf_meas : Measurable f)
    (hfin2 : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (coordReplacementDiff μ f k z) (μ k) ≠ ∞)
    {V M : ℝ} (hM_nn : 0 ≤ M)
    (hV : ∀ z : ∀ k, 𝒳 k,
      ∑ k : Fin n, orliczPsiNorm 1 (coordReplacementDiff μ f k z) (μ k) ^ 2 ≤ V)
    (hM : ∀ z : ∀ k, 𝒳 k, ∀ k : Fin n,
      orliczPsiNorm 1 (coordReplacementDiff μ f k z) (μ k) ≤ M) {t : ℝ} (ht : 0 < t) :
    (Measure.pi μ).real {z | t < f z - ∫ w, f w ∂(Measure.pi μ)} ≤
      Real.exp (-t ^ 2 / (4 * Real.exp 1 ^ 2 * V + 2 * Real.exp 1 * M * t)) :=
  measureReal_sub_integral_gt_le_maurer_pontil_subexponential μ hf_meas (fun z k ↦
    eLuxemburgNorm_expPowerYoung_one_ne_top_of_two (measurable_coordReplacementDiff μ hf_meas k
      z).aestronglyMeasurable (hfin2 z k)) hM_nn hV hM ht

section
open TauCeti.Probability

/-- Explicit `Laplace(0, 1)` observation showing that finite $\psi_1$-norm alone does not ensure
finite $\psi_2$-norm (`orliczPsiNorm 2 = 0` by `ENNReal.toReal ⊤`) or any finite-$V$
sub-Gaussian tail as in Lemma 1(a). -/
theorem exists_counterexample_literal_lem1_psi1_subgaussian :
    let μ0 : Measure ℝ := laplaceMeasure 0 1
    let μ : Fin 1 → Measure ℝ := fun _ ↦ μ0
    let f : (Fin 1 → ℝ) → ℝ := fun z ↦ z 0
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1) id μ0 ≠ ∞ ∧
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) id μ0 = ∞ ∧
    (∀ z : Fin 1 → ℝ, ∀ k : Fin 1,
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (coordReplacementDiff μ f k z) (μ k) ≠ ∞) ∧
    (∀ z : Fin 1 → ℝ, ∀ k : Fin 1,
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (coordReplacementDiff μ f k z) (μ k) = ∞ ∧
      orliczPsiNorm 2 (coordReplacementDiff μ f k z) (μ k) = 0) ∧
    (∀ V : ℝ, 0 < V → ∃ t : ℝ, 0 < t ∧ Real.exp (-t ^ 2 / (32 * Real.exp 1 * V)) <
      (Measure.pi μ).real {z | t < f z - ∫ w, f w ∂(Measure.pi μ)}) := by
  intro μ0 μ f; have : IsProbabilityMeasure μ0 := isProbabilityMeasure_laplaceMeasure one_pos 0
  let g y := 2 * laplacePDFReal 0 2 y - laplacePDFReal 0 1 y
  have hprod y : laplacePDFReal 0 1 y * (Real.exp (|y| / 2) - 1) = g y := by
    simp only [g, laplacePDFReal_of_pos one_pos, laplacePDFReal_of_pos (by norm_num : (0 : ℝ) < 2),
      sub_zero, div_one]; rw [mul_sub, mul_one, mul_assoc (2⁻¹ : ℝ), ← Real.exp_add,
      show -|y| + |y| / 2 = -|y| / 2 by ring]; ring
  have h1 : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) id μ0 ≠ ∞ := by
    refine ((MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung le_rfl)
      measurable_id.aestronglyMeasurable (by positivity : (0 : ℝ≥0) < 2)).mpr ?_).trans_lt
        ENNReal.coe_lt_top |>.ne
    change ∫⁻ y, expPowerYoung 1 (‖y‖₊ / (2 : ℝ≥0)) ∂(laplaceMeasure 0 1) ≤ 1
    simp_rw [expPowerYoung_apply, NNReal.coe_div, Real.rpow_one, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_ofNat]; rw [laplaceMeasure_eq_withDensity,
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume (measurable_laplacePDF 0 1)
        (by fun_prop)]
    simp_rw [Pi.mul_apply, laplacePDF_eq_ofReal, ← ENNReal.ofReal_mul (laplacePDFReal_nonneg _ _ _),
      hprod]
    have hb2 := (integrable_laplacePDFReal (b := 2) 0).const_mul 2
    have hb1 := integrable_laplacePDFReal (b := 1) 0; have hg : Integrable g volume := hb2.sub hb1
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun y ↦ hprod y ▸
      mul_nonneg (laplacePDFReal_nonneg _ _ _) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))),
      integral_sub hb2 hb1, integral_const_mul, integral_laplacePDFReal (by norm_num) 0,
      integral_laplacePDFReal one_pos 0]; norm_num
  have h2 : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) id μ0 = ∞ := by
    by_contra hfin
    obtain ⟨hθ2, _⟩ := orliczTheta2Norm_le_orliczPsiNorm_two measurable_id.aestronglyMeasurable hfin
    have hmem := (integrable_exp_mul_laplaceMeasure_iff one_pos 0 2).mp
      (integral_exp_mul_le_exp_sq_theta2Norm measurable_id.aestronglyMeasurable hθ2
        (integral_id_laplaceMeasure one_pos 0) 2).1; norm_num at hmem
  have hcd z (k : Fin 1) : coordReplacementDiff μ f k z = id := by
    obtain rfl := Subsingleton.elim k 0; ext y
    simp only [coordReplacementDiff_apply, f, Function.update_self, id_eq]
    rw [show μ 0 = μ0 from rfl, integral_id_laplaceMeasure one_pos 0, sub_zero]
  refine ⟨h1, h2, fun z k ↦ (hcd z k) ▸ h1, fun z k ↦ ⟨(hcd z k) ▸ h2,
    by rw [hcd z k, orliczPsiNorm_def, h2]; rfl⟩, fun V hV ↦ ?_⟩
  let C := 32 * Real.exp 1 * V; have hC : 0 < C := by positivity
  refine ⟨2 * C + 2, by positivity, ?_⟩
  have hp := MeasureTheory.measurePreserving_eval μ 0
  have hint_zero : ∫ w, f w ∂(Measure.pi μ) = 0 := by
    have hi := integral_map (μ := Measure.pi μ) hp.measurable.aemeasurable
      measurable_id.aestronglyMeasurable
    dsimp only [id_eq] at hi; rw [hp.map_eq] at hi
    exact hi.symm.trans (integral_id_laplaceMeasure one_pos 0)
  rw [show {z : Fin 1 → ℝ | 2 * C + 2 < f z - ∫ w, f w ∂(Measure.pi μ)} =
      Function.eval 0 ⁻¹' Set.Ioi (2 * C + 2) from by ext z; simp [f, hint_zero],
    hp.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
    show μ 0 = laplaceMeasure 0 1 from rfl, measureReal_Ioi_laplaceMeasure one_pos (by positivity)]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    have h12 := Real.add_one_le_exp (1 / 2 : ℝ)
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith
  have hlog2 : Real.log 2 < 1 := Real.log_exp 1 ▸ Real.log_lt_log zero_lt_two hexp1
  have hlt : 2 * C + 2 < (2 * C + 2) ^ 2 / C - 1 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hC]; nlinarith
  exact (Real.exp_lt_exp.mpr (by
    change -(2 * C + 2) ^ 2 / C < -(2 * C + 2 - 0) / 1 - Real.log 2
    rw [neg_div, neg_div]; linarith)).trans_le (by rw [Real.exp_sub, Real.exp_log zero_lt_two])

/-! ### 5. Exact Gaussian and Laplace Orlicz Norms and Constant Comparisons (Remark 1) -/

private lemma theta2Term_sub_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    theta2Term (fun x ↦ x - m) (gaussianReal m v) k = Real.sqrt v := by
  rw [theta2Term_def, integral_sub_pow_two_mul_gaussianReal m v (k + 1), mul_div_cancel_right₀ _
    (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)).ne', show (v : ℝ) ^ (k + 1) = (Real.sqrt v) ^
      (2 * (k + 1)) by rw [pow_mul, Real.sq_sqrt v.coe_nonneg]]
  exact rpow_natCast_one_div (Real.sqrt_nonneg _) (by omega)

/-- Centered Gaussian variables have finite $\theta_2$-Orlicz norm (`arXiv:2210.09398` Remark 1). -/
theorem hasFiniteTheta2Norm_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    HasFiniteTheta2Norm (fun x ↦ x - m) (gaussianReal m v) := (hasFiniteTheta2Norm_iff _ _).mpr
  ⟨fun k ↦ (((memLp_id_gaussianReal (2 * (k + 1) : ℕ)).sub (memLp_const m)).integrable_norm_pow
    (by norm_cast)).congr (.of_forall fun _ ↦ by simp [Real.norm_eq_abs, (even_two_mul _).pow_abs]),
    ⟨Real.sqrt v, by rintro _ ⟨k, rfl⟩; rw [theta2Term_sub_gaussianReal]⟩⟩

/-- Exact $\theta_2$-Orlicz norm of a centered Gaussian `N(m, v)`: `‖X - m‖_{θ_2} = √v`. -/
theorem orliczTheta2Norm_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    orliczTheta2Norm (fun x ↦ x - m) (gaussianReal m v) = Real.sqrt v := by
  rw [orliczTheta2Norm_def, show Set.range (theta2Term (fun x ↦ x - m) (gaussianReal m v)) =
    {Real.sqrt v} by ext r; simp [theta2Term_sub_gaussianReal, eq_comm], csSup_singleton]

/-- Exact $\theta_2$-Orlicz norm of `N(0, v)`: `‖id‖_{θ_2} = √v`. -/
theorem orliczTheta2Norm_id_gaussianReal (v : ℝ≥0) : orliczTheta2Norm id (gaussianReal 0 v) =
    Real.sqrt v := by simpa [Function.id_def, sub_zero] using orliczTheta2Norm_sub_gaussianReal 0 v

private lemma theta1Term_sub_laplaceMeasure (m : ℝ) {b : ℝ} (hb : 0 < b) (k : ℕ) :
    theta1Term (fun x ↦ x - m) (laplaceMeasure m b) k = b := by
  rw [theta1Term_def, integral_pow_abs_sub_laplaceMeasure hb m (k + 1), mul_div_cancel_left₀ _
    (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
  exact rpow_natCast_one_div hb.le (Nat.succ_ne_zero k)

/-- Centered Laplace variables have finite $\theta_1$-Orlicz norm (`arXiv:2210.09398` Remark 1). -/
theorem hasFiniteTheta1Norm_sub_laplaceMeasure (m : ℝ) {b : ℝ} (hb : 0 < b) :
    HasFiniteTheta1Norm (fun x ↦ x - m) (laplaceMeasure m b) := (hasFiniteTheta1Norm_iff _ _).mpr
  ⟨fun k ↦ integrable_pow_abs_sub_laplaceMeasure m (k + 1),
    ⟨b, by rintro _ ⟨k, rfl⟩; rw [theta1Term_sub_laplaceMeasure m hb]⟩⟩

/-- Exact $\theta_1$-Orlicz norm of `Laplace(m, b)`: `‖X - m‖_{θ_1} = b`. -/
theorem orliczTheta1Norm_sub_laplaceMeasure (m : ℝ) {b : ℝ} (hb : 0 < b) :
    orliczTheta1Norm (fun x ↦ x - m) (laplaceMeasure m b) = b := by
  rw [orliczTheta1Norm_def, show Set.range (theta1Term (fun x ↦ x - m) (laplaceMeasure m b)) =
    {b} by ext r; simp [theta1Term_sub_laplaceMeasure m hb, eq_comm], csSup_singleton]

/-- Strict constant improvement in Remark 1 for Gaussian sums: `16 < 64 * exp 1 / √π`. -/
theorem remark1_gaussian_const_lt : (16 : ℝ) < 64 * Real.exp 1 / Real.sqrt Real.pi := by
  have hpi : Real.sqrt Real.pi < 2 := (Real.sqrt_lt_sqrt Real.pi_pos.le
    (by linarith [Real.pi_lt_four] : Real.pi < 2 ^ 2)).trans_eq (Real.sqrt_sq zero_le_two)
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]; nlinarith

/-- Strict constant improvement in Remark 1 for Laplace: `4 < 4 * exp 1 ^ 2` and `2 < 2 * exp 1`. -/
theorem remark1_laplace_const_lt : (4 : ℝ) < 4 * Real.exp 1 ^ 2 ∧ (2 : ℝ) < 2 * Real.exp 1 :=
  ⟨by nlinarith [Real.add_one_le_exp (1 : ℝ)], by linarith [Real.add_one_le_exp (1 : ℝ)]⟩

private lemma coordReplacementDiff_sum {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] {m : ℝ} (hint : ∀ k, Integrable id (μ k))
    (hmean : ∀ k, ∫ y, y ∂(μ k) = m) (z : Fin n → ℝ) (k : Fin n) :
    coordReplacementDiff μ (fun x : Fin n → ℝ ↦ ∑ i, x i) k z = fun y ↦ y - m := by
  ext y; rw [coordReplacementDiff_apply]
  have hsum w : (∑ i, Function.update z k w i) = (∑ i, z i) - z k + w := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), ← Finset.add_sum_erase
      Finset.univ z (Finset.mem_univ k), Function.update_self, Finset.sum_congr rfl fun i hi ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]; ring
  simp_rw [hsum]; rw [integral_add (f := fun _ ↦ (∑ i, z i) - z k) (g := fun w ↦ w)
    (integrable_const _) (hint k), integral_const, probReal_univ, smul_eq_mul, one_mul, hmean k]
  ring

/-- Remark 1 concrete Gaussian sum bound via Proposition 1 (`arXiv:2210.09398` L167–173). -/
theorem isSubGaussianMGF_sum_gaussianReal (n : ℕ) (m : ℝ) (v : ℝ≥0) :
    IsSubGaussianMGF (fun z : Fin n → ℝ ↦
        (∑ k, z k) - ∫ w, (∑ k, w k) ∂(Measure.pi (fun _ : Fin n ↦ gaussianReal m v)))
      (8 * (n : ℝ) * (v : ℝ)) (Measure.pi (fun _ : Fin n ↦ gaussianReal m v)) := by
  have hcd := coordReplacementDiff_sum (fun _ : Fin n ↦ gaussianReal m v)
    (fun _ ↦ memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)) fun _ ↦ integral_id_gaussianReal
  simpa only [mul_assoc] using isSubGaussianMGF_sub_integral_of_theta2 _
    (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k) (fun z k ↦ (hcd z k) ▸
      hasFiniteTheta2Norm_sub_gaussianReal m v) fun z ↦ by simp_rw [hcd,
        orliczTheta2Norm_sub_gaussianReal, Real.sq_sqrt v.coe_nonneg]; simp

/-- Remark 1 concrete Laplace sum bound via Corollary 1 (`arXiv:2210.09398` L167–173). -/
theorem isSubGammaMGF_sum_laplaceMeasure {n : ℕ} (hn : 0 < n) (m : ℝ) {b : ℝ} (hb : 0 < b) :
    IsSubGammaMGF (fun z : Fin n → ℝ ↦ (∑ k, z k) - ∫ w, (∑ k, w k) ∂(Measure.pi
        (fun _ : Fin n ↦ laplaceMeasure m b)))
      (2 * (n : ℝ) * b ^ 2) b (Measure.pi (fun _ : Fin n ↦ laplaceMeasure m b)) := by
  have := isProbabilityMeasure_laplaceMeasure hb m; have hcd := coordReplacementDiff_sum
    (fun _ : Fin n ↦ laplaceMeasure m b) (fun _ ↦ integrable_id_laplaceMeasure m) fun _ ↦
      integral_id_laplaceMeasure hb m
  simpa only [mul_assoc] using isSubGammaMGF_sub_integral_of_theta1 _
    (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k) (fun z k ↦ (hcd z k) ▸
      hasFiniteTheta1Norm_sub_laplaceMeasure m hb) (mul_pos (Nat.cast_pos.mpr hn)
        (sq_pos_of_pos hb)) hb (fun z ↦ by
          simp_rw [hcd, orliczTheta1Norm_sub_laplaceMeasure m hb]; simp)
    (fun z k ↦ by rw [hcd, orliczTheta1Norm_sub_laplaceMeasure m hb])
end

/-! ### 6. Conditional Lipschitz Concentration (Corollary 4) -/

private lemma condExp_indepFun_pair_ae_eq {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → 𝒳} {V : Ω → 𝒴}
    (hU : Measurable U) (hV : Measurable V) (hUV : U ⟂ᵢ[P] V) {g : 𝒳 × 𝒴 → ℝ}
    (hg_m : AEStronglyMeasurable g ((P.map U).prod (P.map V)))
    (hg_int : Integrable (fun ω ↦ g (U ω, V ω)) P) :
    P[fun ω ↦ g (U ω, V ω) | MeasurableSpace.comap U ‹_›] =ᵐ[P]
      fun ω ↦ ∫ y, g (U ω, y) ∂(P.map V) := by
  let gm := hg_m.mk g; have hgm_m := hg_m.stronglyMeasurable_mk.measurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hUV
  have hae : (fun ω ↦ g (U ω, V ω)) =ᵐ[P] fun ω ↦ gm (U ω, V ω) := ae_of_ae_map
    (hU.prodMk hV).aemeasurable (p := fun q ↦ g q = gm q) (hmap ▸ hg_m.ae_eq_mk)
  have hgm_prod : Integrable gm ((P.map U).prod (P.map V)) := by
    rw [← hmap]; exact (integrable_map_measure hgm_m.aestronglyMeasurable
      (hU.prodMk hV).aemeasurable).mpr (hg_int.congr hae)
  have havg_m : Measurable fun x ↦ ∫ y, gm (x, y) ∂(P.map V) :=
    (hgm_m.stronglyMeasurable.integral_prod_right' (ν := P.map V)).measurable
  have havg_int : Integrable (fun ω ↦ ∫ y, gm (U ω, y) ∂(P.map V)) P := (integrable_map_measure
    havg_m.aestronglyMeasurable hU.aemeasurable).mp hgm_prod.integral_prod_left
  refine (condExp_congr_ae hae).trans ((ae_eq_condExp_of_forall_setIntegral_eq hU.comap_le
    (hg_int.congr hae) (fun _ _ _ ↦ havg_int.integrableOn) (fun s ⟨t, ht, hs⟩ _ ↦ by
      subst hs; have hpre : (fun ω ↦ (U ω, V ω)) ⁻¹' (t ×ˢ Set.univ) = U ⁻¹' t := by ext; simp
      rw [← hpre, ← setIntegral_map (ht.prod MeasurableSet.univ)
          (hmap ▸ hgm_m.aestronglyMeasurable) (hU.prodMk hV).aemeasurable,
        hmap, setIntegral_prod gm hgm_prod.integrableOn, hpre,
        ← setIntegral_map ht havg_m.aestronglyMeasurable hU.aemeasurable]
      exact setIntegral_congr_fun ht fun x _ ↦ by simp) (havg_m.stronglyMeasurable.comp_measurable
        (comap_measurable U)).aestronglyMeasurable).symm.trans
    (ae_of_ae_map hU.aemeasurable ((Measure.ae_ae_of_ae_prod hg_m.ae_eq_mk.symm).mono fun _ hx ↦
      integral_congr_ae hx)))

/-- Conditional expectation identification of `coordReplacementDiff` (`arXiv:2210.09398`
`\label{eq:identy}`). -/
theorem condExp_indepFun_sub_update_ae_eq {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X X' : Fin n → Ω → 𝒳}
    (hX : ∀ k, Measurable (X k)) (hX' : ∀ k, Measurable (X' k))
    (hind : ∀ k, X k ⟂ᵢ[P] X' k) (hlaw : ∀ k, P.map (X' k) = P.map (X k))
    {f : (Fin n → 𝒳) → ℝ} (hf_meas : Measurable f) (z : Fin n → 𝒳) (k : Fin n)
    (hslice_int : Integrable (fun ω ↦ f (Function.update z k (X k ω))) P) :
    P[fun ω ↦ f (Function.update z k (X k ω)) - f (Function.update z k (X' k ω)) |
        MeasurableSpace.comap (X k) ‹_›] =ᵐ[P]
      fun ω ↦ coordReplacementDiff (fun j ↦ P.map (X j)) f k z (X k ω) := by
  have hg_meas : Measurable fun p : 𝒳 × 𝒳 ↦
      f (Function.update z k p.1) - f (Function.update z k p.2) :=
    (hf_meas.comp ((measurable_update z).comp measurable_fst)).sub
      (hf_meas.comp ((measurable_update z).comp measurable_snd))
  have hm := (hf_meas.comp (measurable_update z (a := k))).aestronglyMeasurable (μ := P.map (X k))
  have h1_map := (integrable_map_measure hm (hX k).aemeasurable).mpr hslice_int
  have hslice_int' : Integrable (fun ω ↦ f (Function.update z k (X' k ω))) P :=
    (integrable_map_measure (g := fun x ↦ f (Function.update z k x)) (by rwa [hlaw k])
      (hX' k).aemeasurable).mp (by rwa [hlaw k])
  refine (condExp_indepFun_pair_ae_eq (hX k) (hX' k) (hind k) hg_meas.aestronglyMeasurable
    (hslice_int.sub hslice_int')).trans (.of_forall fun _ ↦ by
      dsimp only; rw [integral_sub (integrable_const _) (by rw [hlaw k]; exact h1_map),
        integral_const, probReal_univ, smul_eq_mul, one_mul, hlaw k, coordReplacementDiff_apply])

/-- Conditional expectation identification of `E[d(X_k, X_k') | X_k]`
(`arXiv:2210.09398` Sec. 3). -/
theorem condExp_indepFun_dist_ae_eq {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {X X' : Ω → 𝒳}
    (hX : Measurable X) (hX' : Measurable X') (hind : X ⟂ᵢ[P] X') (hlaw : P.map X' = P.map X)
    (hdist_meas : AEStronglyMeasurable (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((P.map X).prod (P.map X)))
    (hdist_int : Integrable (fun ω ↦ dist (X ω) (X' ω)) P) :
    P[fun ω ↦ dist (X ω) (X' ω) | MeasurableSpace.comap X ‹_›] =ᵐ[P]
      fun ω ↦ ∫ y, dist (X ω) y ∂(P.map X) :=
  (condExp_indepFun_pair_ae_eq hX hX' hind (by rwa [hlaw]) hdist_int).trans
    (.of_forall fun _ ↦ by rw [hlaw])

/-- Pushforward invariance of `HasFiniteTheta1Norm` and `orliczTheta1Norm`. -/
theorem orliczTheta1Norm_comp_eq_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {T : Ω → α} (hT : AEMeasurable T μ)
    {h : α → ℝ} (hh : AEStronglyMeasurable h (μ.map T)) :
    (HasFiniteTheta1Norm (fun ω ↦ h (T ω)) μ ↔ HasFiniteTheta1Norm h (μ.map T)) ∧
      orliczTheta1Norm (fun ω ↦ h (T ω)) μ = orliczTheta1Norm h (μ.map T) := by
  simp only [hasFiniteTheta1Norm_iff, orliczTheta1Norm_def]
  have hm (k : ℕ) : AEStronglyMeasurable (fun x ↦ |h x| ^ (k + 1)) (μ.map T) :=
    (continuous_abs.pow (k + 1)).comp_aestronglyMeasurable hh
  exact orlicz_eq_of_term_eq (fun k ↦ by rw [theta1Term_def, theta1Term_def, ← integral_map hT
    (hm k)]) (forall_congr' fun k ↦ (integrable_map_measure (hm k) hT).symm)

/-- Pushforward invariance of `HasFiniteTheta2Norm` and `orliczTheta2Norm`. -/
theorem orliczTheta2Norm_comp_eq_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {T : Ω → α} (hT : AEMeasurable T μ)
    {h : α → ℝ} (hh : AEStronglyMeasurable h (μ.map T)) :
    (HasFiniteTheta2Norm (fun ω ↦ h (T ω)) μ ↔ HasFiniteTheta2Norm h (μ.map T)) ∧
      orliczTheta2Norm (fun ω ↦ h (T ω)) μ = orliczTheta2Norm h (μ.map T) := by
  simp only [hasFiniteTheta2Norm_iff, orliczTheta2Norm_def]
  have hm (k : ℕ) : AEStronglyMeasurable (fun x ↦ h x ^ (2 * (k + 1))) (μ.map T) :=
    (continuous_pow (2 * (k + 1))).comp_aestronglyMeasurable hh
  exact orlicz_eq_of_term_eq (fun k ↦ by rw [theta2Term_def, theta2Term_def, ← integral_map hT
    (hm k)]) (forall_congr' fun k ↦ (integrable_map_measure (hm k) hT).symm)

/-- Conditional Jensen inequality for the $\theta_1$-Orlicz norm of `E[d(X_k, X_k') | X_k]`
(`arXiv:2210.09398` eq. `\label{eq6}`). -/
theorem hasFiniteTheta1Norm_integral_dist_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (hdist : HasFiniteTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν)) :
    HasFiniteTheta1Norm (fun x ↦ ∫ y, dist x y ∂ν) ν ∧
      orliczTheta1Norm (fun x ↦ ∫ y, dist x y ∂ν) ν ≤
        orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν) := by
  have h1 : Integrable (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν) := (((hasFiniteTheta1Norm_iff
    _ _).mp hdist).1 0).congr (.of_forall fun _ ↦ by simp [abs_of_nonneg dist_nonneg])
  simpa only [dist_comm] using hasFiniteTheta1Norm_integral_prod_le ν ν
    (by simp_rw [dist_comm _ (_ : 𝒳)]; exact h1.aestronglyMeasurable.integral_prod_right')
    h1 ((hasFiniteTheta1Norm_iff _ _).mp hdist).1 (orliczTheta1Norm_nonneg _ _)
    (integral_abs_pow_succ_le_theta1 hdist)

/-- Conditional Jensen inequality for the $\theta_2$-Orlicz norm of `E[d(X_k, X_k') | X_k]`
(`arXiv:2210.09398` eq. `\label{eq6}`). -/
theorem hasFiniteTheta2Norm_integral_dist_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (hdist : HasFiniteTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν)) :
    HasFiniteTheta2Norm (fun x ↦ ∫ y, dist x y ∂ν) ν ∧
      orliczTheta2Norm (fun x ↦ ∫ y, dist x y ∂ν) ν ≤
        orliczTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν) := by
  have hd : AEStronglyMeasurable (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable ((((hasFiniteTheta2Norm_iff _ _).mp
      hdist).1 0).aestronglyMeasurable)).congr (.of_forall fun _ ↦ Real.sqrt_sq dist_nonneg)
  simpa only [dist_comm] using hasFiniteTheta2Norm_integral_prod_le ν ν
    (by simp_rw [dist_comm _ (_ : 𝒳)]; exact hd.integral_prod_right')
    (integrable_of_hasFiniteTheta2Norm hd hdist) ((hasFiniteTheta2Norm_iff _ _).mp hdist).1
    (orliczTheta2Norm_nonneg _ _) (integral_pow_two_mul_succ_le_theta2 hdist)

/-- Product-measure sub-Gaussian conditional Lipschitz concentration (`arXiv:2210.09398`
Corollary 4(a), `\label{cor:normsgse}`). -/
theorem isSubGaussianMGF_of_coordCondLipschitz_theta2 {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    {f : (Fin n → 𝒳) → ℝ} (hf_meas : Measurable f) {L : ℝ} (hL : 0 ≤ L)
    (hcslc : ∀ (z : Fin n → 𝒳) (k : Fin n),
      HasFiniteTheta2Norm (coordReplacementDiff μ f k z) (μ k) ∧
      orliczTheta2Norm (coordReplacementDiff μ f k z) (μ k) ≤
        L * orliczTheta2Norm (fun x ↦ ∫ y, dist x y ∂(μ k)) (μ k))
    (hdist : ∀ k : Fin n, HasFiniteTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))) :
    IsSubGaussianMGF (fun z ↦ f z - ∫ w, f w ∂(Measure.pi μ))
      (8 * L ^ 2 * ∑ k : Fin n,
        orliczTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)) ^ 2)
      (Measure.pi μ) := by
  simpa only [mul_assoc] using isSubGaussianMGF_sub_integral_of_theta2 μ hf_meas
    (fun z k ↦ (hcslc z k).1) fun z ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ (pow_le_pow_left₀
        (orliczTheta2Norm_nonneg _ _) ((hcslc z k).2.trans (mul_le_mul_of_nonneg_left
          (hasFiniteTheta2Norm_integral_dist_le (μ k) (hdist k)).2 hL)) 2).trans_eq (mul_pow _ _ 2)

/-- Product-measure two-sided sub-Gamma conditional Lipschitz concentration (`arXiv:2210.09398`
Corollary 4(b), `\label{cor:normsgse}`). -/
theorem hasTwoSidedSubGammaMGF_of_coordCondLipschitz_theta1 {n : ℕ} {𝒳 : Type*}
    [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳] (μ : Fin n → Measure 𝒳)
    [∀ k, IsProbabilityMeasure (μ k)] {f : (Fin n → 𝒳) → ℝ} (hf_meas : Measurable f)
    {L : ℝ} (hL : 0 ≤ L)
    (hcslc : ∀ (z : Fin n → 𝒳) (k : Fin n),
      HasFiniteTheta1Norm (coordReplacementDiff μ f k z) (μ k) ∧
      orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ≤
        L * orliczTheta1Norm (fun x ↦ ∫ y, dist x y ∂(μ k)) (μ k))
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))) :
    HasTwoSidedSubGammaMGF (fun z ↦ f z - ∫ w, f w ∂(Measure.pi μ))
      (Real.toNNReal (2 * L ^ 2 * ∑ k : Fin n,
        orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)) ^ 2))
      (Real.toNNReal L * Finset.univ.sup (fun k : Fin n ↦
        Real.toNNReal (orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)))))
      (Measure.pi μ) := by
  let d k := orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))
  let M_nn := Real.toNNReal L * Finset.univ.sup (fun k : Fin n ↦ Real.toNNReal (d k))
  have hle z k : orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ≤ L * d k :=
    (hcslc z k).2.trans (mul_le_mul_of_nonneg_left (hasFiniteTheta1Norm_integral_dist_le
      (μ k) (hdist k)).2 hL)
  have hres := hasTwoSidedSubGammaMGF_sub_integral_of_theta1 μ hf_meas (fun z k ↦ (hcslc z k).1)
    (V := L ^ 2 * ∑ k : Fin n, d k ^ 2) M_nn.coe_nonneg (fun z ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦
        (pow_le_pow_left₀ (orliczTheta1Norm_nonneg _ _) (hle z k) 2).trans_eq (mul_pow _ _ 2))
    fun z k ↦ (hle z k).trans (by
      rw [NNReal.coe_mul, Real.coe_toNNReal L hL]; refine mul_le_mul_of_nonneg_left ?_ hL
      simpa [Real.coe_toNNReal _ (orliczTheta1Norm_nonneg _ _)] using NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun j : Fin n ↦ Real.toNNReal (d j)) (Finset.mem_univ k)))
  rw [Real.toNNReal_coe] at hres; simpa only [mul_assoc] using hres

/-- Paper `IsSubGammaMGF` conditional Lipschitz bound (`arXiv:2210.09398` Corollary 4(b)). -/
theorem isSubGammaMGF_of_coordCondLipschitz_theta1 {n : ℕ} {𝒳 : Type*}
    [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳] (μ : Fin n → Measure 𝒳)
    [∀ k, IsProbabilityMeasure (μ k)] {f : (Fin n → 𝒳) → ℝ} (hf_meas : Measurable f)
    {L : ℝ} (hL : 0 < L)
    (hcslc : ∀ (z : Fin n → 𝒳) (k : Fin n),
      HasFiniteTheta1Norm (coordReplacementDiff μ f k z) (μ k) ∧
      orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ≤
        L * orliczTheta1Norm (fun x ↦ ∫ y, dist x y ∂(μ k)) (μ k))
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)))
    (hdist_pos : ∃ k : Fin n,
      0 < orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))) :
    IsSubGammaMGF (fun z ↦ f z - ∫ w, f w ∂(Measure.pi μ))
      (2 * L ^ 2 * ∑ k : Fin n,
        orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)) ^ 2)
      (L * ((Finset.univ.sup (fun k : Fin n ↦
        Real.toNNReal (orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)))) :
        ℝ≥0) : ℝ))
      (Measure.pi μ) := by
  obtain ⟨k₀, hk₀⟩ := hdist_pos
  let d k := orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))
  have hV_pos : 0 < 2 * L ^ 2 * ∑ k : Fin n, d k ^ 2 := mul_pos (by positivity)
    (lt_of_lt_of_le (sq_pos_of_pos hk₀) (Finset.single_le_sum (f := fun k : Fin n ↦ d k ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀)))
  have hsub := isSubGammaMGF_of_hasTwoSidedSubGammaMGF (Real.toNNReal_pos.mpr hV_pos)
    (mul_pos (Real.toNNReal_pos.mpr hL) (lt_of_lt_of_le (Real.toNNReal_pos.mpr hk₀)
      (Finset.le_sup (f := fun k : Fin n ↦ Real.toNNReal (d k)) (Finset.mem_univ k₀))))
    (hasTwoSidedSubGammaMGF_of_coordCondLipschitz_theta1 μ hf_meas hL.le hcslc hdist)
  rwa [Real.coe_toNNReal _ hV_pos.le, NNReal.coe_mul, Real.coe_toNNReal L hL.le] at hsub

section
universe u v
private lemma iIndepFun_cslc_transfer {Ω : Type u} {𝒳 : Type v} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (HasΩ : (Ω → ℝ) → Prop) (normΩ : (Ω → ℝ) → ℝ)
    (Has𝒳 : ∀ {α : Type v} [MeasurableSpace α], (α → ℝ) → Measure α → Prop)
    (norm𝒳 : ∀ {α : Type v} [MeasurableSpace α], (α → ℝ) → Measure α → ℝ)
    (hcongr : ∀ {Y₁ Y₂ : Ω → ℝ}, Y₁ =ᵐ[P] Y₂ → (HasΩ Y₁ ↔ HasΩ Y₂) ∧ normΩ Y₁ = normΩ Y₂)
    (hcomp : ∀ {α : Type v} [MeasurableSpace α] {T : Ω → α} {h : α → ℝ},
      AEMeasurable T P → AEStronglyMeasurable h (P.map T) →
      (HasΩ (fun ω ↦ h (T ω)) ↔ Has𝒳 h (P.map T)) ∧ normΩ (fun ω ↦ h (T ω)) = norm𝒳 h (P.map T))
    (X X' : Fin n → Ω → 𝒳) (hX : ∀ k, Measurable (X k)) (hX' : ∀ k, Measurable (X' k))
    (hX_ind : iIndepFun X P) (hXX'_ind : ∀ k, X k ⟂ᵢ[P] X' k)
    (hXX'_law : ∀ k, P.map (X' k) = P.map (X k)) {f : (Fin n → 𝒳) → ℝ} (hf_meas : Measurable f)
    (hslice_int : ∀ z k, Integrable (fun ω ↦ f (Function.update z k (X k ω))) P)
    (hdist_m : Measurable fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) {L : ℝ}
    (hdist_int : ∀ k, Integrable (fun ω ↦ dist (X k ω) (X' k ω)) P)
    (hcslc : ∀ z k, HasΩ P[fun ω ↦ f (Function.update z k (X k ω)) -
        f (Function.update z k (X' k ω)) | MeasurableSpace.comap (X k) ‹_›] ∧
      normΩ P[fun ω ↦ f (Function.update z k (X k ω)) - f (Function.update z k (X' k ω)) |
        MeasurableSpace.comap (X k) ‹_›] ≤ L * normΩ P[fun ω ↦ dist (X k ω) (X' k ω) |
          MeasurableSpace.comap (X k) ‹_›]) (hdist : ∀ k, HasΩ (fun ω ↦ dist (X k ω) (X' k ω))) :
    (∀ k, IsProbabilityMeasure (P.map (X k))) ∧
      P.map (fun ω k ↦ X k ω) = Measure.pi (fun k ↦ P.map (X k)) ∧
      ∫ ω', f (fun k ↦ X k ω') ∂P = ∫ w, f w ∂(Measure.pi (fun k ↦ P.map (X k))) ∧
      (∀ z k, Has𝒳 (coordReplacementDiff (fun j ↦ P.map (X j)) f k z) (P.map (X k)) ∧
        norm𝒳 (coordReplacementDiff (fun j ↦ P.map (X j)) f k z) (P.map (X k)) ≤
          L * norm𝒳 (fun x ↦ ∫ y, dist x y ∂(P.map (X k))) (P.map (X k))) ∧
      (∀ k, Has𝒳 (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((P.map (X k)).prod (P.map (X k))) ∧
        normΩ (fun ω ↦ dist (X k ω) (X' k ω)) =
          norm𝒳 (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((P.map (X k)).prod (P.map (X k)))) := by
  let μ k := P.map (X k); have hmap_pi := hX_ind.map_fun_eq_pi_map fun k ↦ (hX k).aemeasurable
  have hmap_pair k : P.map (fun ω ↦ (X k ω, X' k ω)) = (μ k).prod (μ k) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hX k).aemeasurable
      (hX' k).aemeasurable).mp (hXX'_ind k), hXX'_law k]
  refine ⟨fun k ↦ (Measure.isProbabilityMeasure_map_iff (hX k).aemeasurable).mpr inferInstance,
    hmap_pi, by rw [← hmap_pi, integral_map (measurable_pi_iff.mpr hX).aemeasurable
      hf_meas.aestronglyMeasurable], fun z k ↦ ?_, fun k ↦ ?_⟩
  · have hcf := hcongr (condExp_indepFun_sub_update_ae_eq hX hX' hXX'_ind hXX'_law hf_meas z k
      (hslice_int z k)); have hmf := hcomp (hX k).aemeasurable
      (measurable_coordReplacementDiff μ hf_meas k z).aestronglyMeasurable
    have hcd := hcongr (condExp_indepFun_dist_ae_eq (hX k) (hX' k) (hXX'_ind k) (hXX'_law k)
      hdist_m.aestronglyMeasurable (hdist_int k)); have hmd := hcomp (hX k).aemeasurable
      (hdist_m.stronglyMeasurable.integral_prod_right' (ν := μ k)).measurable.aestronglyMeasurable
    exact ⟨(hcf.1.trans hmf.1).mp (hcslc z k).1,
      by rw [← hmf.2, ← hcf.2, ← hmd.2, ← hcd.2]; exact (hcslc z k).2⟩
  · have hc := hcomp ((hX k).prodMk (hX' k)).aemeasurable (h := fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2)
      (hmap_pair k ▸ hdist_m.aestronglyMeasurable)
    rw [hmap_pair k] at hc; exact ⟨hc.1.mp (hdist k), hc.2⟩
end

/-- Random-variable formulation of Corollary 4(a) for independent `X : Fin n → Ω → 𝒳`
(`arXiv:2210.09398` Corollary 4, `\label{cor:normsgse}`, `\label{eq:CSLC}`). -/
theorem isSubGaussianMGF_iIndepFun_of_coordCondLipschitz_theta2 {Ω 𝒳 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (X X' : Fin n → Ω → 𝒳)
    (hX : ∀ k, Measurable (X k)) (hX' : ∀ k, Measurable (X' k))
    (hX_indep : iIndepFun X P) (hXX'_ind : ∀ k, X k ⟂ᵢ[P] X' k)
    (hXX'_law : ∀ k, P.map (X' k) = P.map (X k))
    {f : (Fin n → 𝒳) → ℝ} (hf_meas : Measurable f)
    (hslice_int : ∀ z k, Integrable (fun ω ↦ f (Function.update z k (X k ω))) P)
    (hdist_meas : Measurable fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) {L : ℝ} (hL : 0 ≤ L)
    (hcslc : ∀ (z : Fin n → 𝒳) (k : Fin n),
      HasFiniteTheta2Norm
        P[fun ω ↦ f (Function.update z k (X k ω)) - f (Function.update z k (X' k ω)) |
          MeasurableSpace.comap (X k) ‹_›] P ∧
      orliczTheta2Norm
        P[fun ω ↦ f (Function.update z k (X k ω)) - f (Function.update z k (X' k ω)) |
          MeasurableSpace.comap (X k) ‹_›] P ≤
        L * orliczTheta2Norm
          P[fun ω ↦ dist (X k ω) (X' k ω) | MeasurableSpace.comap (X k) ‹_›] P)
    (hdist : ∀ k : Fin n, HasFiniteTheta2Norm (fun ω ↦ dist (X k ω) (X' k ω)) P) :
    IsSubGaussianMGF (fun ω ↦ f (fun k ↦ X k ω) - ∫ ω', f (fun k ↦ X k ω') ∂P)
      (8 * L ^ 2 * ∑ k : Fin n, orliczTheta2Norm (fun ω ↦ dist (X k ω) (X' k ω)) P ^ 2) P := by
  let μ k := P.map (X k); obtain ⟨_, hmap_pi, hint_eq, hcslc', hdist'⟩ := iIndepFun_cslc_transfer
    (HasFiniteTheta2Norm · P) (orliczTheta2Norm · P) (@HasFiniteTheta2Norm) (@orliczTheta2Norm)
    hasFiniteTheta2Norm_congr_ae (fun {_} _ {_ _} hT hh ↦ orliczTheta2Norm_comp_eq_map hT hh) X X'
    hX hX' hX_indep hXX'_ind hXX'_law hf_meas hslice_int hdist_meas (fun k ↦
      integrable_of_hasFiniteTheta2Norm (hdist_meas.comp ((hX k).prodMk (hX'
        k))).aestronglyMeasurable (hdist k)) hcslc hdist
  have hpi := isSubGaussianMGF_of_coordCondLipschitz_theta2 μ hf_meas hL hcslc' fun k ↦ (hdist' k).1
  have hmeas_pi := measurable_pi_iff.mpr hX; rw [isSubGaussianMGF_iff] at hpi ⊢
  refine ⟨by positivity, ?_, ?_⟩
  · simpa only [hint_eq] using (integral_map hmeas_pi.aemeasurable
      (hf_meas.sub measurable_const).aestronglyMeasurable
      (f := fun w ↦ f w - ∫ w', f w' ∂(Measure.pi μ))).symm.trans (by rw [hmap_pi]; exact hpi.2.1)
  · rw [Finset.sum_congr rfl fun k _ ↦ by rw [(hdist' k).2]]
    simpa only [Function.comp_def, hint_eq] using
      HasSubgaussianMGF.of_map hmeas_pi.aemeasurable (by rw [hmap_pi]; exact hpi.2.2)

/-- Random-variable formulation of Corollary 4(b) for independent `X : Fin n → Ω → 𝒳`
(`arXiv:2210.09398` Corollary 4, `\label{cor:normsgse}`, `\label{eq:CSLC}`). -/
theorem hasTwoSidedSubGammaMGF_iIndepFun_of_coordCondLipschitz_theta1 {Ω 𝒳 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (X X' : Fin n → Ω → 𝒳)
    (hX : ∀ k, Measurable (X k)) (hX' : ∀ k, Measurable (X' k))
    (hX_indep : iIndepFun X P) (hXX'_ind : ∀ k, X k ⟂ᵢ[P] X' k)
    (hXX'_law : ∀ k, P.map (X' k) = P.map (X k))
    {f : (Fin n → 𝒳) → ℝ} (hf_meas : Measurable f)
    (hslice_int : ∀ z k, Integrable (fun ω ↦ f (Function.update z k (X k ω))) P)
    (hdist_meas : Measurable fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) {L : ℝ} (hL : 0 ≤ L)
    (hcslc : ∀ (z : Fin n → 𝒳) (k : Fin n),
      HasFiniteTheta1Norm
        P[fun ω ↦ f (Function.update z k (X k ω)) - f (Function.update z k (X' k ω)) |
          MeasurableSpace.comap (X k) ‹_›] P ∧
      orliczTheta1Norm
        P[fun ω ↦ f (Function.update z k (X k ω)) - f (Function.update z k (X' k ω)) |
          MeasurableSpace.comap (X k) ‹_›] P ≤
        L * orliczTheta1Norm
          P[fun ω ↦ dist (X k ω) (X' k ω) | MeasurableSpace.comap (X k) ‹_›] P)
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun ω ↦ dist (X k ω) (X' k ω)) P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ f (fun k ↦ X k ω) - ∫ ω', f (fun k ↦ X k ω') ∂P)
      (Real.toNNReal (2 * L ^ 2 * ∑ k : Fin n,
        orliczTheta1Norm (fun ω ↦ dist (X k ω) (X' k ω)) P ^ 2))
      (Real.toNNReal L * Finset.univ.sup (fun k : Fin n ↦
        Real.toNNReal (orliczTheta1Norm (fun ω ↦ dist (X k ω) (X' k ω)) P))) P := by
  let μ k := P.map (X k); obtain ⟨_, hmap_pi, hint_eq, hcslc', hdist'⟩ := iIndepFun_cslc_transfer
    (HasFiniteTheta1Norm · P) (orliczTheta1Norm · P) (@HasFiniteTheta1Norm) (@orliczTheta1Norm)
    hasFiniteTheta1Norm_congr_ae (fun {_} _ {_ _} hT hh ↦ orliczTheta1Norm_comp_eq_map hT hh) X X'
    hX hX' hX_indep hXX'_ind hXX'_law hf_meas hslice_int hdist_meas (fun k ↦
      integrable_of_hasFiniteTheta1Norm (hdist_meas.comp ((hX k).prodMk (hX'
        k))).aestronglyMeasurable (hdist k)) hcslc hdist
  have hpi := hasTwoSidedSubGammaMGF_of_coordCondLipschitz_theta1 μ hf_meas hL hcslc' fun k ↦
    (hdist' k).1
  simp_rw [(hdist' _).2]; simpa only [Function.comp_def, hint_eq] using
    HasTwoSidedSubGammaMGF.of_map (measurable_pi_iff.mpr hX).aemeasurable
      (by rw [hmap_pi]; exact hpi)

end Papers.arxiv_2210_09398
