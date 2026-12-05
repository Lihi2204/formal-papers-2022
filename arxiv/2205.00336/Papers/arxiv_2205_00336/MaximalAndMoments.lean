module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Chaining
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2205_00336.Defs

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Moments, Maximal Inequalities, and Rademacher Dudley Bounds

Formalizes estimation moment bounds, Gaussian and chi-squared maximal inequalities, layer-cake
fourth-moment and restricted second-moment bounds, the empirical Rademacher Dudley entropy
bound, and Gaussian tail residual inequalities for `arXiv:2205.00336` under standard Lean axioms.

## Main declarations

- **Estimation moments**: `Papers.arxiv_2205_00336.integral_abs_inv_mul_sum_sq_sub_le`,
  `Papers.arxiv_2205_00336.integral_abs_inv_mul_sum_sub_mul_theta_le`,
  `Papers.arxiv_2205_00336.integral_inv_mul_sum_sub_sq_eq`,
  `Papers.arxiv_2205_00336.integral_abs_inv_mul_sum_sub_le`.
- **Maximal, layer-cake, and Gaussian tail bounds**:
  `Papers.arxiv_2205_00336.integral_sup'_abs_sub_le`,
  `Papers.arxiv_2205_00336.integrable_sup'_sq_sub`,
  `Papers.arxiv_2205_00336.integral_sup'_sq_sub_le`,
  `Papers.arxiv_2205_00336.integrable_sup'_pow_four_sub`,
  `Papers.arxiv_2205_00336.integral_sup'_pow_four_sub_le`,
  `Papers.arxiv_2205_00336.integral_sup'_sq_sub_indicator_le`,
  `Papers.arxiv_2205_00336.gaussian_tail_residual_sq_le`.
- **Empirical Rademacher Dudley bound**:
  `Papers.arxiv_2205_00336.expect_sup_rademacher_le_dudley`,
  `Papers.arxiv_2205_00336.expect_sup_rademacher_le_dudley_of_zero_mem`.

## Source correspondence

Corresponds to `supplement.tex` (`\ref{lemma-estimation-one}`,
`\ref{lemma-estimation-two}`, and `\ref{lemma-estimation-rademacher}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

private lemma fin_univ_nonempty {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma le_sampleMin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {a : ℝ} (h : ∀ i, a ≤ x i) :
    a ≤ sampleMin hn x :=
  Finset.le_inf' _ x fun i _ ↦ h i

private lemma sampleMax_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {a : ℝ} (h : ∀ i, x i ≤ a) :
    sampleMax hn x ≤ a :=
  Finset.sup'_le _ x fun i _ ↦ h i

private lemma exists_eq_sampleMin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = sampleMin hn x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  exact ⟨i, hi.symm⟩

private lemma exists_eq_sampleMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = sampleMax hn x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  exact ⟨i, hi.symm⟩

/-! ### 1. Estimation Moments (`lemma-estimation-one` and `lemma-estimation-two`) -/

section EstimationMoments

private lemma hasLaw_sub_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m σ : ℝ} (hX : HasLaw X (gaussianReal m (sigmaSq σ)) P) :
    HasLaw (fun ω ↦ X ω - m) (gaussianReal 0 (sigmaSq σ)) P := by
  simpa only [sub_self] using gaussianReal_sub_const hX m

private lemma memLp_sub_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m σ : ℝ} (hX : HasLaw X (gaussianReal m (sigmaSq σ)) P) (p : ℝ≥0) :
    MemLp (fun ω ↦ X ω - m) p P :=
  (hasLaw_sub_gaussian hX).memLp (memLp_id_gaussianReal p)

private lemma memLp_sq_sub_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {m σ : ℝ}
    (hX : HasLaw X (gaussianReal m (sigmaSq σ)) P) :
    MemLp (fun ω ↦ (X ω - m) ^ 2 - σ ^ 2) 2 P := by
  have h4 : MemLp (fun ω ↦ X ω - m) (4 : ℝ≥0∞) P :=
    (hasLaw_sub_gaussian hX).memLp (memLp_id_gaussianReal' 4 (by simp))
  have hmul : MemLp (fun ω ↦ (X ω - m) * (X ω - m)) 2 P :=
    h4.fun_mul h4 (hpqr := ⟨by
      rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      simp; norm_num⟩)
  have hsq : MemLp (fun ω ↦ (X ω - m) ^ 2) 2 P :=
    MemLp.ae_eq (ae_of_all _ fun ω ↦ (sq _).symm) hmul
  exact hsq.sub (memLp_const _)

private lemma memLp_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, |Z ω| ∂P ≤ √(∫ ω, Z ω ^ 2 ∂P) := by
  have hnn : 0 ≤ ∫ ω, |Z ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  have hvar := variance_nonneg (|Z|) P
  rw [variance_eq_sub hZ.abs] at hvar
  have hsq_eq : ∫ ω, |Z ω| ^ 2 ∂P = ∫ ω, Z ω ^ 2 ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ sq_abs (Z ω))
  have hle : (∫ ω, |Z ω| ∂P) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂P := by
    change 0 ≤ ∫ ω, |Z ω| ^ 2 ∂P - (∫ ω, |Z ω| ∂P) ^ 2 at hvar
    linarith [hsq_eq]
  calc ∫ ω, |Z ω| ∂P = √((∫ ω, |Z ω| ∂P) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ √(∫ ω, Z ω ^ 2 ∂P) := Real.sqrt_le_sqrt hle

private lemma integral_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m σ : ℝ} (hX : HasLaw X (gaussianReal m (sigmaSq σ)) P) :
    ∫ ω, (X ω - m) ^ 2 ∂P = σ ^ 2 := by
  have hc := (hasLaw_sub_gaussian hX).integral_comp (continuous_id.pow 2).aestronglyMeasurable
  dsimp only [Function.comp_def, Pi.pow_apply, id_eq] at hc
  rw [hc]
  simpa [sub_zero, coe_sigmaSq, Nat.doubleFactorial] using
    TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 (sigmaSq σ) 1

private lemma integral_sub_pow_four_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m σ : ℝ} (hX : HasLaw X (gaussianReal m (sigmaSq σ)) P) :
    ∫ ω, (X ω - m) ^ 4 ∂P = 3 * σ ^ 4 := by
  have hc := (hasLaw_sub_gaussian hX).integral_comp (continuous_id.pow 4).aestronglyMeasurable
  dsimp only [Function.comp_def, Pi.pow_apply, id_eq] at hc
  rw [hc]
  simpa [sub_zero, coe_sigmaSq, show (σ ^ 2) ^ 2 = σ ^ 4 by ring] using
    TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 (sigmaSq σ)

private lemma integral_sub_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m σ : ℝ} (hX : HasLaw X (gaussianReal m (sigmaSq σ)) P) :
    ∫ ω, (X ω - m) ∂P = 0 := by
  have hc := (hasLaw_sub_gaussian hX).integral_comp continuous_id.aestronglyMeasurable
  dsimp only [Function.comp_def, id_eq] at hc
  rw [hc, integral_id_gaussianReal]

private lemma integral_sq_sum_indep_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY : ∀ i, MemLp (Y i) 2 P) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) :
    ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂P = ∑ i : Fin n, ∫ ω, (Y i ω) ^ 2 ∂P := by
  have hint_prod : ∀ i j : Fin n, Integrable (fun ω ↦ Y i ω * Y j ω) P := fun i j ↦
    (hY i).integrable_mul (hY j)
  have hcross : ∀ i j : Fin n, i ≠ j → ∫ ω, Y i ω * Y j ω ∂P = 0 := fun i j hij ↦ by
    rw [(hindep.indepFun hij).integral_fun_mul_eq_mul_integral (hY i).aestronglyMeasurable
      (hY j).aestronglyMeasurable, hmean i, hmean j, mul_zero]
  have hpt : (fun ω ↦ (∑ i : Fin n, Y i ω) ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, Y i ω * Y j ω := by
    ext ω; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_prod i j,
    Finset.sum_eq_single i (fun j _ hji ↦ hcross i j hji.symm) (by simp)]
  congr 1; ext ω; ring

/-- First moment estimation bound (`lemma-estimation-one` in `supplement.tex:381-403`):
$\mathbb{E}|n^{-1} \sum_{i=1}^n (X_i - \theta_i)^2 - \sigma^2| \le \sigma^2 \sqrt{2 / n}$. -/
theorem integral_abs_inv_mul_sum_sq_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫ ω, |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i) ^ 2 - σ ^ 2| ∂P ≤
      σ ^ 2 * √(2 / (n : ℝ)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : Fin n → Ω → ℝ := fun i ω ↦ (X i ω - θ i) ^ 2 - σ ^ 2
  have hY_mem : ∀ i, MemLp (Y i) 2 P := fun i ↦ memLp_sq_sub_gaussian (hlaw i)
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    have hsq_int := (memLp_sub_gaussian (hlaw i) 2).integrable_sq
    rw [show Y i = fun ω ↦ (X i ω - θ i) ^ 2 - σ ^ 2 from rfl,
      integral_sub hsq_int (integrable_const _), integral_sub_sq_eq (hlaw i), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hY_sq : ∀ i, ∫ ω, (Y i ω) ^ 2 ∂P = 2 * σ ^ 4 := fun i ↦ by
    have h4_int : Integrable (fun ω ↦ (X i ω - θ i) ^ 4) P := by
      have h4 : MemLp (fun ω ↦ X i ω - θ i) (4 : ℝ≥0∞) P :=
        (hasLaw_sub_gaussian (hlaw i)).memLp (memLp_id_gaussianReal' 4 (by simp))
      have hmul : MemLp (fun ω ↦ (X i ω - θ i) * (X i ω - θ i)) 2 P :=
        h4.fun_mul h4 (hpqr := ⟨by
          rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp),
            ENNReal.toReal_add (by simp) (by simp)]
          simp; norm_num⟩)
      exact hmul.integrable_sq.congr (ae_of_all _ fun ω ↦ by simp only; ring)
    have h2_int := (memLp_sub_gaussian (hlaw i) 2).integrable_sq
    have hpt : (fun ω ↦ (Y i ω) ^ 2) = fun ω ↦
        ((X i ω - θ i) ^ 4 - 2 * σ ^ 2 * (X i ω - θ i) ^ 2) + σ ^ 4 := by
      ext ω; dsimp [Y]; ring
    have hlin : Integrable (fun ω ↦ (X i ω - θ i) ^ 4 - 2 * σ ^ 2 * (X i ω - θ i) ^ 2) P :=
      h4_int.sub (h2_int.const_mul _)
    rw [hpt, integral_add hlin (integrable_const _), integral_sub h4_int (h2_int.const_mul _),
      integral_const_mul, integral_sub_pow_four_eq (hlaw i), integral_sub_sq_eq (hlaw i),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun i x ↦ (x - θ i) ^ 2 - σ ^ 2) fun i ↦
      ((continuous_id.sub continuous_const).pow 2).sub continuous_const |>.measurable
  let Z : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω
  have hZ_mem : MemLp Z 2 P := (memLp_finset_sum' fun i _ ↦ hY_mem i).const_mul (n : ℝ)⁻¹
  have hZ_eq : (fun ω ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i) ^ 2 - σ ^ 2|) =
      fun ω ↦ |Z ω| := by
    ext ω; dsimp [Z, Y]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]
  have hZ_sq : ∫ ω, Z ω ^ 2 ∂P = 2 * σ ^ 4 / (n : ℝ) := by
    have hpt : (fun ω ↦ Z ω ^ 2) = fun ω ↦ ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, Y i ω) ^ 2 := by
      ext ω; dsimp [Z]; ring
    rw [hpt, integral_const_mul, integral_sq_sum_indep_centered hY_indep hY_mem hY_mean]
    simp_rw [hY_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp [hn_ne]
  rw [hZ_eq]
  refine (integral_abs_le_sqrt_integral_sq hZ_mem).trans ?_
  rw [hZ_sq, show 2 * σ ^ 4 / (n : ℝ) = (σ ^ 2) ^ 2 * (2 / (n : ℝ)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg σ)]

/-- Second moment estimation bound (`lemma-estimation-two` in `supplement.tex:408-432`):
if $|\theta_i| \le C_n$ for all $i$, then
$\mathbb{E}\left|n^{-1} \sum_{i=1}^n (X_i - \theta_i)\theta_i\right| \le \sigma C_n / \sqrt{n}$. -/
theorem integral_abs_inv_mul_sum_sub_mul_theta_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) {C_n : ℝ}
    (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫ ω, |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i) * θ i| ∂P ≤ σ * C_n / √(n : ℝ) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hCn_nn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn⟩)).trans (hθ ⟨0, hn⟩)
  let Y : Fin n → Ω → ℝ := fun i ω ↦ (X i ω - θ i) * θ i
  have hY_mem : ∀ i, MemLp (Y i) 2 P := fun i ↦ (memLp_sub_gaussian (hlaw i) 2).mul_const (θ i)
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    rw [show Y i = fun ω ↦ θ i * (X i ω - θ i) from funext fun ω ↦ mul_comm _ _,
      integral_const_mul, integral_sub_eq_zero (hlaw i), mul_zero]
  have hY_sq : ∀ i, ∫ ω, (Y i ω) ^ 2 ∂P = σ ^ 2 * θ i ^ 2 := fun i ↦ by
    rw [show (fun ω ↦ (Y i ω) ^ 2) = fun ω ↦ θ i ^ 2 * (X i ω - θ i) ^ 2 from by
        ext ω; dsimp [Y]; ring,
      integral_const_mul, integral_sub_sq_eq (hlaw i), mul_comm]
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun i x ↦ (x - θ i) * θ i) fun i ↦
      ((continuous_id.sub continuous_const).mul continuous_const).measurable
  let Z : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω
  have hZ_mem : MemLp Z 2 P := (memLp_finset_sum' fun i _ ↦ hY_mem i).const_mul (n : ℝ)⁻¹
  have hZ_sq : ∫ ω, Z ω ^ 2 ∂P ≤ (σ * C_n) ^ 2 / (n : ℝ) := by
    have hpt : (fun ω ↦ Z ω ^ 2) = fun ω ↦ ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, Y i ω) ^ 2 := by
      ext ω; dsimp [Z]; ring
    rw [hpt, integral_const_mul, integral_sq_sum_indep_centered hY_indep hY_mem hY_mean]
    simp_rw [hY_sq]
    have hsum_le : ∑ i : Fin n, σ ^ 2 * θ i ^ 2 ≤ (n : ℝ) * (σ ^ 2 * C_n ^ 2) := by
      calc ∑ i : Fin n, σ ^ 2 * θ i ^ 2
          ≤ ∑ _i : Fin n, σ ^ 2 * C_n ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
            rw [← sq_abs (θ i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hθ i) 2
        _ = (n : ℝ) * (σ ^ 2 * C_n ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, σ ^ 2 * θ i ^ 2
        ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (σ ^ 2 * C_n ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (σ * C_n) ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  refine (integral_abs_le_sqrt_integral_sq hZ_mem).trans ?_
  refine (Real.sqrt_le_sqrt hZ_sq).trans_eq ?_
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg hσ hCn_nn)]

/-- Exact $L^2$ error of the centered sample mean:
$\mathbb{E}[(n^{-1} \sum_{i=1}^n (X_i - \theta_i))^2] = \sigma^2 / n$. -/
theorem integral_inv_mul_sum_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i)) ^ 2 ∂P = σ ^ 2 / (n : ℝ) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - θ i
  have hY_mem : ∀ i, MemLp (Y i) 2 P := fun i ↦ memLp_sub_gaussian (hlaw i) 2
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun i x ↦ x - θ i) fun _ ↦ (continuous_id.sub continuous_const).measurable
  have hpt : (fun ω ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω) ^ 2) =
      fun ω ↦ ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, Y i ω) ^ 2 := by
    ext ω; ring
  rw [hpt, integral_const_mul,
    integral_sq_sum_indep_centered hY_indep hY_mem fun i ↦ integral_sub_eq_zero (hlaw i)]
  simp_rw [show ∀ i : Fin n, ∫ ω, (Y i ω) ^ 2 ∂P = σ ^ 2 from fun i ↦ integral_sub_sq_eq (hlaw i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn_ne]

/-- $L^1$ bound for the centered sample mean:
$\mathbb{E}|n^{-1} \sum_{i=1}^n (X_i - \theta_i)| \le \sigma / \sqrt{n}$. -/
theorem integral_abs_inv_mul_sum_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫ ω, |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i)| ∂P ≤ σ / √(n : ℝ) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmem : MemLp (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i)) 2 P :=
    (memLp_finset_sum' fun i _ ↦ memLp_sub_gaussian (hlaw i) 2).const_mul _
  refine (integral_abs_le_sqrt_integral_sq hmem).trans ?_
  rw [integral_inv_mul_sum_sub_sq_eq hn θ hindep hlaw, Real.sqrt_div (sq_nonneg σ),
    Real.sqrt_sq hσ]

end EstimationMoments

/-! ### 2. Gaussian & Chi-Squared Maximal Inequalities and Layer-Cake Bounds -/

section MaximalAndLayerCake

private lemma hasSubgaussianMGF_sub_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m σ : ℝ} (hX : HasLaw X (gaussianReal m (sigmaSq σ)) P) :
    HasSubgaussianMGF (fun ω ↦ X ω - m) (sigmaSq σ) P :=
  (hasLaw_sub_gaussian hX).hasSubgaussianMGF_gaussianReal_zero

private lemma sigmaSq_zero : sigmaSq 0 = 0 :=
  NNReal.coe_injective (by simp [coe_sigmaSq])

private lemma sup'_abs_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq 0)) P) :
    ∀ᵐ ω ∂P, Finset.univ.sup' (fin_univ_nonempty hn) (fun i ↦ |X i ω - θ i|) = 0 := by
  have hae : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω - θ i = 0 := ae_all_iff.mpr fun i ↦ by
    have h0 := hasSubgaussianMGF_sub_gaussian (hlaw i)
    rw [sigmaSq_zero] at h0
    exact h0.ae_eq_zero_of_hasSubgaussianMGF_zero
  filter_upwards [hae] with ω hω
  obtain ⟨i₀, _, heq⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty hn) (fun i ↦ |X i ω - θ i|)
  simp [heq, hω i₀]

/-- Maximal inequality for absolute centered Gaussian noise:
$\mathbb{E}[\max_i |X_i - \theta_i|] \le \sigma \sqrt{2 \log(2 n)}$. -/
theorem integral_sup'_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫ ω, Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |X i ω - θ i|) ∂P ≤
      σ * √(2 * Real.log (2 * (n : ℝ))) := by
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun ω ↦ X i ω - θ i) (sigmaSq σ) P :=
    fun i _ ↦ hasSubgaussianMGF_sub_gaussian (hlaw i)
  have hmax := integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hsub
  simp only [Finset.card_univ, Fintype.card_fin, coe_sigmaSq] at hmax
  refine hmax.trans_eq ?_
  rw [show 2 * σ ^ 2 * Real.log (2 * (n : ℝ)) = σ ^ 2 * (2 * Real.log (2 * (n : ℝ))) by ring,
    Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]

private lemma gaussianPDFReal_zero_one_mul_exp_sq {t : ℝ} (ht : t < 1 / 2) :
    let v : ℝ≥0 := ⟨(1 - 2 * t)⁻¹, inv_nonneg.mpr (by linarith)⟩
    (fun z : ℝ ↦ gaussianPDFReal 0 1 z * Real.exp (t * z ^ 2)) =
      fun z ↦ √(v : ℝ) * gaussianPDFReal 0 v z := by
  intro v; ext z
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, gaussianPDFReal_def]
  have hv_val : (v : ℝ) = (1 - 2 * t)⁻¹ := rfl
  have hsqrt_ne : √(1 - 2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hden_ne : 1 - 2 * t ≠ 0 := by linarith
  simp only [sub_zero, hv_val]
  have hsq : (√(2 * π * (1 - 2 * t)⁻¹))⁻¹ = (√(2 * π))⁻¹ * √(1 - 2 * t) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π), mul_inv, Real.sqrt_inv, inv_inv]
  rw [hsq]
  have hcoef : √(1 - 2 * t)⁻¹ * ((√(2 * π))⁻¹ * √(1 - 2 * t)) = (√(2 * π))⁻¹ := by
    rw [Real.sqrt_inv]; field_simp [hsqrt_ne]
  calc (√(2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2)) * Real.exp (t * z ^ 2)
      = (√(2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2) + t * z ^ 2) := by rw [mul_assoc, ← Real.exp_add]
    _ = (√(2 * π))⁻¹ * Real.exp (-z ^ 2 / (2 * (1 - 2 * t)⁻¹)) := by
        congr 2; field_simp [hden_ne]; ring
    _ = √(1 - 2 * t)⁻¹ * ((√(2 * π))⁻¹ * √(1 - 2 * t) *
          Real.exp (-z ^ 2 / (2 * (1 - 2 * t)⁻¹))) := by
        rw [← mul_assoc, hcoef]

private lemma integrable_exp_sq_gaussianReal_std {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun z : ℝ ↦ Real.exp (t * z ^ 2)) (gaussianReal 0 1) := by
  let v : ℝ≥0 := ⟨(1 - 2 * t)⁻¹, inv_nonneg.mpr (by linarith)⟩
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  simp_rw [smul_eq_mul, gaussianPDFReal_zero_one_mul_exp_sq ht]
  exact (integrable_gaussianPDFReal 0 v).const_mul _

private lemma integral_exp_sq_gaussianReal_std {t : ℝ} (ht : t < 1 / 2) :
    ∫ z : ℝ, Real.exp (t * z ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * t))⁻¹ := by
  let v : ℝ≥0 := ⟨(1 - 2 * t)⁻¹, inv_nonneg.mpr (by linarith)⟩
  have hv_ne : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero]; exact (inv_pos.mpr (by linarith : 0 < 1 - 2 * t)).ne'
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, gaussianPDFReal_zero_one_mul_exp_sq ht]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv_ne, mul_one,
    show (v : ℝ) = (1 - 2 * t)⁻¹ from rfl, Real.sqrt_inv]

private lemma exp_mul_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hM : Integrable M P) (t : ℝ)
    (hExp : Integrable (fun ω ↦ Real.exp (t * M ω)) P) :
    Real.exp (t * ∫ ω, M ω ∂P) ≤ ∫ ω, Real.exp (t * M ω) ∂P := by
  let m : ℝ := ∫ ω, M ω ∂P
  have hpt : ∀ ω, 1 + t * (M ω - m) ≤ Real.exp (-t * m) * Real.exp (t * M ω) := fun ω ↦ calc
    1 + t * (M ω - m) = t * (M ω - m) + 1 := add_comm _ _
    _ ≤ Real.exp (t * (M ω - m)) := add_one_le_exp _
    _ = Real.exp (-t * m) * Real.exp (t * M ω) := by rw [← Real.exp_add]; congr 1; ring
  have hint_sub : Integrable (fun ω ↦ M ω - m) P := hM.sub (integrable_const m)
  have hintL : Integrable (fun ω ↦ 1 + t * (M ω - m)) P :=
    (integrable_const 1).add (hint_sub.const_mul t)
  have hle := integral_mono hintL (hExp.const_mul (Real.exp (-t * m))) hpt
  have hLHS : ∫ ω, (1 + t * (M ω - m)) ∂P = 1 := by
    rw [integral_add (integrable_const 1) (hint_sub.const_mul t), integral_const_mul,
      integral_sub hM (integrable_const m), integral_const, integral_const, probReal_univ]
    simp [m]
  rw [hLHS, integral_const_mul] at hle
  calc Real.exp (t * m)
      ≤ Real.exp (t * m) * (Real.exp (-t * m) * ∫ ω, Real.exp (t * M ω) ∂P) := by
        simpa using mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (t * m + -t * m) * ∫ ω, Real.exp (t * M ω) ∂P := by
        rw [Real.exp_add, mul_assoc]
    _ = ∫ ω, Real.exp (t * M ω) ∂P := by simp

private lemma integrable_sup'_finset_of_integrable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) P := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using (hf a (Finset.mem_singleton_self a)).aestronglyMeasurable
    | cons a t hat hne ih =>
      have heq : (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat)
          (fun i ↦ f i ω)) = fun ω ↦ f a ω ⊔ t.sup' hne (fun i ↦ f i ω) :=
        funext fun _ ↦ Finset.sup'_cons hne _
      rw [heq]
      exact (hf a (Finset.mem_cons_self a t)).aestronglyMeasurable.sup
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
  refine Integrable.mono' (integrable_finsetSum s fun i hi ↦ (hf i hi).norm) hm
    (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ f i ω)
  rw [Real.norm_eq_abs, heq]
  exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (f i ω)) hi₀

/-- Integrability of $\max_i (X_i - \theta_i)^2$ under Gaussian sequence marginals. -/
theorem integrable_sup'_sq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    Integrable (fun ω ↦
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (X i ω - θ i) ^ 2)) P :=
  integrable_sup'_finset_of_integrable (fin_univ_nonempty hn) fun i _ ↦
    (memLp_sub_gaussian (hlaw i) 2).integrable_sq

/-- Boucheron–Lugosi–Massart $\chi^2_1$ maximal inequality:
$\mathbb{E}[\max_i (X_i - \theta_i)^2] \le \sigma^2 (1 + 2\sqrt{\log n} + 2\log n)$. -/
theorem integral_sup'_sq_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫ ω, Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (X i ω - θ i) ^ 2) ∂P ≤
      σ ^ 2 * (1 + 2 * √(Real.log (n : ℝ)) + 2 * Real.log (n : ℝ)) := by
  have hne := fin_univ_nonempty hn
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hsup0 : (fun ω ↦ Finset.univ.sup' hne (fun i ↦ (X i ω - θ i) ^ 2)) =ᵐ[P] 0 := by
      filter_upwards [sup'_abs_ae_eq_zero hn θ hlaw] with ω hω
      obtain ⟨i₀, _, heq⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ (X i ω - θ i) ^ 2)
      have hi : |X i₀ ω - θ i₀| = 0 := le_antisymm
        ((Finset.le_sup' (fun i ↦ |X i ω - θ i|) (Finset.mem_univ i₀)).trans_eq hω) (abs_nonneg _)
      simp [heq, abs_eq_zero.mp hi]
    rw [integral_congr_ae hsup0]
    simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
    · have huniq : ∀ ω, Finset.univ.sup' hne (fun i : Fin 1 ↦ (X i ω - θ i) ^ 2) =
          (X 0 ω - θ 0) ^ 2 := fun ω ↦ by
        obtain ⟨i₀, _, heq⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin 1 ↦ (X i ω - θ i) ^ 2)
        fin_cases i₀; exact heq
      simp_rw [huniq, integral_sub_sq_eq (hlaw 0)]
      norm_num
    · have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
      let Z : Fin n → Ω → ℝ := fun i ω ↦ (X i ω - θ i) / σ
      have hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P := fun i ↦ by
        have h1 := gaussianReal_div_const (hasLaw_sub_gaussian (hlaw i)) σ
        have hmu : gaussianReal (0 / σ) (sigmaSq σ / sigmaSq σ) = gaussianReal 0 1 := by
          rw [zero_div, div_self (sigmaSq_ne_zero_iff.mpr hσ_pos.ne')]
        change HasLaw (Z i) (gaussianReal (0 / σ) (sigmaSq σ / sigmaSq σ)) P at h1
        rwa [hmu] at h1
      let L := √(Real.log (n : ℝ))
      have hL_pos : 0 < L := Real.sqrt_pos.mpr hlog_pos
      let lam : ℝ := L / (2 * L + 1)
      have hlam_pos : 0 < lam := div_pos hL_pos (by positivity)
      have hlam_lt : lam < 1 / 2 := by
        dsimp only [lam]; rw [div_lt_iff₀ (by positivity)]; linarith
      let W : Fin n → Ω → ℝ := fun i ω ↦ (Z i ω) ^ 2 - 1
      let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' hne (fun i ↦ W i ω)
      have hW_exp_int : ∀ i, Integrable (fun ω ↦ Real.exp (lam * W i ω)) P := fun i ↦ by
        have hpt : (fun ω ↦ Real.exp (lam * W i ω)) =
            fun ω ↦ Real.exp (-lam) * Real.exp (lam * (Z i ω) ^ 2) := by
          ext ω; dsimp [W]; rw [← Real.exp_add]; congr 1; ring
        rw [hpt]
        exact ((hZ_law i).integrable_comp (integrable_exp_sq_gaussianReal_std hlam_lt)).const_mul _
      have hW_mgf : ∀ i, ∫ ω, Real.exp (lam * W i ω) ∂P ≤
          Real.exp (lam ^ 2 / (1 - 2 * lam)) := fun i ↦ by
        have hpt : (fun ω ↦ Real.exp (lam * W i ω)) =
            fun ω ↦ Real.exp (-lam) * Real.exp (lam * (Z i ω) ^ 2) := by
          ext ω; dsimp [W]; rw [← Real.exp_add]; congr 1; ring
        have hcont : Continuous (fun z : ℝ ↦ Real.exp (lam * z ^ 2)) := by fun_prop
        have hc : ∫ ω, Real.exp (lam * Z i ω ^ 2) ∂P =
            ∫ z : ℝ, Real.exp (lam * z ^ 2) ∂gaussianReal 0 1 := by
          simpa [Function.comp_def] using (hZ_law i).integral_comp hcont.aestronglyMeasurable
        have hval : ∫ ω, Real.exp (lam * W i ω) ∂P =
            Real.exp (-lam) * (√(1 - 2 * lam))⁻¹ := by
          rw [hpt, integral_const_mul, hc, integral_exp_sq_gaussianReal_std hlam_lt]
        have hsqrt_pos : 0 < √(1 - 2 * lam) := Real.sqrt_pos.mpr (by linarith)
        have hlog_eq : Real.log (Real.exp (-lam) * (√(1 - 2 * lam))⁻¹) =
            (1 / 2 : ℝ) * (-Real.log (1 - 2 * lam) - 2 * lam) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero hsqrt_pos.ne'), Real.log_exp,
            Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow (by linarith)]
          ring
        have hrem := Real.neg_log_one_sub_sub_le (x := 2 * lam) (by positivity) (by linarith)
        have hlog_le : Real.log (Real.exp (-lam) * (√(1 - 2 * lam))⁻¹) ≤
            lam ^ 2 / (1 - 2 * lam) := by
          rw [hlog_eq]
          have hden : 1 - 2 * lam ≠ 0 := by linarith
          calc (1 / 2 : ℝ) * (-Real.log (1 - 2 * lam) - 2 * lam)
              ≤ (1 / 2 : ℝ) * ((2 * lam) ^ 2 / (2 * (1 - 2 * lam))) :=
                mul_le_mul_of_nonneg_left hrem (by norm_num)
            _ = lam ^ 2 / (1 - 2 * lam) := by field_simp [hden]
        rw [hval]
        exact (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (inv_pos.mpr hsqrt_pos))
          (Real.exp_pos _)).mp (hlog_le.trans_eq (Real.log_exp _).symm)
      have hW_int : ∀ i, Integrable (W i) P := fun i ↦
        (((hZ_law i).memLp (memLp_id_gaussianReal 2)).integrable_sq).sub (integrable_const 1)
      have hM_int : Integrable M P := integrable_sup'_finset_of_integrable hne fun i _ ↦ hW_int i
      have hpt_exp : ∀ ω, Real.exp (lam * M ω) ≤ ∑ i : Fin n, Real.exp (lam * W i ω) := fun ω ↦ by
        obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ W i ω)
        rw [show M ω = W i₀ ω from heq]
        exact Finset.single_le_sum (f := fun i : Fin n ↦ Real.exp (lam * W i ω))
          (fun i _ ↦ (Real.exp_pos _).le) hi₀
      have hsum_int : Integrable (fun ω ↦ ∑ i : Fin n, Real.exp (lam * W i ω)) P :=
        integrable_finsetSum Finset.univ fun i _ ↦ hW_exp_int i
      have hM_exp_int : Integrable (fun ω ↦ Real.exp (lam * M ω)) P :=
        Integrable.mono' hsum_int (Real.continuous_exp.comp_aestronglyMeasurable
          (hM_int.aestronglyMeasurable.const_mul lam))
          (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (hpt_exp ω))
      have hjensen : Real.exp (lam * ∫ ω, M ω ∂P) ≤
          (n : ℝ) * Real.exp (lam ^ 2 / (1 - 2 * lam)) := calc
        Real.exp (lam * ∫ ω, M ω ∂P) ≤ ∫ ω, Real.exp (lam * M ω) ∂P :=
          exp_mul_integral_le hM_int lam hM_exp_int
        _ ≤ ∫ ω, ∑ i : Fin n, Real.exp (lam * W i ω) ∂P :=
          integral_mono hM_exp_int hsum_int hpt_exp
        _ = ∑ i : Fin n, ∫ ω, Real.exp (lam * W i ω) ∂P :=
          integral_finsetSum Finset.univ fun i _ ↦ hW_exp_int i
        _ ≤ ∑ _i : Fin n, Real.exp (lam ^ 2 / (1 - 2 * lam)) :=
          Finset.sum_le_sum fun i _ ↦ hW_mgf i
        _ = (n : ℝ) * Real.exp (lam ^ 2 / (1 - 2 * lam)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlog_le : lam * ∫ ω, M ω ∂P ≤ Real.log (n : ℝ) + lam ^ 2 / (1 - 2 * lam) := by
        have h := (Real.log_le_log_iff (Real.exp_pos _)
          (mul_pos hn_pos (Real.exp_pos _))).mpr hjensen
        rwa [Real.log_exp, Real.log_mul hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
      have hM_le : ∫ ω, M ω ∂P ≤ 2 * L + 2 * Real.log (n : ℝ) := by
        have h1 : Real.log (n : ℝ) = L ^ 2 := (Real.sq_sqrt hlog_pos.le).symm
        have hrhs : Real.log (n : ℝ) + lam ^ 2 / (1 - 2 * lam) =
            lam * (2 * L + 2 * Real.log (n : ℝ)) := by
          dsimp only [lam]; rw [h1]
          have hden : 2 * L + 1 ≠ 0 := by positivity
          field_simp [hden]; ring
        rw [hrhs] at hlog_le
        exact le_of_mul_le_mul_left hlog_le hlam_pos
      have hsup_eq : ∀ ω, Finset.univ.sup' hne (fun i ↦ (X i ω - θ i) ^ 2) =
          σ ^ 2 * (1 + M ω) := fun ω ↦ by
        obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ (X i ω - θ i) ^ 2)
        have hM_sup : M ω = W i₀ ω := by
          refine le_antisymm (Finset.sup'_le hne _ fun i _ ↦ ?_)
            (Finset.le_sup' (fun i ↦ W i ω) hi₀)
          have hle := heq ▸ Finset.le_sup' (fun j ↦ (X j ω - θ j) ^ 2) (Finset.mem_univ i)
          dsimp only [W, Z]
          have hdiv := div_le_div_of_nonneg_right hle (sq_nonneg σ)
          have h1 : (X i ω - θ i) ^ 2 / σ ^ 2 = ((X i ω - θ i) / σ) ^ 2 := by ring
          have h2 : (X i₀ ω - θ i₀) ^ 2 / σ ^ 2 = ((X i₀ ω - θ i₀) / σ) ^ 2 := by ring
          linarith
        rw [heq, hM_sup]; dsimp only [W, Z]; field_simp [hσ_pos.ne']; ring
      simp_rw [hsup_eq]
      rw [integral_const_mul, integral_add (integrable_const 1) hM_int, integral_const,
        probReal_univ, smul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg σ)

private lemma aemeasurable_sup'_abs_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    AEMeasurable (fun ω ↦ Finset.univ.sup' (fin_univ_nonempty hn) (fun i ↦ |X i ω - θ i|)) P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have heq : (fun ω ↦ Finset.univ.sup' (fin_univ_nonempty hn) (fun i ↦ |X i ω - θ i|)) =
      fun ω ↦ ⨆ i : Fin n, |X i ω - θ i| := by
    ext ω; exact Finset.sup'_univ_eq_ciSup (fun i ↦ |X i ω - θ i|)
  rw [heq]
  exact AEMeasurable.iSup fun i ↦
    continuous_abs.measurable.comp_aemeasurable ((hlaw i).aemeasurable.sub_const _)

private lemma hasDerivAt_neg_quad_mul_exp_sq {σ : ℝ} (hσ : 0 < σ) (a c t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(a + c * x ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)))
      (((a + c * t ^ 2) * t / σ ^ 2 - 2 * c * t) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(a + c * x ^ 2)) (-2 * c * t) t := by
    have h := (((hasDerivAt_pow 2 t).const_mul c).const_add a).neg
    convert h using 1; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * σ ^ 2)))
      ((-t / σ ^ 2) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := by
    have h := (((hasDerivAt_pow 2 t).neg.div_const (2 * σ ^ 2)).exp)
    convert h using 1
    simp only [Pi.neg_apply]
    have hσ_ne : σ ≠ 0 := hσ.ne'
    field_simp [hσ_ne]; ring
  convert h1.mul h2 using 1; ring

private lemma tendsto_exp_neg_sq_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
      fun t ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2) := by
    ext t; congr 1; ring
  rw [heq]
  exact Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
    (neg_neg_of_pos (inv_pos.mpr (by positivity))))

private lemma lintegral_sup'_pow_four_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫⁻ ω, ENNReal.ofReal
        ((Finset.univ.sup' (fin_univ_nonempty hn) (fun i ↦ |X i ω - θ i|)) ^ 4) ∂P ≤
      ENNReal.ofReal (8 * σ ^ 4 * (Real.log (2 * (n : ℝ)) + 1) ^ 2) := by
  have hne := fin_univ_nonempty hn
  let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' hne (fun i ↦ |X i ω - θ i|)
  have hM_nn : 0 ≤ᵐ[P] M := ae_of_all _ fun ω ↦
    (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |X i ω - θ i|) (Finset.mem_univ ⟨0, hn⟩))
  have hM_meas : AEMeasurable M P := aemeasurable_sup'_abs_sub hn θ hlaw
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hM0 : ∫⁻ ω, ENNReal.ofReal (M ω ^ 4) ∂P = 0 := by
      rw [lintegral_eq_zero_iff' (hM_meas.pow_const 4).ennreal_ofReal]
      filter_upwards [sup'_abs_ae_eq_zero hn θ hlaw] with ω hω
      simp [M, hω]
    simp [M, hM0]
  · have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasSubgaussianMGF (fun ω ↦ X i ω - θ i) (sigmaSq σ) P :=
      fun i _ ↦ hasSubgaussianMGF_sub_gaussian (hlaw i)
    have hsig : 0 < sigmaSq σ := sigmaSq_pos_iff.mpr hσ_pos.ne'
    have hlayer := lintegral_rpow_eq_lintegral_meas_le_mul P hM_nn hM_meas (p := 4) (by norm_num)
    simp_rw [show (4 : ℝ) - 1 = 3 from by norm_num, Real.rpow_ofNat] at hlayer
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
    let L := Real.log (2 * (n : ℝ))
    let t₀ := σ * √(2 * L)
    have ht₀_pos : 0 < t₀ := mul_pos hσ_pos (Real.sqrt_pos.mpr (by positivity))
    have ht₀_sq : t₀ ^ 2 = 2 * σ ^ 2 * L := by
      dsimp only [t₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsplit : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ M ω} * ENNReal.ofReal (t ^ 3) =
        (∫⁻ t in Set.Ioc 0 t₀, P {ω | t ≤ M ω} * ENNReal.ofReal (t ^ 3)) +
          ∫⁻ t in Set.Ioi t₀, P {ω | t ≤ M ω} * ENNReal.ofReal (t ^ 3) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀_pos.le,
        lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    have hpart1 : ∫⁻ t in Set.Ioc 0 t₀, P {ω | t ≤ M ω} * ENNReal.ofReal (t ^ 3) ≤
        ENNReal.ofReal (t₀ ^ 4 / 4) := by
      have hmono : ∫⁻ t in Set.Ioc 0 t₀, P {ω | t ≤ M ω} * ENNReal.ofReal (t ^ 3) ≤
          ∫⁻ t in Set.Ioc 0 t₀, ENNReal.ofReal (t ^ 3) := by
        refine lintegral_mono fun t ↦ ?_
        calc P {ω | t ≤ M ω} * ENNReal.ofReal (t ^ 3) ≤ 1 * ENNReal.ofReal (t ^ 3) := by
              gcongr; exact prob_le_one
          _ = ENNReal.ofReal (t ^ 3) := one_mul _
      have hint_eq :
          ∫⁻ t in Set.Ioc 0 t₀, ENNReal.ofReal (t ^ 3) = ENNReal.ofReal (t₀ ^ 4 / 4) := by
        have hint : ∫ t in (0 : ℝ)..t₀, t ^ 3 = t₀ ^ 4 / 4 := by rw [integral_pow]; norm_num
        rw [← hint, intervalIntegral.integral_of_le ht₀_pos.le,
          ofReal_integral_eq_lintegral_ofReal ((continuous_pow 3).intervalIntegrable 0 t₀).1
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ pow_nonneg ht.1.le 3)]
      exact hmono.trans_eq hint_eq
    have hpart2 : ∫⁻ t in Set.Ioi t₀, P {ω | t ≤ M ω} * ENNReal.ofReal (t ^ 3) ≤
        ENNReal.ofReal (2 * σ ^ 4 * (L + 1)) := by
      have htail : ∀ t ∈ Set.Ioi t₀, P {ω | t ≤ M ω} * ENNReal.ofReal (t ^ 3) ≤
          ENNReal.ofReal (2 * (n : ℝ) * (t ^ 3 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) :=
        fun t ht ↦ by
          have ht_nn : 0 ≤ t := ht₀_pos.le.trans (Set.mem_Ioi.mp ht).le
          have hm := measure_sup'_abs_ge_le_of_hasSubgaussianMGF hne hsub hsig ht_nn
          simp only [Finset.card_univ, Fintype.card_fin, coe_sigmaSq] at hm
          rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | t ≤ M ω}), ← Measure.real_def,
            ← ENNReal.ofReal_mul measureReal_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show 2 * (n : ℝ) * (t ^ 3 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
              2 * (n : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) * t ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right hm (pow_nonneg ht_nn 3)
      have hle_lin := setLIntegral_mono' (μ := volume) measurableSet_Ioi htail
      let g : ℝ → ℝ := fun t ↦ -(2 * σ ^ 4 + σ ^ 2 * t ^ 2) * Real.exp (-t ^ 2 / (2 * σ ^ 2))
      have hg_deriv : ∀ t ∈ Set.Ici t₀,
          HasDerivAt g (t ^ 3 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := fun t _ ↦ by
        convert hasDerivAt_neg_quad_mul_exp_sq hσ_pos (2 * σ ^ 4) (σ ^ 2) t using 1
        have hσ_ne : σ ≠ 0 := hσ_pos.ne'
        field_simp [hσ_ne]; ring
      have hg_lim : Tendsto g atTop (𝓝 0) := by
        have heq : g = fun t : ℝ ↦ -((2 * σ ^ 4) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) +
            σ ^ 2 * (|t| ^ (2 : ℝ) * Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2))) := by
          ext t; dsimp [g]
          rw [show -t ^ 2 / (2 * σ ^ 2) = -(2 * σ ^ 2)⁻¹ * t ^ 2 by ring, Real.rpow_two, sq_abs]
          ring
        rw [heq, ← neg_zero]
        refine Tendsto.neg ?_
        have hlim1 := tendsto_exp_neg_sq_atTop hσ_pos
        have hlim2 : Tendsto (fun t : ℝ ↦ |t| ^ (2 : ℝ) * Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2))
            atTop (𝓝 0) :=
          (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (inv_pos.mpr (by positivity)) 2).mono_left
            atTop_le_cocompact
        simpa using (hlim1.const_mul (2 * σ ^ 4)).add (hlim2.const_mul (σ ^ 2))
      have hnonneg : ∀ t ∈ Set.Ioi t₀, 0 ≤ t ^ 3 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
        fun t ht ↦ mul_nonneg (pow_nonneg (ht₀_pos.le.trans (Set.mem_Ioi.mp ht).le) 3)
          (Real.exp_pos _).le
      have hint_val := integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv hnonneg hg_lim
      have hint_on : IntegrableOn (fun t ↦ 2 * (n : ℝ) * (t ^ 3 * Real.exp (-t ^ 2 / (2 * σ ^ 2))))
          (Set.Ioi t₀) :=
        (integrableOn_Ioi_deriv_of_nonneg' hg_deriv hnonneg hg_lim).const_mul _
      have hint_eq : ∫⁻ t in Set.Ioi t₀,
          ENNReal.ofReal (2 * (n : ℝ) * (t ^ 3 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) =
          ENNReal.ofReal (2 * σ ^ 4 * (L + 1)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem
          measurableSet_Ioi fun t ht ↦ mul_nonneg (by positivity) (hnonneg t ht)),
          integral_const_mul, hint_val, zero_sub]
        dsimp only [g]
        rw [ht₀_sq, show -(2 * σ ^ 2 * L) / (2 * σ ^ 2) = -L by
          have hσ_ne : σ ≠ 0 := hσ_pos.ne'; field_simp [hσ_ne],
          Real.exp_neg, Real.exp_log (by positivity : 0 < 2 * (n : ℝ))]
        congr 1; field_simp [(Nat.cast_pos.mpr hn).ne']; ring
      exact hle_lin.trans_eq hint_eq
    calc ∫⁻ ω, ENNReal.ofReal (M ω ^ 4) ∂P
        = ENNReal.ofReal 4 * ((∫⁻ t in Set.Ioc 0 t₀, P {ω | t ≤ M ω} * ENNReal.ofReal (t ^ 3)) +
            ∫⁻ t in Set.Ioi t₀, P {ω | t ≤ M ω} * ENNReal.ofReal (t ^ 3)) := by
          rw [hlayer, hsplit]
      _ ≤ ENNReal.ofReal 4 *
            (ENNReal.ofReal (t₀ ^ 4 / 4) + ENNReal.ofReal (2 * σ ^ 4 * (L + 1))) := by
          gcongr
      _ = ENNReal.ofReal (t₀ ^ 4 + 8 * σ ^ 4 * (L + 1)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (8 * σ ^ 4 * (L + 1) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show t₀ ^ 4 = (t₀ ^ 2) ^ 2 by ring, ht₀_sq]
          nlinarith [sq_nonneg L, sq_nonneg (σ ^ 2)]

/-- Integrability of $(\max_i |X_i - \theta_i|)^4$ under Gaussian sequence marginals. -/
theorem integrable_sup'_pow_four_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    Integrable (fun ω ↦
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |X i ω - θ i|)) ^ 4) P := by
  let f : Ω → ℝ := fun ω ↦
    (Finset.univ.sup' (fin_univ_nonempty hn) (fun i ↦ |X i ω - θ i|)) ^ 4
  have hf_meas : AEStronglyMeasurable f P :=
    ((aemeasurable_sup'_abs_sub hn θ hlaw).pow_const 4).aestronglyMeasurable
  have hlin : ∫⁻ ω, ‖f ω‖ₑ ∂P < ⊤ := by
    have heq : (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω) := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg
        ((abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |X i ω - θ i|)
          (Finset.mem_univ ⟨0, hn⟩))) 4)]
    rw [heq]
    exact (lintegral_sup'_pow_four_sub_le hσ hn θ hlaw).trans_lt ENNReal.ofReal_lt_top
  exact ⟨hf_meas, hlin⟩

/-- Fourth-moment maximal inequality for Gaussian sequence noise:
$\mathbb{E}[(\max_i |X_i - \theta_i|)^4] \le 8 \sigma^4 (\log(2 n) + 1)^2$. -/
theorem integral_sup'_pow_four_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫ ω, (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |X i ω - θ i|)) ^ 4 ∂P ≤
      8 * σ ^ 4 * (Real.log (2 * (n : ℝ)) + 1) ^ 2 := by
  have hnn : ∀ ω, 0 ≤
      (Finset.univ.sup' (fin_univ_nonempty hn) (fun i ↦ |X i ω - θ i|)) ^ 4 := fun ω ↦
    pow_nonneg ((abs_nonneg _).trans
      (Finset.le_sup' (fun i ↦ |X i ω - θ i|) (Finset.mem_univ ⟨0, hn⟩))) 4
  have hlin := lintegral_sup'_pow_four_sub_le hσ hn θ hlaw
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sup'_pow_four_sub hσ hn θ hlaw)
    (ae_of_all _ hnn), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlin
  exact hlin

/-- Restricted second-moment layer-cake tail bound for Gaussian maxima on any measurable event
`E`: $\int_E (\max_i |X_i - \theta_i|)^2 dP \le t_0^2 P(E) + 4 n \sigma^2 \exp(-t_0^2 /
(2\sigma^2))$. -/
theorem integral_sup'_sq_sub_indicator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {E : Set Ω} (hE : MeasurableSet E) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∫ ω in E, (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |X i ω - θ i|)) ^ 2 ∂P ≤
      t₀ ^ 2 * P.real E + 4 * (n : ℝ) * σ ^ 2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) := by
  have hne := fin_univ_nonempty hn
  let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' hne (fun i ↦ |X i ω - θ i|)
  have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦
    (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |X i ω - θ i|) (Finset.mem_univ ⟨0, hn⟩))
  have hM_meas : AEMeasurable M (P.restrict E) := (aemeasurable_sup'_abs_sub hn θ hlaw).restrict
  have hM2_int : IntegrableOn (fun ω ↦ M ω ^ 2) E P := by
    have heq : (fun ω ↦ M ω ^ 2) = fun ω ↦ Finset.univ.sup' hne (fun i ↦ (X i ω - θ i) ^ 2) := by
      ext ω; obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ |X i ω - θ i|)
      refine le_antisymm ?_ (Finset.sup'_le hne _ fun i _ ↦ ?_)
      · change M ω ^ 2 ≤ _
        rw [show M ω = |X i₀ ω - θ i₀| from hmax, sq_abs]
        exact Finset.le_sup' (fun i ↦ (X i ω - θ i) ^ 2) hi₀
      · rw [← sq_abs (X i ω - θ i)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (Finset.le_sup' (fun j ↦ |X j ω - θ j|) (Finset.mem_univ i)) 2
    rw [heq]; exact (integrable_sup'_sq_sub hn θ hlaw).integrableOn
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hM0 : (fun ω ↦ M ω ^ 2) =ᵐ[P.restrict E] 0 := by
      filter_upwards [ae_restrict_of_ae (sup'_abs_ae_eq_zero hn θ hlaw)] with ω hω
      simp [M, hω]
    rw [integral_congr_ae hM0]
    simp [mul_nonneg (sq_nonneg t₀) measureReal_nonneg]
  · have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasSubgaussianMGF (fun ω ↦ X i ω - θ i) (sigmaSq σ) P :=
      fun i _ ↦ hasSubgaussianMGF_sub_gaussian (hlaw i)
    have hsig : 0 < sigmaSq σ := sigmaSq_pos_iff.mpr hσ_pos.ne'
    have hlayer := lintegral_rpow_eq_lintegral_meas_le_mul (P.restrict E)
      (ae_of_all _ hM_nn) hM_meas (p := 2) (by norm_num)
    simp_rw [show (2 : ℝ) - 1 = 1 from by norm_num, Real.rpow_one, Real.rpow_two] at hlayer
    have hsplit : ∫⁻ t in Set.Ioi (0 : ℝ), (P.restrict E) {ω | t ≤ M ω} * ENNReal.ofReal t =
        (∫⁻ t in Set.Ioc 0 t₀, (P.restrict E) {ω | t ≤ M ω} * ENNReal.ofReal t) +
          ∫⁻ t in Set.Ioi t₀, (P.restrict E) {ω | t ≤ M ω} * ENNReal.ofReal t := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀,
        lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    have hpart1 : ∫⁻ t in Set.Ioc 0 t₀, (P.restrict E) {ω | t ≤ M ω} * ENNReal.ofReal t ≤
        ENNReal.ofReal (t₀ ^ 2 / 2 * P.real E) := by
      have hle : ∫⁻ t in Set.Ioc 0 t₀, (P.restrict E) {ω | t ≤ M ω} * ENNReal.ofReal t ≤
          ∫⁻ t in Set.Ioc 0 t₀, P E * ENNReal.ofReal t := by
        refine lintegral_mono fun t ↦ mul_le_mul' ?_ le_rfl
        rw [Measure.restrict_apply' hE]
        exact measure_mono Set.inter_subset_right
      have hint_eq : ∫⁻ t in Set.Ioc 0 t₀, P E * ENNReal.ofReal t =
          ENNReal.ofReal (t₀ ^ 2 / 2 * P.real E) := by
        rw [lintegral_const_mul (P E) (by fun_prop)]
        have hint : ∫ t in (0 : ℝ)..t₀, t = t₀ ^ 2 / 2 := by simp
        rw [← ofReal_integral_eq_lintegral_ofReal (continuous_id'.intervalIntegrable 0 t₀).1
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ht.1.le),
          ← intervalIntegral.integral_of_le ht₀, hint,
          ← ENNReal.ofReal_toReal (measure_ne_top P E), ← Measure.real_def,
          ← ENNReal.ofReal_mul measureReal_nonneg]
        congr 1; ring
      exact hle.trans_eq hint_eq
    have hpart2 : ∫⁻ t in Set.Ioi t₀, (P.restrict E) {ω | t ≤ M ω} * ENNReal.ofReal t ≤
        ENNReal.ofReal (2 * (n : ℝ) * σ ^ 2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2))) := by
      have htail : ∀ t ∈ Set.Ioi t₀, (P.restrict E) {ω | t ≤ M ω} * ENNReal.ofReal t ≤
          ENNReal.ofReal (2 * (n : ℝ) * (t * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) :=
        fun t ht ↦ by
          have ht_nn : 0 ≤ t := ht₀.trans (Set.mem_Ioi.mp ht).le
          have hm := measure_sup'_abs_ge_le_of_hasSubgaussianMGF hne hsub hsig ht_nn
          simp only [Finset.card_univ, Fintype.card_fin, coe_sigmaSq] at hm
          calc (P.restrict E) {ω | t ≤ M ω} * ENNReal.ofReal t
              ≤ P {ω | t ≤ M ω} * ENNReal.ofReal t :=
                mul_le_mul' (Measure.restrict_le_self _) le_rfl
            _ = ENNReal.ofReal (P.real {ω | t ≤ M ω} * t) := by
                rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | t ≤ M ω}), ← Measure.real_def,
                  ← ENNReal.ofReal_mul measureReal_nonneg]
            _ ≤ ENNReal.ofReal (2 * (n : ℝ) * (t * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [show 2 * (n : ℝ) * (t * Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
                    2 * (n : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) * t by ring]
                exact mul_le_mul_of_nonneg_right hm ht_nn
      have hle_lin := setLIntegral_mono' (μ := volume) measurableSet_Ioi htail
      let g : ℝ → ℝ := fun t ↦ -σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))
      have hg_deriv : ∀ t ∈ Set.Ici t₀,
          HasDerivAt g (t * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := fun t _ ↦ by
        convert hasDerivAt_neg_quad_mul_exp_sq hσ_pos (σ ^ 2) 0 t using 1
        · simp [g]
        · field_simp [hσ_pos.ne']; ring
      have hg_lim : Tendsto g atTop (𝓝 0) := by
        simpa [g] using (tendsto_exp_neg_sq_atTop hσ_pos).const_mul (-σ ^ 2)
      have hnonneg : ∀ t ∈ Set.Ioi t₀, 0 ≤ t * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
        fun t ht ↦ mul_nonneg (ht₀.trans (Set.mem_Ioi.mp ht).le) (Real.exp_pos _).le
      have hint_val := integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv hnonneg hg_lim
      have hint_on : IntegrableOn (fun t ↦ 2 * (n : ℝ) * (t * Real.exp (-t ^ 2 / (2 * σ ^ 2))))
          (Set.Ioi t₀) :=
        (integrableOn_Ioi_deriv_of_nonneg' hg_deriv hnonneg hg_lim).const_mul _
      have hint_eq : ∫⁻ t in Set.Ioi t₀,
          ENNReal.ofReal (2 * (n : ℝ) * (t * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) =
          ENNReal.ofReal (2 * (n : ℝ) * σ ^ 2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem
          measurableSet_Ioi fun t ht ↦ mul_nonneg (by positivity) (hnonneg t ht)),
          integral_const_mul, hint_val, zero_sub]
        dsimp only [g]; congr 1; ring
      exact hle_lin.trans_eq hint_eq
    have hlin : ∫⁻ ω in E, ENNReal.ofReal (M ω ^ 2) ∂P ≤
        ENNReal.ofReal (t₀ ^ 2 * P.real E +
          4 * (n : ℝ) * σ ^ 2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2))) := calc
      ∫⁻ ω in E, ENNReal.ofReal (M ω ^ 2) ∂P
          = ENNReal.ofReal 2 *
              ((∫⁻ t in Set.Ioc 0 t₀, (P.restrict E) {ω | t ≤ M ω} * ENNReal.ofReal t) +
                ∫⁻ t in Set.Ioi t₀, (P.restrict E) {ω | t ≤ M ω} * ENNReal.ofReal t) := by
            rw [hlayer, hsplit]
        _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (t₀ ^ 2 / 2 * P.real E) +
              ENNReal.ofReal (2 * (n : ℝ) * σ ^ 2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)))) := by
            gcongr
        _ = ENNReal.ofReal (t₀ ^ 2 * P.real E +
              4 * (n : ℝ) * σ ^ 2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2))) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hM2_int (ae_of_all _ fun ω ↦ sq_nonneg (M ω)),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlin
    exact hlin

/-- Gaussian tail quadratic residual inequality for $Z \sim N(0, 1)$ and $u \ge 0$:
$\int_{(u, \infty)} (z - u)^2 \, dN(0, 1)(z) \le \mathbb{P}(Z > u)$. -/
theorem gaussian_tail_residual_sq_le {u : ℝ} (hu : 0 ≤ u) :
    ∫ z in Set.Ioi u, (z - u) ^ 2 ∂gaussianReal 0 1 ≤ (gaussianReal 0 1).real (Set.Ioi u) := by
  have hint_all : Integrable (fun z : ℝ ↦ (Set.Ioi u).indicator (fun z ↦ (z - u) ^ 2) z)
      (gaussianReal 0 1) :=
    (((memLp_id_gaussianReal 2).sub
      (memLp_const u)).integrable_sq).integrableOn.integrable_indicator measurableSet_Ioi
  have hmeas_lhs : ∫ z in Set.Ioi u, (z - u) ^ 2 ∂gaussianReal 0 1 =
      ∫ z in Set.Ioi u, gaussianPDFReal 0 1 z * (z - u) ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, ← Set.indicator_mul_right, ← integral_indicator measurableSet_Ioi]
  have hmeas_rhs : (gaussianReal 0 1).real (Set.Ioi u) =
      ∫ z in Set.Ioi u, gaussianPDFReal 0 1 z := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun z _ ↦
        gaussianPDFReal_nonneg _ _ _)]
  rw [hmeas_lhs, hmeas_rhs]
  let g : ℝ → ℝ := fun z ↦ -(z - u) * gaussianPDFReal 0 1 z
  have hg_deriv : ∀ z ∈ Set.Ici u,
      HasDerivAt g ((z * (z - u) - 1) * gaussianPDFReal 0 1 z) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun t ↦ -(t - u)) (-1) z := ((hasDerivAt_id z).sub_const u).neg
    have h2 : HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
      simpa [sub_zero, NNReal.coe_one, div_one] using
        TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z
    convert h1.mul h2 using 1; ring
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have heq : g = fun z ↦ -(z * gaussianPDFReal 0 1 z) + u * gaussianPDFReal 0 1 z := by
      ext z; dsimp [g]; ring
    rw [heq]
    have h1 := (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atTop_le_cocompact).neg
    have h2 : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
      rw [show gaussianPDFReal 0 1 = fun z ↦ (√(2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2)) from
        funext TauCeti.Probability.gaussianPDFReal_zero_one]
      have hq : Tendsto (fun z : ℝ ↦ -(z ^ 2 / 2)) atTop atBot :=
        tendsto_neg_atBot_iff.mpr ((tendsto_pow_atTop two_ne_zero).atTop_div_const
          (two_pos : (0 : ℝ) < 2))
      simpa using (Real.tendsto_exp_atBot.comp hq).const_mul (√(2 * π))⁻¹
    simpa using h1.add (h2.const_mul u)
  have hint_sq_vol : IntegrableOn (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (z - u) ^ 2)
      (Set.Ioi u) volume := by
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at hint_all
    simp_rw [smul_eq_mul, ← Set.indicator_mul_right,
      integrable_indicator_iff measurableSet_Ioi] at hint_all
    exact hint_all
  have hint_id_vol : IntegrableOn (fun z : ℝ ↦ gaussianPDFReal 0 1 z) (Set.Ioi u) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have h_pt : ∀ z ∈ Set.Ioi u,
      gaussianPDFReal 0 1 z * (z - u) ^ 2 ≤
        gaussianPDFReal 0 1 z + (z * (z - u) - 1) * gaussianPDFReal 0 1 z := fun z hz ↦ by
    have hprod : 0 ≤ u * (z - u) := mul_nonneg hu (sub_pos.mpr (Set.mem_Ioi.mp hz)).le
    have hle : (z - u) ^ 2 ≤ 1 + (z * (z - u) - 1) := by nlinarith
    calc gaussianPDFReal 0 1 z * (z - u) ^ 2
        ≤ gaussianPDFReal 0 1 z * (1 + (z * (z - u) - 1)) :=
          mul_le_mul_of_nonneg_left hle (gaussianPDFReal_nonneg _ _ _)
      _ = gaussianPDFReal 0 1 z + (z * (z - u) - 1) * gaussianPDFReal 0 1 z := by ring
  have hint_deriv_vol : IntegrableOn (fun z : ℝ ↦ (z * (z - u) - 1) * gaussianPDFReal 0 1 z)
      (Set.Ioi u) volume := by
    have hz2_int : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z * z ^ 2) volume := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero] at h
      simpa [smul_eq_mul] using h
    have hz1_int : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z * z) volume := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
      rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero] at h
      simpa [smul_eq_mul] using h
    have heq : (fun z : ℝ ↦ (z * (z - u) - 1) * gaussianPDFReal 0 1 z) =
        fun z ↦ gaussianPDFReal 0 1 z * z ^ 2 - u * (gaussianPDFReal 0 1 z * z) -
          gaussianPDFReal 0 1 z := by
      ext z; ring
    rw [heq]
    exact ((hz2_int.sub (hz1_int.const_mul u)).sub (integrable_gaussianPDFReal 0 1)).integrableOn
  have hderiv_val := integral_Ioi_of_hasDerivAt_of_tendsto' hg_deriv hint_deriv_vol hg_lim
  have hgu : g u = 0 := by simp [g]
  rw [hgu, sub_zero] at hderiv_val
  calc ∫ z in Set.Ioi u, gaussianPDFReal 0 1 z * (z - u) ^ 2
      ≤ ∫ z in Set.Ioi u, (gaussianPDFReal 0 1 z + (z * (z - u) - 1) * gaussianPDFReal 0 1 z) :=
        setIntegral_mono_on hint_sq_vol (hint_id_vol.add hint_deriv_vol) measurableSet_Ioi h_pt
    _ = (∫ z in Set.Ioi u, gaussianPDFReal 0 1 z) +
          ∫ z in Set.Ioi u, (z * (z - u) - 1) * gaussianPDFReal 0 1 z :=
        integral_add hint_id_vol hint_deriv_vol
    _ = ∫ z in Set.Ioi u, gaussianPDFReal 0 1 z := by rw [hderiv_val, add_zero]

end MaximalAndLayerCake

/-! ### 3. Empirical Rademacher Dudley Bound (`lemma-estimation-rademacher`) -/

section RademacherDudley

private lemma one_le_coveringNumber_toNat_of_nonempty {T : Type*} [PseudoMetricSpace T]
    {A : Set T} (hA : A.Nonempty) (hAfin : A.Finite) (r : ℝ≥0) :
    1 ≤ (Metric.coveringNumber r A).toNat := by
  have hpos : 0 < Metric.coveringNumber r A := Metric.coveringNumber_pos_iff.mpr hA
  have htop : Metric.coveringNumber r A ≠ ⊤ :=
    ((Metric.coveringNumber_le_encard_self A).trans_lt (Set.encard_lt_top_iff.mpr hAfin)).ne
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦
    hpos.ne' ((ENat.natCast_toNat htop).symm.trans (by simp [h0])))

private lemma le_absDudleyEntropyIntegral_of_nonempty {T : Type*} [PseudoMetricSpace T]
    {A : Set T} (hA : A.Nonempty) (hAfin : A.Finite) {b : ℝ} (hb : 0 ≤ b) :
    b ≤ absDudleyEntropyIntegral (2 * b) A := by
  rw [absDudleyEntropyIntegral_def]
  have hlog2 : (1 : ℝ) ≤ 2 * √(Real.log 2) := by
    have hexp : Real.exp 1 < (16 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
    have hlog16 : 1 < Real.log (16 : ℝ) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at hlog16
    have hsq : 1 ≤ 4 * Real.log 2 := by push_cast at hlog16; linarith
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(4 * Real.log 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * √(Real.log 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
            Real.sqrt_sq zero_le_two]
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) (2 * b),
      √(Real.log 2) ≤
        √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal t) A).toNat : ℝ))) :=
    fun t _ ↦ by
      refine Real.sqrt_le_sqrt (Real.log_le_log two_pos ?_)
      have h1 : (1 : ℝ) ≤ (Metric.coveringNumber (Real.toNNReal t) A).toNat :=
        Nat.one_le_cast.mpr (one_le_coveringNumber_toNat_of_nonempty hA hAfin _)
      linarith
  have hint_const : ∫ _t in Set.Ioc (0 : ℝ) (2 * b), √(Real.log 2) = 2 * b * √(Real.log 2) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), sub_zero, smul_eq_mul]
  have hint_int : IntegrableOn
      (fun ε ↦ √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))))
      (Set.Ioc 0 (2 * b)) := integrableOn_absDudleyEntropyIntegrand_of_finite hAfin (2 * b)
  calc b = b * 1 := (mul_one b).symm
    _ ≤ b * (2 * √(Real.log 2)) := mul_le_mul_of_nonneg_left hlog2 hb
    _ = 2 * b * √(Real.log 2) := by ring
    _ = ∫ _t in Set.Ioc (0 : ℝ) (2 * b), √(Real.log 2) := hint_const.symm
    _ ≤ ∫ t in Set.Ioc 0 (2 * b),
          √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal t) A).toNat : ℝ))) :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_int
          measurableSet_Ioc hpt

private lemma expect_abs_rademacher_le_of_bound {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hfb : ∀ i : Fin n, |f (x i)| ≤ b) :
    𝔼 ε : Fin n → ℤˣ, |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)| ≤ b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow : (n : ℝ) ^ (-1 / 2 : ℝ) = (√(n : ℝ))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
  have hpi := integral_pi_rademacherMeasure_eq_expect (κ := Fin n)
    (fun ω ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ω i * f (x i)|)
  let Z : (Fin n → ℝ) → ℝ := fun ω ↦ (n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ω i * f (x i)
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  have hμ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hZ_sub : HasSubgaussianMGF Z ⟨b ^ 2, sq_nonneg b⟩ μ := by
    have hcoord : ∀ i : Fin n, HasSubgaussianMGF (fun ω : Fin n → ℝ ↦ ω i) 1 μ := fun i ↦ by
      have hmp := (measurePreserving_eval
        (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).map_eq.symm
      exact (HasSubgaussianMGF.id_map_iff (measurable_pi_apply i).aemeasurable).mp
        (hmp ▸ hasSubgaussianMGF_id_rademacherMeasure)
    have hindep : iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) ↦ ω i) μ :=
      iIndepFun_pi (μ := fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) fun _ ↦
        aemeasurable_id
    have hind_scaled : iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) ↦
        ((n : ℝ) ^ (-1 / 2 : ℝ) * f (x i)) * ω i) μ :=
      hindep.comp (fun i y ↦ ((n : ℝ) ^ (-1 / 2 : ℝ) * f (x i)) * y) fun _ ↦
        measurable_const.mul measurable_id
    let c : Fin n → ℝ≥0 := fun i ↦ ⟨((n : ℝ) ^ (-1 / 2 : ℝ) * f (x i)) ^ 2, sq_nonneg _⟩
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind_scaled
      (c := fun i ↦ c i * 1) (s := Finset.univ) fun i _ ↦ (hcoord i).const_mul _
    have hc_le : (∑ i : Fin n, c i * 1 : ℝ≥0) ≤ ⟨b ^ 2, sq_nonneg b⟩ := by
      refine NNReal.coe_le_coe.mp ?_
      push_cast
      have hterm : ∀ i : Fin n, ((n : ℝ) ^ (-1 / 2 : ℝ) * f (x i)) ^ 2 ≤ (n : ℝ)⁻¹ * b ^ 2 :=
        fun i ↦ by
          rw [hrpow, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, ← sq_abs (f (x i))]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hfb i) 2)
            (inv_nonneg.mpr hn_pos.le)
      calc ∑ i : Fin n, ((n : ℝ) ^ (-1 / 2 : ℝ) * f (x i)) ^ 2 * 1
          ≤ ∑ _i : Fin n, (n : ℝ)⁻¹ * b ^ 2 := Finset.sum_le_sum fun i _ ↦ by simpa using hterm i
        _ = (n : ℝ) * ((n : ℝ)⁻¹ * b ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = b ^ 2 := by rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    refine (hsum.mono hc_le).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Z]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hZ_sq : ∫ ω, Z ω ^ 2 ∂μ ≤ b ^ 2 := (hZ_sub.integral_sq_le).trans_eq rfl
  have hZ_abs : ∫ ω, |Z ω| ∂μ ≤ b :=
    (integral_abs_le_sqrt_integral_sq (hZ_sub.memLp 2)).trans
      ((Real.sqrt_le_sqrt hZ_sq).trans_eq (Real.sqrt_sq hb))
  dsimp only at hpi
  convert hZ_abs using 1
  convert hpi.symm

/-- Rademacher Dudley entropy bound (`lemma-estimation-rademacher` in `supplement.tex:437-447`):
for any nonempty finite class $S$ uniformly bounded by $b \ge 0$ on $x$,
$\mathbb{E}_\varepsilon \sup_{f \in S} |n^{-1/2} \sum_{i=1}^n \varepsilon_i f(x_i)| \le
13 \int_0^{2 b} \sqrt{\log(2 N(t, S, L_n))} \, dt$. -/
theorem expect_sup_rademacher_le_dudley {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {S : Finset (ℝ → ℝ)} (hS : S.Nonempty) {b : ℝ} (hb : 0 ≤ b)
    (hSb : ∀ f ∈ S, ∀ i : Fin n, |f (x i)| ≤ b) :
    𝔼 ε : Fin n → ℤˣ,
        S.sup' hS (fun f ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) ≤
      13 * absDudleyEntropyIntegral (2 * b) (toEmpiricalL2 x '' (S : Set (ℝ → ℝ))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow : (n : ℝ) ^ (-1 / 2 : ℝ) = (√(n : ℝ))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
  rcases hS with ⟨f₀, hf₀⟩
  have hS' : S.Nonempty := ⟨f₀, hf₀⟩
  let S_l2 : Finset (EmpiricalL2 x) := S.map (toEmpiricalL2 x).toEmbedding
  have hS_l2 : S_l2.Nonempty := hS'.map
  let u₀ : EmpiricalL2 x := toEmpiricalL2 x f₀
  have hu₀ : u₀ ∈ S_l2 := Finset.mem_map.mpr ⟨f₀, hf₀, rfl⟩
  let Z : EmpiricalL2 x → (Fin n → ℝ) → ℝ :=
    fun u ↦ normalizedRademacherProcess x ((toEmpiricalL2 x).symm u)
  have hZ : IsSubgaussianIncrementProcess Z 1
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) :=
    isSubgaussianIncrementProcess_normalizedRademacherProcess x
  have hdiam : ∀ u ∈ S_l2, ∀ v ∈ S_l2, dist u v ≤ 2 * b := fun u hu v hv ↦ by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hv
    rw [Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, dist_toEmpiricalL2, empiricalL2Dist_def]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [empiricalExpectation_def, Fintype.card_fin]
    have hterm : ∀ i : Fin n, (f (x i) - g (x i)) ^ 2 ≤ (2 * b) ^ 2 := fun i ↦ by
      have habs : |f (x i) - g (x i)| ≤ 2 * b :=
        (abs_sub (f (x i)) (g (x i))).trans (by linarith [hSb f hf i, hSb g hg i])
      rw [← sq_abs (f (x i) - g (x i))]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (f (x i) - g (x i)) ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * b) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr hn_pos.le)
      _ = (2 * b) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hdud := hZ.integral_sup'_abs_sub_le_absDudleyEntropyIntegral hS_l2 hu₀ (by positivity) hdiam
  have hbr := integral_pi_rademacherMeasure_eq_expect (κ := Fin n)
    (fun ω ↦ S_l2.sup' hS_l2 (fun u ↦ |Z u ω - Z u₀ ω|))
  dsimp only at hbr
  have hS_img : (S_l2 : Set (EmpiricalL2 x)) = toEmpiricalL2 x '' (S : Set (ℝ → ℝ)) := by
    simp [S_l2]
  rw [NNReal.coe_one, mul_one, hS_img, hbr] at hdud
  have hdiff_eq : ∀ f : ℝ → ℝ, ∀ ε : Fin n → ℤˣ,
      |Z (toEmpiricalL2 x f) (fun i ↦ ((ε i : ℤ) : ℝ)) - Z u₀ (fun i ↦ ((ε i : ℤ) : ℝ))| =
        |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (x i) - f₀ (x i))| :=
    fun f ε ↦ by
      dsimp only [Z, u₀]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, normalizedRademacherProcess_def,
        normalizedRademacherProcess_def, Fintype.card_fin, hrpow, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsup_eq : ∀ ε : Fin n → ℤˣ,
      S_l2.sup' hS_l2 (fun u ↦ |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) -
          Z u₀ (fun i ↦ ((ε i : ℤ) : ℝ))|) =
        S.sup' hS' (fun f ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) *
          ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (x i) - f₀ (x i))|) := fun ε ↦ by
    refine le_antisymm (Finset.sup'_le hS_l2 _ fun u hu ↦ ?_) (Finset.sup'_le hS' _ fun f hf ↦ ?_)
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hu
      rw [Equiv.toEmbedding_apply, hdiff_eq f ε]
      exact Finset.le_sup' (f := fun g ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) *
        ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (g (x i) - f₀ (x i))|) hf
    · have hmem : toEmpiricalL2 x f ∈ S_l2 := Finset.mem_map.mpr ⟨f, hf, rfl⟩
      rw [← hdiff_eq f ε]
      exact Finset.le_sup' (s := S_l2)
        (f := fun u ↦ |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) - Z u₀ (fun i ↦ ((ε i : ℤ) : ℝ))|) hmem
  simp_rw [hsup_eq] at hdud
  have hpt_tri : ∀ ε : Fin n → ℤˣ,
      S.sup' hS' (fun f ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) ≤
      S.sup' hS' (fun f ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) *
        ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (x i) - f₀ (x i))|) +
      |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f₀ (x i)| := fun ε ↦ by
    refine Finset.sup'_le hS' _ fun f hf ↦ ?_
    have hsplit : (n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i) =
        (n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (x i) - f₀ (x i)) +
          (n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f₀ (x i) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|
        ≤ |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (x i) - f₀ (x i))| +
            |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f₀ (x i)| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ S.sup' hS' (fun g ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) *
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (g (x i) - f₀ (x i))|) +
            |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f₀ (x i)| :=
          add_le_add (Finset.le_sup' (f := fun g ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) *
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (g (x i) - f₀ (x i))|) hf) le_rfl
  have hf0_bound := expect_abs_rademacher_le_of_bound hn x hb (hSb f₀ hf₀)
  have hb_dud : b ≤ absDudleyEntropyIntegral (2 * b) (toEmpiricalL2 x '' (S : Set (ℝ → ℝ))) :=
    le_absDudleyEntropyIntegral_of_nonempty ((hS'.to_set).image _)
      ((S.finite_toSet).image _) hb
  have hdud' : 𝔼 ε : Fin n → ℤˣ, S.sup' hS' (fun f ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) *
      ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (x i) - f₀ (x i))|) ≤
      12 * absDudleyEntropyIntegral (2 * b) (toEmpiricalL2 x '' (S : Set (ℝ → ℝ))) := by
    convert hdud
  calc 𝔼 ε : Fin n → ℤˣ,
          S.sup' hS' (fun f ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|)
      ≤ 𝔼 ε : Fin n → ℤˣ,
          (S.sup' hS' (fun f ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) *
              ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (x i) - f₀ (x i))|) +
            |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f₀ (x i)|) :=
        Finset.expect_le_expect fun ε _ ↦ hpt_tri ε
    _ = (𝔼 ε : Fin n → ℤˣ, S.sup' hS' (fun f ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) *
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (x i) - f₀ (x i))|)) +
          (𝔼 ε : Fin n → ℤˣ, |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f₀ (x i)|) :=
        Finset.expect_add_distrib _ _ _
    _ ≤ 12 * absDudleyEntropyIntegral (2 * b) (toEmpiricalL2 x '' (S : Set (ℝ → ℝ))) +
          absDudleyEntropyIntegral (2 * b) (toEmpiricalL2 x '' (S : Set (ℝ → ℝ))) :=
        add_le_add hdud' (hf0_bound.trans hb_dud)
    _ = 13 * absDudleyEntropyIntegral (2 * b) (toEmpiricalL2 x '' (S : Set (ℝ → ℝ))) := by ring

/-- Refined Rademacher Dudley entropy bound with constant `12` when $0 \in S$. -/
theorem expect_sup_rademacher_le_dudley_of_zero_mem {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {S : Finset (ℝ → ℝ)} (h0 : 0 ∈ S) {b : ℝ} (hb : 0 ≤ b)
    (hSb : ∀ f ∈ S, ∀ i : Fin n, |f (x i)| ≤ b) :
    𝔼 ε : Fin n → ℤˣ,
        S.sup' ⟨0, h0⟩
          (fun f ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) ≤
      12 * absDudleyEntropyIntegral (2 * b) (toEmpiricalL2 x '' (S : Set (ℝ → ℝ))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiam : ∀ f ∈ S, ∀ g ∈ S, empiricalL2Dist x f g ≤ 2 * b := fun f hf g hg ↦ by
    rw [empiricalL2Dist_def]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [empiricalExpectation_def, Fintype.card_fin]
    have hterm : ∀ i : Fin n, (f (x i) - g (x i)) ^ 2 ≤ (2 * b) ^ 2 := fun i ↦ by
      have habs : |f (x i) - g (x i)| ≤ 2 * b :=
        (abs_sub (f (x i)) (g (x i))).trans (by linarith [hSb f hf i, hSb g hg i])
      rw [← sq_abs (f (x i) - g (x i))]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (f (x i) - g (x i)) ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * b) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr hn_pos.le)
      _ = (2 * b) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hch := expect_sup'_abs_rademacher_le_absDudleyEntropyIntegral x h0 (by positivity) hdiam
  rw [Fintype.card_fin] at hch
  have hsqrt_scale : √(n : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
    norm_num
  have hsup_eq : ∀ ε : Fin n → ℤˣ,
      S.sup' ⟨0, h0⟩ (fun f ↦ |(n : ℝ) ^ (-1 / 2 : ℝ) * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) =
        √(n : ℝ) * S.sup' ⟨0, h0⟩
          (fun f ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) := fun ε ↦ by
    rw [Finset.mul₀_sup' (Real.sqrt_nonneg (n : ℝ)) _ S ⟨0, h0⟩]
    refine Finset.sup'_congr ⟨0, h0⟩ rfl fun f _ ↦ ?_
    rw [← abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)), ← abs_mul, ← mul_assoc, hsqrt_scale]
  simp_rw [hsup_eq, ← Finset.mul_expect]
  have hch' : 𝔼 ε : Fin n → ℤˣ,
      S.sup' ⟨0, h0⟩ (fun f ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) ≤
      12 / √(n : ℝ) * absDudleyEntropyIntegral (2 * b) (toEmpiricalL2 x '' (S : Set (ℝ → ℝ))) := by
    convert hch
  refine (mul_le_mul_of_nonneg_left hch' (Real.sqrt_nonneg (n : ℝ))).trans_eq ?_
  have hsq_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  field_simp [hsq_ne]

end RademacherDudley

end Papers.arxiv_2205_00336
