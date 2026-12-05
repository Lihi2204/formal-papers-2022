module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Mishchenko, Francis Bach,
   Mathieu Even, Blake Woodworth, "Asynchronous SGD Beats Minibatch SGD Under Arbitrary Delays",
   arXiv:2206.07638, https://arxiv.org/abs/2206.07638. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07638.StronglyConvexDistance
public import Papers.arxiv_2206_07638.StronglyConvexLower

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Delay-Adaptive Smooth Strongly Convex Asynchronous SGD (Theorem 3.2)

Proves **Theorem 3.2 ( item )**:
the convergence guarantee for delay-adaptive Asynchronous SGD on `L`-smooth `μ`-strongly convex
objectives under arbitrary delays and delay-independent stochastic noise (`IsDelayIndependent`),
evaluated at the exponentially weighted average `stronglyConvexWeightedAvg (μ / 2) γ̂ x K`.

## Main declarations

- `Papers.arxiv_2206_07638.stronglyConvexWeightedAvg`: weighted iterate average `x̃_K`.
- `Papers.arxiv_2206_07638.stronglyConvexWeightedAvg_def`: defining formula for
  `stronglyConvexWeightedAvg`.
- `Papers.arxiv_2206_07638.smooth_strongly_convex_suboptimality_le`: smooth strongly convex
  suboptimality guarantee
  `151201 * (M * L * B^2 * exp (-K * μ / (4032 * M * L)) + σ^2 / (μ * K) * log (...))`.

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Section 4 & Appendix D.2, . and
  `\eqref{eq:def-strongly-convex-average}` (lines 434–442, 1009–1075): `stronglyConvexWeightedAvg`,
  `smooth_strongly_convex_suboptimality_le`.
-/

public section

open MeasureTheory ProbabilityTheory Finset BigOperators Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2206_07638

private theorem integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_fun s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem integrable_bdd_mul_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c f : α → ℝ} {B : ℝ} (hc_m : Measurable c) (hc_nn : ∀ a, 0 ≤ c a) (hc_le : ∀ a, c a ≤ B)
    (hf_int : Integrable f μ) :
    Integrable (fun a ↦ c a * f a) μ := by
  refine (hf_int.norm.const_mul B).mono' (hc_m.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn a)]
  exact mul_le_mul_of_nonneg_right (hc_le a) (abs_nonneg (f a))

private theorem sum_Icc_telescope_sub (f : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (f (k - 1) - f k) = f 0 - f K := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hK
  induction t with
  | zero => simp
  | succ t ih =>
    have hins : Finset.Icc 1 (1 + (t + 1)) = insert (1 + (t + 1)) (Finset.Icc 1 (1 + t)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega),
      show 1 + (t + 1) - 1 = 1 + t by omega]; ring

/-- Weighted average iterate `x̃_K = (∑_{k=1}^K γ̂_k P̂_k x_k) / (∑_{k=1}^K γ̂_k P̂_k)` from
`\eqref{eq:def-strongly-convex-average}` (`submission.tex` line 1061). -/
noncomputable def stronglyConvexWeightedAvg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (r : ℝ) (γHat : ℕ → ℝ) (x : ℕ → E) (K : ℕ) : E :=
  (∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k)⁻¹ •
    ∑ k ∈ Finset.Icc 1 K, (γHat k * hatWeight r γHat k) • x k

/-- Defining formula for `stronglyConvexWeightedAvg`. -/
theorem stronglyConvexWeightedAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (r : ℝ) (γHat : ℕ → ℝ) (x : ℕ → E) (K : ℕ) :
    stronglyConvexWeightedAvg r γHat x K =
      (∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k)⁻¹ •
        ∑ k ∈ Finset.Icc 1 K, (γHat k * hatWeight r γHat k) • x k := by
  unfold stronglyConvexWeightedAvg; rfl

private lemma stronglyConvexWeightedAvg_stronglyMeasurable {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) {γHat : Ω → ℕ → ℝ} {x : ℕ → Ω → E} (K : ℕ)
    (hγ : ∀ k ∈ Finset.Icc 1 K, Measurable (fun ω ↦ γHat ω k))
    (hx : ∀ k ∈ Finset.Icc 1 K, StronglyMeasurable (x k)) :
    StronglyMeasurable (fun ω ↦ stronglyConvexWeightedAvg r (γHat ω) (fun k ↦ x k ω) K) := by
  classical
  have hw_m : ∀ k ∈ Finset.Icc 1 K,
      Measurable (fun ω ↦ γHat ω k * hatWeight r (γHat ω) k) := fun k hk ↦ by
    refine (hγ k hk).mul ?_
    simp_rw [hatWeight_def]
    exact Real.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_sum _ fun j hj ↦ hγ j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk).2⟩)))
  have hsum_sm : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 K →
      StronglyMeasurable (fun ω ↦ ∑ k ∈ s, (γHat ω k * hatWeight r (γHat ω) k) • x k ω) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [stronglyMeasurable_const]
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      have hk_mem := hs (Finset.mem_insert_self k s)
      exact ((hw_m k hk_mem).stronglyMeasurable.smul (hx k hk_mem)).add
        (ih fun j hj ↦ hs (Finset.mem_insert_of_mem hj))
  have hfn : (fun ω ↦ stronglyConvexWeightedAvg r (γHat ω) (fun k ↦ x k ω) K) = fun ω ↦
      (∑ k ∈ Finset.Icc 1 K, γHat ω k * hatWeight r (γHat ω) k)⁻¹ •
        ∑ k ∈ Finset.Icc 1 K, (γHat ω k * hatWeight r (γHat ω) k) • x k ω := by
    ext ω; rw [stronglyConvexWeightedAvg_def]
  rw [hfn]
  exact (Finset.measurable_sum (Finset.Icc 1 K) hw_m).inv.stronglyMeasurable.smul
    (hsum_sm (Finset.Icc 1 K) le_rfl)

private lemma sub_le_inv_mul_weighted_sum_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} {xStar : E} {r : ℝ} {γHat : ℕ → ℝ} {x : ℕ → E}
    {K : ℕ} {D : ℝ} (hconv : ConvexOn ℝ Set.univ F) (hmin : IsMinOn F Set.univ xStar)
    (hγ_nn : ∀ k ∈ Finset.Icc 1 K, 0 ≤ γHat k)
    (hD_pos : 0 < D) (hD_le : D ≤ ∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k) :
    F (stronglyConvexWeightedAvg r γHat x K) - F xStar ≤
      D⁻¹ * ∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k * (F (x k) - F xStar) := by
  set S := ∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k
  have hS_pos : 0 < S := lt_of_lt_of_le hD_pos hD_le
  have hw_nn : ∀ k ∈ Finset.Icc 1 K, 0 ≤ S⁻¹ * (γHat k * hatWeight r γHat k) := fun k hk ↦
    mul_nonneg (inv_nonneg.mpr hS_pos.le) (mul_nonneg (hγ_nn k hk) (hatWeight_pos _ _ _).le)
  have hw_sum : ∑ k ∈ Finset.Icc 1 K, S⁻¹ * (γHat k * hatWeight r γHat k) = 1 := by
    rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS_pos.ne'
  have hjensen := hconv.map_sum_le (t := Finset.Icc 1 K)
    (w := fun k ↦ S⁻¹ * (γHat k * hatWeight r γHat k)) (p := x)
    hw_nn hw_sum (fun _ _ ↦ Set.mem_univ _)
  have havg_eq : stronglyConvexWeightedAvg r γHat x K =
      ∑ k ∈ Finset.Icc 1 K, (S⁻¹ * (γHat k * hatWeight r γHat k)) • x k := by
    rw [stronglyConvexWeightedAvg_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  rw [← havg_eq] at hjensen
  have hF_sub : F (stronglyConvexWeightedAvg r γHat x K) - F xStar ≤
      S⁻¹ * ∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k * (F (x k) - F xStar) := by
    have hrhs : ∑ k ∈ Finset.Icc 1 K, S⁻¹ * (γHat k * hatWeight r γHat k) * F (x k) - F xStar =
        S⁻¹ * ∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k * (F (x k) - F xStar) := by
      have h1 : F xStar = ∑ k ∈ Finset.Icc 1 K, S⁻¹ * (γHat k * hatWeight r γHat k) * F xStar := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      conv_lhs => rw [h1, ← Finset.sum_sub_distrib]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [smul_eq_mul] at hjensen
    linarith
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 K, γHat k * hatWeight r γHat k * (F (x k) - F xStar) :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg
      (mul_nonneg (hγ_nn k hk) (hatWeight_pos _ _ _).le) (sub_nonneg.mpr (hmin (Set.mem_univ _)))
  exact hF_sub.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hD_pos hD_le) hsum_nn)

private lemma strongConvexOn_inner_sub_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {gradF : E → E} {μ : ℝ} (hstrong : StrongConvexOn Set.univ μ F)
    (hgrad : ∀ x, HasFDerivAt F (innerSL ℝ (gradF x)) x) (x y : E) :
    F y - F x ≥ ⟪gradF x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 := by
  linarith [hstrong.add_inner_add_half_le_of_hasFDerivAt (hgrad x) y]

/-- **Theorem 3.2 ( item )**:
for an `L`-smooth `μ`-strongly convex objective `F` (`0 < μ ≤ L`, minimizer `xStar`,
`𝔼 ‖x_0 - x^*‖^2 ≤ B^2`, `3 * M ≤ K`, `0 < σ`), delay-adaptive Asynchronous SGD with
`stronglyConvexStepRule K L μ B σ` ensures for `x̃_K = stronglyConvexWeightedAvg (μ / 2) γ̂ x K`:
`𝔼[F(x̃_K) - F^*] ≤ 151201 * (M * L * B^2 * exp (-K * μ / (4032 * M * L))`
`+ σ^2 / (μ * K) * log (...))`.
(Following `submission.tex` `\eqref{eq:def-strongly-convex-average}` with positive weight exponent
`r = μ / 2` in place of the sign typo `-μ` on line 1039.) -/
theorem smooth_strongly_convex_suboptimality_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {L μ B : ℝ} {xStar : E} {K : ℕ}
    (hsmooth : TauCeti.HasLipschitzGrad L F S.gradF)
    (hstrong : StrongConvexOn Set.univ μ F)
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hB : 0 < B) (hσ : 0 < S.σ)
    (hmin : IsMinOn F Set.univ xStar) (hMK : 3 * M ≤ K)
    (hB_init : ∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P ≤ B ^ 2)
    (hstep : S.stepRule = stronglyConvexStepRule K L μ B S.σ) :
    Integrable (fun ω ↦
      F (stronglyConvexWeightedAvg (μ / 2) (S.γHat K ω) (fun k ↦ S.x k ω) K) - F xStar) P ∧
    ∫ ω, (F (stronglyConvexWeightedAvg (μ / 2) (S.γHat K ω) (fun k ↦ S.x k ω) K) - F xStar) ∂P ≤
      151201 * ((M : ℝ) * L * B ^ 2 * Real.exp (-(K : ℝ) * μ / (4032 * (M : ℝ) * L)) +
        S.σ ^ 2 / (μ * (K : ℝ)) *
          Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / S.σ ^ 2)) := by
  have hM1 : 1 ≤ M := NeZero.pos M
  have hK : 1 ≤ K := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hconv : ConvexOn ℝ Set.univ F := hstrong.convexOn fun _ ↦ by positivity
  set γm := stronglyConvexStepMax M K L μ B S.σ
  set r := μ / 2
  have hr0 : 0 ≤ r := by positivity
  have hrμ : r ≤ μ := by dsimp only [r]; linarith
  have hγm_pos : 0 < γm := stronglyConvexStepMax_pos hM1 hK hL hμ hB hσ
  have hγm_8ML : γm ≤ 1 / (8 * (M : ℝ) * L) := by
    dsimp only [γm]; rw [stronglyConvexStepMax_def]; exact min_le_left _ _
  have hγ_M : ∀ w n, S.stepRule w n ≤ (4 * (M : ℝ) * L)⁻¹ := fun w n ↦ by
    rw [hstep]
    refine (stronglyConvexStepRule_le K L μ B S.σ w n).2.2.1.trans ?_
    rw [one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hγ_4L : ∀ w n, S.stepRule w n ≤ 1 / (4 * L) := fun w n ↦
    (hγ_M w n).trans (by
      rw [one_div]
      exact inv_anti₀ (by positivity)
        (by have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1; nlinarith))
  set D := max ((K : ℝ) * γm / 42) ((γm / 7) * Real.exp ((K : ℝ) * μ * γm / 504))
  have hD_pos : 0 < D := lt_max_of_lt_left (by positivity)
  have hsum_D : ∀ ω, D ≤ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k :=
    fun ω ↦ by
      have hlow := strongly_convex_gammaP_lower_bound (S.worker ω) hMK hL hμ hμL hB hσ
        (r := r) le_rfl
      have heq1 : (fun k ↦
          hatStepSize (S.worker ω) K (stronglyConvexStepRule K L μ B S.σ (S.worker ω)) k) =
          S.γHat K ω := funext fun k ↦ by rw [S.γHat_def, hatStepSize_def, hstep]
      simpa only [heq1] using hlow
  have havg_sm : StronglyMeasurable
      (fun ω ↦ stronglyConvexWeightedAvg r (S.γHat K ω) (fun k ↦ S.x k ω) K) :=
    stronglyConvexWeightedAvg_stronglyMeasurable r K
      (fun k _ ↦ S.γHat_measurable K k) (fun k _ ↦ S.x_stronglyMeasurable k)
  obtain ⟨_, hdist_rhs_int, hdist_le⟩ :=
    strongly_convex_distance_term_le S hsmooth hL hμ hμL hB hσ hr0 hrμ hmin hK hstep
  have hW_m : ∀ k, Measurable (fun w : ℕ → Fin M ↦
      hatWeight r (hatStepSize w K (S.stepRule w)) k) := fun k ↦ by
    simp_rw [hatWeight_def]
    exact Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        S.toHetero.stepRule_hat_measurable K j))
  have hW_le : ∀ w, ∀ k ∈ Finset.Icc 1 K, hatWeight r (hatStepSize w K (S.stepRule w)) k ≤
      Real.exp (r * (K : ℝ) * S.stepBound) := fun w k hk ↦ by
    rw [hatWeight_def, Real.exp_le_exp]
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hsum : ∑ j ∈ Finset.Icc 1 k, hatStepSize w K (S.stepRule w) j ≤ (K : ℝ) * S.stepBound := by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.Icc 1 k) ↦
        show hatStepSize w K (S.stepRule w) j ≤ S.stepBound by
          rw [hatStepSize_def]; exact S.stepRule_le w _
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k + 1 - 1 ≤ K by omega))
        S.stepBound_nonneg)
    linarith [mul_le_mul_of_nonneg_left hsum hr0]
  let Bw := Real.exp (r * (K : ℝ) * S.stepBound)
  have hBw_nn : 0 ≤ Bw := (Real.exp_pos _).le
  have hγHat_eq : ∀ ω k, hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k = S.γHat K ω k :=
    fun ω k ↦ by rw [S.γHat_def, hatStepSize_def]
  have hP_eq : ∀ ω k, hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k =
      hatWeight r (S.γHat K ω) k := fun ω k ↦ by
    simp_rw [hatWeight_def, hγHat_eq ω]
  have hPγ_m : ∀ k, Measurable (fun ω ↦ S.γHat K ω k * hatWeight r (S.γHat K ω) k) := fun k ↦ by
    have hm : Measurable (fun ω ↦ hatWeight r (S.γHat K ω) k) := by
      rw [show (fun ω ↦ hatWeight r (S.γHat K ω) k) =
          (fun w ↦ hatWeight r (hatStepSize w K (S.stepRule w)) k) ∘ S.worker from
        funext fun ω ↦ (hP_eq ω k).symm]
      exact (hW_m k).comp S.worker_measurable
    exact (S.γHat_measurable K k).mul hm
  have hPγ_nn : ∀ k ω, 0 ≤ S.γHat K ω k * hatWeight r (S.γHat K ω) k := fun k ω ↦
    mul_nonneg (S.γHat_nonneg K ω k) (hatWeight_pos _ _ _).le
  have hPγ_le : ∀ k ∈ Finset.Icc 1 K, ∀ ω,
      S.γHat K ω k * hatWeight r (S.γHat K ω) k ≤ S.stepBound * Bw := fun k hk ω ↦
    mul_le_mul (S.γHat_le K ω k) (by rw [← hP_eq]; exact hW_le _ k hk)
      (hatWeight_pos _ _ _).le S.stepBound_nonneg
  have hF_sum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) P :=
    integrable_finset_sum_fun _ fun k hk ↦ integrable_bdd_mul_of_integrable (hPγ_m k)
      (hPγ_nn k) (hPγ_le k hk)
      (integrable_sub_of_hasLipschitzGrad hsmooth hmin (S.x_stronglyMeasurable k) (S.x_memLp k))
  have havg_int : Integrable
      (fun ω ↦ F (stronglyConvexWeightedAvg r (S.γHat K ω) (fun k ↦ S.x k ω) K) - F xStar) P := by
    refine (hF_sum_int.const_mul D⁻¹).mono'
      ((hsmooth.continuous.measurable.comp havg_sm.measurable).sub
        measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (Set.mem_univ _)))]
    exact sub_le_inv_mul_weighted_sum_of_convexOn hconv hmin (fun k _ ↦ S.γHat_nonneg K ω k)
      hD_pos (hsum_D ω)
  refine ⟨havg_int, ?_⟩
  let q : (ℕ → Fin M) → ℝ := fun w ↦
    (∑ k ∈ Finset.Icc 1 K,
      hatStepSize w K (S.stepRule w) k * hatWeight r (hatStepSize w K (S.stepRule w)) k)⁻¹
  have hS_pos_w : ∀ w, 0 < ∑ k ∈ Finset.Icc 1 K,
      hatStepSize w K (S.stepRule w) k * hatWeight r (hatStepSize w K (S.stepRule w)) k :=
    fun w ↦ by
      have hlow := strongly_convex_gammaP_lower_bound w hMK hL hμ hμL hB hσ (r := r) le_rfl
      have heq : (fun k ↦ hatStepSize w K (S.stepRule w) k) =
          fun k ↦ hatStepSize w K (stronglyConvexStepRule K L μ B S.σ w) k := by
        ext k; rw [hatStepSize_def, hatStepSize_def, hstep]
      have hD_le_w : D ≤ ∑ k ∈ Finset.Icc 1 K,
          hatStepSize w K (S.stepRule w) k * hatWeight r (hatStepSize w K (S.stepRule w)) k := by
        simpa only [← heq] using hlow
      exact lt_of_lt_of_le hD_pos hD_le_w
  have hS_D_w : ∀ w, D ≤ ∑ k ∈ Finset.Icc 1 K,
      hatStepSize w K (S.stepRule w) k * hatWeight r (hatStepSize w K (S.stepRule w)) k :=
    fun w ↦ by
      have hlow := strongly_convex_gammaP_lower_bound w hMK hL hμ hμL hB hσ (r := r) le_rfl
      have heq : (fun k ↦ hatStepSize w K (S.stepRule w) k) =
          fun k ↦ hatStepSize w K (stronglyConvexStepRule K L μ B S.σ w) k := by
        ext k; rw [hatStepSize_def, hatStepSize_def, hstep]
      simpa only [← heq] using hlow
  have hq_m : Measurable q :=
    Measurable.inv (Finset.measurable_sum _ fun k _ ↦
      (S.toHetero.stepRule_hat_measurable K k).mul (hW_m k))
  have hq_nn : ∀ w, 0 ≤ q w := fun w ↦ inv_nonneg.mpr (hS_pos_w w).le
  have hq_le : ∀ w, q w ≤ D⁻¹ := fun w ↦ inv_anti₀ hD_pos (hS_D_w w)
  have hq_cancel : ∀ ω, q (S.worker ω) *
      ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k = 1 := fun ω ↦ by
    dsimp only [q]
    simp_rw [hγHat_eq ω, hP_eq ω]
    exact inv_mul_cancel₀ (lt_of_lt_of_le hD_pos (hsum_D ω)).ne'
  obtain ⟨_, hqdist_rhs_int, hqdist_le⟩ := strongly_convex_distance_term_mul_le S hsmooth hL hμ
    hμL hB hσ hr0 hrμ hmin hK hstep hq_m hq_nn hq_le
  have honce : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦ q (S.worker ω) *
        hatWeight r (S.γHat K ω) k * ‖S.xHat K (k + 1) ω - xStar‖ ^ 2) P ∧
      Integrable (fun ω ↦ q (S.worker ω) *
        hatWeight r (S.γHat K ω) k * ‖S.xHat K k ω - xStar‖ ^ 2) P ∧
      Integrable (fun ω ↦ q (S.worker ω) *
        hatWeight r (S.γHat K ω) k * (S.γHat K ω k) ^ 2) P ∧
      Integrable (fun ω ↦ q (S.worker ω) *
        (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar))) P ∧
      Integrable (fun ω ↦ q (S.worker ω) *
        (S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2)) P ∧
      Integrable (fun ω ↦ q (S.worker ω) *
        (S.γHat K ω k * hatWeight r (S.γHat K ω) k)) P ∧
      (1 / 2 : ℝ) * ∫ ω, q (S.worker ω) *
          (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) ∂P ≤
        (∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k * ‖S.xHat K k ω - xStar‖ ^ 2 ∂P -
          ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k *
            ‖S.xHat K (k + 1) ω - xStar‖ ^ 2 ∂P) -
        r * ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k *
          (S.γHat K ω k * ‖S.xHat K k ω - xStar‖ ^ 2) ∂P +
        S.σ ^ 2 * ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k * (S.γHat K ω k) ^ 2 ∂P +
        (2 * L + μ) * ∫ ω, q (S.worker ω) *
          (S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P :=
    fun k hk ↦ by
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
      let ck : (ℕ → Fin M) → ℝ := fun w ↦ q w * hatWeight r (hatStepSize w K (S.stepRule w)) k
      have hck_m : Measurable ck := hq_m.mul (hW_m k)
      have hck_nn : ∀ w, 0 ≤ ck w := fun w ↦ mul_nonneg (hq_nn w) (hatWeight_pos _ _ _).le
      have hck_le : ∀ w, ck w ≤ D⁻¹ * Bw := fun w ↦
        mul_le_mul (hq_le w) (hW_le w k hk) (hatWeight_pos _ _ _).le (inv_nonneg.mpr hD_pos.le)
      obtain ⟨hnext_int, hcurr_int, hgrhs_int, hinf_int, hing_int, hbase⟩ :=
        S.integral_mul_norm_xHat_succ_sub_sq_le hk1 hkK xStar hck_m hck_nn hck_le
      have hck_eq : ∀ ω, ck (S.worker ω) = q (S.worker ω) * hatWeight r (S.γHat K ω) k :=
        fun ω ↦ by dsimp only [ck]; rw [hP_eq ω k]
      simp_rw [hck_eq] at hnext_int hcurr_int hgrhs_int hinf_int hing_int hbase
      have hqPγ_m : Measurable (fun ω ↦
          q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k)) :=
        (hq_m.comp S.worker_measurable).mul (hPγ_m k)
      have hqPγ_nn : ∀ ω, 0 ≤ q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k) :=
        fun ω ↦ mul_nonneg (hq_nn _) (hPγ_nn k ω)
      have hqPγ_le : ∀ ω,
          q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k) ≤
            D⁻¹ * (S.stepBound * Bw) := fun ω ↦
        mul_le_mul (hq_le _) (hPγ_le k hk ω) (hPγ_nn k ω) (inv_nonneg.mpr hD_pos.le)
      have hF_int : Integrable (fun ω ↦ q (S.worker ω) *
          (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar))) P :=
        (integrable_bdd_mul_of_integrable hqPγ_m hqPγ_nn hqPγ_le
          (integrable_sub_of_hasLipschitzGrad hsmooth hmin
            (S.x_stronglyMeasurable k) (S.x_memLp k))).congr
          (Filter.Eventually.of_forall fun ω ↦ by ring)
      have hPγ_int : Integrable (fun ω ↦
          q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k)) P :=
        (integrable_bdd_mul_of_integrable hqPγ_m hqPγ_nn hqPγ_le (integrable_const 1)).congr
          (Filter.Eventually.of_forall fun _ ↦ mul_one _)
      have hqW_m : Measurable (fun ω ↦ q (S.worker ω) * hatWeight r (S.γHat K ω) k) := by
        have hm : Measurable (fun ω ↦ hatWeight r (S.γHat K ω) k) := by
          rw [show (fun ω ↦ hatWeight r (S.γHat K ω) k) =
              (fun w ↦ hatWeight r (hatStepSize w K (S.stepRule w)) k) ∘ S.worker from
            funext fun ω ↦ (hP_eq ω k).symm]
          exact (hW_m k).comp S.worker_measurable
        exact (hq_m.comp S.worker_measurable).mul hm
      have hPγ2_int : Integrable (fun ω ↦
          q (S.worker ω) * hatWeight r (S.γHat K ω) k * (S.γHat K ω k) ^ 2) P := by
        have hsq_int : Integrable (fun ω ↦ (S.γHat K ω k) ^ 2) P :=
          (integrable_const (S.stepBound ^ 2)).mono'
            ((continuous_pow 2).measurable.comp
              (S.γHat_measurable K k)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (S.γHat_nonneg K ω k) (S.γHat_le K ω k) 2)
        exact integrable_bdd_mul_of_integrable hqW_m
          (fun ω ↦ mul_nonneg (hq_nn _) (hatWeight_pos _ _ _).le)
          (fun ω ↦ mul_le_mul (hq_le _) (by rw [← hP_eq]; exact hW_le _ k hk)
            (hatWeight_pos _ _ _).le (inv_nonneg.mpr hD_pos.le))
          hsq_int
      have hdiff_int : Integrable (fun ω ↦ q (S.worker ω) *
          (S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2)) P := by
        have hsq : Integrable (fun ω ↦ ‖S.x k ω - S.xHat K k ω‖ ^ 2) P := by
          have hL2 := (S.x_memLp k).sub (S.xHat_memLp hk1 hkK)
          exact ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).congr
            (Filter.Eventually.of_forall fun ω ↦ rfl)
        exact (integrable_bdd_mul_of_integrable hqPγ_m hqPγ_nn hqPγ_le hsq).congr
          (Filter.Eventually.of_forall fun ω ↦ by dsimp only; ring)
      have hxHat_sq_int : Integrable (fun ω ↦ q (S.worker ω) * hatWeight r (S.γHat K ω) k *
          (S.γHat K ω k * ‖S.xHat K k ω - xStar‖ ^ 2)) P := by
        have hsq : Integrable (fun ω ↦ ‖S.xHat K k ω - xStar‖ ^ 2) P := by
          have hL2 := (S.xHat_memLp hk1 hkK).sub (memLp_const xStar)
          exact ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).congr
            (Filter.Eventually.of_forall fun ω ↦ rfl)
        exact (integrable_bdd_mul_of_integrable hqPγ_m hqPγ_nn hqPγ_le hsq).congr
          (Filter.Eventually.of_forall fun ω ↦ by dsimp only; ring)
      have hgrhs_le : ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k * (S.γHat K ω k) ^ 2 *
            (‖S.gradF (S.x k ω)‖ ^ 2 + S.σ ^ 2) ∂P ≤
          (1 / 2 : ℝ) * ∫ ω, q (S.worker ω) *
            (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) ∂P +
            S.σ ^ 2 * ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k * (S.γHat K ω k) ^ 2 ∂P := by
        let g1 : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * (q (S.worker ω) *
          (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)))
        let g2 : Ω → ℝ := fun ω ↦ S.σ ^ 2 * (q (S.worker ω) *
          hatWeight r (S.γHat K ω) k * (S.γHat K ω k) ^ 2)
        have hg1_int : Integrable g1 P := hF_int.const_mul (1 / 2 : ℝ)
        have hg2_int : Integrable g2 P := hPγ2_int.const_mul (S.σ ^ 2)
        have hg12_int : Integrable (fun ω ↦ g1 ω + g2 ω) P := hg1_int.add hg2_int
        have hmono := integral_mono hgrhs_int hg12_int fun ω ↦ by
          have hsm := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin (S.x k ω)
          have hγ4L_ω : S.γHat K ω k ≤ 1 / (4 * L) := by rw [S.γHat_def]; exact hγ_4L _ _
          have hF_nn : 0 ≤ F (S.x k ω) - F xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
          have h2L : 2 * L * (S.γHat K ω k) ^ 2 ≤ (1 / 2 : ℝ) * S.γHat K ω k := by
            have hnn := S.γHat_nonneg K ω k
            have hm := mul_le_mul_of_nonneg_left hγ4L_ω (by positivity : 0 ≤ 2 * L * S.γHat K ω k)
            have hr : 2 * L * S.γHat K ω k * (1 / (4 * L)) = (1 / 2 : ℝ) * S.γHat K ω k := by
              field_simp [hL.ne']; ring
            nlinarith [hm, hr]
          have hqPpos := mul_nonneg (hq_nn (S.worker ω)) (hatWeight_pos r (S.γHat K ω) k).le
          have hpart1 : q (S.worker ω) * hatWeight r (S.γHat K ω) k * (S.γHat K ω k) ^ 2 *
                (‖S.gradF (S.x k ω)‖ ^ 2 + S.σ ^ 2) ≤
              q (S.worker ω) * hatWeight r (S.γHat K ω) k * (S.γHat K ω k) ^ 2 *
                  (2 * L * (F (S.x k ω) - F xStar)) + g2 ω := by
            dsimp only [g2]
            have hm := mul_le_mul_of_nonneg_left hsm (mul_nonneg hqPpos (sq_nonneg (S.γHat K ω k)))
            linarith only [hm]
          have hpart2 : q (S.worker ω) * hatWeight r (S.γHat K ω) k * (S.γHat K ω k) ^ 2 *
              (2 * L * (F (S.x k ω) - F xStar)) ≤ g1 ω := by
            dsimp only [g1]
            have hP_f := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2L hF_nn) hqPpos
            linarith only [hP_f]
          exact hpart1.trans (add_le_add hpart2 le_rfl)
        rw [integral_add (f := g1) (g := g2) hg1_int hg2_int] at hmono
        dsimp only [g1, g2] at hmono
        rwa [integral_const_mul, integral_const_mul] at hmono
      let c1 : (ℕ → Fin M) → ℝ := fun w ↦ ck w * hatStepSize w K (S.stepRule w) k
      have hc1_m : Measurable c1 := hck_m.mul (S.toHetero.stepRule_hat_measurable K k)
      have hc1_abs : ∀ w, |c1 w| ≤ (D⁻¹ * Bw) * S.stepBound := fun w ↦ by
        dsimp only [c1]
        rw [hatStepSize_def, abs_of_nonneg (mul_nonneg (hck_nn w) (S.stepRule_nonneg _ _))]
        exact mul_le_mul (hck_le w) (S.stepRule_le _ _) (S.stepRule_nonneg _ _)
          (mul_nonneg (inv_nonneg.mpr hD_pos.le) hBw_nn)
      obtain ⟨_, hinf_g_int, heq_g⟩ := S.integral_inner_g_x_sub_xHat_eq hk1 hkK
        hc1_m (mul_nonneg (mul_nonneg (inv_nonneg.mpr hD_pos.le) hBw_nn) S.stepBound_nonneg) hc1_abs
      have heq_c1 : ∀ ω, c1 (S.worker ω) =
          q (S.worker ω) * hatWeight r (S.γHat K ω) k * S.γHat K ω k := fun ω ↦ by
        dsimp only [c1, ck]; rw [hP_eq ω k, hγHat_eq ω k, mul_assoc]
      simp_rw [heq_c1] at hinf_g_int heq_g
      have hsc_mono :
          2 * ∫ ω, q (S.worker ω) *
              (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) ∂P +
            r * ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k *
              (S.γHat K ω k * ‖S.xHat K k ω - xStar‖ ^ 2) ∂P ≤
          2 * ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k * S.γHat K ω k *
              ⟪S.gradF (S.x k ω), S.x k ω - xStar⟫ ∂P +
            μ * ∫ ω, q (S.worker ω) *
              (S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P := by
        let l1 : Ω → ℝ := fun ω ↦ 2 * (q (S.worker ω) *
          (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)))
        let l2 : Ω → ℝ := fun ω ↦ r * (q (S.worker ω) * hatWeight r (S.γHat K ω) k *
          (S.γHat K ω k * ‖S.xHat K k ω - xStar‖ ^ 2))
        let r1 : Ω → ℝ := fun ω ↦ 2 * (q (S.worker ω) * hatWeight r (S.γHat K ω) k *
          S.γHat K ω k * ⟪S.gradF (S.x k ω), S.x k ω - xStar⟫)
        let r2 : Ω → ℝ := fun ω ↦ μ * (q (S.worker ω) *
          (S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2))
        have hl1_int : Integrable l1 P := hF_int.const_mul 2
        have hl2_int : Integrable l2 P := hxHat_sq_int.const_mul r
        have hl12_int : Integrable (fun ω ↦ l1 ω + l2 ω) P := hl1_int.add hl2_int
        have hr1_int : Integrable r1 P := hinf_int.const_mul 2
        have hr2_int : Integrable r2 P := hdiff_int.const_mul μ
        have hr12_int : Integrable (fun ω ↦ r1 ω + r2 ω) P := hr1_int.add hr2_int
        have hmono := integral_mono hl12_int hr12_int fun ω ↦ by
          have hsc := strongConvexOn_inner_sub_ge hstrong
            (fun y ↦ hsmooth.hasFDerivAt y) (S.x k ω) xStar
          have hinner_eq : ⟪S.gradF (S.x k ω), xStar - S.x k ω⟫ =
              -⟪S.gradF (S.x k ω), S.x k ω - xStar⟫ := by
            rw [show xStar - S.x k ω = -(S.x k ω - xStar) by abel, inner_neg_right]
          have hnorm_eq : ‖xStar - S.x k ω‖ ^ 2 = ‖S.x k ω - xStar‖ ^ 2 := by
            rw [show xStar - S.x k ω = -(S.x k ω - xStar) by abel, norm_neg]
          rw [hinner_eq, hnorm_eq] at hsc
          have htri : ‖S.xHat K k ω - xStar‖ ^ 2 ≤
              2 * ‖S.x k ω - S.xHat K k ω‖ ^ 2 + 2 * ‖S.x k ω - xStar‖ ^ 2 := by
            have h1 := norm_add_sq_le_two (-(S.x k ω - S.xHat K k ω)) (S.x k ω - xStar)
            have h2 : -(S.x k ω - S.xHat K k ω) + (S.x k ω - xStar) =
                S.xHat K k ω - xStar := by abel
            rw [h2, norm_neg] at h1
            exact h1
          have hpt_inner : 2 * (F (S.x k ω) - F xStar) + r * ‖S.xHat K k ω - xStar‖ ^ 2 ≤
              2 * ⟪S.gradF (S.x k ω), S.x k ω - xStar⟫ + μ * ‖S.x k ω - S.xHat K k ω‖ ^ 2 := by
            dsimp only [r]
            have h1 : (μ / 2) * ‖S.xHat K k ω - xStar‖ ^ 2 ≤
                μ * ‖S.x k ω - S.xHat K k ω‖ ^ 2 + μ * ‖S.x k ω - xStar‖ ^ 2 := by
              have hm := mul_le_mul_of_nonneg_left htri (div_nonneg hμ.le zero_le_two)
              linarith only [hm]
            linarith only [hsc, h1]
          have hmul := mul_le_mul_of_nonneg_left hpt_inner (hqPγ_nn ω)
          have hl_eq : q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k) *
              (2 * (F (S.x k ω) - F xStar) + r * ‖S.xHat K k ω - xStar‖ ^ 2) =
              l1 ω + l2 ω := by dsimp only [l1, l2]; ring
          have hr_eq : q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k) *
              (2 * ⟪S.gradF (S.x k ω), S.x k ω - xStar⟫ + μ * ‖S.x k ω - S.xHat K k ω‖ ^ 2) =
              r1 ω + r2 ω := by dsimp only [r1, r2]; ring
          exact hl_eq.symm.trans_le (hmul.trans_eq hr_eq)
        rw [integral_add (f := l1) (g := l2) hl1_int hl2_int,
          integral_add (f := r1) (g := r2) hr1_int hr2_int] at hmono
        dsimp only [l1, l2, r1, r2] at hmono
        rwa [integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const_mul] at hmono
      have hinf_g_le :
          2 * ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k * S.γHat K ω k *
              ⟪S.g k ω, S.x k ω - S.xHat K k ω⟫ ∂P ≤
          ∫ ω, q (S.worker ω) *
              (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) ∂P +
            2 * L * ∫ ω, q (S.worker ω) *
              (S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P := by
        let g1 : Ω → ℝ := fun ω ↦ q (S.worker ω) *
          (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar))
        let g2 : Ω → ℝ := fun ω ↦ 2 * L * (q (S.worker ω) *
          (S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2))
        have hg1_int : Integrable g1 P := hF_int
        have hg2_int : Integrable g2 P := hdiff_int.const_mul (2 * L)
        have hg12_int : Integrable (fun ω ↦ g1 ω + g2 ω) P := hg1_int.add hg2_int
        have hmono := integral_mono (hinf_g_int.const_mul 2) hg12_int fun ω ↦ by
          have hsm := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin (S.x k ω)
          have hcs : 2 * ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫ ≤
              (2 * L)⁻¹ * ‖S.gradF (S.x k ω)‖ ^ 2 + 2 * L * ‖S.x k ω - S.xHat K k ω‖ ^ 2 := by
            have hsq : 0 ≤ ‖S.gradF (S.x k ω) - (2 * L) • (S.x k ω - S.xHat K k ω)‖ ^ 2 :=
              sq_nonneg _
            rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
              inner_smul_right] at hsq
            have h1 := mul_le_mul_of_nonneg_left
              (show 2 * (2 * L) * ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫ ≤
                ‖S.gradF (S.x k ω)‖ ^ 2 + (2 * L) ^ 2 * ‖S.x k ω - S.xHat K k ω‖ ^ 2 by linarith)
              (inv_nonneg.mpr (by positivity : 0 ≤ 2 * L))
            have heq1 : (2 * L)⁻¹ * (2 * (2 * L) * ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫) =
                2 * ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫ := by field_simp [hL.ne']
            have heq2 : (2 * L)⁻¹ * (‖S.gradF (S.x k ω)‖ ^ 2 +
                (2 * L) ^ 2 * ‖S.x k ω - S.xHat K k ω‖ ^ 2) =
                (2 * L)⁻¹ * ‖S.gradF (S.x k ω)‖ ^ 2 + 2 * L * ‖S.x k ω - S.xHat K k ω‖ ^ 2 := by
              field_simp [hL.ne']
            linarith
          have hsm' : (2 * L)⁻¹ * ‖S.gradF (S.x k ω)‖ ^ 2 ≤ F (S.x k ω) - F xStar := by
            have hmul := mul_le_mul_of_nonneg_left hsm (inv_nonneg.mpr (by positivity : 0 ≤ 2 * L))
            have heq : (2 * L)⁻¹ * (2 * L * (F (S.x k ω) - F xStar)) = F (S.x k ω) - F xStar := by
              field_simp [hL.ne']
            linarith
          have hle_pt : 2 * ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫ ≤
              (F (S.x k ω) - F xStar) + 2 * L * ‖S.x k ω - S.xHat K k ω‖ ^ 2 :=
            hcs.trans (add_le_add hsm' le_rfl)
          have hmul := mul_le_mul_of_nonneg_left hle_pt (hqPγ_nn ω)
          have hr_eq : q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k) *
              ((F (S.x k ω) - F xStar) + 2 * L * ‖S.x k ω - S.xHat K k ω‖ ^ 2) =
              g1 ω + g2 ω := by dsimp only [g1, g2]; ring
          have hl_eq : 2 * (q (S.worker ω) * hatWeight r (S.γHat K ω) k * S.γHat K ω k *
              ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫) =
              q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k) *
                (2 * ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫) := by ring
          exact (hl_eq.symm ▸ hmul.trans_eq hr_eq :
            2 * (q (S.worker ω) * hatWeight r (S.γHat K ω) k * S.γHat K ω k *
              ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫) ≤ g1 ω + g2 ω)
        rw [integral_add (f := g1) (g := g2) hg1_int hg2_int] at hmono
        dsimp only [g1, g2] at hmono
        rw [integral_const_mul (2 * L)] at hmono
        rw [heq_g, ← integral_const_mul]
        exact hmono
      refine ⟨hnext_int, hcurr_int, hPγ2_int, hF_int, hdiff_int, hPγ_int, ?_⟩
      rw [add_mul (2 * L) μ]
      linarith [hbase, hgrhs_le, hsc_mono, hinf_g_le]
  have htele_step : ∀ k ∈ Finset.Icc 1 K,
      ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k * ‖S.xHat K k ω - xStar‖ ^ 2 ∂P -
        r * ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k *
          (S.γHat K ω k * ‖S.xHat K k ω - xStar‖ ^ 2) ∂P ≤
      ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) (k - 1) *
        ‖S.xHat K k ω - xStar‖ ^ 2 ∂P := fun k hk ↦ by
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    have hprev_int : Integrable (fun ω ↦ q (S.worker ω) *
        hatWeight r (S.γHat K ω) (k - 1) * ‖S.xHat K k ω - xStar‖ ^ 2) P := by
      have hWm_prev : Measurable (fun ω ↦ q (S.worker ω) * hatWeight r (S.γHat K ω) (k - 1)) := by
        refine (hq_m.comp S.worker_measurable).mul ?_
        simp_rw [hatWeight_def]
        exact Real.continuous_exp.measurable.comp
          (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ S.γHat_measurable K j))
      have hW_prev_le : ∀ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) (k - 1) ≤ D⁻¹ * Bw :=
        fun ω ↦ by
          refine mul_le_mul (hq_le _) ?_ (hatWeight_pos _ _ _).le (inv_nonneg.mpr hD_pos.le)
          rcases eq_or_ne (k - 1) 0 with hk0 | hkpos
          · rw [hk0, hatWeight_zero]
            exact Real.one_le_exp (mul_nonneg (mul_nonneg hr0 (Nat.cast_nonneg K))
              S.stepBound_nonneg)
          · rw [← hP_eq]
            exact hW_le _ (k - 1) (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hkpos, by omega⟩)
      exact integrable_bdd_mul_of_integrable hWm_prev
        (fun ω ↦ mul_nonneg (hq_nn _) (hatWeight_pos _ _ _).le) hW_prev_le
        ((memLp_two_iff_integrable_sq_norm
          ((S.xHat_stronglyMeasurable hk1 hkK).sub
            stronglyMeasurable_const).aestronglyMeasurable).mp
          ((S.xHat_memLp hk1 hkK).sub (memLp_const xStar)))
    have hxHat_sq_int : Integrable (fun ω ↦ q (S.worker ω) * hatWeight r (S.γHat K ω) k *
        (S.γHat K ω k * ‖S.xHat K k ω - xStar‖ ^ 2)) P := by
      have hsub := integrable_bdd_mul_of_integrable ((hq_m.comp S.worker_measurable).mul (hPγ_m k))
        (fun ω ↦ mul_nonneg (hq_nn _) (hPγ_nn k ω))
        (fun ω ↦ mul_le_mul (hq_le _) (hPγ_le k hk ω) (hPγ_nn k ω) (inv_nonneg.mpr hD_pos.le))
        ((memLp_two_iff_integrable_sq_norm
          ((S.xHat_stronglyMeasurable hk1 hkK).sub
            stronglyMeasurable_const).aestronglyMeasurable).mp
          ((S.xHat_memLp hk1 hkK).sub (memLp_const xStar)))
      exact hsub.congr (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply]; ring)
    let f1 : Ω → ℝ := fun ω ↦ q (S.worker ω) * hatWeight r (S.γHat K ω) k *
      ‖S.xHat K k ω - xStar‖ ^ 2
    let f2 : Ω → ℝ := fun ω ↦ r * (q (S.worker ω) * hatWeight r (S.γHat K ω) k *
      (S.γHat K ω k * ‖S.xHat K k ω - xStar‖ ^ 2))
    have hf1_int : Integrable f1 P := (honce k hk).2.1
    have hf2_int : Integrable f2 P := hxHat_sq_int.const_mul r
    have hf12_int : Integrable (fun ω ↦ f1 ω - f2 ω) P := hf1_int.sub hf2_int
    have hmono := integral_mono hf12_int hprev_int fun ω ↦ by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_sub_mul_hatWeight_le r (S.γHat K ω) hk1)
          (hq_nn (S.worker ω)))
        (sq_nonneg ‖S.xHat K k ω - xStar‖)
      have hrew1 : q (S.worker ω) * ((1 - r * S.γHat K ω k) * hatWeight r (S.γHat K ω) k) *
            ‖S.xHat K k ω - xStar‖ ^ 2 = f1 ω - f2 ω := by
        dsimp only [f1, f2]; ring
      exact hrew1 ▸ h1
    rw [integral_sub (f := f1) (g := f2) hf1_int hf2_int] at hmono
    dsimp only [f1, f2] at hmono
    rwa [integral_const_mul] at hmono
  have htel_sum : ∑ k ∈ Finset.Icc 1 K,
      (∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) (k - 1) * ‖S.xHat K k ω - xStar‖ ^ 2 ∂P -
        ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k * ‖S.xHat K (k + 1) ω - xStar‖ ^ 2 ∂P) ≤
      D⁻¹ * ∫ ω, ‖S.xHat K 1 ω - xStar‖ ^ 2 ∂P := by
    have heq := sum_Icc_telescope_sub
      (fun k ↦ ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k *
        ‖S.xHat K (k + 1) ω - xStar‖ ^ 2 ∂P) hK
    have hmatch : ∑ k ∈ Finset.Icc 1 K,
        (∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) (k - 1) * ‖S.xHat K k ω - xStar‖ ^ 2 ∂P -
          ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k *
            ‖S.xHat K (k + 1) ω - xStar‖ ^ 2 ∂P) =
        ∑ k ∈ Finset.Icc 1 K,
          (∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) (k - 1) *
              ‖S.xHat K (k - 1 + 1) ω - xStar‖ ^ 2 ∂P -
            ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k *
              ‖S.xHat K (k + 1) ω - xStar‖ ^ 2 ∂P) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]
    rw [hmatch, heq]
    simp only [hatWeight_zero, mul_one, zero_add]
    have hnn : 0 ≤ ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) K *
        ‖S.xHat K (K + 1) ω - xStar‖ ^ 2 ∂P :=
      integral_nonneg fun ω ↦
        mul_nonneg (mul_nonneg (hq_nn _) (hatWeight_pos _ _ _).le) (sq_nonneg _)
    have hx1_sq_int : Integrable (fun ω ↦ ‖S.xHat K 1 ω - xStar‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        ((S.xHat_stronglyMeasurable le_rfl hK).sub
          stronglyMeasurable_const).aestronglyMeasurable).mp
        ((S.xHat_memLp le_rfl hK).sub (memLp_const xStar))
    have hq1_int : Integrable (fun ω ↦ q (S.worker ω) * ‖S.xHat K 1 ω - xStar‖ ^ 2) P :=
      integrable_bdd_mul_of_integrable (hq_m.comp S.worker_measurable)
        (fun _ ↦ hq_nn _) (fun _ ↦ hq_le _) hx1_sq_int
    have hq1_le : ∫ ω, q (S.worker ω) * ‖S.xHat K 1 ω - xStar‖ ^ 2 ∂P ≤
        D⁻¹ * ∫ ω, ‖S.xHat K 1 ω - xStar‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      exact integral_mono hq1_int (hx1_sq_int.const_mul D⁻¹) fun ω ↦
        mul_le_mul_of_nonneg_right (hq_le _) (sq_nonneg _)
    linarith
  have hγsq_le : ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, q (S.worker ω) * hatWeight r (S.γHat K ω) k * (S.γHat K ω k) ^ 2 ∂P ≤ γm := by
    have hsum_int : Integrable (fun ω ↦
        ∑ k ∈ Finset.Icc 1 K, q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k)) P :=
      integrable_finset_sum_fun _ fun k hk ↦ (honce k hk).2.2.2.2.2.1
    rw [← integral_finset_sum_eq _ fun k hk ↦ (honce k hk).2.2.1]
    have hmono := integral_mono (integrable_finset_sum_fun _ fun k hk ↦ (honce k hk).2.2.1)
      (hsum_int.const_mul γm) fun ω ↦ by
        dsimp only; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hγ_le : S.γHat K ω k ≤ γm := by
          rw [S.γHat_def, hstep]; exact (stronglyConvexStepRule_le K L μ B S.σ _ _).2.1
        have hsq : (S.γHat K ω k) ^ 2 ≤ γm * S.γHat K ω k := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hγ_le (S.γHat_nonneg K ω k)
        have hqPpos := mul_nonneg (hq_nn (S.worker ω)) (hatWeight_pos r (S.γHat K ω) k).le
        exact (mul_le_mul_of_nonneg_left hsq hqPpos).trans_eq (by ring)
    have hconst1 : ∫ ω, γm * ∑ k ∈ Finset.Icc 1 K,
        q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k) ∂P = γm := by
      have h1 : ∀ ω, γm * ∑ k ∈ Finset.Icc 1 K,
          q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k) = γm := fun ω ↦ by
        rw [← Finset.mul_sum, hq_cancel ω, mul_one]
      simp_rw [h1, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact hmono.trans_eq hconst1
  obtain ⟨_, _, _, hxHat1_le⟩ :=
    expect_norm_xHat_one_sub_sq_le S hconv hsmooth hL hmin hK hγ_M
  have hinit_sq : ∫ ω, ‖S.xHat K 1 ω - xStar‖ ^ 2 ∂P ≤ B ^ 2 + S.σ ^ 2 * (M : ℝ) * γm ^ 2 := by
    have hstep1_le : ∫ ω, ∑ m : Fin M,
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 ∂P ≤ (M : ℝ) * γm ^ 2 := by
      have hsum_m_int : Integrable (fun ω ↦ ∑ m : Fin M,
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2) P :=
        integrable_finset_sum_fun _ fun m _ ↦
          (integrable_const (γm ^ 2)).mono'
            (((continuous_pow 2).measurable.comp
              (S.toHetero.stepRule_nextIter_measurable K 1 m)).comp
              S.worker_measurable).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), hstep]
              exact pow_le_pow_left₀ (stronglyConvexStepRule_nonneg K hL.le hμ.le hB.le hσ.le _ _)
                (stronglyConvexStepRule_le K L μ B S.σ _ _).2.1 2)
      have hmono := integral_mono hsum_m_int (integrable_const ((M : ℝ) * γm ^ 2)) fun ω ↦ by
        calc ∑ m : Fin M, (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2
            ≤ ∑ _m : Fin M, γm ^ 2 := Finset.sum_le_sum fun m _ ↦ by
              rw [hstep]
              exact pow_le_pow_left₀ (stronglyConvexStepRule_nonneg K hL.le hμ.le hB.le hσ.le _ _)
                (stronglyConvexStepRule_le K L μ B S.σ _ _).2.1 2
          _ = (M : ℝ) * γm ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
    exact hxHat1_le.trans
      ((add_le_add hB_init (mul_le_mul_of_nonneg_left hstep1_le (sq_nonneg S.σ))).trans_eq
        (by ring))
  let LHS_F : ℝ := ∫ ω, q (S.worker ω) * ∑ k ∈ Finset.Icc 1 K,
    S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar) ∂P
  let DIST_Q : ℝ := ∫ ω, q (S.worker ω) * (2 * L * ∑ k ∈ Finset.Icc 1 K,
    S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P
  have hsum_combine : (1 / 2 : ℝ) * LHS_F ≤
      D⁻¹ * (B ^ 2 + S.σ ^ 2 * (M : ℝ) * γm ^ 2) + S.σ ^ 2 * γm + (3 / 2 : ℝ) * DIST_Q := by
    have hsum_base := Finset.sum_le_sum fun k hk ↦ (honce k hk).2.2.2.2.2.2
    have hsum_tele := Finset.sum_le_sum htele_step
    have hlhs_base : ∑ k ∈ Finset.Icc 1 K, ∫ ω, q (S.worker ω) *
          (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) ∂P =
        LHS_F := by
      dsimp only [LHS_F]
      rw [← integral_finset_sum_eq _ fun k hk ↦ (honce k hk).2.2.2.1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [Finset.mul_sum]
    have hdiff_eq : (2 * L + μ) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, q (S.worker ω) *
          (S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P ≤
        (3 / 2 : ℝ) * DIST_Q := by
      have hsum_diff_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 K, ∫ ω, q (S.worker ω) *
          (S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P :=
        Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦
          mul_nonneg (hq_nn (S.worker ω)) (mul_nonneg (hPγ_nn k ω) (sq_nonneg _))
      have h2Lμ : 2 * L + μ ≤ 3 * L := by linarith
      have hrew : DIST_Q = (2 * L) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, q (S.worker ω) *
            (S.γHat K ω k * hatWeight r (S.γHat K ω) k *
              ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P := by
        dsimp only [DIST_Q]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew, integral_finset_sum_eq _ fun k hk ↦ (honce k hk).2.2.2.2.1]
      exact (mul_le_mul_of_nonneg_right h2Lμ hsum_diff_nn).trans_eq (by ring)
    have hsum_base' := hsum_base
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_base'
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_tele
    simp only [Finset.sum_sub_distrib] at htel_sum
    have hγσ := mul_le_mul_of_nonneg_left hγsq_le (sq_nonneg S.σ)
    have hinit_mul := mul_le_mul_of_nonneg_left hinit_sq (inv_nonneg.mpr hD_pos.le)
    rw [hlhs_base] at hsum_base'
    linarith only [hsum_base', hsum_tele, htel_sum, hinit_mul, hγσ, hdiff_eq]
  have hqdist_bound : DIST_Q ≤
      D⁻¹ * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 + B ^ 2 / 32) + S.σ ^ 2 * γm + (1 / 4) * LHS_F := by
    have hq_F_int : Integrable (fun ω ↦ q (S.worker ω) * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) P :=
      (integrable_finset_sum_fun _ fun k hk ↦ (honce k hk).2.2.2.1).congr
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only; rw [← Finset.mul_sum])
    have hx0_sq_int : Integrable (fun ω ↦ ‖S.x₀ ω - xStar‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        (S.x₀_stronglyMeasurable.sub stronglyMeasurable_const).aestronglyMeasurable).mp
        (S.x₀_memLp.sub (memLp_const xStar))
    have hconst_x0_int : Integrable (fun ω ↦ S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 +
        ‖S.x₀ ω - xStar‖ ^ 2 / 32) P := (integrable_const _).add (hx0_sq_int.div_const 32)
    have hq_cx0_int : Integrable (fun ω ↦ q (S.worker ω) *
        (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32)) P :=
      integrable_bdd_mul_of_integrable (hq_m.comp S.worker_measurable)
        (fun _ ↦ hq_nn _) (fun _ ↦ hq_le _) hconst_x0_int
    have hq_cx0_le : ∫ ω, q (S.worker ω) *
        (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) ∂P ≤
        D⁻¹ * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + B ^ 2 / 32) := by
      have h1 : ∫ ω, q (S.worker ω) *
          (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) ∂P ≤
          D⁻¹ * ∫ ω, (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) ∂P := by
        rw [← integral_const_mul]
        exact integral_mono hq_cx0_int (hconst_x0_int.const_mul D⁻¹) fun ω ↦
          mul_le_mul_of_nonneg_right (hq_le _) (by positivity)
      have h2 : ∫ ω, (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) ∂P ≤
          S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + B ^ 2 / 32 := by
        rw [integral_add (f := fun _ ↦ S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2)
            (integrable_const _) (hx0_sq_int.div_const 32),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div]
        linarith [hB_init]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hD_pos.le))
    have hrhs_split : (fun ω ↦ q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 +
          ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
          (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
          (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
            S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar))) =
        fun ω ↦ q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) +
          (S.σ ^ 2 * γm / 2 + (1 / 4) * (q (S.worker ω) * ∑ k ∈ Finset.Icc 1 K,
            S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar))) := by
      ext ω
      have hq1 := hq_cancel ω
      calc q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
            (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
            (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
              S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar))
          = q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) +
              ((S.σ ^ 2 * γm / 2) * (q (S.worker ω) *
                ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k) +
              (1 / 4) * (q (S.worker ω) * ∑ k ∈ Finset.Icc 1 K,
                S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar))) := by ring
        _ = _ := by rw [hq1, mul_one]
    have hint_rhs_split : ∫ ω, (q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 +
            ‖S.x₀ ω - xStar‖ ^ 2 / 32) +
          (S.σ ^ 2 * γm / 2 + (1 / 4) * (q (S.worker ω) * ∑ k ∈ Finset.Icc 1 K,
            S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)))) ∂P =
        ∫ ω, q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) ∂P +
          (S.σ ^ 2 * γm / 2 + (1 / 4) * LHS_F) := by
      let t2 : Ω → ℝ := fun ω ↦ S.σ ^ 2 * γm / 2 + (1 / 4 : ℝ) * (q (S.worker ω) *
        ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar))
      have ht2_int : Integrable t2 P := (integrable_const _).add (hq_F_int.const_mul _)
      rw [integral_add (f := fun ω ↦ q (S.worker ω) *
          (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32))
          (g := t2) hq_cx0_int ht2_int]
      congr 1
      dsimp only [t2, LHS_F]
      rw [integral_add (f := fun _ ↦ S.σ ^ 2 * γm / 2) (integrable_const _)
          (hq_F_int.const_mul _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hqdist_le' : DIST_Q ≤
        ∫ ω, (q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) +
          (S.σ ^ 2 * γm / 2 + (1 / 4) * (q (S.worker ω) * ∑ k ∈ Finset.Icc 1 K,
            S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)))) ∂P := by
      simpa only [← hrhs_split] using hqdist_le
    rw [hint_rhs_split] at hqdist_le'
    have hnn1 : 0 ≤ D⁻¹ * (S.σ ^ 2 * (M : ℝ) * γm ^ 2) := by positivity
    have hnn2 : 0 ≤ S.σ ^ 2 * γm := by positivity
    linarith [hqdist_le', hq_cx0_le, hnn1, hnn2]
  have hjensen_q : ∫ ω, (F (stronglyConvexWeightedAvg r (S.γHat K ω) (fun k ↦ S.x k ω) K) -
        F xStar) ∂P ≤ LHS_F := by
    have hq_F_int : Integrable (fun ω ↦ q (S.worker ω) * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) P :=
      (integrable_finset_sum_fun _ fun k hk ↦ (honce k hk).2.2.2.1).congr
        (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [← Finset.mul_sum])
    refine integral_mono havg_int hq_F_int fun ω ↦ ?_
    have hS_pos : 0 < ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k :=
      lt_of_lt_of_le hD_pos (hsum_D ω)
    have hpt := sub_le_inv_mul_weighted_sum_of_convexOn hconv hmin
      (x := fun k ↦ S.x k ω) (fun k _ ↦ S.γHat_nonneg K ω k) hS_pos le_rfl
    have hq_eq : (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k)⁻¹ =
        q (S.worker ω) := by
      dsimp only [q]; simp_rw [hγHat_eq ω, hP_eq ω]
    rw [hq_eq] at hpt
    exact hpt
  exact smooth_strongly_convex_algebra hL hμ hB hσ hMpos hKpos
    (by exact_mod_cast hMK) hγm_pos (stronglyConvexStepMax_def M K L μ B S.σ)
    rfl hD_pos hjensen_q hsum_combine hqdist_bound
where
  smooth_strongly_convex_algebra
      {LHS_F DIST_Q D γm μ L M_r K_r B σ avgSub : ℝ}
      (hL : 0 < L) (hμ : 0 < μ) (hB : 0 < B) (hσ : 0 < σ)
      (hMpos : 0 < M_r) (hKpos : 0 < K_r) (hMK : 3 * M_r ≤ K_r)
      (hγm_pos : 0 < γm)
      (hγm_eq : γm = min (1 / (8 * M_r * L))
        (504 * Real.log (Real.exp 1 + μ ^ 2 * K_r ^ 2 * B ^ 2 / σ ^ 2) / (μ * K_r)))
      (hD_eq : D = max (K_r * γm / 42) ((γm / 7) * Real.exp (K_r * μ * γm / 504)))
      (hD_pos : 0 < D)
      (hjensen : avgSub ≤ LHS_F)
      (hsum_combine : (1 / 2 : ℝ) * LHS_F ≤
        D⁻¹ * (B ^ 2 + σ ^ 2 * M_r * γm ^ 2) + σ ^ 2 * γm + (3 / 2 : ℝ) * DIST_Q)
      (hqdist_bound : DIST_Q ≤
        D⁻¹ * (σ ^ 2 * M_r * γm ^ 2 + B ^ 2 / 32) + σ ^ 2 * γm + (1 / 4 : ℝ) * LHS_F) :
      avgSub ≤ 151201 * (M_r * L * B ^ 2 * Real.exp (-K_r * μ / (4032 * M_r * L)) +
        σ ^ 2 / (μ * K_r) * Real.log (Real.exp 1 + μ ^ 2 * K_r ^ 2 * B ^ 2 / σ ^ 2)) := by
    have hdiv_step : avgSub ≤
        D⁻¹ * (9 * B ^ 2) + D⁻¹ * (20 * σ ^ 2 * M_r * γm ^ 2) + 20 * σ ^ 2 * γm := by
      have hB2_nn : 0 ≤ D⁻¹ * B ^ 2 := mul_nonneg (inv_nonneg.mpr hD_pos.le) (sq_nonneg B)
      have h18_le : (1 / 8 : ℝ) * LHS_F ≤
          (9 / 8 : ℝ) * (D⁻¹ * B ^ 2) + (5 / 2 : ℝ) * (D⁻¹ * (σ ^ 2 * M_r * γm ^ 2)) +
            (5 / 2 : ℝ) * (σ ^ 2 * γm) := by
        have hs1 : (1 / 2 : ℝ) * LHS_F ≤
            (D⁻¹ * B ^ 2) + (D⁻¹ * (σ ^ 2 * M_r * γm ^ 2)) + (σ ^ 2 * γm) +
              (3 / 2 : ℝ) * DIST_Q := by
          refine hsum_combine.trans_eq (by ring)
        have hs2 : DIST_Q ≤
            (D⁻¹ * (σ ^ 2 * M_r * γm ^ 2)) + (1 / 32 : ℝ) * (D⁻¹ * B ^ 2) +
              (σ ^ 2 * γm) + (1 / 4 : ℝ) * LHS_F := by
          refine hqdist_bound.trans_eq (by ring)
        linarith only [hs1, hs2, hB2_nn]
      have hLHS_le : LHS_F ≤ 9 * (D⁻¹ * B ^ 2) + 20 * (D⁻¹ * (σ ^ 2 * M_r * γm ^ 2)) +
          20 * (σ ^ 2 * γm) := by linarith only [h18_le]
      exact (hjensen.trans hLHS_le).trans_eq (by ring)
    set u : ℝ := Real.exp 1 + μ ^ 2 * K_r ^ 2 * B ^ 2 / σ ^ 2
    have hu_pos : 0 < u := by positivity
    have hlog_ge : 1 ≤ Real.log u := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (by positivity))
    have hD_lin : D⁻¹ * (20 * σ ^ 2 * M_r * γm ^ 2) ≤ 280 * σ ^ 2 * γm := by
      have hD_ge1 : K_r * γm / 42 ≤ D := by rw [hD_eq]; exact le_max_left _ _
      have hlin_pos : 0 < K_r * γm / 42 := by positivity
      have hinv_le : D⁻¹ ≤ 42 / (K_r * γm) := by
        have h := inv_anti₀ hlin_pos hD_ge1
        rwa [inv_div] at h
      calc D⁻¹ * (20 * σ ^ 2 * M_r * γm ^ 2)
          ≤ (42 / (K_r * γm)) * (20 * σ ^ 2 * M_r * γm ^ 2) :=
            mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = 840 * σ ^ 2 * γm * (M_r / K_r) := by
            field_simp [hKpos.ne', hγm_pos.ne']; ring
        _ ≤ 840 * σ ^ 2 * γm * (1 / 3) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ hKpos (by norm_num)]
            linarith only [hMK]
        _ = 280 * σ ^ 2 * γm := by ring
    have hσ_term : 300 * σ ^ 2 * γm ≤ 151200 * (σ ^ 2 / (μ * K_r) * Real.log u) := by
      have hγm_ub : γm ≤ 504 * Real.log u / (μ * K_r) := by
        rw [hγm_eq]; exact min_le_right _ _
      calc 300 * σ ^ 2 * γm
          ≤ 300 * σ ^ 2 * (504 * Real.log u / (μ * K_r)) :=
            mul_le_mul_of_nonneg_left hγm_ub (by positivity)
        _ = 151200 * (σ ^ 2 / (μ * K_r) * Real.log u) := by ring
    have hD_exp : D⁻¹ * (9 * B ^ 2) ≤ 63 * (B ^ 2 / γm) * Real.exp (-K_r * μ * γm / 504) := by
      have hD_ge2 : (γm / 7) * Real.exp (K_r * μ * γm / 504) ≤ D := by
        rw [hD_eq]; exact le_max_right _ _
      have hexp_pos : 0 < (γm / 7) * Real.exp (K_r * μ * γm / 504) := by positivity
      have hinv_le : D⁻¹ ≤ (7 / γm) * Real.exp (-K_r * μ * γm / 504) := by
        have h := inv_anti₀ hexp_pos hD_ge2
        have heq : ((γm / 7) * Real.exp (K_r * μ * γm / 504))⁻¹ =
            (7 / γm) * Real.exp (-K_r * μ * γm / 504) := by
          rw [mul_inv, inv_div, ← Real.exp_neg]; congr 2; ring
        exact h.trans_eq heq
      calc D⁻¹ * (9 * B ^ 2)
          ≤ ((7 / γm) * Real.exp (-K_r * μ * γm / 504)) * (9 * B ^ 2) :=
            mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = 63 * (B ^ 2 / γm) * Real.exp (-K_r * μ * γm / 504) := by ring
    have hB_term : 63 * (B ^ 2 / γm) * Real.exp (-K_r * μ * γm / 504) ≤
        504 * (M_r * L * B ^ 2 * Real.exp (-K_r * μ / (4032 * M_r * L))) +
          σ ^ 2 / (μ * K_r) * Real.log u := by
      rcases le_total (1 / (8 * M_r * L)) (504 * Real.log u / (μ * K_r)) with hle | hle
      · have hγm_case : γm = 1 / (8 * M_r * L) := by
          rw [hγm_eq]; exact min_eq_left hle
        have hleft : 63 * (B ^ 2 / γm) * Real.exp (-K_r * μ * γm / 504) =
            504 * (M_r * L * B ^ 2 * Real.exp (-K_r * μ / (4032 * M_r * L))) := by
          rw [hγm_case, div_eq_mul_inv, one_div, inv_inv]
          have heq_exp : -K_r * μ * (8 * M_r * L)⁻¹ / 504 =
              -K_r * μ / (4032 * M_r * L) := by ring
          rw [heq_exp]; ring
        have hpos_r : 0 ≤ σ ^ 2 / (μ * K_r) * Real.log u := by positivity
        linarith only [hleft, hpos_r]
      · have hγm_case : γm = 504 * Real.log u / (μ * K_r) := by
          rw [hγm_eq]; exact min_eq_right hle
        have hexp_eq : Real.exp (-K_r * μ * γm / 504) = u⁻¹ := by
          rw [hγm_case]
          have harg : -K_r * μ * (504 * Real.log u / (μ * K_r)) / 504 = -Real.log u := by
            field_simp [hKpos.ne', hμ.ne']
          rw [harg, Real.exp_neg, Real.exp_log hu_pos]
        have hu_inv : u⁻¹ ≤ σ ^ 2 / (μ ^ 2 * K_r ^ 2 * B ^ 2) := by
          have hle_u : μ ^ 2 * K_r ^ 2 * B ^ 2 / σ ^ 2 ≤ u := by
            dsimp only [u]; linarith only [(Real.exp_pos 1).le]
          have h := inv_anti₀ (by positivity : 0 < μ ^ 2 * K_r ^ 2 * B ^ 2 / σ ^ 2) hle_u
          rwa [inv_div] at h
        have hinv_γ : γm⁻¹ ≤ μ * K_r / 504 := by
          have h504 : 504 / (μ * K_r) ≤ γm := by
            rw [hγm_case]
            exact div_le_div_of_nonneg_right (by linarith only [hlog_ge]) (by positivity)
          have h := inv_anti₀ (by positivity : 0 < 504 / (μ * K_r)) h504
          rwa [inv_div] at h
        have hbound : 63 * (B ^ 2 / γm) * Real.exp (-K_r * μ * γm / 504) ≤
            (1 / 8 : ℝ) * (σ ^ 2 / (μ * K_r) * Real.log u) := by
          calc 63 * (B ^ 2 / γm) * Real.exp (-K_r * μ * γm / 504)
              = 63 * B ^ 2 * γm⁻¹ * u⁻¹ := by rw [hexp_eq, div_eq_mul_inv]; ring
            _ ≤ 63 * B ^ 2 * (μ * K_r / 504) * (σ ^ 2 / (μ ^ 2 * K_r ^ 2 * B ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hinv_γ (by positivity)) hu_inv
                  (by positivity) (by positivity)
            _ = (1 / 8 : ℝ) * (σ ^ 2 / (μ * K_r)) := by
                field_simp [hB.ne', hμ.ne', hKpos.ne', hσ.ne']; ring
            _ ≤ (1 / 8 : ℝ) * (σ ^ 2 / (μ * K_r) * Real.log u) := by
                have h1 := mul_le_mul_of_nonneg_left hlog_ge
                  (by positivity : 0 ≤ σ ^ 2 / (μ * K_r))
                linarith only [h1]
        have hpos_l : 0 ≤ 504 * (M_r * L * B ^ 2 *
            Real.exp (-K_r * μ / (4032 * M_r * L))) := by positivity
        have hpos_r : 0 ≤ σ ^ 2 / (μ * K_r) * Real.log u := by positivity
        linarith only [hbound, hpos_l, hpos_r]
    have hopt_nn : 0 ≤ M_r * L * B ^ 2 * Real.exp (-K_r * μ / (4032 * M_r * L)) := by
      positivity
    have hstat_nn : 0 ≤ σ ^ 2 / (μ * K_r) * Real.log u := by positivity
    linarith only [hdiv_step, hD_exp, hB_term, hD_lin, hσ_term, hopt_nn, hstat_nn]

end Papers.arxiv_2206_07638
