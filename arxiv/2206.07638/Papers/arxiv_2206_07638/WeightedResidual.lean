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

public import Papers.arxiv_2206_07638.SmoothConvex

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Exponential Weights, Strongly Convex Stepsizes, and Weighted Residuals

Defines exponential iterate weights `hatWeight`, delay-adaptive smooth strongly convex
stepsizes (`stronglyConvexStepMax`, `stronglyConvexStepRule`), and proves the weighted version of
Lemma 2 (`AsyncSGDModel.integral_mul_norm_sub_virtualIter_sq_le`) used in `SmoothStronglyConvex`.

## Main declarations

- `Papers.arxiv_2206_07638.hatWeight`: exponential iterate weight `exp (r * ∑_{j=1}^k γ̂_j)`.
- `Papers.arxiv_2206_07638.one_sub_mul_hatWeight_le`, `hatWeight_le_mul_exp`: weight telescoping
  and ratio-growth inequalities.
- `Papers.arxiv_2206_07638.stronglyConvexStepMax`: delay-independent strongly convex ceiling
  `min (1 / (8 * M * L)) (504 * log (e + μ^2 * K^2 * B^2 / σ^2) / (μ * K))`.
- `Papers.arxiv_2206_07638.stronglyConvexStepRule`: delay-adaptive strongly convex stepsize.
- `Papers.arxiv_2206_07638.AsyncSGDModel.integral_mul_norm_sub_virtualIter_sq_le`: weighted
  residual second-moment bound (weighted Lemma 2).

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Section 4 & Appendix D.2, . and
  `\eqref{eq:strongly-convex-def-gm}` (lines 434–442, 1014–1017, 1037–1047): `hatWeight`,
  `stronglyConvexStepMax`, `stronglyConvexStepRule`.
- Appendix B & D.2, Lemma 2 (, lines 592–595, 908–912):
  `AsyncSGDModel.integral_mul_norm_sub_virtualIter_sq_le`.
-/

public section

open MeasureTheory ProbabilityTheory Finset BigOperators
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

private theorem memLp_sum_fun {α ι F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {q : ENNReal} (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, MemLp (f i) q μ) :
    MemLp (fun a ↦ ∑ i ∈ s, f i a) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem memLp_bdd_smul {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure α} {q : ENNReal} {c : α → ℝ} {f : α → F} {B : ℝ}
    (hc_m : Measurable c) (hB : 0 ≤ B) (hc_abs : ∀ a, |c a| ≤ B)
    (hf_sm : StronglyMeasurable f) (hf_L2 : MemLp f q μ) :
    MemLp (fun a ↦ c a • f a) q μ := by
  refine (hf_L2.const_smul B).of_le (hc_m.stronglyMeasurable.smul hf_sm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hB]
  exact mul_le_mul_of_nonneg_right (hc_abs a) (norm_nonneg _)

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

/-! ### 1. Exponential weights and delay-adaptive strongly convex stepsizes -/

/-- Exponential iterate weight `P̂_k = exp (r * ∑_{j=1}^k γ̂_j)` (with `P̂_0 = 1`). -/
noncomputable def hatWeight (r : ℝ) (γHat : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.exp (r * ∑ j ∈ Finset.Icc 1 k, γHat j)

/-- Defining formula for `hatWeight`. -/
theorem hatWeight_def (r : ℝ) (γHat : ℕ → ℝ) (k : ℕ) :
    hatWeight r γHat k = Real.exp (r * ∑ j ∈ Finset.Icc 1 k, γHat j) := by
  unfold hatWeight; rfl

/-- At `k = 0`, `hatWeight r γHat 0 = 1`. -/
@[simp]
theorem hatWeight_zero (r : ℝ) (γHat : ℕ → ℝ) : hatWeight r γHat 0 = 1 := by
  rw [hatWeight_def]; simp

/-- Positivity of `hatWeight`. -/
theorem hatWeight_pos (r : ℝ) (γHat : ℕ → ℝ) (k : ℕ) : 0 < hatWeight r γHat k := by
  rw [hatWeight_def]; exact Real.exp_pos _

/-- Lower bound `1 ≤ hatWeight r γHat k` when `0 ≤ r` and `0 ≤ γHat j`. -/
theorem hatWeight_ge_one {r : ℝ} (hr : 0 ≤ r) {γHat : ℕ → ℝ} (hγ : ∀ j, 0 ≤ γHat j) (k : ℕ) :
    1 ≤ hatWeight r γHat k := by
  rw [hatWeight_def, Real.one_le_exp_iff]
  exact mul_nonneg hr (Finset.sum_nonneg fun j _ ↦ hγ j)

/-- One-step recurrence `hatWeight r γHat (k + 1) = hatWeight r γHat k * exp (r * γHat (k + 1))`. -/
theorem hatWeight_succ (r : ℝ) (γHat : ℕ → ℝ) (k : ℕ) :
    hatWeight r γHat (k + 1) = hatWeight r γHat k * Real.exp (r * γHat (k + 1)) := by
  rw [hatWeight_def, hatWeight_def]
  have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add, add_comm,
    Real.exp_add]

/-- Monotonicity of `hatWeight` when `0 ≤ r` and `0 ≤ γHat j`. -/
theorem hatWeight_mono {r : ℝ} (hr : 0 ≤ r) {γHat : ℕ → ℝ} (hγ : ∀ j, 0 ≤ γHat j)
    {j k : ℕ} (hjk : j ≤ k) : hatWeight r γHat j ≤ hatWeight r γHat k := by
  rw [hatWeight_def, hatWeight_def, Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ hγ i) hr
  intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega

/-- Telescoping bound `(1 - r * γHat k) * hatWeight r γHat k ≤ hatWeight r γHat (k - 1)`
for `k ≥ 1`. -/
theorem one_sub_mul_hatWeight_le (r : ℝ) (γHat : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (1 - r * γHat k) * hatWeight r γHat k ≤ hatWeight r γHat (k - 1) := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hexp : 1 - r * γHat k ≤ (Real.exp (r * γHat k))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(r * γHat k))]
  have hmul := mul_le_mul_of_nonneg_right hexp (hatWeight_pos r γHat k).le
  have hrhs : (Real.exp (r * γHat k))⁻¹ * hatWeight r γHat k = hatWeight r γHat (k - 1) := by
    conv_lhs => rw [hk_eq, hatWeight_succ, ← hk_eq]
    field_simp [(Real.exp_pos _).ne']
  exact hmul.trans_eq hrhs

/-- Ratio growth bound `hatWeight r γHat j ≤ hatWeight r γHat k * exp (r * γm * (j - k))`
for `k ≤ j` when `0 ≤ r` and `∀ i, γHat i ≤ γm`. -/
theorem hatWeight_le_mul_exp {r : ℝ} (hr : 0 ≤ r) {γHat : ℕ → ℝ} {γm : ℝ}
    (hγ : ∀ i, γHat i ≤ γm) {k j : ℕ} (hkj : k ≤ j) :
    hatWeight r γHat j ≤ hatWeight r γHat k * Real.exp (r * γm * ((j - k : ℕ) : ℝ)) := by
  rw [hatWeight_def, hatWeight_def, ← Real.exp_add, Real.exp_le_exp]
  have hsplit : ∑ i ∈ Finset.Icc 1 j, γHat i =
      ∑ i ∈ Finset.Icc 1 k, γHat i + ∑ i ∈ Finset.Icc (k + 1) j, γHat i := by
    have hunion : Finset.Icc 1 j = Finset.Icc 1 k ∪ Finset.Icc (k + 1) j := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union (Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_Icc] at ha hb; omega)]
  have htail : ∑ i ∈ Finset.Icc (k + 1) j, γHat i ≤ γm * ((j - k : ℕ) : ℝ) := by
    calc ∑ i ∈ Finset.Icc (k + 1) j, γHat i
        ≤ ∑ _i ∈ Finset.Icc (k + 1) j, γm := Finset.sum_le_sum fun i _ ↦ hγ i
      _ = ((Finset.Icc (k + 1) j).card : ℝ) * γm := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = γm * ((j - k : ℕ) : ℝ) := by
          rw [Nat.card_Icc, show j + 1 - (k + 1) = j - k by omega, mul_comm]
  rw [hsplit, mul_add]
  linarith [mul_le_mul_of_nonneg_left htail hr]

/-- Delay-independent stepsize ceiling `γ_max` for smooth strongly convex Asynchronous SGD:
`min (1 / (8 * M * L)) (504 * log (e + μ^2 * K^2 * B^2 / σ^2) / (μ * K))`. -/
noncomputable def stronglyConvexStepMax (M K : ℕ) (L μ B σ : ℝ) : ℝ :=
  min (1 / (8 * (M : ℝ) * L))
    (504 * Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2) / (μ * (K : ℝ)))

/-- Defining formula for `stronglyConvexStepMax`. -/
theorem stronglyConvexStepMax_def (M K : ℕ) (L μ B σ : ℝ) :
    stronglyConvexStepMax M K L μ B σ =
      min (1 / (8 * (M : ℝ) * L))
        (504 * Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2) / (μ * (K : ℝ))) := by
  unfold stronglyConvexStepMax; rfl

/-- Positivity of `stronglyConvexStepMax` for `1 ≤ M`, `1 ≤ K`, `0 < L`, `0 < μ`, `0 < B`,
`0 < σ`. -/
theorem stronglyConvexStepMax_pos {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    {L μ B σ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hB : 0 < B) (hσ : 0 < σ) :
    0 < stronglyConvexStepMax M K L μ B σ := by
  rw [stronglyConvexStepMax_def]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlog : 1 ≤ Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2) :=
          Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (by positivity))
  exact lt_min (by positivity) (by positivity)

/-- Nonnegativity of `stronglyConvexStepMax` for `0 ≤ L`, `0 ≤ μ`, `0 ≤ B`, `0 ≤ σ`. -/
theorem stronglyConvexStepMax_nonneg (M K : ℕ) {L μ B σ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (_hB : 0 ≤ B) (_hσ : 0 ≤ σ) :
    0 ≤ stronglyConvexStepMax M K L μ B σ := by
  rw [stronglyConvexStepMax_def]
  have hlog : 0 ≤ Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2) :=
    Real.log_nonneg ((Real.one_le_exp zero_le_one).trans (le_add_of_nonneg_right (by positivity)))
  exact le_min (by positivity) (by positivity)

/-- Delay-adaptive stepsize rule for smooth strongly convex Asynchronous SGD:
`min (exp (-μ * τ_K(k) / (4 * M * L)) / (4 * L * τ_K(k))) (stronglyConvexStepMax M K L μ B σ)`. -/
noncomputable def stronglyConvexStepRule {M : ℕ} [NeZero M] (K : ℕ) (L μ B σ : ℝ)
    (w : ℕ → Fin M) (k : ℕ) : ℝ :=
  min (Real.exp (-μ * (truncDelay w K k : ℝ) / (4 * (M : ℝ) * L)) /
      (4 * L * (truncDelay w K k : ℝ)))
    (stronglyConvexStepMax M K L μ B σ)

/-- Defining formula for `stronglyConvexStepRule`. -/
theorem stronglyConvexStepRule_def {M : ℕ} [NeZero M] (K : ℕ) (L μ B σ : ℝ)
    (w : ℕ → Fin M) (k : ℕ) :
    stronglyConvexStepRule K L μ B σ w k =
      min (Real.exp (-μ * (truncDelay w K k : ℝ) / (4 * (M : ℝ) * L)) /
          (4 * L * (truncDelay w K k : ℝ)))
        (stronglyConvexStepMax M K L μ B σ) := by
  unfold stronglyConvexStepRule; rfl

/-- Measurability of `w ↦ stronglyConvexStepRule K L μ B σ w k`. -/
theorem stronglyConvexStepRule_measurable {M : ℕ} [NeZero M] (K : ℕ) (L μ B σ : ℝ) (k : ℕ) :
    Measurable (fun w : ℕ → Fin M ↦ stronglyConvexStepRule K L μ B σ w k) := by
  have hτ : Measurable (fun w : ℕ → Fin M ↦ (truncDelay w K k : ℝ)) :=
    (measurable_of_countable fun n : ℕ ↦ (n : ℝ)).comp (truncDelay_comp_measurable K k)
  rw [funext fun w ↦ stronglyConvexStepRule_def K L μ B σ w k]
  have hnum : Measurable (fun w : ℕ → Fin M ↦
      Real.exp (-μ * (truncDelay w K k : ℝ) / (4 * (M : ℝ) * L))) :=
    Real.continuous_exp.measurable.comp ((measurable_const.mul hτ).div_const _)
  exact (hnum.div (measurable_const.mul hτ)).min measurable_const

/-- Nonnegativity of `stronglyConvexStepRule` for `0 ≤ L`, `0 ≤ μ`, `0 ≤ B`, `0 ≤ σ`. -/
theorem stronglyConvexStepRule_nonneg {M : ℕ} [NeZero M] (K : ℕ) {L μ B σ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (w : ℕ → Fin M) (k : ℕ) :
    0 ≤ stronglyConvexStepRule K L μ B σ w k := by
  rw [stronglyConvexStepRule_def]
  exact le_min (div_nonneg (Real.exp_pos _).le (by positivity))
    (stronglyConvexStepMax_nonneg M K hL hμ hB hσ)

/-- Upper bounds on `stronglyConvexStepRule`. -/
theorem stronglyConvexStepRule_le {M : ℕ} [NeZero M] (K : ℕ) (L μ B σ : ℝ)
    (w : ℕ → Fin M) (k : ℕ) :
    stronglyConvexStepRule K L μ B σ w k ≤
      Real.exp (-μ * (truncDelay w K k : ℝ) / (4 * (M : ℝ) * L)) /
        (4 * L * (truncDelay w K k : ℝ)) ∧
    stronglyConvexStepRule K L μ B σ w k ≤ stronglyConvexStepMax M K L μ B σ ∧
    stronglyConvexStepRule K L μ B σ w k ≤ 1 / (8 * (M : ℝ) * L) ∧
    stronglyConvexStepRule K L μ B σ w k ≤
      504 * Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / σ ^ 2) / (μ * (K : ℝ)) := by
  rw [stronglyConvexStepRule_def, stronglyConvexStepMax_def]
  exact ⟨min_le_left _ _, min_le_right _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-! ### 2. Weighted residual second-moment bound (weighted Lemma 2) -/

section WeightedResidual

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]

private theorem integral_mul_norm_sum_inflight_noise_sq_le
    (S : AsyncSGDModel Ω Ξ E P M) {K k : ℕ} (hk1 : 1 ≤ k)
    {c : (ℕ → Fin M) → ℝ} {Bc : ℝ}
    (hc_m : Measurable c) (hc_nn : ∀ w, 0 ≤ c w) (hc_le : ∀ w, c w ≤ Bc) :
    Integrable (fun ω ↦ c (S.worker ω) *
      ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradF (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2) P ∧
    Integrable (fun ω ↦ c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2) P ∧
    ∫ ω, c (S.worker ω) *
      ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradF (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2 ∂P ≤
      ∫ ω, c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2 ∂P := by
  classical
  have hBc : 0 ≤ Bc := (hc_nn (fun _ ↦ ⟨0, NeZero.pos M⟩)).trans (hc_le _)
  let θ : Fin M → Ω → E := fun m ω ↦
    (if S.worker ω k ≠ m then S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) else 0) •
      (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
          S.ξ (prevIter (S.worker ω) k m) m ω) -
        S.gradF (S.x (prevIter (S.worker ω) k m) ω))
  have hθ_L2 : ∀ m : Fin M, MemLp (θ m) 2 P := fun m ↦ by
    have hfn : θ m = fun ω ↦ ∑ p ∈ Finset.range k,
        (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
          then S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) else 0) •
          (S.gradSample (S.x p ω, S.ξ p m ω) - S.gradF (S.x p ω)) := by
      ext ω; dsimp only [θ]
      rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m <;> simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 m)) hnot
    rw [hfn]; refine memLp_sum_fun _ fun p _ ↦ ?_
    have hind := (S.toHetero.indepFun_x_worker_xi_of_le (le_refl p) m).comp
      measurable_fst measurable_id
    obtain ⟨hδ_L2, _, _⟩ := S.toHetero.memLp_gradSample_of_indep hind
      (S.x_stronglyMeasurable p) (S.x_memLp p)
    have hcoeff_m : Measurable (fun ω ↦
        if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
          then S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) else 0) :=
      Measurable.ite
        ((measurableSet_eq_fun (S.toHetero.worker_apply_measurable k) measurable_const).compl.inter
          (measurableSet_eq_fun (S.toHetero.prevIter_measurable k m) measurable_const))
        ((S.toHetero.stepRule_nextIter_measurable K k m).comp S.worker_measurable) measurable_const
    have hδ_sm : StronglyMeasurable
        (fun ω ↦ S.gradSample (S.x p ω, S.ξ p m ω) - S.gradF (S.x p ω)) :=
      (S.gradSample_stronglyMeasurable.comp_measurable
        ((S.x_measurable p).prodMk (S.ξ_measurable p m))).sub
        (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable p))
    exact memLp_bdd_smul hcoeff_m S.stepBound_nonneg (fun ω ↦ by
      split_ifs
      · rw [abs_of_nonneg (S.stepRule_nonneg _ _)]; exact S.stepRule_le _ _
      · rw [abs_zero]; exact S.stepBound_nonneg) hδ_sm hδ_L2
  have hsum_θ : ∀ ω,
      ∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradF (S.x (prevIter (S.worker ω) k m) ω)) = ∑ m : Fin M, θ m ω := fun ω ↦ by
    have h1 : ∑ m : Fin M, θ m ω = ∑ m : Fin M, (if S.worker ω k ≠ m then
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradF (S.x (prevIter (S.worker ω) k m) ω)) else 0) :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp only [θ]; split_ifs <;> simp
    rw [h1, ← Finset.sum_filter]; congr 1; ext m; simp [ne_comm]
  have htot_L2 : MemLp (fun ω ↦ ∑ m : Fin M, θ m ω) 2 P := memLp_sum_fun _ fun m _ ↦ hθ_L2 m
  have htot_sq_int : Integrable (fun ω ↦ c (S.worker ω) * ‖∑ m : Fin M, θ m ω‖ ^ 2) P :=
    integrable_bdd_mul_of_integrable (hc_m.comp S.worker_measurable) (fun _ ↦ hc_nn _)
      (fun _ ↦ hc_le _)
      ((memLp_two_iff_integrable_sq_norm htot_L2.aestronglyMeasurable).mp htot_L2)
  have hdiag_int : ∀ m : Fin M, Integrable (fun ω ↦ c (S.worker ω) * ‖θ m ω‖ ^ 2) P := fun m ↦
    integrable_bdd_mul_of_integrable (hc_m.comp S.worker_measurable) (fun _ ↦ hc_nn _)
      (fun _ ↦ hc_le _)
      ((memLp_two_iff_integrable_sq_norm (hθ_L2 m).aestronglyMeasurable).mp (hθ_L2 m))
  have hdiag_le : ∀ m : Fin M,
      Integrable (fun ω ↦ if S.worker ω k ≠ m
        then c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2
        else 0) P ∧
      ∫ ω, c (S.worker ω) * ‖θ m ω‖ ^ 2 ∂P ≤
        ∫ ω, (if S.worker ω k ≠ m then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2
          else 0) ∂P := fun m ↦ by
    have hsplit_lhs : (fun ω ↦ c (S.worker ω) * ‖θ m ω‖ ^ 2) = fun ω ↦ ∑ p ∈ Finset.range k,
        (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          ‖S.gradSample (S.x p ω, S.ξ p m ω) - S.gradF (S.x p ω)‖ ^ 2 := by
      ext ω; dsimp only [θ]
      rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m
        · simp [hne, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
        · simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 m)) hnot
    have hsplit_rhs : (fun ω ↦ if S.worker ω k ≠ m then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2
          else 0) =
        fun ω ↦ ∑ p ∈ Finset.range k, (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
            then c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2
            else 0) * S.σ ^ 2 := by
      ext ω; rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m <;> simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 m)) hnot
    have hterm_p : ∀ p ∈ Finset.range k,
        let cp : (ℕ → Fin M) → ℝ := fun w ↦
          if w k ≠ m ∧ prevIter w k m = p then c w * (S.stepRule w (nextIter w K k m)) ^ 2 else 0
        Integrable (fun ω ↦
          cp (S.worker ω) * ‖S.gradSample (S.x p ω, S.ξ p m ω) - S.gradF (S.x p ω)‖ ^ 2) P ∧
        Integrable (fun ω ↦ cp (S.worker ω) * S.σ ^ 2) P ∧
        ∫ ω, cp (S.worker ω) *
            ‖S.gradSample (S.x p ω, S.ξ p m ω) - S.gradF (S.x p ω)‖ ^ 2 ∂P ≤
          ∫ ω, cp (S.worker ω) * S.σ ^ 2 ∂P := fun p _ ↦ by
      intro cp
      have hcp_m : Measurable cp := Measurable.ite
        ((measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl.inter
          (measurableSet_eq_fun (HeteroAsyncSGDModel.prevIter_comp_measurable k m)
            measurable_const))
        (hc_m.mul
          ((continuous_pow 2).measurable.comp (S.toHetero.stepRule_nextIter_measurable K k m)))
        measurable_const
      have hcp_nn : ∀ w, 0 ≤ cp w := fun w ↦ by
        dsimp only [cp]; split_ifs
        · exact mul_nonneg (hc_nn w) (sq_nonneg _)
        · exact le_rfl
      have hcp_le : ∀ w, cp w ≤ Bc * S.stepBound ^ 2 := fun w ↦ by
        dsimp only [cp]; split_ifs
        · exact mul_le_mul (hc_le w)
            (pow_le_pow_left₀ (S.stepRule_nonneg _ _) (S.stepRule_le _ _) 2) (sq_nonneg _) hBc
        · positivity
      have hind := S.toHetero.indepFun_x_worker_xi_of_le (le_refl p) m
      obtain ⟨hδ_L2, _, _⟩ := S.toHetero.memLp_gradSample_of_indep
        (hind.comp measurable_fst measurable_id) (S.x_stronglyMeasurable p) (S.x_memLp p)
      have hδ_sq_int : Integrable (fun ω ↦
          ‖S.gradSample (S.x p ω, S.ξ p m ω) - S.gradF (S.x p ω)‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hδ_L2.aestronglyMeasurable).mp hδ_L2
      have hlhs_int := integrable_bdd_mul_of_integrable (hcp_m.comp S.worker_measurable)
        (fun _ ↦ hcp_nn _) (fun _ ↦ hcp_le _) hδ_sq_int
      have hrhs_int := integrable_bdd_mul_of_integrable (hcp_m.comp S.worker_measurable)
        (fun _ ↦ hcp_nn _) (fun _ ↦ hcp_le _) (integrable_const (μ := P) (S.σ ^ 2))
      let ψ : (E × (ℕ → Fin M)) × Ξ → ℝ := fun q ↦
        cp q.1.2 * ‖S.gradSample (q.1.1, q.2) - S.gradF q.1.1‖ ^ 2
      let φ : E × (ℕ → Fin M) → ℝ := fun y ↦ cp y.2 * S.σ ^ 2
      have hψ_m : Measurable ψ :=
        (hcp_m.comp (measurable_snd.comp measurable_fst)).mul ((continuous_pow 2).measurable.comp
          ((S.gradSample_stronglyMeasurable.comp_measurable
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
            (S.gradF_stronglyMeasurable.comp_measurable
              (measurable_fst.comp measurable_fst))).norm.measurable)
      have hψ_int : Integrable (fun ω ↦ ψ ((S.x p ω, S.worker ω), S.ξ p m ω)) P := hlhs_int
      have hφ_int : Integrable (fun ω ↦ φ (S.x p ω, S.worker ω)) P := hrhs_int
      exact ⟨hlhs_int, hrhs_int, indepFun_integral_comp_le (φ := φ) hind
        ((S.x_measurable p).prodMk S.worker_measurable) (S.ξ_measurable p m) hψ_m hψ_int hφ_int
        (fun y ↦ by
          dsimp only [ψ, φ]
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (S.gradSample_variance_le p m y.1).2 (hcp_nn y.2))⟩
    rw [hsplit_lhs, hsplit_rhs]
    refine ⟨integrable_finset_sum_fun _ fun p hp ↦ (hterm_p p hp).2.1, ?_⟩
    rw [integral_finset_sum_eq _ fun p hp ↦ (hterm_p p hp).1,
      integral_finset_sum_eq _ fun p hp ↦ (hterm_p p hp).2.1]
    exact Finset.sum_le_sum fun p hp ↦ (hterm_p p hp).2.2
  have hcross_zero : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ →
      Integrable (fun ω ↦ c (S.worker ω) * ⟪θ m₁ ω, θ m₂ ω⟫) P ∧
      ∫ ω, c (S.worker ω) * ⟪θ m₁ ω, θ m₂ ω⟫ ∂P = 0 := fun m₁ m₂ hne ↦ by
    have hint : Integrable (fun ω ↦ c (S.worker ω) * ⟪θ m₁ ω, θ m₂ ω⟫) P :=
      integrable_bdd_mul_of_integrable (hc_m.comp S.worker_measurable) (fun _ ↦ hc_nn _)
        (fun _ ↦ hc_le _) (MemLp.integrable_inner (𝕜 := ℝ) (hθ_L2 m₁) (hθ_L2 m₂))
    refine ⟨hint, ?_⟩
    have hordered : ∀ (a b : Fin M), a ≠ b →
        ∀ (ord : (ℕ → Fin M) → Prop) [DecidablePred ord], MeasurableSet {w | ord w} →
          (∀ w, ord w → prevIter w k a ≤ prevIter w k b) →
          Integrable (fun ω ↦ if ord (S.worker ω) then c (S.worker ω) * ⟪θ b ω, θ a ω⟫ else 0) P ∧
          ∫ ω, (if ord (S.worker ω) then c (S.worker ω) * ⟪θ b ω, θ a ω⟫ else 0) ∂P = 0 := by
      intro a b hab ord _ hord_m hord_le
      have hsum_ab : (fun ω ↦ if ord (S.worker ω) then c (S.worker ω) * ⟪θ b ω, θ a ω⟫ else 0) =
          fun ω ↦ ∑ pa ∈ Finset.range k, ∑ pb ∈ Finset.range k,
            (if ord (S.worker ω) ∧ S.worker ω k ≠ a ∧ S.worker ω k ≠ b ∧
                prevIter (S.worker ω) k a = pa ∧ prevIter (S.worker ω) k b = pb
              then c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k a) *
                S.stepRule (S.worker ω) (nextIter (S.worker ω) K k b)) else 0) *
              ⟪S.gradSample (S.x pb ω, S.ξ pb b ω) - S.gradF (S.x pb ω),
                S.gradSample (S.x pa ω, S.ξ pa a ω) - S.gradF (S.x pa ω)⟫ := by
        ext ω
        rw [Finset.sum_eq_single (prevIter (S.worker ω) k a)]
        · rw [Finset.sum_eq_single (prevIter (S.worker ω) k b)]
          · dsimp only [θ]
            by_cases ho : ord (S.worker ω) <;> by_cases ha : S.worker ω k ≠ a <;>
              by_cases hb : S.worker ω k ≠ b <;>
              simp [ho, ha, hb, inner_smul_left, inner_smul_right, mul_assoc, mul_comm]
          · intro pb _ hpbne; simp [hpbne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 b)) hnot
        · intro pa _ hpane; simp [hpane.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 a)) hnot
      have hterm_ab : ∀ pa ∈ Finset.range k, ∀ pb ∈ Finset.range k,
          let cond : (ℕ → Fin M) → Prop := fun w ↦
            ord w ∧ w k ≠ a ∧ w k ≠ b ∧ prevIter w k a = pa ∧ prevIter w k b = pb
          Integrable (fun ω ↦ (if cond (S.worker ω) then
              c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k a) *
                S.stepRule (S.worker ω) (nextIter (S.worker ω) K k b)) else 0) *
              ⟪S.gradSample (S.x pb ω, S.ξ pb b ω) - S.gradF (S.x pb ω),
                S.gradSample (S.x pa ω, S.ξ pa a ω) - S.gradF (S.x pa ω)⟫) P ∧
          ∫ ω, (if cond (S.worker ω) then
              c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k a) *
                S.stepRule (S.worker ω) (nextIter (S.worker ω) K k b)) else 0) *
              ⟪S.gradSample (S.x pb ω, S.ξ pb b ω) - S.gradF (S.x pb ω),
                S.gradSample (S.x pa ω, S.ξ pa a ω) - S.gradF (S.x pa ω)⟫ ∂P = 0 := by
        intro pa _ pb _ cond
        have hcond_m : MeasurableSet {w | cond w} :=
          hord_m.inter ((measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl.inter
            ((measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl.inter
              ((measurableSet_eq_fun (HeteroAsyncSGDModel.prevIter_comp_measurable k a)
                measurable_const).inter
                (measurableSet_eq_fun (HeteroAsyncSGDModel.prevIter_comp_measurable k b)
                  measurable_const))))
        let cab : (ℕ → Fin M) → ℝ := fun w ↦ if cond w then
          c w * (S.stepRule w (nextIter w K k a) * S.stepRule w (nextIter w K k b)) else 0
        have hcab_m : Measurable cab := Measurable.ite hcond_m
          (hc_m.mul ((S.toHetero.stepRule_nextIter_measurable K k a).mul
            (S.toHetero.stepRule_nextIter_measurable K k b))) measurable_const
        have hcab_abs : ∀ w, |cab w| ≤ Bc * S.stepBound ^ 2 := fun w ↦ by
          dsimp only [cab]; split_ifs
          · rw [abs_of_nonneg (mul_nonneg (hc_nn w)
              (mul_nonneg (S.stepRule_nonneg _ _) (S.stepRule_nonneg _ _))), sq]
            exact mul_le_mul (hc_le w) (mul_le_mul (S.stepRule_le _ _) (S.stepRule_le _ _)
              (S.stepRule_nonneg _ _) S.stepBound_nonneg)
              (mul_nonneg (S.stepRule_nonneg _ _) (S.stepRule_nonneg _ _)) hBc
          · rw [abs_zero]; exact mul_nonneg hBc (sq_nonneg _)
        have hdisj : ∀ w, cond w →
            (pb, b) ∉ usedSlots w pa ∧ (pb, b) ∉ usedSlots w pb ∧ (pb, b) ≠ (pa, a) := by
          rintro w ⟨ho, _, _, rfl, rfl⟩
          exact ⟨notMem_usedSlots_of_ge w (hord_le w ho) b,
            notMem_usedSlots_of_ge w le_rfl b, fun h ↦ hab (congrArg Prod.snd h).symm⟩
        let U₁ : Ω → E := fun ω ↦
          if cond (S.worker ω) then S.gradSample (S.x pa ω, S.ξ pa a ω) else S.x₀ ω
        let U₂ : Ω → E := fun ω ↦
          if cond (S.worker ω) then S.gradF (S.x pa ω) else S.x₀ ω
        let Xpb : Ω → E := fun ω ↦ if cond (S.worker ω) then S.x pb ω else S.x₀ ω
        have hcΩ : MeasurableSet {ω | cond (S.worker ω)} := S.worker_measurable hcond_m
        have hU₁_sm : StronglyMeasurable U₁ :=
          (S.gradSample_stronglyMeasurable.comp_measurable
            ((S.x_measurable pa).prodMk (S.ξ_measurable pa a))).ite hcΩ S.x₀_stronglyMeasurable
        have hU₂_sm : StronglyMeasurable U₂ :=
          (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable pa)).ite hcΩ
            S.x₀_stronglyMeasurable
        have hXpb_sm : StronglyMeasurable Xpb :=
          (S.x_stronglyMeasurable pb).ite hcΩ S.x₀_stronglyMeasurable
        have hind_a := (S.toHetero.indepFun_x_worker_xi_of_le (le_refl pa) a).comp
          measurable_fst measurable_id
        obtain ⟨_, hg_a_L2, _⟩ := S.toHetero.memLp_gradSample_of_indep hind_a
          (S.x_stronglyMeasurable pa) (S.x_memLp pa)
        have hfm_a_L2 : MemLp (fun ω ↦ S.gradF (S.x pa ω)) 2 P := S.toHetero.gradFm_x_memLp a pa
        have hU₁_L2 : MemLp U₁ 2 P := (hg_a_L2.norm.add S.x₀_memLp.norm).of_le
          hU₁_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
            change ‖U₁ ω‖ ≤ |‖S.gradSample (S.x pa ω, S.ξ pa a ω)‖ + ‖S.x₀ ω‖|
            dsimp only [U₁]; split_ifs
            · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _)
            · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _))
        have hU₂_L2 : MemLp U₂ 2 P := (hfm_a_L2.norm.add S.x₀_memLp.norm).of_le
          hU₂_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
            change ‖U₂ ω‖ ≤ |‖S.gradF (S.x pa ω)‖ + ‖S.x₀ ω‖|
            dsimp only [U₂]; split_ifs
            · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _)
            · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _))
        have hXpb_L2 : MemLp Xpb 2 P := ((S.x_memLp pb).norm.add S.x₀_memLp.norm).of_le
          hXpb_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
            change ‖Xpb ω‖ ≤ |‖S.x pb ω‖ + ‖S.x₀ ω‖|
            dsimp only [Xpb]; split_ifs
            · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _)
            · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _))
        have hind_U₁ := S.toHetero.indepFun_ite_gradSample_x_worker_xi hcond_m hdisj
        have hind_U₂ := S.toHetero.indepFun_ite_gradFm_x_worker_xi hcond_m a b
          (fun w hc ↦ ⟨(hdisj w hc).1, (hdisj w hc).2.1⟩)
        obtain ⟨hg₁_int, hfm₁_int, hz₁, _⟩ := S.toHetero.integral_inner_gradSample_sub_eq_zero
          hind_U₁ hU₁_sm hU₁_L2 hXpb_sm hXpb_L2 hcab_m (mul_nonneg hBc (sq_nonneg _)) hcab_abs
        obtain ⟨hg₂_int, hfm₂_int, hz₂, _⟩ := S.toHetero.integral_inner_gradSample_sub_eq_zero
          hind_U₂ hU₂_sm hU₂_L2 hXpb_sm hXpb_L2 hcab_m (mul_nonneg hBc (sq_nonneg _)) hcab_abs
        change Integrable (fun ω ↦ cab (S.worker ω) *
          ⟪S.gradSample (Xpb ω, S.ξ pb b ω), U₁ ω⟫) P at hg₁_int
        change Integrable (fun ω ↦ cab (S.worker ω) * ⟪S.gradF (Xpb ω), U₁ ω⟫) P at hfm₁_int
        change ∫ ω, cab (S.worker ω) *
          ⟪S.gradSample (Xpb ω, S.ξ pb b ω) - S.gradF (Xpb ω), U₁ ω⟫ ∂P = 0 at hz₁
        change Integrable (fun ω ↦ cab (S.worker ω) *
          ⟪S.gradSample (Xpb ω, S.ξ pb b ω), U₂ ω⟫) P at hg₂_int
        change Integrable (fun ω ↦ cab (S.worker ω) * ⟪S.gradF (Xpb ω), U₂ ω⟫) P at hfm₂_int
        change ∫ ω, cab (S.worker ω) *
          ⟪S.gradSample (Xpb ω, S.ξ pb b ω) - S.gradF (Xpb ω), U₂ ω⟫ ∂P = 0 at hz₂
        have hint₁ : Integrable (fun ω ↦ cab (S.worker ω) *
            ⟪S.gradSample (Xpb ω, S.ξ pb b ω) - S.gradF (Xpb ω), U₁ ω⟫) P := by
          have heq : (fun ω ↦ cab (S.worker ω) *
              ⟪S.gradSample (Xpb ω, S.ξ pb b ω) - S.gradF (Xpb ω), U₁ ω⟫) =
              fun ω ↦ cab (S.worker ω) * ⟪S.gradSample (Xpb ω, S.ξ pb b ω), U₁ ω⟫ -
                cab (S.worker ω) * ⟪S.gradF (Xpb ω), U₁ ω⟫ := by
            ext ω; rw [inner_sub_left, mul_sub]
          rw [heq]; exact hg₁_int.sub hfm₁_int
        have hint₂ : Integrable (fun ω ↦ cab (S.worker ω) *
            ⟪S.gradSample (Xpb ω, S.ξ pb b ω) - S.gradF (Xpb ω), U₂ ω⟫) P := by
          have heq : (fun ω ↦ cab (S.worker ω) *
              ⟪S.gradSample (Xpb ω, S.ξ pb b ω) - S.gradF (Xpb ω), U₂ ω⟫) =
              fun ω ↦ cab (S.worker ω) * ⟪S.gradSample (Xpb ω, S.ξ pb b ω), U₂ ω⟫ -
                cab (S.worker ω) * ⟪S.gradF (Xpb ω), U₂ ω⟫ := by
            ext ω; rw [inner_sub_left, mul_sub]
          rw [heq]; exact hg₂_int.sub hfm₂_int
        have hdiff_eq : (fun ω ↦ cab (S.worker ω) *
            ⟪S.gradSample (S.x pb ω, S.ξ pb b ω) - S.gradF (S.x pb ω),
              S.gradSample (S.x pa ω, S.ξ pa a ω) - S.gradF (S.x pa ω)⟫) =
            fun ω ↦ cab (S.worker ω) *
                ⟪S.gradSample (Xpb ω, S.ξ pb b ω) - S.gradF (Xpb ω), U₁ ω⟫ -
              cab (S.worker ω) *
                ⟪S.gradSample (Xpb ω, S.ξ pb b ω) - S.gradF (Xpb ω), U₂ ω⟫ := by
          ext ω; dsimp only [cab, U₁, U₂, Xpb]; split_ifs <;> simp [inner_sub_right, mul_sub]
        rw [hdiff_eq]; refine ⟨hint₁.sub hint₂, ?_⟩
        rw [integral_sub hint₁ hint₂, hz₁, hz₂, sub_zero]
      rw [hsum_ab]
      refine ⟨integrable_finset_sum_fun _ fun pa hpa ↦
        integrable_finset_sum_fun _ fun pb hpb ↦ (hterm_ab pa hpa pb hpb).1, ?_⟩
      rw [integral_finset_sum_eq _ fun pa hpa ↦
        integrable_finset_sum_fun _ fun pb hpb ↦ (hterm_ab pa hpa pb hpb).1]
      exact Finset.sum_eq_zero fun pa hpa ↦ by
        rw [integral_finset_sum_eq _ fun pb hpb ↦ (hterm_ab pa hpa pb hpb).1]
        exact Finset.sum_eq_zero fun pb hpb ↦ (hterm_ab pa hpa pb hpb).2
    obtain ⟨h1_int, h1_zero⟩ := hordered m₁ m₂ hne
      (fun w ↦ prevIter w k m₁ ≤ prevIter w k m₂)
      (measurableSet_le (HeteroAsyncSGDModel.prevIter_comp_measurable k m₁)
        (HeteroAsyncSGDModel.prevIter_comp_measurable k m₂))
      fun _ h ↦ h
    obtain ⟨h2_int, h2_zero⟩ := hordered m₂ m₁ hne.symm
      (fun w ↦ prevIter w k m₂ < prevIter w k m₁)
      (measurableSet_lt (HeteroAsyncSGDModel.prevIter_comp_measurable k m₂)
        (HeteroAsyncSGDModel.prevIter_comp_measurable k m₁))
      fun _ h ↦ h.le
    have hsplit : (fun ω ↦ c (S.worker ω) * ⟪θ m₁ ω, θ m₂ ω⟫) = fun ω ↦
        (if prevIter (S.worker ω) k m₁ ≤ prevIter (S.worker ω) k m₂
          then c (S.worker ω) * ⟪θ m₂ ω, θ m₁ ω⟫ else 0) +
        (if prevIter (S.worker ω) k m₂ < prevIter (S.worker ω) k m₁
          then c (S.worker ω) * ⟪θ m₁ ω, θ m₂ ω⟫ else 0) := by
      ext ω; by_cases hle : prevIter (S.worker ω) k m₁ ≤ prevIter (S.worker ω) k m₂
      · have hgt : ¬ prevIter (S.worker ω) k m₂ < prevIter (S.worker ω) k m₁ := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hgt, add_zero, real_inner_comm]
      · have hgt : prevIter (S.worker ω) k m₂ < prevIter (S.worker ω) k m₁ := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
          ite_eq_left_iff.mpr fun h ↦ absurd hgt h, zero_add]
    rw [hsplit, integral_add h1_int h2_int, h1_zero, h2_zero, add_zero]
  have hnorm_expand : ∀ ω, c (S.worker ω) * ‖∑ m : Fin M, θ m ω‖ ^ 2 =
      (∑ m : Fin M, c (S.worker ω) * ‖θ m ω‖ ^ 2) +
        ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, c (S.worker ω) * ⟪θ m₁ ω, θ m₂ ω⟫ := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₁), real_inner_self_eq_norm_sq,
      mul_add, Finset.mul_sum]
  have h_eq_tot : (fun ω ↦ c (S.worker ω) *
      ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradF (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2) =
      fun ω ↦ c (S.worker ω) * ‖∑ m : Fin M, θ m ω‖ ^ 2 := by ext ω; rw [hsum_θ]
  have hrhs_eq : (fun ω ↦ c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2) =
      fun ω ↦ ∑ m : Fin M, (if S.worker ω k ≠ m then
        c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2
        else 0) := by
    ext ω; rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1
    · ext m; simp [ne_comm]
    · ext m; ring
  rw [h_eq_tot, hrhs_eq]
  refine ⟨htot_sq_int, integrable_finset_sum_fun _ fun m _ ↦ (hdiag_le m).1, ?_⟩
  have hcross_tot_int := integrable_finset_sum_fun Finset.univ fun m₁ _ ↦
    integrable_finset_sum_fun (Finset.univ.erase m₁) fun m₂ hm₂ ↦
      (hcross_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1
  calc ∫ ω, c (S.worker ω) * ‖∑ m : Fin M, θ m ω‖ ^ 2 ∂P
      = ∫ ω, ((∑ m : Fin M, c (S.worker ω) * ‖θ m ω‖ ^ 2) +
          ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, c (S.worker ω) * ⟪θ m₁ ω, θ m₂ ω⟫) ∂P := by
        simp_rw [hnorm_expand]
    _ = (∑ m : Fin M, ∫ ω, c (S.worker ω) * ‖θ m ω‖ ^ 2 ∂P) +
          ∑ m₁ : Fin M, ∫ ω, ∑ m₂ ∈ Finset.univ.erase m₁, c (S.worker ω) * ⟪θ m₁ ω, θ m₂ ω⟫ ∂P := by
        rw [integral_add (integrable_finset_sum_fun _ fun m _ ↦ hdiag_int m) hcross_tot_int,
          integral_finset_sum_eq _ fun m _ ↦ hdiag_int m,
          integral_finset_sum_eq _ fun m₁ _ ↦ integrable_finset_sum_fun _ fun m₂ hm₂ ↦
            (hcross_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1]
    _ = ∑ m : Fin M, ∫ ω, c (S.worker ω) * ‖θ m ω‖ ^ 2 ∂P := by
        have hz : ∑ m₁ : Fin M, ∫ ω,
            ∑ m₂ ∈ Finset.univ.erase m₁, c (S.worker ω) * ⟪θ m₁ ω, θ m₂ ω⟫ ∂P = 0 :=
          Finset.sum_eq_zero fun m₁ _ ↦ by
            rw [integral_finset_sum_eq _ fun m₂ hm₂ ↦
              (hcross_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1]
            exact Finset.sum_eq_zero fun m₂ hm₂ ↦
              (hcross_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).2
        rw [hz, add_zero]
    _ ≤ ∫ ω, ∑ m : Fin M, (if S.worker ω k ≠ m then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2
          else 0) ∂P := by
        rw [integral_finset_sum_eq _ fun m _ ↦ (hdiag_le m).1]
        exact Finset.sum_le_sum fun m _ ↦ (hdiag_le m).2

/-- Weighted version of Lemma 2 against any bounded nonnegative
measurable schedule weight `c : (ℕ → Fin M) → ℝ` (`1 ≤ k ≤ K`). -/
theorem AsyncSGDModel.integral_mul_norm_sub_virtualIter_sq_le
    (S : AsyncSGDModel Ω Ξ E P M) {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {c : (ℕ → Fin M) → ℝ} {Bc : ℝ}
    (hc_m : Measurable c) (hc_nn : ∀ w, 0 ≤ c w) (hc_le : ∀ w, c w ≤ Bc) :
    Integrable (fun ω ↦ c (S.worker ω) * ‖S.x k ω - S.xHat K k ω‖ ^ 2) P ∧
    Integrable (fun ω ↦ c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
        (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P ∧
    ∫ ω, c (S.worker ω) * ‖S.x k ω - S.xHat K k ω‖ ^ 2 ∂P ≤
      2 * ∫ ω, c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
  classical
  have hBc : 0 ≤ Bc := (hc_nn (fun _ ↦ ⟨0, NeZero.pos M⟩)).trans (hc_le _)
  have hdiff_sq_int : Integrable (fun ω ↦ c (S.worker ω) * ‖S.x k ω - S.xHat K k ω‖ ^ 2) P :=
    integrable_bdd_mul_of_integrable (hc_m.comp S.worker_measurable) (fun _ ↦ hc_nn _)
      (fun _ ↦ hc_le _)
      ((memLp_two_iff_integrable_sq_norm
        ((S.x_stronglyMeasurable k).sub
          (S.xHat_stronglyMeasurable hk1 hkK)).aestronglyMeasurable).mp
        ((S.x_memLp k).sub (S.xHat_memLp hk1 hkK)))
  obtain ⟨hnoise_int, hσ_sum_int, hnoise_le⟩ :=
    integral_mul_norm_sum_inflight_noise_sq_le S hk1 hc_m hc_nn hc_le
  have hgradF_term_int : ∀ m : Fin M,
      Integrable (fun ω ↦ (if S.worker ω k ≠ m then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P := fun m ↦ by
    have hsplit : (fun ω ↦ (if S.worker ω k ≠ m then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) =
        fun ω ↦ ∑ p ∈ Finset.range k, (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p then
            c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            (((M : ℝ) - 1) * ‖S.gradF (S.x p ω)‖ ^ 2) := by
      ext ω; rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m <;> simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 m)) hnot
    rw [hsplit]; refine integrable_finset_sum_fun _ fun p _ ↦ ?_
    have hgp_L2 : MemLp (fun ω ↦ S.gradF (S.x p ω)) 2 P := S.toHetero.gradFm_x_memLp m p
    have hgp_sq_int : Integrable (fun ω ↦ ‖S.gradF (S.x p ω)‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable p)).aestronglyMeasurable).mp
        hgp_L2
    have hcoeff_m : Measurable (fun ω ↦
        if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) :=
      Measurable.ite
        ((measurableSet_eq_fun (S.toHetero.worker_apply_measurable k) measurable_const).compl.inter
          (measurableSet_eq_fun (S.toHetero.prevIter_measurable k m) measurable_const))
        ((hc_m.comp S.worker_measurable).mul ((continuous_pow 2).measurable.comp
          ((S.toHetero.stepRule_nextIter_measurable K k m).comp S.worker_measurable)))
        measurable_const
    exact integrable_bdd_mul_of_integrable hcoeff_m
      (fun ω ↦ by
        split_ifs
        · exact mul_nonneg (hc_nn _) (sq_nonneg _)
        · exact le_rfl)
      (fun ω ↦ by
        split_ifs
        · exact mul_le_mul (hc_le _)
            (pow_le_pow_left₀ (S.stepRule_nonneg _ _) (S.stepRule_le _ _) 2) (sq_nonneg _) hBc
        · exact mul_nonneg hBc (sq_nonneg S.stepBound))
      (hgp_sq_int.const_mul ((M : ℝ) - 1))
  have hrhs_split : (fun ω ↦ c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
        (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) =
      fun ω ↦
        (c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2) +
        ∑ m : Fin M, (if S.worker ω k ≠ m then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) := by
    ext ω; rw [Finset.mul_sum]; simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
    · rw [Finset.mul_sum]
    · have hfilt : Finset.univ.erase (S.worker ω k) =
          Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) := by ext m; simp [ne_comm]
      rw [hfilt, Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs
      · ring
      · simp
  have hf_sum_int := integrable_finset_sum_fun Finset.univ fun m _ ↦ hgradF_term_int m
  have hrhs_int : Integrable (fun ω ↦ c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
        (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P := by
    rw [hrhs_split]; exact hσ_sum_int.add hf_sum_int
  refine ⟨hdiff_sq_int, hrhs_int, ?_⟩
  have hpt : ∀ ω, c (S.worker ω) * ‖S.x k ω - S.xHat K k ω‖ ^ 2 ≤
      2 * (c (S.worker ω) * ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradF (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2) +
      2 * ∑ m : Fin M, (if S.worker ω k ≠ m then
        c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
        (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) := fun ω ↦ by
    have hdiff := asyncSGDIter_sub_virtualIter (S.worker ω) (S.stepRule (S.worker ω))
      (S.toHetero.oracle ω) (S.x₀ ω) hk1 hkK
    rw [S.x_def, S.xHat_def, hdiff]
    have hdecomp : ∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          S.toHetero.oracle ω (prevIter (S.worker ω) k m) m
            (asyncSGDIter (S.worker ω) (S.stepRule (S.worker ω)) (S.toHetero.oracle ω) (S.x₀ ω)
              (prevIter (S.worker ω) k m)) =
        (∑ m ∈ Finset.univ.erase (S.worker ω k),
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
            (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
                S.ξ (prevIter (S.worker ω) k m) m ω) -
              S.gradF (S.x (prevIter (S.worker ω) k m) ω))) +
        (∑ m ∈ Finset.univ.erase (S.worker ω k),
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
            S.gradF (S.x (prevIter (S.worker ω) k m) ω)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← smul_add, sub_add_cancel, S.toHetero_oracle, ← S.x_def]
    rw [hdecomp]
    have hyoung := norm_add_sq_le_two
      (∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradF (S.x (prevIter (S.worker ω) k m) ω)))
      (∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          S.gradF (S.x (prevIter (S.worker ω) k m) ω))
    have hcard : ((Finset.univ.erase (S.worker ω k)).card : ℝ) = (M : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos M)), Nat.cast_one]
    have hcs := norm_sum_sq_le_card_mul_sum (Finset.univ.erase (S.worker ω k))
      (fun m ↦ S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
        S.gradF (S.x (prevIter (S.worker ω) k m) ω))
    rw [hcard] at hcs
    have hmul := mul_le_mul_of_nonneg_left (hyoung.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hcs zero_le_two) _)) (hc_nn (S.worker ω))
    have hrhs_f : c (S.worker ω) * (((M : ℝ) - 1) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
        ‖S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) =
        ∑ m : Fin M, (if S.worker ω k ≠ m then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) := by
      have hfilt : Finset.univ.erase (S.worker ω k) =
          Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) := by ext m; simp [ne_comm]
      rw [hfilt, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs
      · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
      · ring
    linarith [hmul, hrhs_f]
  calc ∫ ω, c (S.worker ω) * ‖S.x k ω - S.xHat K k ω‖ ^ 2 ∂P
      ≤ 2 * ∫ ω, c (S.worker ω) * ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
            S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
              (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
                  S.ξ (prevIter (S.worker ω) k m) m ω) -
                S.gradF (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2 ∂P +
          2 * ∫ ω, ∑ m : Fin M, (if S.worker ω k ≠ m then
            c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hnoise_int.const_mul 2) (hf_sum_int.const_mul 2)]
        exact integral_mono hdiff_sq_int ((hnoise_int.const_mul 2).add (hf_sum_int.const_mul 2)) hpt
    _ ≤ 2 * ∫ ω, c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
        rw [hrhs_split, integral_add hσ_sum_int hf_sum_int, mul_add]; linarith [hnoise_le]

/-- Orthogonal-decomposition sharpening of weighted Lemma 2 without the factor-`2` Young loss:
since the in-flight stochastic gradient noise and population gradient sums are orthogonal in
expectation (`𝔼[c(w) ⟪B_k, A_k⟫] = 0`), `𝔼[c(w) ‖x_k - x̂_k‖^2]` is bounded with factor `1` by
`𝔼[c(w) ∑_{m ≠ m_k} γ_{next(k, m)}^2 (σ^2 + (M - 1) ‖∇F(x_{prev(k, m)})‖^2)]`. -/
theorem AsyncSGDModel.integral_mul_norm_sub_virtualIter_sq_le_tight
    (S : AsyncSGDModel Ω Ξ E P M) {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {c : (ℕ → Fin M) → ℝ} {Bc : ℝ}
    (hc_m : Measurable c) (hc_nn : ∀ w, 0 ≤ c w) (hc_le : ∀ w, c w ≤ Bc) :
    Integrable (fun ω ↦ c (S.worker ω) * ‖S.x k ω - S.xHat K k ω‖ ^ 2) P ∧
    Integrable (fun ω ↦ c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
        (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P ∧
    ∫ ω, c (S.worker ω) * ‖S.x k ω - S.xHat K k ω‖ ^ 2 ∂P ≤
      ∫ ω, c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
  classical
  have hBc : 0 ≤ Bc := (hc_nn (fun _ ↦ ⟨0, NeZero.pos M⟩)).trans (hc_le _)
  have hdiff_sq_int : Integrable (fun ω ↦ c (S.worker ω) * ‖S.x k ω - S.xHat K k ω‖ ^ 2) P :=
    integrable_bdd_mul_of_integrable (hc_m.comp S.worker_measurable) (fun _ ↦ hc_nn _)
      (fun _ ↦ hc_le _)
      ((memLp_two_iff_integrable_sq_norm
        ((S.x_stronglyMeasurable k).sub
          (S.xHat_stronglyMeasurable hk1 hkK)).aestronglyMeasurable).mp
        ((S.x_memLp k).sub (S.xHat_memLp hk1 hkK)))
  obtain ⟨hnoise_int, hσ_sum_int, hnoise_le⟩ :=
    integral_mul_norm_sum_inflight_noise_sq_le S hk1 hc_m hc_nn hc_le
  have hgradF_term_int : ∀ m : Fin M,
      Integrable (fun ω ↦ (if S.worker ω k ≠ m then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P := fun m ↦ by
    have hsplit : (fun ω ↦ (if S.worker ω k ≠ m then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) =
        fun ω ↦ ∑ p ∈ Finset.range k, (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p then
            c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            (((M : ℝ) - 1) * ‖S.gradF (S.x p ω)‖ ^ 2) := by
      ext ω; rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m <;> simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 m)) hnot
    rw [hsplit]; refine integrable_finset_sum_fun _ fun p _ ↦ ?_
    have hgp_L2 : MemLp (fun ω ↦ S.gradF (S.x p ω)) 2 P := S.toHetero.gradFm_x_memLp m p
    have hgp_sq_int : Integrable (fun ω ↦ ‖S.gradF (S.x p ω)‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable p)).aestronglyMeasurable).mp
        hgp_L2
    have hcoeff_m : Measurable (fun ω ↦
        if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) :=
      Measurable.ite
        ((measurableSet_eq_fun (S.toHetero.worker_apply_measurable k) measurable_const).compl.inter
          (measurableSet_eq_fun (S.toHetero.prevIter_measurable k m) measurable_const))
        ((hc_m.comp S.worker_measurable).mul ((continuous_pow 2).measurable.comp
          ((S.toHetero.stepRule_nextIter_measurable K k m).comp S.worker_measurable)))
        measurable_const
    exact integrable_bdd_mul_of_integrable hcoeff_m
      (fun ω ↦ by
        split_ifs
        · exact mul_nonneg (hc_nn _) (sq_nonneg _)
        · exact le_rfl)
      (fun ω ↦ by
        split_ifs
        · exact mul_le_mul (hc_le _)
            (pow_le_pow_left₀ (S.stepRule_nonneg _ _) (S.stepRule_le _ _) 2) (sq_nonneg _) hBc
        · exact mul_nonneg hBc (sq_nonneg S.stepBound))
      (hgp_sq_int.const_mul ((M : ℝ) - 1))
  have hrhs_split : (fun ω ↦ c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
        (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) =
      fun ω ↦
        (c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2) +
        ∑ m : Fin M, (if S.worker ω k ≠ m then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) := by
    ext ω; rw [Finset.mul_sum]; simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
    · rw [Finset.mul_sum]
    · have hfilt : Finset.univ.erase (S.worker ω k) =
          Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) := by ext m; simp [ne_comm]
      rw [hfilt, Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs
      · ring
      · simp
  have hf_sum_int := integrable_finset_sum_fun Finset.univ fun m _ ↦ hgradF_term_int m
  have hrhs_int : Integrable (fun ω ↦ c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
        (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P := by
    rw [hrhs_split]; exact hσ_sum_int.add hf_sum_int
  refine ⟨hdiff_sq_int, hrhs_int, ?_⟩
  let Bfn : Ω → E := fun ω ↦ ∑ m ∈ Finset.univ.erase (S.worker ω k),
    S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
      (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
          S.ξ (prevIter (S.worker ω) k m) m ω) -
        S.gradF (S.x (prevIter (S.worker ω) k m) ω))
  let Afn : Ω → E := fun ω ↦ ∑ m ∈ Finset.univ.erase (S.worker ω k),
    S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
      S.gradF (S.x (prevIter (S.worker ω) k m) ω)
  have hB_sm : StronglyMeasurable Bfn := by
    have hfn : Bfn = fun ω ↦ ∑ m : Fin M, ∑ p ∈ Finset.range k,
        (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p then
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) else 0) •
          (S.gradSample (S.x p ω, S.ξ p m ω) - S.gradF (S.x p ω)) := by
      ext ω; dsimp only [Bfn]
      have hfilt : Finset.univ.erase (S.worker ω k) =
          Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) := by ext m; simp [ne_comm]
      rw [hfilt, Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m <;> simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 m)) hnot
    rw [hfn]; classical
    refine Finset.univ.induction_on (by simp [stronglyMeasurable_const]) fun m _ hm ih ↦ ?_
    simp_rw [Finset.sum_insert hm]; refine StronglyMeasurable.add ?_ ih
    refine (Finset.range k).induction_on (by simp [stronglyMeasurable_const]) fun p _ hp ihp ↦ ?_
    simp_rw [Finset.sum_insert hp]; refine StronglyMeasurable.add ?_ ihp
    exact (Measurable.ite
      ((measurableSet_eq_fun (S.toHetero.worker_apply_measurable k) measurable_const).compl.inter
        (measurableSet_eq_fun (S.toHetero.prevIter_measurable k m) measurable_const))
      ((S.toHetero.stepRule_nextIter_measurable K k m).comp S.worker_measurable)
      measurable_const).stronglyMeasurable.smul
      ((S.gradSample_stronglyMeasurable.comp_measurable
        ((S.x_measurable p).prodMk (S.ξ_measurable p m))).sub
        (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable p)))
  have hB_L2 : MemLp Bfn 2 P :=
    (memLp_two_iff_integrable_sq_norm hB_sm.aestronglyMeasurable).mpr (by
      have h0 : Integrable (fun ω ↦ ‖Bfn ω‖ ^ 2) P := by
        obtain ⟨h1_int, _, _⟩ := integral_mul_norm_sum_inflight_noise_sq_le S hk1
          (c := fun _ ↦ (1 : ℝ)) (Bc := 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
        simpa [Bfn, one_mul] using h1_int
      exact h0)
  have hA_sm : StronglyMeasurable Afn := by
    have hfn : Afn = fun ω ↦ ∑ m : Fin M, ∑ p ∈ Finset.range k,
        (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p then
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) else 0) •
          S.gradF (S.x p ω) := by
      ext ω; dsimp only [Afn]
      have hfilt : Finset.univ.erase (S.worker ω k) =
          Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) := by ext m; simp [ne_comm]
      rw [hfilt, Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m <;> simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 m)) hnot
    rw [hfn]; classical
    refine Finset.univ.induction_on (by simp [stronglyMeasurable_const]) fun m _ hm ih ↦ ?_
    simp_rw [Finset.sum_insert hm]; refine StronglyMeasurable.add ?_ ih
    refine (Finset.range k).induction_on (by simp [stronglyMeasurable_const]) fun p _ hp ihp ↦ ?_
    simp_rw [Finset.sum_insert hp]; refine StronglyMeasurable.add ?_ ihp
    exact (Measurable.ite
      ((measurableSet_eq_fun (S.toHetero.worker_apply_measurable k) measurable_const).compl.inter
        (measurableSet_eq_fun (S.toHetero.prevIter_measurable k m) measurable_const))
      ((S.toHetero.stepRule_nextIter_measurable K k m).comp S.worker_measurable)
      measurable_const).stronglyMeasurable.smul
      (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable p))
  have hA_L2 : MemLp Afn 2 P := by
    have hfn : Afn = fun ω ↦ ∑ m : Fin M, ∑ p ∈ Finset.range k,
        (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p then
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) else 0) •
          S.gradF (S.x p ω) := by
      ext ω; dsimp only [Afn]
      have hfilt : Finset.univ.erase (S.worker ω k) =
          Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) := by ext m; simp [ne_comm]
      rw [hfilt, Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m <;> simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 m)) hnot
    rw [hfn]; refine memLp_sum_fun _ fun m _ ↦ memLp_sum_fun _ fun p _ ↦ ?_
    have hcoeff_m : Measurable (fun ω ↦
        if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p then
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) else 0) :=
      Measurable.ite
        ((measurableSet_eq_fun (S.toHetero.worker_apply_measurable k) measurable_const).compl.inter
          (measurableSet_eq_fun (S.toHetero.prevIter_measurable k m) measurable_const))
        ((S.toHetero.stepRule_nextIter_measurable K k m).comp S.worker_measurable) measurable_const
    exact memLp_bdd_smul hcoeff_m S.stepBound_nonneg (fun ω ↦ by
      split_ifs
      · rw [abs_of_nonneg (S.stepRule_nonneg _ _)]; exact S.stepRule_le _ _
      · rw [abs_zero]; exact S.stepBound_nonneg)
      (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable p))
      (S.toHetero.gradFm_x_memLp m p)
  have hA_sq_int : Integrable (fun ω ↦ c (S.worker ω) * ‖Afn ω‖ ^ 2) P :=
    integrable_bdd_mul_of_integrable (hc_m.comp S.worker_measurable) (fun _ ↦ hc_nn _)
      (fun _ ↦ hc_le _) ((memLp_two_iff_integrable_sq_norm hA_sm.aestronglyMeasurable).mp hA_L2)
  have hcross_term_zero : ∀ m₁ m₂ : Fin M, ∀ p₁ ∈ Finset.range k, ∀ p₂ ∈ Finset.range k,
      let cond : (ℕ → Fin M) → Prop := fun w ↦
        w k ≠ m₁ ∧ w k ≠ m₂ ∧ prevIter w k m₁ = p₁ ∧ prevIter w k m₂ = p₂
      Integrable (fun ω ↦ (if cond (S.worker ω) then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m₁) *
            S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m₂)) else 0) *
          ⟪S.gradSample (S.x p₁ ω, S.ξ p₁ m₁ ω) - S.gradF (S.x p₁ ω),
            S.gradF (S.x p₂ ω)⟫) P ∧
      ∫ ω, (if cond (S.worker ω) then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m₁) *
            S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m₂)) else 0) *
          ⟪S.gradSample (S.x p₁ ω, S.ξ p₁ m₁ ω) - S.gradF (S.x p₁ ω),
            S.gradF (S.x p₂ ω)⟫ ∂P = 0 := by
    intro m₁ m₂ p₁ _ p₂ _ cond
    have hcond_m : MeasurableSet {w | cond w} :=
      (measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl.inter
        ((measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl.inter
          ((measurableSet_eq_fun (HeteroAsyncSGDModel.prevIter_comp_measurable k m₁)
            measurable_const).inter
            (measurableSet_eq_fun (HeteroAsyncSGDModel.prevIter_comp_measurable k m₂)
              measurable_const)))
    let c12 : (ℕ → Fin M) → ℝ := fun w ↦ if cond w then
      c w * (S.stepRule w (nextIter w K k m₁) * S.stepRule w (nextIter w K k m₂)) else 0
    have hc12_m : Measurable c12 := Measurable.ite hcond_m
      (hc_m.mul ((S.toHetero.stepRule_nextIter_measurable K k m₁).mul
        (S.toHetero.stepRule_nextIter_measurable K k m₂))) measurable_const
    have hc12_abs : ∀ w, |c12 w| ≤ Bc * S.stepBound ^ 2 := fun w ↦ by
      dsimp only [c12]; split_ifs
      · rw [abs_of_nonneg (mul_nonneg (hc_nn w)
          (mul_nonneg (S.stepRule_nonneg _ _) (S.stepRule_nonneg _ _))), sq]
        exact mul_le_mul (hc_le w) (mul_le_mul (S.stepRule_le _ _) (S.stepRule_le _ _)
          (S.stepRule_nonneg _ _) S.stepBound_nonneg)
          (mul_nonneg (S.stepRule_nonneg _ _) (S.stepRule_nonneg _ _)) hBc
      · rw [abs_zero]; exact mul_nonneg hBc (sq_nonneg _)
    have hdisj : ∀ w, cond w →
        (p₁, m₁) ∉ usedSlots w p₂ ∧ (p₁, m₁) ∉ usedSlots w p₁ := by
      rintro w ⟨hne1, _, rfl, rfl⟩
      refine ⟨?_, notMem_usedSlots_of_ge w le_rfl m₁⟩
      intro hmem
      have hsub := usedSlots_mono w (prevIter_lt w hk1 m₂).le hmem
      exact prevIter_notMem_usedSlots_of_ne w hne1.symm hsub
    let U : Ω → E := fun ω ↦ if cond (S.worker ω) then S.gradF (S.x p₂ ω) else S.x₀ ω
    let Xp₁ : Ω → E := fun ω ↦ if cond (S.worker ω) then S.x p₁ ω else S.x₀ ω
    have hcΩ : MeasurableSet {ω | cond (S.worker ω)} := S.worker_measurable hcond_m
    have hU_sm : StronglyMeasurable U :=
      (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable p₂)).ite hcΩ
        S.x₀_stronglyMeasurable
    have hXp₁_sm : StronglyMeasurable Xp₁ :=
      (S.x_stronglyMeasurable p₁).ite hcΩ S.x₀_stronglyMeasurable
    have hU_L2 : MemLp U 2 P :=
      ((S.toHetero.gradFm_x_memLp m₂ p₂).norm.add S.x₀_memLp.norm).of_le
        hU_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
          change ‖U ω‖ ≤ |‖S.gradF (S.x p₂ ω)‖ + ‖S.x₀ ω‖|; dsimp only [U]; split_ifs
          · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _)
          · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _))
    have hXp₁_L2 : MemLp Xp₁ 2 P :=
      ((S.x_memLp p₁).norm.add S.x₀_memLp.norm).of_le
        hXp₁_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
          change ‖Xp₁ ω‖ ≤ |‖S.x p₁ ω‖ + ‖S.x₀ ω‖|; dsimp only [Xp₁]; split_ifs
          · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _)
          · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _))
    have hind := S.toHetero.indepFun_ite_gradFm_x_worker_xi hcond_m m₂ m₁ hdisj
    obtain ⟨hg_int, hfm_int, hz, _⟩ := S.toHetero.integral_inner_gradSample_sub_eq_zero
      hind hU_sm hU_L2 hXp₁_sm hXp₁_L2 hc12_m (mul_nonneg hBc (sq_nonneg _)) hc12_abs
    change Integrable (fun ω ↦ c12 (S.worker ω) *
      ⟪S.gradSample (Xp₁ ω, S.ξ p₁ m₁ ω), U ω⟫) P at hg_int
    change Integrable (fun ω ↦ c12 (S.worker ω) * ⟪S.gradF (Xp₁ ω), U ω⟫) P at hfm_int
    change ∫ ω, c12 (S.worker ω) *
      ⟪S.gradSample (Xp₁ ω, S.ξ p₁ m₁ ω) - S.gradF (Xp₁ ω), U ω⟫ ∂P = 0 at hz
    have hdiff_eq : (fun ω ↦ c12 (S.worker ω) *
        ⟪S.gradSample (S.x p₁ ω, S.ξ p₁ m₁ ω) - S.gradF (S.x p₁ ω),
          S.gradF (S.x p₂ ω)⟫) =
        fun ω ↦ c12 (S.worker ω) *
          ⟪S.gradSample (Xp₁ ω, S.ξ p₁ m₁ ω) - S.gradF (Xp₁ ω), U ω⟫ := by
      ext ω; dsimp only [c12, Xp₁, U]; split_ifs <;> simp
    have hint : Integrable (fun ω ↦ c12 (S.worker ω) *
        ⟪S.gradSample (Xp₁ ω, S.ξ p₁ m₁ ω) - S.gradF (Xp₁ ω), U ω⟫) P := by
      have heq : (fun ω ↦ c12 (S.worker ω) *
          ⟪S.gradSample (Xp₁ ω, S.ξ p₁ m₁ ω) - S.gradF (Xp₁ ω), U ω⟫) =
          fun ω ↦ c12 (S.worker ω) * ⟪S.gradSample (Xp₁ ω, S.ξ p₁ m₁ ω), U ω⟫ -
            c12 (S.worker ω) * ⟪S.gradF (Xp₁ ω), U ω⟫ := by
        ext ω; rw [inner_sub_left, mul_sub]
      rw [heq]; exact hg_int.sub hfm_int
    rw [hdiff_eq]
    exact ⟨hint, hz⟩
  have hcross_int : Integrable (fun ω ↦ c (S.worker ω) * ⟪Bfn ω, Afn ω⟫) P :=
    integrable_bdd_mul_of_integrable (hc_m.comp S.worker_measurable) (fun _ ↦ hc_nn _)
      (fun _ ↦ hc_le _) (MemLp.integrable_inner (𝕜 := ℝ) hB_L2 hA_L2)
  have hcross_zero : ∫ ω, c (S.worker ω) * ⟪Bfn ω, Afn ω⟫ ∂P = 0 := by
    have hsplit_ba : (fun ω ↦ c (S.worker ω) * ⟪Bfn ω, Afn ω⟫) =
        fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M, ∑ p₁ ∈ Finset.range k, ∑ p₂ ∈ Finset.range k,
          (if S.worker ω k ≠ m₁ ∧ S.worker ω k ≠ m₂ ∧
              prevIter (S.worker ω) k m₁ = p₁ ∧ prevIter (S.worker ω) k m₂ = p₂ then
            c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m₁) *
              S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m₂)) else 0) *
            ⟪S.gradSample (S.x p₁ ω, S.ξ p₁ m₁ ω) - S.gradF (S.x p₁ ω),
              S.gradF (S.x p₂ ω)⟫ := by
      ext ω; dsimp only [Bfn, Afn]
      have hfilt : Finset.univ.erase (S.worker ω k) =
          Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) := by ext m; simp [ne_comm]
      rw [hfilt, sum_inner]
      simp_rw [inner_sum, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      by_cases h₁ : S.worker ω k ≠ m₁
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h₁ h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        rw [Finset.sum_eq_single (prevIter (S.worker ω) k m₁)]
        · rw [Finset.sum_eq_single (prevIter (S.worker ω) k m₂)]
          · by_cases h₂ : S.worker ω k ≠ m₂
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd h₂ h,
                ite_eq_left_iff.mpr fun h ↦ absurd ⟨h₁, h₂, rfl, rfl⟩ h,
                inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
            · simp [h₁, h₂]
          · intro p₂ _ hp₂; simp [hp₂.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 m₂)) hnot
        · intro p₁ _ hp₁; simp [hp₁.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (prevIter_lt (S.worker ω) hk1 m₁)) hnot
      · simp [h₁]
    rw [hsplit_ba]
    have hsum_int1 : ∀ m₁ m₂ : Fin M, ∀ p₁ ∈ Finset.range k,
        Integrable (fun ω ↦ ∑ p₂ ∈ Finset.range k,
          (if S.worker ω k ≠ m₁ ∧ S.worker ω k ≠ m₂ ∧
              prevIter (S.worker ω) k m₁ = p₁ ∧ prevIter (S.worker ω) k m₂ = p₂ then
            c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m₁) *
              S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m₂)) else 0) *
            ⟪S.gradSample (S.x p₁ ω, S.ξ p₁ m₁ ω) - S.gradF (S.x p₁ ω),
              S.gradF (S.x p₂ ω)⟫) P := fun m₁ m₂ p₁ hp₁ ↦
      integrable_finset_sum_fun _ fun p₂ hp₂ ↦ (hcross_term_zero m₁ m₂ p₁ hp₁ p₂ hp₂).1
    have hsum_int2 : ∀ m₁ m₂ : Fin M,
        Integrable (fun ω ↦ ∑ p₁ ∈ Finset.range k, ∑ p₂ ∈ Finset.range k,
          (if S.worker ω k ≠ m₁ ∧ S.worker ω k ≠ m₂ ∧
              prevIter (S.worker ω) k m₁ = p₁ ∧ prevIter (S.worker ω) k m₂ = p₂ then
            c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m₁) *
              S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m₂)) else 0) *
            ⟪S.gradSample (S.x p₁ ω, S.ξ p₁ m₁ ω) - S.gradF (S.x p₁ ω),
              S.gradF (S.x p₂ ω)⟫) P := fun m₁ m₂ ↦
      integrable_finset_sum_fun _ fun p₁ hp₁ ↦ hsum_int1 m₁ m₂ p₁ hp₁
    have hsum_int3 : ∀ m₁ : Fin M,
        Integrable (fun ω ↦ ∑ m₂ : Fin M, ∑ p₁ ∈ Finset.range k, ∑ p₂ ∈ Finset.range k,
          (if S.worker ω k ≠ m₁ ∧ S.worker ω k ≠ m₂ ∧
              prevIter (S.worker ω) k m₁ = p₁ ∧ prevIter (S.worker ω) k m₂ = p₂ then
            c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m₁) *
              S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m₂)) else 0) *
            ⟪S.gradSample (S.x p₁ ω, S.ξ p₁ m₁ ω) - S.gradF (S.x p₁ ω),
              S.gradF (S.x p₂ ω)⟫) P := fun m₁ ↦
      integrable_finset_sum_fun _ fun m₂ _ ↦ hsum_int2 m₁ m₂
    rw [integral_finset_sum_eq _ fun m₁ _ ↦ hsum_int3 m₁]
    exact Finset.sum_eq_zero fun m₁ _ ↦ by
      rw [integral_finset_sum_eq _ fun m₂ _ ↦ hsum_int2 m₁ m₂]
      exact Finset.sum_eq_zero fun m₂ _ ↦ by
        rw [integral_finset_sum_eq _ fun p₁ hp₁ ↦ hsum_int1 m₁ m₂ p₁ hp₁]
        exact Finset.sum_eq_zero fun p₁ hp₁ ↦ by
          rw [integral_finset_sum_eq _ fun p₂ hp₂ ↦ (hcross_term_zero m₁ m₂ p₁ hp₁ p₂ hp₂).1]
          exact Finset.sum_eq_zero fun p₂ hp₂ ↦ (hcross_term_zero m₁ m₂ p₁ hp₁ p₂ hp₂).2
  have hdiff_eq : (fun ω ↦ c (S.worker ω) * ‖S.x k ω - S.xHat K k ω‖ ^ 2) =
      fun ω ↦ c (S.worker ω) * ‖Bfn ω‖ ^ 2 +
        2 * (c (S.worker ω) * ⟪Bfn ω, Afn ω⟫) +
        c (S.worker ω) * ‖Afn ω‖ ^ 2 := by
    ext ω
    have hdiff := asyncSGDIter_sub_virtualIter (S.worker ω) (S.stepRule (S.worker ω))
      (S.toHetero.oracle ω) (S.x₀ ω) hk1 hkK
    rw [S.x_def, S.xHat_def, hdiff]
    have hdecomp : ∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          S.toHetero.oracle ω (prevIter (S.worker ω) k m) m
            (asyncSGDIter (S.worker ω) (S.stepRule (S.worker ω)) (S.toHetero.oracle ω) (S.x₀ ω)
              (prevIter (S.worker ω) k m)) = Bfn ω + Afn ω := by
      dsimp only [Bfn, Afn]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← smul_add, sub_add_cancel, S.toHetero_oracle, ← S.x_def]
    rw [hdecomp, norm_add_sq_real]; ring
  have hA_le : ∫ ω, c (S.worker ω) * ‖Afn ω‖ ^ 2 ∂P ≤
      ∫ ω, ∑ m : Fin M, (if S.worker ω k ≠ m then
        c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
        (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
    refine integral_mono hA_sq_int hf_sum_int fun ω ↦ ?_
    have hcard : ((Finset.univ.erase (S.worker ω k)).card : ℝ) = (M : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos M)), Nat.cast_one]
    have hcs := norm_sum_sq_le_card_mul_sum (Finset.univ.erase (S.worker ω k))
      (fun m ↦ S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
        S.gradF (S.x (prevIter (S.worker ω) k m) ω))
    rw [hcard] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (hc_nn (S.worker ω))
    have hfilt : Finset.univ.erase (S.worker ω k) =
        Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) := by ext m; simp [ne_comm]
    have hrhs_f : c (S.worker ω) * (((M : ℝ) - 1) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
        ‖S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) =
        ∑ m : Fin M, (if S.worker ω k ≠ m then
          c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) := by
      rw [hfilt, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs
      · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
      · ring
    exact hmul.trans_eq hrhs_f
  have hB_int : Integrable (fun ω ↦ c (S.worker ω) * ‖Bfn ω‖ ^ 2) P := hnoise_int
  calc ∫ ω, c (S.worker ω) * ‖S.x k ω - S.xHat K k ω‖ ^ 2 ∂P
      = ∫ ω, ((c (S.worker ω) * ‖Bfn ω‖ ^ 2 + 2 * (c (S.worker ω) * ⟪Bfn ω, Afn ω⟫)) +
          c (S.worker ω) * ‖Afn ω‖ ^ 2) ∂P := by rw [hdiff_eq]
    _ = ∫ ω, c (S.worker ω) * ‖Bfn ω‖ ^ 2 ∂P +
          2 * ∫ ω, c (S.worker ω) * ⟪Bfn ω, Afn ω⟫ ∂P +
          ∫ ω, c (S.worker ω) * ‖Afn ω‖ ^ 2 ∂P := by
        rw [integral_add
            (f := fun ω ↦ c (S.worker ω) * ‖Bfn ω‖ ^ 2 + 2 * (c (S.worker ω) * ⟪Bfn ω, Afn ω⟫))
            (g := fun ω ↦ c (S.worker ω) * ‖Afn ω‖ ^ 2)
            (hB_int.add (hcross_int.const_mul 2)) hA_sq_int,
          integral_add (f := fun ω ↦ c (S.worker ω) * ‖Bfn ω‖ ^ 2)
            (g := fun ω ↦ 2 * (c (S.worker ω) * ⟪Bfn ω, Afn ω⟫))
            hB_int (hcross_int.const_mul 2),
          integral_const_mul]
    _ = ∫ ω, c (S.worker ω) * ‖Bfn ω‖ ^ 2 ∂P + ∫ ω, c (S.worker ω) * ‖Afn ω‖ ^ 2 ∂P := by
        rw [hcross_zero, mul_zero, add_zero]
    _ ≤ ∫ ω, c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2 ∂P +
          ∫ ω, ∑ m : Fin M, (if S.worker ω k ≠ m then
            c (S.worker ω) * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2
            else 0) *
            (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P :=
        add_le_add hnoise_le hA_le
    _ = ∫ ω, c (S.worker ω) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            (S.σ ^ 2 + ((M : ℝ) - 1) *
              ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
        rw [hrhs_split, integral_add hσ_sum_int hf_sum_int]

end WeightedResidual

end Papers.arxiv_2206_07638
