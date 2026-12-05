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

public import Papers.arxiv_2206_07638.WeightedResidual

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Strongly Convex Weighted Distance Bound (Lemma 5)

Proves **Lemma 5**: the weighted residual bound
`𝔼 [2 L ∑_{k=1}^K γ̂_k P̂_k ‖x_k - x̂_k‖^2]` for smooth `μ`-strongly convex Asynchronous SGD
under `stronglyConvexStepRule`, generalized to any weight exponent `0 ≤ r ≤ μ`.

## Main declarations

- `Papers.arxiv_2206_07638.strongly_convex_distance_term_le`

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Appendix D.2,  (lines 901–953):
  `strongly_convex_distance_term_le`.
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

private theorem integrable_bdd_mul_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c f : α → ℝ} {B : ℝ} (hc_m : Measurable c) (hc_nn : ∀ a, 0 ≤ c a) (hc_le : ∀ a, c a ≤ B)
    (hf_int : Integrable f μ) :
    Integrable (fun a ↦ c a * f a) μ := by
  refine (hf_int.norm.const_mul B).mono' (hc_m.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn a)]
  exact mul_le_mul_of_nonneg_right (hc_le a) (abs_nonneg (f a))

section StronglyConvexDistance

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]

/-- Weighted Lemma 5 multiplied by an arbitrary
bounded nonnegative measurable schedule weight `q : (ℕ → Fin M) → ℝ`. -/
theorem strongly_convex_distance_term_mul_le
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {L μ B r : ℝ} {xStar : E} {K : ℕ}
    (hsmooth : TauCeti.HasLipschitzGrad L F S.gradF)
    (hL : 0 < L) (hμ : 0 < μ) (_hμL : μ ≤ L) (hB : 0 < B) (hσ : 0 < S.σ)
    (hr0 : 0 ≤ r) (hrμ : r ≤ μ)
    (hmin : IsMinOn F Set.univ xStar) (hK : 1 ≤ K)
    (hstep : S.stepRule = stronglyConvexStepRule K L μ B S.σ)
    {q : (ℕ → Fin M) → ℝ} {Bq : ℝ}
    (hq_m : Measurable q) (hq_nn : ∀ w, 0 ≤ q w) (hq_le : ∀ w, q w ≤ Bq) :
    let γm := stronglyConvexStepMax M K L μ B S.σ
    Integrable (fun ω ↦ q (S.worker ω) * (2 * L * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2)) P ∧
    Integrable (fun ω ↦ q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 +
      ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
      (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
      (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar))) P ∧
    ∫ ω, q (S.worker ω) * (2 * L * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P ≤
      ∫ ω, q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
        (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
        (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) ∂P := by
  classical
  set γm := stronglyConvexStepMax M K L μ B S.σ
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hBq : 0 ≤ Bq := (hq_nn (fun _ ↦ ⟨0, NeZero.pos M⟩)).trans (hq_le _)
  have hγm_pos : 0 < γm := stronglyConvexStepMax_pos (NeZero.pos M) hK hL hμ hB hσ
  have hγm_8ML : γm ≤ 1 / (8 * (M : ℝ) * L) := by
    dsimp only [γm]; rw [stronglyConvexStepMax_def]; exact min_le_left _ _
  have hγ_delay : ∀ w n, S.stepRule w n ≤
      Real.exp (-μ * (truncDelay w K n : ℝ) / (4 * (M : ℝ) * L)) /
        (4 * L * (truncDelay w K n : ℝ)) := fun w n ↦ by
    rw [hstep]; exact (stronglyConvexStepRule_le K L μ B S.σ w n).1
  have hγ_max : ∀ w n, S.stepRule w n ≤ γm := fun w n ↦ by
    rw [hstep]; exact (stronglyConvexStepRule_le K L μ B S.σ w n).2.1
  have hγHatW_m : ∀ k, Measurable (fun w : ℕ → Fin M ↦ hatStepSize w K (S.stepRule w) k) :=
    fun k ↦ S.toHetero.stepRule_hat_measurable K k
  have hW_m : ∀ k, Measurable (fun w : ℕ → Fin M ↦
      hatWeight r (hatStepSize w K (S.stepRule w)) k) := fun k ↦ by
    simp_rw [hatWeight_def]
    exact Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hγHatW_m j))
  have hW_le : ∀ w, ∀ k ∈ Finset.Icc 1 K, hatWeight r (hatStepSize w K (S.stepRule w)) k ≤
      Real.exp (r * (K : ℝ) * S.stepBound) := fun w k hk ↦ by
    rw [hatWeight_def, Real.exp_le_exp]
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hsum : ∑ j ∈ Finset.Icc 1 k, hatStepSize w K (S.stepRule w) j ≤
        (K : ℝ) * S.stepBound := by
      have hsub : ∑ j ∈ Finset.Icc 1 k, hatStepSize w K (S.stepRule w) j ≤
          ∑ _j ∈ Finset.Icc 1 k, S.stepBound :=
        Finset.sum_le_sum fun j _ ↦ by rw [hatStepSize_def]; exact S.stepRule_le _ _
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsub
      have hk_le : ((k + 1 - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (show k + 1 - 1 ≤ K by omega)
      exact hsub.trans (mul_le_mul_of_nonneg_right hk_le S.stepBound_nonneg)
    have hr' := mul_le_mul_of_nonneg_left hsum hr0
    linarith
  have hγHat_eq : ∀ ω k, hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k = S.γHat K ω k :=
    fun ω k ↦ by rw [S.γHat_def, hatStepSize_def]
  have hP_eq : ∀ ω k, hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k =
      hatWeight r (S.γHat K ω) k := fun ω k ↦ by
    simp_rw [hatWeight_def, hγHat_eq ω]
  let Bw : ℝ := Real.exp (r * (K : ℝ) * S.stepBound)
  have hBw_nn : 0 ≤ Bw := (Real.exp_pos _).le
  have hterm_k : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦
        (q (S.worker ω) * (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k *
          hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k)) *
          ‖S.x k ω - S.xHat K k ω‖ ^ 2) P ∧
      Integrable (fun ω ↦
        (q (S.worker ω) * (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k *
          hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k)) *
          ∑ m ∈ Finset.univ.erase (S.worker ω k),
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
              (S.σ ^ 2 + ((M : ℝ) - 1) *
                ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P ∧
      ∫ ω, (q (S.worker ω) * (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k *
          hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k)) *
          ‖S.x k ω - S.xHat K k ω‖ ^ 2 ∂P ≤
        ∫ ω, (q (S.worker ω) * (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k *
            hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k)) *
            ∑ m ∈ Finset.univ.erase (S.worker ω k),
              (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
                (S.σ ^ 2 + ((M : ℝ) - 1) *
                  ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := fun k hk ↦ by
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    let ck : (ℕ → Fin M) → ℝ := fun w ↦
      q w * (hatStepSize w K (S.stepRule w) k * hatWeight r (hatStepSize w K (S.stepRule w)) k)
    have hck_m : Measurable ck := hq_m.mul ((hγHatW_m k).mul (hW_m k))
    have hck_nn : ∀ w, 0 ≤ ck w := fun w ↦ mul_nonneg (hq_nn w)
      (mul_nonneg (by rw [hatStepSize_def]; exact S.stepRule_nonneg _ _) (hatWeight_pos _ _ _).le)
    have hck_le : ∀ w, ck w ≤ Bq * (S.stepBound * Bw) := fun w ↦
      mul_le_mul (hq_le w) (mul_le_mul (by rw [hatStepSize_def]; exact S.stepRule_le _ _)
        (hW_le w k hk) (hatWeight_pos _ _ _).le S.stepBound_nonneg)
        (mul_nonneg (by rw [hatStepSize_def]; exact S.stepRule_nonneg _ _)
          (hatWeight_pos _ _ _).le) hBq
    exact S.integral_mul_norm_sub_virtualIter_sq_le_tight hk1 hkK hck_m hck_nn hck_le
  have hx0_sq_int : Integrable (fun ω ↦ q (S.worker ω) * ‖S.x₀ ω - xStar‖ ^ 2) P :=
    integrable_bdd_mul_of_integrable (hq_m.comp S.worker_measurable) (fun _ ↦ hq_nn _)
      (fun _ ↦ hq_le _) ((memLp_two_iff_integrable_sq_norm
        (S.x₀_stronglyMeasurable.sub stronglyMeasurable_const).aestronglyMeasurable).mp
        (S.x₀_memLp.sub (memLp_const xStar)))
  have h_γW_int : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦ q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k)) P :=
    fun k hk ↦ by
      refine integrable_bdd_mul_of_integrable (hq_m.comp S.worker_measurable) (fun _ ↦ hq_nn _)
        (fun _ ↦ hq_le _) ?_
      have heq_f : (fun ω ↦ S.γHat K ω k * hatWeight r (S.γHat K ω) k) = fun ω ↦
          hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k *
            hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k := by
        ext ω; rw [hγHat_eq ω, hP_eq ω]
      rw [heq_f]
      refine (integrable_const (S.stepBound * Bw)).mono' ?_
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact (((hγHatW_m k).mul (hW_m k)).comp S.worker_measurable).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (by rw [hγHat_eq ω]; exact S.γHat_nonneg K ω k)
          (hatWeight_pos _ _ _).le)]
        exact mul_le_mul (by rw [hγHat_eq ω]; exact S.γHat_le K ω k)
          (hW_le (S.worker ω) k hk) (hatWeight_pos _ _ _).le S.stepBound_nonneg
  have h_γWF_int : ∀ k ∈ Finset.Icc 1 K, Integrable (fun ω ↦
      q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar))) P :=
    fun k hk ↦ by
      let ck : (ℕ → Fin M) → ℝ := fun w ↦
        q w * (hatStepSize w K (S.stepRule w) k * hatWeight r (hatStepSize w K (S.stepRule w)) k)
      have hm_c : Measurable ck := hq_m.mul ((hγHatW_m k).mul (hW_m k))
      have hF_int := integrable_sub_of_hasLipschitzGrad hsmooth hmin
        (S.x_stronglyMeasurable k) (S.x_memLp k)
      have hres := integrable_bdd_mul_of_integrable (hm_c.comp S.worker_measurable)
        (fun ω ↦ mul_nonneg (hq_nn _)
          (mul_nonneg (by rw [hatStepSize_def]; exact S.stepRule_nonneg _ _)
            (hatWeight_pos _ _ _).le))
        (fun ω ↦ mul_le_mul (hq_le _) (mul_le_mul (by rw [hatStepSize_def]; exact S.stepRule_le _ _)
          (hW_le (S.worker ω) k hk) (hatWeight_pos _ _ _).le S.stepBound_nonneg)
          (mul_nonneg (by rw [hatStepSize_def]; exact S.stepRule_nonneg _ _)
            (hatWeight_pos _ _ _).le) hBq) hF_int
      refine hres.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      change q (S.worker ω) * (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k *
        hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k) *
          (F (S.x k ω) - F xStar) = _
      rw [hγHat_eq ω, hP_eq ω, mul_assoc]
  have hlhs_int : Integrable (fun ω ↦ q (S.worker ω) * (2 * L * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2)) P := by
    have heq : (fun ω ↦ q (S.worker ω) * (2 * L * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2)) =
        fun ω ↦ 2 * L * ∑ k ∈ Finset.Icc 1 K,
          (q (S.worker ω) * (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k *
            hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k)) *
            ‖S.x k ω - S.xHat K k ω‖ ^ 2 := by
      ext ω; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hγHat_eq ω, hP_eq ω]; ring
    rw [heq]; exact (integrable_finset_sum_fun _ fun k hk ↦ (hterm_k k hk).1).const_mul _
  have hmid_int : Integrable (fun ω ↦ 2 * L * ∑ k ∈ Finset.Icc 1 K,
      (q (S.worker ω) * (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k *
        hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k)) *
        ∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            (S.σ ^ 2 + ((M : ℝ) - 1) *
              ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P :=
    (integrable_finset_sum_fun _ fun k hk ↦ (hterm_k k hk).2.1).const_mul _
  have hrhs_int : Integrable (fun ω ↦ q (S.worker ω) *
      (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
        (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
        (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar))) P := by
    have heq : (fun ω ↦ q (S.worker ω) *
        (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
          (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
          (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
            S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar))) =
        fun ω ↦
          ((q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2) +
            (q (S.worker ω) * ‖S.x₀ ω - xStar‖ ^ 2) / 32) +
            (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K,
              q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k)) +
            (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
              q (S.worker ω) *
                (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) := by
      ext ω
      rw [mul_add, mul_add, mul_add]
      have hsum1 : q (S.worker ω) * ((S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * hatWeight r (S.γHat K ω) k) =
        (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K,
          q (S.worker ω) * (S.γHat K ω k * hatWeight r (S.γHat K ω) k) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsum2 : q (S.worker ω) * ((1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 K,
          q (S.worker ω) *
            (S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum1, hsum2]
      ring
    rw [heq]
    have hq_const_int : Integrable (fun ω ↦ q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2)) P :=
      integrable_bdd_mul_of_integrable (hq_m.comp S.worker_measurable) (fun _ ↦ hq_nn _)
        (fun _ ↦ hq_le _) (integrable_const _)
    exact ((hq_const_int.add (hx0_sq_int.div_const 32)).add
      ((integrable_finset_sum_fun _ h_γW_int).const_mul _)).add
      ((integrable_finset_sum_fun _ h_γWF_int).const_mul _)
  refine ⟨hlhs_int, hrhs_int, ?_⟩
  have hstep1 : ∫ ω, q (S.worker ω) * (2 * L * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P ≤
      ∫ ω, 2 * L * ∑ k ∈ Finset.Icc 1 K,
        (q (S.worker ω) * (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k *
          hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k)) *
          ∑ m ∈ Finset.univ.erase (S.worker ω k),
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
              (S.σ ^ 2 + ((M : ℝ) - 1) *
                ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
    have heq_l : (fun ω ↦ q (S.worker ω) * (2 * L * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2)) =
        fun ω ↦ 2 * L * ∑ k ∈ Finset.Icc 1 K,
          (q (S.worker ω) * (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k *
            hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k)) *
            ‖S.x k ω - S.xHat K k ω‖ ^ 2 := by
      ext ω; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hγHat_eq ω, hP_eq ω]; ring
    rw [heq_l, integral_const_mul, integral_const_mul,
      integral_finset_sum_eq _ fun k hk ↦ (hterm_k k hk).1,
      integral_finset_sum_eq _ fun k hk ↦ (hterm_k k hk).2.1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun k hk ↦ (hterm_k k hk).2.2
  have hpt2 : ∀ ω, 2 * L * ∑ k ∈ Finset.Icc 1 K,
      (q (S.worker ω) * (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k *
        hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k)) *
        ∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ≤
      q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
        (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
        (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) := fun ω ↦ by
    set w := S.worker ω
    set γH : ℕ → ℝ := hatStepSize w K (S.stepRule w)
    set P_w : ℕ → ℝ := hatWeight r γH
    have hγH_eq : ∀ k, γH k = S.γHat K ω k := fun k ↦ hγHat_eq ω k
    have hP_eq' : ∀ k, P_w k = hatWeight r (S.γHat K ω) k := fun k ↦ by
      dsimp only [P_w]; simp_rw [hatWeight_def, hγH_eq]
    have hγH_nn : ∀ i, 0 ≤ γH i := fun i ↦ by rw [hγH_eq]; exact S.γHat_nonneg K ω i
    have hγH_le : ∀ i, γH i ≤ γm := fun i ↦ by
      dsimp only [γH]; rw [hatStepSize_def]; exact hγ_max w _
    have hM1_nn : (0 : ℝ) ≤ (M : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos M))
      linarith
    have hlem10 := sum_worker_delay_product_eq w K
      (fun k ↦ γH k * P_w k)
      (fun j ↦ S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x j ω)‖ ^ 2)
      (fun n ↦ (S.stepRule w n) ^ 2)
    have hrearr : ∑ k ∈ Finset.Icc 1 K,
        (γH k * P_w k) * ∑ m ∈ Finset.univ.erase (w k),
          (S.stepRule w (nextIter w K k m)) ^ 2 *
            (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter w k m) ω)‖ ^ 2) =
        (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x 0 ω)‖ ^ 2) *
          (∑ m : Fin M, (S.stepRule w (nextIter w K 1 m)) ^ 2 *
            ∑ j ∈ Finset.Icc 1 (min (nextIter w K 1 m - 1) K), γH j * P_w j) +
        ∑ k ∈ Finset.Ico 1 K,
          (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x k ω)‖ ^ 2) *
            (S.stepRule w (nextIter w K (k + 1) (w k))) ^ 2 *
            ∑ j ∈ Finset.Icc (k + 1)
              (min (nextIter w K (k + 1) (w k) - 1) K), γH j * P_w j := by
      rw [← hlem10]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hexp_delay : ∀ d : ℕ, Real.exp (-μ * (d : ℝ) / (4 * (M : ℝ) * L)) ≤
        Real.exp (-r * γm * (d : ℝ)) := fun d ↦ by
      rw [Real.exp_le_exp]
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hprod : r * γm ≤ μ / (4 * (M : ℝ) * L) := by
        calc r * γm ≤ μ * γm := mul_le_mul_of_nonneg_right hrμ hγm_pos.le
          _ ≤ μ * (1 / (8 * (M : ℝ) * L)) := mul_le_mul_of_nonneg_left hγm_8ML hμ.le
          _ ≤ μ / (4 * (M : ℝ) * L) := by
              have hle : (1 / (8 * (M : ℝ) * L)) ≤ 1 / (4 * (M : ℝ) * L) := by
                rw [one_div_le_one_div (by positivity) (by positivity)]; nlinarith
              calc μ * (1 / (8 * (M : ℝ) * L)) ≤ μ * (1 / (4 * (M : ℝ) * L)) :=
                    mul_le_mul_of_nonneg_left hle hμ.le
                _ = μ / (4 * (M : ℝ) * L) := by ring
      have hprod_d := mul_le_mul_of_nonneg_right hprod hd_nn
      calc -μ * (d : ℝ) / (4 * (M : ℝ) * L) = -(μ / (4 * (M : ℝ) * L) * (d : ℝ)) := by ring
        _ ≤ -(r * γm * (d : ℝ)) := neg_le_neg hprod_d
        _ = -r * γm * (d : ℝ) := by ring
    have hstep_cancel : ∀ n : ℕ, ∀ d : ℕ, 1 ≤ d → d ≤ truncDelay w K n →
        (S.stepRule w n) ^ 2 * ((d : ℝ) * Real.exp (r * γm * (d : ℝ))) ≤
          S.stepRule w n / (4 * L) := fun n d hd1 hd_le ↦ by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      have hτ_pos : (0 : ℝ) < (truncDelay w K n : ℝ) := Nat.cast_pos.mpr (truncDelay_pos w K n)
      have hτ_le_exp := hexp_delay (truncDelay w K n)
      have hd_real : (d : ℝ) ≤ (truncDelay w K n : ℝ) := by exact_mod_cast hd_le
      have hexp_mono : Real.exp (r * γm * (d : ℝ)) ≤
          Real.exp (r * γm * (truncDelay w K n : ℝ)) := by
        rw [Real.exp_le_exp]; exact mul_le_mul_of_nonneg_left hd_real (mul_nonneg hr0 hγm_pos.le)
      have h1 : S.stepRule w n * ((d : ℝ) * Real.exp (r * γm * (d : ℝ))) ≤ 1 / (4 * L) := by
        have hstep_n : S.stepRule w n ≤
            Real.exp (-r * γm * (truncDelay w K n : ℝ)) / (4 * L * (truncDelay w K n : ℝ)) :=
          (hγ_delay w n).trans (div_le_div_of_nonneg_right hτ_le_exp (by positivity))
        calc S.stepRule w n * ((d : ℝ) * Real.exp (r * γm * (d : ℝ)))
            ≤ (Real.exp (-r * γm * (truncDelay w K n : ℝ)) / (4 * L * (truncDelay w K n : ℝ))) *
                ((truncDelay w K n : ℝ) * Real.exp (r * γm * (truncDelay w K n : ℝ))) :=
              mul_le_mul hstep_n
                (mul_le_mul hd_real hexp_mono (Real.exp_pos _).le (by positivity))
                (by positivity) (by positivity)
          _ = (Real.exp (-r * γm * (truncDelay w K n : ℝ)) *
                Real.exp (r * γm * (truncDelay w K n : ℝ))) *
                ((truncDelay w K n : ℝ) / (4 * L * (truncDelay w K n : ℝ))) := by ring
          _ = 1 / (4 * L) := by
              rw [← Real.exp_add, show -r * γm * (truncDelay w K n : ℝ) +
                r * γm * (truncDelay w K n : ℝ) = 0 by ring, Real.exp_zero, one_mul]
              field_simp [hL.ne', hτ_pos.ne']
      calc (S.stepRule w n) ^ 2 * ((d : ℝ) * Real.exp (r * γm * (d : ℝ)))
          = S.stepRule w n * (S.stepRule w n * ((d : ℝ) * Real.exp (r * γm * (d : ℝ)))) := by ring
        _ ≤ S.stepRule w n * (1 / (4 * L)) :=
            mul_le_mul_of_nonneg_left h1 (S.stepRule_nonneg w n)
        _ = S.stepRule w n / (4 * L) := by ring
    have hinit_part :
        (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x 0 ω)‖ ^ 2) *
          (∑ m : Fin M, (S.stepRule w (nextIter w K 1 m)) ^ 2 *
            ∑ j ∈ Finset.Icc 1 (min (nextIter w K 1 m - 1) K), γH j * P_w j) ≤
        (S.σ ^ 2 * (M : ℝ) * γm ^ 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) / (4 * L) := by
      have hsum_m :
          ∑ m : Fin M, (S.stepRule w (nextIter w K 1 m)) ^ 2 *
            ∑ j ∈ Finset.Icc 1 (min (nextIter w K 1 m - 1) K), γH j * P_w j ≤
          (M : ℝ) * γm ^ 2 / (4 * L) := by
        calc _ ≤ ∑ _m : Fin M, (γm ^ 2 / (4 * L)) := Finset.sum_le_sum fun m _ ↦ ?_
          _ = (M : ℝ) * γm ^ 2 / (4 * L) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        set n := nextIter w K 1 m
        set u := min (n - 1) K
        rcases eq_or_ne u 0 with hu0 | hu_pos
        · rw [hu0, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, mul_zero]
          positivity
        · have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu_pos
          have hu_le_τ : u ≤ truncDelay w K n := by
            rw [truncDelay_nextIter_one w hK m]
            exact min_le_min (Nat.sub_le n 1) le_rfl
          have hsum_j : ∑ j ∈ Finset.Icc 1 u, γH j * P_w j ≤
              γm * ((u : ℝ) * Real.exp (r * γm * (u : ℝ))) := by
            calc ∑ j ∈ Finset.Icc 1 u, γH j * P_w j
                ≤ ∑ _j ∈ Finset.Icc 1 u, γm * Real.exp (r * γm * (u : ℝ)) :=
                  Finset.sum_le_sum fun j hj ↦ mul_le_mul (hγH_le j)
                    ((hatWeight_mono hr0 hγH_nn (Finset.mem_Icc.mp hj).2).trans
                      (by simpa [hatWeight_zero] using
                        hatWeight_le_mul_exp hr0 hγH_le (Nat.zero_le u)))
                    (hatWeight_pos _ _ _).le hγm_pos.le
              _ = ((Finset.Icc 1 u).card : ℝ) * (γm * Real.exp (r * γm * (u : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = γm * ((u : ℝ) * Real.exp (r * γm * (u : ℝ))) := by
                  rw [Nat.card_Icc, show u + 1 - 1 = u by omega]; ring
          calc (S.stepRule w n) ^ 2 * ∑ j ∈ Finset.Icc 1 u, γH j * P_w j
              ≤ γm * ((S.stepRule w n) ^ 2 * ((u : ℝ) * Real.exp (r * γm * (u : ℝ)))) := by
                have hmul := mul_le_mul_of_nonneg_left hsum_j (sq_nonneg (S.stepRule w n))
                linarith
            _ ≤ γm * (S.stepRule w n / (4 * L)) :=
                mul_le_mul_of_nonneg_left (hstep_cancel n u hu1 hu_le_τ) hγm_pos.le
            _ ≤ γm ^ 2 / (4 * L) :=
                (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hγ_max w n)
                  (by positivity)) hγm_pos.le).trans_eq (by ring)
      have hgf0_le : ‖S.gradF (S.x 0 ω)‖ ^ 2 ≤ L ^ 2 * ‖S.x₀ ω - xStar‖ ^ 2 := by
        rw [S.x_zero]; have hlip := hsmooth.lipschitz (S.x₀ ω) xStar
        rw [hsmooth.grad_eq_zero_of_isMin hmin, sub_zero] at hlip
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
      have hb0_le : S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x 0 ω)‖ ^ 2 ≤
          S.σ ^ 2 + (M : ℝ) * L ^ 2 * ‖S.x₀ ω - xStar‖ ^ 2 := by
        have h1 : ((M : ℝ) - 1) * ‖S.gradF (S.x 0 ω)‖ ^ 2 ≤
            (M : ℝ) * (L ^ 2 * ‖S.x₀ ω - xStar‖ ^ 2) :=
          mul_le_mul (by linarith) hgf0_le (sq_nonneg _) (Nat.cast_nonneg M)
        linarith
      have hprod := mul_le_mul hb0_le hsum_m
        (Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγH_nn j) (hatWeight_pos _ _ _).le))
        (by positivity)
      have hγm2_le : (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 ≤ 1 / 64 := by
        have h1 : (M : ℝ) * L * γm ≤ 1 / 8 := by
          have hm := mul_le_mul_of_nonneg_left hγm_8ML (by positivity : 0 ≤ (M : ℝ) * L)
          have hr : (M : ℝ) * L * (1 / (8 * (M : ℝ) * L)) = 1 / 8 := by
            field_simp [hMpos.ne', hL.ne']
          linarith
        have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (M : ℝ) * L * γm) h1 2
        calc (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 = ((M : ℝ) * L * γm) ^ 2 := by ring
          _ ≤ (1 / 8 : ℝ) ^ 2 := hsq
          _ = 1 / 64 := by norm_num
      have hquad : (M : ℝ) * L ^ 2 * ‖S.x₀ ω - xStar‖ ^ 2 * ((M : ℝ) * γm ^ 2 / (4 * L)) ≤
          (1 / 64 : ℝ) * (‖S.x₀ ω - xStar‖ ^ 2 / (4 * L)) := by
        have hl : (M : ℝ) * L ^ 2 * ‖S.x₀ ω - xStar‖ ^ 2 * ((M : ℝ) * γm ^ 2 / (4 * L)) =
            ((M : ℝ) ^ 2 * L ^ 2 * γm ^ 2) * (‖S.x₀ ω - xStar‖ ^ 2 / (4 * L)) := by ring
        rw [hl]
        exact mul_le_mul_of_nonneg_right hγm2_le (by positivity)
      have h_eq_add : (S.σ ^ 2 + (M : ℝ) * L ^ 2 * ‖S.x₀ ω - xStar‖ ^ 2) *
          ((M : ℝ) * γm ^ 2 / (4 * L)) =
          (S.σ ^ 2 * (M : ℝ) * γm ^ 2) / (4 * L) +
            (M : ℝ) * L ^ 2 * ‖S.x₀ ω - xStar‖ ^ 2 * ((M : ℝ) * γm ^ 2 / (4 * L)) := by ring
      have h_eq_rhs : (S.σ ^ 2 * (M : ℝ) * γm ^ 2) / (4 * L) +
          (‖S.x₀ ω - xStar‖ ^ 2 / 32) / (4 * L) =
          (S.σ ^ 2 * (M : ℝ) * γm ^ 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) / (4 * L) := by ring
      have h_half : (1 / 64 : ℝ) * (‖S.x₀ ω - xStar‖ ^ 2 / (4 * L)) ≤
          (‖S.x₀ ω - xStar‖ ^ 2 / 32) / (4 * L) := by
        have hnn : 0 ≤ ‖S.x₀ ω - xStar‖ ^ 2 / (4 * L) := by positivity
        linarith [show (‖S.x₀ ω - xStar‖ ^ 2 / 32) / (4 * L) =
          (1 / 32 : ℝ) * (‖S.x₀ ω - xStar‖ ^ 2 / (4 * L)) by ring]
      calc (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x 0 ω)‖ ^ 2) *
          (∑ m : Fin M, (S.stepRule w (nextIter w K 1 m)) ^ 2 *
            ∑ j ∈ Finset.Icc 1 (min (nextIter w K 1 m - 1) K), γH j * P_w j)
          ≤ (S.σ ^ 2 + (M : ℝ) * L ^ 2 * ‖S.x₀ ω - xStar‖ ^ 2) *
              ((M : ℝ) * γm ^ 2 / (4 * L)) := hprod
        _ = (S.σ ^ 2 * (M : ℝ) * γm ^ 2) / (4 * L) +
              (M : ℝ) * L ^ 2 * ‖S.x₀ ω - xStar‖ ^ 2 * ((M : ℝ) * γm ^ 2 / (4 * L)) := h_eq_add
        _ ≤ (S.σ ^ 2 * (M : ℝ) * γm ^ 2) / (4 * L) +
              (‖S.x₀ ω - xStar‖ ^ 2 / 32) / (4 * L) := by
            linarith [hquad, h_half]
        _ = (S.σ ^ 2 * (M : ℝ) * γm ^ 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) / (4 * L) := h_eq_rhs
    have htail_part :
        ∑ k ∈ Finset.Ico 1 K,
          (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x k ω)‖ ^ 2) *
            (S.stepRule w (nextIter w K (k + 1) (w k))) ^ 2 *
            ∑ j ∈ Finset.Icc (k + 1)
              (min (nextIter w K (k + 1) (w k) - 1) K), γH j * P_w j ≤
        (S.σ ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, γH k * P_w k +
          (1 / 4) * ∑ k ∈ Finset.Icc 1 K, γH k * P_w k * (F (S.x k ω) - F xStar)) / (4 * L) := by
      have hterm : ∀ k ∈ Finset.Ico 1 K,
          (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x k ω)‖ ^ 2) *
            (S.stepRule w (nextIter w K (k + 1) (w k))) ^ 2 *
            ∑ j ∈ Finset.Icc (k + 1)
              (min (nextIter w K (k + 1) (w k) - 1) K), γH j * P_w j ≤
          (S.σ ^ 2 * γm * (γH k * P_w k) +
            (1 / 4) * (γH k * P_w k * (F (S.x k ω) - F xStar))) / (4 * L) := fun k hk ↦ by
        obtain ⟨hk1, hklt⟩ := Finset.mem_Ico.mp hk
        set n := nextIter w K (k + 1) (w k)
        set u := min (n - 1) K
        rcases lt_or_ge u (k + 1) with hu_lt | hu_ge
        · have hemp : Finset.Icc (k + 1) u = ∅ := by
            ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
          rw [hemp, Finset.sum_empty, mul_zero]
          have hF_nn : 0 ≤ F (S.x k ω) - F xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
          exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hγm_pos.le)
            (mul_nonneg (hγH_nn k) (hatWeight_pos _ _ _).le))
            (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (hγH_nn k)
              (hatWeight_pos _ _ _).le) hF_nn))) (by positivity)
        · set d := u - k
          have hd1 : 1 ≤ d := by omega
          have hd_le_τ : d ≤ truncDelay w K n := by
            rw [truncDelay_nextIter_succ w hk1 hklt.le]
            exact le_trans (by omega) (le_max_right _ _)
          have hsum_j : ∑ j ∈ Finset.Icc (k + 1) u, γH j * P_w j ≤
              γm * P_w k * ((d : ℝ) * Real.exp (r * γm * (d : ℝ))) := by
            calc ∑ j ∈ Finset.Icc (k + 1) u, γH j * P_w j
                ≤ ∑ _j ∈ Finset.Icc (k + 1) u, γm * (P_w k * Real.exp (r * γm * (d : ℝ))) :=
                  Finset.sum_le_sum fun j hj ↦ mul_le_mul (hγH_le j)
                    ((hatWeight_mono hr0 hγH_nn (Finset.mem_Icc.mp hj).2).trans
                      (by simpa [show u - k = d by rfl] using
                        hatWeight_le_mul_exp hr0 hγH_le (show k ≤ u by omega)))
                    (hatWeight_pos _ _ _).le hγm_pos.le
              _ = ((Finset.Icc (k + 1) u).card : ℝ) *
                    (γm * (P_w k * Real.exp (r * γm * (d : ℝ)))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = γm * P_w k * ((d : ℝ) * Real.exp (r * γm * (d : ℝ))) := by
                  rw [Nat.card_Icc, show u + 1 - (k + 1) = d by omega]; ring
          have hcancel := hstep_cancel n d hd1 hd_le_τ
          have hγ_eq : S.stepRule w n = γH k := by
            dsimp only [γH, n]; rw [hatStepSize_def]
          have hmid_le : (S.stepRule w n) ^ 2 * ∑ j ∈ Finset.Icc (k + 1) u, γH j * P_w j ≤
              γm * (γH k * P_w k) / (4 * L) := by
            calc (S.stepRule w n) ^ 2 * ∑ j ∈ Finset.Icc (k + 1) u, γH j * P_w j
                ≤ (S.stepRule w n) ^ 2 * (γm * P_w k * ((d : ℝ) * Real.exp (r * γm * (d : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hsum_j (sq_nonneg _)
              _ = γm * P_w k * ((S.stepRule w n) ^ 2 * ((d : ℝ) * Real.exp (r * γm * (d : ℝ)))) :=
                  by ring
              _ ≤ γm * P_w k * (S.stepRule w n / (4 * L)) :=
                  mul_le_mul_of_nonneg_left hcancel (mul_nonneg hγm_pos.le (hatWeight_pos _ _ _).le)
              _ = γm * (γH k * P_w k) / (4 * L) := by rw [hγ_eq]; ring
          have hbk : S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x k ω)‖ ^ 2 ≤
              S.σ ^ 2 + 2 * (M : ℝ) * L * (F (S.x k ω) - F xStar) := by
            have hsm := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin (S.x k ω)
            have h1 : ((M : ℝ) - 1) * ‖S.gradF (S.x k ω)‖ ^ 2 ≤
                (M : ℝ) * (2 * L * (F (S.x k ω) - F xStar)) :=
              mul_le_mul (by linarith) hsm (sq_nonneg _) (Nat.cast_nonneg M)
            linarith
          have hF_nn : 0 ≤ F (S.x k ω) - F xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
          have hprod := mul_le_mul hbk hmid_le (mul_nonneg (sq_nonneg _)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγH_nn j) (hatWeight_pos _ _ _).le))
            (by positivity)
          have h2MLγ : 2 * (M : ℝ) * L * γm ≤ 1 / 4 := by
            have hm := mul_le_mul_of_nonneg_left hγm_8ML (by positivity : 0 ≤ 2 * (M : ℝ) * L)
            have hr : 2 * (M : ℝ) * L * (1 / (8 * (M : ℝ) * L)) = 1 / 4 := by
              field_simp [hMpos.ne', hL.ne']; ring
            linarith
          have hgrad_part : 2 * (M : ℝ) * L * (F (S.x k ω) - F xStar) *
                (γm * (γH k * P_w k) / (4 * L)) ≤
              (1 / 4) * (γH k * P_w k * (F (S.x k ω) - F xStar)) / (4 * L) := by
            have hrew : 2 * (M : ℝ) * L * (F (S.x k ω) - F xStar) *
                  (γm * (γH k * P_w k) / (4 * L)) =
                (2 * (M : ℝ) * L * γm) * (γH k * P_w k * (F (S.x k ω) - F xStar) / (4 * L)) :=
              by ring
            rw [hrew]
            exact (mul_le_mul_of_nonneg_right h2MLγ (div_nonneg (mul_nonneg
              (mul_nonneg (hγH_nn k) (hatWeight_pos _ _ _).le) hF_nn) (by positivity))).trans_eq
              (by ring)
          linarith [hprod, hgrad_part, show (S.σ ^ 2 + 2 * (M : ℝ) * L * (F (S.x k ω) - F xStar)) *
              (γm * (γH k * P_w k) / (4 * L)) =
              S.σ ^ 2 * γm * (γH k * P_w k) / (4 * L) +
                2 * (M : ℝ) * L * (F (S.x k ω) - F xStar) * (γm * (γH k * P_w k) / (4 * L)) by
              ring,
            show S.σ ^ 2 * γm * (γH k * P_w k) / (4 * L) +
                (1 / 4) * (γH k * P_w k * (F (S.x k ω) - F xStar)) / (4 * L) =
              (S.σ ^ 2 * γm * (γH k * P_w k) +
                (1 / 4) * (γH k * P_w k * (F (S.x k ω) - F xStar))) / (4 * L) by ring]
      have hsub : Finset.Ico 1 K ⊆ Finset.Icc 1 K := fun k hk ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
      calc ∑ k ∈ Finset.Ico 1 K,
            (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x k ω)‖ ^ 2) *
              (S.stepRule w (nextIter w K (k + 1) (w k))) ^ 2 *
              ∑ j ∈ Finset.Icc (k + 1)
                (min (nextIter w K (k + 1) (w k) - 1) K), γH j * P_w j
          ≤ ∑ k ∈ Finset.Ico 1 K,
              (S.σ ^ 2 * γm * (γH k * P_w k) +
                (1 / 4) * (γH k * P_w k * (F (S.x k ω) - F xStar))) / (4 * L) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ Finset.Icc 1 K,
              (S.σ ^ 2 * γm * (γH k * P_w k) +
                (1 / 4) * (γH k * P_w k * (F (S.x k ω) - F xStar))) / (4 * L) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
              div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hγm_pos.le)
                (mul_nonneg (hγH_nn k) (hatWeight_pos _ _ _).le))
                (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (hγH_nn k)
                  (hatWeight_pos _ _ _).le) (sub_nonneg.mpr (hmin (Set.mem_univ _))))))
                (by positivity)
        _ = (S.σ ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, γH k * P_w k +
              (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
                γH k * P_w k * (F (S.x k ω) - F xStar)) / (4 * L) := by
            simp_rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h4L : 4 * L * ∑ k ∈ Finset.Icc 1 K,
        (γH k * P_w k) * ∑ m ∈ Finset.univ.erase (w k),
          (S.stepRule w (nextIter w K k m)) ^ 2 *
            (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter w k m) ω)‖ ^ 2) ≤
        S.σ ^ 2 * (M : ℝ) * γm ^ 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
          S.σ ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
          (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
            S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar) := by
      have hdiv_add :
          (S.σ ^ 2 * (M : ℝ) * γm ^ 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) / (4 * L) +
            (S.σ ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, γH k * P_w k +
              (1 / 4) * ∑ k ∈ Finset.Icc 1 K, γH k * P_w k * (F (S.x k ω) - F xStar)) / (4 * L) =
          (S.σ ^ 2 * (M : ℝ) * γm ^ 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
            S.σ ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, γH k * P_w k +
            (1 / 4) * ∑ k ∈ Finset.Icc 1 K, γH k * P_w k * (F (S.x k ω) - F xStar)) / (4 * L) := by
        ring
      have hsum_le : ∑ k ∈ Finset.Icc 1 K,
          (γH k * P_w k) * ∑ m ∈ Finset.univ.erase (w k),
            (S.stepRule w (nextIter w K k m)) ^ 2 *
              (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter w k m) ω)‖ ^ 2) ≤
          (S.σ ^ 2 * (M : ℝ) * γm ^ 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
            S.σ ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, γH k * P_w k +
            (1 / 4) * ∑ k ∈ Finset.Icc 1 K, γH k * P_w k * (F (S.x k ω) - F xStar)) / (4 * L) :=
        hrearr.trans_le ((add_le_add hinit_part htail_part).trans_eq hdiv_add)
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 4 * L)
      have hr : 4 * L * ((S.σ ^ 2 * (M : ℝ) * γm ^ 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
          S.σ ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, γH k * P_w k +
          (1 / 4) * ∑ k ∈ Finset.Icc 1 K, γH k * P_w k * (F (S.x k ω) - F xStar)) / (4 * L)) =
          S.σ ^ 2 * (M : ℝ) * γm ^ 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
            S.σ ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
            (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
              S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar) := by
        simp_rw [hγH_eq, hP_eq']; field_simp [hL.ne']
      linarith
    have h2L : 2 * L * ∑ k ∈ Finset.Icc 1 K,
        (γH k * P_w k) * ∑ m ∈ Finset.univ.erase (w k),
          (S.stepRule w (nextIter w K k m)) ^ 2 *
            (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter w k m) ω)‖ ^ 2) ≤
        S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
          (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
          (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
            S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar) := by
      have hx0_nn : 0 ≤ ‖S.x₀ ω - xStar‖ ^ 2 := sq_nonneg _
      have hF_sum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (S.γHat_nonneg K ω k)
          (hatWeight_pos _ _ _).le) (sub_nonneg.mpr (hmin (Set.mem_univ _)))
      linarith [h4L, hx0_nn, hF_sum_nn]
    have hq_mul := mul_le_mul_of_nonneg_left h2L (hq_nn w)
    have hlhs_eq : 2 * L * ∑ k ∈ Finset.Icc 1 K,
        (q w * (γH k * P_w k)) * ∑ m ∈ Finset.univ.erase (w k),
          (S.stepRule w (nextIter w K k m)) ^ 2 *
            (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter w k m) ω)‖ ^ 2) =
        q w * (2 * L * ∑ k ∈ Finset.Icc 1 K,
          (γH k * P_w k) * ∑ m ∈ Finset.univ.erase (w k),
            (S.stepRule w (nextIter w K k m)) ^ 2 *
              (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter w k m) ω)‖ ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith [hq_mul, hlhs_eq]
  have hexp2 : ∫ ω, 2 * L * ∑ k ∈ Finset.Icc 1 K,
      (q (S.worker ω) * (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω)) k *
        hatWeight r (hatStepSize (S.worker ω) K (S.stepRule (S.worker ω))) k)) *
        ∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            (S.σ ^ 2 + ((M : ℝ) - 1) *
              ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P ≤
      ∫ ω, q (S.worker ω) * (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
        (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
        (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) ∂P :=
    integral_mono hmid_int hrhs_int hpt2
  exact hstep1.trans hexp2

/-- **Lemma 5**: weighted residual bound for
smooth `μ`-strongly convex Asynchronous SGD, generalized to any `0 ≤ r ≤ μ`. Uses the orthogonal
factor-`1` weighted residual decomposition so the variance terms carry the exact `/ 2` factors of
`submission.tex` line 904. -/
theorem strongly_convex_distance_term_le
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {L μ B r : ℝ} {xStar : E} {K : ℕ}
    (hsmooth : TauCeti.HasLipschitzGrad L F S.gradF)
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hB : 0 < B) (hσ : 0 < S.σ)
    (hr0 : 0 ≤ r) (hrμ : r ≤ μ)
    (hmin : IsMinOn F Set.univ xStar) (hK : 1 ≤ K)
    (hstep : S.stepRule = stronglyConvexStepRule K L μ B S.σ) :
    let γm := stronglyConvexStepMax M K L μ B S.σ
    Integrable (fun ω ↦ 2 * L * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) P ∧
    Integrable (fun ω ↦ S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
      (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
      (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) P ∧
    ∫ ω, (2 * L * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * hatWeight r (S.γHat K ω) k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P ≤
      S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + (∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P) / 32 +
        (S.σ ^ 2 * γm / 2) *
          ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k ∂P +
        (1 / 4) * ∫ ω, ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar) ∂P := by
  set γm := stronglyConvexStepMax M K L μ B S.σ
  obtain ⟨hlhs, hrhs, hle⟩ := strongly_convex_distance_term_mul_le S hsmooth hL hμ hμL hB hσ
    hr0 hrμ hmin hK hstep (q := fun _ ↦ (1 : ℝ)) (Bq := 1)
    measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  simp only [one_mul] at hlhs hrhs hle
  have hW_le : ∀ ω, ∀ k ∈ Finset.Icc 1 K,
      hatWeight r (S.γHat K ω) k ≤ Real.exp (r * (K : ℝ) * S.stepBound) := fun ω k hk ↦ by
    rw [hatWeight_def, Real.exp_le_exp]
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hsum : ∑ j ∈ Finset.Icc 1 k, S.γHat K ω j ≤ (K : ℝ) * S.stepBound := by
      have h1 : ∑ j ∈ Finset.Icc 1 k, S.γHat K ω j ≤ ∑ _j ∈ Finset.Icc 1 k, S.stepBound :=
        Finset.sum_le_sum fun j _ ↦ S.γHat_le K ω j
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k + 1 - 1 ≤ K by omega))
        S.stepBound_nonneg)
    have hr' := mul_le_mul_of_nonneg_left hsum hr0
    linarith
  have hγW_m : ∀ k, Measurable (fun ω ↦ S.γHat K ω k * hatWeight r (S.γHat K ω) k) := fun k ↦ by
    refine (S.γHat_measurable K k).mul ?_
    simp_rw [hatWeight_def]
    exact Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ S.γHat_measurable K j))
  let Bw := Real.exp (r * (K : ℝ) * S.stepBound)
  have hsum_γW_int :
      Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k) P :=
    integrable_finset_sum_fun _ fun k hk ↦ by
      refine (integrable_const (S.stepBound * Bw)).mono' (hγW_m k).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (S.γHat_nonneg K ω k) (hatWeight_pos _ _ _).le)]
      exact mul_le_mul (S.γHat_le K ω k) (hW_le ω k hk) (hatWeight_pos _ _ _).le S.stepBound_nonneg
  have hsum_γWF_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) P :=
    integrable_finset_sum_fun _ fun k hk ↦ by
      have hF_int := integrable_sub_of_hasLipschitzGrad hsmooth hmin
        (S.x_stronglyMeasurable k) (S.x_memLp k)
      exact integrable_bdd_mul_of_integrable (hγW_m k)
        (fun ω ↦ mul_nonneg (S.γHat_nonneg K ω k) (hatWeight_pos _ _ _).le)
        (fun ω ↦ mul_le_mul (S.γHat_le K ω k) (hW_le ω k hk) (hatWeight_pos _ _ _).le
          S.stepBound_nonneg)
        hF_int
  have hx0_int : Integrable (fun ω ↦ ‖S.x₀ ω - xStar‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (S.x₀_stronglyMeasurable.sub stronglyMeasurable_const).aestronglyMeasurable).mp
      (S.x₀_memLp.sub (memLp_const xStar))
  have hc_int : Integrable (fun _ : Ω ↦ S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2) P := integrable_const _
  have hx0_div_int : Integrable (fun ω ↦ ‖S.x₀ ω - xStar‖ ^ 2 / 32) P := hx0_int.div_const 32
  have h12_int : Integrable (fun ω ↦ S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 +
      ‖S.x₀ ω - xStar‖ ^ 2 / 32) P :=
    hc_int.add hx0_div_int
  have h123_int : Integrable (fun ω ↦
      (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) +
      (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k) P :=
    h12_int.add (hsum_γW_int.const_mul _)
  have h1 : ∫ ω, (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) ∂P =
      S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + (∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P) / 32 := by
    rw [integral_add hc_int hx0_div_int, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_div]
  have h2 : ∫ ω, ((S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32) +
      (S.σ ^ 2 * γm / 2) *
        ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k) ∂P =
      S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + (∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P) / 32 +
        (S.σ ^ 2 * γm / 2) *
          ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k ∂P := by
    rw [integral_add h12_int (hsum_γW_int.const_mul _), h1, integral_const_mul]
  have hrhs_eq : ∫ ω, (S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + ‖S.x₀ ω - xStar‖ ^ 2 / 32 +
      (S.σ ^ 2 * γm / 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k +
      (1 / 4) * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar)) ∂P =
      S.σ ^ 2 * (M : ℝ) * γm ^ 2 / 2 + (∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P) / 32 +
        (S.σ ^ 2 * γm / 2) *
          ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight r (S.γHat K ω) k ∂P +
        (1 / 4) * ∫ ω, ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * hatWeight r (S.γHat K ω) k * (F (S.x k ω) - F xStar) ∂P := by
    rw [integral_add h123_int (hsum_γWF_int.const_mul _), h2, integral_const_mul]
  exact ⟨hlhs, hrhs, hle.trans_eq hrhs_eq⟩

end StronglyConvexDistance

end Papers.arxiv_2206_07638
