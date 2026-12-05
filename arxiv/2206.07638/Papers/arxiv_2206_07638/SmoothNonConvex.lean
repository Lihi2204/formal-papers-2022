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

public import Papers.arxiv_2206_07638.SmoothDescent

import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Smooth Non-Convex Asynchronous SGD (Lemmas 7–8 and Theorem 3.3)

Proves the smooth non-convex convergence guarantee for Asynchronous SGD with delay-adaptive
stepsizes, using shared virtual-iterate descent and random
categorical output infrastructure from `SmoothDescent.lean`:

- **Lemma 7**: `smooth_nonconvex_term_bound`.
- **Lemma 8**:
  `smooth_nonconvex_stepsize_lower_bound`.
- **Theorem 3.3**: `smooth_nonconvex_grad_sq_le` and
  `smooth_nonconvex_random_output_grad_sq_le` with explicit constant `c_4 = 189`.

## Main declarations

- `Papers.arxiv_2206_07638.nonConvexStepMax`
- `Papers.arxiv_2206_07638.nonConvexStepRule`
- `Papers.arxiv_2206_07638.nonConvexStepMax_def`
- `Papers.arxiv_2206_07638.nonConvexStepRule_def`
- `Papers.arxiv_2206_07638.smooth_nonconvex_term_bound`
- `Papers.arxiv_2206_07638.smooth_nonconvex_stepsize_lower_bound`
- `Papers.arxiv_2206_07638.smooth_nonconvex_grad_sq_le`
- `Papers.arxiv_2206_07638.smooth_nonconvex_random_output_grad_sq_le`

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Section 4, Theorem 3 (, item ,
  lines 443–452): `nonConvexStepMax`, `nonConvexStepRule`, `smooth_nonconvex_grad_sq_le`,
  `smooth_nonconvex_random_output_grad_sq_le`.
- Appendix D.3, Lemma 7 (, lines 1103–1134):
  `smooth_nonconvex_term_bound`.
- Appendix D.3, Lemma 8 (, lines 1136–1164):
  `smooth_nonconvex_stepsize_lower_bound`.
- Appendix D.3 (`\eqref{eq:def-random-non-convex-output}`, lines 1201–1211):
  `weightedGradSq`, `randomWeightedOutput`.

## Source notes (proof steps)

In Appendix D.3 (line 1145), `1 / (4 L τ(k))` for `τ(k) ≤ 3 M` is `≥ 1 / (12 M L) ≥ γ_max / 6`
(rather than `1 / (6 L)`), and counting step `K` gives at least `2 K / 3` terms of size
`≥ γ_max / 6`, still yielding Lemma 8 `∑ γ̂_k ≥ K γ_max / 9`; similarly line 1194 uses
`𝔼[F(x̂_1) - F^*] ≤ Δ + M L σ^2 γ_max^2 / 2` (changing `2` on line 1199 to `6` and preserving the
Theorem 3.3 bound with `c_4 = 189`).
-/

public section

open MeasureTheory ProbabilityTheory Finset BigOperators
open scoped RealInnerProductSpace NNReal ENNReal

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

private theorem integral_add_add_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ a, (f a + g a + h a) ∂μ = ∫ a, f a ∂μ + ∫ a, g a ∂μ + ∫ a, h a ∂μ := by
  rw [integral_add (f := fun a ↦ f a + g a) (g := h) (hf.add hg) hh,
    integral_add (f := f) (g := g) hf hg]

private theorem sum_Icc_sub_telescope (f : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (f k - f (k + 1)) = f 1 - f (K + 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hK
  induction t with
  | zero => simp
  | succ t ih =>
    have hins : Finset.Icc 1 (1 + (t + 1)) = insert (1 + (t + 1)) (Finset.Icc 1 (1 + t)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega),
      show 1 + t + 1 = 1 + (t + 1) by omega]; ring

/-- Delay-independent stepsize cap `γ_max = min { 1 / (2 M L), √(Δ / (K L σ^2)) }` from
`\eqref{eq:non-convex-gm}` (Theorem 3.3, line 446 / line 1175). -/
noncomputable def nonConvexStepMax (M K : ℕ) (L Δ σ : ℝ) : ℝ :=
  min (1 / (2 * (M : ℝ) * L)) (Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2)))

/-- Delay-adaptive smooth non-convex stepsize rule `γ_k = min { 1 / (4 L τ_K(k)), γ_max }` from
Theorem 3.3 (, line 446). -/
noncomputable def nonConvexStepRule {M : ℕ} [NeZero M] (K : ℕ) (L Δ σ : ℝ)
    (w : ℕ → Fin M) (k : ℕ) : ℝ :=
  min (1 / (4 * L * (truncDelay w K k : ℝ))) (nonConvexStepMax M K L Δ σ)

/-- Defining formula for `nonConvexStepMax`. -/
theorem nonConvexStepMax_def (M K : ℕ) (L Δ σ : ℝ) :
    nonConvexStepMax M K L Δ σ =
      min (1 / (2 * (M : ℝ) * L)) (Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2))) := by
  unfold nonConvexStepMax; rfl

/-- Defining formula for `nonConvexStepRule`. -/
theorem nonConvexStepRule_def {M : ℕ} [NeZero M] (K : ℕ) (L Δ σ : ℝ)
    (w : ℕ → Fin M) (k : ℕ) :
    nonConvexStepRule K L Δ σ w k =
      min (1 / (4 * L * (truncDelay w K k : ℝ))) (nonConvexStepMax M K L Δ σ) := by
  unfold nonConvexStepRule; rfl

/-- Positivity of `nonConvexStepMax` when `1 ≤ M`, `1 ≤ K`, `0 < L`, `0 < Δ`, `0 < σ`. -/
theorem nonConvexStepMax_pos {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) {L Δ σ : ℝ}
    (hL : 0 < L) (hΔ : 0 < Δ) (hσ : 0 < σ) :
    0 < nonConvexStepMax M K L Δ σ := by
  rw [nonConvexStepMax_def]
  have hM' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  exact lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))

/-- Measurability of `nonConvexStepRule K L Δ σ · k`. -/
theorem nonConvexStepRule_measurable {M : ℕ} [NeZero M] (K : ℕ) (L Δ σ : ℝ) (k : ℕ) :
    Measurable (fun w : ℕ → Fin M ↦ nonConvexStepRule K L Δ σ w k) := by
  have hfn : (fun w : ℕ → Fin M ↦ nonConvexStepRule K L Δ σ w k) =
      (fun d : ℕ ↦ min (1 / (4 * L * (d : ℝ))) (nonConvexStepMax M K L Δ σ)) ∘
        fun w : ℕ → Fin M ↦ truncDelay w K k := by
    ext w; simp [nonConvexStepRule_def]
  rw [hfn]; exact (measurable_of_countable _).comp (truncDelay_comp_measurable K k)

/-- Nonnegativity of `nonConvexStepRule` when `0 < L`. -/
theorem nonConvexStepRule_nonneg {M : ℕ} [NeZero M] (K : ℕ) {L Δ σ : ℝ}
    (hL : 0 < L) (w : ℕ → Fin M) (k : ℕ) :
    0 ≤ nonConvexStepRule K L Δ σ w k := by
  rw [nonConvexStepRule_def, nonConvexStepMax_def]
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have htau : (0 : ℝ) < (truncDelay w K k : ℝ) := Nat.cast_pos.mpr (truncDelay_pos w K k)
  exact le_min (by positivity) (le_min (by positivity) (Real.sqrt_nonneg _))

/-- **Lemma 8**: for every worker schedule `w` and
`1 ≤ K`, the future stepsize sum satisfies `∑_{k=1}^K γ̂_k ≥ K * γ_max / 9`. -/
theorem smooth_nonconvex_stepsize_lower_bound {M : ℕ} [NeZero M] (w : ℕ → Fin M) {K : ℕ}
    (hK : 1 ≤ K) {L Δ σ : ℝ} (hL : 0 < L) :
    (K : ℝ) * nonConvexStepMax M K L Δ σ / 9 ≤
      ∑ k ∈ Finset.Icc 1 K, hatStepSize w K (nonConvexStepRule K L Δ σ w) k := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hγm_nn : 0 ≤ nonConvexStepMax M K L Δ σ := by
    rw [nonConvexStepMax_def]; exact le_min (by positivity) (Real.sqrt_nonneg _)
  have hlb := sum_hatStepSize_ge_of_small_delay_ge w hK
    (γ := nonConvexStepRule K L Δ σ w) (γmin := nonConvexStepMax M K L Δ σ / 6)
    (div_nonneg hγm_nn (by norm_num)) (nonConvexStepRule_nonneg K hL w) fun n htau ↦ by
      rw [nonConvexStepRule_def]; refine le_min ?_ (by linarith)
      have hγm_le : nonConvexStepMax M K L Δ σ ≤ 1 / (2 * (M : ℝ) * L) := min_le_left _ _
      have htau_pos : (0 : ℝ) < (truncDelay w K n : ℝ) := Nat.cast_pos.mpr (truncDelay_pos w K n)
      have htau_le : (truncDelay w K n : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast htau
      have h1 : 1 / (12 * (M : ℝ) * L) ≤ 1 / (4 * L * (truncDelay w K n : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h2 : nonConvexStepMax M K L Δ σ / 6 ≤ 1 / (12 * (M : ℝ) * L) := by
        calc nonConvexStepMax M K L Δ σ / 6
            ≤ (1 / (2 * (M : ℝ) * L)) / 6 := div_le_div_of_nonneg_right hγm_le (by norm_num)
          _ = 1 / (12 * (M : ℝ) * L) := by ring
      exact h2.trans h1
  linarith

private lemma async_γHat_measurable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M) (K k : ℕ) :
    Measurable (fun ω ↦ S.γHat K ω k) := S.toHetero.γHat_measurable K k

private lemma async_γHat_nonneg {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M) (K : ℕ) (ω : Ω) (k : ℕ) :
    0 ≤ S.γHat K ω k := S.toHetero.γHat_nonneg K ω k

private lemma async_gradF_x_memLp {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M) (k : ℕ) :
    MemLp (fun ω ↦ S.gradF (S.x k ω)) 2 P := S.toHetero.gradFm_x_memLp ⟨0, NeZero.pos M⟩ k

/-- **Lemma 7**: in the smooth non-convex homogeneous setting
with stepsize `nonConvexStepRule K L Δ σ`,
`𝔼[(L^2 / 2) ∑_{k=1}^K γ̂_k ‖x_k - x̂_k‖^2] ≤ Δ / 8 + (L σ^2 γ_max / 4) (M γ_max + 𝔼[∑ γ̂_k])`
`+ (1 / 8) 𝔼[∑ γ̂_k ‖∇F(x_k)‖^2]`. -/
theorem smooth_nonconvex_term_bound
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {L Δ : ℝ} {xStar : E} {K : ℕ}
    (hK : 1 ≤ K) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F S.gradF)
    (hmin : IsMinOn F Set.univ xStar)
    (hinit : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ)
    (hstep : S.stepRule = nonConvexStepRule K L Δ S.σ) :
    let γm := nonConvexStepMax M K L Δ S.σ
    Integrable (fun ω ↦ (L ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) P ∧
    Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) P ∧
    Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2) P ∧
    ∫ ω, ((L ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P ≤
      Δ / 8 +
        (L * S.σ ^ 2 * γm / 4) * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
        (1 / 8) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 ∂P := by
  intro γm
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hγm_nn : 0 ≤ γm := by
    dsimp [γm]; rw [nonConvexStepMax_def]; exact le_min (by positivity) (Real.sqrt_nonneg _)
  have hγm_le_ML : γm ≤ 1 / (2 * (M : ℝ) * L) := min_le_left _ _
  have hrule_le_γm : ∀ w n, S.stepRule w n ≤ γm := fun w n ↦ by
    rw [hstep, nonConvexStepRule_def]; exact min_le_right _ _
  have hrule_le_tau : ∀ w n, S.stepRule w n ≤ 1 / (4 * L * (truncDelay w K n : ℝ)) := fun w n ↦ by
    rw [hstep, nonConvexStepRule_def]; exact min_le_left _ _
  have hγHat_le_γm : ∀ ω k, S.γHat K ω k ≤ γm := fun ω k ↦ by
    rw [S.γHat_def]; exact hrule_le_γm _ _
  have hγHat_nn := async_γHat_nonneg S K
  have hsum_γHat_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) P :=
    integrable_finset_sum_fun _ fun k _ ↦
      (integrable_const γm).mono' (async_γHat_measurable S K k).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hγHat_nn ω k)]; exact hγHat_le_γm ω k)
  have hsum_γgrad_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2) P :=
    integrable_finset_sum_fun _ fun k _ ↦ by
      have hL2 := async_gradF_x_memLp S k
      have hsq := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
      refine (hsq.const_mul γm).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact ((async_γHat_measurable S K k).mul ((continuous_pow 2).measurable.comp
          (S.gradF_stronglyMeasurable.comp_measurable
            (S.x_measurable k)).norm.measurable)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (hγHat_nn ω k) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hγHat_le_γm ω k) (sq_nonneg _)
  have hdiff_sq_int : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦ ‖S.x k ω - S.xHat K k ω‖ ^ 2) P := fun k hk ↦ by
    have hL2 := (S.x_memLp k).sub (S.xHat_memLp (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
    exact (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  have hlhs_int : Integrable (fun ω ↦ (L ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) P :=
    (integrable_finset_sum_fun _ fun k hk ↦ by
      have hk1 := (Finset.mem_Icc.mp hk).1; have hkK := (Finset.mem_Icc.mp hk).2
      refine ((hdiff_sq_int k hk).const_mul γm).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact ((async_γHat_measurable S K k).mul ((continuous_pow 2).measurable.comp
          ((S.x_stronglyMeasurable k).sub
            (S.xHat_stronglyMeasurable hk1 hkK)).norm.measurable)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (hγHat_nn ω k) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hγHat_le_γm ω k) (sq_nonneg _)).const_mul _
  refine ⟨hlhs_int, hsum_γHat_int, hsum_γgrad_int, ?_⟩
  have hlem2 := fun k (hk : k ∈ Finset.Icc 1 K) ↦
    expect_norm_asyncSGDIter_sub_virtualIter_sq_le S
      (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hstep1 : ∫ ω, ((L ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P ≤
      L ^ 2 * γm * ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
    have hpt1 : ∀ ω, (L ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2 ≤
        (L ^ 2 / 2) * γm * ∑ k ∈ Finset.Icc 1 K, ‖S.x k ω - S.xHat K k ω‖ ^ 2 := fun ω ↦ by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hγHat_le_γm ω k) (sq_nonneg _)
    calc ∫ ω, ((L ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 K,
            S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P
        ≤ ∫ ω, ((L ^ 2 / 2) * γm * ∑ k ∈ Finset.Icc 1 K, ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P :=
          integral_mono hlhs_int ((integrable_finset_sum_fun _ hdiff_sq_int).const_mul _) hpt1
      _ = (L ^ 2 / 2) * γm * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖S.x k ω - S.xHat K k ω‖ ^ 2 ∂P := by
          rw [integral_const_mul, integral_finset_sum_eq _ hdiff_sq_int]
      _ ≤ (L ^ 2 / 2) * γm * ∑ k ∈ Finset.Icc 1 K,
            (2 * ∫ ω, ∑ m ∈ Finset.univ.erase (S.worker ω k),
              (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
                (S.σ ^ 2 + ((M : ℝ) - 1) *
                  ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ (hlem2 k hk).2) (by positivity)
      _ = L ^ 2 * γm * ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (S.worker ω k),
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
              (S.σ ^ 2 + ((M : ℝ) - 1) *
                ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
          rw [← Finset.mul_sum, ← integral_finset_sum_eq _ fun k hk ↦ (hlem2 k hk).1]; ring
  have hpt2 : ∀ ω,
      L ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ≤
      (1 / 8) * (F (S.x₀ ω) - F xStar) +
        (L * S.σ ^ 2 * γm / 4) * ((M : ℝ) * γm + ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
        (1 / 8) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 := fun ω ↦ by
    let b : ℕ → ℝ := fun j ↦ S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x j ω)‖ ^ 2
    have hM1_nn : (0 : ℝ) ≤ (M : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (NeZero.pos M); linarith
    have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ add_nonneg (sq_nonneg _) (mul_nonneg hM1_nn (sq_nonneg _))
    have hb_le : ∀ j, b j ≤ S.σ ^ 2 + (M : ℝ) * ‖S.gradF (S.x j ω)‖ ^ 2 := fun j ↦ by
      dsimp [b]; nlinarith [sq_nonneg ‖S.gradF (S.x j ω)‖]
    have hsum_eq := (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦
      show (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            b (prevIter (S.worker ω) k m) =
          (1 : ℝ) * b (prevIter (S.worker ω) k m) *
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 by ring).trans
      (sum_worker_delay_product_eq (S.worker ω) K (fun _ ↦ (1 : ℝ)) b
        (fun n ↦ (S.stepRule (S.worker ω) n) ^ 2))
    have hpart1 : b 0 * (∑ m : Fin M,
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 *
            ∑ _j ∈ Finset.Icc 1 (min (nextIter (S.worker ω) K 1 m - 1) K), (1 : ℝ)) ≤
        (1 / (4 * L)) * (b 0 * ((M : ℝ) * γm)) := by
      have hinner : ∑ m : Fin M,
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 *
              ∑ _j ∈ Finset.Icc 1 (min (nextIter (S.worker ω) K 1 m - 1) K), (1 : ℝ) ≤
          (1 / (4 * L)) * ((M : ℝ) * γm) :=
        calc _ ≤ ∑ m : Fin M,
              (1 / (4 * L)) * S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) :=
            Finset.sum_le_sum fun m _ ↦ stepSize_sq_mul_init_window_le (S.worker ω) hK
              (by norm_num) hL (S.stepRule_nonneg (S.worker ω)) (hrule_le_tau (S.worker ω)) m
          _ ≤ ∑ _m : Fin M, (1 / (4 * L)) * γm :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hrule_le_γm _ _) (by positivity)
          _ = (1 / (4 * L)) * ((M : ℝ) * γm) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      calc b 0 * _ ≤ b 0 * ((1 / (4 * L)) * ((M : ℝ) * γm)) :=
            mul_le_mul_of_nonneg_left hinner (hb_nn 0)
        _ = (1 / (4 * L)) * (b 0 * ((M : ℝ) * γm)) := by ring
    have hpart2 : ∑ k ∈ Finset.Ico 1 K,
          b k * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) ^ 2 *
            ∑ _j ∈ Finset.Icc (k + 1)
              (min (nextIter (S.worker ω) K (k + 1) (S.worker ω k) - 1) K), (1 : ℝ) ≤
        (1 / (4 * L)) * ∑ k ∈ Finset.Icc 1 K,
          (S.σ ^ 2 + (M : ℝ) * ‖S.gradF (S.x k ω)‖ ^ 2) * S.γHat K ω k := by
      have hIco_le : ∑ k ∈ Finset.Ico 1 K,
            b k * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) ^ 2 *
              ∑ _j ∈ Finset.Icc (k + 1)
                (min (nextIter (S.worker ω) K (k + 1) (S.worker ω k) - 1) K), (1 : ℝ) ≤
          ∑ k ∈ Finset.Ico 1 K,
            (1 / (4 * L)) * ((S.σ ^ 2 + (M : ℝ) * ‖S.gradF (S.x k ω)‖ ^ 2) * S.γHat K ω k) :=
        Finset.sum_le_sum fun k hk ↦ by
          have hw := hatStepSize_sq_mul_window_le (S.worker ω)
            (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2 (by norm_num) hL
            (S.stepRule_nonneg (S.worker ω)) (hrule_le_tau (S.worker ω))
          rw [hatStepSize_def] at hw; rw [S.γHat_def]
          calc b k * (S.stepRule (S.worker ω)
                  (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) ^ 2 *
                ∑ _j ∈ Finset.Icc (k + 1)
                  (min (nextIter (S.worker ω) K (k + 1) (S.worker ω k) - 1) K), (1 : ℝ)
              = b k * ((S.stepRule (S.worker ω)
                    (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) ^ 2 *
                  ∑ _j ∈ Finset.Icc (k + 1)
                    (min (nextIter (S.worker ω) K (k + 1) (S.worker ω k) - 1) K), (1 : ℝ)) := by
                  ring
            _ ≤ b k * ((1 / (4 * L)) *
                  S.stepRule (S.worker ω) (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) :=
                mul_le_mul_of_nonneg_left hw (hb_nn k)
            _ ≤ (S.σ ^ 2 + (M : ℝ) * ‖S.gradF (S.x k ω)‖ ^ 2) * ((1 / (4 * L)) *
                  S.stepRule (S.worker ω) (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) :=
                mul_le_mul_of_nonneg_right (hb_le k)
                  (mul_nonneg (by positivity) (S.stepRule_nonneg _ _))
            _ = (1 / (4 * L)) * ((S.σ ^ 2 + (M : ℝ) * ‖S.gradF (S.x k ω)‖ ^ 2) *
                  S.stepRule (S.worker ω) (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) := by
                ring
      calc _ ≤ (1 / (4 * L)) * ∑ k ∈ Finset.Ico 1 K,
              (S.σ ^ 2 + (M : ℝ) * ‖S.gradF (S.x k ω)‖ ^ 2) * S.γHat K ω k := by
            rw [Finset.mul_sum]; exact hIco_le
        _ ≤ (1 / (4 * L)) * ∑ k ∈ Finset.Icc 1 K,
              (S.σ ^ 2 + (M : ℝ) * ‖S.gradF (S.x k ω)‖ ^ 2) * S.γHat K ω k :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega)
              fun k _ _ ↦ mul_nonneg (by positivity) (hγHat_nn ω k)) (by positivity)
    have hMLγ : (M : ℝ) * L * γm ≤ 1 / 2 := by
      have hML_pos : 0 < 2 * (M : ℝ) * L := by positivity
      have := mul_le_mul_of_nonneg_left hγm_le_ML hML_pos.le
      have h1 : 2 * (M : ℝ) * L * (1 / (2 * (M : ℝ) * L)) = 1 := by field_simp [hML_pos.ne']
      linarith
    have hb0_term : (L * γm / 4) * (b 0 * ((M : ℝ) * γm)) ≤
        (L * S.σ ^ 2 * γm / 4) * ((M : ℝ) * γm) + (1 / 8) * (F (S.x₀ ω) - F xStar) := by
      have hgrad0 : ‖S.gradF (S.x 0 ω)‖ ^ 2 ≤ 2 * L * (F (S.x₀ ω) - F xStar) := by
        rw [S.x_zero]; exact hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin (S.x₀ ω)
      have hb0_le : b 0 ≤ S.σ ^ 2 + (M : ℝ) * (2 * L * (F (S.x₀ ω) - F xStar)) := by
        linarith [hb_le 0, mul_le_mul_of_nonneg_left hgrad0 hM.le]
      have hF_nn : 0 ≤ F (S.x₀ ω) - F xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
      have hsq : ((M : ℝ) * L * γm) ^ 2 ≤ 1 / 4 := by
        have hnn : 0 ≤ (M : ℝ) * L * γm := by positivity
        nlinarith [hMLγ]
      have hcoeff : (L * γm / 4) * ((M : ℝ) * (2 * L) * ((M : ℝ) * γm)) ≤ 1 / 8 := by
        rw [show (L * γm / 4) * ((M : ℝ) * (2 * L) * ((M : ℝ) * γm)) =
          ((M : ℝ) * L * γm) ^ 2 / 2 by ring]; linarith
      calc (L * γm / 4) * (b 0 * ((M : ℝ) * γm))
          ≤ (L * γm / 4) * ((S.σ ^ 2 + (M : ℝ) * (2 * L * (F (S.x₀ ω) - F xStar))) *
              ((M : ℝ) * γm)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb0_le (by positivity))
              (by positivity)
        _ = (L * S.σ ^ 2 * γm / 4) * ((M : ℝ) * γm) +
              ((L * γm / 4) * ((M : ℝ) * (2 * L) * ((M : ℝ) * γm))) * (F (S.x₀ ω) - F xStar) := by
            ring
        _ ≤ (L * S.σ ^ 2 * γm / 4) * ((M : ℝ) * γm) + (1 / 8) * (F (S.x₀ ω) - F xStar) := by
            linarith [mul_le_mul_of_nonneg_right hcoeff hF_nn]
    have hmul_L2 : L ^ 2 * γm * ((1 / (4 * L)) * (b 0 * ((M : ℝ) * γm)) +
          (1 / (4 * L)) * ∑ k ∈ Finset.Icc 1 K,
            (S.σ ^ 2 + (M : ℝ) * ‖S.gradF (S.x k ω)‖ ^ 2) * S.γHat K ω k) =
        (L * γm / 4) * (b 0 * ((M : ℝ) * γm)) +
          (L * S.σ ^ 2 * γm / 4) * (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
          ((M : ℝ) * L * γm / 4) * ∑ k ∈ Finset.Icc 1 K,
            S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 := by
      have hsplit : (∑ k ∈ Finset.Icc 1 K,
            (S.σ ^ 2 + (M : ℝ) * ‖S.gradF (S.x k ω)‖ ^ 2) * S.γHat K ω k) =
          S.σ ^ 2 * (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
            (M : ℝ) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit]; field_simp [hL.ne']; ring
    have hgrad_coeff : ((M : ℝ) * L * γm / 4) * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 ≤
        (1 / 8) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith)
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγHat_nn ω k) (sq_nonneg _))
    calc L ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (S.worker ω k),
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
              (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)
        ≤ L ^ 2 * γm * ((1 / (4 * L)) * (b 0 * ((M : ℝ) * γm)) +
            (1 / (4 * L)) * ∑ k ∈ Finset.Icc 1 K,
              (S.σ ^ 2 + (M : ℝ) * ‖S.gradF (S.x k ω)‖ ^ 2) * S.γHat K ω k) := by
          rw [hsum_eq]; exact mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)
      _ = (L * γm / 4) * (b 0 * ((M : ℝ) * γm)) +
            (L * S.σ ^ 2 * γm / 4) * (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
            ((M : ℝ) * L * γm / 4) * ∑ k ∈ Finset.Icc 1 K,
              S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 := hmul_L2
      _ ≤ (1 / 8) * (F (S.x₀ ω) - F xStar) +
            (L * S.σ ^ 2 * γm / 4) * ((M : ℝ) * γm + ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
            (1 / 8) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 := by
          linarith [hb0_term, hgrad_coeff]
  have hFx0_int : Integrable (fun ω ↦ F (S.x₀ ω) - F xStar) P :=
    (HeteroAsyncSGDModel.integrable_smooth_apply hsmooth S.x₀_stronglyMeasurable S.x₀_memLp).sub
      (integrable_const _)
  have hmid_int : Integrable (fun ω ↦ L ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K,
      ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P :=
    (integrable_finset_sum_fun _ fun k hk ↦ (hlem2 k hk).1).const_mul _
  have h1_int : Integrable (fun ω ↦ (1 / 8 : ℝ) * (F (S.x₀ ω) - F xStar)) P :=
    hFx0_int.const_mul (1 / 8 : ℝ)
  have h2_int : Integrable (fun ω ↦ (L * S.σ ^ 2 * γm / 4) *
      ((M : ℝ) * γm + ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k)) P :=
    ((integrable_const ((M : ℝ) * γm)).add hsum_γHat_int).const_mul (L * S.σ ^ 2 * γm / 4)
  have h3_int : Integrable (fun ω ↦ (1 / 8 : ℝ) * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2) P :=
    hsum_γgrad_int.const_mul (1 / 8 : ℝ)
  have hstep2 : ∫ ω, (L ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
        (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) ∂P ≤
      Δ / 8 +
        (L * S.σ ^ 2 * γm / 4) * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
        (1 / 8) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 ∂P := by
    calc _ ≤ ∫ ω, ((1 / 8) * (F (S.x₀ ω) - F xStar) +
            (L * S.σ ^ 2 * γm / 4) * ((M : ℝ) * γm + ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
            (1 / 8) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2) ∂P :=
          integral_mono hmid_int ((h1_int.add h2_int).add h3_int) hpt2
      _ = (1 / 8) * ∫ ω, (F (S.x₀ ω) - F xStar) ∂P +
            (L * S.σ ^ 2 * γm / 4) * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
            (1 / 8) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 ∂P := by
          rw [integral_add_add_eq h1_int h2_int h3_int, integral_const_mul, integral_const_mul,
            integral_const_mul]
          congr 2; rw [integral_add (f := fun _ ↦ (M : ℝ) * γm) (integrable_const _) hsum_γHat_int,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ Δ / 8 +
            (L * S.σ ^ 2 * γm / 4) * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
            (1 / 8) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 ∂P := by
          linarith [hinit]
  rw [integral_const_mul] at hstep2
  exact hstep1.trans hstep2

private theorem smooth_nonconvex_init_xHat1_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {L Δ : ℝ} {xStar : E} {K : ℕ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L F S.gradF)
    (hinit : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ)
    (hstep : S.stepRule = nonConvexStepRule K L Δ S.σ) :
    ∫ ω, F (S.xHat K 1 ω) ∂P - F xStar ≤
      Δ + (M : ℝ) * L * S.σ ^ 2 * (nonConvexStepMax M K L Δ S.σ) ^ 2 / 2 := by
  set γm := nonConvexStepMax M K L Δ S.σ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hγm_le_ML : γm ≤ 1 / (2 * (M : ℝ) * L) := min_le_left _ _
  have hrule_le_γm : ∀ w n, S.stepRule w n ≤ γm := fun w n ↦ by
    rw [hstep, nonConvexStepRule_def]; exact min_le_right _ _
  obtain ⟨_, hFxHat1_int, hinit_rhs_int, hinit_le⟩ :=
    S.toHetero.expect_smooth_xHat_one_sub_le hsmooth K xStar
  have hF1_int : Integrable (fun ω ↦ F (S.xHat K 1 ω)) P := by
    have h1 := hFxHat1_int.add (integrable_const (F xStar))
    exact h1.congr (Filter.Eventually.of_forall fun ω ↦ by
      change (F (S.xHat K 1 ω) - F xStar) + F xStar = F (S.xHat K 1 ω); ring)
  have hsub_eq : ∫ ω, (F (S.toHetero.xHat K 1 ω) - F xStar) ∂P =
      ∫ ω, F (S.xHat K 1 ω) ∂P - F xStar := by
    change ∫ ω, (F (S.xHat K 1 ω) - F xStar) ∂P = _
    rw [integral_sub hF1_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hpt_init : ∀ ω,
      -⟪S.gradF (S.toHetero.x₀ ω),
          ∑ m : Fin M, S.toHetero.stepRule (S.toHetero.worker ω)
              (nextIter (S.toHetero.worker ω) K 1 m) •
            S.toHetero.gradFm m (S.toHetero.x₀ ω)⟫ +
        (L / 2) * ‖∑ m : Fin M, S.toHetero.stepRule (S.toHetero.worker ω)
              (nextIter (S.toHetero.worker ω) K 1 m) •
            S.toHetero.gradFm m (S.toHetero.x₀ ω)‖ ^ 2 +
        (L / 2) * ∑ m : Fin M,
          (S.toHetero.stepRule (S.toHetero.worker ω)
              (nextIter (S.toHetero.worker ω) K 1 m)) ^ 2 * S.toHetero.σ ^ 2 ≤
      (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 / 2 := fun ω ↦ by
    change -⟪S.gradF (S.x₀ ω),
          ∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
            S.gradF (S.x₀ ω)⟫ +
        (L / 2) * ‖∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
            S.gradF (S.x₀ ω)‖ ^ 2 +
        (L / 2) * ∑ m : Fin M,
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 * S.σ ^ 2 ≤ _
    set Γ : ℝ := ∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)
    have hΓ_nn : 0 ≤ Γ := Finset.sum_nonneg fun m _ ↦ S.stepRule_nonneg _ _
    have hΓ_le : Γ ≤ (M : ℝ) * γm :=
      (Finset.sum_le_sum fun m _ ↦ hrule_le_γm _ _).trans
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    have hLΓ : L * Γ ≤ 1 / 2 := by
      have hML_pos : 0 < 2 * (M : ℝ) * L := by positivity
      have h1 : (M : ℝ) * L * γm ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hγm_le_ML hML_pos.le
        have h2 : 2 * (M : ℝ) * L * (1 / (2 * (M : ℝ) * L)) = 1 := by field_simp [hML_pos.ne']
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hΓ_le hL.le]
    have hsum_smul : ∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
        S.gradF (S.x₀ ω) = Γ • S.gradF (S.x₀ ω) := by rw [← Finset.sum_smul]
    rw [hsum_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg hΓ_nn, mul_pow]
    have hneg_part : -(Γ * ‖S.gradF (S.x₀ ω)‖ ^ 2) +
        (L / 2) * (Γ ^ 2 * ‖S.gradF (S.x₀ ω)‖ ^ 2) ≤ 0 := by
      have hcoef : -Γ + (L / 2) * Γ ^ 2 ≤ 0 := by nlinarith
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hcoef (sq_nonneg ‖S.gradF (S.x₀ ω)‖)]
    have hσ_part : (L / 2) * ∑ m : Fin M,
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 * S.σ ^ 2 ≤
        (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 / 2 := by
      have hsum_sq : ∑ m : Fin M,
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 * S.σ ^ 2 ≤
          (M : ℝ) * (γm ^ 2 * S.σ ^ 2) :=
        (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (S.stepRule_nonneg _ _) (hrule_le_γm _ _) 2) (sq_nonneg _)).trans
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
      calc _ ≤ (L / 2) * ((M : ℝ) * (γm ^ 2 * S.σ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        _ = (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 / 2 := by ring
    linarith [hneg_part, hσ_part]
  have hpart_le := integral_mono hinit_rhs_int
    (integrable_const ((M : ℝ) * L * S.σ ^ 2 * γm ^ 2 / 2)) hpt_init
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hpart_le
  have hinit' : ∫ ω, (F (S.toHetero.x₀ ω) - F xStar) ∂P ≤ Δ := hinit
  linarith [hsub_eq, hinit_le, hinit', hpart_le]

private theorem smooth_nonconvex_one_step_descent
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {L γm : ℝ} {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F S.gradF)
    (hγ_le : ∀ ω, S.γHat K ω k ≤ γm)
    (hγ_2L : ∀ ω, S.γHat K ω k ≤ 1 / (2 * L)) :
    Integrable (fun ω ↦ F (S.xHat K k ω)) P ∧
    Integrable (fun ω ↦ F (S.xHat K (k + 1) ω)) P ∧
    Integrable (fun ω ↦ S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2) P ∧
    Integrable (fun ω ↦ (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2)) P ∧
    Integrable (fun ω ↦ (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2) P ∧
    (1 / 4) * ∫ ω, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 ∂P ≤
      (∫ ω, F (S.xHat K k ω) ∂P - ∫ ω, F (S.xHat K (k + 1) ω) ∂P) +
      ∫ ω, (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P +
      ∫ ω, (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2 ∂P := by
  have hγHat_nn := async_γHat_nonneg S K
  obtain ⟨hFk_int, hFk1_int, hraw_int, hraw_le⟩ :=
    S.toHetero.expect_smooth_xHat_succ_sub_le hsmooth hk1 hkK
  have hg_sq_int : Integrable (fun ω ↦ S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2) P := by
    have hL2 := async_gradF_x_memLp S k
    refine (((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).const_mul γm).mono'
      ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact ((async_γHat_measurable S K k).mul ((continuous_pow 2).measurable.comp
        (S.gradF_stronglyMeasurable.comp_measurable
          (S.x_measurable k)).norm.measurable)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hγHat_nn ω k) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hγ_le ω) (sq_nonneg _)
  have hdiff_int : Integrable (fun ω ↦
      (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2)) P := by
    have hL2 := (S.x_memLp k).sub (S.xHat_memLp hk1 hkK)
    refine ((((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).const_mul
        γm).const_mul (L ^ 2 / 2)).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact (measurable_const.mul ((async_γHat_measurable S K k).mul
        ((continuous_pow 2).measurable.comp
          ((S.x_stronglyMeasurable k).sub
            (S.xHat_stronglyMeasurable hk1 hkK)).norm.measurable))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (hγHat_nn ω k) (sq_nonneg _)))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hγ_le ω) (sq_nonneg _)) (by positivity)
  have hγsq_int : Integrable (fun ω ↦ (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2) P := by
    refine (integrable_const ((L * S.σ ^ 2 / 2) * γm ^ 2)).mono'
      (measurable_const.mul ((continuous_pow 2).measurable.comp
        (async_γHat_measurable S K k))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hγHat_nn ω k) (hγ_le ω) 2) (by positivity)
  have hpt : ∀ ω,
      -(S.γHat K ω k * ⟪S.gradF (S.x k ω), S.gradF (S.xHat K k ω)⟫) +
        (L / 2) * (S.γHat K ω k) ^ 2 * (‖S.gradF (S.x k ω)‖ ^ 2 + S.σ ^ 2) ≤
      -(1 / 4) * (S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2) +
        (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) +
        (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2 := fun ω ↦ by
    have hpol := two_mul_inner_eq_norm_sq_add_sub (S.gradF (S.x k ω)) (S.gradF (S.xHat K k ω))
    have hlip : ‖S.gradF (S.x k ω) - S.gradF (S.xHat K k ω)‖ ^ 2 ≤
        L ^ 2 * ‖S.x k ω - S.xHat K k ω‖ ^ 2 := by
      simpa [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (hsmooth.lipschitz (S.x k ω) (S.xHat K k ω)) 2
    have hγ_nn := hγHat_nn ω k
    have hLγ : L * S.γHat K ω k ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left (hγ_2L ω) (mul_pos zero_lt_two hL).le
      have h1 : 2 * L * (1 / (2 * L)) = 1 := by field_simp [hL.ne']
      linarith
    have hcoeff : (L / 2) * (S.γHat K ω k) ^ 2 - (1 / 2) * S.γHat K ω k ≤
        -(1 / 4) * S.γHat K ω k := by nlinarith
    have h1 : -(S.γHat K ω k * ⟪S.gradF (S.x k ω), S.gradF (S.xHat K k ω)⟫) ≤
        -(1 / 2) * S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 +
          (1 / 2) * S.γHat K ω k * ‖S.gradF (S.x k ω) - S.gradF (S.xHat K k ω)‖ ^ 2 := by
      nlinarith [hpol, mul_nonneg hγ_nn (sq_nonneg ‖S.gradF (S.xHat K k ω)‖)]
    have h2 := mul_le_mul_of_nonneg_left hlip (by linarith : 0 ≤ (1 / 2) * S.γHat K ω k)
    have h3 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖S.gradF (S.x k ω)‖)
    nlinarith
  have hneg_g_int := hg_sq_int.const_mul (-(1 / 4 : ℝ))
  have hint_mono : ∫ ω, (-(S.γHat K ω k * ⟪S.gradF (S.x k ω), S.gradF (S.xHat K k ω)⟫) +
        (L / 2) * (S.γHat K ω k) ^ 2 * (‖S.gradF (S.x k ω)‖ ^ 2 + S.σ ^ 2)) ∂P ≤
      -(1 / 4) * ∫ ω, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 ∂P +
        ∫ ω, (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P +
        ∫ ω, (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2 ∂P := by
    calc _ ≤ ∫ ω, (-(1 / 4) * (S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2) +
            (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) +
            (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2) ∂P :=
          integral_mono hraw_int ((hneg_g_int.add hdiff_int).add hγsq_int) hpt
      _ = -(1 / 4) * ∫ ω, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 ∂P +
            ∫ ω, (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P +
            ∫ ω, (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2 ∂P := by
          rw [integral_add_add_eq hneg_g_int hdiff_int hγsq_int, integral_const_mul]
  have hraw_le' : ∫ ω, F (S.xHat K (k + 1) ω) ∂P - ∫ ω, F (S.xHat K k ω) ∂P ≤
      ∫ ω, (-(S.γHat K ω k * ⟪S.gradF (S.x k ω), S.gradF (S.xHat K k ω)⟫) +
        (L / 2) * (S.γHat K ω k) ^ 2 * (‖S.gradF (S.x k ω)‖ ^ 2 + S.σ ^ 2)) ∂P := hraw_le
  exact ⟨hFk_int, hFk1_int, hg_sq_int, hdiff_int, hγsq_int, by linarith [hraw_le', hint_mono]⟩

/-- **Theorem 3.3**: in the smooth non-convex homogeneous setting
with `K ≥ M`, `0 < L`, `0 < Δ`, `0 < σ`, and delay-adaptive stepsize `nonConvexStepRule K L Δ σ`,
the conditional weighted squared-gradient expectation satisfies
`𝔼[weightedGradSq ∇F γ̂ x K] ≤ 189 * (M L Δ / K + √(L Δ σ^2 / K))`. -/
theorem smooth_nonconvex_grad_sq_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {L Δ : ℝ} {xStar : E} {K : ℕ}
    (hMK : M ≤ K) (hL : 0 < L) (hΔ : 0 < Δ) (hσ : 0 < S.σ)
    (hsmooth : TauCeti.HasLipschitzGrad L F S.gradF)
    (hmin : IsMinOn F Set.univ xStar)
    (hinit : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ)
    (hstep : S.stepRule = nonConvexStepRule K L Δ S.σ) :
    Integrable (fun ω ↦ weightedGradSq S.gradF (S.γHat K ω) (fun k ↦ S.x k ω) K) P ∧
    ∫ ω, weightedGradSq S.gradF (S.γHat K ω) (fun k ↦ S.x k ω) K ∂P ≤
      189 * (((M : ℝ) * L * Δ) / (K : ℝ) + Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ))) := by
  have hM1 : 1 ≤ M := NeZero.pos M
  have hK1 : 1 ≤ K := hM1.trans hMK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hMK_real : (M : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hMK
  set γm := nonConvexStepMax M K L Δ S.σ
  have hγm_pos : 0 < γm := nonConvexStepMax_pos hM1 hK1 hL hΔ hσ
  have hγHat_nn := async_γHat_nonneg S K
  have hγHat_le_γm : ∀ ω k, S.γHat K ω k ≤ γm := fun ω k ↦ by
    rw [S.γHat_def, hstep, nonConvexStepRule_def]; exact min_le_right _ _
  have hγHat_le_2L : ∀ ω k, S.γHat K ω k ≤ 1 / (2 * L) := fun ω k ↦
    (hγHat_le_γm ω k).trans ((min_le_left _ _).trans (one_div_le_one_div_of_le (by positivity)
      (by have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1; nlinarith)))
  have hsum_lb : ∀ ω, (K : ℝ) * γm / 9 ≤ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k := fun ω ↦ by
    have h := smooth_nonconvex_stepsize_lower_bound (S.worker ω) hK1 (Δ := Δ) (σ := S.σ) hL
    have heq : ∑ k ∈ Finset.Icc 1 K,
          hatStepSize (S.worker ω) K (nonConvexStepRule K L Δ S.σ (S.worker ω)) k =
        ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k := Finset.sum_congr rfl fun k _ ↦ by
      rw [hatStepSize_def, S.γHat_def, hstep]
    rwa [heq] at h
  have hsum_ub : ∀ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ≤ (K : ℝ) * γm := fun ω ↦
    (Finset.sum_le_sum fun k _ ↦ hγHat_le_γm ω k).trans
      (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp)
  obtain ⟨_, hsum_γHat_int, hsum_γgrad_int, hlem7⟩ :=
    smooth_nonconvex_term_bound S hK1 hL hsmooth hmin hinit hstep
  have hden_pos : 0 < (K : ℝ) * γm / 9 := by positivity
  have hw_le_pt : ∀ ω, weightedGradSq S.gradF (S.γHat K ω) (fun k ↦ S.x k ω) K ≤
      ((K : ℝ) * γm / 9)⁻¹ * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 :=
    fun ω ↦ by
      rw [weightedGradSq_def]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hden_pos (hsum_lb ω))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγHat_nn ω k) (sq_nonneg _))
  have hw_int : Integrable (fun ω ↦ weightedGradSq S.gradF (S.γHat K ω) (fun k ↦ S.x k ω) K) P := by
    have hsm : StronglyMeasurable
        (fun ω ↦ weightedGradSq S.gradF (S.γHat K ω) (fun k ↦ S.x k ω) K) := by
      simp_rw [weightedGradSq_def]
      exact ((Finset.measurable_sum _ fun k _ ↦ async_γHat_measurable S K k).inv.mul
        (Finset.measurable_sum _ fun k _ ↦ (async_γHat_measurable S K k).mul
          ((continuous_pow 2).measurable.comp
            (S.gradF_stronglyMeasurable.comp_measurable
              (S.x_measurable k)).norm.measurable))).stronglyMeasurable
    refine (hsum_γgrad_int.const_mul ((K : ℝ) * γm / 9)⁻¹).mono' hsm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by
      rw [weightedGradSq_def]
      exact mul_nonneg (inv_nonneg.mpr (hden_pos.le.trans (hsum_lb ω)))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγHat_nn ω k) (sq_nonneg _)))]
    exact hw_le_pt ω
  refine ⟨hw_int, ?_⟩
  have hstep_desc := fun k (hk : k ∈ Finset.Icc 1 K) ↦
    smooth_nonconvex_one_step_descent S (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      hL hsmooth (fun ω ↦ hγHat_le_γm ω k) (fun ω ↦ hγHat_le_2L ω k)
  have htele := sum_Icc_sub_telescope (fun k ↦ ∫ ω, F (S.xHat K k ω) ∂P) hK1
  have hFk1_ge : F xStar ≤ ∫ ω, F (S.xHat K (K + 1) ω) ∂P := by
    have hle := integral_mono (integrable_const (F xStar))
      (hstep_desc K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)).2.1 fun ω ↦ hmin (Set.mem_univ _)
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  have hinit_xHat1 := smooth_nonconvex_init_xHat1_le S hL hsmooth hinit hstep
  have hγsq_sum_le : ∑ k ∈ Finset.Icc 1 K, ∫ ω, (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2 ∂P ≤
      (L * S.σ ^ 2 * γm / 2) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P := by
    rw [← integral_finset_sum_eq _ fun k hk ↦ (hstep_desc k hk).2.2.2.2.1, ← integral_const_mul]
    refine integral_mono (integrable_finset_sum_fun _ fun k hk ↦ (hstep_desc k hk).2.2.2.2.1)
      (hsum_γHat_int.const_mul _) fun ω ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsq : (S.γHat K ω k) ^ 2 ≤ γm * S.γHat K ω k := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hγHat_le_γm ω k) (hγHat_nn ω k)
    linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ L * S.σ ^ 2 / 2 by positivity)]
  have hsum_desc : (1 / 4) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 ∂P ≤
      (Δ + (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 / 2) +
        ∫ ω, ((L ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P +
        (L * S.σ ^ 2 * γm / 2) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P := by
    have hsum_ineq := Finset.sum_le_sum fun k hk ↦ (hstep_desc k hk).2.2.2.2.2
    rw [← Finset.mul_sum, ← integral_finset_sum_eq _ fun k hk ↦ (hstep_desc k hk).2.2.1,
      Finset.sum_add_distrib, Finset.sum_add_distrib, htele,
      ← integral_finset_sum_eq _ fun k hk ↦ (hstep_desc k hk).2.2.2.1] at hsum_ineq
    rw [show (fun ω ↦ ∑ k ∈ Finset.Icc 1 K,
        (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2)) =
      fun ω ↦ (L ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2 from funext fun ω ↦ by
      rw [Finset.mul_sum]] at hsum_ineq
    linarith [hsum_ineq, hFk1_ge, hinit_xHat1, hγsq_sum_le]
  have hsum_γHat_exp_le : ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P ≤ (K : ℝ) * γm := by
    have h := integral_mono hsum_γHat_int (integrable_const ((K : ℝ) * γm)) hsum_ub
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  have hmain_num : ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 ∂P ≤
      9 * Δ + 12 * (K : ℝ) * L * S.σ ^ 2 * γm ^ 2 := by
    have hcomb : (1 / 8) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.gradF (S.x k ω)‖ ^ 2 ∂P ≤
        (9 / 8) * Δ + (3 / 4) * (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 +
          (3 / 4) * (L * S.σ ^ 2 * γm) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P := by
      linarith [hsum_desc, hlem7]
    have hmul_K := mul_le_mul_of_nonneg_left hsum_γHat_exp_le
      (show 0 ≤ (3 / 4) * (L * S.σ ^ 2 * γm) by positivity)
    have hMK_term := mul_le_mul_of_nonneg_right hMK_real (show 0 ≤ 6 * L * S.σ ^ 2 * γm ^ 2 by
      positivity)
    linarith
  have hgrad_div : ∫ ω, weightedGradSq S.gradF (S.γHat K ω) (fun k ↦ S.x k ω) K ∂P ≤
      81 * (Δ / ((K : ℝ) * γm)) + 108 * (L * S.σ ^ 2 * γm) := by
    have h1 := integral_mono hw_int (hsum_γgrad_int.const_mul ((K : ℝ) * γm / 9)⁻¹) hw_le_pt
    rw [integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hmain_num (inv_nonneg.mpr hden_pos.le)
    have h3 : ((K : ℝ) * γm / 9)⁻¹ * (9 * Δ + 12 * (K : ℝ) * L * S.σ ^ 2 * γm ^ 2) =
        81 * (Δ / ((K : ℝ) * γm)) + 108 * (L * S.σ ^ 2 * γm) := by
      field_simp [hK_pos.ne', hγm_pos.ne']; ring
    linarith [h1, h2, h3]
  obtain ⟨hterm1, hterm2⟩ := stepMax_tradeoff_bounds hM1 hK1 (by norm_num : (0 : ℝ) < 2) hL hΔ hσ
  have h162_le : 162 * (((M : ℝ) * L * Δ) / (K : ℝ)) ≤ 189 * (((M : ℝ) * L * Δ) / (K : ℝ)) := by
    linarith [show 0 ≤ ((M : ℝ) * L * Δ) / (K : ℝ) by positivity]
  have hlin_comb : 81 * (Δ / ((K : ℝ) * γm)) + 108 * (L * S.σ ^ 2 * γm) ≤
      162 * (((M : ℝ) * L * Δ) / (K : ℝ)) + 189 * Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ)) := by
    change Δ / ((K : ℝ) * γm) ≤
        2 * ((M : ℝ) * L * Δ) / (K : ℝ) + Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ)) at hterm1
    change L * S.σ ^ 2 * γm ≤ Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ)) at hterm2
    have h81 := mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 81)
    have h108 := mul_le_mul_of_nonneg_left hterm2 (by norm_num : (0 : ℝ) ≤ 108)
    calc 81 * (Δ / ((K : ℝ) * γm)) + 108 * (L * S.σ ^ 2 * γm)
        ≤ 81 * (2 * ((M : ℝ) * L * Δ) / (K : ℝ) + Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ))) +
            108 * Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ)) := add_le_add h81 h108
      _ = 162 * (((M : ℝ) * L * Δ) / (K : ℝ)) +
            189 * Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ)) := by ring
  linarith [hgrad_div, hlin_comb, h162_le]

/-- **Theorem 3.3 with explicit categorical random output `x̃_K`**:
on the product probability space `P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))`, the randomly
sampled iterate `x̃_K = randomWeightedOutput (S.γHat K ω) (fun k ↦ S.x k ω) K u` satisfies
`𝔼[‖∇F(x̃_K)‖^2] ≤ 189 * (M L Δ / K + √(L Δ σ^2 / K))`. -/
theorem smooth_nonconvex_random_output_grad_sq_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {L Δ : ℝ} {xStar : E} {K : ℕ}
    (hMK : M ≤ K) (hL : 0 < L) (hΔ : 0 < Δ) (hσ : 0 < S.σ)
    (hsmooth : TauCeti.HasLipschitzGrad L F S.gradF)
    (hmin : IsMinOn F Set.univ xStar)
    (hinit : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ)
    (hstep : S.stepRule = nonConvexStepRule K L Δ S.σ) :
    ∫ p, ‖S.gradF (randomWeightedOutput (S.γHat K p.1) (fun k ↦ S.x k p.1) K p.2)‖ ^ 2
        ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) ≤
      189 * (((M : ℝ) * L * Δ) / (K : ℝ) + Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ))) := by
  have hM1 : 1 ≤ M := NeZero.pos M
  have hK1 : 1 ≤ K := hM1.trans hMK
  have hpos : ∀ ω, 0 < ∑ k ∈ Finset.Icc 1 K, S.toHetero.γHat K ω k := fun ω ↦ by
    have hlb := smooth_nonconvex_stepsize_lower_bound (S.worker ω) hK1 (Δ := Δ) (σ := S.σ) hL
    have hγm_pos := nonConvexStepMax_pos hM1 hK1 hL hΔ hσ
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have heq : ∑ k ∈ Finset.Icc 1 K, S.toHetero.γHat K ω k =
        ∑ k ∈ Finset.Icc 1 K,
          hatStepSize (S.worker ω) K (nonConvexStepRule K L Δ S.σ (S.worker ω)) k :=
      Finset.sum_congr rfl fun k _ ↦ by
        change S.γHat K ω k = _
        rw [S.γHat_def, hatStepSize_def, hstep]
    rw [heq]; exact lt_of_lt_of_le (by positivity) hlb
  obtain ⟨_, _, htower⟩ := S.toHetero.integral_randomWeightedOutput_grad_sq_eq hsmooth hK1 hpos
  obtain ⟨_, hbound⟩ := smooth_nonconvex_grad_sq_le S hMK hL hΔ hσ hsmooth hmin hinit hstep
  have htower' : ∫ p, ‖S.gradF (randomWeightedOutput (S.γHat K p.1)
      (fun k ↦ S.x k p.1) K p.2)‖ ^ 2 ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) =
      ∫ ω, weightedGradSq S.gradF (S.γHat K ω) (fun k ↦ S.x k ω) K ∂P := htower
  exact htower'.trans_le hbound

end Papers.arxiv_2206_07638
