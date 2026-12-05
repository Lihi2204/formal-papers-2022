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
# Heterogeneous Data Asynchronous SGD (Lemmas 9, 11 and Theorem 4)

Formalizes the heterogeneous data setting (Section 5 and Appendix E of `arXiv:2206.07638`):

- `heteroStepMax`, `heteroStepRule`: delay-adaptive stepsize rule
  `γ_k = min { 1 / (8 L τ_K(k)), 1 / (4 M L), √(Δ / (K L σ^2)) }`.
- `hetero_stepsize_lower_bound`: pathwise future-stepsize sum lower bound `∑ γ̂_k ≥ K γ_max / 18`.
- `hetero_term_bound` (**Lemma 11**, ): sharp expectation
  bound on `𝔼[8 L^2 ∑ γ̂_k ‖x_k - x̂_k‖^2]` proved for both the paper's `1 / (4 M L)` stepsize
  and under the narrower `γ_max ≤ 1 / (8 M L)` hypothesis of line 1271 (`hetero_term_bound_of_le`).
- `hetero_nonconvex_grad_sq_le` and `hetero_nonconvex_random_output_grad_sq_le` (**Theorem 4**,
  ): `𝔼[‖∇F(x̃_K)‖^2] ≤ c * (M L Δ / K + √(L Δ σ^2 / K) + ζ^2)`
  under Assumptions 1–2 for the exact `1 / (4 M L)` stepsize rule `heteroStepRule`.

## Main declarations

- `Papers.arxiv_2206_07638.heteroStepMax`, `Papers.arxiv_2206_07638.heteroStepRule`
- `Papers.arxiv_2206_07638.hetero_stepsize_lower_bound`
- `Papers.arxiv_2206_07638.hetero_term_bound`
- `Papers.arxiv_2206_07638.hetero_term_bound_of_le`
- `Papers.arxiv_2206_07638.hetero_nonconvex_grad_sq_le`
- `Papers.arxiv_2206_07638.hetero_nonconvex_random_output_grad_sq_le`

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Section 5, Assumption 2 (, lines 536–538): `HasBoundedHeterogeneity`.
- Section 5, Theorem 4 (, lines 540–549): `heteroStepMax`,
  `heteroStepRule`, `hetero_nonconvex_grad_sq_le`, `hetero_nonconvex_random_output_grad_sq_le`.
- Appendix E, Lemma 9 (, lines 1218–1239): imported
  from `ResidualMoments.lean` (`expect_norm_heteroAsyncSGDIter_sub_virtualIter_sq_le`).
- Appendix E, Lemma 11 (, lines 1242–1272):
  `hetero_term_bound`, `hetero_term_bound_of_le`.
- Appendix E, Proof of Theorem 4 (`\eqref{eq:def-random-heterogeneous-output}`, lines 1276–1342):
  `hetero_stepsize_lower_bound`, `hetero_nonconvex_grad_sq_le`,
  `hetero_nonconvex_random_output_grad_sq_le`.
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

private theorem integral_add_add_add_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h k : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hk : Integrable k μ) :
    ∫ a, (f a + g a + h a + k a) ∂μ =
      ∫ a, f a ∂μ + ∫ a, g a ∂μ + ∫ a, h a ∂μ + ∫ a, k a ∂μ := by
  rw [integral_add (f := fun a ↦ f a + g a + h a) (g := k) ((hf.add hg).add hh) hk,
    integral_add (f := fun a ↦ f a + g a) (g := h) (hf.add hg) hh,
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

/-- Delay-independent stepsize cap `γ_max = min { 1 / (4 M L), √(Δ / (K L σ^2)) }` from
`\eqref{eq:heterogeneous-gm}` (Theorem 4, lines 543 and 1279). -/
noncomputable def heteroStepMax (M K : ℕ) (L Δ σ : ℝ) : ℝ :=
  min (1 / (4 * (M : ℝ) * L)) (Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2)))

/-- Delay-adaptive heterogeneous stepsize rule
`γ_k = min { 1 / (8 L τ_K(k)), γ_max }` from Theorem 4. -/
noncomputable def heteroStepRule {M : ℕ} [NeZero M] (K : ℕ) (L Δ σ : ℝ)
    (w : ℕ → Fin M) (k : ℕ) : ℝ :=
  min (1 / (8 * L * (truncDelay w K k : ℝ))) (heteroStepMax M K L Δ σ)

/-- Defining formula for `heteroStepMax`. -/
theorem heteroStepMax_def (M K : ℕ) (L Δ σ : ℝ) :
    heteroStepMax M K L Δ σ =
      min (1 / (4 * (M : ℝ) * L)) (Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2))) := by
  unfold heteroStepMax; rfl

/-- Defining formula for `heteroStepRule`. -/
theorem heteroStepRule_def {M : ℕ} [NeZero M] (K : ℕ) (L Δ σ : ℝ)
    (w : ℕ → Fin M) (k : ℕ) :
    heteroStepRule K L Δ σ w k =
      min (1 / (8 * L * (truncDelay w K k : ℝ))) (heteroStepMax M K L Δ σ) := by
  unfold heteroStepRule; rfl

/-- Positivity of `heteroStepMax` when `1 ≤ M`, `1 ≤ K`, `0 < L`, `0 < Δ`, `0 < σ`. -/
theorem heteroStepMax_pos {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) {L Δ σ : ℝ}
    (hL : 0 < L) (hΔ : 0 < Δ) (hσ : 0 < σ) :
    0 < heteroStepMax M K L Δ σ := by
  rw [heteroStepMax_def]
  have hM' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  exact lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))

/-- Measurability of `heteroStepRule K L Δ σ · k`. -/
theorem heteroStepRule_measurable {M : ℕ} [NeZero M] (K : ℕ) (L Δ σ : ℝ) (k : ℕ) :
    Measurable (fun w : ℕ → Fin M ↦ heteroStepRule K L Δ σ w k) := by
  have hfn : (fun w : ℕ → Fin M ↦ heteroStepRule K L Δ σ w k) =
      (fun d : ℕ ↦ min (1 / (8 * L * (d : ℝ))) (heteroStepMax M K L Δ σ)) ∘
        fun w : ℕ → Fin M ↦ truncDelay w K k := by
    ext w; simp [heteroStepRule_def]
  rw [hfn]; exact (measurable_of_countable _).comp (truncDelay_comp_measurable K k)

/-- Nonnegativity of `heteroStepRule` when `0 < L`. -/
theorem heteroStepRule_nonneg {M : ℕ} [NeZero M] (K : ℕ) {L Δ σ : ℝ}
    (hL : 0 < L) (w : ℕ → Fin M) (k : ℕ) :
    0 ≤ heteroStepRule K L Δ σ w k := by
  rw [heteroStepRule_def, heteroStepMax_def]
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have htau : (0 : ℝ) < (truncDelay w K k : ℝ) := Nat.cast_pos.mpr (truncDelay_pos w K k)
  exact le_min (by positivity) (le_min (by positivity) (Real.sqrt_nonneg _))

/-- Future stepsize sum lower bound from Appendix E (line 1320): for every worker schedule `w`
and `1 ≤ K`, `∑_{k=1}^K γ̂_k ≥ K * γ_max / 18`. -/
theorem hetero_stepsize_lower_bound {M : ℕ} [NeZero M] (w : ℕ → Fin M) {K : ℕ}
    (hK : 1 ≤ K) {L Δ σ : ℝ} (hL : 0 < L) :
    (K : ℝ) * heteroStepMax M K L Δ σ / 18 ≤
      ∑ k ∈ Finset.Icc 1 K, hatStepSize w K (heteroStepRule K L Δ σ w) k := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hγm_nn : 0 ≤ heteroStepMax M K L Δ σ := by
    rw [heteroStepMax_def]; exact le_min (by positivity) (Real.sqrt_nonneg _)
  have hlb := sum_hatStepSize_ge_of_small_delay_ge w hK
    (γ := heteroStepRule K L Δ σ w) (γmin := heteroStepMax M K L Δ σ / 12)
    (div_nonneg hγm_nn (by norm_num)) (heteroStepRule_nonneg K hL w) fun n htau ↦ by
      rw [heteroStepRule_def]; refine le_min ?_ (by linarith)
      have hγm_le : heteroStepMax M K L Δ σ ≤ 1 / (4 * (M : ℝ) * L) := min_le_left _ _
      have htau_pos : (0 : ℝ) < (truncDelay w K n : ℝ) := Nat.cast_pos.mpr (truncDelay_pos w K n)
      have htau_le : (truncDelay w K n : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast htau
      have h1 : 1 / (24 * (M : ℝ) * L) ≤ 1 / (8 * L * (truncDelay w K n : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h2 : heteroStepMax M K L Δ σ / 12 ≤ 1 / (24 * (M : ℝ) * L) := by
        calc heteroStepMax M K L Δ σ / 12
            ≤ (1 / (4 * (M : ℝ) * L)) / 12 := div_le_div_of_nonneg_right hγm_le (by norm_num)
          _ = 1 / (48 * (M : ℝ) * L) := by ring
          _ ≤ 1 / (24 * (M : ℝ) * L) :=
              one_div_le_one_div_of_le (by positivity) (by nlinarith)
      exact h2.trans h1
  linarith

private lemma hetero_gradF_x_memLp {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {gradF : E → E} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (k : ℕ) :
    MemLp (fun ω ↦ gradF (S.x k ω)) 2 P :=
  HeteroAsyncSGDModel.memLp_grad_of_hasLipschitzGrad hsmooth
    (S.x_stronglyMeasurable k) (S.x_memLp k)

/-- General parametric residual bound unifying Lemma 11
for any stepsize rule bounded by `1 / (8 L τ_K(n))` and `γm ≤ 1 / (4 M L)`. -/
private theorem hetero_term_bound_param
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {gradF : E → E} {L Δ ζ γm : ℝ} {xStar : E} {K : ℕ}
    (hK : 1 ≤ K) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hhet : HasBoundedHeterogeneity S.gradFm gradF ζ)
    (hmin : IsMinOn F Set.univ xStar)
    (hinit : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ)
    (hγm_nn : 0 ≤ γm)
    (hrule_le_γm : ∀ w n, S.stepRule w n ≤ γm)
    (hrule_le_tau : ∀ w n, S.stepRule w n ≤ 1 / (8 * L * (truncDelay w K n : ℝ))) :
    Integrable (fun ω ↦ (8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) P ∧
    Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) P ∧
    Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2) P ∧
    ∫ ω, ((8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P ≤
      8 * (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 * Δ +
        2 * L * S.σ ^ 2 * γm * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
        4 * (M : ℝ) * L * γm * ζ ^ 2 *
          ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
        4 * (M : ℝ) * L * γm * ∫ ω, ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hζ : 0 ≤ ζ := (hasBoundedHeterogeneity_iff.mp hhet).1
  have hgradF_norm_le : ∀ x, ‖gradF x‖ ≤ S.lipBound * (1 + ‖x‖) := by
    intro x
    have havg := (hasBoundedHeterogeneity_iff.mp hhet).2.1 x
    calc ‖gradF x‖ = (M : ℝ)⁻¹ * ‖∑ m : Fin M, S.gradFm m x‖ := by
          rw [havg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
      _ ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖S.gradFm m x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM.le)
      _ ≤ (M : ℝ)⁻¹ * ∑ _m : Fin M, S.lipBound * (1 + ‖x‖) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ ↦ S.gradFm_norm_le m x) (inv_nonneg.mpr hM.le)
      _ = S.lipBound * (1 + ‖x‖) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hM.ne', one_mul]
  have hγHat_le_γm : ∀ ω k, S.γHat K ω k ≤ γm := fun ω k ↦ by
    rw [S.γHat_def, S.γ_def]; exact hrule_le_γm _ _
  have hsum_γHat_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) P :=
    integrable_finset_sum_fun _ fun k _ ↦
      (integrable_const γm).mono' (S.γHat_measurable K k).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (S.γHat_nonneg K ω k)]; exact hγHat_le_γm ω k)
  have hsum_γgrad_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2) P :=
    integrable_finset_sum_fun _ fun k _ ↦ by
      have hL2 := hetero_gradF_x_memLp S hsmooth k
      have hsq := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
      refine (hsq.const_mul γm).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact ((S.γHat_measurable K k).mul ((continuous_pow 2).measurable.comp
          (hsmooth.continuous_grad.comp_stronglyMeasurable
            (S.x_stronglyMeasurable k)).norm.measurable)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (S.γHat_nonneg K ω k) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hγHat_le_γm ω k) (sq_nonneg _)
  have hdiff_sq_int : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦ ‖S.x k ω - S.xHat K k ω‖ ^ 2) P := fun k hk ↦ by
    have hL2 := (S.x_memLp k).sub (S.xHat_memLp (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
    exact (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  have hlhs_int : Integrable (fun ω ↦ (8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) P :=
    (integrable_finset_sum_fun _ fun k hk ↦ by
      have hk1 := (Finset.mem_Icc.mp hk).1; have hkK := (Finset.mem_Icc.mp hk).2
      refine ((hdiff_sq_int k hk).const_mul γm).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact ((S.γHat_measurable K k).mul ((continuous_pow 2).measurable.comp
          ((S.x_stronglyMeasurable k).sub
            (S.xHat_stronglyMeasurable hk1 hkK)).norm.measurable)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (S.γHat_nonneg K ω k) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hγHat_le_γm ω k) (sq_nonneg _)).const_mul _
  refine ⟨hlhs_int, hsum_γHat_int, hsum_γgrad_int, ?_⟩
  have hgradF_sm : StronglyMeasurable gradF := by
    have havg : gradF = fun x ↦ (M : ℝ)⁻¹ • ∑ m : Fin M, S.gradFm m x := by
      ext x; exact (hasBoundedHeterogeneity_iff.mp hhet).2.1 x
    rw [havg]
    have hsum : StronglyMeasurable (fun x ↦ ∑ m : Fin M, S.gradFm m x) := by
      have hs := Finset.stronglyMeasurable_sum Finset.univ fun m _ ↦ S.gradFm_stronglyMeasurable m
      rwa [show (∑ m : Fin M, S.gradFm m) = fun x ↦ ∑ m : Fin M, S.gradFm m x by
        ext x; simp] at hs
    exact stronglyMeasurable_const.smul hsum
  have hlem9 := fun k (hk : k ∈ Finset.Icc 1 K) ↦
    expect_norm_heteroAsyncSGDIter_sub_virtualIter_sq_le S hhet hgradF_sm
      hgradF_norm_le (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hstep1 : ∫ ω, ((8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P ≤
      16 * L ^ 2 * γm * ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 +
            2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) ∂P := by
    have hpt1 : ∀ ω, (8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2 ≤
        (8 * L ^ 2) * γm * ∑ k ∈ Finset.Icc 1 K, ‖S.x k ω - S.xHat K k ω‖ ^ 2 := fun ω ↦ by
      rw [mul_assoc (8 * L ^ 2) γm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 8 * L ^ 2)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hγHat_le_γm ω k) (sq_nonneg _)
    calc ∫ ω, ((8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K,
            S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P
        ≤ ∫ ω, ((8 * L ^ 2) * γm * ∑ k ∈ Finset.Icc 1 K, ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P :=
          integral_mono hlhs_int ((integrable_finset_sum_fun _ hdiff_sq_int).const_mul _) hpt1
      _ = (8 * L ^ 2) * γm * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖S.x k ω - S.xHat K k ω‖ ^ 2 ∂P := by
          rw [integral_const_mul, integral_finset_sum_eq _ hdiff_sq_int]
      _ ≤ (8 * L ^ 2) * γm * ∑ k ∈ Finset.Icc 1 K,
            (2 * ∫ ω, ∑ m ∈ Finset.univ.erase (S.worker ω k),
              (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
                (S.σ ^ 2 + 2 * ((M : ℝ) - 1) *
                  (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) ∂P) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ (hlem9 k hk).2) (by positivity)
      _ = 16 * L ^ 2 * γm * ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (S.worker ω k),
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
              (S.σ ^ 2 + 2 * ((M : ℝ) - 1) *
                (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) ∂P := by
          rw [← Finset.mul_sum, ← integral_finset_sum_eq _ fun k hk ↦ (hlem9 k hk).1]; ring
  have hpt2 : ∀ ω,
      16 * L ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 +
            2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) ≤
      8 * (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 * (F (S.x₀ ω) - F xStar) +
        2 * L * S.σ ^ 2 * γm * ((M : ℝ) * γm + ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
        4 * (M : ℝ) * L * γm * ζ ^ 2 *
          ((M : ℝ) * γm + ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
        4 * (M : ℝ) * L * γm * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 :=
    fun ω ↦ by
      let b : ℕ → ℝ := fun j ↦
        S.σ ^ 2 + 2 * ((M : ℝ) - 1) * (‖gradF (S.x j ω)‖ ^ 2 + ζ ^ 2)
      have hM1_nn : (0 : ℝ) ≤ (M : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (NeZero.pos M); linarith
      have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ by positivity
      have hb_le : ∀ j, b j ≤ S.σ ^ 2 + 2 * (M : ℝ) * (‖gradF (S.x j ω)‖ ^ 2 + ζ ^ 2) :=
        fun j ↦ by dsimp [b]; nlinarith [sq_nonneg ‖gradF (S.x j ω)‖, sq_nonneg ζ]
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
          (1 / (8 * L)) * (b 0 * ((M : ℝ) * γm)) := by
        have hinner : ∑ m : Fin M,
              (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 *
                ∑ _j ∈ Finset.Icc 1 (min (nextIter (S.worker ω) K 1 m - 1) K), (1 : ℝ) ≤
            (1 / (8 * L)) * ((M : ℝ) * γm) :=
          calc _ ≤ ∑ m : Fin M,
                (1 / (8 * L)) * S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) :=
              Finset.sum_le_sum fun m _ ↦ stepSize_sq_mul_init_window_le (S.worker ω) hK
                (by norm_num) hL (S.stepRule_nonneg (S.worker ω)) (hrule_le_tau (S.worker ω)) m
            _ ≤ ∑ _m : Fin M, (1 / (8 * L)) * γm :=
              Finset.sum_le_sum fun m _ ↦
                mul_le_mul_of_nonneg_left (hrule_le_γm _ _) (by positivity)
            _ = (1 / (8 * L)) * ((M : ℝ) * γm) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        calc b 0 * _ ≤ b 0 * ((1 / (8 * L)) * ((M : ℝ) * γm)) :=
              mul_le_mul_of_nonneg_left hinner (hb_nn 0)
          _ = (1 / (8 * L)) * (b 0 * ((M : ℝ) * γm)) := by ring
      have hpart2 : ∑ k ∈ Finset.Ico 1 K,
            b k * (S.stepRule (S.worker ω) (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) ^ 2 *
              ∑ _j ∈ Finset.Icc (k + 1)
                (min (nextIter (S.worker ω) K (k + 1) (S.worker ω k) - 1) K), (1 : ℝ) ≤
          (1 / (8 * L)) * ∑ k ∈ Finset.Icc 1 K,
            (S.σ ^ 2 + 2 * (M : ℝ) * (‖gradF (S.x k ω)‖ ^ 2 + ζ ^ 2)) * S.γHat K ω k := by
        have hIco_le : ∑ k ∈ Finset.Ico 1 K,
              b k *
                (S.stepRule (S.worker ω) (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) ^ 2 *
                ∑ _j ∈ Finset.Icc (k + 1)
                  (min (nextIter (S.worker ω) K (k + 1) (S.worker ω k) - 1) K), (1 : ℝ) ≤
            ∑ k ∈ Finset.Ico 1 K,
              (1 / (8 * L)) *
                ((S.σ ^ 2 + 2 * (M : ℝ) * (‖gradF (S.x k ω)‖ ^ 2 + ζ ^ 2)) *
                  S.γHat K ω k) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hw := hatStepSize_sq_mul_window_le (S.worker ω)
              (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2 (by norm_num) hL
              (S.stepRule_nonneg (S.worker ω)) (hrule_le_tau (S.worker ω))
            rw [hatStepSize_def] at hw; rw [S.γHat_def, S.γ_def]
            calc b k * (S.stepRule (S.worker ω)
                    (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) ^ 2 *
                  ∑ _j ∈ Finset.Icc (k + 1)
                    (min (nextIter (S.worker ω) K (k + 1) (S.worker ω k) - 1) K), (1 : ℝ)
                = b k * ((S.stepRule (S.worker ω)
                      (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) ^ 2 *
                    ∑ _j ∈ Finset.Icc (k + 1)
                      (min (nextIter (S.worker ω) K (k + 1) (S.worker ω k) - 1) K), (1 : ℝ)) := by
                    ring
              _ ≤ b k * ((1 / (8 * L)) *
                    S.stepRule (S.worker ω) (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) :=
                  mul_le_mul_of_nonneg_left hw (hb_nn k)
              _ ≤ (S.σ ^ 2 + 2 * (M : ℝ) * (‖gradF (S.x k ω)‖ ^ 2 + ζ ^ 2)) * ((1 / (8 * L)) *
                    S.stepRule (S.worker ω) (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) :=
                  mul_le_mul_of_nonneg_right (hb_le k)
                    (mul_nonneg (by positivity) (S.stepRule_nonneg _ _))
              _ = (1 / (8 * L)) *
                    ((S.σ ^ 2 + 2 * (M : ℝ) * (‖gradF (S.x k ω)‖ ^ 2 + ζ ^ 2)) *
                      S.stepRule (S.worker ω)
                        (nextIter (S.worker ω) K (k + 1) (S.worker ω k))) := by
                  ring
        calc _ ≤ (1 / (8 * L)) * ∑ k ∈ Finset.Ico 1 K,
                (S.σ ^ 2 + 2 * (M : ℝ) * (‖gradF (S.x k ω)‖ ^ 2 + ζ ^ 2)) * S.γHat K ω k := by
              rw [Finset.mul_sum]; exact hIco_le
          _ ≤ (1 / (8 * L)) * ∑ k ∈ Finset.Icc 1 K,
                (S.σ ^ 2 + 2 * (M : ℝ) * (‖gradF (S.x k ω)‖ ^ 2 + ζ ^ 2)) * S.γHat K ω k :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega)
                fun k _ _ ↦ mul_nonneg (by positivity) (S.γHat_nonneg K ω k)) (by positivity)
      have hb0_term : (2 * L * γm) * (b 0 * ((M : ℝ) * γm)) ≤
          2 * L * S.σ ^ 2 * γm * ((M : ℝ) * γm) +
            4 * (M : ℝ) * L * γm * ζ ^ 2 * ((M : ℝ) * γm) +
            8 * (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 * (F (S.x₀ ω) - F xStar) := by
        have hgrad0 : ‖gradF (S.x 0 ω)‖ ^ 2 ≤ 2 * L * (F (S.x₀ ω) - F xStar) := by
          rw [S.x_zero]; exact hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin (S.x₀ ω)
        have hb0_le : b 0 ≤
            S.σ ^ 2 + 2 * (M : ℝ) * (2 * L * (F (S.x₀ ω) - F xStar) + ζ ^ 2) := by
          linarith [hb_le 0, mul_le_mul_of_nonneg_left hgrad0 (by positivity : 0 ≤ 2 * (M : ℝ))]
        calc (2 * L * γm) * (b 0 * ((M : ℝ) * γm))
            ≤ (2 * L * γm) *
                ((S.σ ^ 2 + 2 * (M : ℝ) * (2 * L * (F (S.x₀ ω) - F xStar) + ζ ^ 2)) *
                  ((M : ℝ) * γm)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb0_le (by positivity))
                (by positivity)
          _ = _ := by ring
      have hmul_L2 : 16 * L ^ 2 * γm * ((1 / (8 * L)) * (b 0 * ((M : ℝ) * γm)) +
            (1 / (8 * L)) * ∑ k ∈ Finset.Icc 1 K,
              (S.σ ^ 2 + 2 * (M : ℝ) * (‖gradF (S.x k ω)‖ ^ 2 + ζ ^ 2)) * S.γHat K ω k) =
          (2 * L * γm) * (b 0 * ((M : ℝ) * γm)) +
            2 * L * S.σ ^ 2 * γm * (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
            4 * (M : ℝ) * L * γm * ζ ^ 2 * (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
            4 * (M : ℝ) * L * γm * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 := by
        have hsplit : (∑ k ∈ Finset.Icc 1 K,
              (S.σ ^ 2 + 2 * (M : ℝ) * (‖gradF (S.x k ω)‖ ^ 2 + ζ ^ 2)) * S.γHat K ω k) =
            S.σ ^ 2 * (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
              2 * (M : ℝ) * ζ ^ 2 * (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
              2 * (M : ℝ) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsplit]; field_simp [hL.ne']; ring
      calc 16 * L ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.univ.erase (S.worker ω k),
              (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
                (S.σ ^ 2 + 2 * ((M : ℝ) - 1) *
                  (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2))
          ≤ 16 * L ^ 2 * γm * ((1 / (8 * L)) * (b 0 * ((M : ℝ) * γm)) +
              (1 / (8 * L)) * ∑ k ∈ Finset.Icc 1 K,
                (S.σ ^ 2 + 2 * (M : ℝ) * (‖gradF (S.x k ω)‖ ^ 2 + ζ ^ 2)) * S.γHat K ω k) := by
            rw [hsum_eq]; exact mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)
        _ = (2 * L * γm) * (b 0 * ((M : ℝ) * γm)) +
              2 * L * S.σ ^ 2 * γm * (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
              4 * (M : ℝ) * L * γm * ζ ^ 2 * (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
              4 * (M : ℝ) * L * γm * ∑ k ∈ Finset.Icc 1 K,
                S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 := hmul_L2
        _ ≤ _ := by linarith [hb0_term]
  have hFx0_int : Integrable (fun ω ↦ F (S.x₀ ω) - F xStar) P :=
    (HeteroAsyncSGDModel.integrable_smooth_apply hsmooth S.x₀_stronglyMeasurable S.x₀_memLp).sub
      (integrable_const _)
  have hmid_int : Integrable (fun ω ↦ 16 * L ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K,
      ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 + 2 * ((M : ℝ) - 1) *
            (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2))) P :=
    (integrable_finset_sum_fun _ fun k hk ↦ (hlem9 k hk).1).const_mul _
  have h1_int : Integrable (fun ω ↦
      8 * (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 * (F (S.x₀ ω) - F xStar)) P := hFx0_int.const_mul _
  have h2_int : Integrable (fun ω ↦ 2 * L * S.σ ^ 2 * γm *
      ((M : ℝ) * γm + ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k)) P :=
    ((integrable_const _).add hsum_γHat_int).const_mul _
  have h3_int : Integrable (fun ω ↦ 4 * (M : ℝ) * L * γm * ζ ^ 2 *
      ((M : ℝ) * γm + ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k)) P :=
    ((integrable_const _).add hsum_γHat_int).const_mul _
  have h4_int : Integrable (fun ω ↦ 4 * (M : ℝ) * L * γm *
      ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2) P :=
    hsum_γgrad_int.const_mul _
  have hstep2 : ∫ ω, (16 * L ^ 2 * γm * ∑ k ∈ Finset.Icc 1 K,
      ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 + 2 * ((M : ℝ) - 1) *
            (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2))) ∂P ≤
      8 * (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 * Δ +
        2 * L * S.σ ^ 2 * γm * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
        4 * (M : ℝ) * L * γm * ζ ^ 2 *
          ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
        4 * (M : ℝ) * L * γm * ∫ ω, ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P := by
    calc _ ≤ ∫ ω, (8 * (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 * (F (S.x₀ ω) - F xStar) +
            2 * L * S.σ ^ 2 * γm * ((M : ℝ) * γm + ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
            4 * (M : ℝ) * L * γm * ζ ^ 2 * ((M : ℝ) * γm + ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) +
            4 * (M : ℝ) * L * γm * ∑ k ∈ Finset.Icc 1 K,
              S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2) ∂P :=
          integral_mono hmid_int (((h1_int.add h2_int).add h3_int).add h4_int) hpt2
      _ = 8 * (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 * ∫ ω, (F (S.x₀ ω) - F xStar) ∂P +
            2 * L * S.σ ^ 2 * γm * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
            4 * (M : ℝ) * L * γm * ζ ^ 2 *
              ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
            4 * (M : ℝ) * L * γm * ∫ ω, ∑ k ∈ Finset.Icc 1 K,
              S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P := by
          rw [integral_add_add_add_eq h1_int h2_int h3_int h4_int, integral_const_mul,
            integral_const_mul, integral_const_mul, integral_const_mul,
            integral_add (f := fun _ ↦ (M : ℝ) * γm) (integrable_const _) hsum_γHat_int,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ _ := by
          have hm := mul_le_mul_of_nonneg_left hinit
            (by positivity : 0 ≤ 8 * (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2)
          linarith
  rw [integral_const_mul] at hstep2
  exact hstep1.trans hstep2

/-- **Lemma 11 (, Appendix E)**: in the setting of Theorem 4
with `heteroStepRule K L Δ σ` (`γm ≤ 1 / (4 M L)`),
`𝔼[8 L^2 ∑ γ̂_k ‖x_k - x̂_k‖^2] ≤ Δ / 2 + 2 L γ_max σ^2 (M γ_max + 𝔼[∑ γ̂_k])`
`+ ζ^2 (M γ_max + 𝔼[∑ γ̂_k]) + 𝔼[∑ γ̂_k ‖∇F(x_k)‖^2]`. -/
theorem hetero_term_bound
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {gradF : E → E} {L Δ ζ : ℝ} {xStar : E} {K : ℕ}
    (hK : 1 ≤ K) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hhet : HasBoundedHeterogeneity S.gradFm gradF ζ)
    (hmin : IsMinOn F Set.univ xStar)
    (hinit : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ)
    (hstep : S.stepRule = heteroStepRule K L Δ S.σ) :
    let γm := heteroStepMax M K L Δ S.σ
    Integrable (fun ω ↦ (8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) P ∧
    Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) P ∧
    Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2) P ∧
    ∫ ω, ((8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P ≤
      Δ / 2 +
        2 * L * γm * S.σ ^ 2 * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
        ζ ^ 2 * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
        ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P := by
  intro γm
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hγm_nn : 0 ≤ γm := by
    dsimp [γm]; rw [heteroStepMax_def]; exact le_min (by positivity) (Real.sqrt_nonneg _)
  have hγm_le : γm ≤ 1 / (4 * (M : ℝ) * L) := min_le_left _ _
  have hMLγ : (M : ℝ) * L * γm ≤ 1 / 4 := by
    have h4 : 0 < 4 * (M : ℝ) * L := by positivity
    have := mul_le_mul_of_nonneg_left hγm_le h4.le
    have h1 : 4 * (M : ℝ) * L * (1 / (4 * (M : ℝ) * L)) = 1 := by field_simp [h4.ne']
    linarith
  have hΔ_nn : 0 ≤ Δ := le_trans (integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ _)))
    hinit
  obtain ⟨h1, h2, h3, hle⟩ := hetero_term_bound_param S hK hL hsmooth hhet hmin hinit hγm_nn
    (fun w n ↦ by rw [hstep, heteroStepRule_def]; exact min_le_right _ _)
    (fun w n ↦ by rw [hstep, heteroStepRule_def]; exact min_le_left _ _)
  refine ⟨h1, h2, h3, ?_⟩
  have hMLγ_nn : 0 ≤ (M : ℝ) * L * γm := by positivity
  have hsq : ((M : ℝ) * L * γm) ^ 2 ≤ 1 / 16 := by
    calc ((M : ℝ) * L * γm) ^ 2
        = ((M : ℝ) * L * γm) * ((M : ℝ) * L * γm) := sq _
      _ ≤ (1 / 4) * (1 / 4) := mul_le_mul hMLγ hMLγ hMLγ_nn (by norm_num)
      _ = 1 / 16 := by norm_num
  have hΔ_le : 8 * (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 * Δ ≤ Δ / 2 := by
    rw [show 8 * (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 * Δ = 8 * ((M : ℝ) * L * γm) ^ 2 * Δ by ring]
    linarith [mul_le_mul_of_nonneg_right hsq hΔ_nn]
  have hS_nn : 0 ≤ (M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P :=
    add_nonneg (mul_nonneg hM.le hγm_nn)
      (integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦ S.γHat_nonneg K ω k)
  have h4MLγ_le : 4 * (M : ℝ) * L * γm ≤ 1 := by linarith
  have hζ_le : 4 * (M : ℝ) * L * γm * ζ ^ 2 *
        ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) ≤
      ζ ^ 2 * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) := by
    have hmul := mul_le_mul_of_nonneg_right h4MLγ_le (mul_nonneg (sq_nonneg ζ) hS_nn)
    linarith
  have hg_nn : 0 ≤ ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (S.γHat_nonneg K ω k) (sq_nonneg _)
  have hg_le : 4 * (M : ℝ) * L * γm *
        ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P ≤
      ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P := by
    linarith [mul_le_mul_of_nonneg_right h4MLγ_le hg_nn]
  linarith

/-- **Lemma 11 (, `γm ≤ 1 / (8 M L)` variant of line 1271)**:
when additionally `γm ≤ 1 / (8 M L)` (as invoked on `submission.tex` line 1271), the coefficients
sharpen to `Δ / 8 + (1 / 2) * ζ^2 * (M γm + 𝔼[∑ γ̂_k]) + (1 / 2) * 𝔼[∑ γ̂_k ‖∇F(x_k)‖^2]`. -/
theorem hetero_term_bound_of_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {gradF : E → E} {L Δ ζ γm : ℝ} {xStar : E} {K : ℕ}
    (hK : 1 ≤ K) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hhet : HasBoundedHeterogeneity S.gradFm gradF ζ)
    (hmin : IsMinOn F Set.univ xStar)
    (hinit : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ)
    (hγm_nn : 0 ≤ γm) (hγm_le : γm ≤ 1 / (8 * (M : ℝ) * L))
    (hrule_le_γm : ∀ w n, S.stepRule w n ≤ γm)
    (hrule_le_tau : ∀ w n, S.stepRule w n ≤ 1 / (8 * L * (truncDelay w K n : ℝ))) :
    Integrable (fun ω ↦ (8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) P ∧
    Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) P ∧
    Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2) P ∧
    ∫ ω, ((8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P ≤
      Δ / 8 +
        2 * L * γm * S.σ ^ 2 * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
        (1 / 2) * ζ ^ 2 * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) +
        (1 / 2) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hMLγ : (M : ℝ) * L * γm ≤ 1 / 8 := by
    have h8 : 0 < 8 * (M : ℝ) * L := by positivity
    have := mul_le_mul_of_nonneg_left hγm_le h8.le
    have h1 : 8 * (M : ℝ) * L * (1 / (8 * (M : ℝ) * L)) = 1 := by field_simp [h8.ne']
    linarith
  have hΔ_nn : 0 ≤ Δ := le_trans (integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ _)))
    hinit
  obtain ⟨h1, h2, h3, hle⟩ := hetero_term_bound_param S hK hL hsmooth hhet hmin hinit hγm_nn
    hrule_le_γm hrule_le_tau
  refine ⟨h1, h2, h3, ?_⟩
  have hMLγ_nn : 0 ≤ (M : ℝ) * L * γm := by positivity
  have hsq : ((M : ℝ) * L * γm) ^ 2 ≤ 1 / 64 := by
    calc ((M : ℝ) * L * γm) ^ 2
        = ((M : ℝ) * L * γm) * ((M : ℝ) * L * γm) := sq _
      _ ≤ (1 / 8) * (1 / 8) := mul_le_mul hMLγ hMLγ hMLγ_nn (by norm_num)
      _ = 1 / 64 := by norm_num
  have hΔ_le : 8 * (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 * Δ ≤ Δ / 8 := by
    rw [show 8 * (M : ℝ) ^ 2 * L ^ 2 * γm ^ 2 * Δ = 8 * ((M : ℝ) * L * γm) ^ 2 * Δ by ring]
    linarith [mul_le_mul_of_nonneg_right hsq hΔ_nn]
  have hS_nn : 0 ≤ (M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P :=
    add_nonneg (mul_nonneg hM.le hγm_nn)
      (integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦ S.γHat_nonneg K ω k)
  have h4MLγ_le : 4 * (M : ℝ) * L * γm ≤ 1 / 2 := by linarith
  have hζ_le : 4 * (M : ℝ) * L * γm * ζ ^ 2 *
        ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) ≤
      (1 / 2) * ζ ^ 2 * ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P) := by
    have hmul := mul_le_mul_of_nonneg_right h4MLγ_le (mul_nonneg (sq_nonneg ζ) hS_nn)
    linarith
  have hg_nn : 0 ≤ ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (S.γHat_nonneg K ω k) (sq_nonneg _)
  have hg_le : 4 * (M : ℝ) * L * γm *
        ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P ≤
      (1 / 2) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P := by
    linarith [mul_le_mul_of_nonneg_right h4MLγ_le hg_nn]
  linarith

private theorem hetero_one_step_descent
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {gradF : E → E} {L ζ γm : ℝ} {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hhet : HasBoundedHeterogeneity S.gradFm gradF ζ)
    (hγ_le : ∀ ω, S.γHat K ω k ≤ γm)
    (hγ_8L : ∀ ω, S.γHat K ω k ≤ 1 / (8 * L)) :
    Integrable (fun ω ↦ F (S.xHat K k ω)) P ∧
    Integrable (fun ω ↦ F (S.xHat K (k + 1) ω)) P ∧
    Integrable (fun ω ↦ S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2) P ∧
    Integrable (fun ω ↦ (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2)) P ∧
    Integrable (fun ω ↦ (5 * ζ ^ 2 / 8) * S.γHat K ω k) P ∧
    Integrable (fun ω ↦ (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2) P ∧
    (3 / 8) * ∫ ω, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P ≤
      (∫ ω, F (S.xHat K k ω) ∂P - ∫ ω, F (S.xHat K (k + 1) ω) ∂P) +
      ∫ ω, (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P +
      ∫ ω, (5 * ζ ^ 2 / 8) * S.γHat K ω k ∂P +
      ∫ ω, (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2 ∂P := by
  have hζ := (hasBoundedHeterogeneity_iff.mp hhet).1
  have hhet_pt := (hasBoundedHeterogeneity_iff.mp hhet).2.2
  obtain ⟨hFk_int, hFk1_int, hraw_int, hraw_le⟩ := S.expect_smooth_xHat_succ_sub_le hsmooth hk1 hkK
  have hg_sq_int : Integrable (fun ω ↦ S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2) P := by
    have hL2 := hetero_gradF_x_memLp S hsmooth k
    refine (((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).const_mul γm).mono'
      ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact ((S.γHat_measurable K k).mul ((continuous_pow 2).measurable.comp
        (hsmooth.continuous_grad.comp_stronglyMeasurable
          (S.x_stronglyMeasurable k)).norm.measurable)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (S.γHat_nonneg K ω k) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hγ_le ω) (sq_nonneg _)
  have hdiff_int : Integrable (fun ω ↦
      (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2)) P := by
    have hL2 := (S.x_memLp k).sub (S.xHat_memLp hk1 hkK)
    refine ((((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).const_mul
        γm).const_mul (L ^ 2 / 2)).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact (measurable_const.mul ((S.γHat_measurable K k).mul
        ((continuous_pow 2).measurable.comp
          ((S.x_stronglyMeasurable k).sub
            (S.xHat_stronglyMeasurable hk1 hkK)).norm.measurable))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (S.γHat_nonneg K ω k) (sq_nonneg _)))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hγ_le ω) (sq_nonneg _)) (by positivity)
  have hζ_int : Integrable (fun ω ↦ (5 * ζ ^ 2 / 8) * S.γHat K ω k) P := by
    refine (integrable_const ((5 * ζ ^ 2 / 8) * γm)).mono'
      (measurable_const.mul (S.γHat_measurable K k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (S.γHat_nonneg K ω k))]
    exact mul_le_mul_of_nonneg_left (hγ_le ω) (by positivity)
  have hγsq_int : Integrable (fun ω ↦ (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2) P := by
    refine (integrable_const ((L * S.σ ^ 2 / 2) * γm ^ 2)).mono'
      (measurable_const.mul ((continuous_pow 2).measurable.comp
        (S.γHat_measurable K k))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (S.γHat_nonneg K ω k) (hγ_le ω) 2)
      (by positivity)
  have hpt : ∀ ω,
      -(S.γHat K ω k * ⟪S.gradFm (S.worker ω k) (S.x k ω), gradF (S.xHat K k ω)⟫) +
        (L / 2) * (S.γHat K ω k) ^ 2 * (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2) ≤
      -(3 / 8) * (S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2) +
        (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) +
        (5 * ζ ^ 2 / 8) * S.γHat K ω k +
        (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2 := fun ω ↦ by
    set u : E := gradF (S.xHat K k ω)
    set g : E := gradF (S.x k ω)
    set gm : E := S.gradFm (S.worker ω k) (S.x k ω)
    set γk : ℝ := S.γHat K ω k
    have hγ_nn : 0 ≤ γk := S.γHat_nonneg K ω k
    have hpol := two_mul_inner_eq_norm_sq_add_sub g u
    have hcs_bias : -⟪gm - g, u⟫ ≤ (1 / 2 : ℝ) * ‖gm - g‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have hsq : 0 ≤ ‖(gm - g) + u‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real] at hsq
      linarith
    have hinner_split : -⟪gm, u⟫ = -⟪g, u⟫ - ⟪gm - g, u⟫ := by
      have h1 : ⟪gm, u⟫ = ⟪g, u⟫ + ⟪gm - g, u⟫ := by
        rw [← inner_add_left, add_sub_cancel]
      linarith
    have hlip : ‖g - u‖ ^ 2 ≤ L ^ 2 * ‖S.x k ω - S.xHat K k ω‖ ^ 2 := by
      simpa [g, u, mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (hsmooth.lipschitz (S.x k ω) (S.xHat K k ω)) 2
    have hbias := hhet_pt (S.worker ω k) (S.x k ω)
    have hgm_norm : ‖gm‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 + 2 * ζ ^ 2 := by
      have h1 := norm_add_sq_le_two g (gm - g)
      rw [add_sub_cancel] at h1
      linarith [hbias]
    have hLγ : (L / 2) * γk ^ 2 ≤ (1 / 16) * γk := by
      have h8L : L * γk ≤ 1 / 8 := by
        have hm := mul_le_mul_of_nonneg_left (hγ_8L ω) (mul_pos (by norm_num : (0 : ℝ) < 8) hL).le
        have hr : 8 * L * (1 / (8 * L)) = 1 := by field_simp [hL.ne']
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h8L hγ_nn]
    have h1 : -⟪gm, u⟫ ≤ -(1 / 2) * ‖g‖ ^ 2 + (1 / 2) * L ^ 2 * ‖S.x k ω - S.xHat K k ω‖ ^ 2 +
        (1 / 2) * ζ ^ 2 := by
      linarith [hpol, hinner_split, hcs_bias, hlip, hbias]
    have h2 : (L / 2) * γk ^ 2 * ‖gm‖ ^ 2 ≤ (1 / 8) * γk * ‖g‖ ^ 2 + (1 / 8) * γk * ζ ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left hgm_norm (by positivity : 0 ≤ (L / 2) * γk ^ 2)
      have hb := mul_le_mul_of_nonneg_right hLγ
        (by positivity : 0 ≤ 2 * ‖g‖ ^ 2 + 2 * ζ ^ 2)
      nlinarith
    have h1_mul := mul_le_mul_of_nonneg_left h1 hγ_nn
    nlinarith
  have hneg_g_int := hg_sq_int.const_mul (-(3 / 8 : ℝ))
  have hint_mono : ∫ ω, (-(S.γHat K ω k * ⟪S.gradFm (S.worker ω k) (S.x k ω),
          gradF (S.xHat K k ω)⟫) +
        (L / 2) * (S.γHat K ω k) ^ 2 *
          (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2)) ∂P ≤
      -(3 / 8) * ∫ ω, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P +
        ∫ ω, (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P +
        ∫ ω, (5 * ζ ^ 2 / 8) * S.γHat K ω k ∂P +
        ∫ ω, (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2 ∂P := by
    calc _ ≤ ∫ ω, (-(3 / 8) * (S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2) +
            (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) +
            (5 * ζ ^ 2 / 8) * S.γHat K ω k +
            (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2) ∂P :=
          integral_mono hraw_int (((hneg_g_int.add hdiff_int).add hζ_int).add hγsq_int) hpt
      _ = -(3 / 8) * ∫ ω, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P +
            ∫ ω, (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P +
            ∫ ω, (5 * ζ ^ 2 / 8) * S.γHat K ω k ∂P +
            ∫ ω, (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2 ∂P := by
          rw [integral_add_add_add_eq hneg_g_int hdiff_int hζ_int hγsq_int, integral_const_mul]
  exact ⟨hFk_int, hFk1_int, hg_sq_int, hdiff_int, hζ_int, hγsq_int,
    by linarith [hraw_le, hint_mono]⟩

private theorem hetero_init_xHat1_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {gradF : E → E} {L Δ ζ : ℝ} {xStar : E} {K : ℕ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hhet : HasBoundedHeterogeneity S.gradFm gradF ζ)
    (hmin : IsMinOn F Set.univ xStar)
    (hinit : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ)
    (hstep : S.stepRule = heteroStepRule K L Δ S.σ) :
    let γm := heteroStepMax M K L Δ S.σ
    ∫ ω, F (S.xHat K 1 ω) ∂P - F xStar ≤
      2 * Δ + (M : ℝ) ^ 2 * L * γm ^ 2 * (4 * L * Δ + 2 * ζ ^ 2) +
        (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 / 2 := by
  intro γm
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hγm_nn : 0 ≤ γm := by
    dsimp [γm]; rw [heteroStepMax_def]; exact le_min (by positivity) (Real.sqrt_nonneg _)
  have hrule_le_γm : ∀ w n, S.stepRule w n ≤ γm := fun w n ↦ by
    rw [hstep, heteroStepRule_def]; exact min_le_right _ _
  have hhet_pt := (hasBoundedHeterogeneity_iff.mp hhet).2.2
  have hζ := (hasBoundedHeterogeneity_iff.mp hhet).1
  obtain ⟨hFx0_int, hFxHat1_int, hinit_rhs_int, hinit_le⟩ :=
    S.expect_smooth_xHat_one_sub_le hsmooth K xStar
  have hF1_int : Integrable (fun ω ↦ F (S.xHat K 1 ω)) P := by
    have h1 := hFxHat1_int.add (integrable_const (F xStar))
    exact h1.congr (Filter.Eventually.of_forall fun ω ↦ by
      change (F (S.xHat K 1 ω) - F xStar) + F xStar = F (S.xHat K 1 ω); ring)
  have hsub_eq : ∫ ω, (F (S.xHat K 1 ω) - F xStar) ∂P =
      ∫ ω, F (S.xHat K 1 ω) ∂P - F xStar := by
    rw [integral_sub hF1_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hpt_init : ∀ ω,
      -⟪gradF (S.x₀ ω),
          ∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
            S.gradFm m (S.x₀ ω)⟫ +
        (L / 2) * ‖∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
            S.gradFm m (S.x₀ ω)‖ ^ 2 +
        (L / 2) * ∑ m : Fin M,
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 * S.σ ^ 2 ≤
      (F (S.x₀ ω) - F xStar) + (M : ℝ) ^ 2 * L * γm ^ 2 * (4 * L * (F (S.x₀ ω) - F xStar) +
          2 * ζ ^ 2) +
        (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 / 2 := fun ω ↦ by
    set V : E := ∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
      S.gradFm m (S.x₀ ω)
    have hcs_inner : -⟪gradF (S.x₀ ω), V⟫ ≤
        (1 / (2 * L)) * ‖gradF (S.x₀ ω)‖ ^ 2 + (L / 2) * ‖V‖ ^ 2 := by
      have hsq : 0 ≤ ‖gradF (S.x₀ ω) + L • V‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hL.le, inner_smul_right, mul_pow] at hsq
      have hdiv := mul_le_mul_of_nonneg_left
        (show -2 * L * ⟪gradF (S.x₀ ω), V⟫ ≤ ‖gradF (S.x₀ ω)‖ ^ 2 + L ^ 2 * ‖V‖ ^ 2 by linarith)
        (inv_nonneg.mpr (mul_pos zero_lt_two hL).le)
      have hl : (2 * L)⁻¹ * (-2 * L * ⟪gradF (S.x₀ ω), V⟫) = -⟪gradF (S.x₀ ω), V⟫ := by
        field_simp [hL.ne']
      have hr : (2 * L)⁻¹ * (‖gradF (S.x₀ ω)‖ ^ 2 + L ^ 2 * ‖V‖ ^ 2) =
          (1 / (2 * L)) * ‖gradF (S.x₀ ω)‖ ^ 2 + (L / 2) * ‖V‖ ^ 2 := by
        field_simp [hL.ne']
      linarith
    have hgrad0 : ‖gradF (S.x₀ ω)‖ ^ 2 ≤ 2 * L * (F (S.x₀ ω) - F xStar) :=
      hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin (S.x₀ ω)
    have hgrad0_term : (1 / (2 * L)) * ‖gradF (S.x₀ ω)‖ ^ 2 ≤ F (S.x₀ ω) - F xStar := by
      have hm := mul_le_mul_of_nonneg_left hgrad0 (by positivity : 0 ≤ 1 / (2 * L))
      have hr : (1 / (2 * L)) * (2 * L * (F (S.x₀ ω) - F xStar)) = F (S.x₀ ω) - F xStar := by
        field_simp [hL.ne']
      linarith
    have hV_sq : ‖V‖ ^ 2 ≤ (M : ℝ) * ∑ m : Fin M,
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 *
          (2 * ‖gradF (S.x₀ ω)‖ ^ 2 + 2 * ζ ^ 2) := by
      have hcs := norm_sum_sq_le_card_mul_sum Finset.univ (fun m : Fin M ↦
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) • S.gradFm m (S.x₀ ω))
      rw [Finset.card_fin] at hcs
      refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) hM_pos.le)
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hgm : ‖S.gradFm m (S.x₀ ω)‖ ^ 2 ≤ 2 * ‖gradF (S.x₀ ω)‖ ^ 2 + 2 * ζ ^ 2 := by
        have h1 := norm_add_sq_le_two (gradF (S.x₀ ω)) (S.gradFm m (S.x₀ ω) - gradF (S.x₀ ω))
        rw [add_sub_cancel] at h1
        linarith [hhet_pt m (S.x₀ ω)]
      exact mul_le_mul_of_nonneg_left hgm (sq_nonneg _)
    have hV_bound : L * ‖V‖ ^ 2 ≤
        (M : ℝ) ^ 2 * L * γm ^ 2 * (4 * L * (F (S.x₀ ω) - F xStar) + 2 * ζ ^ 2) := by
      have hsum_sq : ∑ m : Fin M,
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 ≤ (M : ℝ) * γm ^ 2 :=
        (Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (S.stepRule_nonneg _ _)
          (hrule_le_γm _ _) 2).trans (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
      have h1 : (M : ℝ) * ∑ m : Fin M,
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 *
              (2 * ‖gradF (S.x₀ ω)‖ ^ 2 + 2 * ζ ^ 2) ≤
          (M : ℝ) ^ 2 * γm ^ 2 * (4 * L * (F (S.x₀ ω) - F xStar) + 2 * ζ ^ 2) := by
        rw [← Finset.sum_mul]
        calc (M : ℝ) * ((∑ m : Fin M,
                (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2) *
              (2 * ‖gradF (S.x₀ ω)‖ ^ 2 + 2 * ζ ^ 2))
            ≤ (M : ℝ) * (((M : ℝ) * γm ^ 2) * (4 * L * (F (S.x₀ ω) - F xStar) + 2 * ζ ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hsum_sq (by linarith) (by positivity)
                (by positivity)) hM_pos.le
          _ = _ := by ring
      calc L * ‖V‖ ^ 2 ≤ L * ((M : ℝ) ^ 2 * γm ^ 2 *
              (4 * L * (F (S.x₀ ω) - F xStar) + 2 * ζ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hV_sq.trans h1) hL.le
        _ = _ := by ring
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
    linarith
  have hrhs_int : Integrable (fun ω ↦
      (F (S.x₀ ω) - F xStar) +
        (M : ℝ) ^ 2 * L * γm ^ 2 * (4 * L * (F (S.x₀ ω) - F xStar) + 2 * ζ ^ 2) +
        (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 / 2) P :=
    ((hFx0_int.add (((hFx0_int.const_mul _).add (integrable_const _)).const_mul _)).add
      (integrable_const _))
  have hpart_le := integral_mono hinit_rhs_int hrhs_int hpt_init
  have hrhs_eq : ∫ ω, ((F (S.x₀ ω) - F xStar) +
        (M : ℝ) ^ 2 * L * γm ^ 2 * (4 * L * (F (S.x₀ ω) - F xStar) + 2 * ζ ^ 2) +
        (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 / 2) ∂P =
      ∫ ω, (F (S.x₀ ω) - F xStar) ∂P +
        (M : ℝ) ^ 2 * L * γm ^ 2 * (4 * L * ∫ ω, (F (S.x₀ ω) - F xStar) ∂P + 2 * ζ ^ 2) +
        (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 / 2 := by
    have hmul_int : Integrable
        (fun ω ↦ (M : ℝ) ^ 2 * L * γm ^ 2 * (4 * L * (F (S.x₀ ω) - F xStar) + 2 * ζ ^ 2)) P :=
      ((hFx0_int.const_mul _).add (integrable_const _)).const_mul _
    rw [integral_add (f := fun ω ↦ (F (S.x₀ ω) - F xStar) +
          (M : ℝ) ^ 2 * L * γm ^ 2 * (4 * L * (F (S.x₀ ω) - F xStar) + 2 * ζ ^ 2))
        (hFx0_int.add hmul_int) (integrable_const _),
      integral_add (f := fun ω ↦ F (S.x₀ ω) - F xStar) hFx0_int hmul_int,
      integral_const_mul (μ := P) ((M : ℝ) ^ 2 * L * γm ^ 2),
      integral_add (f := fun ω ↦ 4 * L * (F (S.x₀ ω) - F xStar)) (hFx0_int.const_mul _)
        (integrable_const _),
      integral_const_mul (μ := P) (4 * L),
      integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul,
      smul_eq_mul, one_mul]
  rw [hrhs_eq] at hpart_le
  have hinit_mul : (M : ℝ) ^ 2 * L * γm ^ 2 * (4 * L * ∫ ω, (F (S.x₀ ω) - F xStar) ∂P + 2 * ζ ^ 2) ≤
      (M : ℝ) ^ 2 * L * γm ^ 2 * (4 * L * Δ + 2 * ζ ^ 2) :=
    mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left hinit (by positivity : 0 ≤ 4 * L)])
      (by positivity)
  linarith

/-- **Theorem 4 (, conditional expectation form)**:
in the smooth non-convex heterogeneous setting (`HasBoundedHeterogeneity`, Assumption 2) with
`M ≤ K`, `0 < L`, `0 < Δ`, `0 < σ`, and the exact stepsize rule
`heteroStepRule K L Δ σ` (`γ_k = min { 1 / (8 L τ_K(k)), 1 / (4 M L), √(Δ / (K L σ^2)) }`),
`𝔼[weightedGradSq ∇F γ̂ x K] ≤ 526 * (M L Δ / K + √(L Δ σ^2 / K) + ζ^2)`. -/
theorem hetero_nonconvex_grad_sq_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {gradF : E → E} {L Δ ζ : ℝ} {xStar : E} {K : ℕ}
    (hMK : M ≤ K) (hL : 0 < L) (hΔ : 0 < Δ) (hσ : 0 < S.σ)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hhet : HasBoundedHeterogeneity S.gradFm gradF ζ)
    (hmin : IsMinOn F Set.univ xStar)
    (hinit : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ)
    (hstep : S.stepRule = heteroStepRule K L Δ S.σ) :
    Integrable (fun ω ↦ weightedGradSq gradF (S.γHat K ω) (fun k ↦ S.x k ω) K) P ∧
    ∫ ω, weightedGradSq gradF (S.γHat K ω) (fun k ↦ S.x k ω) K ∂P ≤
      526 * (((M : ℝ) * L * Δ) / (K : ℝ) + Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ)) + ζ ^ 2) := by
  have hM1 : 1 ≤ M := NeZero.pos M
  have hK1 : 1 ≤ K := hM1.trans hMK
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hMK_real : (M : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hMK
  set γm := heteroStepMax M K L Δ S.σ
  have hγm_pos : 0 < γm := heteroStepMax_pos hM1 hK1 hL hΔ hσ
  have hγm_le_4ML : γm ≤ 1 / (4 * (M : ℝ) * L) := min_le_left _ _
  have hMLγ : (M : ℝ) * L * γm ≤ 1 / 4 := by
    have h4 : 0 < 4 * (M : ℝ) * L := by positivity
    have := mul_le_mul_of_nonneg_left hγm_le_4ML h4.le
    have h1 : 4 * (M : ℝ) * L * (1 / (4 * (M : ℝ) * L)) = 1 := by field_simp [h4.ne']
    linarith
  have hγHat_le_γm : ∀ ω k, S.γHat K ω k ≤ γm := fun ω k ↦ by
    rw [S.γHat_def, S.γ_def, hstep, heteroStepRule_def]; exact min_le_right _ _
  have hγHat_le_8L : ∀ ω k, S.γHat K ω k ≤ 1 / (8 * L) := fun ω k ↦ by
    rw [S.γHat_def, S.γ_def, hstep, heteroStepRule_def]
    refine (min_le_left _ _).trans (one_div_le_one_div_of_le (by positivity) ?_)
    have h1tau : (1 : ℝ) ≤
        (truncDelay (S.worker ω) K (nextIter (S.worker ω) K (k + 1) (S.worker ω k)) : ℝ) :=
      Nat.one_le_cast.mpr (truncDelay_pos _ _ _)
    calc 8 * L = 8 * L * 1 := by ring
      _ ≤ 8 * L * (truncDelay (S.worker ω) K
          (nextIter (S.worker ω) K (k + 1) (S.worker ω k)) : ℝ) := by gcongr
  have hsum_lb : ∀ ω, (K : ℝ) * γm / 18 ≤ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k := fun ω ↦ by
    have h := hetero_stepsize_lower_bound (S.worker ω) hK1 (Δ := Δ) (σ := S.σ) hL
    have heq : ∑ k ∈ Finset.Icc 1 K,
          hatStepSize (S.worker ω) K (heteroStepRule K L Δ S.σ (S.worker ω)) k =
        ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k := Finset.sum_congr rfl fun k _ ↦ by
      rw [hatStepSize_def, S.γHat_def, S.γ_def, hstep]
    rwa [heq] at h
  have hsum_ub : ∀ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ≤ (K : ℝ) * γm := fun ω ↦
    (Finset.sum_le_sum fun k _ ↦ hγHat_le_γm ω k).trans
      (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp)
  obtain ⟨h8L2_int, hsum_γHat_int, hsum_γgrad_int, hlem11⟩ :=
    hetero_term_bound S hK1 hL hsmooth hhet hmin hinit hstep
  have hden_pos : 0 < (K : ℝ) * γm / 18 := by positivity
  have hw_le_pt : ∀ ω, weightedGradSq gradF (S.γHat K ω) (fun k ↦ S.x k ω) K ≤
      ((K : ℝ) * γm / 18)⁻¹ * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 :=
    fun ω ↦ by
      rw [weightedGradSq_def]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hden_pos (hsum_lb ω))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (S.γHat_nonneg K ω k) (sq_nonneg _))
  have hw_int : Integrable (fun ω ↦ weightedGradSq gradF (S.γHat K ω) (fun k ↦ S.x k ω) K) P := by
    have hsm : StronglyMeasurable
        (fun ω ↦ weightedGradSq gradF (S.γHat K ω) (fun k ↦ S.x k ω) K) := by
      simp_rw [weightedGradSq_def]
      exact ((Finset.measurable_sum _ fun k _ ↦ S.γHat_measurable K k).inv.mul
        (Finset.measurable_sum _ fun k _ ↦ (S.γHat_measurable K k).mul
          ((continuous_pow 2).measurable.comp
            (hsmooth.continuous_grad.comp_stronglyMeasurable
              (S.x_stronglyMeasurable k)).norm.measurable))).stronglyMeasurable
    refine (hsum_γgrad_int.const_mul ((K : ℝ) * γm / 18)⁻¹).mono' hsm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by
      rw [weightedGradSq_def]
      exact mul_nonneg (inv_nonneg.mpr (hden_pos.le.trans (hsum_lb ω)))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (S.γHat_nonneg K ω k) (sq_nonneg _)))]
    exact hw_le_pt ω
  refine ⟨hw_int, ?_⟩
  have hstep_desc := fun k (hk : k ∈ Finset.Icc 1 K) ↦
    hetero_one_step_descent S (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      hL hsmooth hhet (fun ω ↦ hγHat_le_γm ω k) (fun ω ↦ hγHat_le_8L ω k)
  have htele := sum_Icc_sub_telescope (fun k ↦ ∫ ω, F (S.xHat K k ω) ∂P) hK1
  have hFk1_ge : F xStar ≤ ∫ ω, F (S.xHat K (K + 1) ω) ∂P := by
    have hle := integral_mono (integrable_const (F xStar))
      (hstep_desc K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)).2.1 fun ω ↦ hmin (Set.mem_univ _)
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  have hinit_xHat1 := hetero_init_xHat1_le S hL hsmooth hhet hmin hinit hstep
  have hinit_xHat1_simp : ∫ ω, F (S.xHat K 1 ω) ∂P - F xStar ≤
      (9 / 4 : ℝ) * Δ + (M : ℝ) * γm * ζ ^ 2 / 2 + (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 / 2 := by
    have h1 : (M : ℝ) ^ 2 * L * γm ^ 2 * (4 * L * Δ) ≤ Δ / 4 := by
      have hMLγ_nn : 0 ≤ (M : ℝ) * L * γm := by positivity
      have hsq : ((M : ℝ) * L * γm) ^ 2 ≤ 1 / 16 := by
        calc ((M : ℝ) * L * γm) ^ 2
            = ((M : ℝ) * L * γm) * ((M : ℝ) * L * γm) := sq _
          _ ≤ (1 / 4) * (1 / 4) := mul_le_mul hMLγ hMLγ hMLγ_nn (by norm_num)
          _ = 1 / 16 := by norm_num
      rw [show (M : ℝ) ^ 2 * L * γm ^ 2 * (4 * L * Δ) =
        4 * ((M : ℝ) * L * γm) ^ 2 * Δ by ring]
      linarith [mul_le_mul_of_nonneg_right hsq hΔ.le]
    have h2 : (M : ℝ) ^ 2 * L * γm ^ 2 * (2 * ζ ^ 2) ≤ (M : ℝ) * γm * ζ ^ 2 / 2 := by
      rw [show (M : ℝ) ^ 2 * L * γm ^ 2 * (2 * ζ ^ 2) =
        2 * ((M : ℝ) * L * γm) * ((M : ℝ) * γm * ζ ^ 2) by ring]
      linarith [mul_le_mul_of_nonneg_right hMLγ (by positivity : 0 ≤ (M : ℝ) * γm * ζ ^ 2)]
    linarith
  have hγsq_sum_le : ∑ k ∈ Finset.Icc 1 K, ∫ ω, (L * S.σ ^ 2 / 2) * (S.γHat K ω k) ^ 2 ∂P ≤
      (L * S.σ ^ 2 * γm / 2) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P := by
    rw [← integral_finset_sum_eq _ fun k hk ↦ (hstep_desc k hk).2.2.2.2.2.1, ← integral_const_mul]
    refine integral_mono (integrable_finset_sum_fun _ fun k hk ↦ (hstep_desc k hk).2.2.2.2.2.1)
      (hsum_γHat_int.const_mul _) fun ω ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsq : (S.γHat K ω k) ^ 2 ≤ γm * S.γHat K ω k := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hγHat_le_γm ω k) (S.γHat_nonneg K ω k)
    linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ L * S.σ ^ 2 / 2 by positivity)]
  have hsum_desc :
      (3 / 8 : ℝ) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P ≤
      ((9 / 4 : ℝ) * Δ + (M : ℝ) * γm * ζ ^ 2 / 2 + (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 / 2) +
        (1 / 16 : ℝ) * ∫ ω, ((8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P +
        (5 * ζ ^ 2 / 8) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P +
        (L * S.σ ^ 2 * γm / 2) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P := by
    have hsum_ineq := Finset.sum_le_sum fun k hk ↦ (hstep_desc k hk).2.2.2.2.2.2
    rw [← Finset.mul_sum, ← integral_finset_sum_eq _ fun k hk ↦ (hstep_desc k hk).2.2.1,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, htele,
      ← integral_finset_sum_eq _ fun k hk ↦ (hstep_desc k hk).2.2.2.1,
      ← integral_finset_sum_eq _ fun k hk ↦ (hstep_desc k hk).2.2.2.2.1] at hsum_ineq
    have heq_diff : ∫ ω, ∑ k ∈ Finset.Icc 1 K,
          (L ^ 2 / 2) * (S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P =
        (1 / 16 : ℝ) * ∫ ω, ((8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2) ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have heq_zeta : ∫ ω, ∑ k ∈ Finset.Icc 1 K, (5 * ζ ^ 2 / 8) * S.γHat K ω k ∂P =
        (5 * ζ ^ 2 / 8) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [Finset.mul_sum]
    rw [heq_diff, heq_zeta] at hsum_ineq
    linarith [hsum_ineq, hFk1_ge, hinit_xHat1_simp, hγsq_sum_le]
  have hsum_γHat_exp_le : ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P ≤ (K : ℝ) * γm := by
    have h := integral_mono hsum_γHat_int (integrable_const ((K : ℝ) * γm)) hsum_ub
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  have hmain_num : ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P ≤
      (73 / 10 : ℝ) * Δ + 4 * (K : ℝ) * L * S.σ ^ 2 * γm ^ 2 +
        4 * (K : ℝ) * γm * ζ ^ 2 := by
    have h16 := mul_le_mul_of_nonneg_left hlem11 (by norm_num : (0 : ℝ) ≤ 1 / 16)
    have hcomb : (5 / 16 : ℝ) * ∫ ω, ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P ≤
        (73 / 32 : ℝ) * Δ + (9 / 16 : ℝ) * (M : ℝ) * γm * ζ ^ 2 +
          (11 / 16 : ℝ) * ζ ^ 2 * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P +
          (5 / 8 : ℝ) * (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 +
          (5 / 8 : ℝ) * (L * S.σ ^ 2 * γm) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P := by
      have hterm1 : (1 / 16 : ℝ) * (2 * L * γm * S.σ ^ 2 *
            ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P)) =
          (1 / 8 : ℝ) * (M : ℝ) * L * S.σ ^ 2 * γm ^ 2 +
            (1 / 8 : ℝ) * (L * S.σ ^ 2 * γm) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P := by
        ring
      have hterm2 : (1 / 16 : ℝ) * (ζ ^ 2 *
            ((M : ℝ) * γm + ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P)) =
          (1 / 16 : ℝ) * (M : ℝ) * γm * ζ ^ 2 +
            (1 / 16 : ℝ) * ζ ^ 2 * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k ∂P := by
        ring
      linarith [hsum_desc, h16, hterm1, hterm2]
    have hmul_K1 := mul_le_mul_of_nonneg_left hsum_γHat_exp_le
      (by positivity : 0 ≤ (11 / 16 : ℝ) * ζ ^ 2)
    have hmul_K2 := mul_le_mul_of_nonneg_left hsum_γHat_exp_le
      (by positivity : 0 ≤ (5 / 8 : ℝ) * (L * S.σ ^ 2 * γm))
    have hMK_z := mul_le_mul_of_nonneg_right hMK_real
      (by positivity : 0 ≤ (9 / 16 : ℝ) * γm * ζ ^ 2)
    have hMK_s := mul_le_mul_of_nonneg_right hMK_real
      (by positivity : 0 ≤ (5 / 8 : ℝ) * L * S.σ ^ 2 * γm ^ 2)
    have h32 : (5 / 16 : ℝ) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖gradF (S.x k ω)‖ ^ 2 ∂P ≤
        (73 / 32 : ℝ) * Δ + (20 / 16 : ℝ) * (K : ℝ) * γm * ζ ^ 2 +
          (10 / 8 : ℝ) * (K : ℝ) * L * S.σ ^ 2 * γm ^ 2 := by
      linarith
    have hm := mul_le_mul_of_nonneg_left h32 (by norm_num : (0 : ℝ) ≤ 16 / 5)
    have h_z_nn : 0 ≤ (K : ℝ) * γm * ζ ^ 2 := by positivity
    have h_s_nn : 0 ≤ (K : ℝ) * L * S.σ ^ 2 * γm ^ 2 := by positivity
    linarith
  have hgrad_div : ∫ ω, weightedGradSq gradF (S.γHat K ω) (fun k ↦ S.x k ω) K ∂P ≤
      (657 / 5 : ℝ) * (Δ / ((K : ℝ) * γm)) + 72 * (L * S.σ ^ 2 * γm) + 72 * ζ ^ 2 := by
    have h1 := integral_mono hw_int (hsum_γgrad_int.const_mul ((K : ℝ) * γm / 18)⁻¹) hw_le_pt
    rw [integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hmain_num (inv_nonneg.mpr hden_pos.le)
    have h3 : ((K : ℝ) * γm / 18)⁻¹ *
          ((73 / 10 : ℝ) * Δ + 4 * (K : ℝ) * L * S.σ ^ 2 * γm ^ 2 +
            4 * (K : ℝ) * γm * ζ ^ 2) =
        (657 / 5 : ℝ) * (Δ / ((K : ℝ) * γm)) + 72 * (L * S.σ ^ 2 * γm) + 72 * ζ ^ 2 := by
      field_simp [hK_pos.ne', hγm_pos.ne']; ring
    linarith [h1, h2, h3]
  obtain ⟨hterm1, hterm2⟩ := stepMax_tradeoff_bounds hM1 hK1 (by norm_num : (0 : ℝ) < 4) hL hΔ hσ
  change Δ / ((K : ℝ) * γm) ≤
      4 * ((M : ℝ) * L * Δ) / (K : ℝ) + Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ)) at hterm1
  change L * S.σ ^ 2 * γm ≤ Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ)) at hterm2
  have h657 : (657 / 5 : ℝ) * (Δ / ((K : ℝ) * γm)) ≤
      (2628 / 5 : ℝ) * (((M : ℝ) * L * Δ) / (K : ℝ)) +
        (657 / 5 : ℝ) * Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ)) := by
    calc (657 / 5 : ℝ) * (Δ / ((K : ℝ) * γm))
        ≤ (657 / 5 : ℝ) * (4 * ((M : ℝ) * L * Δ) / (K : ℝ) +
            Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ))) :=
          mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 657 / 5)
      _ = _ := by ring
  have h72 := mul_le_mul_of_nonneg_left hterm2 (by norm_num : (0 : ℝ) ≤ 72)
  have hopt_nn : 0 ≤ ((M : ℝ) * L * Δ) / (K : ℝ) := by positivity
  have hstat_nn : 0 ≤ Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ)) := Real.sqrt_nonneg _
  have hzeta_nn : 0 ≤ ζ ^ 2 := sq_nonneg _
  linarith [hgrad_div, h657, h72, hopt_nn, hstat_nn, hzeta_nn]

/-- **Theorem 4 (, explicit categorical random output `x̃_K`)**:
on the product probability space `P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))`, the randomly
sampled iterate `x̃_K = randomWeightedOutput (S.γHat K ω) (fun k ↦ S.x k ω) K u` satisfies
`𝔼[‖∇F(x̃_K)‖^2] ≤ 526 * (M L Δ / K + √(L Δ σ^2 / K) + ζ^2)`. -/
theorem hetero_nonconvex_random_output_grad_sq_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {gradF : E → E} {L Δ ζ : ℝ} {xStar : E} {K : ℕ}
    (hMK : M ≤ K) (hL : 0 < L) (hΔ : 0 < Δ) (hσ : 0 < S.σ)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hhet : HasBoundedHeterogeneity S.gradFm gradF ζ)
    (hmin : IsMinOn F Set.univ xStar)
    (hinit : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ)
    (hstep : S.stepRule = heteroStepRule K L Δ S.σ) :
    ∫ p, ‖gradF (randomWeightedOutput (S.γHat K p.1) (fun k ↦ S.x k p.1) K p.2)‖ ^ 2
        ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) ≤
      526 * (((M : ℝ) * L * Δ) / (K : ℝ) + Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ)) + ζ ^ 2) := by
  have hM1 : 1 ≤ M := NeZero.pos M
  have hK1 : 1 ≤ K := hM1.trans hMK
  have hpos : ∀ ω, 0 < ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k := fun ω ↦ by
    have hlb := hetero_stepsize_lower_bound (S.worker ω) hK1 (Δ := Δ) (σ := S.σ) hL
    have hγm_pos := heteroStepMax_pos hM1 hK1 hL hΔ hσ
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have heq : ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k =
        ∑ k ∈ Finset.Icc 1 K,
          hatStepSize (S.worker ω) K (heteroStepRule K L Δ S.σ (S.worker ω)) k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [S.γHat_def, S.γ_def, hatStepSize_def, hstep]
    rw [heq]; exact lt_of_lt_of_le (by positivity) hlb
  obtain ⟨_, _, htower⟩ := S.integral_randomWeightedOutput_grad_sq_eq hsmooth hK1 hpos
  obtain ⟨_, hbound⟩ := hetero_nonconvex_grad_sq_le S hMK hL hΔ hσ hsmooth hhet hmin hinit hstep
  exact htower.trans_le hbound

end Papers.arxiv_2206_07638

