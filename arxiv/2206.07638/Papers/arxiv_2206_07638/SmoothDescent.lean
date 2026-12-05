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

public import Papers.arxiv_2206_07638.AsyncModel
public import Papers.arxiv_2206_07638.SmoothConvex
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Shared Smooth Virtual-Iterate Descent and Random-Output Infrastructure

Provides shared virtual-iterate causal independence, `L`-smooth one-step and initial-step
expectation descent lemmas, categorical random-output measurability and tower identities over
`P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))`, and delay-window / stepsize trade-off helpers
reused by both the homogeneous smooth non-convex analysis (`SmoothNonConvex.lean`) and the
heterogeneous smooth non-convex analysis (`Heterogeneous.lean`).

## Main declarations

- **Virtual-iterate decoupling & smooth descent**:
  `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.indepFun_xHat_x_worker_xi`,
  `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.indepFun_gradF_xHat_x_worker_xi`,
  `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.memLp_grad_of_hasLipschitzGrad`,
  `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.integrable_smooth_apply`,
  `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.expect_smooth_xHat_succ_sub_le`,
  `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.expect_smooth_xHat_one_sub_le`.
- **Random categorical output**:
  `Papers.arxiv_2206_07638.weightedGradSq`,
  `Papers.arxiv_2206_07638.randomWeightedIndex`,
  `Papers.arxiv_2206_07638.randomWeightedOutput`,
  `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.integral_randomWeightedOutput_grad_sq_eq`.
- **Shared delay-window and stepsize trade-off helpers**:
  `Papers.arxiv_2206_07638.sum_hatStepSize_ge_of_small_delay_ge`,
  `Papers.arxiv_2206_07638.stepSize_sq_mul_init_window_le`,
  `Papers.arxiv_2206_07638.hatStepSize_sq_mul_window_le`,
  `Papers.arxiv_2206_07638.stepMax_tradeoff_bounds`.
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

/-! ### 1. Virtual-iterate causal independence and smooth descent -/

namespace HeteroAsyncSGDModel

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]

/-- Joint independence of `(S.xHat K k, S.x k, S.worker)` from `S.ξ k m` for `1 ≤ k ≤ K`, since
both `x_k` and `x̂_k` depend only on `(x_0, worker)` and dispatch slots strictly before step `k`. -/
theorem indepFun_xHat_x_worker_xi (S : HeteroAsyncSGDModel Ω Ξ E P M) {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (m : Fin M) :
    IndepFun (fun ω ↦ (S.xHat K k ω, S.x k ω, S.worker ω)) (S.ξ k m) P := by
  classical
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let z₀ : Ξ := S.ξ 0 ⟨0, NeZero.pos M⟩ (Classical.choice hne)
  let I : Finset (ℕ × Fin M) := (Finset.range k) ×ˢ Finset.univ
  have hnot : (k, m) ∉ I := by simp [I]
  have hsep : TopologicalSpace.IsSeparable (Set.range S.x₀) :=
    (stronglyMeasurable_iff_measurable_separable.mp S.x₀_stronglyMeasurable).2
  let p₀ : E := S.x₀ (Classical.choice hne)
  let R : Set E := Set.range S.x₀
  let clamp : E → E := fun u ↦ if u ∈ closure R then u else p₀
  have hclamp_sm : StronglyMeasurable clamp := by
    rw [stronglyMeasurable_iff_measurable_separable]
    refine ⟨Measurable.ite isClosed_closure.measurableSet measurable_id measurable_const,
      hsep.closure.mono ?_⟩
    rintro y ⟨u, rfl⟩; dsimp [clamp]; split_ifs with hu
    · exact hu
    · exact subset_closure ⟨Classical.choice hne, rfl⟩
  have hclamp_x₀ : ∀ ω, clamp (S.x₀ ω) = S.x₀ ω := fun ω ↦ by
    dsimp only [clamp]; split_ifs with h
    · rfl
    · exact absurd (subset_closure (Set.mem_range_self ω)) h
  have hw_m : Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦ b.2.1) :=
    measurable_fst.comp measurable_snd
  have hz_m : ∀ pm : ℕ × Fin M,
      Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
        if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) := fun pm ↦ by
    by_cases hpm : pm ∈ I
    · rw [show (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
          if h : pm ∈ I then b.2.2 ⟨pm, h⟩ else z₀) = fun b ↦ b.2.2 ⟨pm, hpm⟩ from
        funext fun b ↦ by simp [hpm]]
      exact (measurable_pi_apply (⟨pm, hpm⟩ : I)).comp (measurable_snd.comp measurable_snd)
    · rw [show (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
          if h : pm ∈ I then b.2.2 ⟨pm, h⟩ else z₀) = fun _ ↦ z₀ from
        funext fun b ↦ by simp [hpm]]
      exact measurable_const
  let evalB : ℕ → E × (ℕ → Fin M) × (∀ _r : I, Ξ) → E := fun q b ↦
    S.evalIterOnSlots (clamp b.1) b.2.1
      (fun pm ↦ if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) q
  have heval_sm : ∀ q, StronglyMeasurable (evalB q) := fun q ↦
    S.evalIterOnSlots_comp_stronglyMeasurable
      (hclamp_sm.comp_measurable measurable_fst) hw_m hz_m q
  let termB : Fin M → ℕ → E × (ℕ → Fin M) × (∀ _r : I, Ξ) → E := fun m' p b ↦
    (if b.2.1 k ≠ m' ∧ prevIter b.2.1 k m' = p
      then S.stepRule b.2.1 (nextIter b.2.1 K k m') else 0) •
      S.gradSample m' (evalB p b, if hpm : (p, m') ∈ I then b.2.2 ⟨(p, m'), hpm⟩ else z₀)
  have hterm_sm : ∀ m' p, StronglyMeasurable (termB m' p) := fun m' p ↦ by
    have hc_m : Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
        if b.2.1 k ≠ m' ∧ prevIter b.2.1 k m' = p
          then S.stepRule b.2.1 (nextIter b.2.1 K k m') else 0) :=
      Measurable.ite
        ((measurableSet_eq_fun ((measurable_pi_apply k).comp hw_m) measurable_const).compl.inter
          (measurableSet_eq_fun ((prevIter_comp_measurable k m').comp hw_m) measurable_const))
        ((S.stepRule_nextIter_measurable K k m').comp hw_m) measurable_const
    exact hc_m.stronglyMeasurable.smul
      ((S.gradSample_stronglyMeasurable m').comp_measurable
        ((heval_sm p).measurable.prodMk (hz_m (p, m'))))
  let sumB : E × (ℕ → Fin M) × (∀ _r : I, Ξ) → E := fun b ↦
    ∑ m' : Fin M, ∑ p ∈ Finset.range k, termB m' p b
  have hxHatB_sm : StronglyMeasurable (fun b ↦ evalB k b - sumB b) :=
    (heval_sm k).sub
      (Finset.stronglyMeasurable_fun_sum _ fun m' _ ↦
        Finset.stronglyMeasurable_fun_sum _ fun p _ ↦ hterm_sm m' p)
  let Φ : E × (ℕ → Fin M) × (∀ _r : I, Ξ) → E × E × (ℕ → Fin M) := fun b ↦
    (evalB k b - sumB b, evalB k b, b.2.1)
  have hind := (S.indepFun_slots_of_notMem hnot).comp
    (hxHatB_sm.measurable.prodMk ((heval_sm k).measurable.prodMk hw_m)) measurable_id
  have heq : (Φ ∘ fun ω ↦ (S.x₀ ω, S.worker ω, fun r : I ↦ S.ξ r.1.1 r.1.2 ω)) =
      fun ω ↦ (S.xHat K k ω, S.x k ω, S.worker ω) := by
    funext ω
    have heval_eq : ∀ q ≤ k,
        evalB q (S.x₀ ω, S.worker ω, fun r : I ↦ S.ξ r.1.1 r.1.2 ω) = S.x q ω := fun q hqk ↦ by
      dsimp only [evalB]; rw [hclamp_x₀]; symm
      refine S.x_eq_evalIterOnSlots z₀ fun pm hpm ↦ ?_
      simp only [I, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
      exact lt_of_lt_of_le (fst_lt_of_mem_usedSlots (S.worker ω) hpm) hqk
    simp only [Function.comp_apply, Φ, Prod.mk.injEq, and_true]
    refine ⟨?_, heval_eq k le_rfl⟩
    rw [heval_eq k le_rfl]
    have hdiff := asyncSGDIter_sub_virtualIter (S.worker ω) (S.γ ω) (S.oracle ω) (S.x₀ ω) hk1 hkK
    have hxhat : S.xHat K k ω = S.x k ω - (S.x k ω - S.xHat K k ω) := by abel
    rw [hxhat]; congr 1
    rw [S.x_def, S.xHat_def, hdiff]
    have hfilt : (∑ m' ∈ Finset.univ.erase (S.worker ω k),
        S.γ ω (nextIter (S.worker ω) K k m') •
          S.oracle ω (prevIter (S.worker ω) k m') m'
            (asyncSGDIter (S.worker ω) (S.γ ω) (S.oracle ω) (S.x₀ ω)
              (prevIter (S.worker ω) k m'))) =
        ∑ m' : Fin M,
          if S.worker ω k ≠ m' then
            S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m') •
              S.gradSample m' (S.x (prevIter (S.worker ω) k m') ω,
                S.ξ (prevIter (S.worker ω) k m') m' ω)
          else 0 := by
      simp_rw [← S.x_def, S.oracle_def, S.γ_def]
      rw [← Finset.sum_filter]; congr 1; ext m'; simp [ne_comm]
    rw [hfilt]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    have hp_lt : prevIter (S.worker ω) k m' < k := prevIter_lt _ hk1 m'
    rw [Finset.sum_eq_single (prevIter (S.worker ω) k m')]
    · have hp_mem : (prevIter (S.worker ω) k m', m') ∈ I :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp_lt, Finset.mem_univ _⟩
      dsimp only [termB]; rw [heval_eq _ hp_lt.le]
      by_cases hne_m : S.worker ω k ≠ m' <;> simp [hne_m, hp_mem]
    · intro p _ hpne; simp [termB, hpne.symm]
    · intro hnot_p; exact absurd (Finset.mem_range.mpr hp_lt) hnot_p
  rw [← heq]; exact hind

/-- Independence of `(gradF (S.xHat K k ω), S.x k ω, S.worker ω)` from `S.ξ k m` (`1 ≤ k ≤ K`)
for any measurable map `gradF : E → E`. -/
theorem indepFun_gradF_xHat_x_worker_xi (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {gradF : E → E} (hgradF_m : Measurable gradF)
    {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (m : Fin M) :
    IndepFun (fun ω ↦ (gradF (S.xHat K k ω), S.x k ω, S.worker ω)) (S.ξ k m) P := by
  have hind := S.indepFun_xHat_x_worker_xi hk1 hkK m
  simpa [Function.comp_def] using
    hind.comp ((hgradF_m.comp measurable_fst).prodMk measurable_snd) measurable_id

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- Any `L`-smooth function `F` has `L²`-integrable gradient along any `Y ∈ L²(P; E)`. -/
theorem memLp_grad_of_hasLipschitzGrad {L : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) {Y : Ω → E}
    (hY_sm : StronglyMeasurable Y) (hY_L2 : MemLp Y 2 P) :
    MemLp (fun ω ↦ gradF (Y ω)) 2 P := by
  have hsm : StronglyMeasurable (fun ω ↦ gradF (Y ω)) :=
    hsmooth.continuous_grad.comp_stronglyMeasurable hY_sm
  have hdom : MemLp (fun ω ↦ ‖gradF 0‖ + L * ‖Y ω‖) 2 P :=
    (memLp_const ‖gradF 0‖).add (hY_L2.norm.const_mul L)
  refine hdom.of_le hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hsmooth.nonneg (norm_nonneg _)))]
  have hlip : ‖gradF (Y ω) - gradF 0‖ ≤ L * ‖Y ω‖ := by
    simpa [sub_zero] using hsmooth.lipschitz (Y ω) 0
  have htri : ‖gradF (Y ω)‖ ≤ ‖gradF 0‖ + ‖gradF (Y ω) - gradF 0‖ := by
    simpa [add_sub_cancel] using norm_add_le (gradF 0) (gradF (Y ω) - gradF 0)
  linarith

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- Any `L`-smooth function `F` is integrable along any `Y ∈ L²(P; E)`. -/
theorem integrable_smooth_apply {L : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) {Y : Ω → E}
    (hY_sm : StronglyMeasurable Y) (hY_L2 : MemLp Y 2 P) :
    Integrable (fun ω ↦ F (Y ω)) P := by
  have hsm : StronglyMeasurable (fun ω ↦ F (Y ω)) :=
    hsmooth.continuous.comp_stronglyMeasurable hY_sm
  have hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hY_sm.aestronglyMeasurable).mp hY_L2
  have hdom : Integrable (fun ω ↦ (|F 0| + ‖gradF 0‖) + (‖gradF 0‖ + L / 2) * ‖Y ω‖ ^ 2) P :=
    (integrable_const _).add (hY_sq.const_mul _)
  refine hdom.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hquad := hsmooth.abs_sub_sub_inner_le 0 (Y ω)
  simp only [sub_zero] at hquad
  have hinner : |⟪gradF 0, Y ω⟫| ≤ ‖gradF 0‖ * ‖Y ω‖ := abs_real_inner_le_norm _ _
  have hnorm_le : ‖Y ω‖ ≤ 1 + ‖Y ω‖ ^ 2 := by nlinarith [sq_nonneg (‖Y ω‖ - 1)]
  have hmul_le : ‖gradF 0‖ * ‖Y ω‖ ≤ ‖gradF 0‖ * (1 + ‖Y ω‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
  have habs_tri : |F (Y ω)| ≤ |F 0| + |⟪gradF 0, Y ω⟫| + |F (Y ω) - F 0 - ⟪gradF 0, Y ω⟫| := by
    have h1 := abs_add_le (F 0 + ⟪gradF 0, Y ω⟫) (F (Y ω) - F 0 - ⟪gradF 0, Y ω⟫)
    have h2 := abs_add_le (F 0) ⟪gradF 0, Y ω⟫
    have heq : (F 0 + ⟪gradF 0, Y ω⟫) + (F (Y ω) - F 0 - ⟪gradF 0, Y ω⟫) = F (Y ω) := by ring
    rw [heq] at h1; linarith
  linarith

private theorem xHat_succ_eq (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {K k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    S.xHat K (k + 1) ω = S.xHat K k ω - S.γHat K ω k • S.g k ω := by
  rw [S.xHat_def, virtualIter_succ_of_pos _ _ _ _ _ hk, ← S.xHat_def,
    S.oracle_def, ← S.x_def, ← S.g_def, hatStepSize_def, ← S.γHat_def]

private theorem xHat_le_succ_stronglyMeasurable (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {K k : ℕ} (hK : 1 ≤ K) (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) :
    StronglyMeasurable (S.xHat K k) := by
  rcases Nat.eq_or_lt_of_le hkK with rfl | hlt
  · rw [show S.xHat K (K + 1) = fun ω ↦ S.xHat K K ω - S.γHat K ω K • S.g K ω from
      funext (S.xHat_succ_eq hK)]
    exact (S.xHat_stronglyMeasurable hK le_rfl).sub
      ((S.γHat_measurable K K).stronglyMeasurable.smul (S.g_stronglyMeasurable K))
  · exact S.xHat_stronglyMeasurable hk1 (by omega)

private theorem xHat_le_succ_memLp (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {K k : ℕ} (hK : 1 ≤ K) (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) :
    MemLp (S.xHat K k) 2 P := by
  rcases Nat.eq_or_lt_of_le hkK with rfl | hlt
  · rw [show S.xHat K (K + 1) = fun ω ↦ S.xHat K K ω - S.γHat K ω K • S.g K ω from
      funext (S.xHat_succ_eq hK)]
    refine (S.xHat_memLp hK le_rfl).sub (memLp_bdd_smul (S.γHat_measurable K K)
      S.stepBound_nonneg (fun ω ↦ ?_) (S.g_stronglyMeasurable K) (S.g_memLp K))
    rw [abs_of_nonneg (S.γHat_nonneg K ω K)]; exact S.γHat_le K ω K
  · exact S.xHat_memLp hk1 (by omega)

/-- Expected one-step smoothness bound along the virtual sequence `x̂_{k+1} = x̂_k - γ̂_k • g_k`
(`1 ≤ k ≤ K`), decoupling the stochastic gradient `g_k` via Assumption 1. -/
theorem expect_smooth_xHat_succ_sub_le (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {L : ℝ} {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    Integrable (fun ω ↦ F (S.xHat K k ω)) P ∧
    Integrable (fun ω ↦ F (S.xHat K (k + 1) ω)) P ∧
    Integrable (fun ω ↦
      -(S.γHat K ω k * ⟪S.gradFm (S.worker ω k) (S.x k ω), gradF (S.xHat K k ω)⟫) +
        (L / 2) * (S.γHat K ω k) ^ 2 *
          (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2)) P ∧
    ∫ ω, F (S.xHat K (k + 1) ω) ∂P - ∫ ω, F (S.xHat K k ω) ∂P ≤
      ∫ ω, (-(S.γHat K ω k * ⟪S.gradFm (S.worker ω k) (S.x k ω), gradF (S.xHat K k ω)⟫) +
        (L / 2) * (S.γHat K ω k) ^ 2 *
          (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2)) ∂P := by
  have hK : 1 ≤ K := hk1.trans hkK
  have hFk_int : Integrable (fun ω ↦ F (S.xHat K k ω)) P := integrable_smooth_apply hsmooth
    (S.xHat_le_succ_stronglyMeasurable hK hk1 (by omega))
    (S.xHat_le_succ_memLp hK hk1 (by omega))
  have hFk1_int : Integrable (fun ω ↦ F (S.xHat K (k + 1) ω)) P := integrable_smooth_apply hsmooth
    (S.xHat_le_succ_stronglyMeasurable hK (by omega) (by omega))
    (S.xHat_le_succ_memLp hK (by omega) (by omega))
  let U : Ω → E := fun ω ↦ gradF (S.xHat K k ω)
  have hU_sm : StronglyMeasurable U :=
    hsmooth.continuous_grad.comp_stronglyMeasurable (S.xHat_stronglyMeasurable hk1 hkK)
  have hU_L2 : MemLp U 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth
      (S.xHat_stronglyMeasurable hk1 hkK) (S.xHat_memLp hk1 hkK)
  let c₁ : (ℕ → Fin M) → ℝ := fun w ↦ hatStepSize w K (S.stepRule w) k
  have hc₁_m : Measurable c₁ := S.stepRule_hat_measurable K k
  have hc₁_nn : ∀ w, 0 ≤ c₁ w := fun w ↦ by
    dsimp [c₁]; rw [hatStepSize_def]; exact S.stepRule_nonneg w _
  have hc₁_le : ∀ w, c₁ w ≤ S.stepBound := fun w ↦ by
    dsimp [c₁]; rw [hatStepSize_def]; exact S.stepRule_le w _
  obtain ⟨hinn_g_int, hinn_fm_int, hinn_eq⟩ := S.integral_inner_g_eq
    (fun m ↦ S.indepFun_gradF_xHat_x_worker_xi hsmooth.continuous_grad.measurable hk1 hkK m)
    hU_sm hU_L2 hc₁_m S.stepBound_nonneg fun w ↦ by
      rw [abs_of_nonneg (hc₁_nn w)]; exact hc₁_le w
  obtain ⟨hg_sq_int, hfm_sq_int, hg_sq_le⟩ := S.integral_norm_g_sq_le k
    (c := fun w ↦ (L / 2) * (c₁ w) ^ 2) (B := (L / 2) * S.stepBound ^ 2)
    (measurable_const.mul ((continuous_pow 2).measurable.comp hc₁_m))
    (fun w ↦ mul_nonneg (div_nonneg hsmooth.nonneg zero_le_two) (sq_nonneg _))
    (fun w ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc₁_nn w) (hc₁_le w) 2)
      (div_nonneg hsmooth.nonneg zero_le_two))
  have hγ_eq : ∀ ω, c₁ (S.worker ω) = S.γHat K ω k := fun ω ↦ by
    dsimp [c₁]; rw [S.γHat_def, hatStepSize_def, S.γ_def]
  simp_rw [hγ_eq] at hinn_g_int hinn_fm_int hinn_eq hg_sq_int hfm_sq_int hg_sq_le
  have hneg_g_int : Integrable (fun ω ↦ -(S.γHat K ω k * ⟪S.g k ω, U ω⟫)) P := hinn_g_int.neg
  have hneg_fm_int : Integrable (fun ω ↦
      -(S.γHat K ω k * ⟪S.gradFm (S.worker ω k) (S.x k ω), U ω⟫)) P := hinn_fm_int.neg
  have hpt : ∀ ω, F (S.xHat K (k + 1) ω) - F (S.xHat K k ω) ≤
      -(S.γHat K ω k * ⟪S.g k ω, U ω⟫) + (L / 2) * (S.γHat K ω k) ^ 2 * ‖S.g k ω‖ ^ 2 := by
    intro ω
    have hrec : S.xHat K (k + 1) ω - S.xHat K k ω = -(S.γHat K ω k • S.g k ω) := by
      rw [S.xHat_succ_eq hk1 ω]; abel
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (S.xHat K k ω) (S.xHat K (k + 1) ω)
    rw [hrec, inner_neg_right, real_inner_smul_right,
      real_inner_comm (S.g k ω) (gradF (S.xHat K k ω)), norm_neg, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs] at hdesc
    dsimp only [U]; linarith
  refine ⟨hFk_int, hFk1_int, hneg_fm_int.add hfm_sq_int, ?_⟩
  calc ∫ ω, F (S.xHat K (k + 1) ω) ∂P - ∫ ω, F (S.xHat K k ω) ∂P
      = ∫ ω, (F (S.xHat K (k + 1) ω) - F (S.xHat K k ω)) ∂P := (integral_sub hFk1_int hFk_int).symm
    _ ≤ ∫ ω, (-(S.γHat K ω k * ⟪S.g k ω, U ω⟫) +
          (L / 2) * (S.γHat K ω k) ^ 2 * ‖S.g k ω‖ ^ 2) ∂P :=
        integral_mono (hFk1_int.sub hFk_int) (hneg_g_int.add hg_sq_int) hpt
    _ = -(∫ ω, S.γHat K ω k * ⟪S.g k ω, U ω⟫ ∂P) +
          ∫ ω, (L / 2) * (S.γHat K ω k) ^ 2 * ‖S.g k ω‖ ^ 2 ∂P := by
        rw [integral_add hneg_g_int hg_sq_int, integral_neg]
    _ ≤ -(∫ ω, S.γHat K ω k * ⟪S.gradFm (S.worker ω k) (S.x k ω), U ω⟫ ∂P) +
          ∫ ω, (L / 2) * (S.γHat K ω k) ^ 2 *
            (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2) ∂P := by
        linarith [hinn_eq, hg_sq_le]
    _ = ∫ ω, (-(S.γHat K ω k * ⟪S.gradFm (S.worker ω k) (S.x k ω), U ω⟫) +
          (L / 2) * (S.γHat K ω k) ^ 2 *
            (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2)) ∂P := by
        rw [← integral_neg, ← integral_add hneg_fm_int hfm_sq_int]

private theorem init_noise_orth_and_var (S : HeteroAsyncSGDModel Ω Ξ E P M) (K : ℕ) :
    let γ1 : Fin M → (ℕ → Fin M) → ℝ := fun m w ↦ S.stepRule w (nextIter w K 1 m)
    let δ : Fin M → Ω → E := fun m ω ↦
      γ1 m (S.worker ω) • (S.gradSample m (S.x₀ ω, S.ξ 0 m ω) - S.gradFm m (S.x₀ ω))
    (∀ m, MemLp (δ m) 2 P) ∧
    (∀ m, Integrable (fun ω ↦ (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2) P) ∧
    ∫ ω, ‖∑ m : Fin M, δ m ω‖ ^ 2 ∂P ≤
      ∫ ω, ∑ m : Fin M, (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2 ∂P := by
  classical
  intro γ1 δ
  have hγ1_m : ∀ m, Measurable (γ1 m) := fun m ↦ S.stepRule_nextIter_measurable K 1 m
  have hγ1_nn : ∀ m w, 0 ≤ γ1 m w := fun m w ↦ S.stepRule_nonneg w _
  have hγ1_le : ∀ m w, γ1 m w ≤ S.stepBound := fun m w ↦ S.stepRule_le w _
  have hind0 : ∀ m : Fin M, IndepFun (fun ω ↦ (S.x₀ ω, S.worker ω)) (S.ξ 0 m) P := fun m ↦ by
    simpa [S.x_zero_eq] using S.indepFun_x_worker_xi_of_le (le_refl 0) m
  have hδ_L2 : ∀ m : Fin M, MemLp (δ m) 2 P := fun m ↦ by
    obtain ⟨hd_L2, _, _⟩ := S.memLp_gradSample_of_indep
      ((hind0 m).comp measurable_fst measurable_id) S.x₀_stronglyMeasurable S.x₀_memLp
    refine memLp_bdd_smul ((hγ1_m m).comp S.worker_measurable) S.stepBound_nonneg
      (fun ω ↦ by rw [abs_of_nonneg (hγ1_nn m _)]; exact hγ1_le m _)
      (((S.gradSample_stronglyMeasurable m).comp_measurable
        (S.x₀_measurable.prodMk (S.ξ_measurable 0 m))).sub
        ((S.gradFm_stronglyMeasurable m).comp_measurable S.x₀_measurable)) hd_L2
  have hδ_diag : ∀ m : Fin M,
      Integrable (fun ω ↦ ‖δ m ω‖ ^ 2) P ∧
      Integrable (fun ω ↦ (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2) P ∧
      ∫ ω, ‖δ m ω‖ ^ 2 ∂P ≤ ∫ ω, (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2 ∂P := fun m ↦ by
    have hlhs_int : Integrable (fun ω ↦ ‖δ m ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hδ_L2 m).aestronglyMeasurable).mp (hδ_L2 m)
    have hrhs_int : Integrable (fun ω ↦ (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2) P := by
      refine (integrable_const (S.stepBound ^ 2 * S.σ ^ 2)).mono'
        ((((continuous_pow 2).measurable.comp (hγ1_m m)).comp S.worker_measurable).mul
          measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hγ1_nn m _) (hγ1_le m _) 2) (sq_nonneg _)
    let ψ : (E × (ℕ → Fin M)) × Ξ → ℝ := fun q ↦
      (γ1 m q.1.2) ^ 2 * ‖S.gradSample m (q.1.1, q.2) - S.gradFm m q.1.1‖ ^ 2
    let φ : E × (ℕ → Fin M) → ℝ := fun y ↦ (γ1 m y.2) ^ 2 * S.σ ^ 2
    have hψ_m : Measurable ψ :=
      (((continuous_pow 2).measurable.comp (hγ1_m m)).comp
        (measurable_snd.comp measurable_fst)).mul
        ((continuous_pow 2).measurable.comp
          (((S.gradSample_stronglyMeasurable m).comp_measurable
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
            ((S.gradFm_stronglyMeasurable m).comp_measurable
              (measurable_fst.comp measurable_fst))).norm.measurable)
    have hψ_eq : (fun ω ↦ ψ ((S.x₀ ω, S.worker ω), S.ξ 0 m ω)) = fun ω ↦ ‖δ m ω‖ ^ 2 := by
      ext ω; simp [ψ, δ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hle : ∫ ω, ψ ((S.x₀ ω, S.worker ω), S.ξ 0 m ω) ∂P ≤
        ∫ ω, φ (S.x₀ ω, S.worker ω) ∂P :=
      indepFun_integral_comp_le (hind0 m) (S.x₀_measurable.prodMk S.worker_measurable)
        (S.ξ_measurable 0 m) hψ_m (by rwa [hψ_eq]) hrhs_int fun y ↦ by
          dsimp [ψ, φ]; rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (S.gradSample_variance_le 0 m y.1).2 (sq_nonneg _)
    rw [hψ_eq] at hle
    exact ⟨hlhs_int, hrhs_int, hle⟩
  have hδδ_zero : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ →
      Integrable (fun ω ↦ ⟪δ m₁ ω, δ m₂ ω⟫) P ∧ ∫ ω, ⟪δ m₁ ω, δ m₂ ω⟫ ∂P = 0 := by
    intro m₁ m₂ hne_m
    refine ⟨MemLp.integrable_inner (𝕜 := ℝ) (hδ_L2 m₁) (hδ_L2 m₂), ?_⟩
    have hdisj : ∀ w : ℕ → Fin M, True →
        (0, m₁) ∉ usedSlots w 0 ∧ (0, m₁) ∉ usedSlots w 0 ∧ (0, m₁) ≠ (0, m₂) := fun w _ ↦
      ⟨notMem_usedSlots_of_ge w le_rfl m₁, notMem_usedSlots_of_ge w le_rfl m₁,
        fun heq ↦ hne_m (congrArg Prod.snd heq)⟩
    have hind_g := S.indepFun_ite_gradSample_x_worker_xi (cond := fun _ ↦ True)
      MeasurableSet.univ hdisj
    have hind_fm := S.indepFun_ite_gradFm_x_worker_xi (cond := fun _ ↦ True)
      MeasurableSet.univ m₂ m₁ (fun w hw ↦ ⟨(hdisj w hw).1, (hdisj w hw).2.1⟩)
    simp only [↓reduceIte, S.x_zero_eq] at hind_g hind_fm
    let c12 : (ℕ → Fin M) → ℝ := fun w ↦ γ1 m₁ w * γ1 m₂ w
    have hc12_abs : ∀ w, |c12 w| ≤ S.stepBound ^ 2 := fun w ↦ by
      dsimp [c12]; rw [abs_of_nonneg (mul_nonneg (hγ1_nn m₁ w) (hγ1_nn m₂ w)), sq]
      exact mul_le_mul (hγ1_le m₁ w) (hγ1_le m₂ w) (hγ1_nn m₂ w) S.stepBound_nonneg
    obtain ⟨_, hg2_L2, _⟩ := S.memLp_gradSample_of_indep
      ((hind0 m₂).comp measurable_fst measurable_id) S.x₀_stronglyMeasurable S.x₀_memLp
    have hfm2_L2 : MemLp (fun ω ↦ S.gradFm m₂ (S.x₀ ω)) 2 P := by
      simpa [S.x_zero_eq] using S.gradFm_x_memLp m₂ 0
    obtain ⟨hg1_int, hfm1_int, hz1, _⟩ := S.integral_inner_gradSample_sub_eq_zero hind_g
      ((S.gradSample_stronglyMeasurable m₂).comp_measurable
        (S.x₀_measurable.prodMk (S.ξ_measurable 0 m₂))) hg2_L2
      S.x₀_stronglyMeasurable S.x₀_memLp ((hγ1_m m₁).mul (hγ1_m m₂)) (sq_nonneg _) hc12_abs
    obtain ⟨hg2_int, hfm2_int, hz2, _⟩ := S.integral_inner_gradSample_sub_eq_zero hind_fm
      ((S.gradFm_stronglyMeasurable m₂).comp_measurable S.x₀_measurable) hfm2_L2
      S.x₀_stronglyMeasurable S.x₀_memLp ((hγ1_m m₁).mul (hγ1_m m₂)) (sq_nonneg _) hc12_abs
    have hsplit : (fun ω ↦ ⟪δ m₁ ω, δ m₂ ω⟫) = fun ω ↦
        c12 (S.worker ω) *
            ⟪S.gradSample m₁ (S.x₀ ω, S.ξ 0 m₁ ω) - S.gradFm m₁ (S.x₀ ω),
              S.gradSample m₂ (S.x₀ ω, S.ξ 0 m₂ ω)⟫ -
          c12 (S.worker ω) *
            ⟪S.gradSample m₁ (S.x₀ ω, S.ξ 0 m₁ ω) - S.gradFm m₁ (S.x₀ ω),
              S.gradFm m₂ (S.x₀ ω)⟫ := by
      ext ω
      simp only [δ, c12, real_inner_smul_left, real_inner_smul_right, inner_sub_right]
      ring
    have hz1' : Integrable (fun ω ↦ c12 (S.worker ω) *
        ⟪S.gradSample m₁ (S.x₀ ω, S.ξ 0 m₁ ω) - S.gradFm m₁ (S.x₀ ω),
          S.gradSample m₂ (S.x₀ ω, S.ξ 0 m₂ ω)⟫) P := by
      refine (hg1_int.sub hfm1_int).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.sub_apply, Pi.mul_apply, c12]
      rw [inner_sub_left, mul_sub]
    have hz2' : Integrable (fun ω ↦ c12 (S.worker ω) *
        ⟪S.gradSample m₁ (S.x₀ ω, S.ξ 0 m₁ ω) - S.gradFm m₁ (S.x₀ ω),
          S.gradFm m₂ (S.x₀ ω)⟫) P := by
      refine (hg2_int.sub hfm2_int).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.sub_apply, Pi.mul_apply, c12]
      rw [inner_sub_left, mul_sub]
    have he1 : ∫ ω, c12 (S.worker ω) *
        ⟪S.gradSample m₁ (S.x₀ ω, S.ξ 0 m₁ ω) - S.gradFm m₁ (S.x₀ ω),
          S.gradSample m₂ (S.x₀ ω, S.ξ 0 m₂ ω)⟫ ∂P = 0 := hz1
    have he2 : ∫ ω, c12 (S.worker ω) *
        ⟪S.gradSample m₁ (S.x₀ ω, S.ξ 0 m₁ ω) - S.gradFm m₁ (S.x₀ ω),
          S.gradFm m₂ (S.x₀ ω)⟫ ∂P = 0 := hz2
    rw [hsplit, integral_sub hz1' hz2', he1, he2, sub_zero]
  refine ⟨hδ_L2, fun m ↦ (hδ_diag m).2.1, ?_⟩
  have hexp : ∀ ω, ‖∑ m : Fin M, δ m ω‖ ^ 2 =
      (∑ m : Fin M, ‖δ m ω‖ ^ 2) +
        ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪δ m₁ ω, δ m₂ ω⟫ := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₁), real_inner_self_eq_norm_sq]
  have hcross_int : Integrable
      (fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪δ m₁ ω, δ m₂ ω⟫) P :=
    integrable_finset_sum_fun _ fun m₁ _ ↦ integrable_finset_sum_fun _ fun m₂ hm₂ ↦
      (hδδ_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1
  calc ∫ ω, ‖∑ m : Fin M, δ m ω‖ ^ 2 ∂P
      = ∫ ω, ((∑ m : Fin M, ‖δ m ω‖ ^ 2) +
          ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪δ m₁ ω, δ m₂ ω⟫) ∂P := by simp_rw [hexp]
    _ = (∫ ω, ∑ m : Fin M, ‖δ m ω‖ ^ 2 ∂P) +
          ∫ ω, ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪δ m₁ ω, δ m₂ ω⟫ ∂P :=
        integral_add (integrable_finset_sum_fun _ fun m _ ↦ (hδ_diag m).1) hcross_int
    _ = ∑ m : Fin M, ∫ ω, ‖δ m ω‖ ^ 2 ∂P := by
        rw [integral_finset_sum_eq _ fun m _ ↦ (hδ_diag m).1,
          integral_finset_sum_eq _ fun m₁ _ ↦ integrable_finset_sum_fun _ fun m₂ hm₂ ↦
            (hδδ_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1]
        have hz : ∑ m₁ : Fin M, ∫ ω, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪δ m₁ ω, δ m₂ ω⟫ ∂P = 0 :=
          Finset.sum_eq_zero fun m₁ _ ↦ by
            rw [integral_finset_sum_eq _ fun m₂ hm₂ ↦
              (hδδ_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1]
            exact Finset.sum_eq_zero fun m₂ hm₂ ↦
              (hδδ_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).2
        rw [hz, add_zero]
    _ ≤ ∑ m : Fin M, ∫ ω, (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2 ∂P :=
        Finset.sum_le_sum fun m _ ↦ (hδ_diag m).2.2
    _ = ∫ ω, ∑ m : Fin M, (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2 ∂P :=
        (integral_finset_sum_eq _ fun m _ ↦ (hδ_diag m).2.1).symm

/-- Expected smoothness bound at the initial virtual step `x̂_1 = x_0 - ∑_m γ_{next(1, m)} • g_0^m`,
using pairwise independence of the initial worker samples `(ξ 0 m)_{m : Fin M}` given `(x_0, w)`. -/
theorem expect_smooth_xHat_one_sub_le (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {L : ℝ} {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (K : ℕ) (xStar : E) :
    Integrable (fun ω ↦ F (S.x₀ ω) - F xStar) P ∧
    Integrable (fun ω ↦ F (S.xHat K 1 ω) - F xStar) P ∧
    Integrable (fun ω ↦
      -⟪gradF (S.x₀ ω),
          ∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
            S.gradFm m (S.x₀ ω)⟫ +
        (L / 2) * ‖∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
            S.gradFm m (S.x₀ ω)‖ ^ 2 +
        (L / 2) * ∑ m : Fin M,
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 * S.σ ^ 2) P ∧
    ∫ ω, (F (S.xHat K 1 ω) - F xStar) ∂P ≤
      ∫ ω, (F (S.x₀ ω) - F xStar) ∂P +
        ∫ ω, (-⟪gradF (S.x₀ ω),
            ∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
              S.gradFm m (S.x₀ ω)⟫ +
          (L / 2) * ‖∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
              S.gradFm m (S.x₀ ω)‖ ^ 2 +
          (L / 2) * ∑ m : Fin M,
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m)) ^ 2 * S.σ ^ 2) ∂P := by
  classical
  let γ1 : Fin M → (ℕ → Fin M) → ℝ := fun m w ↦ S.stepRule w (nextIter w K 1 m)
  let δ : Fin M → Ω → E := fun m ω ↦
    γ1 m (S.worker ω) • (S.gradSample m (S.x₀ ω, S.ξ 0 m ω) - S.gradFm m (S.x₀ ω))
  let μv : Fin M → Ω → E := fun m ω ↦ γ1 m (S.worker ω) • S.gradFm m (S.x₀ ω)
  have hγ1_m : ∀ m, Measurable (γ1 m) := fun m ↦ S.stepRule_nextIter_measurable K 1 m
  have hγ1_nn : ∀ m w, 0 ≤ γ1 m w := fun m w ↦ S.stepRule_nonneg w _
  have hγ1_le : ∀ m w, γ1 m w ≤ S.stepBound := fun m w ↦ S.stepRule_le w _
  have hind0 : ∀ m : Fin M, IndepFun (fun ω ↦ (S.x₀ ω, S.worker ω)) (S.ξ 0 m) P := fun m ↦ by
    simpa [S.x_zero_eq] using S.indepFun_x_worker_xi_of_le (le_refl 0) m
  obtain ⟨hδ_L2, hσ_term_int, hD_sq_le⟩ := S.init_noise_orth_and_var K
  have hμv_sm : ∀ m : Fin M, StronglyMeasurable (μv m) := fun m ↦
    (((hγ1_m m).comp S.worker_measurable).stronglyMeasurable).smul
      ((S.gradFm_stronglyMeasurable m).comp_measurable S.x₀_measurable)
  have hμv_L2 : ∀ m : Fin M, MemLp (μv m) 2 P := fun m ↦ by
    have hfm0 : MemLp (fun ω ↦ S.gradFm m (S.x₀ ω)) 2 P := by
      simpa [S.x_zero_eq] using S.gradFm_x_memLp m 0
    exact memLp_bdd_smul ((hγ1_m m).comp S.worker_measurable) S.stepBound_nonneg
      (fun ω ↦ by rw [abs_of_nonneg (hγ1_nn m _)]; exact hγ1_le m _)
      ((S.gradFm_stronglyMeasurable m).comp_measurable S.x₀_measurable) hfm0
  have hxHat1_eq : S.xHat K 1 = fun ω ↦ S.x₀ ω - (∑ m : Fin M, δ m ω + ∑ m : Fin M, μv m ω) := by
    ext ω; rw [S.xHat_def, virtualIter_one]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [δ, μv, γ1]; rw [← smul_add, sub_add_cancel, S.oracle_def, S.γ_def]
  have hxHat1_sm : StronglyMeasurable (S.xHat K 1) := by
    rw [hxHat1_eq]
    refine S.x₀_stronglyMeasurable.sub ((Finset.stronglyMeasurable_fun_sum _ fun m _ ↦ ?_).add
      (Finset.stronglyMeasurable_fun_sum _ fun m _ ↦ hμv_sm m))
    exact (((hγ1_m m).comp S.worker_measurable).stronglyMeasurable).smul
      (((S.gradSample_stronglyMeasurable m).comp_measurable
        (S.x₀_measurable.prodMk (S.ξ_measurable 0 m))).sub
        ((S.gradFm_stronglyMeasurable m).comp_measurable S.x₀_measurable))
  have hxHat1_L2 : MemLp (S.xHat K 1) 2 P := by
    rw [hxHat1_eq]
    exact S.x₀_memLp.sub ((memLp_sum_fun _ fun m _ ↦ hδ_L2 m).add
      (memLp_sum_fun _ fun m _ ↦ hμv_L2 m))
  have hFx0_int : Integrable (fun ω ↦ F (S.x₀ ω) - F xStar) P :=
    (integrable_smooth_apply hsmooth S.x₀_stronglyMeasurable S.x₀_memLp).sub (integrable_const _)
  have hFxHat1_int : Integrable (fun ω ↦ F (S.xHat K 1 ω) - F xStar) P :=
    (integrable_smooth_apply hsmooth hxHat1_sm hxHat1_L2).sub (integrable_const _)
  let U0 : Ω → E := fun ω ↦ gradF (S.x₀ ω)
  let D : Ω → E := fun ω ↦ ∑ m : Fin M, δ m ω
  let V : Ω → E := fun ω ↦ ∑ m : Fin M, μv m ω
  have hU0_sm := hsmooth.continuous_grad.comp_stronglyMeasurable S.x₀_stronglyMeasurable
  have hU0_L2 := memLp_grad_of_hasLipschitzGrad hsmooth S.x₀_stronglyMeasurable S.x₀_memLp
  have hD_L2 : MemLp D 2 P := memLp_sum_fun _ fun m _ ↦ hδ_L2 m
  have hV_L2 : MemLp V 2 P := memLp_sum_fun _ fun m _ ↦ hμv_L2 m
  have hD_sq_int : Integrable (fun ω ↦ ‖D ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hD_L2.aestronglyMeasurable).mp hD_L2
  have hV_sq_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hV_L2.aestronglyMeasurable).mp hV_L2
  have hU0D_zero : ∫ ω, ⟪U0 ω, D ω⟫ ∂P = 0 := by
    have hterm : ∀ m : Fin M,
        Integrable (fun ω ↦ ⟪δ m ω, U0 ω⟫) P ∧ ∫ ω, ⟪δ m ω, U0 ω⟫ ∂P = 0 := fun m ↦ by
      have hind3 : IndepFun (fun ω ↦ (U0 ω, S.x₀ ω, S.worker ω)) (S.ξ 0 m) P := by
        simpa [U0, Function.comp_def] using (hind0 m).comp
          ((hsmooth.continuous_grad.measurable.comp measurable_fst).prodMk
            (measurable_fst.prodMk measurable_snd)) measurable_id
      obtain ⟨h1, h2, hz, _⟩ := S.integral_inner_gradSample_sub_eq_zero hind3 hU0_sm hU0_L2
        S.x₀_stronglyMeasurable S.x₀_memLp (hγ1_m m) S.stepBound_nonneg
        (fun w ↦ by rw [abs_of_nonneg (hγ1_nn m w)]; exact hγ1_le m w)
      have heq : (fun ω ↦ ⟪δ m ω, U0 ω⟫) = fun ω ↦ γ1 m (S.worker ω) *
          ⟪S.gradSample m (S.x₀ ω, S.ξ 0 m ω) - S.gradFm m (S.x₀ ω), U0 ω⟫ := by
        ext ω; simp [δ, real_inner_smul_left]
      rw [heq]; refine ⟨?_, hz⟩
      refine (h1.sub h2).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [inner_sub_left, mul_sub]
    have hexp : (fun ω ↦ ⟪U0 ω, D ω⟫) = fun ω ↦ ∑ m : Fin M, ⟪δ m ω, U0 ω⟫ := by
      ext ω; dsimp [D]; rw [inner_sum]
      exact Finset.sum_congr rfl fun m _ ↦ real_inner_comm _ _
    rw [hexp, integral_finset_sum_eq _ fun m _ ↦ (hterm m).1]
    exact Finset.sum_eq_zero fun m _ ↦ (hterm m).2
  have hDV_zero : ∫ ω, ⟪D ω, V ω⟫ ∂P = 0 := by
    have hterm : ∀ m₁ m₂ : Fin M,
        Integrable (fun ω ↦ ⟪δ m₁ ω, μv m₂ ω⟫) P ∧ ∫ ω, ⟪δ m₁ ω, μv m₂ ω⟫ ∂P = 0 := by
      intro m₁ m₂
      have hind3 : IndepFun (fun ω ↦ (S.gradFm m₂ (S.x₀ ω), S.x₀ ω, S.worker ω)) (S.ξ 0 m₁) P := by
        simpa [Function.comp_def] using (hind0 m₁).comp
          (((S.gradFm_measurable m₂).comp measurable_fst).prodMk
            (measurable_fst.prodMk measurable_snd)) measurable_id
      let c12 : (ℕ → Fin M) → ℝ := fun w ↦ γ1 m₁ w * γ1 m₂ w
      have hfm2_L2 : MemLp (fun ω ↦ S.gradFm m₂ (S.x₀ ω)) 2 P := by
        simpa [S.x_zero_eq] using S.gradFm_x_memLp m₂ 0
      obtain ⟨h1, h2, hz, _⟩ := S.integral_inner_gradSample_sub_eq_zero hind3
        ((S.gradFm_stronglyMeasurable m₂).comp_measurable S.x₀_measurable) hfm2_L2
        S.x₀_stronglyMeasurable S.x₀_memLp ((hγ1_m m₁).mul (hγ1_m m₂)) (sq_nonneg _) fun w ↦ by
          dsimp [c12]; rw [abs_of_nonneg (mul_nonneg (hγ1_nn m₁ w) (hγ1_nn m₂ w)), sq]
          exact mul_le_mul (hγ1_le m₁ w) (hγ1_le m₂ w) (hγ1_nn m₂ w) S.stepBound_nonneg
      have heq : (fun ω ↦ ⟪δ m₁ ω, μv m₂ ω⟫) = fun ω ↦ c12 (S.worker ω) *
          ⟪S.gradSample m₁ (S.x₀ ω, S.ξ 0 m₁ ω) - S.gradFm m₁ (S.x₀ ω),
            S.gradFm m₂ (S.x₀ ω)⟫ := by
        ext ω; simp only [δ, μv, c12, real_inner_smul_left, real_inner_smul_right]; ring
      rw [heq]; refine ⟨?_, hz⟩
      refine (h1.sub h2).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.sub_apply, Pi.mul_apply, c12]
      rw [inner_sub_left, mul_sub]
    have hexp : (fun ω ↦ ⟪D ω, V ω⟫) =
        fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M, ⟪δ m₁ ω, μv m₂ ω⟫ := by
      ext ω; dsimp [D, V]; rw [sum_inner]; simp_rw [inner_sum]
    rw [hexp, integral_finset_sum_eq _ fun m₁ _ ↦
      integrable_finset_sum_fun _ fun m₂ _ ↦ (hterm m₁ m₂).1]
    refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
    rw [integral_finset_sum_eq _ fun m₂ _ ↦ (hterm m₁ m₂).1]
    exact Finset.sum_eq_zero fun m₂ _ ↦ (hterm m₁ m₂).2
  have hneg_U0V_int : Integrable (fun ω ↦ -⟪U0 ω, V ω⟫) P :=
    (MemLp.integrable_inner (𝕜 := ℝ) hU0_L2 hV_L2).neg
  have hneg_U0D_int : Integrable (fun ω ↦ -⟪U0 ω, D ω⟫) P :=
    (MemLp.integrable_inner (𝕜 := ℝ) hU0_L2 hD_L2).neg
  have hDV_int : Integrable (fun ω ↦ ⟪D ω, V ω⟫) P :=
    MemLp.integrable_inner (𝕜 := ℝ) hD_L2 hV_L2
  have hσ_sum_int : Integrable (fun ω ↦ ∑ m : Fin M, (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2) P :=
    integrable_finset_sum_fun _ fun m _ ↦ hσ_term_int m
  have hV_term_int : Integrable (fun ω ↦ -⟪U0 ω, V ω⟫ + (L / 2) * ‖V ω‖ ^ 2) P :=
    hneg_U0V_int.add (hV_sq_int.const_mul (L / 2))
  have hA_int : Integrable (fun ω ↦
      (-⟪U0 ω, V ω⟫ + (L / 2) * ‖V ω‖ ^ 2) + (L / 2) * ‖D ω‖ ^ 2) P :=
    hV_term_int.add (hD_sq_int.const_mul (L / 2))
  have hB_int : Integrable (fun ω ↦ -⟪U0 ω, D ω⟫ + L * ⟪D ω, V ω⟫) P :=
    hneg_U0D_int.add (hDV_int.const_mul L)
  have hAB_int : Integrable (fun ω ↦
      ((-⟪U0 ω, V ω⟫ + (L / 2) * ‖V ω‖ ^ 2) + (L / 2) * ‖D ω‖ ^ 2) +
        (-⟪U0 ω, D ω⟫ + L * ⟪D ω, V ω⟫)) P := hA_int.add hB_int
  have hrhs_int : Integrable (fun ω ↦
      (-⟪U0 ω, V ω⟫ + (L / 2) * ‖V ω‖ ^ 2) +
        (L / 2) * ∑ m : Fin M, (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2) P :=
    hV_term_int.add (hσ_sum_int.const_mul (L / 2))
  refine ⟨hFx0_int, hFxHat1_int, hrhs_int, ?_⟩
  have hpt : ∀ ω, F (S.xHat K 1 ω) - F xStar ≤
      (F (S.x₀ ω) - F xStar) +
        (((-⟪U0 ω, V ω⟫ + (L / 2) * ‖V ω‖ ^ 2) + (L / 2) * ‖D ω‖ ^ 2) +
          (-⟪U0 ω, D ω⟫ + L * ⟪D ω, V ω⟫)) := fun ω ↦ by
    have hstep : S.xHat K 1 ω - S.x₀ ω = -(D ω + V ω) := by
      have h1 := congrFun hxHat1_eq ω; dsimp only [D, V] at *; rw [h1]; abel
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (S.x₀ ω) (S.xHat K 1 ω)
    rw [hstep, inner_neg_right, inner_add_right, norm_neg, norm_add_sq_real] at hdesc
    dsimp only [U0]; linarith
  have hB_zero : ∫ ω, (-⟪U0 ω, D ω⟫ + L * ⟪D ω, V ω⟫) ∂P = 0 := by
    rw [integral_add hneg_U0D_int (hDV_int.const_mul L), integral_neg, integral_const_mul,
      hU0D_zero, hDV_zero]; ring
  calc ∫ ω, (F (S.xHat K 1 ω) - F xStar) ∂P
      ≤ ∫ ω, ((F (S.x₀ ω) - F xStar) +
          (((-⟪U0 ω, V ω⟫ + (L / 2) * ‖V ω‖ ^ 2) + (L / 2) * ‖D ω‖ ^ 2) +
            (-⟪U0 ω, D ω⟫ + L * ⟪D ω, V ω⟫))) ∂P :=
        integral_mono hFxHat1_int (hFx0_int.add hAB_int) hpt
    _ = ∫ ω, (F (S.x₀ ω) - F xStar) ∂P +
          ((∫ ω, (-⟪U0 ω, V ω⟫ + (L / 2) * ‖V ω‖ ^ 2) ∂P + (L / 2) * ∫ ω, ‖D ω‖ ^ 2 ∂P) +
            ∫ ω, (-⟪U0 ω, D ω⟫ + L * ⟪D ω, V ω⟫) ∂P) := by
        rw [integral_add hFx0_int hAB_int, integral_add hA_int hB_int,
          integral_add hV_term_int (hD_sq_int.const_mul (L / 2)), integral_const_mul]
    _ ≤ ∫ ω, (F (S.x₀ ω) - F xStar) ∂P +
          (∫ ω, (-⟪U0 ω, V ω⟫ + (L / 2) * ‖V ω‖ ^ 2) ∂P +
            (L / 2) * ∫ ω, ∑ m : Fin M, (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2 ∂P) := by
        rw [hB_zero, add_zero]
        linarith [mul_le_mul_of_nonneg_left hD_sq_le (div_nonneg hsmooth.nonneg zero_le_two)]
    _ = ∫ ω, (F (S.x₀ ω) - F xStar) ∂P +
          ∫ ω, ((-⟪U0 ω, V ω⟫ + (L / 2) * ‖V ω‖ ^ 2) +
            (L / 2) * ∑ m : Fin M, (γ1 m (S.worker ω)) ^ 2 * S.σ ^ 2) ∂P := by
        rw [integral_add hV_term_int (hσ_sum_int.const_mul (L / 2)), integral_const_mul]

end HeteroAsyncSGDModel

/-! ### 2. Categorical random output `x̃_K` (`\eqref{eq:def-random-non-convex-output}`) -/

/-- Conditional expectation `(∑_{k=1}^K γ̂_k)⁻¹ * ∑_{k=1}^K γ̂_k * ‖∇F(x_k)‖^2` of `‖∇F(x̃_K)‖^2`
when `x̃_K` is drawn from `{x_1, ..., x_K}` with probabilities proportional to `γ̂_k`
(`\eqref{eq:def-random-non-convex-output}`, `\eqref{eq:def-random-heterogeneous-output}`). -/
noncomputable def weightedGradSq {E : Type*} [SeminormedAddCommGroup E]
    (gradF : E → E) (γHat : ℕ → ℝ) (x : ℕ → E) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 K, γHat k)⁻¹ * ∑ k ∈ Finset.Icc 1 K, γHat k * ‖gradF (x k)‖ ^ 2

/-- Defining formula for `weightedGradSq`. -/
theorem weightedGradSq_def {E : Type*} [SeminormedAddCommGroup E]
    (gradF : E → E) (γHat : ℕ → ℝ) (x : ℕ → E) (K : ℕ) :
    weightedGradSq gradF γHat x K =
      (∑ k ∈ Finset.Icc 1 K, γHat k)⁻¹ * ∑ k ∈ Finset.Icc 1 K, γHat k * ‖gradF (x k)‖ ^ 2 := by
  unfold weightedGradSq; rfl

/-- Categorical index selector mapping a uniform draw `u ∈ [0, 1)` to `k ∈ {1, ..., K}` with
interval width `γ̂_k / ∑_{j=1}^K γ̂_j`. -/
noncomputable def randomWeightedIndex (γHat : ℕ → ℝ) (K : ℕ) (u : ℝ) : ℕ := by
  classical
  exact if h : ((Finset.Icc 1 K).filter
      (fun k ↦ u * (∑ j ∈ Finset.Icc 1 K, γHat j) < ∑ j ∈ Finset.Icc 1 k, γHat j)).Nonempty
    then ((Finset.Icc 1 K).filter
      (fun k ↦ u * (∑ j ∈ Finset.Icc 1 K, γHat j) < ∑ j ∈ Finset.Icc 1 k, γHat j)).min' h
    else K

/-- Explicit categorical random output `x̃_K = x_{randomWeightedIndex γHat K u}` choosing `x_k`
with conditional probability `γ̂_k / ∑_{j=1}^K γ̂_j` when `u ~ Uniform([0, 1])`. -/
noncomputable def randomWeightedOutput {E : Type*} (γHat : ℕ → ℝ) (x : ℕ → E)
    (K : ℕ) (u : ℝ) : E :=
  x (randomWeightedIndex γHat K u)

/-- Defining formula for `randomWeightedOutput`. -/
theorem randomWeightedOutput_def {E : Type*} (γHat : ℕ → ℝ) (x : ℕ → E) (K : ℕ) (u : ℝ) :
    randomWeightedOutput γHat x K u = x (randomWeightedIndex γHat K u) := by
  unfold randomWeightedOutput; rfl

private lemma randomWeightedIndex_mem_Icc_of_pos {γHat : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K) (u : ℝ) :
    randomWeightedIndex γHat K u ∈ Finset.Icc 1 K := by
  classical
  unfold randomWeightedIndex; split_ifs with h
  · exact Finset.filter_subset _ _ (Finset.min'_mem _ h)
  · exact Finset.mem_Icc.mpr ⟨hK, le_rfl⟩

private lemma randomWeightedIndex_eq_iff_mem_Ico {γHat : ℕ → ℝ} {K k : ℕ}
    (hk : k ∈ Finset.Icc 1 K) (hnn : ∀ j ∈ Finset.Icc 1 K, 0 ≤ γHat j)
    (hpos : 0 < ∑ j ∈ Finset.Icc 1 K, γHat j) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    randomWeightedIndex γHat K u = k ↔
      u ∈ Set.Ico
        ((∑ j ∈ Finset.Icc 1 (k - 1), γHat j) / (∑ j ∈ Finset.Icc 1 K, γHat j))
        ((∑ j ∈ Finset.Icc 1 k, γHat j) / (∑ j ∈ Finset.Icc 1 K, γHat j)) := by
  classical
  set S_tot := ∑ j ∈ Finset.Icc 1 K, γHat j
  set C : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc 1 n, γHat j
  have hC_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ K → C a ≤ C b := fun hab hbK ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab) fun j hj _ ↦
      hnn j (Finset.Icc_subset_Icc_right hbK hj)
  have hK1 : 1 ≤ K := (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2
  have huS : u * S_tot < C K := by simpa [C, S_tot] using mul_lt_mul_of_pos_right hu.2 hpos
  set F_u := (Finset.Icc 1 K).filter (fun n ↦ u * S_tot < C n)
  have hne : F_u.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩, huS⟩⟩
  have hidx : randomWeightedIndex γHat K u = F_u.min' hne := by
    unfold randomWeightedIndex; simp [F_u, S_tot, C, hne]
  rw [hidx, Set.mem_Ico, div_le_iff₀ hpos, lt_div_iff₀ hpos]
  constructor
  · rintro rfl
    obtain ⟨hmem_Icc, hlt_C⟩ := Finset.mem_filter.mp (Finset.min'_mem F_u hne)
    refine ⟨?_, hlt_C⟩
    rcases Nat.eq_or_lt_of_le (Finset.mem_Icc.mp hmem_Icc).1 with hm1 | hgt1
    · rw [← hm1, show Finset.Icc 1 (1 - 1) = ∅ by rfl, Finset.sum_empty]
      exact mul_nonneg hu.1 hpos.le
    · have hm_sub_mem : F_u.min' hne - 1 ∈ Finset.Icc 1 K := by
        have := (Finset.mem_Icc.mp hmem_Icc).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact not_lt.mp fun hlt ↦ by
        have := Finset.min'_le F_u (F_u.min' hne - 1) (Finset.mem_filter.mpr ⟨hm_sub_mem, hlt⟩)
        omega
  · rintro ⟨hlow, hhigh⟩
    have hk_mem : k ∈ F_u := Finset.mem_filter.mpr ⟨hk, hhigh⟩
    apply le_antisymm (Finset.min'_le F_u k hk_mem)
    by_contra hlt_k
    have hm_lt : F_u.min' hne < k := not_le.mp hlt_k
    obtain ⟨_, hm_gt⟩ := Finset.mem_filter.mp (Finset.min'_mem F_u hne)
    have hk_le : k - 1 ≤ K := by have := (Finset.mem_Icc.mp hk).2; omega
    linarith [hC_mono (by omega : F_u.min' hne ≤ k - 1) hk_le]

private lemma isProbabilityMeasure_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

private lemma slice_integral_randomWeightedOutput_grad_sq {E : Type*} [SeminormedAddCommGroup E]
    (gradF : E → E) {γHat : ℕ → ℝ} (x : ℕ → E) {K : ℕ}
    (hK : 1 ≤ K) (hnn : ∀ k ∈ Finset.Icc 1 K, 0 ≤ γHat k)
    (hpos : 0 < ∑ k ∈ Finset.Icc 1 K, γHat k) :
    ∫ u, ‖gradF (randomWeightedOutput γHat x K u)‖ ^ 2
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
      weightedGradSq gradF γHat x K := by
  set μ01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ01 := isProbabilityMeasure_restrict_Icc_zero_one
  set S_tot := ∑ j ∈ Finset.Icc 1 K, γHat j
  set C : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc 1 n, γHat j
  set Ik : ℕ → Set ℝ := fun k ↦ Set.Ico (C (k - 1) / S_tot) (C k / S_tot)
  have hC_step : ∀ k ∈ Finset.Icc 1 K, C k - C (k - 1) = γHat k := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hins : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    dsimp [C]; rw [hins, Finset.sum_insert hnot]; ring
  have hIk_sub : ∀ k ∈ Finset.Icc 1 K, Ik k ⊆ Set.Icc (0 : ℝ) 1 := fun k hk u hu ↦ by
    rw [Set.mem_Ico] at hu
    have h0_le : 0 ≤ C (k - 1) := Finset.sum_nonneg fun j hj ↦ hnn j
      (Finset.Icc_subset_Icc_right ((Nat.sub_le k 1).trans (Finset.mem_Icc.mp hk).2) hj)
    have hCk_le : C k ≤ S_tot := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hk).2) fun j hj _ ↦ hnn j hj
    exact ⟨(div_nonneg h0_le hpos.le).trans hu.1, hu.2.le.trans ((div_le_one hpos).mpr hCk_le)⟩
  have hae_Ico : ∀ᵐ u ∂μ01, u ∈ Set.Ico (0 : ℝ) 1 := by
    have h1_null : μ01 {(1 : ℝ)} = 0 := by
      rw [Measure.restrict_apply (MeasurableSet.singleton 1)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    have hae_ne1 : ∀ᵐ u ∂μ01, u ≠ (1 : ℝ) := by
      rw [ae_iff, show {a : ℝ | ¬ a ≠ (1 : ℝ)} = {(1 : ℝ)} by ext a; simp]; exact h1_null
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne1] with u hu hne1
    exact ⟨hu.1, lt_of_le_of_ne hu.2 hne1⟩
  have hae_eq : (fun u ↦ ‖gradF (randomWeightedOutput γHat x K u)‖ ^ 2) =ᵐ[μ01]
      fun u ↦ ∑ k ∈ Finset.Icc 1 K, (Ik k).indicator (fun _ ↦ ‖gradF (x k)‖ ^ 2) u := by
    filter_upwards [hae_Ico] with u hu
    let k0 := randomWeightedIndex γHat K u
    have hk0_mem : k0 ∈ Finset.Icc 1 K := randomWeightedIndex_mem_Icc_of_pos hK u
    rw [Finset.sum_eq_single k0]
    · rw [Set.indicator_of_mem ((randomWeightedIndex_eq_iff_mem_Ico hk0_mem hnn hpos hu).mp rfl),
        randomWeightedOutput_def]
    · intro k hk hne_k
      exact Set.indicator_of_notMem
        (fun hmem ↦ hne_k.symm ((randomWeightedIndex_eq_iff_mem_Ico hk hnn hpos hu).mpr hmem)) _
    · intro hnot; exact absurd hk0_mem hnot
  rw [integral_congr_ae hae_eq,
    integral_finset_sum_eq _ fun k _ ↦ (integrable_const _).indicator measurableSet_Ico,
    weightedGradSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
  have hreal_Ik : μ01.real (Ik k) = (S_tot)⁻¹ * γHat k := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_self_of_subset_left (hIk_sub k hk), Real.volume_Ico,
      show C k / S_tot - C (k - 1) / S_tot = (S_tot)⁻¹ * γHat k by
        rw [← sub_div, hC_step k hk, div_eq_inv_mul],
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hpos.le) (hnn k hk))]
  rw [hreal_Ik, mul_assoc]

private lemma randomWeightedIndex_eq_lt_iff {γHat : ℕ → ℝ} {K n : ℕ}
    (hn : n ∈ Finset.Icc 1 K) (hnK : n < K) (u : ℝ) :
    randomWeightedIndex γHat K u = n ↔
      u * (∑ j ∈ Finset.Icc 1 K, γHat j) < ∑ j ∈ Finset.Icc 1 n, γHat j ∧
        ∀ j ∈ Finset.Ico 1 n,
          ¬ u * (∑ j' ∈ Finset.Icc 1 K, γHat j') < ∑ j' ∈ Finset.Icc 1 j, γHat j' := by
  classical
  set F := (Finset.Icc 1 K).filter
    (fun k ↦ u * (∑ j ∈ Finset.Icc 1 K, γHat j) < ∑ j ∈ Finset.Icc 1 k, γHat j)
  constructor
  · intro heq
    have hne : F.Nonempty := by
      by_contra hemp
      have : randomWeightedIndex γHat K u = K := by unfold randomWeightedIndex; simp [F, hemp]
      omega
    have hmin : F.min' hne = n := by
      have : randomWeightedIndex γHat K u = F.min' hne := by
        unfold randomWeightedIndex; simp [F, hne]
      exact this.symm.trans heq
    have hm := Finset.mem_filter.mp (Finset.min'_mem F hne)
    rw [hmin] at hm
    refine ⟨hm.2, fun j hj hlt ↦ ?_⟩
    have hjlt : j < n := (Finset.mem_Ico.mp hj).2
    have hj_F : j ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, by omega⟩, hlt⟩
    have hle := Finset.min'_le F j hj_F
    omega
  · rintro ⟨hlt_n, hnot_prev⟩
    have hn_F : n ∈ F := Finset.mem_filter.mpr ⟨hn, hlt_n⟩
    have hne : F.Nonempty := ⟨n, hn_F⟩
    have hidx : randomWeightedIndex γHat K u = F.min' hne := by
      unfold randomWeightedIndex; simp [F, hne]
    rw [hidx]
    apply le_antisymm (Finset.min'_le F n hn_F)
    by_contra hlt_m
    obtain ⟨hm_Icc, hm_lt⟩ := Finset.mem_filter.mp (Finset.min'_mem F hne)
    exact hnot_prev (F.min' hne)
      (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hm_Icc).1, not_le.mp hlt_m⟩) hm_lt

private lemma randomWeightedIndex_eq_top_iff {γHat : ℕ → ℝ} {K : ℕ} (u : ℝ) :
    randomWeightedIndex γHat K u = K ↔
      ∀ j ∈ Finset.Ico 1 K,
        ¬ u * (∑ j' ∈ Finset.Icc 1 K, γHat j') < ∑ j' ∈ Finset.Icc 1 j, γHat j' := by
  classical
  set F := (Finset.Icc 1 K).filter
    (fun k ↦ u * (∑ j ∈ Finset.Icc 1 K, γHat j) < ∑ j ∈ Finset.Icc 1 k, γHat j)
  constructor
  · intro heq j hj hlt
    have hj_F : j ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le⟩, hlt⟩
    have hne : F.Nonempty := ⟨j, hj_F⟩
    have hidx : randomWeightedIndex γHat K u = F.min' hne := by
      unfold randomWeightedIndex; simp [F, hne]
    have hle := Finset.min'_le F j hj_F
    have hjlt := (Finset.mem_Ico.mp hj).2; omega
  · intro hnone
    by_cases hne : F.Nonempty
    · have hidx : randomWeightedIndex γHat K u = F.min' hne := by
        unfold randomWeightedIndex; simp [F, hne]
      rw [hidx]
      obtain ⟨hm_Icc, hm_lt⟩ := Finset.mem_filter.mp (Finset.min'_mem F hne)
      rcases lt_or_eq_of_le (Finset.mem_Icc.mp hm_Icc).2 with hlt | heq
      · exact absurd hm_lt (hnone _ (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hm_Icc).1, hlt⟩))
      · exact heq
    · unfold randomWeightedIndex; simp [F, hne]

private lemma measurableSet_randomWeightedIndex_eq {Ω : Type*} [MeasurableSpace Ω]
    {γHat : Ω → ℕ → ℝ} (hγ : ∀ k, Measurable (fun ω ↦ γHat ω k))
    {K n : ℕ} (hn : n ∈ Finset.Icc 1 K) :
    MeasurableSet {p : Ω × ℝ | randomWeightedIndex (γHat p.1) K p.2 = n} := by
  classical
  have hlt_set : ∀ k, MeasurableSet
      {p : Ω × ℝ | p.2 * (∑ j ∈ Finset.Icc 1 K, γHat p.1 j) < ∑ j ∈ Finset.Icc 1 k, γHat p.1 j} :=
    fun k ↦ measurableSet_lt
      (measurable_snd.mul (Finset.measurable_sum _ fun j _ ↦ (hγ j).comp measurable_fst))
      (Finset.measurable_sum _ fun j _ ↦ (hγ j).comp measurable_fst)
  rcases lt_or_eq_of_le (Finset.mem_Icc.mp hn).2 with hnK | hnK
  · have hset : {p : Ω × ℝ | randomWeightedIndex (γHat p.1) K p.2 = n} =
        {p : Ω × ℝ | p.2 * (∑ j ∈ Finset.Icc 1 K, γHat p.1 j) <
          ∑ j ∈ Finset.Icc 1 n, γHat p.1 j} ∩
        ⋂ j ∈ Finset.Ico 1 n,
          {p : Ω × ℝ | p.2 * (∑ j' ∈ Finset.Icc 1 K, γHat p.1 j') <
            ∑ j' ∈ Finset.Icc 1 j, γHat p.1 j'}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      exact randomWeightedIndex_eq_lt_iff hn hnK p.2
    rw [hset]
    exact (hlt_set n).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hlt_set j).compl)
  · have hset : {p : Ω × ℝ | randomWeightedIndex (γHat p.1) K p.2 = n} =
        ⋂ j ∈ Finset.Ico 1 K,
          {p : Ω × ℝ | p.2 * (∑ j' ∈ Finset.Icc 1 K, γHat p.1 j') <
            ∑ j' ∈ Finset.Icc 1 j, γHat p.1 j'}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      rw [← hnK]
      exact randomWeightedIndex_eq_top_iff p.2
    rw [hset]
    exact Finset.measurableSet_biInter _ fun j _ ↦ (hlt_set j).compl

namespace HeteroAsyncSGDModel

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]

private lemma integrable_randomWeightedOutput_grad_sq (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {L : ℝ} {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {K : ℕ} (hK : 1 ≤ K) :
    Integrable (fun p : Ω × ℝ ↦
      ‖gradF (randomWeightedOutput (S.γHat K p.1) (fun k ↦ S.x k p.1) K p.2)‖ ^ 2)
        (P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  classical
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Icc_zero_one
  have hidx_eq_m : ∀ n ∈ Finset.Icc 1 K,
      MeasurableSet {p : Ω × ℝ | randomWeightedIndex (S.γHat K p.1) K p.2 = n} := fun n hn ↦
    measurableSet_randomWeightedIndex_eq (S.γHat_measurable K) hn
  have hgrad_sq_m : ∀ k, Measurable (fun ω ↦ ‖gradF (S.x k ω)‖ ^ 2) := fun k ↦
    (continuous_pow 2).measurable.comp
      (hsmooth.continuous_grad.comp_stronglyMeasurable (S.x_stronglyMeasurable k)).norm.measurable
  have hG_eq : ∀ p : Ω × ℝ,
      ‖gradF (randomWeightedOutput (S.γHat K p.1) (fun k ↦ S.x k p.1) K p.2)‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 K,
        if randomWeightedIndex (S.γHat K p.1) K p.2 = k then ‖gradF (S.x k p.1)‖ ^ 2 else 0 :=
    fun p ↦ by
      have hmem := randomWeightedIndex_mem_Icc_of_pos (γHat := S.γHat K p.1) hK p.2
      rw [Finset.sum_eq_single (randomWeightedIndex (S.γHat K p.1) K p.2)]
      · simp [randomWeightedOutput_def]
      · intro k _ hne; simp [hne.symm]
      · intro hnot; exact absurd hmem hnot
  have hG_m : Measurable (fun p : Ω × ℝ ↦
      ‖gradF (randomWeightedOutput (S.γHat K p.1) (fun k ↦ S.x k p.1) K p.2)‖ ^ 2) := by
    rw [funext hG_eq]
    exact Finset.measurable_sum _ fun k hk ↦
      Measurable.ite (hidx_eq_m k hk) ((hgrad_sq_m k).comp measurable_fst) measurable_const
  have hgrad_sq_int : ∀ k ∈ Finset.Icc 1 K, Integrable (fun ω ↦ ‖gradF (S.x k ω)‖ ^ 2) P :=
    fun k _ ↦ by
      have hL2 := memLp_grad_of_hasLipschitzGrad hsmooth (S.x_stronglyMeasurable k) (S.x_memLp k)
      exact (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  refine ((integrable_finset_sum_fun _ hgrad_sq_int).comp_fst
      (volume.restrict (Set.Icc (0 : ℝ) 1))).mono'
    hG_m.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), hG_eq p]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- Tower identity connecting the explicit categorical random output `randomWeightedOutput` on
`P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))` to `weightedGradSq`. -/
theorem integral_randomWeightedOutput_grad_sq_eq (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {L : ℝ} {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {K : ℕ} (hK : 1 ≤ K) (hpos : ∀ ω, 0 < ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k) :
    Integrable (fun p : Ω × ℝ ↦
      ‖gradF (randomWeightedOutput (S.γHat K p.1) (fun k ↦ S.x k p.1) K p.2)‖ ^ 2)
        (P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
    Integrable (fun ω ↦ weightedGradSq gradF (S.γHat K ω) (fun k ↦ S.x k ω) K) P ∧
    ∫ p, ‖gradF (randomWeightedOutput (S.γHat K p.1) (fun k ↦ S.x k p.1) K p.2)‖ ^ 2
        ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) =
      ∫ ω, weightedGradSq gradF (S.γHat K ω) (fun k ↦ S.x k ω) K ∂P := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Icc_zero_one
  have hG_int := S.integrable_randomWeightedOutput_grad_sq hsmooth hK
  have hslice : ∀ ω, ∫ u,
      ‖gradF (randomWeightedOutput (S.γHat K ω) (fun k ↦ S.x k ω) K u)‖ ^ 2
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
      weightedGradSq gradF (S.γHat K ω) (fun k ↦ S.x k ω) K := fun ω ↦
    slice_integral_randomWeightedOutput_grad_sq gradF (fun k ↦ S.x k ω) hK
      (fun k _ ↦ S.γHat_nonneg K ω k) (hpos ω)
  have hw_int : Integrable (fun ω ↦ weightedGradSq gradF (S.γHat K ω) (fun k ↦ S.x k ω) K) P := by
    rw [show (fun ω ↦ weightedGradSq gradF (S.γHat K ω) (fun k ↦ S.x k ω) K) =
        fun ω ↦ ∫ u, ‖gradF (randomWeightedOutput (S.γHat K ω) (fun k ↦ S.x k ω) K u)‖ ^ 2
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) from funext fun ω ↦ (hslice ω).symm]
    exact hG_int.integral_prod_left
  refine ⟨hG_int, hw_int, ?_⟩
  rw [integral_prod _ hG_int]; simp_rw [hslice]

end HeteroAsyncSGDModel

/-! ### 3. Shared delay-window and stepsize trade-off helpers -/

/-- Whenever `γ n ≥ 0` everywhere and `γ n ≥ γmin ≥ 0` on every step with `truncDelay w K n ≤
3 * M`, the future stepsizes satisfy `∑_{k=1}^K hatStepSize w K γ k ≥ (2 * K / 3) * γmin`. -/
theorem sum_hatStepSize_ge_of_small_delay_ge
    {M : ℕ} [NeZero M] (w : ℕ → Fin M) {K : ℕ} (hK : 1 ≤ K) {γ : ℕ → ℝ} {γmin : ℝ}
    (hγmin_nn : 0 ≤ γmin) (hγ_nn : ∀ n, 0 ≤ γ n)
    (hsmall : ∀ n, truncDelay w K n ≤ 3 * M → γmin ≤ γ n) :
    (2 * (K : ℝ) / 3) * γmin ≤ ∑ k ∈ Finset.Icc 1 K, hatStepSize w K γ k :=
  sum_hatStepSize_ge_two_thirds_of_small_delay w hK hγ_nn hγmin_nn hsmall

/-- Delay-window cancellation at the initialization step `k = 1`: if `γ n ≥ 0` and
`γ n ≤ 1 / (c * L * truncDelay w K n)`, then
`γ (nextIter w K 1 m)^2 * min(nextIter w K 1 m - 1, K) ≤ γ (nextIter w K 1 m) / (c * L)`. -/
theorem stepSize_sq_mul_init_window_le
    {M : ℕ} [NeZero M] (w : ℕ → Fin M) {K : ℕ} (hK : 1 ≤ K) {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    {γ : ℕ → ℝ} (hγ_nn : ∀ n, 0 ≤ γ n) (hγ_le : ∀ n, γ n ≤ 1 / (c * L * (truncDelay w K n : ℝ)))
    (m : Fin M) :
    (γ (nextIter w K 1 m)) ^ 2 *
        (∑ _j ∈ Finset.Icc 1 (min (nextIter w K 1 m - 1) K), (1 : ℝ)) ≤
      (1 / (c * L)) * γ (nextIter w K 1 m) := by
  set n := nextIter w K 1 m
  set card1 := ((Finset.Icc 1 (min (n - 1) K)).card : ℝ)
  have hsum_eq : ∑ _j ∈ Finset.Icc 1 (min (n - 1) K), (1 : ℝ) = card1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq]
  have hcard_le : card1 ≤ (truncDelay w K n : ℝ) := by
    dsimp [card1]; rw [Nat.card_Icc, truncDelay_nextIter_one w hK m]
    exact_mod_cast (show min (n - 1) K + 1 - 1 ≤ min n K by omega)
  have htau_pos : (0 : ℝ) < (truncDelay w K n : ℝ) := Nat.cast_pos.mpr (truncDelay_pos w K n)
  have hprod : γ n * (truncDelay w K n : ℝ) ≤ 1 / (c * L) := by
    have h1 := mul_le_mul_of_nonneg_right (hγ_le n) htau_pos.le
    have h2 : 1 / (c * L * (truncDelay w K n : ℝ)) * (truncDelay w K n : ℝ) = 1 / (c * L) := by
      field_simp [hc.ne', hL.ne', htau_pos.ne']
    linarith
  calc (γ n) ^ 2 * card1
      ≤ γ n * (γ n * (truncDelay w K n : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hcard_le (sq_nonneg (γ n))]
    _ ≤ γ n * (1 / (c * L)) := mul_le_mul_of_nonneg_left hprod (hγ_nn n)
    _ = (1 / (c * L)) * γ n := by ring

/-- Delay-window cancellation at an intermediate step `1 ≤ k < K`: if `γ n ≥ 0` and
`γ n ≤ 1 / (c * L * truncDelay w K n)`, then
`γ̂_k^2 * (min(nextIter w K (k + 1) (w k) - 1, K) - k) ≤ γ̂_k / (c * L)`. -/
theorem hatStepSize_sq_mul_window_le
    {M : ℕ} [NeZero M] (w : ℕ → Fin M) {K k : ℕ} (hk1 : 1 ≤ k) (hklt : k < K)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) {γ : ℕ → ℝ} (hγ_nn : ∀ n, 0 ≤ γ n)
    (hγ_le : ∀ n, γ n ≤ 1 / (c * L * (truncDelay w K n : ℝ))) :
    (hatStepSize w K γ k) ^ 2 *
        (∑ _j ∈ Finset.Icc (k + 1) (min (nextIter w K (k + 1) (w k) - 1) K), (1 : ℝ)) ≤
      (1 / (c * L)) * hatStepSize w K γ k := by
  set n := nextIter w K (k + 1) (w k)
  set cardk := ((Finset.Icc (k + 1) (min (n - 1) K)).card : ℝ)
  have hsum_eq : ∑ _j ∈ Finset.Icc (k + 1) (min (n - 1) K), (1 : ℝ) = cardk := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hatStepSize_def, hsum_eq]
  have hcard_le : cardk ≤ (truncDelay w K n : ℝ) := by
    dsimp [cardk]; rw [Nat.card_Icc, truncDelay_nextIter_succ w hk1 hklt.le]
    exact_mod_cast (show min (n - 1) K + 1 - (k + 1) ≤ max 1 (min n K - k) by omega)
  have htau_pos : (0 : ℝ) < (truncDelay w K n : ℝ) := Nat.cast_pos.mpr (truncDelay_pos w K n)
  have hprod : γ n * (truncDelay w K n : ℝ) ≤ 1 / (c * L) := by
    have h1 := mul_le_mul_of_nonneg_right (hγ_le n) htau_pos.le
    have h2 : 1 / (c * L * (truncDelay w K n : ℝ)) * (truncDelay w K n : ℝ) = 1 / (c * L) := by
      field_simp [hc.ne', hL.ne', htau_pos.ne']
    linarith
  calc (γ n) ^ 2 * cardk
      ≤ γ n * (γ n * (truncDelay w K n : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hcard_le (sq_nonneg (γ n))]
    _ ≤ γ n * (1 / (c * L)) := mul_le_mul_of_nonneg_left hprod (hγ_nn n)
    _ = (1 / (c * L)) * γ n := by ring

/-- Algebraic trade-off for `γ_max = min (1 / (c * M * L)) √(Δ / (K * L * σ^2))`:
`Δ / (K * γ_max) ≤ c * (M * L * Δ) / K + √(L * Δ * σ^2 / K)` and
`L * σ^2 * γ_max ≤ √(L * Δ * σ^2 / K)`. -/
theorem stepMax_tradeoff_bounds
    {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) {c L Δ σ : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hΔ : 0 < Δ) (hσ : 0 < σ) :
    let γm := min (1 / (c * (M : ℝ) * L)) (Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2)))
    Δ / ((K : ℝ) * γm) ≤ c * ((M : ℝ) * L * Δ) / (K : ℝ) + Real.sqrt (L * Δ * σ ^ 2 / (K : ℝ)) ∧
    L * σ ^ 2 * γm ≤ Real.sqrt (L * Δ * σ ^ 2 / (K : ℝ)) := by
  intro γm
  have hM' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hγm_pos : 0 < γm := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hsq : Real.sqrt (L * Δ * σ ^ 2 / (K : ℝ)) =
      L * σ ^ 2 * Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2)) := by
    have hLσ : 0 ≤ L * σ ^ 2 := by positivity
    rw [← Real.sqrt_sq hLσ, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hK'.ne', hL.ne', hσ.ne']
  have h2 : L * σ ^ 2 * γm ≤ Real.sqrt (L * Δ * σ ^ 2 / (K : ℝ)) := by
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have h1 : Δ / ((K : ℝ) * γm) ≤
      c * ((M : ℝ) * L * Δ) / (K : ℝ) + Real.sqrt (L * Δ * σ ^ 2 / (K : ℝ)) := by
    rcases min_cases (1 / (c * (M : ℝ) * L)) (Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2))) with
      ⟨hγ, _⟩ | ⟨hγ, _⟩
    · have heq : Δ / ((K : ℝ) * γm) = c * ((M : ℝ) * L * Δ) / (K : ℝ) := by
        dsimp only [γm]; rw [hγ]; field_simp [hK'.ne', hM'.ne', hL.ne', hc.ne']
      rw [heq]; linarith [Real.sqrt_nonneg (L * Δ * σ ^ 2 / (K : ℝ))]
    · have hrad : 0 < Δ / ((K : ℝ) * L * σ ^ 2) := by positivity
      have hsq_pos : 0 < Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2)) := Real.sqrt_pos.mpr hrad
      have heq : Δ / ((K : ℝ) * γm) = Real.sqrt (L * Δ * σ ^ 2 / (K : ℝ)) := by
        dsimp only [γm]; rw [hγ, hsq]
        have hmul_sq : (L * σ ^ 2 * Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2))) *
            Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2)) = Δ / (K : ℝ) := by
          rw [mul_assoc, Real.mul_self_sqrt hrad.le]; field_simp [hK'.ne', hL.ne', hσ.ne']
        have h1' : Δ = (L * σ ^ 2 * Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2))) *
            ((K : ℝ) * Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2))) := by
          calc Δ = (K : ℝ) * (Δ / (K : ℝ)) := by field_simp [hK'.ne']
            _ = (K : ℝ) * ((L * σ ^ 2 * Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2))) *
                  Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2))) := by rw [hmul_sq]
            _ = _ := by ring
        exact (div_eq_iff (mul_ne_zero hK'.ne' hsq_pos.ne')).mpr h1'
      rw [heq]
      linarith [show 0 ≤ c * ((M : ℝ) * L * Δ) / (K : ℝ) by positivity]
  exact ⟨h1, h2⟩

end Papers.arxiv_2206_07638
