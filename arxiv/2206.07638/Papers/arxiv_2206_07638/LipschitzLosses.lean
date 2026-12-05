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
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Runtime Speedup Bounds and Convergence for Lipschitz Losses (Theorems 1 and 2)

Formalizes the Asynchronous vs. Minibatch SGD step-count speedup model and harmonic-mean worker
addition criterion (Section 1.2 `\eqref{eq:async-vs-minibatch-T}` and Section 3, line 353),
**Theorem 1** for nonsmooth convex `G`-Lipschitz losses, and
**Theorem 2** for non-convex `L`-smooth `G`-Lipschitz losses.

## Main declarations

- **Runtime speedup over Minibatch SGD**:
  `Papers.arxiv_2206_07638.asyncSteps`, `Papers.arxiv_2206_07638.minibatchSteps`,
  `Papers.arxiv_2206_07638.minibatchSteps_eq_div_sup'`,
  `Papers.arxiv_2206_07638.minibatchSteps_mul_le_asyncSteps`,
  `Papers.arxiv_2206_07638.harmonic_mean_worker_speedup`.
- **Virtual-iterate causal independence**:
  `Papers.arxiv_2206_07638.AsyncSGDModel.indepFun_xHat_x_worker_xi`.
- **Theorem 1 (, convex nonsmooth `G`-Lipschitz losses)**:
  `Papers.arxiv_2206_07638.integrable_ergodic_suboptimality_of_lipschitz`,
  `Papers.arxiv_2206_07638.convex_lipschitz_fixed_step_le`,
  `Papers.arxiv_2206_07638.convex_lipschitz_suboptimality_le`.
- **Theorem 2 (, non-convex `L`-smooth `G`-Lipschitz losses)**:
  `Papers.arxiv_2206_07638.integrable_norm_gradF_sq`,
  `Papers.arxiv_2206_07638.smooth_lipschitz_fixed_step_le`,
  `Papers.arxiv_2206_07638.smooth_lipschitz_avg_grad_sq_le`.

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Section 1.2 (`\eqref{eq:async-vs-minibatch-T}`, lines 146–152) and Section 3 (line 353):
  `asyncSteps`, `minibatchSteps`, `minibatchSteps_mul_le_asyncSteps`,
  `harmonic_mean_worker_speedup`.
- Section 3, Theorem 1 (, lines 302–339):
  `convex_lipschitz_fixed_step_le`, `convex_lipschitz_suboptimality_le`.
- Section 3, Theorem 2 (, lines 365–374) and Appendix C (lines 682–719):
  `smooth_lipschitz_fixed_step_le`, `smooth_lipschitz_avg_grad_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07638

open MeasureTheory ProbabilityTheory Finset BigOperators Filter Topology
open scoped RealInnerProductSpace NNReal

/-! ### 1. Speedup over Minibatch SGD (`\eqref{eq:async-vs-minibatch-T}` and line 353) -/

/-- Total Asynchronous SGD updates `K_Async = ∑_{m=1}^M S / s_m` completed in `S` seconds. -/
noncomputable def asyncSteps {M : ℕ} (S : ℝ) (s : Fin M → ℝ) : ℝ := ∑ m : Fin M, S / s m

/-- Defining formula for `asyncSteps`. -/
theorem asyncSteps_def {M : ℕ} (S : ℝ) (s : Fin M → ℝ) :
    asyncSteps S s = ∑ m : Fin M, S / s m := by unfold asyncSteps; rfl

/-- Total Minibatch SGD updates `K_Mini = min_{1 ≤ m ≤ M} (S / s_m)` completed in `S` seconds. -/
noncomputable def minibatchSteps {M : ℕ} [NeZero M] (S : ℝ) (s : Fin M → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun m : Fin M ↦ S / s m)

/-- Defining formula for `minibatchSteps`. -/
theorem minibatchSteps_def {M : ℕ} [NeZero M] (S : ℝ) (s : Fin M → ℝ) :
    minibatchSteps S s = Finset.univ.inf' Finset.univ_nonempty (fun m : Fin M ↦ S / s m) := by
  unfold minibatchSteps; rfl

/-- For `S ≥ 0` and `s m > 0`, `minibatchSteps S s` equals `S / max_m s_m`. -/
theorem minibatchSteps_eq_div_sup' {M : ℕ} [NeZero M] {S : ℝ} {s : Fin M → ℝ}
    (hS : 0 ≤ S) (hs : ∀ m : Fin M, 0 < s m) :
    minibatchSteps S s = S / Finset.univ.sup' Finset.univ_nonempty s := by
  rw [minibatchSteps_def]
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
  refine le_antisymm (hm₀ ▸ Finset.inf'_le (fun m : Fin M ↦ S / s m) (Finset.mem_univ m₀)) ?_
  exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun m _ ↦
    div_le_div_of_nonneg_left hS (hs m) (Finset.le_sup' s (Finset.mem_univ m))

/-- Asynchronous SGD completes at least `M` times as many updates as Minibatch SGD. -/
theorem minibatchSteps_mul_le_asyncSteps {M : ℕ} [NeZero M] (S : ℝ) (s : Fin M → ℝ) :
    (M : ℝ) * minibatchSteps S s ≤ asyncSteps S s := by
  rw [asyncSteps_def]
  calc (M : ℝ) * minibatchSteps S s = ∑ _m : Fin M, minibatchSteps S s := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ ∑ m : Fin M, S / s m := Finset.sum_le_sum fun m _ ↦ Finset.inf'_le _ (Finset.mem_univ m)

/-- **Harmonic-mean worker speedup criterion**: adding an `(M + 1)`-th worker with speed `sNew > 0`
at most the harmonic mean of `s_1, ..., s_M` improves `M / K_Async`. -/
theorem harmonic_mean_worker_speedup {M : ℕ} [NeZero M] {S : ℝ} {s : Fin M → ℝ} {sNew : ℝ}
    (hS : 0 < S) (hs : ∀ m : Fin M, 0 < s m) (hsNew : 0 < sNew)
    (hle : sNew ≤ ((M : ℝ)⁻¹ * ∑ m : Fin M, (s m)⁻¹)⁻¹) :
    (M + 1 : ℝ) / (asyncSteps S s + S / sNew) ≤ (M : ℝ) / asyncSteps S s := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hsum_pos : 0 < ∑ m : Fin M, (s m)⁻¹ :=
    Finset.sum_pos (fun m _ ↦ inv_pos.mpr (hs m)) Finset.univ_nonempty
  have hasync_eq : asyncSteps S s = S * ∑ m : Fin M, (s m)⁻¹ := by
    rw [asyncSteps_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ div_eq_mul_inv S _
  have hasync_pos : 0 < asyncSteps S s := hasync_eq ▸ mul_pos hS hsum_pos
  have hinv_le : (M : ℝ)⁻¹ * ∑ m : Fin M, (s m)⁻¹ ≤ sNew⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hsNew hle
  have h2 : ∑ m : Fin M, (s m)⁻¹ ≤ (M : ℝ) * sNew⁻¹ := by
    have h := mul_le_mul_of_nonneg_left hinv_le hM_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at h
  have hmul_le : asyncSteps S s ≤ (M : ℝ) * (S / sNew) := by
    calc asyncSteps S s = S * ∑ m : Fin M, (s m)⁻¹ := hasync_eq
      _ ≤ S * ((M : ℝ) * sNew⁻¹) := mul_le_mul_of_nonneg_left h2 hS.le
      _ = (M : ℝ) * (S / sNew) := by rw [div_eq_mul_inv]; ring
  rw [div_le_div_iff₀ (add_pos hasync_pos (div_pos hS hsNew)) hasync_pos]
  linarith

/-! ### 2. Virtual-iterate causal independence and Lipschitz subgradient helpers -/

private theorem stronglyMeasurable_finset_sum {α ι β : Type*} [MeasurableSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, StronglyMeasurable (f i)) :
    StronglyMeasurable (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stronglyMeasurable_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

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

private theorem memLp_finset_sum {α ι F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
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

private theorem sum_Icc_sub_succ (a : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (a k - a (k + 1)) = if K = 0 then 0 else a 1 - a (K + 1) := by
  induction K with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp [hm]

namespace AsyncSGDModel

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]

/-- For every `1 ≤ k ≤ K` and worker `m₀ : Fin M`, `(S.xHat K k, S.x k, S.worker)` is independent
of `S.ξ k m₀` because all slots entering `x_k` and `x̂_k` have dispatch index strictly below `k`. -/
theorem indepFun_xHat_x_worker_xi (S : AsyncSGDModel Ω Ξ E P M) {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (m₀ : Fin M) :
    IndepFun (fun ω ↦ (S.xHat K k ω, S.x k ω, S.worker ω)) (S.ξ k m₀) P := by
  classical
  let H := S.toHetero
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let z₀ : Ξ := S.ξ 0 ⟨0, NeZero.pos M⟩ (Classical.choice hne)
  let I : Finset (ℕ × Fin M) := (Finset.range k) ×ˢ Finset.univ
  have hnot : (k, m₀) ∉ I := by simp [I]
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
  have hw_m : Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦ b.2.1) :=
    measurable_fst.comp measurable_snd
  have hz_m : ∀ pm : ℕ × Fin M, Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
      if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) := fun pm ↦ by
    by_cases hpm : pm ∈ I
    · have hfn : (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
          if h : pm ∈ I then b.2.2 ⟨pm, h⟩ else z₀) = fun b ↦ b.2.2 ⟨pm, hpm⟩ := by
        ext b; simp [hpm]
      rw [hfn]
      exact (measurable_pi_apply (⟨pm, hpm⟩ : I)).comp (measurable_snd.comp measurable_snd)
    · have hfn : (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
          if h : pm ∈ I then b.2.2 ⟨pm, h⟩ else z₀) = fun _ ↦ z₀ := by ext b; simp [hpm]
      rw [hfn]; exact measurable_const
  let evalX : (E × (ℕ → Fin M) × (∀ _r : I, Ξ)) → ℕ → E := fun b n ↦
    H.evalIterOnSlots (clamp b.1) b.2.1 (fun pm ↦ if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) n
  have heval_sm : ∀ n, StronglyMeasurable (fun b ↦ evalX b n) := fun n ↦
    H.evalIterOnSlots_comp_stronglyMeasurable
      (hclamp_sm.comp_measurable measurable_fst) hw_m hz_m n
  let evalXHat : E × (ℕ → Fin M) × (∀ _r : I, Ξ) → E := fun b ↦
    evalX b k - ∑ m : Fin M, ∑ p ∈ Finset.range k,
      (if b.2.1 k ≠ m ∧ prevIter b.2.1 k m = p
        then S.stepRule b.2.1 (nextIter b.2.1 K k m) else 0) •
        S.gradSample (evalX b p, if hpm : (p, m) ∈ I then b.2.2 ⟨(p, m), hpm⟩ else z₀)
  have hevalXHat_sm : StronglyMeasurable evalXHat := by
    refine (heval_sm k).sub (stronglyMeasurable_finset_sum _ fun m _ ↦ ?_)
    refine stronglyMeasurable_finset_sum _ fun p _ ↦ ?_
    have hc_m : Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
        if b.2.1 k ≠ m ∧ prevIter b.2.1 k m = p
          then S.stepRule b.2.1 (nextIter b.2.1 K k m) else 0) :=
      Measurable.ite
        ((measurableSet_eq_fun ((measurable_pi_apply k).comp hw_m) measurable_const).compl.inter
          (measurableSet_eq_fun ((HeteroAsyncSGDModel.prevIter_comp_measurable k m).comp hw_m)
            measurable_const))
        ((H.stepRule_nextIter_measurable K k m).comp hw_m) measurable_const
    exact hc_m.stronglyMeasurable.smul
      (S.gradSample_stronglyMeasurable.comp_measurable
        ((heval_sm p).measurable.prodMk (hz_m (p, m))))
  let Φ : E × (ℕ → Fin M) × (∀ _r : I, Ξ) → E × E × (ℕ → Fin M) :=
    fun b ↦ (evalXHat b, evalX b k, b.2.1)
  have hind := (H.indepFun_slots_of_notMem hnot).comp
    (hevalXHat_sm.measurable.prodMk ((heval_sm k).measurable.prodMk hw_m)) measurable_id
  have heq : (Φ ∘ fun ω ↦ (S.x₀ ω, S.worker ω, fun r : I ↦ S.ξ r.1.1 r.1.2 ω)) =
      fun ω ↦ (S.xHat K k ω, S.x k ω, S.worker ω) := by
    funext ω
    have hcl : clamp (S.x₀ ω) = S.x₀ ω :=
      ite_eq_left_iff.mpr fun h ↦ absurd (subset_closure (Set.mem_range_self ω)) h
    have hx_eq : ∀ n ≤ k, evalX (S.x₀ ω, S.worker ω, fun r : I ↦ S.ξ r.1.1 r.1.2 ω) n =
        S.x n ω := fun n hn ↦ by
      dsimp [evalX]; rw [hcl]
      exact (H.x_eq_evalIterOnSlots z₀ fun pm hpm ↦ Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (lt_of_lt_of_le (fst_lt_of_mem_usedSlots _ hpm) hn),
         Finset.mem_univ _⟩).symm
    simp only [Function.comp_apply, Φ, Prod.mk.injEq, and_true]
    refine ⟨?_, hx_eq k le_rfl⟩
    dsimp [evalXHat]; rw [hx_eq k le_rfl]
    have hdiff := asyncSGDIter_sub_virtualIter (S.worker ω) (S.stepRule (S.worker ω))
      (S.toHetero.oracle ω) (S.x₀ ω) hk1 hkK
    have hxhat : S.xHat K k ω = S.x k ω - (S.x k ω - S.xHat K k ω) := by abel
    rw [hxhat]; congr 1
    rw [S.x_def, S.xHat_def, hdiff]
    have hfilt : ∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          S.toHetero.oracle ω (prevIter (S.worker ω) k m) m
            (asyncSGDIter (S.worker ω) (S.stepRule (S.worker ω)) (S.toHetero.oracle ω) (S.x₀ ω)
              (prevIter (S.worker ω) k m)) =
        ∑ m : Fin M, if S.worker ω k ≠ m then
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
            S.gradSample (S.x (prevIter (S.worker ω) k m) ω, S.ξ (prevIter (S.worker ω) k m) m ω)
        else 0 := by
      simp_rw [S.toHetero_oracle, ← S.x_def]
      rw [← Finset.sum_filter]; congr 1; ext m; simp [ne_comm]
    rw [hfilt]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hp_lt : prevIter (S.worker ω) k m < k := prevIter_lt _ hk1 m
    have hpI : (prevIter (S.worker ω) k m, m) ∈ I :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp_lt, Finset.mem_univ m⟩
    rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
    · rw [hx_eq (prevIter (S.worker ω) k m) hp_lt.le]
      by_cases hne_m : S.worker ω k ≠ m <;> simp [hne_m, hpI]
    · intro p _ hpne; simp [hpne.symm]
    · intro hnot_p; exact absurd (Finset.mem_range.mpr hp_lt) hnot_p
  exact heq ▸ hind

private theorem γHat_measurable (S : AsyncSGDModel Ω Ξ E P M) (K k : ℕ) :
    Measurable (fun ω ↦ S.γHat K ω k) :=
  S.toHetero.γHat_measurable K k

private theorem xHat_succ_stronglyMeasurable (S : AsyncSGDModel Ω Ξ E P M) {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) : StronglyMeasurable (S.xHat K (k + 1)) := by
  rw [funext (S.xHat_succ_of_pos K hk1)]
  exact (S.xHat_stronglyMeasurable hk1 hkK).sub
    ((S.γHat_measurable K k).stronglyMeasurable.smul (S.g_stronglyMeasurable k))

private theorem xHat_succ_memLp (S : AsyncSGDModel Ω Ξ E P M) {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) : MemLp (S.xHat K (k + 1)) 2 P := by
  rw [funext (S.xHat_succ_of_pos K hk1)]
  refine (S.xHat_memLp hk1 hkK).sub ?_
  have hsm : StronglyMeasurable (fun ω ↦ S.γHat K ω k • S.g k ω) :=
    (S.γHat_measurable K k).stronglyMeasurable.smul (S.g_stronglyMeasurable k)
  refine ((S.g_memLp k).const_smul S.stepBound).of_le hsm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Pi.smul_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg (show 0 ≤ S.γHat K ω k from S.toHetero.γHat_nonneg K ω k),
    Real.norm_of_nonneg (show 0 ≤ S.stepBound from S.toHetero.stepBound_nonneg)]
  exact mul_le_mul_of_nonneg_right (S.toHetero.γHat_le K ω k) (norm_nonneg _)

private theorem x_eq_x₀_of_stepRule_zero (S : AsyncSGDModel Ω Ξ E P M)
    (hz : ∀ w k, S.stepRule w k = 0) (k : ℕ) (ω : Ω) : S.x k ω = S.x₀ ω := by
  rw [S.x_def]
  induction k with
  | zero => simp
  | succ t ih => simp [asyncSGDIter_succ, hz, ih]

end AsyncSGDModel

private theorem norm_le_of_lipschitzWith_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} {G : ℝ≥0} {x g : E}
    (hlip : LipschitzWith G h) (hd : HasFDerivAt h (innerSL ℝ g) x) : ‖g‖ ≤ G := by
  rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hg_pos
  · rw [← hg0]; exact G.coe_nonneg
  · let φ : ℝ → ℝ := fun t ↦ h (x + t • g)
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • g) g 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add x
    have hdφ : HasDerivAt φ (‖g‖ ^ 2) 0 := by
      have hf0 : HasFDerivAt h (innerSL ℝ g) (x + (0 : ℝ) • g) := by
        simpa only [zero_smul, add_zero] using hd
      simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using
        hf0.comp_hasDerivAt (0 : ℝ) hpath
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (φ (0 + t) - φ 0) ≤ (G : ℝ) * ‖g‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ ht]
      have hdist := hlip.dist_le_mul (x + t • g) x
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le] at hdist
      have hsub : φ t - φ 0 ≤ (G : ℝ) * (t * ‖g‖) := by
        simpa [φ] using (le_abs_self (h (x + t • g) - h x)).trans hdist
      linarith
    have hsq : ‖g‖ ^ 2 ≤ (G : ℝ) * ‖g‖ := le_of_tendsto hdφ.tendsto_slope_zero_right hev
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hg_pos

private theorem gradF_norm_le_of_sample_bound
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M) {G : ℝ}
    (hg_le : ∀ x z, ‖S.gradSample (x, z)‖ ≤ G) (x : E) : ‖S.gradF x‖ ≤ G := by
  let m₀ : Fin M := ⟨0, NeZero.pos M⟩
  have : IsProbabilityMeasure (P.map (S.ξ 0 m₀)) :=
    (Measure.isProbabilityMeasure_map_iff (S.ξ_measurable 0 m₀).aemeasurable).mpr inferInstance
  rw [← S.gradSample_unbiased 0 m₀ x]
  calc ‖∫ z, S.gradSample (x, z) ∂(P.map (S.ξ 0 m₀))‖
      ≤ ∫ z, ‖S.gradSample (x, z)‖ ∂(P.map (S.ξ 0 m₀)) := norm_integral_le_integral_norm _
    _ ≤ ∫ _z, G ∂(P.map (S.ξ 0 m₀)) :=
        integral_mono (S.gradSample_slice_integrable 0 m₀ x).norm (integrable_const G)
          (fun z ↦ hg_le x z)
    _ = G := by simp [integral_const, probReal_univ]

private theorem norm_x_sub_xHat_le_of_const_step
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M) {γ G : ℝ} {K k : ℕ}
    (hγ : 0 ≤ γ) (hg_le : ∀ x z, ‖S.gradSample (x, z)‖ ≤ G)
    (hstep : ∀ w j, S.stepRule w j = γ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (ω : Ω) :
    ‖S.x k ω - S.xHat K k ω‖ ≤ ((M : ℝ) - 1) * γ * G := by
  have hdiff := asyncSGDIter_sub_virtualIter (S.worker ω) (S.stepRule (S.worker ω))
    (S.toHetero.oracle ω) (S.x₀ ω) hk1 hkK
  rw [S.x_def, S.xHat_def, hdiff]
  have hcard : ((Finset.univ.erase (S.worker ω k)).card : ℝ) = (M : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos M)), Nat.cast_one]
  calc ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
            S.toHetero.oracle ω (prevIter (S.worker ω) k m) m
              (asyncSGDIter (S.worker ω) (S.stepRule (S.worker ω)) (S.toHetero.oracle ω) (S.x₀ ω)
                (prevIter (S.worker ω) k m))‖
      ≤ ∑ m ∈ Finset.univ.erase (S.worker ω k),
          ‖S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
            S.toHetero.oracle ω (prevIter (S.worker ω) k m) m
              (asyncSGDIter (S.worker ω) (S.stepRule (S.worker ω)) (S.toHetero.oracle ω) (S.x₀ ω)
                (prevIter (S.worker ω) k m))‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.univ.erase (S.worker ω k), γ * G := Finset.sum_le_sum fun m _ ↦ by
          rw [hstep, norm_smul, Real.norm_of_nonneg hγ, S.toHetero_oracle]
          exact mul_le_mul_of_nonneg_left (hg_le _ _) hγ
    _ = ((M : ℝ) - 1) * γ * G := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_assoc]

/-! ### 3. Theorem 1: Convex Nonsmooth `G`-Lipschitz Losses -/

private theorem lipschitzWith_of_hilbertSubdiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {gradF : E → E} {G : ℝ≥0}
    (hF_sub : ∀ x : E, gradF x ∈ Optimization.hilbertSubdiff F x)
    (hgrad_le : ∀ x : E, ‖gradF x‖ ≤ G) : LipschitzWith G F := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have hle : ∀ u v : E, F u - F v ≤ (G : ℝ) * ‖u - v‖ := fun u v ↦ by
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hF_sub u) v
    have hcs := real_inner_le_norm (gradF u) (u - v)
    have hneg : -⟪gradF u, v - u⟫ = ⟪gradF u, u - v⟫ := by rw [← inner_neg_right, neg_sub]
    linarith [mul_le_mul_of_nonneg_right (hgrad_le u) (norm_nonneg (u - v))]
  exact abs_sub_le_iff.mpr ⟨hle x y, by simpa [norm_sub_rev] using hle y x⟩

private theorem integrable_sub_of_subdiff_bound
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : E → ℝ} {gradF : E → E} {xStar : E} {G : ℝ≥0} {Y : Ω → E}
    (hF_min : IsMinOn F Set.univ xStar)
    (hF_sub : ∀ x : E, gradF x ∈ Optimization.hilbertSubdiff F x)
    (hgrad_le : ∀ x : E, ‖gradF x‖ ≤ G)
    (hY_sm : StronglyMeasurable Y) (hY_L2 : MemLp Y 2 P) :
    Integrable (fun ω ↦ F (Y ω) - F xStar) P := by
  have hF_lip : LipschitzWith G F := lipschitzWith_of_hilbertSubdiff hF_sub hgrad_le
  have hdiff_L1 : MemLp (fun ω ↦ Y ω - xStar) 1 P :=
    (hY_L2.sub (memLp_const xStar)).mono_exponent (by norm_num)
  have hnorm_int : Integrable (fun ω ↦ (G : ℝ) * ‖Y ω - xStar‖) P :=
    ((memLp_one_iff_integrable.mp hdiff_L1).norm).const_mul (G : ℝ)
  have hmeas : Measurable (fun ω ↦ F (Y ω) - F xStar) :=
    (hF_lip.continuous.measurable.comp hY_sm.measurable).sub measurable_const
  refine hnorm_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (hF_min (Set.mem_univ (Y ω))))]
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hF_sub (Y ω)) xStar
  have hcs := real_inner_le_norm (gradF (Y ω)) (Y ω - xStar)
  have hneg : -⟪gradF (Y ω), xStar - Y ω⟫ = ⟪gradF (Y ω), Y ω - xStar⟫ := by
    rw [← inner_neg_right, neg_sub]
  linarith [mul_le_mul_of_nonneg_right (hgrad_le (Y ω)) (norm_nonneg (Y ω - xStar))]

/-- Bochner integrability of the ergodic suboptimality
`ω ↦ F ((1 / K) • ∑_{k=1}^K x_k(ω)) - F(x^*)` for convex objectives with `G`-Lipschitz sample
losses. -/
theorem integrable_ergodic_suboptimality_of_lipschitz
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {f : E × Ξ → ℝ} {xStar : E} {G : ℝ≥0} (K : ℕ)
    (hF_min : IsMinOn F Set.univ xStar)
    (hF_sub : ∀ x : E, S.gradF x ∈ Optimization.hilbertSubdiff F x)
    (hf_lip : ∀ z : Ξ, LipschitzWith G (fun x ↦ f (x, z)))
    (hg_sub : ∀ (x : E) (z : Ξ),
      S.gradSample (x, z) ∈ Optimization.hilbertSubdiff (fun y ↦ f (y, z)) x) :
    Integrable (fun ω ↦ F ((K : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 K, S.x k ω) - F xStar) P := by
  have hg_le : ∀ x z, ‖S.gradSample (x, z)‖ ≤ G := fun x z ↦
    Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith (hf_lip z) x (Set.mem_univ x) _
      (hg_sub x z)
  exact integrable_sub_of_subdiff_bound hF_min hF_sub (gradF_norm_le_of_sample_bound S hg_le)
    (stronglyMeasurable_const.smul
      (stronglyMeasurable_finset_sum _ fun k _ ↦ S.x_stronglyMeasurable k))
    ((memLp_finset_sum (Finset.Icc 1 K) fun k _ ↦ S.x_memLp k).const_smul (K : ℝ)⁻¹)

/-- Fixed-stepsize convergence bound for convex nonsmooth `G`-Lipschitz losses
(`K ≥ 1`, `γ > 0`). -/
theorem convex_lipschitz_fixed_step_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {f : E × Ξ → ℝ} {xStar : E} {G : ℝ≥0} {B γ : ℝ} {K : ℕ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_min : IsMinOn F Set.univ xStar)
    (hF_sub : ∀ x : E, S.gradF x ∈ Optimization.hilbertSubdiff F x)
    (hf_lip : ∀ z : Ξ, LipschitzWith G (fun x ↦ f (x, z)))
    (hg_sub : ∀ (x : E) (z : Ξ),
      S.gradSample (x, z) ∈ Optimization.hilbertSubdiff (fun y ↦ f (y, z)) x)
    (hx₀ : ∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P ≤ B ^ 2)
    (hK : 1 ≤ K) (hγ : 0 < γ) (hstep : ∀ w k, S.stepRule w k = γ) :
    ∫ ω, (F ((K : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 K, S.x k ω) - F xStar) ∂P ≤
      B ^ 2 / (γ * (K : ℝ)) +
        γ * (G : ℝ) ^ 2 * ((M : ℝ) ^ 2 / (K : ℝ) + (M : ℝ) - 1 / 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hcard_K : ((Finset.Icc 1 K).card : ℝ) = (K : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hg_le : ∀ x z, ‖S.gradSample (x, z)‖ ≤ G := fun x z ↦
    Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith (hf_lip z) x (Set.mem_univ x) _
      (hg_sub x z)
  have hgrad_le : ∀ x, ‖S.gradF x‖ ≤ G := gradF_norm_le_of_sample_bound S hg_le
  have hFk_int : ∀ k, Integrable (fun ω ↦ F (S.x k ω) - F xStar) P := fun k ↦
    integrable_sub_of_subdiff_bound hF_min hF_sub hgrad_le
      (S.x_stronglyMeasurable k) (S.x_memLp k)
  have hFavg_int :=
    integrable_ergodic_suboptimality_of_lipschitz S K hF_min hF_sub hf_lip hg_sub
  have hxHat_sq_int : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦ ‖S.xHat K k ω - xStar‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖S.xHat K (k + 1) ω - xStar‖ ^ 2) P := fun k hk ↦ by
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    exact ⟨(memLp_two_iff_integrable_sq_norm
        ((S.xHat_stronglyMeasurable hk1 hkK).sub stronglyMeasurable_const).aestronglyMeasurable).mp
        ((S.xHat_memLp hk1 hkK).sub (memLp_const xStar)),
      (memLp_two_iff_integrable_sq_norm
        ((S.xHat_succ_stronglyMeasurable hk1 hkK).sub
          stronglyMeasurable_const).aestronglyMeasurable).mp
        ((S.xHat_succ_memLp hk1 hkK).sub (memLp_const xStar))⟩
  have hstep_ineq : ∀ k ∈ Finset.Icc 1 K,
      2 * γ * ∫ ω, (F (S.x k ω) - F xStar) ∂P ≤
        (∫ ω, ‖S.xHat K k ω - xStar‖ ^ 2 ∂P - ∫ ω, ‖S.xHat K (k + 1) ω - xStar‖ ^ 2 ∂P) +
        γ ^ 2 * (G : ℝ) ^ 2 + 2 * γ ^ 2 * ((M : ℝ) - 1) * (G : ℝ) ^ 2 := by
    intro k hk
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    obtain ⟨hcur_int, _⟩ := hxHat_sq_int k hk
    let U : Ω → E := fun ω ↦ S.xHat K k ω - xStar
    have hind_U : ∀ m : Fin M, IndepFun (fun ω ↦ (U ω, S.x k ω, S.worker ω)) (S.ξ k m) P :=
      fun m ↦ by
        have hc := (S.indepFun_xHat_x_worker_xi hk1 hkK m).comp
          (((continuous_sub_right xStar).measurable.comp measurable_fst).prodMk measurable_snd)
          measurable_id
        simpa [U, Function.comp_def] using hc
    obtain ⟨hgU_int, hgradU_int, hgU_eq⟩ := S.integral_inner_g_eq hind_U
      ((S.xHat_stronglyMeasurable hk1 hkK).sub stronglyMeasurable_const)
      ((S.xHat_memLp hk1 hkK).sub (memLp_const xStar))
      (c := fun _ ↦ (1 : ℝ)) (B := 1) measurable_const zero_le_one (fun _ ↦ by norm_num)
    simp only [one_mul] at hgU_int hgradU_int hgU_eq
    have hg_sq_int : Integrable (fun ω ↦ ‖S.g k ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (S.g_stronglyMeasurable k).aestronglyMeasurable).mp
        (S.g_memLp k)
    have hexpand : ∀ ω, ‖S.xHat K (k + 1) ω - xStar‖ ^ 2 =
        (‖S.xHat K k ω - xStar‖ ^ 2 + γ ^ 2 * ‖S.g k ω‖ ^ 2) - 2 * γ * ⟪S.g k ω, U ω⟫ :=
      fun ω ↦ by
        have hγhat : S.γHat K ω k = γ := by rw [S.γHat_def, hstep]
        have hsub_eq : S.xHat K (k + 1) ω - xStar = U ω - γ • S.g k ω := by
          rw [S.xHat_succ_of_pos K hk1 ω, hγhat]; dsimp [U]; abel
        rw [hsub_eq, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (S.g k ω),
          norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
        ring
    have hexpand_int : ∫ ω, ‖S.xHat K (k + 1) ω - xStar‖ ^ 2 ∂P =
        ∫ ω, ‖S.xHat K k ω - xStar‖ ^ 2 ∂P + γ ^ 2 * ∫ ω, ‖S.g k ω‖ ^ 2 ∂P -
          2 * γ * ∫ ω, ⟪S.gradF (S.x k ω), U ω⟫ ∂P := by
      have ha : Integrable (fun ω ↦ ‖S.xHat K k ω - xStar‖ ^ 2 + γ ^ 2 * ‖S.g k ω‖ ^ 2) P :=
        hcur_int.add (hg_sq_int.const_mul _)
      have hb : Integrable (fun ω ↦ 2 * γ * ⟪S.g k ω, U ω⟫) P := hgU_int.const_mul _
      simp_rw [hexpand]
      rw [integral_sub ha hb, integral_add hcur_int (hg_sq_int.const_mul _),
        integral_const_mul, integral_const_mul, hgU_eq]
    have hg_sq_le : ∫ ω, ‖S.g k ω‖ ^ 2 ∂P ≤ (G : ℝ) ^ 2 := by
      calc ∫ ω, ‖S.g k ω‖ ^ 2 ∂P
          ≤ ∫ _ω, (G : ℝ) ^ 2 ∂P :=
            integral_mono hg_sq_int (integrable_const ((G : ℝ) ^ 2)) fun ω ↦ by
              rw [S.g_def]; exact pow_le_pow_left₀ (norm_nonneg _) (hg_le _ _) 2
        _ = (G : ℝ) ^ 2 := by simp [integral_const, probReal_univ]
    have hinner_pt : ∀ ω, F (S.x k ω) - F xStar - ((M : ℝ) - 1) * γ * (G : ℝ) ^ 2 ≤
        ⟪S.gradF (S.x k ω), U ω⟫ := fun ω ↦ by
      have hsplit : ⟪S.gradF (S.x k ω), U ω⟫ =
          ⟪S.gradF (S.x k ω), S.x k ω - xStar⟫ -
            ⟪S.gradF (S.x k ω), S.x k ω - S.xHat K k ω⟫ := by
        rw [← inner_sub_right]; congr 1; dsimp [U]; abel
      have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hF_sub (S.x k ω)) xStar
      have hneg : -⟪S.gradF (S.x k ω), xStar - S.x k ω⟫ =
          ⟪S.gradF (S.x k ω), S.x k ω - xStar⟫ := by rw [← inner_neg_right, neg_sub]
      have hcs := real_inner_le_norm (S.gradF (S.x k ω)) (S.x k ω - S.xHat K k ω)
      have herr := norm_x_sub_xHat_le_of_const_step S hγ.le hg_le hstep hk1 hkK ω
      have hm := mul_le_mul (hgrad_le (S.x k ω)) herr (norm_nonneg _) G.coe_nonneg
      have hring : (G : ℝ) * (((M : ℝ) - 1) * γ * (G : ℝ)) =
          ((M : ℝ) - 1) * γ * (G : ℝ) ^ 2 := by ring
      linarith
    have hsub_int : Integrable
        (fun ω ↦ (F (S.x k ω) - F xStar) - ((M : ℝ) - 1) * γ * (G : ℝ) ^ 2) P :=
      (hFk_int k).sub (integrable_const _)
    have hinner_int_le : ∫ ω, (F (S.x k ω) - F xStar) ∂P - ((M : ℝ) - 1) * γ * (G : ℝ) ^ 2 ≤
        ∫ ω, ⟪S.gradF (S.x k ω), U ω⟫ ∂P := by
      have h := integral_mono hsub_int hgradU_int hinner_pt
      rwa [integral_sub (hFk_int k) (integrable_const _), integral_const, probReal_univ,
        one_smul] at h
    linarith [mul_le_mul_of_nonneg_left hg_sq_le (sq_nonneg γ),
      mul_le_mul_of_nonneg_left hinner_int_le (by positivity : (0 : ℝ) ≤ 2 * γ)]
  have hxHat1_le : ∫ ω, ‖S.xHat K 1 ω - xStar‖ ^ 2 ∂P ≤
      2 * B ^ 2 + 2 * γ ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 := by
    have hx0_int : Integrable (fun ω ↦ ‖S.x₀ ω - xStar‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        (S.x₀_stronglyMeasurable.sub stronglyMeasurable_const).aestronglyMeasurable).mp
        (S.x₀_memLp.sub (memLp_const xStar))
    have hxHat1_int := (hxHat_sq_int 1 (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)).1
    have hpt : ∀ ω, ‖S.xHat K 1 ω - xStar‖ ^ 2 ≤
        2 * ‖S.x₀ ω - xStar‖ ^ 2 + 2 * γ ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 := fun ω ↦ by
      set v₀ := ∑ m : Fin M, S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
        S.toHetero.oracle ω 0 m (S.x₀ ω)
      have hvec : S.xHat K 1 ω - xStar = (S.x₀ ω - xStar) - v₀ := by
        rw [S.xHat_def, virtualIter_one]; dsimp [v₀]; abel
      rw [hvec]
      have hy := norm_sub_sq_le_two (S.x₀ ω - xStar) v₀
      have hsum_norm : ‖v₀‖ ≤ (M : ℝ) * γ * (G : ℝ) :=
        calc ‖v₀‖ ≤ ∑ m : Fin M, ‖S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
              S.toHetero.oracle ω 0 m (S.x₀ ω)‖ := norm_sum_le _ _
          _ ≤ ∑ _m : Fin M, γ * (G : ℝ) := Finset.sum_le_sum fun m _ ↦ by
                rw [hstep, norm_smul, Real.norm_of_nonneg hγ.le, S.toHetero_oracle]
                exact mul_le_mul_of_nonneg_left (hg_le _ _) hγ.le
          _ = (M : ℝ) * γ * (G : ℝ) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
      have hsum_sq := pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
      linarith [show ((M : ℝ) * γ * (G : ℝ)) ^ 2 = γ ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 by ring]
    have hrhs_int : Integrable
        (fun ω ↦ 2 * ‖S.x₀ ω - xStar‖ ^ 2 + 2 * γ ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2) P :=
      (hx0_int.const_mul 2).add (integrable_const _)
    have hint_le := integral_mono hxHat1_int hrhs_int hpt
    rw [integral_add (hx0_int.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hint_le
    linarith
  have hjensen : ∫ ω, (F ((K : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 K, S.x k ω) - F xStar) ∂P ≤
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, (F (S.x k ω) - F xStar) ∂P := by
    have hpt : ∀ ω, F ((K : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 K, S.x k ω) - F xStar ≤
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, (F (S.x k ω) - F xStar) := fun ω ↦ by
      have hw_sum : ∑ _k ∈ Finset.Icc 1 K, (K : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_K, mul_inv_cancel₀ hK_pos.ne']
      have hmap := hF_conv.map_sum_le (t := Finset.Icc 1 K) (w := fun _ ↦ (K : ℝ)⁻¹)
        (p := fun k ↦ S.x k ω) (fun _ _ ↦ inv_nonneg.mpr hK_pos.le) hw_sum
        (fun _ _ ↦ Set.mem_univ _)
      simp only [smul_eq_mul] at hmap
      rw [← Finset.smul_sum, ← Finset.mul_sum] at hmap
      have hsub_sum : ∑ k ∈ Finset.Icc 1 K, (F (S.x k ω) - F xStar) =
          (∑ k ∈ Finset.Icc 1 K, F (S.x k ω)) - (K : ℝ) * F xStar := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_K]
      rw [hsub_sum, mul_sub, inv_mul_cancel_left₀ hK_pos.ne']
      linarith
    have hrhs_int : Integrable
        (fun ω ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, (F (S.x k ω) - F xStar)) P :=
      (integrable_finset_sum_fun _ fun k _ ↦ hFk_int k).const_mul _
    refine (integral_mono hFavg_int hrhs_int hpt).trans_eq ?_
    rw [integral_const_mul, integral_finset_sum_eq _ fun k _ ↦ hFk_int k]
  have hsum_steps : (2 * γ) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, (F (S.x k ω) - F xStar) ∂P ≤
      2 * B ^ 2 + 2 * γ ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 +
        (K : ℝ) * (γ ^ 2 * (G : ℝ) ^ 2 + 2 * γ ^ 2 * ((M : ℝ) - 1) * (G : ℝ) ^ 2) := by
    have h1 := Finset.sum_le_sum hstep_ineq
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_Icc_sub_succ (fun k ↦ ∫ ω, ‖S.xHat K k ω - xStar‖ ^ 2 ∂P) K,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_K] at h1
    linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖S.xHat K (K + 1) ω - xStar‖]
  have hmul_goal :
      (2 * γ * (K : ℝ)) * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, (F (S.x k ω) - F xStar) ∂P) ≤
      (2 * γ * (K : ℝ)) * (B ^ 2 / (γ * (K : ℝ)) +
        γ * (G : ℝ) ^ 2 * ((M : ℝ) ^ 2 / (K : ℝ) + (M : ℝ) - 1 / 2)) := by
    have hlhs : (2 * γ * (K : ℝ)) *
        ((K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, (F (S.x k ω) - F xStar) ∂P) =
        (2 * γ) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, (F (S.x k ω) - F xStar) ∂P := by
      field_simp [hK_pos.ne']
    have hrhs : (2 * γ * (K : ℝ)) * (B ^ 2 / (γ * (K : ℝ)) +
        γ * (G : ℝ) ^ 2 * ((M : ℝ) ^ 2 / (K : ℝ) + (M : ℝ) - 1 / 2)) =
        2 * B ^ 2 + 2 * γ ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 +
          (K : ℝ) * (γ ^ 2 * (G : ℝ) ^ 2 + 2 * γ ^ 2 * ((M : ℝ) - 1) * (G : ℝ) ^ 2) := by
      field_simp [hγ.ne', hK_pos.ne']; ring
    rw [hlhs, hrhs]; exact hsum_steps
  exact hjensen.trans (le_of_mul_le_mul_left hmul_goal (by positivity))

/-- For a convex objective `F` with global minimizer `x^*`, `G`-Lipschitz sample losses `f(·, ξ)`,
initial distance bound `‖x_0 - x^*‖ ≤ B`, and horizon `K ≥ M`, Asynchronous SGD with constant
stepsize `γ = B / (G √(K M))` satisfies
`𝔼[F((1 / K) ∑_{k=1}^K x_k) - F(x^*)] ≤ 3 G B √M / √K`. -/
theorem convex_lipschitz_suboptimality_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {f : E × Ξ → ℝ} {xStar : E} {G : ℝ≥0} {B : ℝ} {K : ℕ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_min : IsMinOn F Set.univ xStar)
    (hF_sub : ∀ x : E, S.gradF x ∈ Optimization.hilbertSubdiff F x)
    (hf_lip : ∀ z : Ξ, LipschitzWith G (fun x ↦ f (x, z)))
    (hg_sub : ∀ (x : E) (z : Ξ),
      S.gradSample (x, z) ∈ Optimization.hilbertSubdiff (fun y ↦ f (y, z)) x)
    (hx₀ : ∀ ω, ‖S.x₀ ω - xStar‖ ≤ B) (hMK : M ≤ K)
    (hstep : ∀ w k, S.stepRule w k = B / ((G : ℝ) * Real.sqrt ((K : ℝ) * (M : ℝ)))) :
    ∫ ω, (F ((K : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 K, S.x k ω) - F xStar) ∂P ≤
      3 * (G : ℝ) * B * Real.sqrt (M : ℝ) / Real.sqrt (K : ℝ) := by
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (NeZero.pos M)
  have hK1 : 1 ≤ K := hM1.trans hMK
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hx₀ ω₀)
  rcases eq_or_lt_of_le G.coe_nonneg with hG0 | hG_pos
  · have hg_le : ∀ x z, ‖S.gradSample (x, z)‖ ≤ G := fun x z ↦
      Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith (hf_lip z) x (Set.mem_univ x) _
        (hg_sub x z)
    have hgrad_le : ∀ x, ‖S.gradF x‖ ≤ G := gradF_norm_le_of_sample_bound S hg_le
    have hF_const : ∀ y, F y - F xStar = 0 := fun y ↦ by
      have hg0 : S.gradF y = 0 := norm_le_zero_iff.mp (by simpa [← hG0] using hgrad_le y)
      have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hF_sub y) xStar
      rw [hg0, inner_zero_left, add_zero] at hsub
      exact le_antisymm (sub_nonpos.mpr hsub) (sub_nonneg.mpr (hF_min (Set.mem_univ y)))
    simp [hF_const, ← hG0]
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hstep0 : ∀ w k, S.stepRule w k = 0 := fun w k ↦ by simp [hstep, ← hB0]
      have hx0_eq : ∀ ω, S.x₀ ω = xStar := fun ω ↦
        sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [← hB0] using hx₀ ω))
      have hcard_K : (Finset.Icc 1 K).card = K := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      have havg_eq : ∀ ω, (K : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 K, S.x k ω = xStar := fun ω ↦ by
        simp_rw [S.x_eq_x₀_of_stepRule_zero hstep0, hx0_eq ω]
        rw [Finset.sum_const, hcard_K, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ hK_pos.ne', one_smul]
      simp [havg_eq, ← hB0]
    · set γ : ℝ := B / ((G : ℝ) * Real.sqrt ((K : ℝ) * (M : ℝ)))
      have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
      have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
      have hsqrt_mul : Real.sqrt ((K : ℝ) * (M : ℝ)) =
          Real.sqrt (K : ℝ) * Real.sqrt (M : ℝ) := Real.sqrt_mul hK_pos.le (M : ℝ)
      have hγ_pos : 0 < γ :=
        div_pos hB_pos (mul_pos hG_pos (Real.sqrt_pos.mpr (mul_pos hK_pos hM_pos)))
      have hx0_sq_int : Integrable (fun ω ↦ ‖S.x₀ ω - xStar‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm
          (S.x₀_stronglyMeasurable.sub stronglyMeasurable_const).aestronglyMeasurable).mp
          (S.x₀_memLp.sub (memLp_const xStar))
      have hx0_sq : ∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P ≤ B ^ 2 :=
        (integral_mono hx0_sq_int (integrable_const _) fun ω ↦
          pow_le_pow_left₀ (norm_nonneg _) (hx₀ ω) 2).trans_eq
          (by simp [integral_const, probReal_univ])
      have hfixed := convex_lipschitz_fixed_step_le S hF_conv hF_min hF_sub hf_lip hg_sub
        hx0_sq hK1 hγ_pos hstep
      have hM2_div : (M : ℝ) ^ 2 / (K : ℝ) ≤ (M : ℝ) := by
        rw [div_le_iff₀ hK_pos, sq]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hMK) hM_pos.le
      have hstep2 : γ * (G : ℝ) ^ 2 * ((M : ℝ) ^ 2 / (K : ℝ) + (M : ℝ) - 1 / 2) ≤
          2 * (M : ℝ) * γ * (G : ℝ) ^ 2 := by
        nlinarith [mul_nonneg hγ_pos.le (sq_nonneg (G : ℝ)), hM2_div]
      set rk : ℝ := Real.sqrt (K : ℝ)
      set rm : ℝ := Real.sqrt (M : ℝ)
      have hrk2 : (K : ℝ) = rk ^ 2 := (Real.sq_sqrt hK_pos.le).symm
      have hrm2 : (M : ℝ) = rm ^ 2 := (Real.sq_sqrt hM_pos.le).symm
      have hγ_eq : γ = B / ((G : ℝ) * (rk * rm)) := by dsimp [γ, rk, rm]; rw [hsqrt_mul]
      have hplug : B ^ 2 / (γ * (K : ℝ)) + 2 * (M : ℝ) * γ * (G : ℝ) ^ 2 =
          3 * (G : ℝ) * B * rm / rk := by
        rw [hγ_eq, hrk2, hrm2]
        field_simp [hB_pos.ne', hG_pos.ne', hsqrtK_pos.ne', hsqrtM_pos.ne']
        ring
      linarith [hfixed, hstep2, hplug]

/-! ### 4. Theorem 2: Non-Convex `L`-Smooth `G`-Lipschitz Losses -/

/-- Bochner integrability of `ω ↦ ‖∇F(x_k(ω))‖^2` for every iterate `k : ℕ`. -/
theorem integrable_norm_gradF_sq
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M) (k : ℕ) :
    Integrable (fun ω ↦ ‖S.gradF (S.x k ω)‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm
    (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable k)).aestronglyMeasurable).mp
    (S.toHetero.gradFm_x_memLp ⟨0, NeZero.pos M⟩ k)

private theorem integrable_smooth_sub_of_isMin
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : E → ℝ} {gradF : E → E} {xStar : E} {L : ℝ} {Y : Ω → E}
    (hF_smooth : TauCeti.HasLipschitzGrad L F gradF) (hF_min : IsMinOn F Set.univ xStar)
    (hY_sm : StronglyMeasurable Y) (hY_L2 : MemLp Y 2 P) :
    Integrable (fun ω ↦ F (Y ω) - F xStar) P := by
  have hsq_int : Integrable (fun ω ↦ (L / 2) * ‖Y ω - xStar‖ ^ 2) P :=
    ((memLp_two_iff_integrable_sq_norm
      (hY_sm.sub stronglyMeasurable_const).aestronglyMeasurable).mp
      (hY_L2.sub (memLp_const xStar))).const_mul (L / 2)
  have hmeas : Measurable (fun ω ↦ F (Y ω) - F xStar) :=
    (hF_smooth.continuous.measurable.comp hY_sm.measurable).sub measurable_const
  refine hsq_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (hF_min (Set.mem_univ (Y ω))))]
  exact hF_smooth.sub_le_half_mul_norm_sub_sq_of_isMin hF_min (Y ω)

private theorem integral_smooth_xHat_one_sub_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {xStar : E} {L Δ γ : ℝ} {K : ℕ}
    (hF_smooth : TauCeti.HasLipschitzGrad L F S.gradF) (hL : 0 < L)
    (hF_min : IsMinOn F Set.univ xStar)
    (hΔ : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ)
    (hK : 1 ≤ K) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (2 * (M : ℝ) * L))
    (hstep : ∀ w k, S.stepRule w k = γ) :
    ∫ ω, (F (S.xHat K 1 ω) - F xStar) ∂P ≤
      Δ + γ ^ 2 * L * (M : ℝ) * S.σ ^ 2 / 2 := by
  let H := S.toHetero
  have hF0_int : Integrable (fun ω ↦ F (S.x₀ ω) - F xStar) P :=
    integrable_smooth_sub_of_isMin hF_smooth hF_min S.x₀_stronglyMeasurable S.x₀_memLp
  have hF1_int : Integrable (fun ω ↦ F (S.xHat K 1 ω) - F xStar) P :=
    integrable_smooth_sub_of_isMin hF_smooth hF_min
      (S.xHat_stronglyMeasurable le_rfl hK) (S.xHat_memLp le_rfl hK)
  let U₀ : Ω → E := fun ω ↦ S.gradF (S.x₀ ω)
  have hU₀_sm : StronglyMeasurable U₀ :=
    S.gradF_stronglyMeasurable.comp_measurable S.x₀_stronglyMeasurable.measurable
  have hU₀_L2 : MemLp U₀ 2 P := by
    have h := H.gradFm_x_memLp ⟨0, NeZero.pos M⟩ 0
    simp only [H.x_zero] at h
    exact h
  have hU₀_sq_int : Integrable (fun ω ↦ ‖U₀ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hU₀_sm.aestronglyMeasurable).mp hU₀_L2
  let δ : Fin M → Ω → E := fun m ω ↦ S.gradSample (S.x₀ ω, S.ξ 0 m ω) - U₀ ω
  have hδ_props : ∀ m : Fin M,
      MemLp (δ m) 2 P ∧ MemLp (fun ω ↦ S.gradSample (S.x₀ ω, S.ξ 0 m ω)) 2 P ∧
      ∫ ω, ‖δ m ω‖ ^ 2 ∂P ≤ S.σ ^ 2 ∧
      Integrable (fun ω ↦ ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω), U₀ ω⟫) P ∧
      Integrable (fun ω ↦ ⟪δ m ω, U₀ ω⟫) P ∧ ∫ ω, ⟪δ m ω, U₀ ω⟫ ∂P = 0 ∧
      ∫ ω, ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω), U₀ ω⟫ ∂P = ∫ ω, ‖U₀ ω‖ ^ 2 ∂P := fun m ↦ by
    have hind0 : IndepFun (fun ω ↦ (S.x₀ ω, S.worker ω)) (S.ξ 0 m) P := by
      have h := H.indepFun_x_worker_xi_of_le (le_refl 0) m
      simp only [H.x_zero] at h
      exact h
    have hind_x0 : IndepFun S.x₀ (S.ξ 0 m) P := by
      simpa [Function.comp_def] using hind0.comp measurable_fst measurable_id
    obtain ⟨hδm_L2, hgm_L2, hδm_var⟩ := H.memLp_gradSample_of_indep (m := m) hind_x0
      S.x₀_stronglyMeasurable S.x₀_memLp
    have hind_U0 : IndepFun (fun ω ↦ (U₀ ω, S.x₀ ω, S.worker ω)) (S.ξ 0 m) P := by
      have hc := hind0.comp
        ((S.gradF_stronglyMeasurable.measurable.comp measurable_fst).prodMk
          (measurable_fst.prodMk measurable_snd)) measurable_id
      simpa [U₀, Function.comp_def] using hc
    obtain ⟨hgU_int, hfmU_int, hδU_zero, hgU_eq⟩ :=
      H.integral_inner_gradSample_sub_eq_zero (j := 0) (m := m) hind_U0 hU₀_sm hU₀_L2
        S.x₀_stronglyMeasurable S.x₀_memLp (c := fun _ ↦ (1 : ℝ)) (B := 1)
        measurable_const zero_le_one (fun _ ↦ by norm_num)
    simp only [one_mul] at hgU_int hfmU_int hδU_zero hgU_eq
    change ∫ ω, ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω), U₀ ω⟫ ∂P = ∫ ω, ⟪U₀ ω, U₀ ω⟫ ∂P at hgU_eq
    have hfm_norm : (fun ω ↦ ⟪U₀ ω, U₀ ω⟫) = fun ω ↦ ‖U₀ ω‖ ^ 2 :=
      funext fun ω ↦ real_inner_self_eq_norm_sq (U₀ ω)
    rw [hfm_norm] at hgU_eq
    exact ⟨hδm_L2, hgm_L2, hδm_var, hgU_int,
      (show MemLp (δ m) 2 P from hδm_L2).integrable_inner (𝕜 := ℝ) hU₀_L2, hδU_zero, hgU_eq⟩
  have hcross_zero : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ →
      Integrable (fun ω ↦ ⟪δ m₁ ω, δ m₂ ω⟫) P ∧ ∫ ω, ⟪δ m₁ ω, δ m₂ ω⟫ ∂P = 0 := by
    intro m₁ m₂ hne
    refine ⟨(hδ_props m₁).1.integrable_inner (𝕜 := ℝ) (hδ_props m₂).1, ?_⟩
    have hdisj : ∀ w : ℕ → Fin M, True →
        (0, m₂) ∉ usedSlots w 0 ∧ (0, m₂) ∉ usedSlots w 0 ∧ (0, m₂) ≠ (0, m₁) :=
      fun w _ ↦ ⟨notMem_usedSlots_of_ge w le_rfl m₂, notMem_usedSlots_of_ge w le_rfl m₂,
        fun h ↦ hne (congrArg Prod.snd h).symm⟩
    have hind_g1 := H.indepFun_ite_gradSample_x_worker_xi (cond := fun _ ↦ True)
      MeasurableSet.univ (p := 0) (q := 0) (j₁ := 0) (j₂ := 0) (m₁ := m₁) (m₂ := m₂) hdisj
    have hind_f1 := H.indepFun_ite_gradFm_x_worker_xi (cond := fun _ ↦ True)
      MeasurableSet.univ (p := 0) (q := 0) (j₂ := 0) m₁ m₂
      (fun w hw ↦ ⟨(hdisj w hw).1, (hdisj w hw).2.1⟩)
    simp only [↓reduceIte, H.x_zero] at hind_g1 hind_f1
    have hg1_sm : StronglyMeasurable (fun ω ↦ S.gradSample (S.x₀ ω, S.ξ 0 m₁ ω)) :=
      S.gradSample_stronglyMeasurable.comp_measurable
        (S.x₀_stronglyMeasurable.measurable.prodMk (S.ξ_measurable 0 m₁))
    obtain ⟨_, _, hz1, _⟩ := H.integral_inner_gradSample_sub_eq_zero (j := 0) (m := m₂)
      hind_g1 hg1_sm (hδ_props m₁).2.1 S.x₀_stronglyMeasurable S.x₀_memLp
      (c := fun _ ↦ (1 : ℝ)) (B := 1) measurable_const zero_le_one (fun _ ↦ by norm_num)
    obtain ⟨_, _, hz2, _⟩ := H.integral_inner_gradSample_sub_eq_zero (j := 0) (m := m₂)
      hind_f1 hU₀_sm hU₀_L2 S.x₀_stronglyMeasurable S.x₀_memLp
      (c := fun _ ↦ (1 : ℝ)) (B := 1) measurable_const zero_le_one (fun _ ↦ by norm_num)
    simp only [one_mul] at hz1 hz2
    change ∫ ω, ⟪δ m₂ ω, S.gradSample (S.x₀ ω, S.ξ 0 m₁ ω)⟫ ∂P = 0 at hz1
    change ∫ ω, ⟪δ m₂ ω, U₀ ω⟫ ∂P = 0 at hz2
    have h1_int : Integrable (fun ω ↦ ⟪δ m₂ ω, S.gradSample (S.x₀ ω, S.ξ 0 m₁ ω)⟫) P :=
      (hδ_props m₂).1.integrable_inner (𝕜 := ℝ) (hδ_props m₁).2.1
    have h2_int : Integrable (fun ω ↦ ⟪δ m₂ ω, U₀ ω⟫) P := (hδ_props m₂).2.2.2.2.1
    have hsplit : (fun ω ↦ ⟪δ m₁ ω, δ m₂ ω⟫) =
        fun ω ↦ ⟪δ m₂ ω, S.gradSample (S.x₀ ω, S.ξ 0 m₁ ω)⟫ - ⟪δ m₂ ω, U₀ ω⟫ := by
      ext ω; rw [real_inner_comm (δ m₂ ω), ← inner_sub_right]
    rw [hsplit, integral_sub h1_int h2_int]
    exact sub_eq_zero.mpr (hz1.trans hz2.symm)
  have hsum_δ_L2 : MemLp (fun ω ↦ ∑ m : Fin M, δ m ω) 2 P :=
    memLp_finset_sum Finset.univ fun m _ ↦ (hδ_props m).1
  have hsum_δ_sq_int : Integrable (fun ω ↦ ‖∑ m : Fin M, δ m ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hsum_δ_L2.aestronglyMeasurable).mp hsum_δ_L2
  have hsum_δ_le : ∫ ω, ‖∑ m : Fin M, δ m ω‖ ^ 2 ∂P ≤ (M : ℝ) * S.σ ^ 2 := by
    have hexp : ∀ ω, ‖∑ m : Fin M, δ m ω‖ ^ 2 = (∑ m : Fin M, ‖δ m ω‖ ^ 2) +
        ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪δ m₁ ω, δ m₂ ω⟫ := fun ω ↦ by
      rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₁), real_inner_self_eq_norm_sq]
    have hdiag_int : ∀ m : Fin M, Integrable (fun ω ↦ ‖δ m ω‖ ^ 2) P := fun m ↦
      (memLp_two_iff_integrable_sq_norm (hδ_props m).1.aestronglyMeasurable).mp (hδ_props m).1
    have hcross_int : Integrable
        (fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪δ m₁ ω, δ m₂ ω⟫) P :=
      integrable_finset_sum_fun _ fun m₁ _ ↦ integrable_finset_sum_fun _ fun m₂ hm₂ ↦
        (hcross_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1
    calc ∫ ω, ‖∑ m : Fin M, δ m ω‖ ^ 2 ∂P
        = (∑ m : Fin M, ∫ ω, ‖δ m ω‖ ^ 2 ∂P) +
            ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ∫ ω, ⟪δ m₁ ω, δ m₂ ω⟫ ∂P := by
          simp_rw [hexp]
          rw [integral_add (integrable_finset_sum_fun _ fun m _ ↦ hdiag_int m) hcross_int,
            integral_finset_sum_eq _ fun m _ ↦ hdiag_int m,
            integral_finset_sum_eq _ fun m₁ _ ↦ integrable_finset_sum_fun _ fun m₂ hm₂ ↦
              (hcross_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1]
          congr 1
          exact Finset.sum_congr rfl fun m₁ _ ↦ integral_finset_sum_eq _ fun m₂ hm₂ ↦
            (hcross_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1
      _ ≤ (∑ _m : Fin M, S.σ ^ 2) + 0 := add_le_add
          (Finset.sum_le_sum fun m _ ↦ (hδ_props m).2.2.1)
          (le_of_eq (Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦
            (hcross_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).2))
      _ = (M : ℝ) * S.σ ^ 2 := by rw [add_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsum_g_L2 : MemLp (fun ω ↦ ∑ m : Fin M, S.gradSample (S.x₀ ω, S.ξ 0 m ω)) 2 P :=
    memLp_finset_sum Finset.univ fun m _ ↦ (hδ_props m).2.1
  have hsum_g_sq_int :
      Integrable (fun ω ↦ ‖∑ m : Fin M, S.gradSample (S.x₀ ω, S.ξ 0 m ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hsum_g_L2.aestronglyMeasurable).mp hsum_g_L2
  have hsum_g_sq_le : ∫ ω, ‖∑ m : Fin M, S.gradSample (S.x₀ ω, S.ξ 0 m ω)‖ ^ 2 ∂P ≤
      (M : ℝ) ^ 2 * ∫ ω, ‖U₀ ω‖ ^ 2 ∂P + (M : ℝ) * S.σ ^ 2 := by
    have hsplit : ∀ ω, ‖∑ m : Fin M, S.gradSample (S.x₀ ω, S.ξ 0 m ω)‖ ^ 2 =
        ((M : ℝ) ^ 2 * ‖U₀ ω‖ ^ 2 + ‖∑ m : Fin M, δ m ω‖ ^ 2) +
          2 * (M : ℝ) * ∑ m : Fin M, ⟪δ m ω, U₀ ω⟫ := fun ω ↦ by
      have hvec : ∑ m : Fin M, S.gradSample (S.x₀ ω, S.ξ 0 m ω) =
          (M : ℝ) • U₀ ω + ∑ m : Fin M, δ m ω := by
        have h1 : ∑ m : Fin M, S.gradSample (S.x₀ ω, S.ξ 0 m ω) =
            (∑ _m : Fin M, U₀ ω) + ∑ m : Fin M, δ m ω := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ (add_sub_cancel _ _).symm
        rw [h1, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hvec, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg M), mul_pow,
        real_inner_smul_left, real_inner_comm (∑ m : Fin M, δ m ω), sum_inner]
      ring
    have hmid_int : Integrable (fun ω ↦ ∑ m : Fin M, ⟪δ m ω, U₀ ω⟫) P :=
      integrable_finset_sum_fun _ fun m _ ↦ (hδ_props m).2.2.2.2.1
    have hmid_zero : ∫ ω, (∑ m : Fin M, ⟪δ m ω, U₀ ω⟫) ∂P = 0 := by
      rw [integral_finset_sum_eq _ fun m _ ↦ (hδ_props m).2.2.2.2.1]
      exact Finset.sum_eq_zero fun m _ ↦ (hδ_props m).2.2.2.2.2.1
    have ha : Integrable (fun ω ↦ (M : ℝ) ^ 2 * ‖U₀ ω‖ ^ 2 + ‖∑ m : Fin M, δ m ω‖ ^ 2) P :=
      (hU₀_sq_int.const_mul _).add hsum_δ_sq_int
    have hb : Integrable (fun ω ↦ 2 * (M : ℝ) * ∑ m : Fin M, ⟪δ m ω, U₀ ω⟫) P :=
      hmid_int.const_mul (2 * (M : ℝ))
    have heq_int : ∫ ω, ‖∑ m : Fin M, S.gradSample (S.x₀ ω, S.ξ 0 m ω)‖ ^ 2 ∂P =
        (M : ℝ) ^ 2 * ∫ ω, ‖U₀ ω‖ ^ 2 ∂P + ∫ ω, ‖∑ m : Fin M, δ m ω‖ ^ 2 ∂P := by
      simp_rw [hsplit]
      rw [integral_add ha hb, integral_add (hU₀_sq_int.const_mul _) hsum_δ_sq_int,
        integral_const_mul, integral_const_mul, hmid_zero, mul_zero, add_zero]
    linarith [heq_int, hsum_δ_le]
  have hdesc_pt : ∀ ω, F (S.xHat K 1 ω) - F xStar ≤
      ((F (S.x₀ ω) - F xStar) - γ * ∑ m : Fin M, ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω), U₀ ω⟫) +
        (γ ^ 2 * L / 2) * ‖∑ m : Fin M, S.gradSample (S.x₀ ω, S.ξ 0 m ω)‖ ^ 2 := fun ω ↦ by
    have hx1 : S.xHat K 1 ω - S.x₀ ω =
        -(γ • ∑ m : Fin M, S.gradSample (S.x₀ ω, S.ξ 0 m ω)) := by
      rw [S.xHat_one, sub_sub_cancel_left, Finset.smul_sum]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [hstep]
    have hd := hF_smooth.apply_le_add_inner_add_div_norm_sq (S.x₀ ω) (S.xHat K 1 ω)
    rw [hx1, inner_neg_right, real_inner_smul_right,
      real_inner_comm (∑ m : Fin M, S.gradSample (S.x₀ ω, S.ξ 0 m ω)),
      sum_inner, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow] at hd
    dsimp [U₀]; linarith
  have hlin_int : Integrable
      (fun ω ↦ ∑ m : Fin M, ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω), U₀ ω⟫) P :=
    integrable_finset_sum_fun _ fun m _ ↦ (hδ_props m).2.2.2.1
  have hlin_eq : ∫ ω, (∑ m : Fin M, ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω), U₀ ω⟫) ∂P =
      (M : ℝ) * ∫ ω, ‖U₀ ω‖ ^ 2 ∂P := by
    rw [integral_finset_sum_eq _ fun m _ ↦ (hδ_props m).2.2.2.1]
    simp_rw [(hδ_props _).2.2.2.2.2.2]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have ha_desc : Integrable
      (fun ω ↦ (F (S.x₀ ω) - F xStar) -
        γ * ∑ m : Fin M, ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω), U₀ ω⟫) P :=
    hF0_int.sub (hlin_int.const_mul γ)
  have hb_desc : Integrable
      (fun ω ↦ (γ ^ 2 * L / 2) * ‖∑ m : Fin M, S.gradSample (S.x₀ ω, S.ξ 0 m ω)‖ ^ 2) P :=
    hsum_g_sq_int.const_mul (γ ^ 2 * L / 2)
  have hab_desc : Integrable (fun ω ↦
      ((F (S.x₀ ω) - F xStar) - γ * ∑ m : Fin M, ⟪S.gradSample (S.x₀ ω, S.ξ 0 m ω), U₀ ω⟫) +
        (γ ^ 2 * L / 2) * ‖∑ m : Fin M, S.gradSample (S.x₀ ω, S.ξ 0 m ω)‖ ^ 2) P :=
    ha_desc.add hb_desc
  have hint_desc := integral_mono hF1_int hab_desc hdesc_pt
  rw [integral_add ha_desc hb_desc, integral_sub hF0_int (hlin_int.const_mul γ),
    integral_const_mul, integral_const_mul, hlin_eq] at hint_desc
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hγML_le : γ * (M : ℝ) * L ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hγ_le (by positivity : 0 ≤ 2 * (M : ℝ) * L)
    rw [div_mul_cancel₀ 1 (by positivity)] at h
    linarith
  have hcoeff_nonpos : (γ ^ 2 * L * (M : ℝ) ^ 2 / 2 - γ * (M : ℝ)) * ∫ ω, ‖U₀ ω‖ ^ 2 ∂P ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (by
        have hm := mul_le_mul_of_nonneg_left hγML_le (mul_nonneg hγ_pos.le hM_pos.le)
        nlinarith)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hsum_g_sq_le (by positivity : 0 ≤ γ ^ 2 * L / 2)]

/-- Fixed-stepsize non-convex convergence bound for `L`-smooth objectives (`0 < L`) with global
minimizer `x^*`, `G`-Lipschitz sample losses (either Fréchet differentiable or subdifferentiable),
initial expected suboptimality `𝔼[F(x_0) - F(x^*)] ≤ Δ`, `M ≤ K`, and constant stepsize
`0 < γ ≤ 1 / (2 M L)`. -/
theorem smooth_lipschitz_fixed_step_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {f : E × Ξ → ℝ} {xStar : E} {L Δ γ : ℝ} {G : ℝ≥0} {K : ℕ}
    (hF_smooth : TauCeti.HasLipschitzGrad L F S.gradF) (hL : 0 < L)
    (hF_min : IsMinOn F Set.univ xStar)
    (hf_lip : ∀ z : Ξ, LipschitzWith G (fun x ↦ f (x, z)))
    (hg_grad : ∀ (x : E) (z : Ξ),
      HasFDerivAt (fun y ↦ f (y, z)) (innerSL ℝ (S.gradSample (x, z))) x ∨
        S.gradSample (x, z) ∈ Optimization.hilbertSubdiff (fun y ↦ f (y, z)) x)
    (hΔ : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ)
    (hMK : M ≤ K) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (2 * (M : ℝ) * L))
    (hstep : ∀ w k, S.stepRule w k = γ) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖S.gradF (S.x k ω)‖ ^ 2 ∂P ≤
      4 * Δ / (γ * (K : ℝ)) + 4 * γ * L * S.σ ^ 2 +
        2 * γ ^ 2 * L ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 := by
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (NeZero.pos M)
  have hK1 : 1 ≤ K := hM1.trans hMK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hg_le : ∀ x z, ‖S.gradSample (x, z)‖ ≤ G := fun x z ↦ by
    rcases hg_grad x z with hd | hsub
    · exact norm_le_of_lipschitzWith_hasFDerivAt (hf_lip z) hd
    · exact Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith (hf_lip z) x
        (Set.mem_univ x) _ hsub
  have hLγ_le : L * γ ≤ 1 / 2 := by
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
    have h1 := mul_le_mul_of_nonneg_right hγ_le (by positivity : 0 ≤ 2 * (M : ℝ) * L)
    rw [div_mul_cancel₀ 1 (by positivity)] at h1
    nlinarith
  have hstep_ineq : ∀ k ∈ Finset.Icc 1 K,
      (γ / 4) * ∫ ω, ‖S.gradF (S.x k ω)‖ ^ 2 ∂P ≤
        (∫ ω, (F (S.xHat K k ω) - F xStar) ∂P -
          ∫ ω, (F (S.xHat K (k + 1) ω) - F xStar) ∂P) +
        (L ^ 2 * γ ^ 3 * ((M : ℝ) - 1) ^ 2 * (G : ℝ) ^ 2) / 2 +
        (L * γ ^ 2 * S.σ ^ 2) / 2 := by
    intro k hk
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    have hFk_int := integrable_smooth_sub_of_isMin hF_smooth hF_min
      (S.xHat_stronglyMeasurable hk1 hkK) (S.xHat_memLp hk1 hkK)
    have hFk1_int := integrable_smooth_sub_of_isMin hF_smooth hF_min
      (S.xHat_succ_stronglyMeasurable hk1 hkK) (S.xHat_succ_memLp hk1 hkK)
    let U : Ω → E := fun ω ↦ S.gradF (S.xHat K k ω)
    have hU_sm : StronglyMeasurable U :=
      S.gradF_stronglyMeasurable.comp_measurable (S.xHat_stronglyMeasurable hk1 hkK).measurable
    have hU_L2 : MemLp U 2 P := by
      refine (((S.xHat_memLp hk1 hkK).sub (memLp_const xStar)).norm.const_mul L).of_le
        hU_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hL.le (norm_nonneg _))]
      simpa [U, hF_smooth.grad_eq_zero_of_isMin hF_min] using
        hF_smooth.lipschitz (S.xHat K k ω) xStar
    have hind_U : ∀ m : Fin M, IndepFun (fun ω ↦ (U ω, S.x k ω, S.worker ω)) (S.ξ k m) P :=
      fun m ↦ by
        have hc := (S.indepFun_xHat_x_worker_xi hk1 hkK m).comp
          ((S.gradF_stronglyMeasurable.measurable.comp measurable_fst).prodMk measurable_snd)
          measurable_id
        simpa [U, Function.comp_def] using hc
    obtain ⟨hgU_int, hgradU_int, hgU_eq⟩ := S.integral_inner_g_eq hind_U hU_sm hU_L2
      (c := fun _ ↦ (1 : ℝ)) (B := 1) measurable_const zero_le_one (fun _ ↦ by norm_num)
    simp only [one_mul] at hgU_int hgradU_int hgU_eq
    obtain ⟨hg_sq_int, _, hg_sq_le⟩ := S.integral_norm_g_sq_le k
      (c := fun _ ↦ (1 : ℝ)) (B := 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    simp only [one_mul] at hg_sq_int hg_sq_le
    have hgradx_sq_int := integrable_norm_gradF_sq S k
    have hdesc_pt : ∀ ω, F (S.xHat K (k + 1) ω) - F xStar ≤
        ((F (S.xHat K k ω) - F xStar) - γ * ⟪S.g k ω, U ω⟫) +
          (L * γ ^ 2 / 2) * ‖S.g k ω‖ ^ 2 := fun ω ↦ by
      have hγhat : S.γHat K ω k = γ := by rw [S.γHat_def, hstep]
      have hdiff_step : S.xHat K (k + 1) ω - S.xHat K k ω = -(γ • S.g k ω) := by
        rw [S.xHat_succ_of_pos K hk1 ω, hγhat]; abel
      have hd := hF_smooth.apply_le_add_inner_add_div_norm_sq
        (S.xHat K k ω) (S.xHat K (k + 1) ω)
      rw [hdiff_step, inner_neg_right, real_inner_smul_right, real_inner_comm (S.g k ω),
        norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow] at hd
      dsimp [U] at *; linarith
    have ha_desc : Integrable (fun ω ↦ (F (S.xHat K k ω) - F xStar) - γ * ⟪S.g k ω, U ω⟫) P :=
      hFk_int.sub (hgU_int.const_mul γ)
    have hb_desc : Integrable (fun ω ↦ (L * γ ^ 2 / 2) * ‖S.g k ω‖ ^ 2) P :=
      hg_sq_int.const_mul (L * γ ^ 2 / 2)
    have hab_desc : Integrable (fun ω ↦
        ((F (S.xHat K k ω) - F xStar) - γ * ⟪S.g k ω, U ω⟫) +
          (L * γ ^ 2 / 2) * ‖S.g k ω‖ ^ 2) P := ha_desc.add hb_desc
    have hint_desc := integral_mono hFk1_int hab_desc hdesc_pt
    rw [integral_add ha_desc hb_desc, integral_sub hFk_int (hgU_int.const_mul γ),
      integral_const_mul, integral_const_mul, hgU_eq] at hint_desc
    have hpol_pt : ∀ ω, (1 / 2 : ℝ) * ‖S.gradF (S.x k ω)‖ ^ 2 -
        (L ^ 2 * γ ^ 2 * ((M : ℝ) - 1) ^ 2 * (G : ℝ) ^ 2) / 2 ≤
        ⟪S.gradF (S.x k ω), U ω⟫ := fun ω ↦ by
      have hpol := two_mul_inner_eq_norm_sq_add_sub (S.gradF (S.x k ω)) (U ω)
      have hlip_grad : ‖S.gradF (S.x k ω) - U ω‖ ^ 2 ≤ L ^ 2 * ‖S.x k ω - S.xHat K k ω‖ ^ 2 := by
        simpa [U, mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          (hF_smooth.lipschitz (S.x k ω) (S.xHat K k ω)) 2
      have herr_sq : ‖S.x k ω - S.xHat K k ω‖ ^ 2 ≤
          γ ^ 2 * ((M : ℝ) - 1) ^ 2 * (G : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_x_sub_xHat_le_of_const_step S hγ_pos.le hg_le hstep hk1 hkK ω) 2
        linarith [show (((M : ℝ) - 1) * γ * (G : ℝ)) ^ 2 =
          γ ^ 2 * ((M : ℝ) - 1) ^ 2 * (G : ℝ) ^ 2 by ring]
      linarith [mul_le_mul_of_nonneg_left herr_sq (sq_nonneg L), sq_nonneg ‖U ω‖]
    have ha_pol : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖S.gradF (S.x k ω)‖ ^ 2 -
        (L ^ 2 * γ ^ 2 * ((M : ℝ) - 1) ^ 2 * (G : ℝ) ^ 2) / 2) P :=
      (hgradx_sq_int.const_mul (1 / 2)).sub (integrable_const _)
    have hpol_int := integral_mono ha_pol hgradU_int hpol_pt
    rw [integral_sub (hgradx_sq_int.const_mul (1 / 2)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hpol_int
    rw [integral_add hgradx_sq_int (integrable_const _), integral_const, probReal_univ,
      one_smul] at hg_sq_le
    have hcoeff_grad : (L * γ ^ 2 / 2 - γ / 2) * ∫ ω, ‖S.gradF (S.x k ω)‖ ^ 2 ∂P ≤
        -(γ / 4) * ∫ ω, ‖S.gradF (S.x k ω)‖ ^ 2 ∂P :=
      mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hpol_int hγ_pos.le,
      mul_le_mul_of_nonneg_left hg_sq_le (by positivity : 0 ≤ L * γ ^ 2 / 2)]
  have hsum_steps := Finset.sum_le_sum hstep_ineq
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_Icc_sub_succ (fun k ↦ ∫ ω, (F (S.xHat K k ω) - F xStar) ∂P) K,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)] at hsum_steps
  have hcard_K : ((Finset.Icc 1 K).card : ℝ) = (K : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  simp only [Finset.sum_const, nsmul_eq_mul, hcard_K] at hsum_steps
  have hlast_nn : 0 ≤ ∫ ω, (F (S.xHat K (K + 1) ω) - F xStar) ∂P :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hF_min (Set.mem_univ _))
  have hx1_le := integral_smooth_xHat_one_sub_le S hF_smooth hL hF_min hΔ hK1 hγ_pos hγ_le hstep
  have hM1_sq : ((M : ℝ) - 1) ^ 2 ≤ (M : ℝ) ^ 2 := by
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
    nlinarith
  have hG_term_le : (K : ℝ) * ((L ^ 2 * γ ^ 3 * ((M : ℝ) - 1) ^ 2 * (G : ℝ) ^ 2) / 2) ≤
      (K : ℝ) * ((L ^ 2 * γ ^ 3 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2) / 2) := by
    nlinarith [show 0 ≤ (K : ℝ) * (L ^ 2 * γ ^ 3 * (G : ℝ) ^ 2 / 2) by positivity]
  have hMσ_le : γ ^ 2 * L * (M : ℝ) * S.σ ^ 2 / 2 ≤ γ ^ 2 * L * (K : ℝ) * S.σ ^ 2 / 2 := by
    have hMK_real : (M : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hMK
    nlinarith [show 0 ≤ γ ^ 2 * L * S.σ ^ 2 / 2 by positivity]
  have hcomb : (γ / 4) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖S.gradF (S.x k ω)‖ ^ 2 ∂P ≤
      Δ + γ ^ 2 * L * (K : ℝ) * S.σ ^ 2 +
        (K : ℝ) * (L ^ 2 * γ ^ 3 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 / 2) := by linarith
  have hmul_goal :
      ((γ / 4) * (K : ℝ)) * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖S.gradF (S.x k ω)‖ ^ 2 ∂P) ≤
      ((γ / 4) * (K : ℝ)) * (4 * Δ / (γ * (K : ℝ)) + 4 * γ * L * S.σ ^ 2 +
        2 * γ ^ 2 * L ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2) := by
    have hlhs : ((γ / 4) * (K : ℝ)) *
        ((K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖S.gradF (S.x k ω)‖ ^ 2 ∂P) =
        (γ / 4) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖S.gradF (S.x k ω)‖ ^ 2 ∂P := by
      field_simp [hK_pos.ne']
    have hrhs : ((γ / 4) * (K : ℝ)) * (4 * Δ / (γ * (K : ℝ)) + 4 * γ * L * S.σ ^ 2 +
        2 * γ ^ 2 * L ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2) =
        Δ + γ ^ 2 * L * (K : ℝ) * S.σ ^ 2 +
          (K : ℝ) * (L ^ 2 * γ ^ 3 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 / 2) := by
      field_simp [hγ_pos.ne', hK_pos.ne']; ring
    rw [hlhs, hrhs]; exact hcomb
  exact le_of_mul_le_mul_left hmul_goal (by positivity)

private theorem rpow_one_third_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]; norm_num

private theorem rpow_two_thirds_cubed {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx, show (2 / 3 : ℝ) * (3 : ℕ) = 2 by norm_num,
    Real.rpow_two]

/-- For a non-convex `L`-smooth objective `F` (`0 < L`) with global minimizer `x^*`, `G`-Lipschitz
sample losses `f(·, ξ)` (`0 < G`), positive variance parameter `0 < σ`, initial expected
suboptimality `𝔼[F(x_0) - F(x^*)] ≤ Δ`, and horizon `K ≥ M`, Asynchronous SGD with stepsize
`γ = min { 1 / (2 M L), √(Δ / (L σ^2 K)), (Δ / (L^2 M^2 G^2 K))^{1/3} }` satisfies
`(1 / K) ∑_{k=1}^K 𝔼‖∇F(x_k)‖^2 ≤ 8 (M L Δ / K + √(L Δ σ^2 / K) + (M L Δ G / K)^{2/3})`. -/
theorem smooth_lipschitz_avg_grad_sq_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {F : E → ℝ} {f : E × Ξ → ℝ} {xStar : E} {L Δ : ℝ} {G : ℝ≥0} {K : ℕ}
    (hF_smooth : TauCeti.HasLipschitzGrad L F S.gradF) (hL : 0 < L)
    (hF_min : IsMinOn F Set.univ xStar)
    (hf_lip : ∀ z : Ξ, LipschitzWith G (fun x ↦ f (x, z)))
    (hg_grad : ∀ (x : E) (z : Ξ),
      HasFDerivAt (fun y ↦ f (y, z)) (innerSL ℝ (S.gradSample (x, z))) x ∨
        S.gradSample (x, z) ∈ Optimization.hilbertSubdiff (fun y ↦ f (y, z)) x)
    (hG : 0 < G) (hσ : 0 < S.σ)
    (hΔ : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ Δ) (hMK : M ≤ K)
    (hstep : ∀ w k, S.stepRule w k =
      min (1 / (2 * (M : ℝ) * L))
        (min (Real.sqrt (Δ / (L * S.σ ^ 2 * (K : ℝ))))
          ((Δ / (L ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 * (K : ℝ))) ^ (1 / 3 : ℝ)))) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖S.gradF (S.x k ω)‖ ^ 2 ∂P ≤
      8 * ((M : ℝ) * L * Δ / (K : ℝ) +
        Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ)) +
        ((M : ℝ) * L * Δ * (G : ℝ) / (K : ℝ)) ^ (2 / 3 : ℝ)) := by
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (NeZero.pos M)
  have hK1 : 1 ≤ K := hM1.trans hMK
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hG_pos : (0 : ℝ) < (G : ℝ) := NNReal.coe_pos.mpr hG
  have hΔ_nn : 0 ≤ Δ :=
    (integral_nonneg fun ω ↦ sub_nonneg.mpr (hF_min (Set.mem_univ _))).trans hΔ
  rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
  · have hstep0 : ∀ w k, S.stepRule w k = 0 := fun w k ↦ by
      rw [hstep, ← hΔ0]; simp only [zero_div, Real.sqrt_zero]
      rw [Real.zero_rpow (by norm_num), min_self, min_eq_right (by positivity)]
    have hF0_int := integrable_smooth_sub_of_isMin hF_smooth hF_min
      S.x₀_stronglyMeasurable S.x₀_memLp
    have hgrad0_le : ∀ k, ∫ ω, ‖S.gradF (S.x k ω)‖ ^ 2 ∂P ≤ 0 := fun k ↦ by
      have heq_k : (fun ω ↦ ‖S.gradF (S.x k ω)‖ ^ 2) = fun ω ↦ ‖S.gradF (S.x 0 ω)‖ ^ 2 :=
        funext fun ω ↦ by rw [S.x_eq_x₀_of_stepRule_zero hstep0, S.x_zero]
      rw [heq_k]
      have h1 := integral_mono (integrable_norm_gradF_sq S 0) (hF0_int.const_mul (2 * L))
        fun ω ↦ by
          rw [S.x_zero]
          exact hF_smooth.norm_grad_sq_le_two_mul_sub_of_isMin hF_min (S.x₀ ω)
      rw [integral_const_mul] at h1
      have hF0_le0 : ∫ ω, (F (S.x₀ ω) - F xStar) ∂P ≤ 0 := by simpa [← hΔ0] using hΔ
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * L) hF0_le0]
    have hlhs_le0 : (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖S.gradF (S.x k ω)‖ ^ 2 ∂P ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hK_pos.le)
        (Finset.sum_nonpos fun k _ ↦ hgrad0_le k)
    exact hlhs_le0.trans (by rw [← hΔ0]; positivity)
  · set γ₁ : ℝ := 1 / (2 * (M : ℝ) * L)
    set γ₂ : ℝ := Real.sqrt (Δ / (L * S.σ ^ 2 * (K : ℝ)))
    set γ₃ : ℝ := (Δ / (L ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 * (K : ℝ))) ^ (1 / 3 : ℝ)
    set γ : ℝ := min γ₁ (min γ₂ γ₃)
    have hγ_pos : 0 < γ :=
      lt_min (by positivity) (lt_min (Real.sqrt_pos.mpr (by positivity))
        (Real.rpow_pos_of_pos (by positivity) _))
    have hγ_le₂ : γ ≤ γ₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hγ_le₃ : γ ≤ γ₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hfixed := smooth_lipschitz_fixed_step_le S hF_smooth hL hF_min hf_lip hg_grad
      hΔ hMK hγ_pos (min_le_left _ _) hstep
    set T₁ : ℝ := (M : ℝ) * L * Δ / (K : ℝ)
    set T₂ : ℝ := Real.sqrt (L * Δ * S.σ ^ 2 / (K : ℝ))
    set T₃ : ℝ := ((M : ℝ) * L * Δ * (G : ℝ) / (K : ℝ)) ^ (2 / 3 : ℝ)
    have hT₁_nn : 0 ≤ T₁ := by positivity
    have hT₂_nn : 0 ≤ T₂ := Real.sqrt_nonneg _
    have hT₃_nn : 0 ≤ T₃ := Real.rpow_nonneg (by positivity) _
    have hγ₂_id : γ₂ * L * S.σ ^ 2 = T₂ := by
      refine (sq_eq_sq₀ (by positivity) hT₂_nn).mp ?_
      calc (γ₂ * L * S.σ ^ 2) ^ 2 = γ₂ ^ 2 * (L ^ 2 * S.σ ^ 4) := by ring
        _ = (Δ / (L * S.σ ^ 2 * (K : ℝ))) * (L ^ 2 * S.σ ^ 4) := by
              rw [Real.sq_sqrt (by positivity)]
        _ = L * Δ * S.σ ^ 2 / (K : ℝ) := by field_simp [hL.ne', hσ.ne', hK_pos.ne']
        _ = T₂ ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hγ₃_cubed : γ₃ ^ 3 = Δ / (L ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 * (K : ℝ)) :=
      rpow_one_third_cubed (by positivity)
    have hT₃_cubed : T₃ ^ 3 = ((M : ℝ) * L * Δ * (G : ℝ) / (K : ℝ)) ^ 2 :=
      rpow_two_thirds_cubed (by positivity)
    have hγ₃_id : γ₃ ^ 2 * L ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 = T₃ := by
      refine (pow_left_inj₀ (by positivity) hT₃_nn (by decide : 3 ≠ 0)).mp ?_
      calc (γ₃ ^ 2 * L ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2) ^ 3
          = (γ₃ ^ 3) ^ 2 * (L ^ 6 * (M : ℝ) ^ 6 * (G : ℝ) ^ 6) := by ring
        _ = (Δ / (L ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 * (K : ℝ))) ^ 2 *
              (L ^ 6 * (M : ℝ) ^ 6 * (G : ℝ) ^ 6) := by rw [hγ₃_cubed]
        _ = ((M : ℝ) * L * Δ * (G : ℝ) / (K : ℝ)) ^ 2 := by
              field_simp [hL.ne', hM_pos.ne', hG_pos.ne', hK_pos.ne']
        _ = T₃ ^ 3 := hT₃_cubed.symm
    have hterm2 : 4 * γ * L * S.σ ^ 2 ≤ 4 * T₂ := by
      linarith [mul_le_mul_of_nonneg_right hγ_le₂ (by positivity : 0 ≤ 4 * L * S.σ ^ 2), hγ₂_id]
    have hterm3 : 2 * γ ^ 2 * L ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 ≤ 2 * T₃ := by
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ_pos.le hγ_le₃ 2)
        (by positivity : 0 ≤ 2 * L ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2), hγ₃_id]
    have hγ_def : γ = min γ₁ (min γ₂ γ₃) := rfl
    have hterm1 : 4 * Δ / (γ * (K : ℝ)) ≤ 8 * T₁ + 4 * T₂ + 4 * T₃ := by
      rcases min_choice γ₁ (min γ₂ γ₃) with hγ_eq | hγ_eq
      · rw [hγ_def, hγ_eq]
        have heq1 : 4 * Δ / (γ₁ * (K : ℝ)) = 8 * T₁ := by
          dsimp [γ₁, T₁]; field_simp [hM_pos.ne', hL.ne', hK_pos.ne']; ring
        linarith
      · rcases min_choice γ₂ γ₃ with hγ_eq' | hγ_eq'
        · rw [hγ_def, hγ_eq, hγ_eq']
          have heq2 : Δ / (γ₂ * (K : ℝ)) = T₂ := by
            refine (sq_eq_sq₀ (by positivity) hT₂_nn).mp ?_
            calc (Δ / (γ₂ * (K : ℝ))) ^ 2 = Δ ^ 2 / (γ₂ ^ 2 * (K : ℝ) ^ 2) := by ring
              _ = Δ ^ 2 / ((Δ / (L * S.σ ^ 2 * (K : ℝ))) * (K : ℝ) ^ 2) := by
                    rw [Real.sq_sqrt (by positivity)]
              _ = L * Δ * S.σ ^ 2 / (K : ℝ) := by
                    field_simp [hΔ_pos.ne', hL.ne', hσ.ne', hK_pos.ne']
              _ = T₂ ^ 2 := (Real.sq_sqrt (by positivity)).symm
          linarith [mul_div_assoc 4 Δ (γ₂ * K), heq2]
        · rw [hγ_def, hγ_eq, hγ_eq']
          have heq3 : Δ / (γ₃ * (K : ℝ)) = T₃ := by
            refine (pow_left_inj₀ (by positivity) hT₃_nn (by decide : 3 ≠ 0)).mp ?_
            calc (Δ / (γ₃ * (K : ℝ))) ^ 3 = Δ ^ 3 / (γ₃ ^ 3 * (K : ℝ) ^ 3) := by ring
              _ = Δ ^ 3 /
                    ((Δ / (L ^ 2 * (M : ℝ) ^ 2 * (G : ℝ) ^ 2 * (K : ℝ))) * (K : ℝ) ^ 3) := by
                    rw [hγ₃_cubed]
              _ = ((M : ℝ) * L * Δ * (G : ℝ) / (K : ℝ)) ^ 2 := by
                    field_simp [hΔ_pos.ne', hL.ne', hM_pos.ne', hG_pos.ne', hK_pos.ne']
              _ = T₃ ^ 3 := hT₃_cubed.symm
          linarith [mul_div_assoc 4 Δ (γ₃ * K), heq3]
    linarith [hfixed, hterm1, hterm2, hterm3]

end Papers.arxiv_2206_07638
