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

public import Papers.arxiv_2206_07638.ResidualMoments

import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Homogeneous Asynchronous SGD Model and Lemma 2

Defines the homogeneous stochastic Asynchronous SGD model `AsyncSGDModel` and proves
**Lemma 2** bounding the residual second moment
`𝔼 ‖x_k - x̂_k‖^2` in the homogeneous setting.

## Main declarations

- `Papers.arxiv_2206_07638.AsyncSGDModel`
- `Papers.arxiv_2206_07638.expect_norm_asyncSGDIter_sub_virtualIter_sq_le` (Lemma 2)

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Appendix B, Lemma 2 (, lines 592–595):
  `expect_norm_asyncSGDIter_sub_virtualIter_sq_le`.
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

/-- Homogeneous stochastic Asynchronous SGD model (Sections 2–4): all `M` workers sample from a
common data distribution `D` with unbiased gradient `gradF : E → E` and variance `σ^2`. -/
structure AsyncSGDModel (Ω Ξ E : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : ℕ) [NeZero M] where
  /-- Worker arrival schedule `m_k(ω)`. -/
  worker : Ω → ℕ → Fin M
  /-- Stepsize rule `γ_k = stepRule (worker ω) k`, depending only on the delay/worker schedule. -/
  stepRule : (ℕ → Fin M) → ℕ → ℝ
  /-- Uniform upper bound on `stepRule` (`0 ≤ stepRule w k ≤ stepBound`). -/
  stepBound : ℝ
  /-- Initial iterate `x_0(ω)`. -/
  x₀ : Ω → E
  /-- Per-dispatch stochastic data draws `ξ_j^m(ω)`. -/
  ξ : ℕ → Fin M → Ω → Ξ
  /-- Homogeneous stochastic gradient oracle `(x, z) ↦ ∇f(x; z)`. -/
  gradSample : E × Ξ → E
  /-- Population objective gradient `∇F(x)`. -/
  gradF : E → E
  /-- Variance parameter `σ ≥ 0`. -/
  σ : ℝ
  /-- Linear growth constant ensuring `L²`-integrability of all finite-horizon iterates. -/
  lipBound : ℝ
  worker_measurable : Measurable worker
  stepRule_measurable : ∀ k, Measurable (fun w : ℕ → Fin M ↦ stepRule w k)
  stepRule_nonneg : ∀ w k, 0 ≤ stepRule w k
  stepRule_le : ∀ w k, stepRule w k ≤ stepBound
  x₀_stronglyMeasurable : StronglyMeasurable x₀
  x₀_memLp : MemLp x₀ 2 P
  ξ_measurable : ∀ j m, Measurable (ξ j m)
  delay_indep : IsDelayIndependent P worker x₀ ξ
  gradSample_stronglyMeasurable : StronglyMeasurable gradSample
  gradF_stronglyMeasurable : StronglyMeasurable gradF
  σ_nonneg : 0 ≤ σ
  lipBound_nonneg : 0 ≤ lipBound
  gradF_norm_le : ∀ x, ‖gradF x‖ ≤ lipBound * (1 + ‖x‖)
  gradSample_slice_integrable : ∀ j m x,
    Integrable (fun z ↦ gradSample (x, z)) (P.map (ξ j m))
  gradSample_unbiased : ∀ j m x,
    ∫ z, gradSample (x, z) ∂(P.map (ξ j m)) = gradF x
  gradSample_variance_le : ∀ j m x,
    Integrable (fun z ↦ ‖gradSample (x, z) - gradF x‖ ^ 2) (P.map (ξ j m)) ∧
      ∫ z, ‖gradSample (x, z) - gradF x‖ ^ 2 ∂(P.map (ξ j m)) ≤ σ ^ 2

namespace AsyncSGDModel

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]

/-- View a homogeneous `AsyncSGDModel` as a `HeteroAsyncSGDModel` with identical local
objectives `gradFm m = gradF`. -/
@[expose] def toHetero (S : AsyncSGDModel Ω Ξ E P M) : HeteroAsyncSGDModel Ω Ξ E P M where
  worker := S.worker
  stepRule := S.stepRule
  stepBound := S.stepBound
  x₀ := S.x₀
  ξ := S.ξ
  gradSample := fun _ pz ↦ S.gradSample pz
  gradFm := fun _ pt ↦ S.gradF pt
  σ := S.σ
  lipBound := S.lipBound
  worker_measurable := S.worker_measurable
  stepRule_measurable := S.stepRule_measurable
  stepRule_nonneg := S.stepRule_nonneg
  stepRule_le := S.stepRule_le
  x₀_stronglyMeasurable := S.x₀_stronglyMeasurable
  x₀_memLp := S.x₀_memLp
  ξ_measurable := S.ξ_measurable
  delay_indep := S.delay_indep
  gradSample_stronglyMeasurable := fun _ ↦ S.gradSample_stronglyMeasurable
  gradFm_stronglyMeasurable := fun _ ↦ S.gradF_stronglyMeasurable
  σ_nonneg := S.σ_nonneg
  lipBound_nonneg := S.lipBound_nonneg
  gradFm_norm_le := fun _ x ↦ S.gradF_norm_le x
  gradSample_slice_integrable := S.gradSample_slice_integrable
  gradSample_unbiased := S.gradSample_unbiased
  gradSample_variance_le := S.gradSample_variance_le

/-- Sample-wise stepsize `γ_k(ω) = stepRule (worker ω) k`. -/
@[expose] def γ (S : AsyncSGDModel Ω Ξ E P M) (ω : Ω) (k : ℕ) : ℝ := S.toHetero.γ ω k

/-- Sample-wise future stepsize `γ̂_k(ω) = γ_{next(k + 1, m_k)}(ω)` at horizon `K`. -/
@[expose] noncomputable def γHat (S : AsyncSGDModel Ω Ξ E P M) (K : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
  S.toHetero.γHat K ω k

/-- Actual iterate `x_k(ω)` generated by Algorithm 1. -/
@[expose] def x (S : AsyncSGDModel Ω Ξ E P M) (k : ℕ) (ω : Ω) : E := S.toHetero.x k ω

/-- Virtual iterate `x̂_k(ω)` at horizon `K` from `\eqref{eq:def-xhat}`. -/
@[expose] noncomputable def xHat (S : AsyncSGDModel Ω Ξ E P M) (K k : ℕ) (ω : Ω) : E :=
  S.toHetero.xHat K k ω

/-- Stochastic gradient `g_k(ω) = ∇f(x_k; ξ_k^{m_k})` evaluated at step `k`. -/
@[expose] def g (S : AsyncSGDModel Ω Ξ E P M) (k : ℕ) (ω : Ω) : E := S.toHetero.g k ω

theorem toHetero_oracle (S : AsyncSGDModel Ω Ξ E P M) (ω : Ω) (j : ℕ) (m : Fin M) (pt : E) :
    S.toHetero.oracle ω j m pt = S.gradSample (pt, S.ξ j m ω) :=
  S.toHetero.oracle_def ω j m pt

theorem γ_def (S : AsyncSGDModel Ω Ξ E P M) (ω : Ω) (k : ℕ) :
    S.γ ω k = S.stepRule (S.worker ω) k :=
  S.toHetero.γ_def ω k

theorem γHat_def (S : AsyncSGDModel Ω Ξ E P M) (K : ℕ) (ω : Ω) (k : ℕ) :
    S.γHat K ω k = S.stepRule (S.worker ω) (nextIter (S.worker ω) K (k + 1) (S.worker ω k)) := by
  unfold γHat
  rw [S.toHetero.γHat_def, S.toHetero.γ_def]
  rfl

theorem x_def (S : AsyncSGDModel Ω Ξ E P M) (k : ℕ) (ω : Ω) :
    S.x k ω = asyncSGDIter (S.worker ω) (S.stepRule (S.worker ω)) (S.toHetero.oracle ω)
      (S.x₀ ω) k := by
  unfold x
  rw [S.toHetero.x_def]
  have hγ : S.toHetero.γ ω = S.stepRule (S.worker ω) := funext (S.toHetero.γ_def ω)
  rw [hγ]; rfl

theorem xHat_def (S : AsyncSGDModel Ω Ξ E P M) (K k : ℕ) (ω : Ω) :
    S.xHat K k ω = virtualIter (S.worker ω) K (S.stepRule (S.worker ω)) (S.toHetero.oracle ω)
      (S.x₀ ω) k := by
  unfold xHat
  rw [S.toHetero.xHat_def]
  have hγ : S.toHetero.γ ω = S.stepRule (S.worker ω) := funext (S.toHetero.γ_def ω)
  rw [hγ]; rfl

theorem g_def (S : AsyncSGDModel Ω Ξ E P M) (k : ℕ) (ω : Ω) :
    S.g k ω = S.gradSample (S.x k ω, S.ξ k (S.worker ω k) ω) :=
  S.toHetero.g_def k ω

@[simp]
theorem x_zero (S : AsyncSGDModel Ω Ξ E P M) (ω : Ω) : S.x 0 ω = S.x₀ ω :=
  S.toHetero.x_zero ω

theorem xHat_one (S : AsyncSGDModel Ω Ξ E P M) (K : ℕ) (ω : Ω) :
    S.xHat K 1 ω =
      S.x₀ ω - ∑ m : Fin M,
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K 1 m) •
          S.gradSample (S.x₀ ω, S.ξ 0 m ω) := by
  rw [S.xHat_def, virtualIter_one]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by rw [S.toHetero_oracle]

theorem xHat_succ_of_pos (S : AsyncSGDModel Ω Ξ E P M) (K : ℕ) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    S.xHat K (k + 1) ω = S.xHat K k ω - S.γHat K ω k • S.g k ω := by
  rw [S.xHat_def, virtualIter_succ_of_pos _ _ _ _ _ hk, ← S.xHat_def, hatStepSize_def,
    ← S.γHat_def, S.toHetero_oracle, ← S.x_def, ← S.g_def]

theorem x_stronglyMeasurable (S : AsyncSGDModel Ω Ξ E P M) (k : ℕ) :
    StronglyMeasurable (S.x k) :=
  S.toHetero.x_stronglyMeasurable k

theorem x_measurable (S : AsyncSGDModel Ω Ξ E P M) (k : ℕ) : Measurable (S.x k) :=
  S.toHetero.x_measurable k

theorem x_memLp (S : AsyncSGDModel Ω Ξ E P M) (k : ℕ) : MemLp (S.x k) 2 P :=
  S.toHetero.x_memLp k

theorem xHat_stronglyMeasurable (S : AsyncSGDModel Ω Ξ E P M) {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    StronglyMeasurable (S.xHat K k) :=
  S.toHetero.xHat_stronglyMeasurable hk1 hkK

theorem xHat_memLp (S : AsyncSGDModel Ω Ξ E P M) {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    MemLp (S.xHat K k) 2 P :=
  S.toHetero.xHat_memLp hk1 hkK

theorem g_stronglyMeasurable (S : AsyncSGDModel Ω Ξ E P M) (k : ℕ) :
    StronglyMeasurable (S.g k) :=
  S.toHetero.g_stronglyMeasurable k

theorem g_memLp (S : AsyncSGDModel Ω Ξ E P M) (k : ℕ) : MemLp (S.g k) 2 P :=
  S.toHetero.g_memLp k

theorem integral_inner_g_eq (S : AsyncSGDModel Ω Ξ E P M)
    {k : ℕ} {U : Ω → E} {c : (ℕ → Fin M) → ℝ} {B : ℝ}
    (hind : ∀ m : Fin M, IndepFun (fun ω ↦ (U ω, S.x k ω, S.worker ω)) (S.ξ k m) P)
    (hU_sm : StronglyMeasurable U) (hU_L2 : MemLp U 2 P)
    (hc_m : Measurable c) (hB : 0 ≤ B) (hc_abs : ∀ w, |c w| ≤ B) :
    Integrable (fun ω ↦ c (S.worker ω) * ⟪S.g k ω, U ω⟫) P ∧
      Integrable (fun ω ↦ c (S.worker ω) * ⟪S.gradF (S.x k ω), U ω⟫) P ∧
      ∫ ω, c (S.worker ω) * ⟪S.g k ω, U ω⟫ ∂P =
        ∫ ω, c (S.worker ω) * ⟪S.gradF (S.x k ω), U ω⟫ ∂P :=
  S.toHetero.integral_inner_g_eq hind hU_sm hU_L2 hc_m hB hc_abs

theorem integral_norm_g_sq_le (S : AsyncSGDModel Ω Ξ E P M)
    (k : ℕ) {c : (ℕ → Fin M) → ℝ} {B : ℝ}
    (hc_m : Measurable c) (hc_nn : ∀ w, 0 ≤ c w) (hc_le : ∀ w, c w ≤ B) :
    Integrable (fun ω ↦ c (S.worker ω) * ‖S.g k ω‖ ^ 2) P ∧
      Integrable (fun ω ↦ c (S.worker ω) * (‖S.gradF (S.x k ω)‖ ^ 2 + S.σ ^ 2)) P ∧
      ∫ ω, c (S.worker ω) * ‖S.g k ω‖ ^ 2 ∂P ≤
        ∫ ω, c (S.worker ω) * (‖S.gradF (S.x k ω)‖ ^ 2 + S.σ ^ 2) ∂P :=
  S.toHetero.integral_norm_g_sq_le k hc_m hc_nn hc_le

end AsyncSGDModel

/-- **Lemma 2**: in the homogeneous stochastic setting, for
every `1 ≤ k ≤ K`,
`𝔼 ‖x_k - x̂_k‖^2 ≤ 2 𝔼 [ ∑_{m ≠ m_k} γ_{next(k, m)}^2`
`(σ^2 + (M - 1) ‖∇F(x_{prev(k, m)})‖^2) ]`. -/
theorem expect_norm_asyncSGDIter_sub_virtualIter_sq_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : AsyncSGDModel Ω Ξ E P M)
    {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    Integrable (fun ω ↦ ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
        (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P ∧
    ∫ ω, ‖S.x k ω - S.xHat K k ω‖ ^ 2 ∂P ≤
      2 * ∫ ω, ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
  classical
  let H := S.toHetero
  have hdiff_L2 : MemLp (fun ω ↦ S.x k ω - S.xHat K k ω) 2 P :=
    (S.x_memLp k).sub (S.xHat_memLp hk1 hkK)
  have hdiff_sm : StronglyMeasurable (fun ω ↦ S.x k ω - S.xHat K k ω) :=
    (S.x_stronglyMeasurable k).sub (S.xHat_stronglyMeasurable hk1 hkK)
  have hdiff_sq_int : Integrable (fun ω ↦ ‖S.x k ω - S.xHat K k ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hdiff_sm.aestronglyMeasurable).mp hdiff_L2
  obtain ⟨hnoise_int, hσ_sum_int, hnoise_le⟩ :=
    H.integral_norm_sum_inflight_noise_sq_le (K := K) hk1
  have hgradF_term_int : ∀ m : Fin M,
      Integrable (fun ω ↦
        (if S.worker ω k ≠ m
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P := by
    intro m
    have hsplit : (fun ω ↦
        (if S.worker ω k ≠ m
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) =
        fun ω ↦ ∑ p ∈ Finset.range k,
          (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            (((M : ℝ) - 1) * ‖S.gradF (S.x p ω)‖ ^ 2) := by
      ext ω
      have hp_lt := prevIter_lt (S.worker ω) hk1 m
      rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m <;> simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hp_lt) hnot
    rw [hsplit]
    refine integrable_finset_sum_fun _ fun p _ ↦ ?_
    have hgp_L2 := H.gradFm_x_memLp m p
    have hgp_sq_int : Integrable (fun ω ↦ ‖S.gradF (S.x p ω)‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        (S.gradF_stronglyMeasurable.comp_measurable (S.x_measurable p)).aestronglyMeasurable).mp
        hgp_L2
    have hcoeff_m : Measurable (fun ω ↦
        if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) := by
      refine Measurable.ite ?_
        ((continuous_pow 2).measurable.comp
          ((H.stepRule_nextIter_measurable K k m).comp S.worker_measurable)) measurable_const
      exact (measurableSet_eq_fun (H.worker_apply_measurable k) measurable_const).compl.inter
        (measurableSet_eq_fun (H.prevIter_measurable k m) measurable_const)
    have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := by
      have hM : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos M))
      linarith
    have hdom_int : Integrable (fun ω ↦
        S.stepBound ^ 2 * (((M : ℝ) - 1) * ‖S.gradF (S.x p ω)‖ ^ 2)) P :=
      (hgp_sq_int.const_mul ((M : ℝ) - 1)).const_mul (S.stepBound ^ 2)
    refine hdom_int.mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact (hcoeff_m.mul (measurable_const.mul
        ((continuous_pow 2).measurable.comp
          (S.gradF_stronglyMeasurable.comp_measurable
            (S.x_measurable p)).norm.measurable))).aestronglyMeasurable
    · have hc_nn : 0 ≤ (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) := by
        split_ifs <;> positivity
      have hc_le : (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) ≤
          S.stepBound ^ 2 := by
        split_ifs
        · exact pow_le_pow_left₀ (S.stepRule_nonneg _ _) (S.stepRule_le _ _) 2
        · positivity
      have hinner_nn : 0 ≤ ((M : ℝ) - 1) * ‖S.gradF (S.x p ω)‖ ^ 2 := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg hc_nn hinner_nn)]
      exact mul_le_mul_of_nonneg_right hc_le hinner_nn
  have hrhs_split : (fun ω ↦ ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
        (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) =
      fun ω ↦
        (∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2) +
        ∑ m : Fin M,
          (if S.worker ω k ≠ m
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) := by
    ext ω
    have hsplit_sum : ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) =
        (∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2) +
        (∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ mul_add _ _ _
    rw [hsplit_sum]
    congr 1
    have h1 : ∑ m : Fin M,
        (if S.worker ω k ≠ m
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) =
        ∑ m : Fin M,
          if S.worker ω k ≠ m then
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
              (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)
          else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> ring
    rw [h1, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) =
        Finset.univ.erase (S.worker ω k) := by
      ext m; simp [ne_comm]
    rw [hfilt]
  have hrhs_int : Integrable (fun ω ↦ ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
        (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) P := by
    rw [hrhs_split]
    exact hσ_sum_int.add (integrable_finset_sum_fun _ fun m _ ↦ hgradF_term_int m)
  refine ⟨hrhs_int, ?_⟩
  have hpt : ∀ ω, ‖S.x k ω - S.xHat K k ω‖ ^ 2 ≤
      2 * ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradF (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2 +
      2 * ∑ m : Fin M,
        (if S.worker ω k ≠ m
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) := by
    intro ω
    have hdiff := asyncSGDIter_sub_virtualIter (S.worker ω) (S.stepRule (S.worker ω))
      (H.oracle ω) (S.x₀ ω) hk1 hkK
    rw [S.x_def, S.xHat_def, hdiff]
    have hdecomp : ∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          H.oracle ω (prevIter (S.worker ω) k m) m
            (asyncSGDIter (S.worker ω) (S.stepRule (S.worker ω)) (H.oracle ω) (S.x₀ ω)
              (prevIter (S.worker ω) k m)) =
        (∑ m ∈ Finset.univ.erase (S.worker ω k),
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
            (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
                S.ξ (prevIter (S.worker ω) k m) m ω) -
              S.gradF (S.x (prevIter (S.worker ω) k m) ω))) +
        (∑ m ∈ Finset.univ.erase (S.worker ω k),
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
            S.gradF (S.x (prevIter (S.worker ω) k m) ω)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← smul_add, sub_add_cancel, H.oracle_def, ← S.x_def]
      rfl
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
    have hfilter_eq :
        ((M : ℝ) - 1) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
          ‖S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
            S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 =
        ∑ m : Fin M,
          (if S.worker ω k ≠ m
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) := by
      have h1 : ∑ m : Fin M,
          (if S.worker ω k ≠ m
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            (((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) =
          ∑ m : Fin M,
            if S.worker ω k ≠ m then
              ((M : ℝ) - 1) *
                ‖S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
                  S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2
            else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs
        · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
        · ring
      rw [h1, Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) =
          Finset.univ.erase (S.worker ω k) := by
        ext m; simp [ne_comm]
      rw [hfilt]
    linarith [hyoung, hcs, hfilter_eq]
  have hf_sum_int := integrable_finset_sum_fun Finset.univ fun m _ ↦ hgradF_term_int m
  change Integrable (fun ω ↦
      ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradF (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2) P at hnoise_int
  change Integrable (fun ω ↦ ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2) P at hσ_sum_int
  change ∫ ω, ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
      S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
        (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
            S.ξ (prevIter (S.worker ω) k m) m ω) -
          S.gradF (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2 ∂P ≤
    ∫ ω, ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2 ∂P at hnoise_le
  calc ∫ ω, ‖S.x k ω - S.xHat K k ω‖ ^ 2 ∂P
      ≤ ∫ ω, (2 * ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
            S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
              (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
                  S.ξ (prevIter (S.worker ω) k m) m ω) -
                S.gradF (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2 +
          2 * ∑ m : Fin M,
            (if S.worker ω k ≠ m
              then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
              (((M : ℝ) - 1) *
                ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2)) ∂P :=
        integral_mono hdiff_sq_int ((hnoise_int.const_mul 2).add (hf_sum_int.const_mul 2)) hpt
    _ = 2 * ∫ ω, ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
            S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
              (S.gradSample (S.x (prevIter (S.worker ω) k m) ω,
                  S.ξ (prevIter (S.worker ω) k m) m ω) -
                S.gradF (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2 ∂P +
          2 * ∫ ω, ∑ m : Fin M,
            (if S.worker ω k ≠ m
              then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
              (((M : ℝ) - 1) *
                ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
        rw [integral_add (hnoise_int.const_mul 2) (hf_sum_int.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * ∫ ω, ∑ m ∈ Finset.univ.erase (S.worker ω k),
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2 ∂P +
          2 * ∫ ω, ∑ m : Fin M,
            (if S.worker ω k ≠ m
              then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
              (((M : ℝ) - 1) *
                ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
        linarith [hnoise_le]
    _ = 2 * ∫ ω, ∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            (S.σ ^ 2 + ((M : ℝ) - 1) * ‖S.gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2) ∂P := by
        rw [hrhs_split, integral_add hσ_sum_int hf_sum_int, mul_add]

end Papers.arxiv_2206_07638
