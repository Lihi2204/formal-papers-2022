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

public import Papers.arxiv_2206_07638.StochasticMoments

import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Residual Second-Moment Bound (Lemma 9)

Martingale-difference variance orthogonality for in-flight stochastic gradients and **Lemma 9**
bounding `𝔼 ‖x_k - x̂_k‖^2` in the
data-heterogeneous setting.

## Main declarations

- **In-flight noise orthogonality**:
  `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.integral_norm_sum_inflight_noise_sq_le`.
- **Lemma 9**:
  `Papers.arxiv_2206_07638.expect_norm_heteroAsyncSGDIter_sub_virtualIter_sq_le`.

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Appendix E, Lemma 9 (, lines 1218–1222):
  `expect_norm_heteroAsyncSGDIter_sub_virtualIter_sq_le`.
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
  have hsm : StronglyMeasurable (fun a ↦ c a • f a) := hc_m.stronglyMeasurable.smul hf_sm
  refine (hf_L2.const_smul B).of_le hsm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hB]
  exact mul_le_mul_of_nonneg_right (hc_abs a) (norm_nonneg _)

/-- Reverse local-gradient bound from `HasBoundedHeterogeneity`:
`‖∇F_m(x)‖^2 ≤ 2 * (‖∇F(x)‖^2 + ζ^2)` for every worker `m` and point `x`. -/
theorem norm_local_grad_sq_le_two_mul_add {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℕ} {gradFm : Fin M → E → E} {gradF : E → E} {ζ : ℝ}
    (hhet : HasBoundedHeterogeneity gradFm gradF ζ) (m : Fin M) (x : E) :
    ‖gradFm m x‖ ^ 2 ≤ 2 * (‖gradF x‖ ^ 2 + ζ ^ 2) := by
  rw [hasBoundedHeterogeneity_iff] at hhet
  have h1 := norm_add_sq_le_two (gradF x) (gradFm m x - gradF x)
  have heq : gradF x + (gradFm m x - gradF x) = gradFm m x := add_sub_cancel _ _
  rw [heq] at h1
  linarith [h1, hhet.2.2 m x]

/-! ### 1. Martingale-difference orthogonality of in-flight noise -/

namespace HeteroAsyncSGDModel

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]

/-- Conditional independence of a delayed stochastic gradient sample at `(j₁, m₁)` together
with `x q` and `worker` from `ξ j₂ m₂` whenever `(j₂, m₂) ∉ usedSlots w p ∪ usedSlots w q` and
`(j₂, m₂) ≠ (j₁, m₁)` on `{w | cond w}`. -/
theorem indepFun_ite_gradSample_x_worker_xi (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {cond : (ℕ → Fin M) → Prop} [DecidablePred cond] (hcond_m : MeasurableSet {w | cond w})
    {p q j₁ j₂ : ℕ} {m₁ m₂ : Fin M}
    (hdisj : ∀ w, cond w →
      (j₂, m₂) ∉ usedSlots w p ∧ (j₂, m₂) ∉ usedSlots w q ∧ (j₂, m₂) ≠ (j₁, m₁)) :
    IndepFun
      (fun ω ↦
        (if cond (S.worker ω) then S.gradSample m₁ (S.x p ω, S.ξ j₁ m₁ ω) else S.x₀ ω,
         if cond (S.worker ω) then S.x q ω else S.x₀ ω,
         S.worker ω))
      (S.ξ j₂ m₂) P := by
  classical
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let z₀ : Ξ := S.ξ 0 ⟨0, NeZero.pos M⟩ (Classical.choice hne)
  let N : ℕ := max (max p q) (j₁ + 1)
  let I : Finset (ℕ × Fin M) := ((Finset.range N) ×ˢ Finset.univ).erase (j₂, m₂)
  have hnot : (j₂, m₂) ∉ I := Finset.notMem_erase _ _
  obtain ⟨clamp, hclamp_x₀, heval_m⟩ := S.evalIterOnSlots_bundle_measurable I z₀
  have hw_m : Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦ b.2.1) :=
    measurable_fst.comp measurable_snd
  have hz_j1m1 : Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
      if hpm : (j₁, m₁) ∈ I then b.2.2 ⟨(j₁, m₁), hpm⟩ else z₀) := by
    by_cases hpm : (j₁, m₁) ∈ I
    · have hfn : (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
          if h : (j₁, m₁) ∈ I then b.2.2 ⟨(j₁, m₁), h⟩ else z₀) =
          fun b ↦ b.2.2 ⟨(j₁, m₁), hpm⟩ := by
        ext b; simp [hpm]
      rw [hfn]
      exact (measurable_pi_apply (⟨(j₁, m₁), hpm⟩ : I)).comp (measurable_snd.comp measurable_snd)
    · have hfn : (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
          if h : (j₁, m₁) ∈ I then b.2.2 ⟨(j₁, m₁), h⟩ else z₀) = fun _ ↦ z₀ := by
        ext b; simp [hpm]
      rw [hfn]; exact measurable_const
  let Φ : E × (ℕ → Fin M) × (∀ _r : I, Ξ) → E × E × (ℕ → Fin M) := fun b ↦
    (if cond b.2.1 then
        S.gradSample m₁
          (S.evalIterOnSlots (clamp b.1) b.2.1
            (fun pm ↦ if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) p,
           if hpm : (j₁, m₁) ∈ I then b.2.2 ⟨(j₁, m₁), hpm⟩ else z₀)
      else
        S.evalIterOnSlots (clamp b.1) b.2.1
          (fun pm ↦ if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) 0,
     if cond b.2.1 then
        S.evalIterOnSlots (clamp b.1) b.2.1
          (fun pm ↦ if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) q
      else
        S.evalIterOnSlots (clamp b.1) b.2.1
          (fun pm ↦ if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) 0,
     b.2.1)
  have hΦ_m : Measurable Φ := by
    have hc_set : MeasurableSet {b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) | cond b.2.1} :=
      hw_m hcond_m
    have hg_m : Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
        S.gradSample m₁
          (S.evalIterOnSlots (clamp b.1) b.2.1
            (fun pm ↦ if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) p,
           if hpm : (j₁, m₁) ∈ I then b.2.2 ⟨(j₁, m₁), hpm⟩ else z₀)) :=
      (S.gradSample_measurable m₁).comp ((heval_m p).prodMk hz_j1m1)
    exact (Measurable.ite hc_set hg_m (heval_m 0)).prodMk
      ((Measurable.ite hc_set (heval_m q) (heval_m 0)).prodMk hw_m)
  have hind := (S.indepFun_slots_of_notMem hnot).comp hΦ_m measurable_id
  have hx0_eval : ∀ ω, S.x₀ ω =
      S.evalIterOnSlots (S.x₀ ω) (S.worker ω)
        (fun pm ↦ if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀) 0 := fun ω ↦
    (S.x_zero ω).symm.trans
      (S.x_eq_evalIterOnSlots z₀ fun pm hpm ↦
        absurd (fst_lt_of_mem_usedSlots (S.worker ω) hpm) (by omega))
  have heq : (fun ω ↦
        (if cond (S.worker ω) then S.gradSample m₁ (S.x p ω, S.ξ j₁ m₁ ω) else S.x₀ ω,
         if cond (S.worker ω) then S.x q ω else S.x₀ ω,
         S.worker ω)) =
      (Φ ∘ fun ω ↦ (S.x₀ ω, S.worker ω, fun r : I ↦ S.ξ r.1.1 r.1.2 ω)) := by
    funext ω
    simp only [Function.comp_apply, Φ, hclamp_x₀, Prod.mk.injEq, and_true]
    refine ⟨?_, ?_⟩
    · by_cases hc : cond (S.worker ω)
      · have hxp : S.x p ω =
            S.evalIterOnSlots (S.x₀ ω) (S.worker ω)
              (fun pm ↦ if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀) p := by
          refine S.x_eq_evalIterOnSlots z₀ fun pm hpm ↦ Finset.mem_erase.mpr ⟨?_, ?_⟩
          · rintro rfl; exact (hdisj (S.worker ω) hc).1 hpm
          · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
              (lt_of_lt_of_le (fst_lt_of_mem_usedSlots (S.worker ω) hpm)
                (le_trans (le_max_left _ _) (le_max_left _ _))),
              Finset.mem_univ _⟩
        have hj1_mem : (j₁, m₁) ∈ I := by
          refine Finset.mem_erase.mpr ⟨(hdisj (S.worker ω) hc).2.2.symm, ?_⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
            (lt_of_lt_of_le (Nat.lt_succ_self j₁) (le_max_right _ _)), Finset.mem_univ _⟩
        simp only [hc, ↓reduceIte, hj1_mem, ↓reduceDIte]
        rw [hxp]; rfl
      · simp only [hc, ↓reduceIte]
        exact hx0_eval ω
    · split_ifs with hc
      · refine S.x_eq_evalIterOnSlots z₀ fun pm hpm ↦ Finset.mem_erase.mpr ⟨?_, ?_⟩
        · rintro rfl; exact (hdisj (S.worker ω) hc).2.1 hpm
        · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
            (lt_of_lt_of_le (fst_lt_of_mem_usedSlots (S.worker ω) hpm)
              (le_trans (le_max_right _ _) (le_max_left _ _))),
            Finset.mem_univ _⟩
      · exact hx0_eval ω
  rw [heq]
  exact hind

/-- Conditional independence of `(if cond (worker ω) then gradFm m₁ (x p ω) else x₀ ω,`
`if cond (worker ω) then x q ω else x₀ ω, worker ω)` from `ξ j₂ m₂` whenever
`(j₂, m₂) ∉ usedSlots w p ∪ usedSlots w q` on `{w | cond w}`. -/
theorem indepFun_ite_gradFm_x_worker_xi (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {cond : (ℕ → Fin M) → Prop} [DecidablePred cond] (hcond_m : MeasurableSet {w | cond w})
    {p q j₂ : ℕ} (m₁ m₂ : Fin M)
    (hdisj : ∀ w, cond w → (j₂, m₂) ∉ usedSlots w p ∧ (j₂, m₂) ∉ usedSlots w q) :
    IndepFun
      (fun ω ↦
        (if cond (S.worker ω) then S.gradFm m₁ (S.x p ω) else S.x₀ ω,
         if cond (S.worker ω) then S.x q ω else S.x₀ ω,
         S.worker ω))
      (S.ξ j₂ m₂) P := by
  classical
  have hind := S.indepFun_ite_x_pair_worker_xi hcond_m hdisj
  have hc_set : MeasurableSet {t : E × E × (ℕ → Fin M) | cond t.2.2} :=
    (measurable_snd.comp measurable_snd) hcond_m
  let Ψ : E × E × (ℕ → Fin M) → E × E × (ℕ → Fin M) := fun t ↦
    (if cond t.2.2 then S.gradFm m₁ t.1 else t.1, t.2.1, t.2.2)
  have hΨ_m : Measurable Ψ :=
    (Measurable.ite hc_set ((S.gradFm_measurable m₁).comp measurable_fst) measurable_fst).prodMk
      measurable_snd
  have heq : (fun ω ↦
        (if cond (S.worker ω) then S.gradFm m₁ (S.x p ω) else S.x₀ ω,
         if cond (S.worker ω) then S.x q ω else S.x₀ ω,
         S.worker ω)) =
      (Ψ ∘ fun ω ↦
        (if cond (S.worker ω) then S.x p ω else S.x₀ ω,
         if cond (S.worker ω) then S.x q ω else S.x₀ ω,
         S.worker ω)) := by
    funext ω
    simp only [Function.comp_apply, Ψ, Prod.mk.injEq, and_true]
    split_ifs <;> rfl
  rw [heq]
  exact hind.comp hΨ_m measurable_id

omit [NeZero M] in
private theorem inFlight_slot_disjoint_of_le {w : ℕ → Fin M} {k : ℕ}
    {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂)
    (hle : prevIter w k m₁ ≤ prevIter w k m₂) :
    (prevIter w k m₂, m₂) ∉ usedSlots w (prevIter w k m₁) ∧
      (prevIter w k m₂, m₂) ∉ usedSlots w (prevIter w k m₂) ∧
      (prevIter w k m₂, m₂) ≠ (prevIter w k m₁, m₁) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    have hlt := fst_lt_of_mem_usedSlots w hmem
    omega
  · intro hmem
    have hlt := fst_lt_of_mem_usedSlots w hmem
    omega
  · intro heq
    exact hne (congrArg Prod.snd heq).symm

/-- Orthogonal variance bound for the sum of in-flight stochastic gradient noise terms at
iteration `k` (`1 ≤ k ≤ K`). -/
theorem integral_norm_sum_inflight_noise_sq_le (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {K k : ℕ} (hk1 : 1 ≤ k) :
    Integrable (fun ω ↦
      ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample m (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradFm m (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2) P ∧
    Integrable (fun ω ↦ ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2) P ∧
    ∫ ω, ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
      S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
        (S.gradSample m (S.x (prevIter (S.worker ω) k m) ω,
            S.ξ (prevIter (S.worker ω) k m) m ω) -
          S.gradFm m (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2 ∂P ≤
      ∫ ω, ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2 ∂P := by
  classical
  let θ : Fin M → Ω → E := fun m ω ↦
    (if S.worker ω k ≠ m then S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) else 0) •
      (S.gradSample m (S.x (prevIter (S.worker ω) k m) ω,
          S.ξ (prevIter (S.worker ω) k m) m ω) -
        S.gradFm m (S.x (prevIter (S.worker ω) k m) ω))
  have hθ_L2 : ∀ m : Fin M, MemLp (θ m) 2 P := by
    intro m
    have hfn : θ m = fun ω ↦ ∑ p ∈ Finset.range k,
        (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
          then S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) else 0) •
          (S.gradSample m (S.x p ω, S.ξ p m ω) - S.gradFm m (S.x p ω)) := by
      ext ω
      dsimp [θ]
      have hp_lt := prevIter_lt (S.worker ω) hk1 m
      rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m <;> simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hp_lt) hnot
    rw [hfn]
    refine memLp_sum_fun _ fun p _ ↦ ?_
    have hind := (S.indepFun_x_worker_xi_of_le (le_refl p) m).comp measurable_fst measurable_id
    obtain ⟨hδ_L2, _, _⟩ := S.memLp_gradSample_of_indep hind (S.x_stronglyMeasurable p)
      (S.x_memLp p)
    have hcoeff_m : Measurable (fun ω ↦
        if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
          then S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) else 0) := by
      refine Measurable.ite ?_
        ((S.stepRule_nextIter_measurable K k m).comp S.worker_measurable) measurable_const
      exact (measurableSet_eq_fun (S.worker_apply_measurable k) measurable_const).compl.inter
        (measurableSet_eq_fun (S.prevIter_measurable k m) measurable_const)
    have hδ_sm : StronglyMeasurable (fun ω ↦
        S.gradSample m (S.x p ω, S.ξ p m ω) - S.gradFm m (S.x p ω)) :=
      ((S.gradSample_stronglyMeasurable m).comp_measurable
        ((S.x_measurable p).prodMk (S.ξ_measurable p m))).sub
        ((S.gradFm_stronglyMeasurable m).comp_measurable (S.x_measurable p))
    refine memLp_bdd_smul hcoeff_m S.stepBound_nonneg (fun ω ↦ ?_) hδ_sm hδ_L2
    split_ifs
    · rw [abs_of_nonneg (S.stepRule_nonneg _ _)]; exact S.stepRule_le _ _
    · rw [abs_zero]; exact S.stepBound_nonneg
  have hsum_θ : ∀ ω,
      ∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample m (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradFm m (S.x (prevIter (S.worker ω) k m) ω)) =
      ∑ m : Fin M, θ m ω := by
    intro ω
    have h1 : ∑ m : Fin M, θ m ω =
        ∑ m : Fin M, (if S.worker ω k ≠ m
          then S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
            (S.gradSample m (S.x (prevIter (S.worker ω) k m) ω,
                S.ξ (prevIter (S.worker ω) k m) m ω) -
              S.gradFm m (S.x (prevIter (S.worker ω) k m) ω))
          else 0) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [θ]; split_ifs <;> simp
    rw [h1, ← Finset.sum_filter]
    congr 1; ext m; simp [ne_comm]
  have htot_L2 : MemLp (fun ω ↦ ∑ m : Fin M, θ m ω) 2 P :=
    memLp_sum_fun _ fun m _ ↦ hθ_L2 m
  have htot_sq_int : Integrable (fun ω ↦ ‖∑ m : Fin M, θ m ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm htot_L2.aestronglyMeasurable).mp htot_L2
  have hdiag_int : ∀ m : Fin M, Integrable (fun ω ↦ ‖θ m ω‖ ^ 2) P := fun m ↦
    (memLp_two_iff_integrable_sq_norm (hθ_L2 m).aestronglyMeasurable).mp (hθ_L2 m)
  have hdiag_le : ∀ m : Fin M,
      Integrable (fun ω ↦ if S.worker ω k ≠ m
        then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2 else 0) P ∧
      ∫ ω, ‖θ m ω‖ ^ 2 ∂P ≤
        ∫ ω, (if S.worker ω k ≠ m
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2
          else 0) ∂P := by
    intro m
    have hsplit_lhs : (fun ω ↦ ‖θ m ω‖ ^ 2) = fun ω ↦ ∑ p ∈ Finset.range k,
        (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          ‖S.gradSample m (S.x p ω, S.ξ p m ω) - S.gradFm m (S.x p ω)‖ ^ 2 := by
      ext ω
      dsimp [θ]
      have hp_lt := prevIter_lt (S.worker ω) hk1 m
      rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m
        · simp [hne, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        · simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hp_lt) hnot
    have hsplit_rhs : (fun ω ↦ if S.worker ω k ≠ m
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2 else 0) =
        fun ω ↦ ∑ p ∈ Finset.range k,
          (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) * S.σ ^ 2 := by
      ext ω
      have hp_lt := prevIter_lt (S.worker ω) hk1 m
      rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m <;> simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hp_lt) hnot
    have hterm_p : ∀ p ∈ Finset.range k,
        Integrable (fun ω ↦
          (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            ‖S.gradSample m (S.x p ω, S.ξ p m ω) - S.gradFm m (S.x p ω)‖ ^ 2) P ∧
        Integrable (fun ω ↦
          (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            S.σ ^ 2) P ∧
        ∫ ω, (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            ‖S.gradSample m (S.x p ω, S.ξ p m ω) - S.gradFm m (S.x p ω)‖ ^ 2 ∂P ≤
        ∫ ω, (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            S.σ ^ 2 ∂P := by
      intro p _
      let cp : (ℕ → Fin M) → ℝ := fun w ↦
        if w k ≠ m ∧ prevIter w k m = p then (S.stepRule w (nextIter w K k m)) ^ 2 else 0
      have hcp_m : Measurable cp := by
        refine Measurable.ite ?_
          ((continuous_pow 2).measurable.comp (S.stepRule_nextIter_measurable K k m))
          measurable_const
        exact (measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl.inter
          (measurableSet_eq_fun (prevIter_comp_measurable k m) measurable_const)
      have hcp_nn : ∀ w, 0 ≤ cp w := fun w ↦ by
        dsimp [cp]; split_ifs
        · exact sq_nonneg _
        · exact le_rfl
      have hcp_le : ∀ w, cp w ≤ S.stepBound ^ 2 := fun w ↦ by
        dsimp [cp]; split_ifs
        · exact pow_le_pow_left₀ (S.stepRule_nonneg _ _) (S.stepRule_le _ _) 2
        · exact sq_nonneg _
      have hind := S.indepFun_x_worker_xi_of_le (le_refl p) m
      have hind_x : IndepFun (S.x p) (S.ξ p m) P := hind.comp measurable_fst measurable_id
      obtain ⟨hδ_L2, _, _⟩ := S.memLp_gradSample_of_indep hind_x (S.x_stronglyMeasurable p)
        (S.x_memLp p)
      have hδ_sq_int : Integrable (fun ω ↦
          ‖S.gradSample m (S.x p ω, S.ξ p m ω) - S.gradFm m (S.x p ω)‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hδ_L2.aestronglyMeasurable).mp hδ_L2
      have hlhs_int : Integrable (fun ω ↦ cp (S.worker ω) *
          ‖S.gradSample m (S.x p ω, S.ξ p m ω) - S.gradFm m (S.x p ω)‖ ^ 2) P := by
        refine (hδ_sq_int.const_mul (S.stepBound ^ 2)).mono' ?_
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        · exact ((hcp_m.comp S.worker_measurable).mul
            ((continuous_pow 2).measurable.comp
              (((S.gradSample_stronglyMeasurable m).comp_measurable
                ((S.x_measurable p).prodMk (S.ξ_measurable p m))).sub
                ((S.gradFm_stronglyMeasurable m).comp_measurable
                  (S.x_measurable p))).norm.measurable)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (hcp_nn _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hcp_le _) (sq_nonneg _)
      have hrhs_int : Integrable (fun ω ↦ cp (S.worker ω) * S.σ ^ 2) P := by
        refine ((integrable_const (S.stepBound ^ 2 * S.σ ^ 2))).mono' ?_
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        · exact ((hcp_m.comp S.worker_measurable).mul measurable_const).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (hcp_nn _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hcp_le _) (sq_nonneg _)
      let ψ : (E × (ℕ → Fin M)) × Ξ → ℝ := fun q ↦
        cp q.1.2 * ‖S.gradSample m (q.1.1, q.2) - S.gradFm m q.1.1‖ ^ 2
      let φ : E × (ℕ → Fin M) → ℝ := fun y ↦ cp y.2 * S.σ ^ 2
      have hψ_m : Measurable ψ :=
        (hcp_m.comp (measurable_snd.comp measurable_fst)).mul
          ((continuous_pow 2).measurable.comp
            (((S.gradSample_stronglyMeasurable m).comp_measurable
                ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
              ((S.gradFm_stronglyMeasurable m).comp_measurable
                (measurable_fst.comp measurable_fst))).norm.measurable)
      have hle : ∫ ω, ψ ((S.x p ω, S.worker ω), S.ξ p m ω) ∂P ≤
          ∫ ω, φ (S.x p ω, S.worker ω) ∂P :=
        indepFun_integral_comp_le hind ((S.x_measurable p).prodMk S.worker_measurable)
          (S.ξ_measurable p m) hψ_m hlhs_int hrhs_int fun y ↦ by
            dsimp [ψ, φ]
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (S.gradSample_variance_le p m y.1).2 (hcp_nn y.2)
      exact ⟨hlhs_int, hrhs_int, hle⟩
    rw [hsplit_lhs, hsplit_rhs]
    refine ⟨integrable_finset_sum_fun _ fun p hp ↦ (hterm_p p hp).2.1, ?_⟩
    rw [integral_finset_sum_eq _ fun p hp ↦ (hterm_p p hp).1,
      integral_finset_sum_eq _ fun p hp ↦ (hterm_p p hp).2.1]
    exact Finset.sum_le_sum fun p hp ↦ (hterm_p p hp).2.2
  have hcross_zero : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ →
      Integrable (fun ω ↦ ⟪θ m₁ ω, θ m₂ ω⟫) P ∧ ∫ ω, ⟪θ m₁ ω, θ m₂ ω⟫ ∂P = 0 := by
    intro m₁ m₂ hne
    have hint : Integrable (fun ω ↦ ⟪θ m₁ ω, θ m₂ ω⟫) P :=
      MemLp.integrable_inner (𝕜 := ℝ) (hθ_L2 m₁) (hθ_L2 m₂)
    refine ⟨hint, ?_⟩
    have hordered : ∀ (a b : Fin M), a ≠ b →
        ∀ (ord : (ℕ → Fin M) → Prop) [DecidablePred ord],
          MeasurableSet {w | ord w} →
          (∀ w, ord w → prevIter w k a ≤ prevIter w k b) →
          Integrable (fun ω ↦ if ord (S.worker ω) then ⟪θ b ω, θ a ω⟫ else 0) P ∧
          ∫ ω, (if ord (S.worker ω) then ⟪θ b ω, θ a ω⟫ else 0) ∂P = 0 := by
      intro a b hab ord _ hord_m hord_le
      have hsum_ab : (fun ω ↦ if ord (S.worker ω) then ⟪θ b ω, θ a ω⟫ else 0) =
          fun ω ↦ ∑ pa ∈ Finset.range k, ∑ pb ∈ Finset.range k,
            (if ord (S.worker ω) ∧ S.worker ω k ≠ a ∧ S.worker ω k ≠ b ∧
                prevIter (S.worker ω) k a = pa ∧ prevIter (S.worker ω) k b = pb
              then S.stepRule (S.worker ω) (nextIter (S.worker ω) K k a) *
                S.stepRule (S.worker ω) (nextIter (S.worker ω) K k b)
              else 0) *
              ⟪S.gradSample b (S.x pb ω, S.ξ pb b ω) - S.gradFm b (S.x pb ω),
                S.gradSample a (S.x pa ω, S.ξ pa a ω) - S.gradFm a (S.x pa ω)⟫ := by
        ext ω
        have hpa := prevIter_lt (S.worker ω) hk1 a
        have hpb := prevIter_lt (S.worker ω) hk1 b
        rw [Finset.sum_eq_single (prevIter (S.worker ω) k a)]
        · rw [Finset.sum_eq_single (prevIter (S.worker ω) k b)]
          · dsimp [θ]
            by_cases ho : ord (S.worker ω)
            · by_cases ha : S.worker ω k ≠ a
              · by_cases hb : S.worker ω k ≠ b
                · simp only [ho, ha, hb, not_false_eq_true, and_self, ↓reduceIte,
                    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
                  ring
                · simp [ho, ha, hb]
              · simp [ho, ha]
            · simp [ho]
          · intro pb _ hpbne; simp [hpbne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr hpb) hnot
        · intro pa _ hpane; simp [hpane.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hpa) hnot
      have hterm_ab : ∀ pa ∈ Finset.range k, ∀ pb ∈ Finset.range k,
          Integrable (fun ω ↦
            (if ord (S.worker ω) ∧ S.worker ω k ≠ a ∧ S.worker ω k ≠ b ∧
                prevIter (S.worker ω) k a = pa ∧ prevIter (S.worker ω) k b = pb
              then S.stepRule (S.worker ω) (nextIter (S.worker ω) K k a) *
                S.stepRule (S.worker ω) (nextIter (S.worker ω) K k b)
              else 0) *
              ⟪S.gradSample b (S.x pb ω, S.ξ pb b ω) - S.gradFm b (S.x pb ω),
                S.gradSample a (S.x pa ω, S.ξ pa a ω) - S.gradFm a (S.x pa ω)⟫) P ∧
          ∫ ω,
            (if ord (S.worker ω) ∧ S.worker ω k ≠ a ∧ S.worker ω k ≠ b ∧
                prevIter (S.worker ω) k a = pa ∧ prevIter (S.worker ω) k b = pb
              then S.stepRule (S.worker ω) (nextIter (S.worker ω) K k a) *
                S.stepRule (S.worker ω) (nextIter (S.worker ω) K k b)
              else 0) *
              ⟪S.gradSample b (S.x pb ω, S.ξ pb b ω) - S.gradFm b (S.x pb ω),
                S.gradSample a (S.x pa ω, S.ξ pa a ω) - S.gradFm a (S.x pa ω)⟫ ∂P = 0 := by
        intro pa _ pb _
        let cond : (ℕ → Fin M) → Prop := fun w ↦
          ord w ∧ w k ≠ a ∧ w k ≠ b ∧ prevIter w k a = pa ∧ prevIter w k b = pb
        have hcond_m : MeasurableSet {w | cond w} :=
          hord_m.inter ((measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl.inter
            ((measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl.inter
              ((measurableSet_eq_fun (prevIter_comp_measurable k a) measurable_const).inter
                (measurableSet_eq_fun (prevIter_comp_measurable k b) measurable_const))))
        let cab : (ℕ → Fin M) → ℝ := fun w ↦
          if cond w then S.stepRule w (nextIter w K k a) * S.stepRule w (nextIter w K k b) else 0
        have hcab_m : Measurable cab :=
          Measurable.ite hcond_m
            ((S.stepRule_nextIter_measurable K k a).mul (S.stepRule_nextIter_measurable K k b))
            measurable_const
        have hcab_abs : ∀ w, |cab w| ≤ S.stepBound ^ 2 := fun w ↦ by
          dsimp [cab]; split_ifs
          · rw [abs_of_nonneg (mul_nonneg (S.stepRule_nonneg _ _) (S.stepRule_nonneg _ _)), sq]
            exact mul_le_mul (S.stepRule_le _ _) (S.stepRule_le _ _)
              (S.stepRule_nonneg _ _) S.stepBound_nonneg
          · rw [abs_zero]; exact sq_nonneg _
        have hdisj : ∀ w, cond w →
            (pb, b) ∉ usedSlots w pa ∧ (pb, b) ∉ usedSlots w pb ∧ (pb, b) ≠ (pa, a) := by
          rintro w ⟨ho, _, _, rfl, rfl⟩
          exact inFlight_slot_disjoint_of_le hab (hord_le w ho)
        have hdisj2 : ∀ w, cond w → (pb, b) ∉ usedSlots w pa ∧ (pb, b) ∉ usedSlots w pb :=
          fun w hc ↦ ⟨(hdisj w hc).1, (hdisj w hc).2.1⟩
        let U₁ : Ω → E := fun ω ↦
          if cond (S.worker ω) then S.gradSample a (S.x pa ω, S.ξ pa a ω) else S.x₀ ω
        let U₂ : Ω → E := fun ω ↦
          if cond (S.worker ω) then S.gradFm a (S.x pa ω) else S.x₀ ω
        let Xpb : Ω → E := fun ω ↦ if cond (S.worker ω) then S.x pb ω else S.x₀ ω
        have hcΩ : MeasurableSet {ω | cond (S.worker ω)} := S.worker_measurable hcond_m
        have hU₁_sm : StronglyMeasurable U₁ :=
          ((S.gradSample_stronglyMeasurable a).comp_measurable
            ((S.x_measurable pa).prodMk (S.ξ_measurable pa a))).ite hcΩ
            S.x₀_stronglyMeasurable
        have hU₂_sm : StronglyMeasurable U₂ :=
          ((S.gradFm_stronglyMeasurable a).comp_measurable (S.x_measurable pa)).ite hcΩ
            S.x₀_stronglyMeasurable
        have hXpb_sm : StronglyMeasurable Xpb :=
          (S.x_stronglyMeasurable pb).ite hcΩ S.x₀_stronglyMeasurable
        have hind_a :=
          (S.indepFun_x_worker_xi_of_le (le_refl pa) a).comp measurable_fst measurable_id
        obtain ⟨_, hg_a_L2, _⟩ := S.memLp_gradSample_of_indep hind_a (S.x_stronglyMeasurable pa)
          (S.x_memLp pa)
        have hfm_a_L2 := S.gradFm_x_memLp a pa
        have hU₁_L2 : MemLp U₁ 2 P := by
          refine (hg_a_L2.norm.add S.x₀_memLp.norm).of_le hU₁_sm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp [U₁]
          split_ifs
          · calc ‖S.gradSample a (S.x pa ω, S.ξ pa a ω)‖
                ≤ ‖S.gradSample a (S.x pa ω, S.ξ pa a ω)‖ + ‖S.x₀ ω‖ :=
                  le_add_of_nonneg_right (norm_nonneg _)
              _ ≤ |‖S.gradSample a (S.x pa ω, S.ξ pa a ω)‖ + ‖S.x₀ ω‖| := le_abs_self _
          · calc ‖S.x₀ ω‖
                ≤ ‖S.gradSample a (S.x pa ω, S.ξ pa a ω)‖ + ‖S.x₀ ω‖ :=
                  le_add_of_nonneg_left (norm_nonneg _)
              _ ≤ |‖S.gradSample a (S.x pa ω, S.ξ pa a ω)‖ + ‖S.x₀ ω‖| := le_abs_self _
        have hU₂_L2 : MemLp U₂ 2 P := by
          refine (hfm_a_L2.norm.add S.x₀_memLp.norm).of_le hU₂_sm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp [U₂]
          split_ifs
          · calc ‖S.gradFm a (S.x pa ω)‖
                ≤ ‖S.gradFm a (S.x pa ω)‖ + ‖S.x₀ ω‖ := le_add_of_nonneg_right (norm_nonneg _)
              _ ≤ |‖S.gradFm a (S.x pa ω)‖ + ‖S.x₀ ω‖| := le_abs_self _
          · calc ‖S.x₀ ω‖
                ≤ ‖S.gradFm a (S.x pa ω)‖ + ‖S.x₀ ω‖ := le_add_of_nonneg_left (norm_nonneg _)
              _ ≤ |‖S.gradFm a (S.x pa ω)‖ + ‖S.x₀ ω‖| := le_abs_self _
        have hXpb_L2 : MemLp Xpb 2 P := by
          refine ((S.x_memLp pb).norm.add S.x₀_memLp.norm).of_le hXpb_sm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp [Xpb]
          split_ifs
          · calc ‖S.x pb ω‖ ≤ ‖S.x pb ω‖ + ‖S.x₀ ω‖ := le_add_of_nonneg_right (norm_nonneg _)
              _ ≤ |‖S.x pb ω‖ + ‖S.x₀ ω‖| := le_abs_self _
          · calc ‖S.x₀ ω‖ ≤ ‖S.x pb ω‖ + ‖S.x₀ ω‖ := le_add_of_nonneg_left (norm_nonneg _)
              _ ≤ |‖S.x pb ω‖ + ‖S.x₀ ω‖| := le_abs_self _
        have hind_U₁ := S.indepFun_ite_gradSample_x_worker_xi hcond_m hdisj
        have hind_U₂ := S.indepFun_ite_gradFm_x_worker_xi hcond_m a b hdisj2
        obtain ⟨hg₁_int, hfm₁_int, hz₁, _⟩ := S.integral_inner_gradSample_sub_eq_zero hind_U₁
          hU₁_sm hU₁_L2 hXpb_sm hXpb_L2 hcab_m (sq_nonneg _) hcab_abs
        obtain ⟨hg₂_int, hfm₂_int, hz₂, _⟩ := S.integral_inner_gradSample_sub_eq_zero hind_U₂
          hU₂_sm hU₂_L2 hXpb_sm hXpb_L2 hcab_m (sq_nonneg _) hcab_abs
        have hdiff_eq : (fun ω ↦ cab (S.worker ω) *
            ⟪S.gradSample b (S.x pb ω, S.ξ pb b ω) - S.gradFm b (S.x pb ω),
              S.gradSample a (S.x pa ω, S.ξ pa a ω) - S.gradFm a (S.x pa ω)⟫) =
            fun ω ↦
              cab (S.worker ω) *
                ⟪S.gradSample b (Xpb ω, S.ξ pb b ω) - S.gradFm b (Xpb ω), U₁ ω⟫ -
              cab (S.worker ω) *
                ⟪S.gradSample b (Xpb ω, S.ξ pb b ω) - S.gradFm b (Xpb ω), U₂ ω⟫ := by
          ext ω
          dsimp [cab, U₁, U₂, Xpb]
          split_ifs <;> simp [inner_sub_right, mul_sub]
        have hint₁ : Integrable (fun ω ↦ cab (S.worker ω) *
            ⟪S.gradSample b (Xpb ω, S.ξ pb b ω) - S.gradFm b (Xpb ω), U₁ ω⟫) P := by
          have heq : (fun ω ↦ cab (S.worker ω) *
              ⟪S.gradSample b (Xpb ω, S.ξ pb b ω) - S.gradFm b (Xpb ω), U₁ ω⟫) =
              fun ω ↦ cab (S.worker ω) * ⟪S.gradSample b (Xpb ω, S.ξ pb b ω), U₁ ω⟫ -
                cab (S.worker ω) * ⟪S.gradFm b (Xpb ω), U₁ ω⟫ := by
            ext ω; rw [inner_sub_left, mul_sub]
          rw [heq]; exact hg₁_int.sub hfm₁_int
        have hint₂ : Integrable (fun ω ↦ cab (S.worker ω) *
            ⟪S.gradSample b (Xpb ω, S.ξ pb b ω) - S.gradFm b (Xpb ω), U₂ ω⟫) P := by
          have heq : (fun ω ↦ cab (S.worker ω) *
              ⟪S.gradSample b (Xpb ω, S.ξ pb b ω) - S.gradFm b (Xpb ω), U₂ ω⟫) =
              fun ω ↦ cab (S.worker ω) * ⟪S.gradSample b (Xpb ω, S.ξ pb b ω), U₂ ω⟫ -
                cab (S.worker ω) * ⟪S.gradFm b (Xpb ω), U₂ ω⟫ := by
            ext ω; rw [inner_sub_left, mul_sub]
          rw [heq]; exact hg₂_int.sub hfm₂_int
        rw [hdiff_eq]
        refine ⟨hint₁.sub hint₂, ?_⟩
        rw [integral_sub hint₁ hint₂]
        exact sub_eq_zero.mpr (hz₁.trans hz₂.symm)
      rw [hsum_ab]
      refine ⟨integrable_finset_sum_fun _ fun pa hpa ↦
        integrable_finset_sum_fun _ fun pb hpb ↦ (hterm_ab pa hpa pb hpb).1, ?_⟩
      rw [integral_finset_sum_eq _ fun pa hpa ↦
        integrable_finset_sum_fun _ fun pb hpb ↦ (hterm_ab pa hpa pb hpb).1]
      exact Finset.sum_eq_zero fun pa hpa ↦ by
        rw [integral_finset_sum_eq _ fun pb hpb ↦ (hterm_ab pa hpa pb hpb).1]
        exact Finset.sum_eq_zero fun pb hpb ↦ (hterm_ab pa hpa pb hpb).2
    have hord₁_m : MeasurableSet {w : ℕ → Fin M | prevIter w k m₁ ≤ prevIter w k m₂} :=
      measurableSet_le (prevIter_comp_measurable k m₁) (prevIter_comp_measurable k m₂)
    have hord₂_m : MeasurableSet {w : ℕ → Fin M | prevIter w k m₂ < prevIter w k m₁} :=
      measurableSet_lt (prevIter_comp_measurable k m₂) (prevIter_comp_measurable k m₁)
    obtain ⟨h1_int, h1_zero⟩ := hordered m₁ m₂ hne
      (fun w ↦ prevIter w k m₁ ≤ prevIter w k m₂) hord₁_m fun _ h ↦ h
    obtain ⟨h2_int, h2_zero⟩ := hordered m₂ m₁ hne.symm
      (fun w ↦ prevIter w k m₂ < prevIter w k m₁) hord₂_m fun _ h ↦ le_of_lt h
    have hsplit : (fun ω ↦ ⟪θ m₁ ω, θ m₂ ω⟫) =
        fun ω ↦
          (if prevIter (S.worker ω) k m₁ ≤ prevIter (S.worker ω) k m₂
            then ⟪θ m₂ ω, θ m₁ ω⟫ else 0) +
          (if prevIter (S.worker ω) k m₂ < prevIter (S.worker ω) k m₁
            then ⟪θ m₁ ω, θ m₂ ω⟫ else 0) := by
      ext ω
      by_cases hle : prevIter (S.worker ω) k m₁ ≤ prevIter (S.worker ω) k m₂
      · have hgt : ¬ prevIter (S.worker ω) k m₂ < prevIter (S.worker ω) k m₁ := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hgt, add_zero]
        exact real_inner_comm _ _
      · have hgt : prevIter (S.worker ω) k m₂ < prevIter (S.worker ω) k m₁ := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
          ite_eq_left_iff.mpr fun h ↦ absurd hgt h, zero_add]
    rw [hsplit, integral_add h1_int h2_int, h1_zero, h2_zero, add_zero]
  have hnorm_expand : ∀ ω,
      ‖∑ m : Fin M, θ m ω‖ ^ 2 =
        ∑ m : Fin M, ‖θ m ω‖ ^ 2 +
          ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪θ m₁ ω, θ m₂ ω⟫ := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₁), real_inner_self_eq_norm_sq]
  have h_eq_tot : (fun ω ↦
      ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample m (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradFm m (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2) =
      fun ω ↦ ‖∑ m : Fin M, θ m ω‖ ^ 2 := by
    ext ω; rw [hsum_θ]
  have hrhs_eq : (fun ω ↦ ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2) =
      fun ω ↦ ∑ m : Fin M, (if S.worker ω k ≠ m
        then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2 else 0) := by
    ext ω
    rw [← Finset.sum_filter]
    congr 1; ext m; simp [ne_comm]
  rw [h_eq_tot, hrhs_eq]
  refine ⟨htot_sq_int, integrable_finset_sum_fun _ fun m _ ↦ (hdiag_le m).1, ?_⟩
  have hcross_tot_int : Integrable
      (fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪θ m₁ ω, θ m₂ ω⟫) P :=
    integrable_finset_sum_fun _ fun m₁ _ ↦
      integrable_finset_sum_fun _ fun m₂ hm₂ ↦
        (hcross_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1
  calc ∫ ω, ‖∑ m : Fin M, θ m ω‖ ^ 2 ∂P
      = ∫ ω, (∑ m : Fin M, ‖θ m ω‖ ^ 2 +
          ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪θ m₁ ω, θ m₂ ω⟫) ∂P := by
        simp_rw [hnorm_expand]
    _ = ∫ ω, ∑ m : Fin M, ‖θ m ω‖ ^ 2 ∂P +
          ∫ ω, ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪θ m₁ ω, θ m₂ ω⟫ ∂P :=
        integral_add (integrable_finset_sum_fun _ fun m _ ↦ hdiag_int m) hcross_tot_int
    _ = ∑ m : Fin M, ∫ ω, ‖θ m ω‖ ^ 2 ∂P := by
        rw [integral_finset_sum_eq _ fun m _ ↦ hdiag_int m,
          integral_finset_sum_eq _ fun m₁ _ ↦
            integrable_finset_sum_fun _ fun m₂ hm₂ ↦
              (hcross_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1]
        have hz : ∑ m₁ : Fin M, ∫ ω, ∑ m₂ ∈ Finset.univ.erase m₁, ⟪θ m₁ ω, θ m₂ ω⟫ ∂P = 0 :=
          Finset.sum_eq_zero fun m₁ _ ↦ by
            rw [integral_finset_sum_eq _ fun m₂ hm₂ ↦
              (hcross_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).1]
            exact Finset.sum_eq_zero fun m₂ hm₂ ↦
              (hcross_zero m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm).2
        rw [hz, add_zero]
    _ ≤ ∑ m : Fin M, ∫ ω, (if S.worker ω k ≠ m
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2
          else 0) ∂P :=
        Finset.sum_le_sum fun m _ ↦ (hdiag_le m).2
    _ = ∫ ω, ∑ m : Fin M, (if S.worker ω k ≠ m
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2
          else 0) ∂P :=
        (integral_finset_sum_eq _ fun m _ ↦ (hdiag_le m).1).symm

end HeteroAsyncSGDModel

/-! ### 2. Lemma 9 -/

/-- **Lemma 9**: in the data-heterogeneous
setting with `ζ`-bounded gradient heterogeneity, for every `1 ≤ k ≤ K`,
`𝔼 ‖x_k - x̂_k‖^2 ≤ 2 𝔼 [ ∑_{m ≠ m_k} γ_{next(k, m)}^2`
`(σ^2 + 2(M - 1)(‖∇F(x_{prev(k, m)})‖^2 + ζ^2)) ]`. -/
theorem expect_norm_heteroAsyncSGDIter_sub_virtualIter_sq_le
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {gradF : E → E} {ζ : ℝ} (hhet : HasBoundedHeterogeneity S.gradFm gradF ζ)
    (hgradF_sm : StronglyMeasurable gradF)
    (hgradF_norm_le : ∀ x, ‖gradF x‖ ≤ S.lipBound * (1 + ‖x‖))
    {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    Integrable (fun ω ↦ ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
        (S.σ ^ 2 +
          2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2))) P ∧
    ∫ ω, ‖S.x k ω - S.xHat K k ω‖ ^ 2 ∂P ≤
      2 * ∫ ω, ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 +
            2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) ∂P := by
  classical
  have hdiff_L2 : MemLp (fun ω ↦ S.x k ω - S.xHat K k ω) 2 P :=
    (S.x_memLp k).sub (S.xHat_memLp hk1 hkK)
  have hdiff_sm : StronglyMeasurable (fun ω ↦ S.x k ω - S.xHat K k ω) :=
    (S.x_stronglyMeasurable k).sub (S.xHat_stronglyMeasurable hk1 hkK)
  have hdiff_sq_int : Integrable (fun ω ↦ ‖S.x k ω - S.xHat K k ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hdiff_sm.aestronglyMeasurable).mp hdiff_L2
  obtain ⟨hnoise_int, hσ_sum_int, hnoise_le⟩ :=
    S.integral_norm_sum_inflight_noise_sq_le (K := K) hk1
  have hgradF_term_int : ∀ m : Fin M,
      Integrable (fun ω ↦
        (if S.worker ω k ≠ m
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2))) P := by
    intro m
    have hsplit : (fun ω ↦
        (if S.worker ω k ≠ m
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2))) =
        fun ω ↦ ∑ p ∈ Finset.range k,
          (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            (2 * ((M : ℝ) - 1) * (‖gradF (S.x p ω)‖ ^ 2 + ζ ^ 2)) := by
      ext ω
      have hp_lt := prevIter_lt (S.worker ω) hk1 m
      rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
      · by_cases hne : S.worker ω k ≠ m <;> simp [hne]
      · intro p _ hpne; simp [hpne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hp_lt) hnot
    rw [hsplit]
    refine integrable_finset_sum_fun _ fun p _ ↦ ?_
    have hgp_L2 : MemLp (fun ω ↦ gradF (S.x p ω)) 2 P := by
      have hsm : StronglyMeasurable (fun ω ↦ gradF (S.x p ω)) :=
        hgradF_sm.comp_measurable (S.x_measurable p)
      have hdom : MemLp (fun ω ↦ S.lipBound * (1 + ‖S.x p ω‖)) 2 P :=
        ((memLp_const (1 : ℝ)).add (S.x_memLp p).norm).const_mul S.lipBound
      refine hdom.of_le hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg S.lipBound_nonneg (by positivity))]
      exact hgradF_norm_le (S.x p ω)
    have hgp_sq_int : Integrable (fun ω ↦ ‖gradF (S.x p ω)‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        (hgradF_sm.comp_measurable (S.x_measurable p)).aestronglyMeasurable).mp hgp_L2
    have hcoeff_m : Measurable (fun ω ↦
        if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) := by
      refine Measurable.ite ?_
        ((continuous_pow 2).measurable.comp
          ((S.stepRule_nextIter_measurable K k m).comp S.worker_measurable)) measurable_const
      exact (measurableSet_eq_fun (S.worker_apply_measurable k) measurable_const).compl.inter
        (measurableSet_eq_fun (S.prevIter_measurable k m) measurable_const)
    have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := by
      have hM : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos M))
      linarith
    have hdom_int : Integrable (fun ω ↦
        S.stepBound ^ 2 * (2 * ((M : ℝ) - 1) * (‖gradF (S.x p ω)‖ ^ 2 + ζ ^ 2))) P :=
      ((hgp_sq_int.add (integrable_const (ζ ^ 2))).const_mul (2 * ((M : ℝ) - 1))).const_mul
        (S.stepBound ^ 2)
    refine hdom_int.mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact (hcoeff_m.mul (measurable_const.mul
        (((continuous_pow 2).measurable.comp
          (hgradF_sm.comp_measurable (S.x_measurable p)).norm.measurable).add
          measurable_const))).aestronglyMeasurable
    · have hc_nn : 0 ≤ (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) := by
        split_ifs <;> positivity
      have hc_le : (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) ≤
          S.stepBound ^ 2 := by
        split_ifs
        · exact pow_le_pow_left₀ (S.stepRule_nonneg _ _) (S.stepRule_le _ _) 2
        · positivity
      have hinner_nn : 0 ≤ 2 * ((M : ℝ) - 1) * (‖gradF (S.x p ω)‖ ^ 2 + ζ ^ 2) := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg hc_nn hinner_nn)]
      exact mul_le_mul_of_nonneg_right hc_le hinner_nn
  have hrhs_split : (fun ω ↦ ∑ m ∈ Finset.univ.erase (S.worker ω k),
      (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
        (S.σ ^ 2 +
          2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2))) =
      fun ω ↦
        (∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2) +
        ∑ m : Fin M,
          (if S.worker ω k ≠ m
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            (2 * ((M : ℝ) - 1) *
              (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) := by
    ext ω
    have hsplit_sum : ∑ m ∈ Finset.univ.erase (S.worker ω k),
        (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
          (S.σ ^ 2 +
            2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) =
        (∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2) +
        (∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            (2 * ((M : ℝ) - 1) *
              (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ mul_add _ _ _
    rw [hsplit_sum]
    congr 1
    have h1 : ∑ m : Fin M,
        (if S.worker ω k ≠ m
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (2 * ((M : ℝ) - 1) *
            (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) =
        ∑ m : Fin M,
          if S.worker ω k ≠ m then
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
              (2 * ((M : ℝ) - 1) *
                (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2))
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
        (S.σ ^ 2 +
          2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2))) P := by
    rw [hrhs_split]
    exact hσ_sum_int.add (integrable_finset_sum_fun _ fun m _ ↦ hgradF_term_int m)
  refine ⟨hrhs_int, ?_⟩
  have hγ_eq : ∀ ω, S.γ ω = S.stepRule (S.worker ω) := fun ω ↦ funext (S.γ_def ω)
  have hpt : ∀ ω, ‖S.x k ω - S.xHat K k ω‖ ^ 2 ≤
      2 * ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample m (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradFm m (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2 +
      2 * ∑ m : Fin M,
        (if S.worker ω k ≠ m
          then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
          (2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) := by
    intro ω
    have hdiff := asyncSGDIter_sub_virtualIter (S.worker ω) (S.stepRule (S.worker ω))
      (S.oracle ω) (S.x₀ ω) hk1 hkK
    rw [S.x_def, S.xHat_def, hγ_eq ω, hdiff]
    have hdecomp : ∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          S.oracle ω (prevIter (S.worker ω) k m) m
            (asyncSGDIter (S.worker ω) (S.stepRule (S.worker ω)) (S.oracle ω) (S.x₀ ω)
              (prevIter (S.worker ω) k m)) =
        (∑ m ∈ Finset.univ.erase (S.worker ω k),
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
            (S.gradSample m (S.x (prevIter (S.worker ω) k m) ω,
                S.ξ (prevIter (S.worker ω) k m) m ω) -
              S.gradFm m (S.x (prevIter (S.worker ω) k m) ω))) +
        (∑ m ∈ Finset.univ.erase (S.worker ω k),
          S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
            S.gradFm m (S.x (prevIter (S.worker ω) k m) ω)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← smul_add, sub_add_cancel, S.oracle_def, S.x_def, hγ_eq ω]
    rw [hdecomp]
    have hyoung := norm_add_sq_le_two
      (∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          (S.gradSample m (S.x (prevIter (S.worker ω) k m) ω,
              S.ξ (prevIter (S.worker ω) k m) m ω) -
            S.gradFm m (S.x (prevIter (S.worker ω) k m) ω)))
      (∑ m ∈ Finset.univ.erase (S.worker ω k),
        S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          S.gradFm m (S.x (prevIter (S.worker ω) k m) ω))
    have hcard : ((Finset.univ.erase (S.worker ω k)).card : ℝ) = (M : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos M)), Nat.cast_one]
    have hcs := norm_sum_sq_le_card_mul_sum (Finset.univ.erase (S.worker ω k))
      (fun m ↦ S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
        S.gradFm m (S.x (prevIter (S.worker ω) k m) ω))
    rw [hcard] at hcs
    have hhet_sum : ∑ m ∈ Finset.univ.erase (S.worker ω k),
        ‖S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
          S.gradFm m (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 ≤
        ∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            (2 * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (norm_local_grad_sq_le_two_mul_add hhet m _) (sq_nonneg _)
    have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := by
      have hM : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos M))
      linarith
    have hfilter_eq :
        ((M : ℝ) - 1) * ∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            (2 * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) =
        ∑ m : Fin M,
          (if S.worker ω k ≠ m
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            (2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) := by
      have h1 : ∑ m : Fin M,
          (if S.worker ω k ≠ m
            then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
            (2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) =
          ∑ m : Fin M,
            if S.worker ω k ≠ m then
              (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
                (2 * ((M : ℝ) - 1) * (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2))
            else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> ring
      rw [h1, Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun m : Fin M ↦ S.worker ω k ≠ m) =
          Finset.univ.erase (S.worker ω k) := by
        ext m; simp [ne_comm]
      rw [hfilt]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    linarith [hyoung, hcs, mul_le_mul_of_nonneg_left hhet_sum hM1, hfilter_eq]
  have hf_sum_int := integrable_finset_sum_fun Finset.univ fun m _ ↦ hgradF_term_int m
  calc ∫ ω, ‖S.x k ω - S.xHat K k ω‖ ^ 2 ∂P
      ≤ ∫ ω, (2 * ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
            S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
              (S.gradSample m (S.x (prevIter (S.worker ω) k m) ω,
                  S.ξ (prevIter (S.worker ω) k m) m ω) -
                S.gradFm m (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2 +
          2 * ∑ m : Fin M,
            (if S.worker ω k ≠ m
              then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
              (2 * ((M : ℝ) - 1) *
                (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2))) ∂P :=
        integral_mono hdiff_sq_int ((hnoise_int.const_mul 2).add (hf_sum_int.const_mul 2)) hpt
    _ = 2 * ∫ ω, ‖∑ m ∈ Finset.univ.erase (S.worker ω k),
            S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m) •
              (S.gradSample m (S.x (prevIter (S.worker ω) k m) ω,
                  S.ξ (prevIter (S.worker ω) k m) m ω) -
                S.gradFm m (S.x (prevIter (S.worker ω) k m) ω))‖ ^ 2 ∂P +
          2 * ∫ ω, ∑ m : Fin M,
            (if S.worker ω k ≠ m
              then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
              (2 * ((M : ℝ) - 1) *
                (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) ∂P := by
        rw [integral_add (hnoise_int.const_mul 2) (hf_sum_int.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * ∫ ω, ∑ m ∈ Finset.univ.erase (S.worker ω k),
            (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 * S.σ ^ 2 ∂P +
          2 * ∫ ω, ∑ m : Fin M,
            (if S.worker ω k ≠ m
              then (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 else 0) *
              (2 * ((M : ℝ) - 1) *
                (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) ∂P := by
        linarith [hnoise_le]
    _ = 2 * ∫ ω, ∑ m ∈ Finset.univ.erase (S.worker ω k),
          (S.stepRule (S.worker ω) (nextIter (S.worker ω) K k m)) ^ 2 *
            (S.σ ^ 2 + 2 * ((M : ℝ) - 1) *
              (‖gradF (S.x (prevIter (S.worker ω) k m) ω)‖ ^ 2 + ζ ^ 2)) ∂P := by
        rw [hrhs_split, integral_add hσ_sum_int hf_sum_int, mul_add]

end Papers.arxiv_2206_07638
