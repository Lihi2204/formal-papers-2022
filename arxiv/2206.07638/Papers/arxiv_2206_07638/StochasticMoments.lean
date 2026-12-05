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

public import Papers.arxiv_2206_07638.Stochastic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Decoupled Expectation Identities and `L²` Integrability of Iterates

`L²(P; E)` integrability of all finite-horizon Asynchronous SGD actual and virtual iterates and
decoupled expectation identities for unbiased inner products and conditional second moments under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.memLp_gradSample_of_indep`
- `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.x_memLp`
- `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.xHat_memLp`
- `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.integral_inner_g_eq`
- `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.integral_norm_g_sub_sq_le`
- `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.integral_norm_g_sq_le`
- `Papers.arxiv_2206_07638.HeteroAsyncSGDModel.indepFun_ite_x_pair_worker_xi`
-/

public section

open MeasureTheory ProbabilityTheory Finset BigOperators
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2206_07638

/-! ### 1. `L²` integrability and decoupled expectation identities -/

namespace HeteroAsyncSGDModel

variable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M]

private theorem integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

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

/-- For any random iterate `X : Ω → E` independent of `S.ξ j m` and belonging to `L²(P; E)`, both
`ω ↦ gradSample m (X ω, ξ j m ω) - gradFm m (X ω)` and `ω ↦ gradSample m (X ω, ξ j m ω)` belong to
`L²(P; E)`, with `∫ ω, ‖gradSample m (X ω, ξ j m ω) - gradFm m (X ω)‖ ^ 2 ∂P ≤ σ ^ 2`. -/
theorem memLp_gradSample_of_indep (S : HeteroAsyncSGDModel Ω Ξ E P M) {X : Ω → E}
    {j : ℕ} {m : Fin M}
    (hind : IndepFun X (S.ξ j m) P)
    (hX_sm : StronglyMeasurable X) (hX_L2 : MemLp X 2 P) :
    MemLp (fun ω ↦ S.gradSample m (X ω, S.ξ j m ω) - S.gradFm m (X ω)) 2 P ∧
      MemLp (fun ω ↦ S.gradSample m (X ω, S.ξ j m ω)) 2 P ∧
      ∫ ω, ‖S.gradSample m (X ω, S.ξ j m ω) - S.gradFm m (X ω)‖ ^ 2 ∂P ≤ S.σ ^ 2 := by
  have hX_m : Measurable X := hX_sm.measurable
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_m.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map (S.ξ j m)) :=
    (Measure.isProbabilityMeasure_map_iff (S.ξ_measurable j m).aemeasurable).mpr inferInstance
  set δ : E × Ξ → E := fun pz ↦ S.gradSample m pz - S.gradFm m pz.1
  have hδ_sm : StronglyMeasurable δ :=
    (S.gradSample_stronglyMeasurable m).sub
      ((S.gradFm_stronglyMeasurable m).comp_measurable measurable_fst)
  have hcomp_sm : StronglyMeasurable (fun ω ↦ δ (X ω, S.ξ j m ω)) :=
    hδ_sm.comp_measurable (hX_m.prodMk (S.ξ_measurable j m))
  have hpair_meas : AEMeasurable (fun ω ↦ (X ω, S.ξ j m ω)) P :=
    (hX_m.prodMk (S.ξ_measurable j m)).aemeasurable
  have hmap_prod : P.map (fun ω ↦ (X ω, S.ξ j m ω)) = (P.map X).prod (P.map (S.ξ j m)) :=
    hind.map_prod_eq_prod_map_map hX_m.aemeasurable (S.ξ_measurable j m).aemeasurable
  have hsq_sm : StronglyMeasurable (fun pz : E × Ξ ↦ ‖δ pz‖ ^ 2) :=
    (continuous_pow 2).comp_stronglyMeasurable hδ_sm.norm
  have hprod_int : Integrable (fun pz : E × Ξ ↦ ‖δ pz‖ ^ 2)
      ((P.map X).prod (P.map (S.ξ j m))) := by
    rw [integrable_prod_iff hsq_sm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun pt ↦ (S.gradSample_variance_le j m pt).1, ?_⟩
    refine (integrable_const (S.σ ^ 2)).mono' ?_ ?_
    · exact hsq_sm.aestronglyMeasurable.norm.integral_prod_right'
    · exact Filter.Eventually.of_forall fun pt ↦ by
        have h1 : (fun y : Ξ ↦ ‖‖δ (pt, y)‖ ^ 2‖) = fun y ↦ ‖δ (pt, y)‖ ^ 2 := by
          ext y; exact Real.norm_of_nonneg (sq_nonneg _)
        rw [h1]
        have hnn : 0 ≤ ∫ z, ‖δ (pt, z)‖ ^ 2 ∂(P.map (S.ξ j m)) :=
          integral_nonneg fun _ ↦ sq_nonneg _
        rw [Real.norm_of_nonneg hnn]
        exact (S.gradSample_variance_le j m pt).2
  have hsq_int : Integrable (fun ω ↦ ‖δ (X ω, S.ξ j m ω)‖ ^ 2) P := by
    rw [← hmap_prod] at hprod_int
    exact (integrable_map_measure hsq_sm.aestronglyMeasurable hpair_meas).mp hprod_int
  have hδ_L2 : MemLp (fun ω ↦ δ (X ω, S.ξ j m ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm hcomp_sm.aestronglyMeasurable).mpr hsq_int
  have hgradFm_L2 : MemLp (fun ω ↦ S.gradFm m (X ω)) 2 P := by
    have hsm_fm : StronglyMeasurable (fun ω ↦ S.gradFm m (X ω)) :=
      (S.gradFm_stronglyMeasurable m).comp_measurable hX_m
    have hdom : MemLp (fun ω ↦ S.lipBound * (1 + ‖X ω‖)) 2 P :=
      ((memLp_const (1 : ℝ)).add hX_L2.norm).const_mul S.lipBound
    refine hdom.of_le hsm_fm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 : 0 ≤ S.lipBound * (1 + ‖X ω‖) := mul_nonneg S.lipBound_nonneg (by positivity)
    rw [Real.norm_of_nonneg h1]
    exact S.gradFm_norm_le m (X ω)
  have hg_L2 : MemLp (fun ω ↦ S.gradSample m (X ω, S.ξ j m ω)) 2 P := by
    have heq : (fun ω ↦ S.gradSample m (X ω, S.ξ j m ω)) =
        fun ω ↦ δ (X ω, S.ξ j m ω) + S.gradFm m (X ω) := by
      ext ω; simp [δ]
    rw [heq]; exact hδ_L2.add hgradFm_L2
  have hvar_le : ∫ ω, ‖δ (X ω, S.ξ j m ω)‖ ^ 2 ∂P ≤ S.σ ^ 2 := by
    have hle := indepFun_integral_comp_le hind hX_m (S.ξ_measurable j m) hsq_sm.measurable hsq_int
      (integrable_const (S.σ ^ 2)) fun pt ↦ (S.gradSample_variance_le j m pt).2
    simpa [integral_const, probReal_univ] using hle
  exact ⟨hδ_L2, hg_L2, hvar_le⟩

/-- Every actual iterate `S.x k` belongs to `L²(P; E)`. -/
theorem x_memLp (S : HeteroAsyncSGDModel Ω Ξ E P M) (k : ℕ) : MemLp (S.x k) 2 P := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | t
    · rw [S.x_zero_eq]; exact S.x₀_memLp
    · have hfn : S.x (t + 1) = fun ω ↦
          S.x t ω - ∑ m : Fin M, ∑ p ∈ Finset.range (t + 1),
            (if S.worker ω (t + 1) = m ∧ prevIter (S.worker ω) (t + 1) m = p
              then S.γ ω (t + 1) else 0) •
              S.gradSample m (S.x p ω, S.ξ p m ω) := by
        ext ω
        rw [S.x_def (t + 1) ω, asyncSGDIter_succ, ← S.x_def t ω,
          ← S.x_def (prevIter (S.worker ω) (t + 1) (S.worker ω (t + 1))) ω, oracle_def]
        congr 1
        have hp_lt : prevIter (S.worker ω) (t + 1) (S.worker ω (t + 1)) < t + 1 :=
          prevIter_lt _ (by omega) _
        rw [← Finset.sum_product']
        symm
        rw [Finset.sum_eq_single
          (S.worker ω (t + 1), prevIter (S.worker ω) (t + 1) (S.worker ω (t + 1)))]
        · simp
        · rintro ⟨m, p⟩ _ hne
          have hcond : ¬ (S.worker ω (t + 1) = m ∧ prevIter (S.worker ω) (t + 1) m = p) := by
            rintro ⟨rfl, rfl⟩; exact hne rfl
          simp [hcond]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hp_lt⟩)
      rw [hfn]
      refine (ih t (by omega)).sub ?_
      refine memLp_sum_fun _ fun m _ ↦ memLp_sum_fun _ fun p hp ↦ ?_
      have hp_lt : p < t + 1 := Finset.mem_range.mp hp
      have hind_xp : IndepFun (S.x p) (S.ξ p m) P :=
        (S.indepFun_x_worker_xi_of_le (le_refl p) m).comp measurable_fst measurable_id
      obtain ⟨_, hg_L2, _⟩ := S.memLp_gradSample_of_indep hind_xp
        (S.x_stronglyMeasurable p) (ih p hp_lt)
      set coeff : Ω → ℝ := fun ω ↦
        if S.worker ω (t + 1) = m ∧ prevIter (S.worker ω) (t + 1) m = p
          then S.γ ω (t + 1) else 0
      have hcoeff_m : Measurable coeff := by
        refine Measurable.ite ?_ (S.γ_measurable (t + 1)) measurable_const
        exact (measurableSet_eq_fun (S.worker_apply_measurable (t + 1)) measurable_const).inter
          (measurableSet_eq_fun (S.prevIter_measurable (t + 1) m) measurable_const)
      have hg_sm : StronglyMeasurable (fun ω ↦ S.gradSample m (S.x p ω, S.ξ p m ω)) :=
        (S.gradSample_stronglyMeasurable m).comp_measurable
          ((S.x_measurable p).prodMk (S.ξ_measurable p m))
      refine memLp_bdd_smul hcoeff_m S.stepBound_nonneg (fun ω ↦ ?_) hg_sm hg_L2
      show |(if S.worker ω (t + 1) = m ∧ prevIter (S.worker ω) (t + 1) m = p
        then S.γ ω (t + 1) else 0)| ≤ S.stepBound
      split_ifs
      · rw [abs_of_nonneg (S.γ_nonneg ω (t + 1))]; exact S.γ_le ω (t + 1)
      · rw [abs_zero]; exact S.stepBound_nonneg

/-- `gradFm m (S.x k ω)` belongs to `L²(P; E)` for every `k` and `m`. -/
theorem gradFm_x_memLp (S : HeteroAsyncSGDModel Ω Ξ E P M) (m : Fin M) (k : ℕ) :
    MemLp (fun ω ↦ S.gradFm m (S.x k ω)) 2 P := by
  have hsm : StronglyMeasurable (fun ω ↦ S.gradFm m (S.x k ω)) :=
    (S.gradFm_stronglyMeasurable m).comp_measurable (S.x_measurable k)
  have hdom : MemLp (fun ω ↦ S.lipBound * (1 + ‖S.x k ω‖)) 2 P :=
    ((memLp_const (1 : ℝ)).add (S.x_memLp k).norm).const_mul S.lipBound
  refine hdom.of_le hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg S.lipBound_nonneg (by positivity))]
  exact S.gradFm_norm_le m (S.x k ω)

/-- `g_k(ω) = gradSample (m_k) (x_k, ξ_k^{m_k})` is strongly measurable and in `L²(P; E)`. -/
theorem g_stronglyMeasurable (S : HeteroAsyncSGDModel Ω Ξ E P M) (k : ℕ) :
    StronglyMeasurable (S.g k) := by
  have hfn : S.g k = fun ω ↦ ∑ m : Fin M,
      (if S.worker ω k = m then (1 : ℝ) else 0) •
        S.gradSample m (S.x k ω, S.ξ k m ω) := by
    ext ω
    rw [g_def]
    simp [Finset.sum_ite_eq]
  rw [hfn]
  classical
  refine Finset.univ.induction_on (by simp [stronglyMeasurable_const]) fun m s hm ih ↦ ?_
  simp_rw [Finset.sum_insert hm]
  refine (StronglyMeasurable.smul ?_ ?_).add ih
  · exact (Measurable.ite (measurableSet_eq_fun (S.worker_apply_measurable k) measurable_const)
      measurable_const measurable_const).stronglyMeasurable
  · exact (S.gradSample_stronglyMeasurable m).comp_measurable
      ((S.x_measurable k).prodMk (S.ξ_measurable k m))

theorem g_memLp (S : HeteroAsyncSGDModel Ω Ξ E P M) (k : ℕ) : MemLp (S.g k) 2 P := by
  have hfn : S.g k = fun ω ↦ ∑ m : Fin M,
      (if S.worker ω k = m then (1 : ℝ) else 0) •
        S.gradSample m (S.x k ω, S.ξ k m ω) := by
    ext ω
    rw [g_def]
    simp [Finset.sum_ite_eq]
  rw [hfn]
  refine memLp_sum_fun _ fun m _ ↦ ?_
  have hind := (S.indepFun_x_worker_xi_of_le (le_refl k) m).comp measurable_fst measurable_id
  obtain ⟨_, hg_L2, _⟩ := S.memLp_gradSample_of_indep hind (S.x_stronglyMeasurable k) (S.x_memLp k)
  refine memLp_bdd_smul
    (Measurable.ite (measurableSet_eq_fun (S.worker_apply_measurable k) measurable_const)
      measurable_const measurable_const)
    zero_le_one (fun ω ↦ by split_ifs <;> norm_num)
    ((S.gradSample_stronglyMeasurable m).comp_measurable
      ((S.x_measurable k).prodMk (S.ξ_measurable k m)))
    hg_L2

private theorem xHat_eq_sum_range (S : HeteroAsyncSGDModel Ω Ξ E P M) {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    S.xHat K k = fun ω ↦
      S.x k ω - ∑ m : Fin M, ∑ p ∈ Finset.range k,
        (if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
          then S.γ ω (nextIter (S.worker ω) K k m) else 0) •
            S.gradSample m (S.x p ω, S.ξ p m ω) := by
  ext ω
  have hdiff := asyncSGDIter_sub_virtualIter (S.worker ω) (S.γ ω) (S.oracle ω) (S.x₀ ω) hk1 hkK
  have hxhat : S.xHat K k ω = S.x k ω - (S.x k ω - S.xHat K k ω) := by abel
  rw [hxhat]
  congr 1
  rw [x_def, xHat_def, hdiff]
  have hsplit : ∑ m ∈ Finset.univ.erase (S.worker ω k),
      S.γ ω (nextIter (S.worker ω) K k m) •
        S.oracle ω (prevIter (S.worker ω) k m) m
          (asyncSGDIter (S.worker ω) (S.γ ω) (S.oracle ω) (S.x₀ ω)
            (prevIter (S.worker ω) k m)) =
      ∑ m : Fin M,
        (if S.worker ω k ≠ m then S.γ ω (nextIter (S.worker ω) K k m) •
            S.oracle ω (prevIter (S.worker ω) k m) m (S.x (prevIter (S.worker ω) k m) ω)
          else 0) := by
    simp_rw [← x_def]
    rw [← Finset.sum_filter]
    congr 1; ext m; simp [ne_comm]
  rw [hsplit]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hp_lt : prevIter (S.worker ω) k m < k := prevIter_lt _ hk1 m
  rw [Finset.sum_eq_single (prevIter (S.worker ω) k m)]
  · by_cases hne : S.worker ω k ≠ m <;> simp [hne, oracle_def]
  · intro p _ hpne; simp [hpne.symm]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hp_lt)

/-- Every virtual iterate `S.xHat K k` (`1 ≤ k ≤ K`) is strongly measurable. -/
theorem xHat_stronglyMeasurable (S : HeteroAsyncSGDModel Ω Ξ E P M) {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    StronglyMeasurable (S.xHat K k) := by
  rw [S.xHat_eq_sum_range hk1 hkK]
  refine (S.x_stronglyMeasurable k).sub ?_
  classical
  refine Finset.univ.induction_on (by simp [stronglyMeasurable_const]) fun m s hm ih ↦ ?_
  simp_rw [Finset.sum_insert hm]
  refine StronglyMeasurable.add ?_ ih
  refine (Finset.range k).induction_on (by simp [stronglyMeasurable_const]) fun p sp hp ihp ↦ ?_
  simp_rw [Finset.sum_insert hp]
  refine (StronglyMeasurable.smul ?_ ?_).add ihp
  · refine (Measurable.ite ?_ (S.γ_nextIter_measurable K k m) measurable_const).stronglyMeasurable
    exact (measurableSet_eq_fun (S.worker_apply_measurable k) measurable_const).compl.inter
      (measurableSet_eq_fun (S.prevIter_measurable k m) measurable_const)
  · exact (S.gradSample_stronglyMeasurable m).comp_measurable
      ((S.x_measurable p).prodMk (S.ξ_measurable p m))

/-- Every virtual iterate `S.xHat K k` (`1 ≤ k ≤ K`) belongs to `L²(P; E)`. -/
theorem xHat_memLp (S : HeteroAsyncSGDModel Ω Ξ E P M) {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    MemLp (S.xHat K k) 2 P := by
  rw [S.xHat_eq_sum_range hk1 hkK]
  refine (S.x_memLp k).sub ?_
  refine memLp_sum_fun _ fun m _ ↦ memLp_sum_fun _ fun p _ ↦ ?_
  have hind := (S.indepFun_x_worker_xi_of_le (le_refl p) m).comp measurable_fst measurable_id
  obtain ⟨_, hg_L2, _⟩ := S.memLp_gradSample_of_indep hind (S.x_stronglyMeasurable p) (S.x_memLp p)
  have hcoeff_m : Measurable (fun ω ↦
      if S.worker ω k ≠ m ∧ prevIter (S.worker ω) k m = p
        then S.γ ω (nextIter (S.worker ω) K k m) else 0) := by
    refine Measurable.ite ?_ (S.γ_nextIter_measurable K k m) measurable_const
    exact (measurableSet_eq_fun (S.worker_apply_measurable k) measurable_const).compl.inter
      (measurableSet_eq_fun (S.prevIter_measurable k m) measurable_const)
  refine memLp_bdd_smul hcoeff_m S.stepBound_nonneg (fun ω ↦ ?_)
    ((S.gradSample_stronglyMeasurable m).comp_measurable
      ((S.x_measurable p).prodMk (S.ξ_measurable p m))) hg_L2
  split_ifs
  · rw [abs_of_nonneg (S.γ_nonneg ω _)]; exact S.γ_le ω _
  · rw [abs_zero]; exact S.stepBound_nonneg

/-- Core unbiased inner-product decoupling at slot `(j, m)`: if `U : Ω → E` and `X : Ω → E` belong
to `L²(P; E)`, `c : (ℕ → Fin M) → ℝ` is bounded and measurable, and `(U, X, worker)` is independent
of `ξ j m`, then `∫ ω, c (worker ω) * ⟪g_m(X ω, ξ j m ω) - ∇F_m(X ω), U ω⟫ ∂P = 0`. -/
theorem integral_inner_gradSample_sub_eq_zero (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {j : ℕ} {m : Fin M} {X U : Ω → E} {c : (ℕ → Fin M) → ℝ} {B : ℝ}
    (hind : IndepFun (fun ω ↦ (U ω, X ω, S.worker ω)) (S.ξ j m) P)
    (hU_sm : StronglyMeasurable U) (hU_L2 : MemLp U 2 P)
    (hX_sm : StronglyMeasurable X) (hX_L2 : MemLp X 2 P)
    (hc_m : Measurable c) (hB : 0 ≤ B) (hc_abs : ∀ w, |c w| ≤ B) :
    Integrable (fun ω ↦ c (S.worker ω) * ⟪S.gradSample m (X ω, S.ξ j m ω), U ω⟫) P ∧
      Integrable (fun ω ↦ c (S.worker ω) * ⟪S.gradFm m (X ω), U ω⟫) P ∧
      ∫ ω, c (S.worker ω) * ⟪S.gradSample m (X ω, S.ξ j m ω) - S.gradFm m (X ω), U ω⟫ ∂P = 0 ∧
      ∫ ω, c (S.worker ω) * ⟪S.gradSample m (X ω, S.ξ j m ω), U ω⟫ ∂P =
        ∫ ω, c (S.worker ω) * ⟪S.gradFm m (X ω), U ω⟫ ∂P := by
  have hind_X : IndepFun X (S.ξ j m) P :=
    hind.comp (measurable_fst.comp measurable_snd) measurable_id
  obtain ⟨hδ_L2, hg_L2, _⟩ := S.memLp_gradSample_of_indep hind_X hX_sm hX_L2
  have hfm_L2 : MemLp (fun ω ↦ S.gradFm m (X ω)) 2 P := by
    have hsm : StronglyMeasurable (fun ω ↦ S.gradFm m (X ω)) :=
      (S.gradFm_stronglyMeasurable m).comp_measurable hX_sm.measurable
    have hdom : MemLp (fun ω ↦ S.lipBound * (1 + ‖X ω‖)) 2 P :=
      ((memLp_const (1 : ℝ)).add hX_L2.norm).const_mul S.lipBound
    refine hdom.of_le hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg S.lipBound_nonneg (by positivity))]
    exact S.gradFm_norm_le m (X ω)
  have hcU_L2 : MemLp (fun ω ↦ c (S.worker ω) • U ω) 2 P :=
    memLp_bdd_smul (hc_m.comp S.worker_measurable) hB (fun ω ↦ hc_abs (S.worker ω)) hU_sm hU_L2
  have hg_int : Integrable (fun ω ↦ c (S.worker ω) * ⟪S.gradSample m (X ω, S.ξ j m ω), U ω⟫) P := by
    have h := hg_L2.integrable_inner (𝕜 := ℝ) hcU_L2
    simpa [inner_smul_right] using h
  have hfm_int : Integrable (fun ω ↦ c (S.worker ω) * ⟪S.gradFm m (X ω), U ω⟫) P := by
    have h := hfm_L2.integrable_inner (𝕜 := ℝ) hcU_L2
    simpa [inner_smul_right] using h
  have hδ_int : Integrable (fun ω ↦
      c (S.worker ω) * ⟪S.gradSample m (X ω, S.ξ j m ω) - S.gradFm m (X ω), U ω⟫) P := by
    have h := hδ_L2.integrable_inner (𝕜 := ℝ) hcU_L2
    simpa [inner_smul_right] using h
  classical
  have hsepU : TopologicalSpace.IsSeparable (Set.range U) :=
    (stronglyMeasurable_iff_measurable_separable.mp hU_sm).2
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let u₀ : E := U (Classical.choice hne)
  let RU : Set E := closure (Set.range U)
  have hu₀ : u₀ ∈ RU := subset_closure ⟨Classical.choice hne, rfl⟩
  let clampU : E → E := fun u ↦ if u ∈ RU then u else u₀
  have hclampU_m : Measurable clampU :=
    Measurable.ite isClosed_closure.measurableSet measurable_id measurable_const
  have hclampU_sm : StronglyMeasurable clampU := by
    rw [stronglyMeasurable_iff_measurable_separable]
    refine ⟨hclampU_m, hsepU.closure.mono ?_⟩
    rintro y ⟨u, rfl⟩
    dsimp [clampU]
    split_ifs with hu
    · exact hu
    · exact hu₀
  set δ : E × Ξ → E := fun pz ↦ S.gradSample m pz - S.gradFm m pz.1
  have hδ_sm : StronglyMeasurable δ :=
    (S.gradSample_stronglyMeasurable m).sub
      ((S.gradFm_stronglyMeasurable m).comp_measurable measurable_fst)
  let ψ : (E × E × (ℕ → Fin M)) × Ξ → ℝ := fun q ↦
    c q.1.2.2 * ⟪δ (q.1.2.1, q.2), clampU q.1.1⟫
  have hψ_sm : StronglyMeasurable ψ := by
    have hc_part : StronglyMeasurable (fun q : (E × E × (ℕ → Fin M)) × Ξ ↦ c q.1.2.2) :=
      (hc_m.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).stronglyMeasurable
    have hδ_part : StronglyMeasurable (fun q : (E × E × (ℕ → Fin M)) × Ξ ↦ δ (q.1.2.1, q.2)) :=
      hδ_sm.comp_measurable
        (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
    have hu_part : StronglyMeasurable (fun q : (E × E × (ℕ → Fin M)) × Ξ ↦ clampU q.1.1) :=
      hclampU_sm.comp_measurable (measurable_fst.comp measurable_fst)
    exact hc_part.mul (hδ_part.inner hu_part)
  have hψ_zero : ∀ y : E × E × (ℕ → Fin M), ∫ z, ψ (y, z) ∂(P.map (S.ξ j m)) = 0 := by
    intro y
    have : IsProbabilityMeasure (P.map (S.ξ j m)) :=
      (Measure.isProbabilityMeasure_map_iff (S.ξ_measurable j m).aemeasurable).mpr inferInstance
    dsimp [ψ, δ]
    rw [integral_const_mul]
    have hint_slice : Integrable (fun z ↦ S.gradSample m (y.2.1, z) - S.gradFm m y.2.1)
        (P.map (S.ξ j m)) :=
      (S.gradSample_slice_integrable j m y.2.1).sub (integrable_const _)
    have hlin : (fun z ↦ ⟪S.gradSample m (y.2.1, z) - S.gradFm m y.2.1, clampU y.1⟫) =
        fun z ↦ (innerSL ℝ (clampU y.1)) (S.gradSample m (y.2.1, z) - S.gradFm m y.2.1) := by
      ext z; simp [real_inner_comm]
    rw [hlin, ContinuousLinearMap.integral_comp_comm _ hint_slice]
    have hmean : ∫ z, (S.gradSample m (y.2.1, z) - S.gradFm m y.2.1) ∂(P.map (S.ξ j m)) = 0 := by
      rw [integral_sub (S.gradSample_slice_integrable j m y.2.1) (integrable_const _),
        S.gradSample_unbiased j m y.2.1, integral_const, probReal_univ, one_smul, sub_self]
    rw [hmean, map_zero, mul_zero]
  have hψ_eq : (fun ω ↦ ψ ((U ω, X ω, S.worker ω), S.ξ j m ω)) =
      fun ω ↦ c (S.worker ω) * ⟪S.gradSample m (X ω, S.ξ j m ω) - S.gradFm m (X ω), U ω⟫ := by
    ext ω
    have hu_mem : U ω ∈ RU := subset_closure ⟨ω, rfl⟩
    have hcl : clampU (U ω) = U ω := ite_eq_left_iff.mpr fun h ↦ absurd hu_mem h
    simp [ψ, δ, hcl]
  have hψ_int : Integrable (fun ω ↦ ψ ((U ω, X ω, S.worker ω), S.ξ j m ω)) P := by
    rwa [hψ_eq]
  have htriple_m : Measurable (fun ω ↦ (U ω, X ω, S.worker ω)) :=
    hU_sm.measurable.prodMk (hX_sm.measurable.prodMk S.worker_measurable)
  obtain ⟨_, hzero_raw⟩ := indepFun_integral_comp_eq hind htriple_m (S.ξ_measurable j m)
    hψ_sm hψ_int hψ_zero
  rw [hψ_eq, integral_zero] at hzero_raw
  have heq_int : ∫ ω, c (S.worker ω) * ⟪S.gradSample m (X ω, S.ξ j m ω), U ω⟫ ∂P =
      ∫ ω, c (S.worker ω) * ⟪S.gradFm m (X ω), U ω⟫ ∂P := by
    have hsub_eq : (fun ω ↦
        c (S.worker ω) * ⟪S.gradSample m (X ω, S.ξ j m ω) - S.gradFm m (X ω), U ω⟫) =
        fun ω ↦ c (S.worker ω) * ⟪S.gradSample m (X ω, S.ξ j m ω), U ω⟫ -
          c (S.worker ω) * ⟪S.gradFm m (X ω), U ω⟫ := by
      ext ω; rw [inner_sub_left, mul_sub]
    have hdiff := integral_sub hg_int hfm_int
    rw [← hsub_eq] at hdiff
    linarith [hzero_raw, hdiff]
  exact ⟨hg_int, hfm_int, hzero_raw, heq_int⟩

/-- Unbiased inner product for `S.g k`: `∫ ω, c (worker ω) * ⟪S.g k ω, U ω⟫ ∂P =
∫ ω, c (worker ω) * ⟪S.gradFm (S.worker ω k) (S.x k ω), U ω⟫ ∂P` whenever `U` only depends on
slots in `usedSlots (S.worker ω) k`. -/
theorem integral_inner_g_eq (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {k : ℕ} {U : Ω → E} {c : (ℕ → Fin M) → ℝ} {B : ℝ}
    (hind : ∀ m : Fin M, IndepFun (fun ω ↦ (U ω, S.x k ω, S.worker ω)) (S.ξ k m) P)
    (hU_sm : StronglyMeasurable U) (hU_L2 : MemLp U 2 P)
    (hc_m : Measurable c) (hB : 0 ≤ B) (hc_abs : ∀ w, |c w| ≤ B) :
    Integrable (fun ω ↦ c (S.worker ω) * ⟪S.g k ω, U ω⟫) P ∧
      Integrable (fun ω ↦ c (S.worker ω) * ⟪S.gradFm (S.worker ω k) (S.x k ω), U ω⟫) P ∧
      ∫ ω, c (S.worker ω) * ⟪S.g k ω, U ω⟫ ∂P =
        ∫ ω, c (S.worker ω) * ⟪S.gradFm (S.worker ω k) (S.x k ω), U ω⟫ ∂P := by
  have hsplit_g : (fun ω ↦ c (S.worker ω) * ⟪S.g k ω, U ω⟫) =
      fun ω ↦ ∑ m : Fin M,
        (if S.worker ω k = m then c (S.worker ω) else 0) *
          ⟪S.gradSample m (S.x k ω, S.ξ k m ω), U ω⟫ := by
    ext ω
    rw [g_def, Finset.sum_eq_single (S.worker ω k)]
    · simp
    · intro m _ hm; simp [hm.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsplit_fm : (fun ω ↦ c (S.worker ω) * ⟪S.gradFm (S.worker ω k) (S.x k ω), U ω⟫) =
      fun ω ↦ ∑ m : Fin M,
        (if S.worker ω k = m then c (S.worker ω) else 0) *
          ⟪S.gradFm m (S.x k ω), U ω⟫ := by
    ext ω
    rw [Finset.sum_eq_single (S.worker ω k)]
    · simp
    · intro m _ hm; simp [hm.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hterm : ∀ m : Fin M,
      Integrable (fun ω ↦ (if S.worker ω k = m then c (S.worker ω) else 0) *
        ⟪S.gradSample m (S.x k ω, S.ξ k m ω), U ω⟫) P ∧
      Integrable (fun ω ↦ (if S.worker ω k = m then c (S.worker ω) else 0) *
        ⟪S.gradFm m (S.x k ω), U ω⟫) P ∧
      ∫ ω, (if S.worker ω k = m then c (S.worker ω) else 0) *
        ⟪S.gradSample m (S.x k ω, S.ξ k m ω), U ω⟫ ∂P =
      ∫ ω, (if S.worker ω k = m then c (S.worker ω) else 0) *
        ⟪S.gradFm m (S.x k ω), U ω⟫ ∂P := by
    intro m
    let cm : (ℕ → Fin M) → ℝ := fun w ↦ if w k = m then c w else 0
    have hcm_m : Measurable cm :=
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
        hc_m measurable_const
    have hcm_abs : ∀ w, |cm w| ≤ B := fun w ↦ by
      dsimp [cm]; split_ifs
      · exact hc_abs w
      · rw [abs_zero]; exact hB
    obtain ⟨h1, h2, _, h4⟩ := S.integral_inner_gradSample_sub_eq_zero (hind m) hU_sm hU_L2
      (S.x_stronglyMeasurable k) (S.x_memLp k) hcm_m hB hcm_abs
    exact ⟨h1, h2, h4⟩
  rw [hsplit_g, hsplit_fm]
  refine ⟨integrable_finset_sum_fun _ fun m _ ↦ (hterm m).1,
    integrable_finset_sum_fun _ fun m _ ↦ (hterm m).2.1, ?_⟩
  rw [integral_finset_sum_eq _ fun m _ ↦ (hterm m).1,
    integral_finset_sum_eq _ fun m _ ↦ (hterm m).2.1]
  exact Finset.sum_congr rfl fun m _ ↦ (hterm m).2.2

/-- Conditional variance bound for `S.g k`:
`∫ ω, c (worker ω) * ‖S.g k ω - S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 ∂P ≤
∫ ω, c (worker ω) * S.σ ^ 2 ∂P` for any bounded measurable `c w ≥ 0`. -/
theorem integral_norm_g_sub_sq_le (S : HeteroAsyncSGDModel Ω Ξ E P M)
    (k : ℕ) {c : (ℕ → Fin M) → ℝ} {B : ℝ}
    (hc_m : Measurable c) (hc_nn : ∀ w, 0 ≤ c w) (hc_le : ∀ w, c w ≤ B) :
    Integrable (fun ω ↦ c (S.worker ω) * ‖S.g k ω - S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2) P ∧
      ∫ ω, c (S.worker ω) * ‖S.g k ω - S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 ∂P ≤
        ∫ ω, c (S.worker ω) * S.σ ^ 2 ∂P := by
  have hB : 0 ≤ B := (hc_nn (fun _ ↦ ⟨0, NeZero.pos M⟩)).trans (hc_le _)
  have hsplit : (fun ω ↦ c (S.worker ω) * ‖S.g k ω - S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2) =
      fun ω ↦ ∑ m : Fin M,
        (if S.worker ω k = m then c (S.worker ω) else 0) *
          ‖S.gradSample m (S.x k ω, S.ξ k m ω) - S.gradFm m (S.x k ω)‖ ^ 2 := by
    ext ω
    rw [g_def, Finset.sum_eq_single (S.worker ω k)]
    · simp
    · intro m _ hm; simp [hm.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsplit_rhs : (fun ω ↦ c (S.worker ω) * S.σ ^ 2) =
      fun ω ↦ ∑ m : Fin M, (if S.worker ω k = m then c (S.worker ω) else 0) * S.σ ^ 2 := by
    ext ω
    rw [Finset.sum_eq_single (S.worker ω k)]
    · simp
    · intro m _ hm; simp [hm.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hterm : ∀ m : Fin M,
      Integrable (fun ω ↦ (if S.worker ω k = m then c (S.worker ω) else 0) *
        ‖S.gradSample m (S.x k ω, S.ξ k m ω) - S.gradFm m (S.x k ω)‖ ^ 2) P ∧
      Integrable (fun ω ↦ (if S.worker ω k = m then c (S.worker ω) else 0) * S.σ ^ 2) P ∧
      ∫ ω, (if S.worker ω k = m then c (S.worker ω) else 0) *
        ‖S.gradSample m (S.x k ω, S.ξ k m ω) - S.gradFm m (S.x k ω)‖ ^ 2 ∂P ≤
      ∫ ω, (if S.worker ω k = m then c (S.worker ω) else 0) * S.σ ^ 2 ∂P := by
    intro m
    let cm : (ℕ → Fin M) → ℝ := fun w ↦ if w k = m then c w else 0
    have hcm_m : Measurable cm :=
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
        hc_m measurable_const
    have hcm_nn : ∀ w, 0 ≤ cm w := fun w ↦ by
      dsimp [cm]; split_ifs
      · exact hc_nn w
      · exact le_rfl
    have hcm_le : ∀ w, cm w ≤ B := fun w ↦ by
      dsimp [cm]; split_ifs
      · exact hc_le w
      · exact hB
    have hind := S.indepFun_x_worker_xi_of_le (le_refl k) m
    have hind_x : IndepFun (S.x k) (S.ξ k m) P := hind.comp measurable_fst measurable_id
    obtain ⟨hδ_L2, _, _⟩ := S.memLp_gradSample_of_indep hind_x (S.x_stronglyMeasurable k)
      (S.x_memLp k)
    have hδ_sq_int : Integrable (fun ω ↦
        ‖S.gradSample m (S.x k ω, S.ξ k m ω) - S.gradFm m (S.x k ω)‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hδ_L2.aestronglyMeasurable).mp hδ_L2
    have hlhs_int : Integrable (fun ω ↦ cm (S.worker ω) *
        ‖S.gradSample m (S.x k ω, S.ξ k m ω) - S.gradFm m (S.x k ω)‖ ^ 2) P := by
      refine (hδ_sq_int.const_mul B).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact ((hcm_m.comp S.worker_measurable).mul
          ((continuous_pow 2).measurable.comp
            (((S.gradSample_stronglyMeasurable m).comp_measurable
              ((S.x_measurable k).prodMk (S.ξ_measurable k m))).sub
              ((S.gradFm_stronglyMeasurable m).comp_measurable
                (S.x_measurable k))).norm.measurable)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (hcm_nn _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hcm_le _) (sq_nonneg _)
    have hrhs_int : Integrable (fun ω ↦ cm (S.worker ω) * S.σ ^ 2) P := by
      refine ((integrable_const (B * S.σ ^ 2))).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact ((hcm_m.comp S.worker_measurable).mul measurable_const).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (hcm_nn _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hcm_le _) (sq_nonneg _)
    let ψ : (E × (ℕ → Fin M)) × Ξ → ℝ := fun q ↦
      cm q.1.2 * ‖S.gradSample m (q.1.1, q.2) - S.gradFm m q.1.1‖ ^ 2
    let φ : E × (ℕ → Fin M) → ℝ := fun y ↦ cm y.2 * S.σ ^ 2
    have hψ_m : Measurable ψ :=
      (hcm_m.comp (measurable_snd.comp measurable_fst)).mul
        ((continuous_pow 2).measurable.comp
          (((S.gradSample_stronglyMeasurable m).comp_measurable
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
            ((S.gradFm_stronglyMeasurable m).comp_measurable
              (measurable_fst.comp measurable_fst))).norm.measurable)
    have hle : ∫ ω, ψ ((S.x k ω, S.worker ω), S.ξ k m ω) ∂P ≤
        ∫ ω, φ (S.x k ω, S.worker ω) ∂P :=
      indepFun_integral_comp_le hind ((S.x_measurable k).prodMk S.worker_measurable)
        (S.ξ_measurable k m) hψ_m hlhs_int hrhs_int fun y ↦ by
          dsimp [ψ, φ]
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (S.gradSample_variance_le k m y.1).2 (hcm_nn y.2)
    exact ⟨hlhs_int, hrhs_int, hle⟩
  rw [hsplit, hsplit_rhs]
  refine ⟨integrable_finset_sum_fun _ fun m _ ↦ (hterm m).1, ?_⟩
  rw [integral_finset_sum_eq _ fun m _ ↦ (hterm m).1,
    integral_finset_sum_eq _ fun m _ ↦ (hterm m).2.1]
  exact Finset.sum_le_sum fun m _ ↦ (hterm m).2.2

/-- Second-moment decomposition `∫ ω, c (worker ω) * ‖S.g k ω‖ ^ 2 ∂P ≤
∫ ω, c (worker ω) * (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2) ∂P` for bounded
measurable `c w ≥ 0`. -/
theorem integral_norm_g_sq_le (S : HeteroAsyncSGDModel Ω Ξ E P M)
    (k : ℕ) {c : (ℕ → Fin M) → ℝ} {B : ℝ}
    (hc_m : Measurable c) (hc_nn : ∀ w, 0 ≤ c w) (hc_le : ∀ w, c w ≤ B) :
    Integrable (fun ω ↦ c (S.worker ω) * ‖S.g k ω‖ ^ 2) P ∧
      Integrable (fun ω ↦
        c (S.worker ω) * (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2)) P ∧
      ∫ ω, c (S.worker ω) * ‖S.g k ω‖ ^ 2 ∂P ≤
        ∫ ω, c (S.worker ω) * (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2) ∂P := by
  have hB : 0 ≤ B := (hc_nn (fun _ ↦ ⟨0, NeZero.pos M⟩)).trans (hc_le _)
  have hgradFm_fn : (fun ω ↦ S.gradFm (S.worker ω k) (S.x k ω)) =
      fun ω ↦ ∑ m : Fin M,
        (if S.worker ω k = m then (1 : ℝ) else 0) • S.gradFm m (S.x k ω) := by
    ext ω
    rw [Finset.sum_eq_single (S.worker ω k)]
    · simp
    · intro m _ hm; simp [hm.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hgradFm_sm : StronglyMeasurable (fun ω ↦ S.gradFm (S.worker ω k) (S.x k ω)) := by
    rw [hgradFm_fn]
    classical
    refine Finset.univ.induction_on (by simp [stronglyMeasurable_const]) fun m s hm ih ↦ ?_
    simp_rw [Finset.sum_insert hm]
    refine (StronglyMeasurable.smul ?_ ?_).add ih
    · exact (Measurable.ite (measurableSet_eq_fun (S.worker_apply_measurable k) measurable_const)
        measurable_const measurable_const).stronglyMeasurable
    · exact (S.gradFm_stronglyMeasurable m).comp_measurable (S.x_measurable k)
  have hgradFm_L2 : MemLp (fun ω ↦ S.gradFm (S.worker ω k) (S.x k ω)) 2 P := by
    rw [hgradFm_fn]
    refine memLp_sum_fun _ fun m _ ↦ ?_
    refine memLp_bdd_smul
      (Measurable.ite (measurableSet_eq_fun (S.worker_apply_measurable k) measurable_const)
        measurable_const measurable_const)
      zero_le_one (fun ω ↦ by split_ifs <;> norm_num)
      ((S.gradFm_stronglyMeasurable m).comp_measurable (S.x_measurable k))
      (S.gradFm_x_memLp m k)
  have hg_sq_int : Integrable (fun ω ↦ c (S.worker ω) * ‖S.g k ω‖ ^ 2) P := by
    have h1 : Integrable (fun ω ↦ ‖S.g k ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (S.g_stronglyMeasurable k).aestronglyMeasurable).mp
        (S.g_memLp k)
    refine (h1.const_mul B).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact ((hc_m.comp S.worker_measurable).mul
        ((continuous_pow 2).measurable.comp
          (S.g_stronglyMeasurable k).norm.measurable)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hc_nn _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hc_le _) (sq_nonneg _)
  have hfm_sq_int : Integrable (fun ω ↦
      c (S.worker ω) * ‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2) P := by
    have h1 : Integrable (fun ω ↦ ‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hgradFm_L2.aestronglyMeasurable).mp hgradFm_L2
    refine (h1.const_mul B).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact ((hc_m.comp S.worker_measurable).mul
        ((continuous_pow 2).measurable.comp
          hgradFm_sm.norm.measurable)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hc_nn _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hc_le _) (sq_nonneg _)
  have hσ_int : Integrable (fun ω ↦ c (S.worker ω) * S.σ ^ 2) P := by
    refine ((integrable_const (B * S.σ ^ 2))).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact ((hc_m.comp S.worker_measurable).mul measurable_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hc_nn _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hc_le _) (sq_nonneg _)
  have hrhs_int : Integrable (fun ω ↦
      c (S.worker ω) * (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2)) P := by
    have heq : (fun ω ↦
        c (S.worker ω) * (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2)) =
        fun ω ↦ c (S.worker ω) * ‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 +
          c (S.worker ω) * S.σ ^ 2 := by
      ext ω; ring
    rw [heq]; exact hfm_sq_int.add hσ_int
  have horth : ∫ ω, c (S.worker ω) *
      ⟪S.g k ω - S.gradFm (S.worker ω k) (S.x k ω),
        S.gradFm (S.worker ω k) (S.x k ω)⟫ ∂P = 0 := by
    have hsplit : (fun ω ↦ c (S.worker ω) *
        ⟪S.g k ω - S.gradFm (S.worker ω k) (S.x k ω),
          S.gradFm (S.worker ω k) (S.x k ω)⟫) =
        fun ω ↦ ∑ m : Fin M,
          (if S.worker ω k = m then c (S.worker ω) else 0) *
            ⟪S.gradSample m (S.x k ω, S.ξ k m ω) - S.gradFm m (S.x k ω),
              S.gradFm m (S.x k ω)⟫ := by
      ext ω
      rw [g_def, Finset.sum_eq_single (S.worker ω k)]
      · simp
      · intro m _ hm; simp [hm.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hterm : ∀ m : Fin M,
        Integrable (fun ω ↦ (if S.worker ω k = m then c (S.worker ω) else 0) *
          ⟪S.gradSample m (S.x k ω, S.ξ k m ω) - S.gradFm m (S.x k ω),
            S.gradFm m (S.x k ω)⟫) P ∧
        ∫ ω, (if S.worker ω k = m then c (S.worker ω) else 0) *
          ⟪S.gradSample m (S.x k ω, S.ξ k m ω) - S.gradFm m (S.x k ω),
            S.gradFm m (S.x k ω)⟫ ∂P = 0 := by
      intro m
      let cm : (ℕ → Fin M) → ℝ := fun w ↦ if w k = m then c w else 0
      have hcm_m : Measurable cm :=
        Measurable.ite (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
          hc_m measurable_const
      have hcm_abs : ∀ w, |cm w| ≤ B := fun w ↦ by
        dsimp [cm]; split_ifs
        · rw [abs_of_nonneg (hc_nn w)]; exact hc_le w
        · rw [abs_zero]; exact hB
      have hind := S.indepFun_x_worker_xi_of_le (le_refl k) m
      have hind3 : IndepFun (fun ω ↦ (S.gradFm m (S.x k ω), S.x k ω, S.worker ω))
          (S.ξ k m) P := by
        have hc := hind.comp
          (((S.gradFm_measurable m).comp measurable_fst).prodMk
            (measurable_fst.prodMk measurable_snd))
          measurable_id
        simpa [Function.comp_def] using hc
      obtain ⟨h1, h2, h3, _⟩ := S.integral_inner_gradSample_sub_eq_zero hind3
        ((S.gradFm_stronglyMeasurable m).comp_measurable (S.x_measurable k))
        (S.gradFm_x_memLp m k) (S.x_stronglyMeasurable k) (S.x_memLp k) hcm_m hB hcm_abs
      have hsub_eq : (fun ω ↦ cm (S.worker ω) *
          ⟪S.gradSample m (S.x k ω, S.ξ k m ω) - S.gradFm m (S.x k ω),
            S.gradFm m (S.x k ω)⟫) =
          fun ω ↦ cm (S.worker ω) *
              ⟪S.gradSample m (S.x k ω, S.ξ k m ω), S.gradFm m (S.x k ω)⟫ -
            cm (S.worker ω) * ⟪S.gradFm m (S.x k ω), S.gradFm m (S.x k ω)⟫ := by
        ext ω; rw [inner_sub_left, mul_sub]
      rw [hsub_eq]
      exact ⟨h1.sub h2, by rwa [← hsub_eq]⟩
    rw [hsplit, integral_finset_sum_eq _ fun m _ ↦ (hterm m).1]
    exact Finset.sum_eq_zero fun m _ ↦ (hterm m).2
  obtain ⟨hvar_int, hvar_le⟩ := S.integral_norm_g_sub_sq_le k hc_m hc_nn hc_le
  have hpyth : ∀ ω, c (S.worker ω) * ‖S.g k ω‖ ^ 2 =
      (c (S.worker ω) * ‖S.g k ω - S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 +
        c (S.worker ω) * ‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2) +
        2 * (c (S.worker ω) *
          ⟪S.g k ω - S.gradFm (S.worker ω k) (S.x k ω),
            S.gradFm (S.worker ω k) (S.x k ω)⟫) := by
    intro ω
    set u : E := S.g k ω - S.gradFm (S.worker ω k) (S.x k ω)
    set v : E := S.gradFm (S.worker ω k) (S.x k ω)
    have hgv : S.g k ω = u + v := by simp [u, v]
    rw [hgv, norm_add_sq_real]
    ring
  have horth_int : Integrable (fun ω ↦ c (S.worker ω) *
      ⟪S.g k ω - S.gradFm (S.worker ω k) (S.x k ω),
        S.gradFm (S.worker ω k) (S.x k ω)⟫) P := by
    have heq : (fun ω ↦ c (S.worker ω) *
        ⟪S.g k ω - S.gradFm (S.worker ω k) (S.x k ω),
          S.gradFm (S.worker ω k) (S.x k ω)⟫) =
        fun ω ↦ (1 / 2 : ℝ) *
          (c (S.worker ω) * ‖S.g k ω‖ ^ 2 -
            (c (S.worker ω) * ‖S.g k ω - S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 +
              c (S.worker ω) * ‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2)) := by
      ext ω; rw [hpyth ω]; ring
    rw [heq]
    exact (hg_sq_int.sub (hvar_int.add hfm_sq_int)).const_mul _
  have hid_int : ∫ ω, c (S.worker ω) * ‖S.g k ω‖ ^ 2 ∂P =
      ∫ ω, c (S.worker ω) * ‖S.g k ω - S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 ∂P +
        ∫ ω, c (S.worker ω) * ‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 ∂P := by
    calc ∫ ω, c (S.worker ω) * ‖S.g k ω‖ ^ 2 ∂P
        = ∫ ω, ((c (S.worker ω) * ‖S.g k ω - S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 +
            c (S.worker ω) * ‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2) +
            2 * (c (S.worker ω) *
              ⟪S.g k ω - S.gradFm (S.worker ω k) (S.x k ω),
                S.gradFm (S.worker ω k) (S.x k ω)⟫)) ∂P := by
          simp_rw [hpyth]
      _ = ∫ ω, (c (S.worker ω) * ‖S.g k ω - S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 +
            c (S.worker ω) * ‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2) ∂P +
          ∫ ω, 2 * (c (S.worker ω) *
            ⟪S.g k ω - S.gradFm (S.worker ω k) (S.x k ω),
              S.gradFm (S.worker ω k) (S.x k ω)⟫) ∂P :=
          integral_add (hvar_int.add hfm_sq_int) (horth_int.const_mul 2)
      _ = ∫ ω, c (S.worker ω) * ‖S.g k ω - S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 ∂P +
            ∫ ω, c (S.worker ω) * ‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 ∂P := by
          rw [integral_add hvar_int hfm_sq_int, integral_const_mul, horth, mul_zero, add_zero]
  refine ⟨hg_sq_int, hrhs_int, ?_⟩
  have hrhs_split : ∫ ω, c (S.worker ω) * (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2) ∂P =
      ∫ ω, c (S.worker ω) * ‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 ∂P +
        ∫ ω, c (S.worker ω) * S.σ ^ 2 ∂P := by
    have heq : (fun ω ↦ c (S.worker ω) * (‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 + S.σ ^ 2)) =
        fun ω ↦ c (S.worker ω) * ‖S.gradFm (S.worker ω k) (S.x k ω)‖ ^ 2 +
          c (S.worker ω) * S.σ ^ 2 := by
      ext ω; ring
    rw [heq]; exact integral_add hfm_sq_int hσ_int
  linarith [hid_int, hvar_le, hrhs_split]

/-- Strong measurability of masked `evalIterOnSlots` on the product bundle
`E × (ℕ → Fin M) × (∀ _r : I, Ξ)` uniformly for all steps `k` (after clamping `pt₀` to
`closure (Set.range S.x₀)`). -/
theorem evalIterOnSlots_bundle_measurable (S : HeteroAsyncSGDModel Ω Ξ E P M)
    (I : Finset (ℕ × Fin M)) (z₀ : Ξ) :
    ∃ clamp : E → E,
      (∀ ω, clamp (S.x₀ ω) = S.x₀ ω) ∧
      ∀ k : ℕ, Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
        S.evalIterOnSlots (clamp b.1) b.2.1
          (fun pm ↦ if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) k) := by
  classical
  have hsep : TopologicalSpace.IsSeparable (Set.range S.x₀) :=
    (stronglyMeasurable_iff_measurable_separable.mp S.x₀_stronglyMeasurable).2
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let p₀ : E := S.x₀ (Classical.choice hne)
  let R : Set E := Set.range S.x₀
  have hp₀ : p₀ ∈ R := ⟨Classical.choice hne, rfl⟩
  let clamp : E → E := fun u ↦ if u ∈ closure R then u else p₀
  have hclamp_m : Measurable clamp :=
    Measurable.ite isClosed_closure.measurableSet measurable_id measurable_const
  have hclamp_sm : StronglyMeasurable clamp := by
    rw [stronglyMeasurable_iff_measurable_separable]
    refine ⟨hclamp_m, hsep.closure.mono ?_⟩
    rintro y ⟨u, rfl⟩
    dsimp [clamp]; split_ifs with hu
    · exact hu
    · exact subset_closure hp₀
  have hw_m : Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦ b.2.1) :=
    measurable_fst.comp measurable_snd
  have hz_m : ∀ pm : ℕ × Fin M,
      Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
        if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) := by
    intro pm
    by_cases hpm : pm ∈ I
    · have hfn : (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
          if h : pm ∈ I then b.2.2 ⟨pm, h⟩ else z₀) = fun b ↦ b.2.2 ⟨pm, hpm⟩ := by
        ext b; simp [hpm]
      rw [hfn]
      exact (measurable_pi_apply (⟨pm, hpm⟩ : I)).comp (measurable_snd.comp measurable_snd)
    · have hfn : (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦
          if h : pm ∈ I then b.2.2 ⟨pm, h⟩ else z₀) = fun _ ↦ z₀ := by
        ext b; simp [hpm]
      rw [hfn]; exact measurable_const
  refine ⟨clamp, fun ω ↦ ?_, fun k ↦ ?_⟩
  · have hx_mem : S.x₀ ω ∈ closure R := subset_closure ⟨ω, rfl⟩
    exact ite_eq_left_iff.mpr fun h ↦ absurd hx_mem h
  · exact (S.evalIterOnSlots_comp_stronglyMeasurable
      (hclamp_sm.comp_measurable measurable_fst) hw_m hz_m k).measurable

/-- Conditional slot-disjointness independence: if `cond : (ℕ → Fin M) → Prop` is measurable and
for every schedule `w` satisfying `cond w`, slot `(j, m)` is absent from
`usedSlots w p ∪ usedSlots w q`, then
`(if cond (worker ω) then S.x p ω else S.x₀ ω, if cond (worker ω) then S.x q ω else S.x₀ ω,`
`worker ω)` is independent of `S.ξ j m`. -/
theorem indepFun_ite_x_pair_worker_xi (S : HeteroAsyncSGDModel Ω Ξ E P M)
    {cond : (ℕ → Fin M) → Prop} [DecidablePred cond] (hcond_m : MeasurableSet {w | cond w})
    {p q j : ℕ} {m : Fin M}
    (hdisj : ∀ w, cond w → (j, m) ∉ usedSlots w p ∧ (j, m) ∉ usedSlots w q) :
    IndepFun
      (fun ω ↦
        (if cond (S.worker ω) then S.x p ω else S.x₀ ω,
         if cond (S.worker ω) then S.x q ω else S.x₀ ω,
         S.worker ω))
      (S.ξ j m) P := by
  classical
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let z₀ : Ξ := S.ξ 0 ⟨0, NeZero.pos M⟩ (Classical.choice hne)
  let I : Finset (ℕ × Fin M) := ((Finset.range (max p q)) ×ˢ Finset.univ).erase (j, m)
  have hnot : (j, m) ∉ I := Finset.notMem_erase _ _
  obtain ⟨clamp, hclamp_x₀, heval_m⟩ := S.evalIterOnSlots_bundle_measurable I z₀
  have hw_m : Measurable (fun b : E × (ℕ → Fin M) × (∀ _r : I, Ξ) ↦ b.2.1) :=
    measurable_fst.comp measurable_snd
  let Φ : E × (ℕ → Fin M) × (∀ _r : I, Ξ) → E × E × (ℕ → Fin M) := fun b ↦
    (if cond b.2.1 then
        S.evalIterOnSlots (clamp b.1) b.2.1
          (fun pm ↦ if hpm : pm ∈ I then b.2.2 ⟨pm, hpm⟩ else z₀) p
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
    exact (Measurable.ite hc_set (heval_m p) (heval_m 0)).prodMk
      ((Measurable.ite hc_set (heval_m q) (heval_m 0)).prodMk hw_m)
  have hind := (S.indepFun_slots_of_notMem hnot).comp hΦ_m measurable_id
  have hx0_eval : ∀ ω, S.x₀ ω =
      S.evalIterOnSlots (S.x₀ ω) (S.worker ω)
        (fun pm ↦ if pm ∈ I then S.ξ pm.1 pm.2 ω else z₀) 0 := fun ω ↦
    (S.x_zero ω).symm.trans
      (S.x_eq_evalIterOnSlots z₀ fun pm hpm ↦
        absurd (fst_lt_of_mem_usedSlots (S.worker ω) hpm) (by omega))
  have heq : (fun ω ↦
        (if cond (S.worker ω) then S.x p ω else S.x₀ ω,
         if cond (S.worker ω) then S.x q ω else S.x₀ ω,
         S.worker ω)) =
      (Φ ∘ fun ω ↦ (S.x₀ ω, S.worker ω, fun r : I ↦ S.ξ r.1.1 r.1.2 ω)) := by
    funext ω
    simp only [Function.comp_apply, Φ, hclamp_x₀, Prod.mk.injEq, and_true]
    refine ⟨?_, ?_⟩
    · split_ifs with hc
      · refine S.x_eq_evalIterOnSlots z₀ fun pm hpm ↦ Finset.mem_erase.mpr ⟨?_, ?_⟩
        · rintro rfl; exact (hdisj (S.worker ω) hc).1 hpm
        · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
            (lt_of_lt_of_le (fst_lt_of_mem_usedSlots (S.worker ω) hpm) (le_max_left _ _)),
            Finset.mem_univ _⟩
      · exact hx0_eval ω
    · split_ifs with hc
      · refine S.x_eq_evalIterOnSlots z₀ fun pm hpm ↦ Finset.mem_erase.mpr ⟨?_, ?_⟩
        · rintro rfl; exact (hdisj (S.worker ω) hc).2 hpm
        · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
            (lt_of_lt_of_le (fst_lt_of_mem_usedSlots (S.worker ω) hpm) (le_max_right _ _)),
            Finset.mem_univ _⟩
      · exact hx0_eval ω
  rw [heq]
  exact hind

end HeteroAsyncSGDModel

end Papers.arxiv_2206_07638
