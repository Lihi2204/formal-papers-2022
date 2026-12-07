module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v4), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.MeasureSplit

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inductive `L²` Trajectory Membership and Bochner Integrability (`t ≤ T`)

Generic `L²` growth, variance, and orthogonality helpers together with inductive `MemLp ... 2`
membership of all five `DIAMOND` trajectory components and derived Bochner `Integrable`
guarantees for every finite-horizon iterate `t ≤ T` under `arXiv:2212.02376v4`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.norm_sub_sq_le_two'`,
  `Papers.arxiv_2212_02376.norm_add_sq_le_two'`,
  `Papers.arxiv_2212_02376.norm_add3_sq_le_three'`,
  `Papers.arxiv_2212_02376.memLp_two_withLp_iff`,
  `Papers.arxiv_2212_02376.integral_norm_sub_integral_sq_le`,
  `Papers.arxiv_2212_02376.integral_norm_add_sq_of_integral_eq_zero`.
* `Papers.arxiv_2212_02376.diamondIter_memLp_two`,
  `Papers.arxiv_2212_02376.memLp_diamondIter_x`,
  `Papers.arxiv_2212_02376.memLp_diamondIter_y`,
  `Papers.arxiv_2212_02376.memLp_diamondIter_p`,
  `Papers.arxiv_2212_02376.memLp_diamondIter_v`,
  `Papers.arxiv_2212_02376.memLp_diamondIter_u`.
* Derived Bochner `Integrable` lemmas (`integrable_globalUpperObj_mean`,
  `integrable_norm_errF_sq`, `integrable_norm_errG_sq`, `integrable_norm_errF_apply_sq`,
  `integrable_norm_errG_apply_sq`, `integrable_norm_partialGradY_sq`,
  `integrable_norm_biasVec_sq`, `integrable_norm_y_sub_yStar_sq`,
  `integrable_norm_y_sub_yStar_apply_sq`, `integrable_norm_x_sub_mean_sq`,
  `integrable_norm_u_sub_mean_sq`, `integrable_norm_consensusMean_u_sq`,
  `integrable_norm_grad_globalUpperObj_sq`, `integrable_norm_p_sub_sq`,
  `integrable_norm_x_sub_sq`, `integrable_norm_x_apply_sub_sq`,
  `integrable_potentialBase`, `integrable_potentialW`, `integrable_convMetric`,
  `integrable_stationaryPointMetric`).

## Source correspondence

Anchored to compiled `arXiv:2212.02376v4`:

* `Sec4_Algorithm.tex:39-105`, `Sec5_ConvergenceAnalysis.tex:47-97`, `182-321`:
  `L²` measurability and Bochner integrability foundation for Steps 1–7 and Theorem 1.
-/

public section

open Filter MeasureTheory Optimization.Bilevel Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2212_02376

/-! ### 1. Generic `L²` Growth, Variance, and Orthogonality Helpers -/

section L2Helpers

/-- Elementary two-term squared norm inequality `‖u - v‖² ≤ 2‖u‖² + 2‖v‖²`. -/
theorem norm_sub_sq_le_two' {G : Type*} [SeminormedAddCommGroup G] (u v : G) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := norm_sub_le u v
  nlinarith [norm_nonneg (u - v), norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]

/-- Elementary two-term squared norm inequality `‖u + v‖² ≤ 2‖u‖² + 2‖v‖²`. -/
theorem norm_add_sq_le_two' {G : Type*} [SeminormedAddCommGroup G] (u v : G) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [sub_neg_eq_add, norm_neg] using norm_sub_sq_le_two' u (-v)

/-- Elementary three-term squared norm inequality `‖u + v + w‖² ≤ 3‖u‖² + 3‖v‖² + 3‖w‖²`. -/
theorem norm_add3_sq_le_three' {G : Type*} [SeminormedAddCommGroup G] (u v w : G) :
    ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have h1 : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 : (‖u‖ + ‖v‖ + ‖w‖) ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]
  nlinarith [norm_nonneg (u + v + w), norm_nonneg u, norm_nonneg v, norm_nonneg w]

private lemma memLp_two_of_le_mul_add {Ω G H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup G] [NormedAddCommGroup H]
    {f : Ω → G} (hf : MemLp f 2 μ) {g : Ω → H} (hg_asm : AEStronglyMeasurable g μ)
    {a b : ℝ} (hbound : ∀ ω, ‖g ω‖ ≤ a * ‖f ω‖ + b) :
    MemLp g 2 μ := by
  have hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hdom : Integrable (fun ω ↦ 2 * a ^ 2 * ‖f ω‖ ^ 2 + 2 * b ^ 2) μ :=
    (hf_sq.const_mul (2 * a ^ 2)).add (integrable_const (2 * b ^ 2))
  refine (memLp_two_iff_integrable_sq_norm hg_asm).mpr ?_
  refine hdom.mono' (hg_asm.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := hbound ω
  have h2 : (a * ‖f ω‖ + b) ^ 2 ≤ 2 * a ^ 2 * ‖f ω‖ ^ 2 + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (a * ‖f ω‖ - b)]
  nlinarith [norm_nonneg (g ω), norm_nonneg (f ω)]

private lemma memLp_two_prodMk {Ω G H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup G] [NormedAddCommGroup H] {f : Ω → G} {g : Ω → H}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : MemLp (fun ω ↦ (f ω, g ω)) 2 μ := by
  have hasm := hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable
  have hf_sq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg_sq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine (memLp_two_iff_integrable_sq_norm hasm).mpr
    ((hf_sq.add hg_sq).mono' (hasm.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), Prod.norm_def]
  dsimp only
  rcases max_choice ‖f ω‖ ‖g ω‖ with h | h <;> rw [h]
  · dsimp only [Pi.add_apply]; linarith [sq_nonneg ‖g ω‖]
  · dsimp only [Pi.add_apply]; linarith [sq_nonneg ‖f ω‖]

private lemma memLp_two_of_comp_snd {α β G : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [SFinite ν]
    [NormedAddCommGroup G] {F : β → G} (hF : MemLp (fun p : α × β ↦ F p.2) 2 (μ.prod ν)) :
    MemLp F 2 ν := by
  have h_asm : AEStronglyMeasurable F ν :=
    hF.aestronglyMeasurable.of_comp_snd (IsProbabilityMeasure.ne_zero μ)
  have h_sq_prod : Integrable (fun p : α × β ↦ ‖F p.2‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  obtain ⟨_, h_sq⟩ := h_sq_prod.prod_right_ae.exists
  exact (memLp_two_iff_integrable_sq_norm h_asm).mpr h_sq

private lemma integrable_sq_norm_of_memLp_two {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup G] {f : Ω → G} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private noncomputable def consensusMeanCLM (ι E : Type*) [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : StackVec ι E →L[ℝ] E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E) :
        StackVec ι E →L[ℝ] (ι → E))

private lemma consensusMeanCLM_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : StackVec ι E) :
    consensusMeanCLM ι E x = Matrix.consensusMean x := by
  simp [consensusMeanCLM, Matrix.consensusMean_apply]

private noncomputable def consensusBroadcastCLM (ι E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : E →L[ℝ] StackVec ι E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : ι ↦ ContinuousLinearMap.id ℝ E)

private lemma consensusBroadcastCLM_apply {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : E) :
    consensusBroadcastCLM ι E z = Matrix.consensusBroadcast z := by
  ext i
  simp [consensusBroadcastCLM]

private lemma memLp_consensusMean_of_memLp {Ω ι E : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Ω → StackVec ι E} (hX : MemLp X 2 μ) :
    MemLp (fun ω ↦ Matrix.consensusMean (X ω)) 2 μ := by
  have heq : (fun ω : Ω ↦ Matrix.consensusMean (X ω)) = fun ω ↦ consensusMeanCLM ι E (X ω) :=
    funext fun ω ↦ (consensusMeanCLM_apply _).symm
  rw [heq]
  exact (consensusMeanCLM ι E).comp_memLp' hX

private lemma memLp_sub_consensusBroadcast_of_memLp {Ω ι E : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Ω → StackVec ι E} (hX : MemLp X 2 μ) :
    MemLp (fun ω ↦ X ω - Matrix.consensusBroadcast (Matrix.consensusMean (X ω))) 2 μ := by
  have hmean := memLp_consensusMean_of_memLp hX
  have heq : (fun ω : Ω ↦ Matrix.consensusBroadcast (ι := ι) (Matrix.consensusMean (X ω))) =
      fun ω ↦ consensusBroadcastCLM ι E (Matrix.consensusMean (X ω)) :=
    funext fun ω ↦ (consensusBroadcastCLM_apply _).symm
  have hbc : MemLp (fun ω ↦ Matrix.consensusBroadcast (ι := ι) (Matrix.consensusMean (X ω)))
      2 μ := by
    rw [heq]; exact (consensusBroadcastCLM ι E).comp_memLp' hmean
  exact hX.sub hbc

/-- Coordinatewise characterization of `MemLp ... 2` into `PiLp 2 (fun _ : ι ↦ G)`. -/
theorem memLp_two_withLp_iff {Ω ι G : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup G]
    (f : Ω → ι → G) :
    MemLp (fun ω ↦ WithLp.toLp 2 (f ω)) 2 μ ↔ ∀ i : ι, MemLp (fun ω ↦ f ω i) 2 μ := by
  classical
  constructor
  · intro hf i
    have hcont : Continuous fun v : PiLp 2 (fun _ : ι ↦ G) ↦ v i := PiLp.continuous_apply 2 _ i
    refine (memLp_two_iff_integrable_sq_norm (hcont.comp_aestronglyMeasurable
      hf.aestronglyMeasurable)).mpr ?_
    have hf_sq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    refine hf_sq.mono' ((hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable).norm.pow 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖f ω j‖)) (Finset.mem_univ i)
  · intro hfi
    have hsingle : ∀ i : ι, Continuous fun x : G ↦
        (WithLp.toLp 2 (Pi.single i x) : PiLp 2 fun _ : ι ↦ G) := fun i ↦ by
      refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ G)).comp (continuous_pi fun j ↦ ?_)
      by_cases h : j = i
      · simpa only [h, Pi.single_eq_same] using continuous_id'
      · simpa only [Pi.single_eq_of_ne h] using continuous_const
    have hsum_eq : (fun ω ↦ WithLp.toLp 2 (f ω)) =
        fun ω ↦ ∑ i : ι, WithLp.toLp 2 (Pi.single i (f ω i)) := by
      ext ω j
      simp [Pi.single_apply]
    have hmem_single : ∀ i : ι, MemLp (fun ω ↦
        (WithLp.toLp 2 (Pi.single i (f ω i)) : PiLp 2 fun _ : ι ↦ G)) 2 μ := by
      intro i
      have hasm : AEStronglyMeasurable (fun ω ↦
          (WithLp.toLp 2 (Pi.single i (f ω i)) : PiLp 2 fun _ : ι ↦ G)) μ :=
        (hsingle i).comp_aestronglyMeasurable (hfi i).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq_norm hasm).mpr ?_
      have hi_sq := (memLp_two_iff_integrable_sq_norm (hfi i).aestronglyMeasurable).mp (hfi i)
      refine hi_sq.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [PiLp.norm_sq_eq_of_L2]
      rw [Finset.sum_eq_single i
        (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ (h (Finset.mem_univ i)).elim)]
      simp [Pi.single_eq_same]
    rw [hsum_eq]
    refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
    · exact MemLp.zero
    · intro i s hi ih
      have hadd : (fun ω ↦ ∑ j ∈ insert i s,
            (WithLp.toLp 2 (Pi.single j (f ω j)) : PiLp 2 fun _ : ι ↦ G)) =
          (fun ω ↦ (WithLp.toLp 2 (Pi.single i (f ω i)) : PiLp 2 fun _ : ι ↦ G)) +
          (fun ω ↦ ∑ j ∈ s,
            (WithLp.toLp 2 (Pi.single j (f ω j)) : PiLp 2 fun _ : ι ↦ G)) := by
        ext ω k; simp [Finset.sum_insert hi]
      rw [hadd]
      exact (hmem_single i).add ih

private lemma memLp_two_piLp_apply {Ω ι G : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Ω → PiLp 2 fun _ : ι ↦ G} (hf : MemLp f 2 μ) (i : ι) :
    MemLp (fun ω ↦ f ω i) 2 μ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ G) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ G) :
      PiLp 2 (fun _ : ι ↦ G) →L[ℝ] (ι → G))).comp_memLp' hf

/-- `L²` membership of `neumannHypergradEst ... x y` at fixed deterministic `(x, y)`. -/
theorem memLp_two_neumannEst_const {ι E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (i : ι) (x : E) (y : F) :
    MemLp (neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x y) 2
      (neumannSampleMeasure (π_f i) (π_g i) K) := by
  have := horacle.prob_f i
  have := horacle.prob_g i
  have hint := integrable_neumannHypergradEst_of_oracle horacle pm.L_g K i x y
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
  let c : E := surrogateHypergrad (P.f i) (P.g i) x y +
    biasVec P π_f π_g fStoch gStoch pm.L_g K i x y
  have hvar := hsg.integrable_var_f i x y
  have hdom : Integrable (fun s ↦
      2 * ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x y s -
        surrogateHypergrad (P.f i) (P.g i) x y -
        biasVec P π_f π_g fStoch gStoch pm.L_g K i x y‖ ^ 2 + 2 * ‖c‖ ^ 2)
      (neumannSampleMeasure (π_f i) (π_g i) K) :=
    (hvar.const_mul 2).add (integrable_const (2 * ‖c‖ ^ 2))
  refine hdom.mono' (hint.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsplit : neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x y s =
      (neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x y s -
        surrogateHypergrad (P.f i) (P.g i) x y -
        biasVec P π_f π_g fStoch gStoch pm.L_g K i x y) + c := by
    dsimp [c]; abel
  conv_lhs => rw [hsplit]
  exact norm_add_sq_le_two' _ _

/-- `L²` membership of `ζ ↦ ∂_y g_i(x, y; ζ)` at fixed deterministic `(x, y)`. -/
theorem memLp_two_gradY_const {ι E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ}
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (i : ι) (x : E) (y : F) :
    MemLp (fun ζ ↦ partialGradY (gStoch i ζ) x y) 2 (π_g i) := by
  have := horacle.prob_g i
  have hint := horacle.integrable_gradY_g i x y
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
  have hvar := hsg.integrable_var_g i x y
  have hdom : Integrable (fun ζ ↦
      2 * ‖partialGradY (gStoch i ζ) x y - partialGradY (P.g i) x y‖ ^ 2 +
        2 * ‖partialGradY (P.g i) x y‖ ^ 2) (π_g i) :=
    (hvar.const_mul 2).add (integrable_const _)
  refine hdom.mono' (hint.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun ζ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsplit : partialGradY (gStoch i ζ) x y =
      (partialGradY (gStoch i ζ) x y - partialGradY (P.g i) x y) + partialGradY (P.g i) x y := by
    abel
  conv_lhs => rw [hsplit]
  exact norm_add_sq_le_two' _ _

/-- Variance-bounded second moment `𝔼[‖Z - 𝔼[Z]‖²] ≤ 𝔼[‖Z‖²]` in any Hilbert space. -/
theorem integral_norm_sub_integral_sq_le {Ω G : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {Z : Ω → G} (hZ : MemLp Z 2 μ) :
    (∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ) ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
  let m : G := ∫ ω', Z ω' ∂μ
  have hZ_int : Integrable Z μ := hZ.integrable one_le_two
  have hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ
  have hZ_inn : Integrable (fun ω ↦ ⟪Z ω, m⟫_ℝ) μ :=
    (hZ.inner_const m).integrable one_le_two
  have hZ_inn_eq : ∫ ω, ⟪Z ω, m⟫_ℝ ∂μ = ‖m‖ ^ 2 := by
    have heq : (fun ω ↦ ⟪Z ω, m⟫_ℝ) = fun ω ↦ (innerSL ℝ m) (Z ω) := by
      ext ω; simp [real_inner_comm]
    rw [heq, (innerSL ℝ m).integral_comp_comm hZ_int]
    simp [m]
  have hexp : (fun ω ↦ ‖Z ω - m‖ ^ 2) = fun ω ↦ ‖Z ω‖ ^ 2 - 2 * ⟪Z ω, m⟫_ℝ + ‖m‖ ^ 2 := by
    ext ω; exact norm_sub_sq_real (Z ω) m
  have h1 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2 - 2 * ⟪Z ω, m⟫_ℝ) μ :=
    hZ_sq.sub (hZ_inn.const_mul 2)
  have h2 := integral_add h1 (integrable_const (‖m‖ ^ 2))
  have h3 := integral_sub hZ_sq (hZ_inn.const_mul 2)
  rw [hexp, h2, h3, integral_const_mul, hZ_inn_eq, integral_const, probReal_univ, one_smul]
  linarith [sq_nonneg ‖m‖]

/-- Conditional orthogonality `𝔼[‖u + Δ‖²] = ‖u‖² + 𝔼[‖Δ‖²]` when `𝔼[Δ] = 0`. -/
theorem integral_norm_add_sq_of_integral_eq_zero {Ω G : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (u : G) {Δ : Ω → G} (hΔ : MemLp Δ 2 μ) (hmean : ∫ ω, Δ ω ∂μ = 0) :
    (∫ ω, ‖u + Δ ω‖ ^ 2 ∂μ) = ‖u‖ ^ 2 + ∫ ω, ‖Δ ω‖ ^ 2 ∂μ := by
  have hΔ_int : Integrable Δ μ := hΔ.integrable one_le_two
  have hΔ_sq : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hΔ.aestronglyMeasurable).mp hΔ
  have hΔ_inn : Integrable (fun ω ↦ ⟪u, Δ ω⟫_ℝ) μ :=
    (hΔ.const_inner u).integrable one_le_two
  have hΔ_inn_eq : ∫ ω, ⟪u, Δ ω⟫_ℝ ∂μ = 0 := by
    have heq : (fun ω ↦ ⟪u, Δ ω⟫_ℝ) = fun ω ↦ (innerSL ℝ u) (Δ ω) := rfl
    rw [heq, (innerSL ℝ u).integral_comp_comm hΔ_int, hmean, map_zero]
  have hexp : (fun ω ↦ ‖u + Δ ω‖ ^ 2) = fun ω ↦ ‖u‖ ^ 2 + 2 * ⟪u, Δ ω⟫_ℝ + ‖Δ ω‖ ^ 2 := by
    ext ω; exact norm_add_sq_real u (Δ ω)
  have h1 : Integrable (fun ω ↦ ‖u‖ ^ 2 + 2 * ⟪u, Δ ω⟫_ℝ) μ :=
    (integrable_const (‖u‖ ^ 2)).add (hΔ_inn.const_mul 2)
  have h2 := integral_add h1 hΔ_sq
  have h3 := integral_add (integrable_const (‖u‖ ^ 2)) (hΔ_inn.const_mul 2)
  rw [hexp, h2, h3, integral_const_mul, hΔ_inn_eq, integral_const, probReal_univ, one_smul]
  ring

private lemma memLp_two_neumannEst_comp {ι E F Ξ Ζ : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {Rest : Type*} [MeasurableSpace Rest] {ν_rest : Measure Rest} [IsProbabilityMeasure ν_rest]
    {X : Rest → E × F} (hX : MemLp X 2 ν_rest) (i : ι) :
    MemLp (fun p : StepSample ι Ξ Ζ K × Rest ↦
      neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X p.2).1 (X p.2).2 (p.1 i).1)
      2 ((stepMeasure π_f π_g K).prod ν_rest) := by
  let ν_step := stepMeasure π_f π_g K
  have := isProbabilityMeasure_stepMeasure K horacle.prob_f horacle.prob_g
  have hΦ_meas : ∀ z : E × F, AEStronglyMeasurable
      (fun s : StepSample ι Ξ Ζ K ↦
        neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K z.1 z.2 (s i).1) ν_step := fun z ↦
    (integrable_neumannHypergradEst_of_oracle horacle pm.L_g K i z.1
      z.2).aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_step_fst K horacle i).quasiMeasurePreserving
  have hasm_swap : AEStronglyMeasurable
      (fun p : Rest × StepSample ι Ξ Ζ K ↦
        neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X p.1).1 (X p.1).2 (p.2 i).1)
      (ν_rest.prod ν_step) :=
    aestronglyMeasurable_caratheodory
      (Φ := fun z (s : StepSample ι Ξ Ζ K) ↦
        neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K z.1 z.2 (s i).1)
      hX.aestronglyMeasurable
      (fun s ↦ continuous_neumannHypergradEst hsf pm.L_g K i (s i).1) hΦ_meas
  have hasm : AEStronglyMeasurable
      (fun p : StepSample ι Ξ Ζ K × Rest ↦
        neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X p.2).1 (X p.2).2 (p.1 i).1)
      (ν_step.prod ν_rest) :=
    hasm_swap.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  refine (memLp_two_iff_integrable_sq_norm hasm).mpr ?_
  refine ⟨hasm.norm.pow 2, ?_⟩
  let M₀ : ℝ := ∫ s', ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K 0 0 s'‖ ^ 2
    ∂neumannSampleMeasure (π_f i) (π_g i) K
  have hM₀_nonneg : 0 ≤ M₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hX1 : MemLp (fun r ↦ (X r).1) 2 ν_rest := (ContinuousLinearMap.fst ℝ E F).comp_memLp' hX
  have hX2 : MemLp (fun r ↦ (X r).2) 2 ν_rest := (ContinuousLinearMap.snd ℝ E F).comp_memLp' hX
  have hX_sq : Integrable (fun r ↦ 2 * pm.L_K_sq K * (‖(X r).1‖ ^ 2 + ‖(X r).2‖ ^ 2) + 2 * M₀)
      ν_rest :=
    (((memLp_two_iff_integrable_sq_norm hX1.aestronglyMeasurable).mp hX1).add
      ((memLp_two_iff_integrable_sq_norm hX2.aestronglyMeasurable).mp hX2)).const_mul
        (2 * pm.L_K_sq K) |>.add (integrable_const _)
  have hlint_eq : ∫⁻ p : StepSample ι Ξ Ζ K × Rest,
      ‖‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X p.2).1 (X p.2).2 (p.1 i).1‖ ^ 2‖ₑ
      ∂(ν_step.prod ν_rest) =
      ∫⁻ r : Rest, ∫⁻ s : StepSample ι Ξ Ζ K,
        ‖‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X r).1 (X r).2 (s i).1‖ ^ 2‖ₑ
        ∂ν_step ∂ν_rest :=
    lintegral_prod_symm _ (hasm.norm.pow 2).aemeasurable.eNorm
  rw [hasFiniteIntegral_def, hlint_eq]
  have hpt : ∀ r : Rest,
      (∫⁻ s : StepSample ι Ξ Ζ K,
        ‖‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X r).1 (X r).2 (s i).1‖ ^ 2‖ₑ
        ∂ν_step) ≤
      ‖2 * pm.L_K_sq K * (‖(X r).1‖ ^ 2 + ‖(X r).2‖ ^ 2) + 2 * M₀‖ₑ := fun r ↦ by
    have hmp := measurePreserving_step_fst K horacle i
    have hr_ml' := memLp_two_neumannEst_const horacle hsg i (X r).1 (X r).2
    have hr_ml := hr_ml'.comp_measurePreserving hmp
    have hr_sq : Integrable (fun s : StepSample ι Ξ Ζ K ↦
        ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X r).1 (X r).2 (s i).1‖ ^ 2)
        ν_step :=
      (memLp_two_iff_integrable_sq_norm hr_ml.aestronglyMeasurable).mp hr_ml
    have hr_sq' : Integrable (fun s' ↦
        ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X r).1 (X r).2 s'‖ ^ 2)
        (neumannSampleMeasure (π_f i) (π_g i) K) :=
      (memLp_two_iff_integrable_sq_norm hr_ml'.aestronglyMeasurable).mp hr_ml'
    have hlin : (∫⁻ s : StepSample ι Ξ Ζ K,
        ‖‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X r).1 (X r).2 (s i).1‖ ^ 2‖ₑ
        ∂ν_step) =
        ENNReal.ofReal (∫ s : StepSample ι Ξ Ζ K,
          ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X r).1 (X r).2 (s i).1‖ ^ 2
          ∂ν_step) := by
      have h0 : ∀ s : StepSample ι Ξ Ζ K,
          0 ≤ ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K
            (X r).1 (X r).2 (s i).1‖ ^ 2 := fun _ ↦ sq_nonneg _
      have heq_l : (∫⁻ s : StepSample ι Ξ Ζ K,
          ‖‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K
            (X r).1 (X r).2 (s i).1‖ ^ 2‖ₑ ∂ν_step) =
          ∫⁻ s : StepSample ι Ξ Ζ K, ENNReal.ofReal
            (‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K
              (X r).1 (X r).2 (s i).1‖ ^ 2) ∂ν_step :=
        lintegral_congr fun s ↦ Real.eNorm_of_nonneg (h0 s)
      rw [heq_l, ← ofReal_integral_eq_lintegral_ofReal hr_sq (Eventually.of_forall h0)]
    rw [hlin]
    have h0_ml := memLp_two_neumannEst_const horacle hsg i 0 0
    have h0_sq : Integrable (fun s' ↦
        ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K 0 0 s'‖ ^ 2)
        (neumannSampleMeasure (π_f i) (π_g i) K) :=
      (memLp_two_iff_integrable_sq_norm h0_ml.aestronglyMeasurable).mp h0_ml
    have hd_sq : Integrable (fun s' ↦
        ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X r).1 (X r).2 s' -
          neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K 0 0 s'‖ ^ 2)
        (neumannSampleMeasure (π_f i) (π_g i) K) :=
      integrable_sq_norm_of_memLp_two (hr_ml'.sub h0_ml)
    have hint_le : (∫ s : StepSample ι Ξ Ζ K,
        ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X r).1 (X r).2 (s i).1‖ ^ 2
        ∂ν_step) ≤ 2 * pm.L_K_sq K * (‖(X r).1‖ ^ 2 + ‖(X r).2‖ ^ 2) + 2 * M₀ := by
      rw [integral_comp_of_measurePreserving hmp hr_sq'.aestronglyMeasurable]
      have hpt_s : ∀ s', ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K
            (X r).1 (X r).2 s'‖ ^ 2 ≤
          2 * ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X r).1 (X r).2 s' -
            neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K 0 0 s'‖ ^ 2 +
          2 * ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K 0 0 s'‖ ^ 2 := fun s' ↦ by
        have hsp : neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X r).1 (X r).2 s' =
            (neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (X r).1 (X r).2 s' -
              neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K 0 0 s') +
            neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K 0 0 s' := by abel
        conv_lhs => rw [hsp]
        exact norm_add_sq_le_two' _ _
      have hmono := integral_mono hr_sq' ((hd_sq.const_mul 2).add (h0_sq.const_mul 2)) hpt_s
      dsimp only [Pi.add_apply] at hmono
      have hadd := integral_add (hd_sq.const_mul 2) (h0_sq.const_mul 2)
      rw [hadd, integral_const_mul, integral_const_mul] at hmono
      have hsg_sq := lemma_lip_sg_sq (K := K) hlo hμL horacle hsf i (X r).1 (X r).2 0 0
      simp only [sub_zero] at hsg_sq
      linarith
    have hLK0 : 0 ≤ pm.L_K_sq K := by
      rw [BilevelParams.L_K_sq_def]; exact neumannLipSqConst_nonneg hlo.μ_g_pos hμL K
    have hrhs0 : 0 ≤ 2 * pm.L_K_sq K * (‖(X r).1‖ ^ 2 + ‖(X r).2‖ ^ 2) + 2 * M₀ := by positivity
    rw [Real.eNorm_of_nonneg hrhs0]
    exact ENNReal.ofReal_le_ofReal hint_le
  exact (lintegral_mono hpt).trans_lt hX_sq.hasFiniteIntegral.lt_top

private lemma memLp_two_gradY_comp {ι E F Ξ Ζ : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (hlo : LowerLevelAssumption P.g pm)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {Rest : Type*} [MeasurableSpace Rest] {ν_rest : Measure Rest} [IsProbabilityMeasure ν_rest]
    {X : Rest → E × F} (hX : MemLp X 2 ν_rest) (i : ι) :
    MemLp (fun p : StepSample ι Ξ Ζ K × Rest ↦
      partialGradY (gStoch i (p.1 i).2) (X p.2).1 (X p.2).2)
      2 ((stepMeasure π_f π_g K).prod ν_rest) := by
  let ν_step := stepMeasure π_f π_g K
  have := isProbabilityMeasure_stepMeasure K horacle.prob_f horacle.prob_g
  have hcont : ∀ s : StepSample ι Ξ Ζ K,
      Continuous fun z : E × F ↦ partialGradY (gStoch i (s i).2) z.1 z.2 := fun s ↦
    continuous_of_lip_withLp fun x₁ y₁ x₂ y₂ ↦ by
      simpa [dist_eq_norm] using (hsf.sample_lower (s i).2).lip_gradY i x₁ y₁ x₂ y₂
  have hΦ_meas : ∀ z : E × F, AEStronglyMeasurable
      (fun s : StepSample ι Ξ Ζ K ↦ partialGradY (gStoch i (s i).2) z.1 z.2) ν_step := fun z ↦
    (horacle.integrable_gradY_g i z.1 z.2).aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_step_snd K horacle i).quasiMeasurePreserving
  have hasm_swap : AEStronglyMeasurable
      (fun p : Rest × StepSample ι Ξ Ζ K ↦
        partialGradY (gStoch i (p.2 i).2) (X p.1).1 (X p.1).2)
      (ν_rest.prod ν_step) :=
    aestronglyMeasurable_caratheodory hX.aestronglyMeasurable hcont hΦ_meas
  have hasm : AEStronglyMeasurable
      (fun p : StepSample ι Ξ Ζ K × Rest ↦
        partialGradY (gStoch i (p.1 i).2) (X p.2).1 (X p.2).2)
      (ν_step.prod ν_rest) :=
    hasm_swap.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  refine (memLp_two_iff_integrable_sq_norm hasm).mpr ?_
  have h0_ml : MemLp (fun p : StepSample ι Ξ Ζ K × Rest ↦ partialGradY (gStoch i (p.1 i).2) 0 0)
      2 (ν_step.prod ν_rest) :=
    (memLp_two_gradY_const horacle hsg i 0 0).comp_measurePreserving
      ((measurePreserving_step_snd K horacle i).comp measurePreserving_fst)
  have h0_sq := (memLp_two_iff_integrable_sq_norm h0_ml.aestronglyMeasurable).mp h0_ml
  have hX1 : MemLp (fun r ↦ (X r).1) 2 ν_rest := (ContinuousLinearMap.fst ℝ E F).comp_memLp' hX
  have hX2 : MemLp (fun r ↦ (X r).2) 2 ν_rest := (ContinuousLinearMap.snd ℝ E F).comp_memLp' hX
  have hX1_p : MemLp (fun p : StepSample ι Ξ Ζ K × Rest ↦ (X p.2).1) 2 (ν_step.prod ν_rest) :=
    hX1.comp_measurePreserving measurePreserving_snd
  have hX2_p : MemLp (fun p : StepSample ι Ξ Ζ K × Rest ↦ (X p.2).2) 2 (ν_step.prod ν_rest) :=
    hX2.comp_measurePreserving measurePreserving_snd
  have hdom : Integrable (fun p : StepSample ι Ξ Ζ K × Rest ↦
      2 * pm.L_g ^ 2 * (‖(X p.2).1‖ ^ 2 + ‖(X p.2).2‖ ^ 2) +
        2 * ‖partialGradY (gStoch i (p.1 i).2) 0 0‖ ^ 2) (ν_step.prod ν_rest) :=
    ((((memLp_two_iff_integrable_sq_norm hX1_p.aestronglyMeasurable).mp hX1_p).add
      ((memLp_two_iff_integrable_sq_norm hX2_p.aestronglyMeasurable).mp hX2_p)).const_mul
        (2 * pm.L_g ^ 2)).add (h0_sq.const_mul 2)
  refine hdom.mono' (hasm.norm.pow 2) (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsp : partialGradY (gStoch i (p.1 i).2) (X p.2).1 (X p.2).2 =
      (partialGradY (gStoch i (p.1 i).2) (X p.2).1 (X p.2).2 -
        partialGradY (gStoch i (p.1 i).2) 0 0) +
      partialGradY (gStoch i (p.1 i).2) 0 0 := by abel
  conv_lhs => rw [hsp]
  have hlip := (hsf.sample_lower (p.1 i).2).lip_gradY i (X p.2).1 (X p.2).2 0 0
  simp only [sub_zero] at hlip
  have hsq_lip : ‖partialGradY (gStoch i (p.1 i).2) (X p.2).1 (X p.2).2 -
      partialGradY (gStoch i (p.1 i).2) 0 0‖ ^ 2 ≤
      pm.L_g ^ 2 * (‖(X p.2).1‖ ^ 2 + ‖(X p.2).2‖ ^ 2) := by
    have hnn := hlo.L_g_nonneg
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2] at h1
    exact h1
  exact (norm_add_sq_le_two' _ _).trans (by linarith)

end L2Helpers

/-! ### 2. Inductive `L²` Trajectory Membership and Bochner Integrability (`t ≤ T`) -/

section TrajectoryL2

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [InnerProductSpace ℝ F] [CompleteSpace F] in
private lemma memLp_two_of_lip_withLp {Ω G : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup G]
    {X : Ω → E} {Y : Ω → F} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {φ : E → F → G} (hcont : Continuous fun z : E × F ↦ φ z.1 z.2)
    {L : ℝ} (_hL : 0 ≤ L)
    (hbound : ∀ x y, ‖φ x y - φ 0 0‖ ≤ L * ‖WithLp.toLp 2 (x, y)‖) :
    MemLp (fun ω ↦ φ (X ω) (Y ω)) 2 μ := by
  have hasm : AEStronglyMeasurable (fun ω ↦ φ (X ω) (Y ω)) μ :=
    hcont.comp_aestronglyMeasurable (hX.aestronglyMeasurable.prodMk hY.aestronglyMeasurable)
  let Z : Ω → WithLp 2 (E × F) := fun ω ↦ WithLp.toLp 2 (X ω, Y ω)
  have hZ_cont : Continuous fun p : E × F ↦ WithLp.toLp 2 p := WithLp.prod_continuous_toLp 2 E F
  have hZ_asm : AEStronglyMeasurable Z μ :=
    hZ_cont.comp_aestronglyMeasurable (hX.aestronglyMeasurable.prodMk hY.aestronglyMeasurable)
  have hX_sq := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hY_sq := (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY
  have hZ_ml : MemLp Z 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm hZ_asm).mpr ?_
    refine (hX_sq.add hY_sq).congr (Eventually.of_forall fun ω ↦ ?_)
    simp [Z, WithLp.prod_norm_sq_eq_of_L2]
  refine memLp_two_of_le_mul_add hZ_ml hasm (a := L) (b := ‖φ 0 0‖) fun ω ↦ ?_
  calc ‖φ (X ω) (Y ω)‖ ≤ ‖φ (X ω) (Y ω) - φ 0 0‖ + ‖φ 0 0‖ := norm_le_norm_sub_add _ _
    _ ≤ L * ‖Z ω‖ + ‖φ 0 0‖ := by have := hbound (X ω) (Y ω); linarith

/-- Inductive `L²` (`MemLp ... 2`) membership of all five `DIAMOND` trajectory components
`(x_t, y_t, p_t, v_t, u_t)` for every `t ≤ T`, proved under standard Lean axioms. -/
theorem diamondIter_memLp_two {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K] (sched : DiamondSchedule) (init : DiamondInit ι E F)
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T : ℕ} : ∀ {t : ℕ}, t ≤ T →
    let μ := algMeasure T π_f π_g K
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    MemLp (fun ω ↦ (st ω).x) 2 μ ∧
    MemLp (fun ω ↦ (st ω).y) 2 μ ∧
    MemLp (fun ω ↦ (st ω).p) 2 μ ∧
    MemLp (fun ω ↦ (st ω).v) 2 μ ∧
    MemLp (fun ω ↦ (st ω).u) 2 μ
  | 0, h0 => by
    have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
    have hx : MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω 0).x) 2
        (algMeasure T π_f π_g K) := by
      have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
            (diamondIter net fStoch gStoch pm.L_g K sched init ω 0).x) =
          fun _ ↦ init.x0 := funext fun ω ↦ diamondIter_x_zero _ _ _ _ _ _ _ _
      rw [heq]
      exact memLp_const init.x0
    have hy : MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω 0).y) 2
        (algMeasure T π_f π_g K) := by
      have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
            (diamondIter net fStoch gStoch pm.L_g K sched init ω 0).y) =
          fun _ ↦ init.y0 := funext fun ω ↦ diamondIter_y_zero _ _ _ _ _ _ _ _
      rw [heq]
      exact memLp_const init.y0
    have hp : MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω 0).p) 2
        (algMeasure T π_f π_g K) := by
      refine (memLp_two_withLp_iff _).mpr fun i ↦ ?_
      have hmp := measurePreserving_sampleAt_fst (T := T) K h0 horacle i
      have h1 :=
        (memLp_two_neumannEst_const horacle hsg i (init.x0 i) (init.y0 i)).comp_measurePreserving
          hmp
      have h2 := (memLp_two_neumannEst_const horacle hsg i
        (init.xPrev i) (init.yPrev i)).comp_measurePreserving hmp
      have hp0 : (fun ω : AlgSample T ι Ξ Ζ K ↦
            (diamondIter net fStoch gStoch pm.L_g K sched init ω 0).p i) =
          fun ω : AlgSample T ι Ξ Ζ K ↦
            neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (init.x0 i) (init.y0 i)
              ((sampleAt ω 0 i).1) +
            (1 - sched.η 0) •
              ((0 : E) - neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K
                (init.xPrev i) (init.yPrev i) ((sampleAt ω 0 i).1)) :=
        funext fun ω ↦ diamondIter_p_zero_apply _ _ _ _ _ _ _ _ i
      rw [hp0]
      exact h1.add (((memLp_const (0 : E)).sub h2).const_smul (1 - sched.η 0))
    have hv : MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω 0).v) 2
        (algMeasure T π_f π_g K) := by
      refine (memLp_two_withLp_iff _).mpr fun i ↦ ?_
      have hmp := measurePreserving_sampleAt_snd (T := T) K h0 horacle i
      have h1 :=
        (memLp_two_gradY_const horacle hsg i (init.x0 i) (init.y0 i)).comp_measurePreserving hmp
      have h2 := (memLp_two_gradY_const horacle hsg i
        (init.xPrev i) (init.yPrev i)).comp_measurePreserving hmp
      have hv0 : (fun ω : AlgSample T ι Ξ Ζ K ↦
            (diamondIter net fStoch gStoch pm.L_g K sched init ω 0).v i) =
          fun ω : AlgSample T ι Ξ Ζ K ↦
            partialGradY (gStoch i (sampleAt ω 0 i).2) (init.x0 i) (init.y0 i) +
            (1 - sched.γ 0) •
              ((0 : F) - partialGradY (gStoch i (sampleAt ω 0 i).2)
                (init.xPrev i) (init.yPrev i)) :=
        funext fun ω ↦ diamondIter_v_zero_apply _ _ _ _ _ _ _ _ i
      rw [hv0]
      exact h1.add (((memLp_const (0 : F)).sub h2).const_smul (1 - sched.γ 0))
    have hu : MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω 0).u) 2
        (algMeasure T π_f π_g K) := by
      have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
            (diamondIter net fStoch gStoch pm.L_g K sched init ω 0).u) =
          fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω 0).p :=
        funext fun ω ↦ diamondIter_u_zero _ _ _ _ _ _ _ _
      rw [heq]
      exact hp
    exact ⟨hx, hy, hp, hv, hu⟩
  | t + 1, ht1 => by
    have ht : t < T := ht1
    have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
    have := isProbabilityMeasure_stepMeasure K horacle.prob_f horacle.prob_g
    obtain ⟨hx_t, hy_t, hp_t, hv_t, hu_t⟩ :=
      diamondIter_memLp_two net sched init hlo hμL horacle hsf hsg (Nat.le_of_lt ht)
    have hx_next : MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x)
        2 (algMeasure T π_f π_g K) := by
      have hMx : MemLp (fun ω ↦ Matrix.kronIdCLM (E := E) net.M
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x) 2
          (algMeasure T π_f π_g K) :=
        (Matrix.kronIdCLM (E := E) net.M).comp_memLp' hx_t
      have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
            (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x) =
          fun ω ↦
            Matrix.kronIdCLM (E := E) net.M
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
            sched.α t • (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u :=
        funext fun ω ↦ by
          rw [diamondIter_x_succ, Matrix.kronIdCLM_apply]
      rw [heq]
      exact hMx.sub (hu_t.const_smul (sched.α t))
    have hy_next : MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).y)
        2 (algMeasure T π_f π_g K) := by
      have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
            (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).y) =
          fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y -
            sched.β t • (diamondIter net fStoch gStoch pm.L_g K sched init ω t).v :=
        funext fun ω ↦ diamondIter_y_succ _ _ _ _ _ _ _ _ _
      rw [heq]
      exact hy_t.sub (hv_t.const_smul (sched.β t))
    obtain ⟨s₀⟩ := nonempty_stepSample K horacle
    let e := algSplit T ι Ξ Ζ K ht
    have he := measurePreserving_algSplit T K ht horacle
    let ν_step := stepMeasure π_f π_g K
    let ν_rest : Measure (Fin T → StepSample ι Ξ Ζ K) :=
      Measure.pi fun _ : Fin T ↦ stepMeasure π_f π_g K
    have : IsProbabilityMeasure ν_rest := by dsimp [ν_rest]; infer_instance
    let ω₀ (rest : Fin T → StepSample ι Ξ Ζ K) := e.symm (s₀, rest)
    have hid_rest : ∀ s rest,
        diamondIter net fStoch gStoch pm.L_g K sched init (e.symm (s, rest)) t =
          diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ rest) t := fun s rest ↦
      diamondIter_eq_of_le net fStoch gStoch pm.L_g K sched init _ _ (Nat.le_of_lt ht)
        (fun j hj ↦ algSplit_symm_eq_on_le ht s s₀ rest hj)
    have hx_rest : MemLp (fun rest ↦ (diamondIter net fStoch gStoch pm.L_g K sched init
        (ω₀ rest) t).x) 2 ν_rest := by
      refine memLp_two_of_comp_snd (μ := ν_step) ?_
      have heq : (fun p : StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) ↦
          (diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ p.2) t).x) =
          fun p ↦ (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm p) t).x := by
        ext ⟨s, rest⟩ i; rw [hid_rest s rest]
      rw [heq]; exact hx_t.comp_measurePreserving he.symm
    have hy_rest : MemLp (fun rest ↦ (diamondIter net fStoch gStoch pm.L_g K sched init
        (ω₀ rest) t).y) 2 ν_rest := by
      refine memLp_two_of_comp_snd (μ := ν_step) ?_
      have heq : (fun p : StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) ↦
          (diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ p.2) t).y) =
          fun p ↦ (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm p) t).y := by
        ext ⟨s, rest⟩ i; rw [hid_rest s rest]
      rw [heq]; exact hy_t.comp_measurePreserving he.symm
    have hx1_rest : MemLp (fun rest ↦ (diamondIter net fStoch gStoch pm.L_g K sched init
        (ω₀ rest) (t + 1)).x) 2 ν_rest := by
      refine memLp_two_of_comp_snd (μ := ν_step) ?_
      have heq : (fun p : StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) ↦
          (diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ p.2) (t + 1)).x) =
          fun p ↦ (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm p) (t + 1)).x := by
        ext ⟨s, rest⟩ i
        rw [diamondIter_x_succ_algSplit_symm net fStoch gStoch pm.L_g K sched init ht s₀ s rest]
      rw [heq]; exact hx_next.comp_measurePreserving he.symm
    have hy1_rest : MemLp (fun rest ↦ (diamondIter net fStoch gStoch pm.L_g K sched init
        (ω₀ rest) (t + 1)).y) 2 ν_rest := by
      refine memLp_two_of_comp_snd (μ := ν_step) ?_
      have heq : (fun p : StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) ↦
          (diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ p.2) (t + 1)).y) =
          fun p ↦ (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm p) (t + 1)).y := by
        ext ⟨s, rest⟩ i
        rw [diamondIter_y_succ_algSplit_symm net fStoch gStoch pm.L_g K sched init ht s₀ s rest]
      rw [heq]; exact hy_next.comp_measurePreserving he.symm
    have hp_next : MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).p)
        2 (algMeasure T π_f π_g K) := by
      refine (memLp_two_withLp_iff _).mpr fun i ↦ ?_
      have hXt : MemLp (fun rest ↦
          ((diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ rest) t).x i,
           (diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ rest) t).y i)) 2 ν_rest :=
        memLp_two_prodMk (memLp_two_piLp_apply hx_rest i) (memLp_two_piLp_apply hy_rest i)
      have hX1 : MemLp (fun rest ↦
          ((diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ rest) (t + 1)).x i,
           (diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ rest) (t + 1)).y i))
          2 ν_rest :=
        memLp_two_prodMk (memLp_two_piLp_apply hx1_rest i) (memLp_two_piLp_apply hy1_rest i)
      have hEst1 := memLp_two_neumannEst_comp hlo hμL horacle hsf hsg hX1 i
      have hEst0 := memLp_two_neumannEst_comp hlo hμL horacle hsf hsg hXt i
      have hp_t_i : MemLp (fun p : StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) ↦
          (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm p) t).p i)
          2 (ν_step.prod ν_rest) :=
        (memLp_two_piLp_apply hp_t i).comp_measurePreserving he.symm
      have hp_prod : MemLp (fun p : StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) ↦
          (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm p) (t + 1)).p i)
          2 (ν_step.prod ν_rest) := by
        have heq : (fun p : StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) ↦
            (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm p) (t + 1)).p i) =
            fun p ↦
              neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K
                ((diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ p.2) (t + 1)).x i)
                ((diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ p.2) (t + 1)).y i)
                (p.1 i).1 +
              (1 - sched.η (t + 1)) •
                ((diamondIter net fStoch gStoch pm.L_g K sched init (e.symm p) t).p i -
                 neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K
                   ((diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ p.2) t).x i)
                   ((diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ p.2) t).y i)
                   (p.1 i).1) := by
          ext ⟨s, rest⟩
          rw [diamondIter_p_succ_apply, sampleAt_algSplit_symm_succ ht s rest,
            diamondIter_x_succ_algSplit_symm net fStoch gStoch pm.L_g K sched init ht s s₀ rest,
            diamondIter_y_succ_algSplit_symm net fStoch gStoch pm.L_g K sched init ht s s₀ rest,
            hid_rest s rest]
        rw [heq]
        exact hEst1.add ((hp_t_i.sub hEst0).const_smul (1 - sched.η (t + 1)))
      have heq_ω : (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).p i) =
          fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm (e ω)) (t + 1)).p i :=
        funext fun ω ↦ by simp
      rw [heq_ω]
      exact hp_prod.comp_measurePreserving he
    have hv_next : MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).v)
        2 (algMeasure T π_f π_g K) := by
      refine (memLp_two_withLp_iff _).mpr fun i ↦ ?_
      have hXt : MemLp (fun rest ↦
          ((diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ rest) t).x i,
           (diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ rest) t).y i)) 2 ν_rest :=
        memLp_two_prodMk (memLp_two_piLp_apply hx_rest i) (memLp_two_piLp_apply hy_rest i)
      have hX1 : MemLp (fun rest ↦
          ((diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ rest) (t + 1)).x i,
           (diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ rest) (t + 1)).y i))
          2 ν_rest :=
        memLp_two_prodMk (memLp_two_piLp_apply hx1_rest i) (memLp_two_piLp_apply hy1_rest i)
      have hG1 := memLp_two_gradY_comp hlo horacle hsf hsg hX1 i
      have hG0 := memLp_two_gradY_comp hlo horacle hsf hsg hXt i
      have hv_t_i : MemLp (fun p : StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) ↦
          (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm p) t).v i)
          2 (ν_step.prod ν_rest) :=
        (memLp_two_piLp_apply hv_t i).comp_measurePreserving he.symm
      have hv_prod : MemLp (fun p : StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) ↦
          (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm p) (t + 1)).v i)
          2 (ν_step.prod ν_rest) := by
        have heq : (fun p : StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) ↦
            (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm p) (t + 1)).v i) =
            fun p ↦
              partialGradY (gStoch i (p.1 i).2)
                ((diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ p.2) (t + 1)).x i)
                ((diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ p.2) (t + 1)).y i) +
              (1 - sched.γ (t + 1)) •
                ((diamondIter net fStoch gStoch pm.L_g K sched init (e.symm p) t).v i -
                 partialGradY (gStoch i (p.1 i).2)
                   ((diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ p.2) t).x i)
                   ((diamondIter net fStoch gStoch pm.L_g K sched init (ω₀ p.2) t).y i)) := by
          ext ⟨s, rest⟩
          rw [diamondIter_v_succ_apply, sampleAt_algSplit_symm_succ ht s rest,
            diamondIter_x_succ_algSplit_symm net fStoch gStoch pm.L_g K sched init ht s s₀ rest,
            diamondIter_y_succ_algSplit_symm net fStoch gStoch pm.L_g K sched init ht s s₀ rest,
            hid_rest s rest]
        rw [heq]
        exact hG1.add ((hv_t_i.sub hG0).const_smul (1 - sched.γ (t + 1)))
      have heq_ω : (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).v i) =
          fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm (e ω)) (t + 1)).v i :=
        funext fun ω ↦ by simp
      rw [heq_ω]
      exact hv_prod.comp_measurePreserving he
    have hu_next : MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).u)
        2 (algMeasure T π_f π_g K) := by
      have hMu : MemLp (fun ω ↦ Matrix.kronIdCLM (E := E) net.M
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u) 2
          (algMeasure T π_f π_g K) :=
        (Matrix.kronIdCLM (E := E) net.M).comp_memLp' hu_t
      have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
            (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).u) =
          fun ω ↦
            Matrix.kronIdCLM (E := E) net.M
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u +
            (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).p -
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).p :=
        funext fun ω ↦ by
          rw [diamondIter_u_succ, Matrix.kronIdCLM_apply]
      rw [heq]
      exact (hMu.add hp_next).sub hp_t
    exact ⟨hx_next, hy_next, hp_next, hv_next, hu_next⟩

end TrajectoryL2

/-! ### 3. Derived `L²` and Bochner `Integrable` Guarantees Along the Trajectory -/

section DerivedIntegrability

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]
  {P : DecentralizedBilevelProblem ι E F}
  (net : ConsensusNetwork ι)
  {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
  {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
  {pm : BilevelParams} {K : ℕ} [NeZero K] (sched : DiamondSchedule) (init : DiamondInit ι E F)

/-- `L²` membership of `x_t` for `t ≤ T`. -/
theorem memLp_diamondIter_x (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x) 2
      (algMeasure T π_f π_g K) :=
  (diamondIter_memLp_two net sched init hlo hμL horacle hsf hsg ht).1

/-- `L²` membership of `y_t` for `t ≤ T`. -/
theorem memLp_diamondIter_y (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y) 2
      (algMeasure T π_f π_g K) :=
  (diamondIter_memLp_two net sched init hlo hμL horacle hsf hsg ht).2.1

/-- `L²` membership of `p_t` for `t ≤ T`. -/
theorem memLp_diamondIter_p (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω t).p) 2
      (algMeasure T π_f π_g K) :=
  (diamondIter_memLp_two net sched init hlo hμL horacle hsf hsg ht).2.2.1

/-- `L²` membership of `v_t` for `t ≤ T`. -/
theorem memLp_diamondIter_v (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω t).v) 2
      (algMeasure T π_f π_g K) :=
  (diamondIter_memLp_two net sched init hlo hμL horacle hsf hsg ht).2.2.2.1

/-- `L²` membership of `u_t` for `t ≤ T`. -/
theorem memLp_diamondIter_u (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    MemLp (fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u) 2
      (algMeasure T π_f π_g K) :=
  (diamondIter_memLp_two net sched init hlo hμL horacle hsf hsg ht).2.2.2.2

/-- `L²` membership of `e_t^f` for `t ≤ T`. -/
theorem memLp_errF (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    MemLp (fun ω ↦ errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t))
      2 (algMeasure T π_f π_g K) := by
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hx := memLp_diamondIter_x net sched init hlo hμL horacle hsf hsg ht
  have hy := memLp_diamondIter_y net sched init hlo hμL horacle hsf hsg ht
  have hp := memLp_diamondIter_p net sched init hlo hμL horacle hsf hsg ht
  refine (memLp_two_withLp_iff _).mpr fun i ↦ ?_
  have hxi := memLp_two_piLp_apply hx i
  have hyi := memLp_two_piLp_apply hy i
  have hpi := memLp_two_piLp_apply hp i
  have hsurr : MemLp (fun ω ↦ surrogateHypergrad (P.f i) (P.g i)
      ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
      ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i))
      2 (algMeasure T π_f π_g K) :=
    memLp_two_of_lip_withLp hxi hyi
      (continuous_of_lip_withLp fun x₁ y₁ x₂ y₂ ↦ by
        simpa [dist_eq_norm] using
          norm_surrogateHypergrad_sub_le_of_assumptions hup hlo i x₁ y₁ x₂ y₂)
      (L_f_nonneg hup hlo)
      (fun x y ↦ by
        simpa only [sub_zero] using norm_surrogateHypergrad_sub_le_of_assumptions hup hlo i x y 0 0)
  have hbias_cont := continuous_biasVec (K := K) hup hlo hμL horacle hsf i
  have hbias_asm : AEStronglyMeasurable (fun ω ↦ biasVec P π_f π_g fStoch gStoch pm.L_g K i
      ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
      ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i))
      (algMeasure T π_f π_g K) :=
    hbias_cont.comp_aestronglyMeasurable
      (hxi.aestronglyMeasurable.prodMk hyi.aestronglyMeasurable)
  have hbias : MemLp (fun ω ↦ biasVec P π_f π_g fStoch gStoch pm.L_g K i
      ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
      ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i))
      2 (algMeasure T π_f π_g K) :=
    MemLp.of_bound hbias_asm
      (pm.C_gxy * pm.C_fy / pm.μ_g * (1 - pm.μ_g / pm.L_g) ^ K)
      (Eventually.of_forall fun _ ↦
        norm_biasVec_le (K := K) hup hlo hμL.le horacle i _ _)
  have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦ errF P π_f π_g fStoch gStoch pm.L_g K
      (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i) =
      fun ω ↦
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).p i -
        surrogateHypergrad (P.f i) (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i) -
        biasVec P π_f π_g fStoch gStoch pm.L_g K i
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i) :=
    funext fun ω ↦ errF_apply _ _ _ _ _ _ _ _ i
  rw [heq]
  exact (hpi.sub hsurr).sub hbias

/-- Bochner integrability of `‖e_{i,t}^f‖²` for `t ≤ T`. -/
theorem integrable_norm_errF_apply_sq (hup : UpperLevelAssumption P.f pm)
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) (i : ι) :
    Integrable (fun ω ↦ ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_sq_norm_of_memLp_two
    (memLp_two_piLp_apply (memLp_errF net sched init hup hlo hμL horacle hsf hsg ht) i)

/-- Bochner integrability of `‖e_t^f‖²` for `t ≤ T`. -/
theorem integrable_norm_errF_sq (hup : UpperLevelAssumption P.f pm)
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_sq_norm_of_memLp_two (memLp_errF net sched init hup hlo hμL horacle hsf hsg ht)

/-- `L²` membership of `e_t^g` for `t ≤ T`. -/
theorem memLp_errG (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    MemLp (fun ω ↦ errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t))
      2 (algMeasure T π_f π_g K) := by
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hx := memLp_diamondIter_x net sched init hlo hμL horacle hsf hsg ht
  have hy := memLp_diamondIter_y net sched init hlo hμL horacle hsf hsg ht
  have hv := memLp_diamondIter_v net sched init hlo hμL horacle hsf hsg ht
  refine (memLp_two_withLp_iff _).mpr fun i ↦ ?_
  have hxi := memLp_two_piLp_apply hx i
  have hyi := memLp_two_piLp_apply hy i
  have hvi := memLp_two_piLp_apply hv i
  have hgrad : MemLp (fun ω ↦ partialGradY (P.g i)
      ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
      ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i))
      2 (algMeasure T π_f π_g K) :=
    memLp_two_of_lip_withLp hxi hyi
      (continuous_of_lip_withLp fun x₁ y₁ x₂ y₂ ↦ by
        simpa [dist_eq_norm] using hlo.lip_gradY i x₁ y₁ x₂ y₂)
      hlo.L_g_nonneg
      (fun x y ↦ by simpa only [sub_zero] using hlo.lip_gradY i x y 0 0)
  have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
        errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i) =
      fun ω ↦ (diamondIter net fStoch gStoch pm.L_g K sched init ω t).v i -
        partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i) :=
    funext fun ω ↦ errG_apply _ _ i
  rw [heq]
  exact hvi.sub hgrad

/-- Bochner integrability of `‖e_{i,t}^g‖²` for `t ≤ T`. -/
theorem integrable_norm_errG_apply_sq (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) (i : ι) :
    Integrable (fun ω ↦ ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_sq_norm_of_memLp_two
    (memLp_two_piLp_apply (memLp_errG net sched init hlo hμL horacle hsf hsg ht) i)

/-- Bochner integrability of `‖e_t^g‖²` for `t ≤ T`. -/
theorem integrable_norm_errG_sq (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_sq_norm_of_memLp_two (memLp_errG net sched init hlo hμL horacle hsf hsg ht)

/-- Bochner integrability of `‖∇_y g_i(x_{i,t}, y_{i,t})‖²` for `t ≤ T`. -/
theorem integrable_norm_partialGradY_sq (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) (i : ι) :
    Integrable (fun ω ↦ ‖partialGradY (P.g i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)
      (algMeasure T π_f π_g K) := by
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hxi := memLp_two_piLp_apply (memLp_diamondIter_x net sched init hlo hμL horacle hsf hsg ht) i
  have hyi := memLp_two_piLp_apply (memLp_diamondIter_y net sched init hlo hμL horacle hsf hsg ht) i
  exact integrable_sq_norm_of_memLp_two (memLp_two_of_lip_withLp hxi hyi
    (continuous_of_lip_withLp fun x₁ y₁ x₂ y₂ ↦ by
      simpa [dist_eq_norm] using hlo.lip_gradY i x₁ y₁ x₂ y₂)
    hlo.L_g_nonneg
    (fun x y ↦ by simpa only [sub_zero] using hlo.lip_gradY i x y 0 0))

/-- Bochner integrability of `‖b_i(x_{i,t}, y_{i,t})‖²` for `t ≤ T`. -/
theorem integrable_norm_biasVec_sq (hup : UpperLevelAssumption P.f pm)
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) (i : ι) :
    Integrable (fun ω ↦ ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)
      (algMeasure T π_f π_g K) := by
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hxi := memLp_two_piLp_apply (memLp_diamondIter_x net sched init hlo hμL horacle hsf hsg ht) i
  have hyi := memLp_two_piLp_apply (memLp_diamondIter_y net sched init hlo hμL horacle hsf hsg ht) i
  have hasm := (continuous_biasVec (K := K) hup hlo hμL horacle hsf i).comp_aestronglyMeasurable
    (hxi.aestronglyMeasurable.prodMk hyi.aestronglyMeasurable)
  exact integrable_sq_norm_of_memLp_two
    (MemLp.of_bound hasm (pm.C_gxy * pm.C_fy / pm.μ_g * (1 - pm.μ_g / pm.L_g) ^ K)
      (Eventually.of_forall fun _ ↦
        norm_biasVec_le (K := K) hup hlo hμL.le horacle i _ _))

/-- `L²` membership of `y_t - y*(x_t)` for `t ≤ T`. -/
theorem memLp_y_sub_yStar (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    MemLp (fun ω ↦
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y -
          P.yStarStack (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)
      2 (algMeasure T π_f π_g K) := by
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hx := memLp_diamondIter_x net sched init hlo hμL horacle hsf hsg ht
  have hy := memLp_diamondIter_y net sched init hlo hμL horacle hsf hsg ht
  have hyS : MemLp (fun ω ↦
      P.yStarStack (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)
      2 (algMeasure T π_f π_g K) := by
    refine (memLp_two_withLp_iff _).mpr fun i ↦ ?_
    have hxi := memLp_two_piLp_apply hx i
    have hcont : Continuous (P.yStar i) := by
      let C : ℝ≥0 := ⟨pm.L_y, (pm.L_y_pos hlo).le⟩
      refine (LipschitzWith.of_dist_le_mul (K := C) fun x₁ x₂ ↦ ?_).continuous
      rw [dist_eq_norm, dist_eq_norm]
      exact lemma_lip_yStar hlo i x₁ x₂
    have hbound : ∀ x, ‖P.yStar i x - P.yStar i 0‖ ≤ pm.L_y * ‖x‖ := fun x ↦ by
      simpa only [sub_zero] using lemma_lip_yStar hlo i x 0
    have hys_i : MemLp (fun ω : AlgSample T ι Ξ Ζ K ↦
        P.yStar i ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i))
        2 (algMeasure T π_f π_g K) := by
      refine memLp_two_of_le_mul_add hxi
        (hcont.comp_aestronglyMeasurable hxi.aestronglyMeasurable)
        (a := pm.L_y) (b := ‖P.yStar i 0‖) fun ω ↦ ?_
      calc ‖P.yStar i ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)‖
          ≤ ‖P.yStar i ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i) -
                P.yStar i 0‖ + ‖P.yStar i 0‖ := norm_le_norm_sub_add _ _
        _ ≤ pm.L_y * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i‖ +
              ‖P.yStar i 0‖ := by gcongr; exact hbound _
    have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
          P.yStarStack (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i) =
        fun ω ↦ P.yStar i ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i) :=
      funext fun ω ↦ P.yStarStack_apply _ i
    rw [heq]
    exact hys_i
  exact hy.sub hyS

/-- Bochner integrability of `‖y_{i,t} - y_i*(x_{i,t})‖²` for `t ≤ T`. -/
theorem integrable_norm_y_sub_yStar_apply_sq (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) (i : ι) :
    Integrable (fun ω ↦ ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i -
        P.yStar i ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)‖ ^ 2)
      (algMeasure T π_f π_g K) := by
  have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i -
          P.yStar i ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)) =
      fun ω ↦ ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y -
        P.yStarStack (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x) i :=
    funext fun ω ↦ by simp
  refine integrable_sq_norm_of_memLp_two ?_
  rw [heq]
  exact memLp_two_piLp_apply (memLp_y_sub_yStar net sched init hlo hμL horacle hsf hsg ht) i

/-- Bochner integrability of `‖y_t - y*(x_t)‖²` for `t ≤ T`. -/
theorem integrable_norm_y_sub_yStar_sq (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).y -
        P.yStarStack (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_sq_norm_of_memLp_two (memLp_y_sub_yStar net sched init hlo hμL horacle hsf hsg ht)

/-- Bochner integrability of `‖x_t - 1 ⊗ x̄_t‖²` for `t ≤ T`. -/
theorem integrable_norm_x_sub_mean_sq (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
        Matrix.consensusBroadcast
          (Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_sq_norm_of_memLp_two
    (memLp_sub_consensusBroadcast_of_memLp
      (memLp_diamondIter_x net sched init hlo hμL horacle hsf hsg ht))

/-- Bochner integrability of `‖u_t - 1 ⊗ ū_t‖²` for `t ≤ T`. -/
theorem integrable_norm_u_sub_mean_sq (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
        Matrix.consensusBroadcast
          (Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_sq_norm_of_memLp_two
    (memLp_sub_consensusBroadcast_of_memLp
      (memLp_diamondIter_u net sched init hlo hμL horacle hsf hsg ht))

/-- Bochner integrability of `‖ū_t‖²` for `t ≤ T`. -/
theorem integrable_norm_consensusMean_u_sq (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦
        ‖Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_sq_norm_of_memLp_two
    (memLp_consensusMean_of_memLp
      (memLp_diamondIter_u net sched init hlo hμL horacle hsf hsg ht))

/-- Bochner integrability of `‖p_{t+1} - p_t‖²` when `t + 1 ≤ T`. -/
theorem integrable_norm_p_sub_sq (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t + 1 ≤ T) :
    Integrable (fun ω ↦ ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).p -
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).p‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_sq_norm_of_memLp_two
    ((memLp_diamondIter_p net sched init hlo hμL horacle hsf hsg ht).sub
      (memLp_diamondIter_p net sched init hlo hμL horacle hsf hsg (Nat.le_of_lt ht)))

/-- Bochner integrability of `‖x_{t+1} - x_t‖²` when `t + 1 ≤ T`. -/
theorem integrable_norm_x_sub_sq (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t + 1 ≤ T) :
    Integrable (fun ω ↦ ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x -
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_sq_norm_of_memLp_two
    ((memLp_diamondIter_x net sched init hlo hμL horacle hsf hsg ht).sub
      (memLp_diamondIter_x net sched init hlo hμL horacle hsf hsg (Nat.le_of_lt ht)))

/-- Bochner integrability of `‖x_{i,t+1} - x_{i,t}‖²` when `t + 1 ≤ T`. -/
theorem integrable_norm_x_apply_sub_sq (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t + 1 ≤ T) (i : ι) :
    Integrable (fun ω ↦ ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x i -
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i‖ ^ 2)
      (algMeasure T π_f π_g K) :=
  integrable_sq_norm_of_memLp_two
    (memLp_two_piLp_apply
      ((memLp_diamondIter_x net sched init hlo hμL horacle hsf hsg ht).sub
        (memLp_diamondIter_x net sched init hlo hμL horacle hsf hsg (Nat.le_of_lt ht))) i)

/-- Bochner integrability of `‖∇ l(x̄_t)‖²` for `t ≤ T`. -/
theorem integrable_norm_grad_globalUpperObj_sq [Nonempty ι]
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ ‖gradient P.globalUpperObj
        (Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2)
      (algMeasure T π_f π_g K) := by
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hsm := hasLipschitzGrad_globalUpperObj (P := P) hup hlo
  have hxBar : MemLp (fun ω ↦ Matrix.consensusMean
      (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x) 2 (algMeasure T π_f π_g K) :=
    memLp_consensusMean_of_memLp
      (memLp_diamondIter_x net sched init hlo hμL horacle hsf hsg ht)
  have hcont : Continuous (gradient P.globalUpperObj) := by
    let C : ℝ≥0 := ⟨pm.L_l, hsm.nonneg⟩
    exact (LipschitzWith.of_dist_le_mul (K := C) fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hsm.lipschitz x₁ x₂).continuous
  refine integrable_sq_norm_of_memLp_two
    (memLp_two_of_le_mul_add hxBar (hcont.comp_aestronglyMeasurable hxBar.aestronglyMeasurable)
      (a := pm.L_l) (b := ‖gradient P.globalUpperObj 0‖) fun ω ↦ ?_)
  calc ‖gradient P.globalUpperObj (Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖
      ≤ ‖gradient P.globalUpperObj (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x) -
          gradient P.globalUpperObj 0‖ + ‖gradient P.globalUpperObj 0‖ := norm_le_norm_sub_add _ _
    _ ≤ pm.L_l * ‖Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ +
        ‖gradient P.globalUpperObj 0‖ := by
          gcongr
          simpa only [sub_zero] using hsm.lipschitz _ 0

/-- Bochner integrability of `l(x̄_t)` for `t ≤ T`. -/
theorem integrable_globalUpperObj_mean [Nonempty ι]
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ P.globalUpperObj
        (Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x))
      (algMeasure T π_f π_g K) := by
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hsm := hasLipschitzGrad_globalUpperObj (P := P) hup hlo
  have hxBar : MemLp (fun ω ↦ Matrix.consensusMean
      (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x) 2 (algMeasure T π_f π_g K) :=
    memLp_consensusMean_of_memLp
      (memLp_diamondIter_x net sched init hlo hμL horacle hsf hsg ht)
  have hcont : Continuous P.globalUpperObj :=
    continuous_iff_continuousAt.mpr fun x ↦ (hsm.hasFDerivAt x).continuousAt
  have hasm := hcont.comp_aestronglyMeasurable hxBar.aestronglyMeasurable
  have hxBar_norm : Integrable (fun ω ↦ ‖Matrix.consensusMean
      (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖) (algMeasure T π_f π_g K) :=
    (hxBar.integrable one_le_two).norm
  have hxBar_sq : Integrable (fun ω ↦ ‖Matrix.consensusMean
      (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2) (algMeasure T π_f π_g K) :=
    integrable_sq_norm_of_memLp_two hxBar
  have hdom : Integrable (fun ω ↦
      |P.globalUpperObj 0| +
        ‖gradient P.globalUpperObj 0‖ *
          ‖Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ +
        (3 / 2 * pm.L_l) *
          ‖Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2)
      (algMeasure T π_f π_g K) :=
    ((integrable_const _).add (hxBar_norm.const_mul _)).add (hxBar_sq.const_mul _)
  refine hdom.mono' hasm (Eventually.of_forall fun ω ↦ ?_)
  set x := Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x
  have h1 := hsm.apply_le_add_inner_add_div_norm_sq 0 x
  have h2 := hsm.apply_le_add_inner_add_div_norm_sq x 0
  simp only [sub_zero, zero_sub, norm_neg, inner_neg_right] at h1 h2
  have hi1 : ⟪gradient P.globalUpperObj 0, x⟫_ℝ ≤ ‖gradient P.globalUpperObj 0‖ * ‖x‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hi2 : -⟪gradient P.globalUpperObj x, x⟫_ℝ ≤ ‖gradient P.globalUpperObj x‖ * ‖x‖ :=
    (le_abs_self _).trans (by rw [abs_neg]; exact abs_real_inner_le_norm _ _)
  have hgx : ‖gradient P.globalUpperObj x‖ ≤ ‖gradient P.globalUpperObj 0‖ + pm.L_l * ‖x‖ := by
    calc ‖gradient P.globalUpperObj x‖
        ≤ ‖gradient P.globalUpperObj x - gradient P.globalUpperObj 0‖ +
            ‖gradient P.globalUpperObj 0‖ := norm_le_norm_sub_add _ _
      _ ≤ pm.L_l * ‖x‖ + ‖gradient P.globalUpperObj 0‖ := by
            gcongr; simpa only [sub_zero] using hsm.lipschitz x 0
      _ = ‖gradient P.globalUpperObj 0‖ + pm.L_l * ‖x‖ := add_comm _ _
  have hhi : P.globalUpperObj x ≤
      P.globalUpperObj 0 + ‖gradient P.globalUpperObj 0‖ * ‖x‖ + pm.L_l / 2 * ‖x‖ ^ 2 := by
    linarith
  have hlo' : P.globalUpperObj 0 - (‖gradient P.globalUpperObj 0‖ * ‖x‖ +
      pm.L_l * ‖x‖ ^ 2 + pm.L_l / 2 * ‖x‖ ^ 2) ≤ P.globalUpperObj x := by
    have hmul : ‖gradient P.globalUpperObj x‖ * ‖x‖ ≤
        (‖gradient P.globalUpperObj 0‖ + pm.L_l * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hgx (norm_nonneg x)
    nlinarith [sq_nonneg ‖x‖]
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hq : pm.L_l * ‖x‖ ^ 2 + pm.L_l / 2 * ‖x‖ ^ 2 = 3 / 2 * pm.L_l * ‖x‖ ^ 2 := by ring
    linarith [neg_abs_le (P.globalUpperObj 0)]
  · have hq : pm.L_l / 2 * ‖x‖ ^ 2 ≤ 3 / 2 * pm.L_l * ‖x‖ ^ 2 := by
      nlinarith [sq_nonneg ‖x‖, hsm.nonneg]
    linarith [le_abs_self (P.globalUpperObj 0)]

/-- Bochner integrability of `potentialBase ... t` for `t ≤ T`. -/
theorem integrable_potentialBase [Nonempty ι] (ω_shift : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ potentialBase P net pm K ω_shift t
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t))
      (algMeasure T π_f π_g K) := by
  simp only [potentialBase_apply]
  exact (((integrable_globalUpperObj_mean net sched init hup hlo hμL horacle hsf hsg ht).add
    ((integrable_norm_y_sub_yStar_sq net sched init hlo hμL horacle hsf hsg ht).const_mul _)).add
    ((integrable_norm_x_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht).const_mul _)).add
    ((integrable_norm_u_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht).const_mul _)

/-- Bochner integrability of `potentialW ... t` for `t ≤ T`. -/
theorem integrable_potentialW [Nonempty ι] (ω_shift : ℝ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ potentialW P net π_f π_g fStoch gStoch pm K ω_shift t
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t))
      (algMeasure T π_f π_g K) := by
  simp only [potentialW_apply]
  exact ((integrable_potentialBase net sched init ω_shift hup hlo hμL horacle hsf hsg ht).add
    ((integrable_norm_errF_sq net sched init hup hlo hμL horacle hsf hsg ht).div_const _)).add
    ((integrable_norm_errG_sq net sched init hlo hμL horacle hsf hsg ht).div_const _)

/-- Bochner integrability of `convMetric` at step `t ≤ T`. -/
theorem integrable_convMetric [Nonempty ι]
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ P.convMetric
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y)
      (algMeasure T π_f π_g K) := by
  simp only [DecentralizedBilevelProblem.convMetric_apply]
  have h3 : Integrable (fun ω ↦ ‖P.yStarStack
      (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
      (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y‖ ^ 2)
      (algMeasure T π_f π_g K) := by
    simpa only [norm_sub_rev] using
      integrable_norm_y_sub_yStar_sq net sched init hlo hμL horacle hsf hsg ht
  exact ((integrable_norm_grad_globalUpperObj_sq net sched init hup hlo hμL horacle hsf hsg ht).add
    (integrable_norm_x_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht)).add h3

/-- Bochner integrability of `stationaryPointMetric` at step `t ≤ T`. -/
theorem integrable_stationaryPointMetric [Nonempty ι]
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t ≤ T) :
    Integrable (fun ω ↦ P.stationaryPointMetric
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y)
      (algMeasure T π_f π_g K) := by
  simp only [DecentralizedBilevelProblem.stationaryPointMetric_apply]
  have h1 := integrable_norm_grad_globalUpperObj_sq net sched init hup hlo hμL horacle hsf hsg ht
  have h2 : Integrable (fun ω ↦ ‖P.yStarStack
      (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
      (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y‖ ^ 2)
      (algMeasure T π_f π_g K) := by
    simpa only [norm_sub_rev] using
      integrable_norm_y_sub_yStar_sq net sched init hlo hμL horacle hsf hsg ht
  have h3 : Integrable (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i -
        Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2)
      (algMeasure T π_f π_g K) := by
    have heq : ∀ ω : AlgSample T ι Ξ Ζ K,
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i -
            Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2 =
        (Fintype.card ι : ℝ)⁻¹ *
          ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
            Matrix.consensusBroadcast (Matrix.consensusMean
              (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 := fun ω ↦ by
      have h := consensusErrorAvg_eq_norm_sq
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x
      simp only [consensusErrorAvg_apply] at h
      exact h
    simp_rw [heq]
    exact (integrable_norm_x_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht).const_mul _
  exact (h1.add h2).add h3

end DerivedIntegrability

end Papers.arxiv_2212_02376
