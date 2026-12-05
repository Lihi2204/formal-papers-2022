module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v1), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.HypergradientBounds

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample-Space Splitting, Carathéodory Measurability, and Disintegration Helpers

Carathéodory joint strong measurability, continuity of Lipschitz/Neumann/bias maps, step-`t + 1`
splitting of the finite-horizon product law `algMeasure` via `MeasurableEquiv.piFinSuccAbove`, and
Fubini/disintegration inequalities for `arXiv:2212.02376v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.aestronglyMeasurable_caratheodory`,
  `Papers.arxiv_2212_02376.continuous_of_lip_withLp`,
  `Papers.arxiv_2212_02376.continuous_neumannHypergradEst`,
  `Papers.arxiv_2212_02376.continuous_biasVec`.
* `Papers.arxiv_2212_02376.algSplit`, `Papers.arxiv_2212_02376.diamondIter_eq_of_le`,
  `Papers.arxiv_2212_02376.algSplit_symm_eq_on_le`,
  `Papers.arxiv_2212_02376.sampleAt_algSplit_symm_succ`,
  `Papers.arxiv_2212_02376.diamondIter_x_succ_algSplit_symm`,
  `Papers.arxiv_2212_02376.diamondIter_y_succ_algSplit_symm`.
* `Papers.arxiv_2212_02376.measurePreserving_algSplit`,
  `Papers.arxiv_2212_02376.measurePreserving_step_fst`,
  `Papers.arxiv_2212_02376.measurePreserving_step_snd`,
  `Papers.arxiv_2212_02376.measurePreserving_sampleAt_fst`,
  `Papers.arxiv_2212_02376.measurePreserving_sampleAt_snd`,
  `Papers.arxiv_2212_02376.integral_comp_of_measurePreserving`,
  `Papers.arxiv_2212_02376.integral_eq_algSplit_rest`,
  `Papers.arxiv_2212_02376.integral_le_of_algSplit_step_le`.

## Source correspondence

Anchored to compiled `arXiv:2212.02376v1`:

* `Sec4_Algorithm.tex:39-105` and
  `Sec5_ConvergenceAnalysis.tex:225-277`: product-law coordinate splitting and conditional
  expectation infrastructure for Steps 3–5.
-/

public section

open Filter MeasureTheory Optimization.Bilevel Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2212_02376

/-! ### 1. Carathéodory Joint `AEStronglyMeasurable` and Continuity Helpers -/

section MeasurabilityAndContinuity

/-- Joint `AEStronglyMeasurable` composition for a Carathéodory map `Φ : Z → Ω₂ → G` applied to
an `AEStronglyMeasurable` random variable `X : Ω₁ → Z` on `μ₁.prod μ₂`. -/
theorem aestronglyMeasurable_caratheodory {Ω₁ Ω₂ Z G : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [TopologicalSpace Z] [NormedAddCommGroup G]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {X : Ω₁ → Z} (hX : AEStronglyMeasurable X μ₁)
    {Φ : Z → Ω₂ → G} (hcont : ∀ ω₂, Continuous fun z ↦ Φ z ω₂)
    (hmeas : ∀ z, AEStronglyMeasurable (Φ z) μ₂) :
    AEStronglyMeasurable (fun p : Ω₁ × Ω₂ ↦ Φ (X p.1) p.2) (μ₁.prod μ₂) := by
  classical
  let X' := hX.mk X
  have hX'_sm : StronglyMeasurable X' := hX.stronglyMeasurable_mk
  let s := hX'_sm.approx
  have hfn_asm : ∀ n : ℕ,
      AEStronglyMeasurable (fun p : Ω₁ × Ω₂ ↦ Φ (s n p.1) p.2) (μ₁.prod μ₂) := fun n ↦ by
    have heq : (fun p : Ω₁ × Ω₂ ↦ Φ (s n p.1) p.2) = fun p ↦
        ∑ z ∈ (s n).range,
          ((s n ⁻¹' {z}) ×ˢ univ).indicator (fun q : Ω₁ × Ω₂ ↦ Φ z q.2) p := by
      ext p
      have hmem : s n p.1 ∈ (s n).range := SimpleFunc.mem_range.mpr ⟨p.1, rfl⟩
      rw [Finset.sum_eq_single (s n p.1)
        (fun z _ hz ↦ Set.indicator_of_notMem (by simp [Ne.symm hz]) _)
        (fun habs ↦ (habs hmem).elim)]
      simp
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun z _ ↦ ?_
    exact ((hmeas z).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).indicator
      (((s n).measurableSet_fiber z).prod MeasurableSet.univ)
  have hlim : ∀ᵐ p : Ω₁ × Ω₂ ∂(μ₁.prod μ₂),
      Tendsto (fun n ↦ Φ (s n p.1) p.2) atTop (𝓝 (Φ (X' p.1) p.2)) :=
    Eventually.of_forall fun p ↦ ((hcont p.2).tendsto (X' p.1)).comp (hX'_sm.tendsto_approx p.1)
  have hX'_asm : AEStronglyMeasurable (fun p : Ω₁ × Ω₂ ↦ Φ (X' p.1) p.2) (μ₁.prod μ₂) :=
    aestronglyMeasurable_of_tendsto_ae atTop hfn_asm hlim
  have hae : (fun p : Ω₁ × Ω₂ ↦ Φ (X p.1) p.2) =ᵐ[μ₁.prod μ₂]
      (fun p : Ω₁ × Ω₂ ↦ Φ (X' p.1) p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hX.ae_eq_mk] with p hp
    simp only [Function.comp_apply] at hp
    rw [hp]
  exact hX'_asm.congr hae.symm

/-- Continuity on `E × F` from a Lipschitz bound in the `WithLp 2` product norm. -/
theorem continuous_of_lip_withLp {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [PseudoMetricSpace G]
    {φ : E → F → G} {L : ℝ}
    (hL : ∀ x₁ y₁ x₂ y₂, dist (φ x₁ y₁) (φ x₂ y₂) ≤ L * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖) :
    Continuous fun z : E × F ↦ φ z.1 z.2 := by
  let C : ℝ≥0 := ⟨max 0 L * 2, by positivity⟩
  refine (LipschitzWith.of_dist_le_mul (K := C) fun z₁ z₂ ↦ ?_).continuous
  have h1 : ‖z₁.1 - z₂.1‖ ≤ dist z₁ z₂ := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_left _ _
  have h2 : ‖z₁.2 - z₂.2‖ ≤ dist z₁ z₂ := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_right _ _
  have h1sq : ‖z₁.1 - z₂.1‖ ^ 2 ≤ dist z₁ z₂ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2sq : ‖z₁.2 - z₂.2‖ ^ 2 ≤ dist z₁ z₂ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hsq : ‖WithLp.toLp 2 (z₁.1 - z₂.1, z₁.2 - z₂.2)‖ ^ 2 ≤ (2 * dist z₁ z₂) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z₁.1 - z₂.1‖ ^ 2 + ‖z₁.2 - z₂.2‖ ^ 2 ≤ (2 * dist z₁ z₂) ^ 2
    linarith [sq_nonneg (dist z₁ z₂)]
  have hnorm : ‖WithLp.toLp 2 (z₁.1 - z₂.1, z₁.2 - z₂.2)‖ ≤ 2 * dist z₁ z₂ :=
    le_of_sq_le_sq hsq (by positivity)
  calc dist (φ z₁.1 z₁.2) (φ z₂.1 z₂.2)
      ≤ L * ‖WithLp.toLp 2 (z₁.1 - z₂.1, z₁.2 - z₂.2)‖ := hL z₁.1 z₁.2 z₂.1 z₂.2
    _ ≤ max 0 L * (2 * dist z₁ z₂) :=
        mul_le_mul (le_max_right 0 L) hnorm (norm_nonneg _) (le_max_left 0 L)
    _ = (C : ℝ) * dist z₁ z₂ := by
        have hC : (C : ℝ) = max 0 L * 2 := rfl
        rw [hC]; ring

private lemma continuous_list_ofFn_prod {Z R : Type*}
    [TopologicalSpace Z] [Ring R] [TopologicalSpace R] [IsTopologicalRing R] :
    ∀ {m : ℕ} (B : Fin m → Z → R), (∀ j, Continuous (B j)) →
      Continuous fun z ↦ (List.ofFn fun j ↦ B j z).prod
  | 0, _, _ => by simp [continuous_const]
  | m + 1, B, hB => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hB 0).mul (continuous_list_ofFn_prod (fun j ↦ B j.succ) (fun j ↦ hB j.succ))

/-- Joint continuity of the truncated Neumann estimator `(x, y) ↦ ∇̂ f_i(x, y; s)` for every
fixed sample `s`. -/
theorem continuous_neumannHypergradEst {ι E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ} {pm : BilevelParams}
    (hsf : StochasticObjAssumption fStoch gStoch pm) (L_g : ℝ) (K : ℕ) (i : ι)
    (s : NeumannSample Ξ Ζ K) :
    Continuous fun z : E × F ↦ neumannHypergradEst (fStoch i) (gStoch i) L_g K z.1 z.2 s := by
  have hfx : Continuous fun z : E × F ↦ partialGradX (fStoch i s.1) z.1 z.2 :=
    continuous_of_lip_withLp fun x₁ y₁ x₂ y₂ ↦ by
      simpa [dist_eq_norm] using (hsf.sample_upper s.1).lip_gradX i x₁ y₁ x₂ y₂
  have hfy : Continuous fun z : E × F ↦ partialGradY (fStoch i s.1) z.1 z.2 :=
    continuous_of_lip_withLp fun x₁ y₁ x₂ y₂ ↦ by
      simpa [dist_eq_norm] using (hsf.sample_upper s.1).lip_gradY i x₁ y₁ x₂ y₂
  have hgxy : Continuous fun z : E × F ↦ partialHessXY (gStoch i (s.2.1 0)) z.1 z.2 :=
    continuous_of_lip_withLp fun x₁ y₁ x₂ y₂ ↦ by
      simpa [dist_eq_norm] using (hsf.sample_lower (s.2.1 0)).lip_hessXY i x₁ y₁ x₂ y₂
  have hgyy : ∀ j : Fin (K + 1),
      Continuous fun z : E × F ↦ partialHessYY (gStoch i (s.2.1 j)) z.1 z.2 := fun j ↦
    continuous_of_lip_withLp fun x₁ y₁ x₂ y₂ ↦ by
      simpa [dist_eq_norm] using (hsf.sample_lower (s.2.1 j)).lip_hessYY i x₁ y₁ x₂ y₂
  have hprod : Continuous fun z : E × F ↦
      neumannProdCLM L_g (fun j ↦ partialHessYY (gStoch i (s.2.1 j)) z.1 z.2) s.2.2 := by
    rw [show (fun z : E × F ↦
        neumannProdCLM L_g (fun j ↦ partialHessYY (gStoch i (s.2.1 j)) z.1 z.2) s.2.2) =
      fun z ↦ (List.ofFn fun j : Fin s.2.2.val ↦
        ContinuousLinearMap.id ℝ F -
          L_g⁻¹ • partialHessYY (gStoch i (s.2.1 ⟨j.val + 1, by omega⟩)) z.1 z.2).prod from
      funext fun z ↦ congrFun (neumannProdCLM_def L_g _) s.2.2]
    refine continuous_list_ofFn_prod _ fun j ↦ ?_
    exact continuous_const.sub ((hgyy ⟨j.val + 1, by omega⟩).const_smul L_g⁻¹)
  have hvec : Continuous fun z : E × F ↦
      neumannProdCLM L_g (fun j ↦ partialHessYY (gStoch i (s.2.1 j)) z.1 z.2) s.2.2
        (partialGradY (fStoch i s.1) z.1 z.2) :=
    hprod.clm_apply hfy
  have hrhs : Continuous fun z : E × F ↦
      ((K : ℝ) / L_g) • partialHessXY (gStoch i (s.2.1 0)) z.1 z.2
        (neumannProdCLM L_g (fun j ↦ partialHessYY (gStoch i (s.2.1 j)) z.1 z.2) s.2.2
          (partialGradY (fStoch i s.1) z.1 z.2)) :=
    (hgxy.clm_apply hvec).const_smul ((K : ℝ) / L_g)
  rw [show (fun z : E × F ↦ neumannHypergradEst (fStoch i) (gStoch i) L_g K z.1 z.2 s) =
      fun z ↦ partialGradX (fStoch i s.1) z.1 z.2 -
        ((K : ℝ) / L_g) • partialHessXY (gStoch i (s.2.1 0)) z.1 z.2
          (neumannProdCLM L_g (fun j ↦ partialHessYY (gStoch i (s.2.1 j)) z.1 z.2) s.2.2
            (partialGradY (fStoch i s.1) z.1 z.2)) from
    funext fun z ↦ neumannHypergradEst_apply _ _ L_g K z.1 z.2 s]
  exact hfx.sub hrhs

/-- Joint continuity of the bias map `(x, y) ↦ b_i(x, y)`. -/
theorem continuous_biasVec {ι E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm) (i : ι) :
    Continuous fun z : E × F ↦ biasVec P π_f π_g fStoch gStoch pm.L_g K i z.1 z.2 := by
  have hsurr : Continuous fun z : E × F ↦ surrogateHypergrad (P.f i) (P.g i) z.1 z.2 :=
    continuous_of_lip_withLp fun x₁ y₁ x₂ y₂ ↦ by
      simpa [dist_eq_norm] using norm_surrogateHypergrad_sub_le_of_assumptions hup hlo i x₁ y₁ x₂ y₂
  have hL_nonneg : 0 ≤ pm.L_K K := by
    rw [BilevelParams.L_K_def]
    exact Real.sqrt_nonneg _
  have hest : Continuous fun z : E × F ↦
      ∫ s, neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K z.1 z.2 s
        ∂neumannSampleMeasure (π_f i) (π_g i) K := by
    refine continuous_of_lip_withLp (φ := fun x y ↦
        ∫ s, neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x y s
          ∂neumannSampleMeasure (π_f i) (π_g i) K)
      (L := pm.L_K K * Real.sqrt 2) fun x₁ y₁ x₂ y₂ ↦ ?_
    have hi1 := integrable_neumannHypergradEst_of_oracle horacle pm.L_g K i x₁ y₁
    have hi2 := integrable_neumannHypergradEst_of_oracle horacle pm.L_g K i x₂ y₂
    rw [dist_eq_norm, ← integral_sub hi1 hi2]
    have hnorm : ‖∫ s, (neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₁ y₁ s -
        neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₂ y₂ s)
        ∂neumannSampleMeasure (π_f i) (π_g i) K‖ ≤
        ∫ s, ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₁ y₁ s -
          neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₂ y₂ s‖
          ∂neumannSampleMeasure (π_f i) (π_g i) K :=
      norm_integral_le_integral_norm _
    have hlip := lemma_lip_sg (K := K) hlo hμL horacle hsf i x₁ y₁ x₂ y₂
    have hxy : ‖x₁ - x₂‖ + ‖y₁ - y₂‖ ≤
        Real.sqrt 2 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
      have hsq : (‖x₁ - x₂‖ + ‖y₁ - y₂‖) ^ 2 ≤
          (Real.sqrt 2 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), WithLp.prod_norm_sq_eq_of_L2]
        change (‖x₁ - x₂‖ + ‖y₁ - y₂‖) ^ 2 ≤ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)
        nlinarith [sq_nonneg (‖x₁ - x₂‖ - ‖y₁ - y₂‖)]
      exact le_of_sq_le_sq hsq (by positivity)
    calc ‖∫ s, (neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₁ y₁ s -
            neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₂ y₂ s)
            ∂neumannSampleMeasure (π_f i) (π_g i) K‖
        ≤ pm.L_K K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := hnorm.trans hlip
      _ ≤ pm.L_K K * (Real.sqrt 2 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖) :=
          mul_le_mul_of_nonneg_left hxy hL_nonneg
      _ = pm.L_K K * Real.sqrt 2 * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by ring
  rw [show (fun z : E × F ↦ biasVec P π_f π_g fStoch gStoch pm.L_g K i z.1 z.2) =
      fun z ↦ (∫ s, neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K z.1 z.2 s
        ∂neumannSampleMeasure (π_f i) (π_g i) K) - surrogateHypergrad (P.f i) (P.g i) z.1 z.2 from
    funext fun z ↦ biasVec_apply P π_f π_g fStoch gStoch pm.L_g K i z.1 z.2]
  exact hest.sub hsurr

end MeasurabilityAndContinuity

/-! ### 2. `AlgSample` Coordinate Splitting, Adaptedness, and Disintegration -/

section AlgSampleSplitting

private lemma diamondState_eq_of_fields {ι E F : Type*} {a b : DiamondState ι E F}
    (hx : a.x = b.x) (hy : a.y = b.y) (hp : a.p = b.p) (hv : a.v = b.v) (hu : a.u = b.u) :
    a = b := by
  cases a; cases b
  dsimp only at hx hy hp hv hu
  subst hx; subst hy; subst hp; subst hv; subst hu
  rfl

/-- Adaptedness of `diamondIter` up to step `s ≤ T`: agreement of sample trajectories on all
coordinates `j ≤ s` implies identical state at step `s`. -/
theorem diamondIter_eq_of_le {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (net : ConsensusNetwork ι) (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω₁ ω₂ : AlgSample T ι Ξ Ζ K) :
    ∀ {s : ℕ}, s ≤ T → (∀ j : Fin (T + 1), j.val ≤ s → ω₁ j = ω₂ j) →
      diamondIter net fStoch gStoch L_g K sched init ω₁ s =
        diamondIter net fStoch gStoch L_g K sched init ω₂ s
  | 0, hs, hagree => by
    have h0 : sampleAt ω₁ 0 = sampleAt ω₂ 0 := by
      rw [sampleAt_of_le ω₁ hs, sampleAt_of_le ω₂ hs]
      exact hagree ⟨0, Nat.succ_pos T⟩ (Nat.zero_le 0)
    have hp : (diamondIter net fStoch gStoch L_g K sched init ω₁ 0).p =
        (diamondIter net fStoch gStoch L_g K sched init ω₂ 0).p := by
      ext i
      rw [diamondIter_p_zero_apply, diamondIter_p_zero_apply, h0]
    have hv : (diamondIter net fStoch gStoch L_g K sched init ω₁ 0).v =
        (diamondIter net fStoch gStoch L_g K sched init ω₂ 0).v := by
      ext i
      rw [diamondIter_v_zero_apply, diamondIter_v_zero_apply, h0]
    refine diamondState_eq_of_fields ?_ ?_ hp hv ?_
    · rw [diamondIter_x_zero, diamondIter_x_zero]
    · rw [diamondIter_y_zero, diamondIter_y_zero]
    · rw [diamondIter_u_zero, diamondIter_u_zero, hp]
  | s + 1, hs, hagree => by
    have hprev := diamondIter_eq_of_le net fStoch gStoch L_g K sched init ω₁ ω₂
      (Nat.le_of_succ_le hs) (fun j hj ↦ hagree j (Nat.le_succ_of_le hj))
    have hs1 : sampleAt ω₁ (s + 1) = sampleAt ω₂ (s + 1) := by
      rw [sampleAt_of_le ω₁ hs, sampleAt_of_le ω₂ hs]
      exact hagree ⟨s + 1, Nat.lt_succ_of_le hs⟩ le_rfl
    have hx : (diamondIter net fStoch gStoch L_g K sched init ω₁ (s + 1)).x =
        (diamondIter net fStoch gStoch L_g K sched init ω₂ (s + 1)).x := by
      rw [diamondIter_x_succ, diamondIter_x_succ, hprev]
    have hy : (diamondIter net fStoch gStoch L_g K sched init ω₁ (s + 1)).y =
        (diamondIter net fStoch gStoch L_g K sched init ω₂ (s + 1)).y := by
      rw [diamondIter_y_succ, diamondIter_y_succ, hprev]
    have hp : (diamondIter net fStoch gStoch L_g K sched init ω₁ (s + 1)).p =
        (diamondIter net fStoch gStoch L_g K sched init ω₂ (s + 1)).p := by
      ext i
      rw [diamondIter_p_succ_apply, diamondIter_p_succ_apply, hx, hy, hprev, hs1]
    have hv : (diamondIter net fStoch gStoch L_g K sched init ω₁ (s + 1)).v =
        (diamondIter net fStoch gStoch L_g K sched init ω₂ (s + 1)).v := by
      ext i
      rw [diamondIter_v_succ_apply, diamondIter_v_succ_apply, hx, hy, hprev, hs1]
    have hu : (diamondIter net fStoch gStoch L_g K sched init ω₁ (s + 1)).u =
        (diamondIter net fStoch gStoch L_g K sched init ω₂ (s + 1)).u := by
      rw [diamondIter_u_succ, diamondIter_u_succ, hprev, hp]
    exact diamondState_eq_of_fields hx hy hp hv hu

/-- Splitting `AlgSample T ι Ξ Ζ K` at coordinate `t + 1` (for `t < T`) into the step-`t + 1`
sample and the remaining coordinates `Fin T → StepSample ι Ξ Ζ K`. -/
noncomputable def algSplit (T : ℕ) (ι Ξ Ζ : Type*) [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (K : ℕ) {t : ℕ} (ht : t < T) :
    AlgSample T ι Ξ Ζ K ≃ᵐ
      StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ StepSample ι Ξ Ζ K)
    ⟨t + 1, Nat.lt_succ_of_le ht⟩

/-- Changing only the split step `t + 1` leaves all sample coordinates `j ≤ t` unchanged. -/
theorem algSplit_symm_eq_on_le {T : ℕ} {ι Ξ Ζ : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ζ] {K t : ℕ} (ht : t < T)
    (s₁ s₂ : StepSample ι Ξ Ζ K) (rest : Fin T → StepSample ι Ξ Ζ K)
    {j : Fin (T + 1)} (hj : j.val ≤ t) :
    (algSplit T ι Ξ Ζ K ht).symm (s₁, rest) j =
      (algSplit T ι Ξ Ζ K ht).symm (s₂, rest) j := by
  let idx : Fin (T + 1) := ⟨t + 1, Nat.lt_succ_of_le ht⟩
  have hne : j ≠ idx := fun h ↦ by
    have := congrArg Fin.val h
    change j.val = t + 1 at this
    omega
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
  rw [← hk]
  change Fin.insertNth (α := fun _ : Fin (T + 1) ↦ StepSample ι Ξ Ζ K) idx s₁ rest
      (idx.succAbove k) =
    Fin.insertNth (α := fun _ : Fin (T + 1) ↦ StepSample ι Ξ Ζ K) idx s₂ rest
      (idx.succAbove k)
  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- Look up of `sampleAt ((algSplit ...).symm (s, rest)) (t + 1)` recovers `s`. -/
theorem sampleAt_algSplit_symm_succ {T : ℕ} {ι Ξ Ζ : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ζ] {K t : ℕ} (ht : t < T)
    (s : StepSample ι Ξ Ζ K) (rest : Fin T → StepSample ι Ξ Ζ K) :
    sampleAt ((algSplit T ι Ξ Ζ K ht).symm (s, rest)) (t + 1) = s := by
  rw [sampleAt_of_le _ ht]
  exact Fin.insertNth_apply_same (α := fun _ : Fin (T + 1) ↦ StepSample ι Ξ Ζ K)
    ⟨t + 1, Nat.lt_succ_of_le ht⟩ s rest

/-- Step-`(t + 1)` upper-level iterate `x_{t+1}` is independent of step-`(t + 1)` randomness `s`. -/
theorem diamondIter_x_succ_algSplit_symm {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (net : ConsensusNetwork ι) (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T t : ℕ} (ht : t < T) (s₁ s₂ : StepSample ι Ξ Ζ K) (rest : Fin T → StepSample ι Ξ Ζ K) :
    (diamondIter net fStoch gStoch L_g K sched init
        ((algSplit T ι Ξ Ζ K ht).symm (s₁, rest)) (t + 1)).x =
      (diamondIter net fStoch gStoch L_g K sched init
        ((algSplit T ι Ξ Ζ K ht).symm (s₂, rest)) (t + 1)).x := by
  have hprev := diamondIter_eq_of_le net fStoch gStoch L_g K sched init
    ((algSplit T ι Ξ Ζ K ht).symm (s₁, rest)) ((algSplit T ι Ξ Ζ K ht).symm (s₂, rest))
    (Nat.le_of_lt ht) (fun j hj ↦ algSplit_symm_eq_on_le ht s₁ s₂ rest hj)
  rw [diamondIter_x_succ, diamondIter_x_succ, hprev]

/-- Step-`(t + 1)` lower-level iterate `y_{t+1}` is independent of step-`(t + 1)` randomness `s`. -/
theorem diamondIter_y_succ_algSplit_symm {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (net : ConsensusNetwork ι) (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T t : ℕ} (ht : t < T) (s₁ s₂ : StepSample ι Ξ Ζ K) (rest : Fin T → StepSample ι Ξ Ζ K) :
    (diamondIter net fStoch gStoch L_g K sched init
        ((algSplit T ι Ξ Ζ K ht).symm (s₁, rest)) (t + 1)).y =
      (diamondIter net fStoch gStoch L_g K sched init
        ((algSplit T ι Ξ Ζ K ht).symm (s₂, rest)) (t + 1)).y := by
  have hprev := diamondIter_eq_of_le net fStoch gStoch L_g K sched init
    ((algSplit T ι Ξ Ζ K ht).symm (s₁, rest)) ((algSplit T ι Ξ Ζ K ht).symm (s₂, rest))
    (Nat.le_of_lt ht) (fun j hj ↦ algSplit_symm_eq_on_le ht s₁ s₂ rest hj)
  rw [diamondIter_y_succ, diamondIter_y_succ, hprev]

/-- Nonemptiness of `StepSample ι Ξ Ζ K` whenever `horacle` provides probability laws. -/
theorem nonempty_stepSample {ι E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    (K : ℕ) [NeZero K] (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch) :
    Nonempty (StepSample ι Ξ Ζ K) := by
  refine ⟨fun i ↦ ?_⟩
  have hpf := horacle.prob_f i
  have hpg := horacle.prob_g i
  have hξ : Nonempty Ξ := by
    by_contra h
    have hemp : (univ : Set Ξ) = ∅ := univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
    have h1 := hpf.measure_univ
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  have hζ : Nonempty Ζ := by
    by_contra h
    have hemp : (univ : Set Ζ) = ∅ := univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
    have h1 := hpg.measure_univ
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  exact ((Classical.arbitrary Ξ, fun _ ↦ Classical.arbitrary Ζ, ⟨0, NeZero.pos K⟩),
    Classical.arbitrary Ζ)

/-- `algSplit` preserves the finite-horizon product probability measure. -/
theorem measurePreserving_algSplit {ι E F Ξ Ζ : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    (T : ℕ) (K : ℕ) [NeZero K] {t : ℕ} (ht : t < T)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch) :
    MeasurePreserving (algSplit T ι Ξ Ζ K ht) (algMeasure T π_f π_g K)
      ((stepMeasure π_f π_g K).prod (Measure.pi fun _ : Fin T ↦ stepMeasure π_f π_g K)) := by
  have := isProbabilityMeasure_stepMeasure K horacle.prob_f horacle.prob_g
  rw [algMeasure_def]
  exact measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ stepMeasure π_f π_g K)
    ⟨t + 1, Nat.lt_succ_of_le ht⟩

/-- Projection `s ↦ (s i).1` maps `stepMeasure` onto `neumannSampleMeasure (π_f i) (π_g i) K`. -/
theorem measurePreserving_step_fst {ι E F Ξ Ζ : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    (K : ℕ) [NeZero K] (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch) (i : ι) :
    MeasurePreserving (fun s : StepSample ι Ξ Ζ K ↦ (s i).1)
      (stepMeasure π_f π_g K) (neumannSampleMeasure (π_f i) (π_g i) K) := by
  have := fun j ↦ isProbabilityMeasure_agentStepMeasure K horacle.prob_f horacle.prob_g j
  have := horacle.prob_g i
  have heval := measurePreserving_eval (agentStepMeasure π_f π_g K) i
  rw [agentStepMeasure_def] at heval
  rw [stepMeasure_def]
  exact (measurePreserving_fst (μ := neumannSampleMeasure (π_f i) (π_g i) K)
    (ν := π_g i)).comp heval

/-- Projection `s ↦ (s i).2` maps `stepMeasure` onto `π_g i`. -/
theorem measurePreserving_step_snd {ι E F Ξ Ζ : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    (K : ℕ) [NeZero K] (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch) (i : ι) :
    MeasurePreserving (fun s : StepSample ι Ξ Ζ K ↦ (s i).2)
      (stepMeasure π_f π_g K) (π_g i) := by
  have := fun j ↦ isProbabilityMeasure_agentStepMeasure K horacle.prob_f horacle.prob_g j
  have := horacle.prob_f i
  have := horacle.prob_g i
  have := isProbabilityMeasure_neumannSampleMeasure (π_f i) (π_g i) K
  have heval := measurePreserving_eval (agentStepMeasure π_f π_g K) i
  rw [agentStepMeasure_def] at heval
  rw [stepMeasure_def]
  exact (measurePreserving_snd (μ := neumannSampleMeasure (π_f i) (π_g i) K)
    (ν := π_g i)).comp heval

/-- Projection `ω ↦ (sampleAt ω s i).1` preserves measure into `neumannSampleMeasure`. -/
theorem measurePreserving_sampleAt_fst {ι E F Ξ Ζ : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    (T K : ℕ) [NeZero K] {s : ℕ} (hs : s ≤ T)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch) (i : ι) :
    MeasurePreserving (fun ω : AlgSample T ι Ξ Ζ K ↦ (sampleAt ω s i).1)
      (algMeasure T π_f π_g K) (neumannSampleMeasure (π_f i) (π_g i) K) := by
  have := isProbabilityMeasure_stepMeasure K horacle.prob_f horacle.prob_g
  have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦ (sampleAt ω s i).1) =
      (fun x : StepSample ι Ξ Ζ K ↦ (x i).1) ∘
        Function.eval ⟨s, Nat.lt_succ_of_le hs⟩ := by
    funext ω
    simp only [Function.comp_apply, Function.eval, sampleAt_of_le ω hs]
  rw [heq, algMeasure_def]
  exact (measurePreserving_step_fst K horacle i).comp
    (measurePreserving_eval (fun _ : Fin (T + 1) ↦ stepMeasure π_f π_g K)
      ⟨s, Nat.lt_succ_of_le hs⟩)

/-- Projection `ω ↦ (sampleAt ω s i).2` preserves measure into `π_g i`. -/
theorem measurePreserving_sampleAt_snd {ι E F Ξ Ζ : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    (T K : ℕ) [NeZero K] {s : ℕ} (hs : s ≤ T)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch) (i : ι) :
    MeasurePreserving (fun ω : AlgSample T ι Ξ Ζ K ↦ (sampleAt ω s i).2)
      (algMeasure T π_f π_g K) (π_g i) := by
  have := isProbabilityMeasure_stepMeasure K horacle.prob_f horacle.prob_g
  have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦ (sampleAt ω s i).2) =
      (fun x : StepSample ι Ξ Ζ K ↦ (x i).2) ∘
        Function.eval ⟨s, Nat.lt_succ_of_le hs⟩ := by
    funext ω
    simp only [Function.comp_apply, Function.eval, sampleAt_of_le ω hs]
  rw [heq, algMeasure_def]
  exact (measurePreserving_step_snd K horacle i).comp
    (measurePreserving_eval (fun _ : Fin (T + 1) ↦ stepMeasure π_f π_g K)
      ⟨s, Nat.lt_succ_of_le hs⟩)

/-- Change of variables for Bochner integrals under a general `MeasurePreserving` map. -/
theorem integral_comp_of_measurePreserving {α β G : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → G} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (Measure.map f μ) := hf.map_eq ▸ hg
  rw [← integral_map hf.measurable.aemeasurable hg', hf.map_eq]

/-- Rewrites an integral on `algMeasure` as an integral over `ν_rest` when the integrand is
independent of step-`(t + 1)` randomness. -/
theorem integral_eq_algSplit_rest {ι E F Ξ Ζ : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {T K t : ℕ} [NeZero K] (ht : t < T)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (s₀ : StepSample ι Ξ Ζ K) {G : AlgSample T ι Ξ Ζ K → ℝ}
    (hG : Integrable G (algMeasure T π_f π_g K))
    (hG_indep : ∀ s rest,
      G ((algSplit T ι Ξ Ζ K ht).symm (s, rest)) = G ((algSplit T ι Ξ Ζ K ht).symm (s₀, rest))) :
    Integrable (fun rest ↦ G ((algSplit T ι Ξ Ζ K ht).symm (s₀, rest)))
      (Measure.pi fun _ : Fin T ↦ stepMeasure π_f π_g K) ∧
    (∫ ω, G ω ∂algMeasure T π_f π_g K) =
      ∫ rest, G ((algSplit T ι Ξ Ζ K ht).symm (s₀, rest))
        ∂Measure.pi fun _ : Fin T ↦ stepMeasure π_f π_g K := by
  have := isProbabilityMeasure_stepMeasure K horacle.prob_f horacle.prob_g
  let e := algSplit T ι Ξ Ζ K ht
  have he := measurePreserving_algSplit T K ht horacle
  let ν_step := stepMeasure π_f π_g K
  let ν_rest : Measure (Fin T → StepSample ι Ξ Ζ K) :=
    Measure.pi fun _ : Fin T ↦ stepMeasure π_f π_g K
  have : IsProbabilityMeasure ν_rest := by dsimp [ν_rest]; infer_instance
  have hG_prod : Integrable (fun p : StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) ↦
      G (e.symm (s₀, p.2))) (ν_step.prod ν_rest) := by
    have heq : (fun p : StepSample ι Ξ Ζ K × (Fin T → StepSample ι Ξ Ζ K) ↦
        G (e.symm (s₀, p.2))) = fun p ↦ G (e.symm p) := by
      ext ⟨s, rest⟩; exact (hG_indep s rest).symm
    rw [heq]
    exact he.symm.integrable_comp_of_integrable hG
  have hG_rest : Integrable (fun rest ↦ G (e.symm (s₀, rest))) ν_rest :=
    hG_prod.of_comp_snd (IsProbabilityMeasure.ne_zero ν_step)
  refine ⟨hG_rest, ?_⟩
  rw [← he.symm.integral_comp' G,
    integral_prod_symm (fun p ↦ G (e.symm p)) (he.symm.integrable_comp_of_integrable hG)]
  refine integral_congr_ae (Eventually.of_forall fun rest ↦ ?_)
  dsimp only
  have hconst : (fun s : StepSample ι Ξ Ζ K ↦ G (e.symm (s, rest))) =
      fun _ ↦ G (e.symm (s₀, rest)) := funext fun s ↦ hG_indep s rest
  rw [hconst, integral_const, probReal_univ, one_smul]

/-- Disintegration comparison on `algMeasure`: a conditional step-`(t + 1)` expectation inequality
integrates to an unconditional expectation inequality on `algMeasure T π_f π_g K`. -/
theorem integral_le_of_algSplit_step_le {ι E F Ξ Ζ : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {T K t : ℕ} [NeZero K] (ht : t < T)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (s₀ : StepSample ι Ξ Ζ K) {F G : AlgSample T ι Ξ Ζ K → ℝ}
    (hF : Integrable F (algMeasure T π_f π_g K))
    (hG : Integrable G (algMeasure T π_f π_g K))
    (hG_indep : ∀ s rest,
      G ((algSplit T ι Ξ Ζ K ht).symm (s, rest)) = G ((algSplit T ι Ξ Ζ K ht).symm (s₀, rest)))
    (hstep : ∀ rest,
      (∫ s, F ((algSplit T ι Ξ Ζ K ht).symm (s, rest)) ∂stepMeasure π_f π_g K) ≤
        G ((algSplit T ι Ξ Ζ K ht).symm (s₀, rest))) :
    (∫ ω, F ω ∂algMeasure T π_f π_g K) ≤ ∫ ω, G ω ∂algMeasure T π_f π_g K := by
  have := isProbabilityMeasure_stepMeasure K horacle.prob_f horacle.prob_g
  let e := algSplit T ι Ξ Ζ K ht
  have he := measurePreserving_algSplit T K ht horacle
  let ν_step := stepMeasure π_f π_g K
  let ν_rest : Measure (Fin T → StepSample ι Ξ Ζ K) :=
    Measure.pi fun _ : Fin T ↦ stepMeasure π_f π_g K
  have : IsProbabilityMeasure ν_rest := by dsimp [ν_rest]; infer_instance
  have hF_prod : Integrable (fun p ↦ F (e.symm p)) (ν_step.prod ν_rest) :=
    he.symm.integrable_comp_of_integrable hF
  have hF_int : Integrable (fun rest ↦ ∫ s, F (e.symm (s, rest)) ∂ν_step) ν_rest :=
    hF_prod.integral_prod_right
  obtain ⟨hG_rest, hG_eq⟩ := integral_eq_algSplit_rest ht horacle s₀ hG hG_indep
  rw [← he.symm.integral_comp' F, integral_prod_symm (fun p ↦ F (e.symm p)) hF_prod, hG_eq]
  exact integral_mono hF_int hG_rest hstep

end AlgSampleSplitting

end Papers.arxiv_2212_02376
