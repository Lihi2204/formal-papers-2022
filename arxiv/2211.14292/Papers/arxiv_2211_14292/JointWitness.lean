/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "Analysis of Error
   Feedback in Federated Non-Convex Optimization with Biased Compression", arXiv:2211.14292
   (v1), https://arxiv.org/abs/2211.14292. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14292.ConvergencePartial

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Joint Non-Degenerate Federated Witness

This module constructs an explicit joint non-degenerate intended-domain witness for Xiaoyun Li and
Ping Li (*Analysis of Error Feedback in Federated Non-Convex Optimization with Biased
Compression*, `arXiv:2211.14292v1`):

- **Joint non-degenerate federated witness**: `exists_joint_federated_witness`, constructing a
  concrete heterogeneous ($n = 3$ clients), partial-participation ($m = 2$), multi-step ($K = 2$),
  multi-dimensional ($d = 2$) federated problem over $T = 2$ rounds with nonzero Rademacher gradient
  noise ($\sigma = 1$), genuine heterogeneity ($\sigma_g = \sqrt{2/3} > 0$), non-identity Top-1
  compressor ($q_{\mathcal{C}} = 1/\sqrt{2}$), nontrivial discrepancy ($q_{\mathcal{A}} = 1/2$),
  bounded stochastic gradients ($G = 30$), and uniform without-replacement client subsets
  $\mathcal{M}_t \in \binom{[3]}{2}$ jointly inhabiting `IsSmoothClients`, `IsDeviateCompressor`,
  `HasBoundedVariance`, `HasCompressionDiscrepancy`, `HasBoundedGradients`,
  `IsUniformClientSampling`, and the five repaired step-size hypotheses of
  `fedEfPartial_convergence`.

## Main declarations

- **Joint domain witness**: `exists_joint_federated_witness`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- Assumptions `\ref{ass:smooth}`–`\ref{ass:boundgrad}` & Section `\ref{sec:partial}`:
  `exists_joint_federated_witness`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_14292

section JointFederatedWitness

private lemma isProbabilityMeasure_uniformOfFinset_univ_j {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  have hcard : ((Fintype.card α : ℝ≥0∞)) ≠ 0 := by
    exact_mod_cast Fintype.card_pos (α := α).ne'
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  exact ENNReal.div_self hcard (ENNReal.natCast_ne_top _)

private lemma measurable_pi_coordSubset_j {ι : Type*} [Finite ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    {β : Type*} [MeasurableSpace β] (S : Finset ι) {f : (∀ i, α i) → β}
    (hdep : ∀ ω₁ ω₂ : ∀ i, α i, (∀ i ∈ S, ω₁ i = ω₂ i) → f ω₁ = f ω₂) :
    Measurable[⨆ i ∈ S, MeasurableSpace.comap (fun ω : ∀ i, α i ↦ ω i) inferInstance] f := by
  classical
  let ω₀ : ∀ i, α i := fun i ↦ Classical.arbitrary (α i)
  let proj : (∀ i, α i) → (∀ i : ↥(S : Set ι), α i.1) := fun ω i ↦ ω i.1
  let lift : (∀ i : ↥(S : Set ι), α i.1) → (∀ i, α i) :=
    fun x i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else ω₀ i
  have hcomp : f = (fun x ↦ f (lift x)) ∘ proj := by
    ext ω
    exact hdep ω (lift (proj ω)) fun i hi ↦ by simp [lift, proj, hi]
  rw [hcomp]
  refine (measurable_of_finite _).comp ?_
  refine (@measurable_pi_iff _ _ _
    (⨆ i ∈ S, MeasurableSpace.comap (fun ω : ∀ i, α i ↦ ω i) inferInstance) _ _).mpr
    fun i ↦ ?_
  exact @measurable_iff_comap_le _ _
    (⨆ i ∈ S, MeasurableSpace.comap (fun ω : ∀ i, α i ↦ ω i) inferInstance) _ _ |>.mpr
    (le_iSup_of_le i.1 (le_iSup_of_le i.2 le_rfl))

private lemma memLp_of_finite_norm_j {Ω E : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (f : Ω → E) : MemLp f 2 P := by
  have _hf : Fintype Ω := Fintype.ofFinite Ω
  exact MemLp.of_bound (measurable_of_finite f).stronglyMeasurable.aestronglyMeasurable
    (∑ ω : Ω, ‖f ω‖)
    (ae_of_all P fun ω ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω))

private lemma topKApply_fin2_of_gt (u : EuclideanSpace ℝ (Fin 2)) (hgt : |u 1| < |u 0|) :
    topKApply (Fin 2) 1 u = WithLp.toLp 2 ![u 0, 0] := by
  have hcard : (topKSupport (Fin 2) 1 u).card = 1 :=
    card_topKSupport_of_le (ι := Fin 2) (K := 1) (by decide) u
  have hmem0 : (0 : Fin 2) ∈ topKSupport (Fin 2) 1 u := by
    by_contra h0
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    have hj_mem : j ∈ topKSupport (Fin 2) 1 u := by simp [hj]
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1
    have hle := abs_le_abs_of_mem_topKSupport hj_mem h0
    linarith
  have hsupp : topKSupport (Fin 2) 1 u = {0} := by
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    have h0_eq : (0 : Fin 2) = j := by simpa [hj] using hmem0
    simpa [h0_eq] using hj
  ext j
  fin_cases j
  · simp [topKApply_apply, hsupp]
  · simp [topKApply_apply, hsupp]

private lemma translate_hasLipschitzGrad_half_norm_sq {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad 1 (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ - c‖ ^ 2 / 2)
      (fun θ ↦ θ - c) := by
  refine ⟨zero_le_one, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · have hbase := TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin d))
      |>.hasFDerivAt (θ - c)
    have htrans : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x - c)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) θ :=
      (hasFDerivAt_id θ).sub_const c
    have hcomp := hbase.comp θ htrans
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
  · rw [one_mul, sub_sub_sub_cancel_right]

private inductive JointIdx : Type
  | samp (t : Fin 2)
  | rad (t : Fin 2) (i : Fin 3) (k : Fin 2)
  deriving DecidableEq, Fintype

private def jointIdxBound : JointIdx → ℕ
  | .samp t => (t.1 + 1) * 2
  | .rad t _ k => t.1 * 2 + k.1 + 1

private abbrev JointSm : Finset (Finset (Fin 3)) :=
  Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))

private def jointFiber : JointIdx → Type
  | .samp _ => ↥JointSm
  | .rad _ _ _ => Bool

private local instance instJointFiberFintype (idx : JointIdx) : Fintype (jointFiber idx) := by
  cases idx <;> dsimp [jointFiber] <;> infer_instance

private local instance instJointFiberDecEq (idx : JointIdx) : DecidableEq (jointFiber idx) := by
  cases idx <;> dsimp [jointFiber] <;> infer_instance

private local instance instJointFiberMeas (idx : JointIdx) : MeasurableSpace (jointFiber idx) :=
  ⊤

private local instance instJointFiberSing (idx : JointIdx) :
    MeasurableSingletonClass (jointFiber idx) :=
  ⟨fun _ ↦ trivial⟩

private lemma jointSm_nonempty : JointSm.Nonempty := by
  have hpos : 0 < JointSm.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  exact Finset.card_pos.mp hpos

private local instance instJointFiberNonempty (idx : JointIdx) : Nonempty (jointFiber idx) := by
  cases idx with
  | samp _ =>
    exact ⟨⟨jointSm_nonempty.choose, jointSm_nonempty.choose_spec⟩⟩
  | rad _ _ _ =>
    exact ⟨true⟩

private abbrev JointOmega : Type := ∀ idx : JointIdx, jointFiber idx

private noncomputable def jointMeasure : Measure JointOmega :=
  have _hp : ∀ idx : JointIdx,
      IsProbabilityMeasure
        (Measure.uniformOfFinset (Finset.univ : Finset (jointFiber idx))) :=
    fun _ ↦ isProbabilityMeasure_uniformOfFinset_univ_j
  Measure.pi fun idx : JointIdx ↦
    Measure.uniformOfFinset (Finset.univ : Finset (jointFiber idx))

private lemma isProbabilityMeasure_jointMeasure : IsProbabilityMeasure jointMeasure := by
  dsimp only [jointMeasure]
  have _hp : ∀ idx : JointIdx,
      IsProbabilityMeasure
        (Measure.uniformOfFinset (Finset.univ : Finset (jointFiber idx))) :=
    fun _ ↦ isProbabilityMeasure_uniformOfFinset_univ_j
  infer_instance

private noncomputable def jointFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace JointOmega) where
  seq k := ⨆ (idx : JointIdx) (_ : jointIdxBound idx ≤ k),
    MeasurableSpace.comap (fun ω : JointOmega ↦ ω idx) inferInstance
  mono' _ _ hab := iSup_mono fun _ ↦ iSup_mono' fun hk ↦ ⟨le_trans hk hab, le_rfl⟩
  le' _ := iSup_le fun idx ↦ iSup_le fun _ ↦ (measurable_pi_apply idx).comap_le

private noncomputable def jointCenters : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![-1, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => 0

private noncomputable def jointF : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun i θ ↦ ‖θ - jointCenters i‖ ^ 2 / 2

private noncomputable def jointGradF :
    Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun i θ ↦ θ - jointCenters i

private def jointRadSign (b : Bool) : ℝ := if b then 1 else -1

private lemma jointRadSign_abs (b : Bool) : |jointRadSign b| = 1 := by
  cases b <;> simp [jointRadSign]

private noncomputable def jointG :
    ℕ → Fin 3 → ℕ → JointOmega → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | t, i, k, ω, θ =>
    let noise : EuclideanSpace ℝ (Fin 2) :=
      if ht : t < 2 then
        if hk : k < 2 then
          EuclideanSpace.single 0 (jointRadSign (ω (.rad ⟨t, ht⟩ i ⟨k, hk⟩)))
        else 0
      else 0
    jointGradF i θ + noise

private noncomputable def jointMsamp : ℕ → JointOmega → Finset (Fin 3)
  | t, ω =>
    if ht : t < 2 then (ω (.samp ⟨t, ht⟩)).1 else jointSm_nonempty.choose

private noncomputable def jointC : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  topKApply (Fin 2) 1

private noncomputable def jointTheta0 : JointOmega → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![20, 2]

private lemma joint_obj_smooth_het :
    IsSmoothClients 1 jointF jointGradF ∧
    IsMinOn (clientAvgObj jointF) Set.univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
    ∀ θ : EuclideanSpace ℝ (Fin 2),
      (3 : ℝ)⁻¹ * ∑ i : Fin 3, ‖jointGradF i θ - clientAvgGrad jointGradF θ‖ ^ 2 =
        (Real.sqrt (2 / 3)) ^ 2 := by
  have hsmooth : IsSmoothClients 1 jointF jointGradF :=
    ⟨zero_le_one, fun i ↦ translate_hasLipschitzGrad_half_norm_sq (jointCenters i)⟩
  have hsum_c : ∑ i : Fin 3, jointCenters i = 0 := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three, jointCenters]
  have havg_grad : ∀ θ : EuclideanSpace ℝ (Fin 2), clientAvgGrad jointGradF θ = θ := fun θ ↦ by
    rw [clientAvgGrad_def]
    have hsum_g : ∑ i : Fin 3, jointGradF i θ = (3 : ℝ) • θ := by
      simp only [jointGradF, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, hsum_c, sub_zero]
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      norm_num
    rw [hsum_g, smul_smul]
    norm_num
  have hmin : IsMinOn (clientAvgObj jointF) Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro x _
    change clientAvgObj jointF 0 ≤ clientAvgObj jointF x
    have hsum_0 : ∑ i : Fin 3, ‖(0 : EuclideanSpace ℝ (Fin 2)) - jointCenters i‖ ^ 2 = 2 := by
      rw [Fin.sum_univ_three]
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, jointCenters]
      norm_num
    have hsum_x : ∑ i : Fin 3, ‖x - jointCenters i‖ ^ 2 = 3 * ‖x‖ ^ 2 + 2 := by
      rw [Fin.sum_univ_three]
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, jointCenters,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      change (x.ofLp 0 - (-1)) ^ 2 + (x.ofLp 1) ^ 2 +
          ((x.ofLp 0 - 1) ^ 2 + (x.ofLp 1) ^ 2) +
          ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) =
        3 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) + 2
      ring
    rw [clientAvgObj_def, clientAvgObj_def]
    simp only [jointF, div_eq_mul_inv, ← Finset.sum_mul, hsum_0, hsum_x]
    nlinarith [sq_nonneg ‖x‖]
  have hhet : ∀ θ : EuclideanSpace ℝ (Fin 2),
      (3 : ℝ)⁻¹ * ∑ i : Fin 3, ‖jointGradF i θ - clientAvgGrad jointGradF θ‖ ^ 2 =
        (Real.sqrt (2 / 3)) ^ 2 := by
    intro θ
    rw [havg_grad, Real.sq_sqrt (by norm_num)]
    have hdiff : ∀ i : Fin 3, jointGradF i θ - θ = -jointCenters i := fun i ↦ by
      dsimp only [jointGradF]; abel
    simp_rw [hdiff, norm_neg]
    have hsum_c2 : ∑ i : Fin 3, ‖jointCenters i‖ ^ 2 = 2 := by
      rw [Fin.sum_univ_three]
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, jointCenters]
      norm_num
    rw [hsum_c2]
    norm_num
  exact ⟨hsmooth, hmin, hhet⟩

private lemma joint_step_bounds :
    let q : ℝ := Real.sqrt (1 - (1 : ℝ) / 2)
    let C₁ : ℝ := q ^ 2 / (1 - q ^ 2) ^ 3
    let η : ℝ := 1
    let η_l : ℝ := 1 / 200000
    6 * ((2 : ℕ) : ℝ) * 1 * η_l ≤ 1 ∧
    96 * (((3 - 2 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ) * 1 * η * η_l ≤ ((2 : ℕ) : ℝ) ∧
    53760 * ((3 - 2 : ℕ) : ℝ) * C₁ * ((2 : ℕ) : ℝ) * 1 * η * η_l ≤ ((2 : ℕ) : ℝ) ^ 2 ∧
    4 * ((2 : ℕ) : ℝ) * 1 * η * η_l ≤ 1 ∧
    128 * C₁ * ((3 : ℕ) : ℝ) ^ 2 * ((2 : ℕ) : ℝ) * 1 * η * η_l ≤ ((2 : ℕ) : ℝ) ^ 2 := by
  intro q C₁ η η_l
  have hq_sq : q ^ 2 = 1 / 2 := by
    dsimp only [q]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hC1 : C₁ = 4 := by dsimp only [C₁]; rw [hq_sq]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · push_cast; dsimp only [η_l]; norm_num
  · push_cast; dsimp only [η, η_l]; norm_num
  · rw [hC1]; push_cast; dsimp only [η, η_l]; norm_num
  · push_cast; dsimp only [η, η_l]; norm_num
  · rw [hC1]; push_cast; dsimp only [η, η_l]; norm_num

private lemma joint_rad_integral_zero (t : Fin 2) (i : Fin 3) (k : Fin 2) :
    ∫ ω : JointOmega, jointRadSign (ω (.rad t i k)) ∂jointMeasure = 0 := by
  have _hp := isProbabilityMeasure_jointMeasure
  let idx : JointIdx := .rad t i k
  let μ₀ : Measure (jointFiber idx) :=
    Measure.uniformOfFinset (Finset.univ : Finset (jointFiber idx))
  have _hp0 : IsProbabilityMeasure μ₀ := isProbabilityMeasure_uniformOfFinset_univ_j
  have hmp : MeasurePreserving (Function.eval idx) jointMeasure μ₀ := by
    have _hp_all : ∀ j : JointIdx,
        IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (jointFiber j))) :=
      fun _ ↦ isProbabilityMeasure_uniformOfFinset_univ_j
    exact measurePreserving_eval (fun j : JointIdx ↦
      Measure.uniformOfFinset (Finset.univ : Finset (jointFiber j))) idx
  let g_eval : jointFiber idx → ℝ := fun b ↦ jointRadSign b
  have hmap_eq : Measure.map (Function.eval idx) jointMeasure = μ₀ := hmp.map_eq
  have hint_eq : ∫ ω : JointOmega, g_eval (Function.eval idx ω) ∂jointMeasure =
      ∫ y : jointFiber idx, g_eval y ∂μ₀ := by
    rw [← hmap_eq]
    exact (integral_map (measurable_pi_apply idx).aemeasurable
      (measurable_of_finite g_eval).stronglyMeasurable.aestronglyMeasurable).symm
  change ∫ ω : JointOmega, g_eval (Function.eval idx ω) ∂jointMeasure = 0
  rw [hint_eq]
  rw [integral_fintype Integrable.of_finite]
  dsimp only [μ₀, g_eval, idx, jointFiber]
  rw [Fintype.sum_bool]
  have hsmul : ∀ b : Bool, (Measure.uniformOfFinset (Finset.univ : Finset Bool)).real {b} = 1 / 2 :=
    fun b ↦ by
      rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ b)]
      simp [ENNReal.toReal_inv]
  have ht : (Measure.uniformOfFinset (Finset.univ : Finset Bool)).real {true} = 1 / 2 := hsmul true
  have hf : (Measure.uniformOfFinset (Finset.univ : Finset Bool)).real {false} = 1 / 2 :=
    hsmul false
  change (Measure.uniformOfFinset (Finset.univ : Finset Bool)).real {true} • jointRadSign true +
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)).real {false} • jointRadSign false = 0
  rw [ht, hf]
  norm_num [jointRadSign]

private lemma joint_rad_vec_integral_zero (t : Fin 2) (i : Fin 3) (k : Fin 2) :
    ∫ ω : JointOmega,
      EuclideanSpace.single (0 : Fin 2) (jointRadSign (ω (.rad t i k))) ∂jointMeasure = 0 := by
  have hsmul :
      (fun ω : JointOmega ↦ EuclideanSpace.single (0 : Fin 2) (jointRadSign (ω (.rad t i k)))) =
      fun ω : JointOmega ↦
        jointRadSign (ω (.rad t i k)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext ω j
    fin_cases j <;> simp [EuclideanSpace.single]
  rw [hsmul, integral_smul_const, joint_rad_integral_zero, zero_smul]

private lemma joint_rad_iIndep :
    iIndep (fun idx : JointIdx ↦ MeasurableSpace.comap (fun ω : JointOmega ↦ ω idx) inferInstance)
      jointMeasure := by
  dsimp only [jointMeasure]
  have _hp : ∀ j : JointIdx,
      IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (jointFiber j))) :=
    fun _ ↦ isProbabilityMeasure_uniformOfFinset_univ_j
  exact (iIndepFun_pi fun _ : JointIdx ↦ measurable_id.aemeasurable).iIndep

private lemma joint_localTheta_dep (η_l : ℝ) (hη_l_pos : 0 < η_l) (hη_l_le : η_l ≤ 1 / 200000) :
    let θ := fun t ω ↦ (fedEfPartialSeq jointTheta0 jointC jointG jointMsamp 2 2 1 η_l t ω).theta
    let e := fun t i ω ↦ (fedEfPartialSeq jointTheta0 jointC jointG jointMsamp 2 2 1 η_l t ω).err i
    (∀ t ≤ 2,
      (∀ ω₁ ω₂ : JointOmega,
        (∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 → ω₁ idx = ω₂ idx) → θ t ω₁ = θ t ω₂) ∧
      (∀ i : Fin 3, ∀ ω₁ ω₂ : JointOmega,
        (∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 → ω₁ idx = ω₂ idx) → e t i ω₁ = e t i ω₂) ∧
      (∀ ω : JointOmega,
        20 - (t : ℝ) * (50 * η_l) ≤ (θ t ω) 0 ∧ (θ t ω) 0 ≤ 20 + (t : ℝ) * (50 * η_l) ∧
        (θ t ω) 1 = 2) ∧
      (∀ i : Fin 3, ∀ ω : JointOmega,
        (e t i ω) 0 = 0 ∧ |(e t i ω) 1| ≤ (t : ℝ) * (5 * η_l))) ∧
    (∀ t < 2, ∀ i : Fin 3, ∀ ω₁ ω₂ : JointOmega,
      (∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 + 2 → ω₁ idx = ω₂ idx) →
      localDelta (θ t) jointG t η_l 2 i ω₁ = localDelta (θ t) jointG t η_l 2 i ω₂) ∧
    (∀ t < 2, ∀ i : Fin 3, ∀ k < 2, ∀ ω₁ ω₂ : JointOmega,
      (∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 + k → ω₁ idx = ω₂ idx) →
      localTheta (θ t) jointG t η_l i k ω₁ = localTheta (θ t) jointG t η_l i k ω₂) ∧
    (∀ t < 2, ∀ i : Fin 3, ∀ k < 2, ∀ ω : JointOmega,
      ‖localGrad (θ t) jointG t η_l i k ω‖ ≤ 30) ∧
    (∀ t < 2, ∀ i : Fin 3, ∀ ω : JointOmega,
      let u := localDelta (θ t) jointG t η_l 2 i ω + e t i ω
      (30 : ℝ) * η_l ≤ u.ofLp 0 ∧ |u.ofLp 1| ≤ 10 * η_l ∧ |u.ofLp 1| < |u.ofLp 0|) := by
  intro θ e
  have hloc_from_state : ∀ t : ℕ, t < 2 →
      (∀ ω₁ ω₂ : JointOmega,
        (∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 → ω₁ idx = ω₂ idx) → θ t ω₁ = θ t ω₂) →
      (∀ ω : JointOmega,
        20 - (t : ℝ) * (50 * η_l) ≤ (θ t ω) 0 ∧ (θ t ω) 0 ≤ 20 + (t : ℝ) * (50 * η_l) ∧
        (θ t ω) 1 = 2) →
      ∀ i : Fin 3, ∀ k ≤ 2,
        (∀ ω₁ ω₂ : JointOmega,
          (∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 + k → ω₁ idx = ω₂ idx) →
          localTheta (θ t) jointG t η_l i k ω₁ = localTheta (θ t) jointG t η_l i k ω₂) ∧
        (∀ ω : JointOmega,
          20 - ((t : ℝ) * 50 + (k : ℝ) * 25) * η_l ≤ (localTheta (θ t) jointG t η_l i k ω) 0 ∧
          (localTheta (θ t) jointG t η_l i k ω) 0 ≤ 20 + ((t : ℝ) * 50 + (k : ℝ) * 25) * η_l ∧
          |(localTheta (θ t) jointG t η_l i k ω) 1 - 2| ≤ (k : ℝ) * (5 * η_l)) := by
    intro t ht_lt hθ_dep hθ_b i k hk
    induction k with
    | zero =>
      refine ⟨fun ω₁ ω₂ hω ↦ hθ_dep ω₁ ω₂ fun idx hb ↦ hω idx (by omega), fun ω ↦ ?_⟩
      obtain ⟨h0_lb, h0_ub, h1_eq⟩ := hθ_b ω
      simp only [localTheta_zero, Nat.cast_zero, zero_mul, add_zero, h1_eq, sub_self, abs_zero,
        le_refl, and_true]
      exact ⟨by linarith, by linarith⟩
    | succ k ihk =>
      have hk_lt : k < 2 := Nat.lt_of_succ_le hk
      obtain ⟨ihk_dep, ihk_b⟩ := ihk hk_lt.le
      refine ⟨fun ω₁ ω₂ hω ↦ ?_, fun ω ↦ ?_⟩
      · have hprev := ihk_dep ω₁ ω₂ fun idx hb ↦ hω idx (by omega)
        have hrad : ω₁ (.rad ⟨t, ht_lt⟩ i ⟨k, hk_lt⟩) = ω₂ (.rad ⟨t, ht_lt⟩ i ⟨k, hk_lt⟩) :=
          hω (.rad ⟨t, ht_lt⟩ i ⟨k, hk_lt⟩) (by simp [jointIdxBound])
        simp only [localTheta_succ, jointG, ht_lt, hk_lt, hprev, hrad]
      · obtain ⟨h0_lb, h0_ub, h1_b⟩ := ihk_b ω
        have ht_r : (t : ℝ) ≤ 1 := by exact_mod_cast (by omega : t ≤ 1)
        have hk_r : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
        have h_err0 : ((t : ℝ) * 50 + (k : ℝ) * 25) * η_l ≤ 1 := by
          calc ((t : ℝ) * 50 + (k : ℝ) * 25) * η_l ≤ (1 * 50 + 1 * 25) * (1 / 200000) :=
                mul_le_mul (by nlinarith [ht_r, hk_r]) hη_l_le hη_l_pos.le (by norm_num)
            _ ≤ 1 := by norm_num
        have hth0_19 : 19 ≤ (localTheta (θ t) jointG t η_l i k ω).ofLp 0 := by linarith
        have hth0_21 : (localTheta (θ t) jointG t η_l i k ω).ofLp 0 ≤ 21 := by linarith
        have hrad_b : |jointRadSign (ω (.rad ⟨t, ht_lt⟩ i ⟨k, hk_lt⟩))| ≤ 1 :=
          (jointRadSign_abs (ω (.rad ⟨t, ht_lt⟩ i ⟨k, hk_lt⟩))).le
        have hc0 : |jointCenters i 0| ≤ 1 := by fin_cases i <;> simp [jointCenters]
        have hc1 : jointCenters i 1 = 0 := by fin_cases i <;> simp [jointCenters]
        have hnoise0 : |(EuclideanSpace.single (0 : Fin 2)
            (jointRadSign (ω (.rad ⟨t, ht_lt⟩ i ⟨k, hk_lt⟩)))).ofLp 0| ≤ 1 := by
          simpa [EuclideanSpace.single] using hrad_b
        have hnoise1 : (EuclideanSpace.single (0 : Fin 2)
            (jointRadSign (ω (.rad ⟨t, ht_lt⟩ i ⟨k, hk_lt⟩)))).ofLp 1 = 0 := by
          simp [EuclideanSpace.single]
        have hth0_abs : |(localTheta (θ t) jointG t η_l i k ω).ofLp 0| ≤ 21 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hg0_abs : |(jointG t i k ω (localTheta (θ t) jointG t η_l i k ω)).ofLp 0| ≤ 25 := by
          simp only [jointG, ht_lt, hk_lt, ↓reduceDIte, PiLp.add_apply, jointGradF,
            PiLp.sub_apply]
          have h1 : |((localTheta (θ t) jointG t η_l i k ω).ofLp 0 - jointCenters i 0) +
              (EuclideanSpace.single (0 : Fin 2)
                (jointRadSign (ω (.rad ⟨t, ht_lt⟩ i ⟨k, hk_lt⟩)))).ofLp 0| ≤
              |(localTheta (θ t) jointG t η_l i k ω).ofLp 0| + |jointCenters i 0| +
                |(EuclideanSpace.single (0 : Fin 2)
                  (jointRadSign (ω (.rad ⟨t, ht_lt⟩ i ⟨k, hk_lt⟩)))).ofLp 0| := by
            have ha := abs_add_le
              ((localTheta (θ t) jointG t η_l i k ω).ofLp 0 - jointCenters i 0)
              ((EuclideanSpace.single (0 : Fin 2)
                (jointRadSign (ω (.rad ⟨t, ht_lt⟩ i ⟨k, hk_lt⟩)))).ofLp 0)
            have hb := abs_sub ((localTheta (θ t) jointG t η_l i k ω).ofLp 0) (jointCenters i 0)
            linarith
          linarith
        have hg1_eq : (jointG t i k ω (localTheta (θ t) jointG t η_l i k ω)).ofLp 1 =
            (localTheta (θ t) jointG t η_l i k ω).ofLp 1 := by
          simp only [jointG, ht_lt, hk_lt, ↓reduceDIte, PiLp.add_apply, jointGradF,
            PiLp.sub_apply, hc1, hnoise1, sub_zero, add_zero]
        have hstep0 : |η_l * (jointG t i k ω (localTheta (θ t) jointG t η_l i k ω)).ofLp 0| ≤
            25 * η_l := by
          rw [abs_mul, abs_of_nonneg hη_l_pos.le]
          linarith [mul_le_mul_of_nonneg_left hg0_abs hη_l_pos.le]
        have hth1_b : |(localTheta (θ t) jointG t η_l i k ω).ofLp 1| ≤ 5 := by
          have hk5 : (k : ℝ) * (5 * η_l) ≤ 1 := by
            calc (k : ℝ) * (5 * η_l) ≤ 1 * (5 * (1 / 200000)) :=
                  mul_le_mul hk_r (mul_le_mul_of_nonneg_left hη_l_le (by norm_num))
                    (mul_nonneg (by norm_num) hη_l_pos.le) zero_le_one
              _ ≤ 1 := by norm_num
          have h1 := abs_le.mp h1_b
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hstep1 : |η_l * (localTheta (θ t) jointG t η_l i k ω).ofLp 1| ≤ 5 * η_l := by
          rw [abs_mul, abs_of_nonneg hη_l_pos.le]
          linarith [mul_le_mul_of_nonneg_left hth1_b hη_l_pos.le]
        have hnext0 : (localTheta (θ t) jointG t η_l i (k + 1) ω).ofLp 0 =
            (localTheta (θ t) jointG t η_l i k ω).ofLp 0 -
              η_l * (jointG t i k ω (localTheta (θ t) jointG t η_l i k ω)).ofLp 0 := by
          rw [localTheta_succ]; rfl
        have hnext1 : (localTheta (θ t) jointG t η_l i (k + 1) ω).ofLp 1 =
            (localTheta (θ t) jointG t η_l i k ω).ofLp 1 -
              η_l * (localTheta (θ t) jointG t η_l i k ω).ofLp 1 := by
          rw [localTheta_succ]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hg1_eq]
        have hs0 := abs_le.mp hstep0
        have hs1 := abs_le.mp hstep1
        have h1_prev := abs_le.mp h1_b
        push_cast
        refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hgrad_from_state : ∀ t : ℕ, t < 2 →
      (∀ ω : JointOmega,
        20 - (t : ℝ) * (50 * η_l) ≤ (θ t ω) 0 ∧ (θ t ω) 0 ≤ 20 + (t : ℝ) * (50 * η_l) ∧
        (θ t ω) 1 = 2) →
      (∀ i : Fin 3, ∀ ω₁ ω₂ : JointOmega,
        (∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 → ω₁ idx = ω₂ idx) → e t i ω₁ = e t i ω₂) →
      (∀ i : Fin 3, ∀ ω : JointOmega, (e t i ω) 0 = 0 ∧ |(e t i ω) 1| ≤ (t : ℝ) * (5 * η_l)) →
      (∀ ω₁ ω₂ : JointOmega,
        (∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 → ω₁ idx = ω₂ idx) → θ t ω₁ = θ t ω₂) →
      (∀ i : Fin 3, ∀ k < 2, ∀ ω : JointOmega,
        (16 : ℝ) ≤ (localGrad (θ t) jointG t η_l i k ω).ofLp 0 ∧
        (localGrad (θ t) jointG t η_l i k ω).ofLp 0 ≤ 25 ∧
        |(localGrad (θ t) jointG t η_l i k ω).ofLp 1| ≤ 5 / 2) ∧
      (∀ i : Fin 3, ∀ ω : JointOmega,
        (30 : ℝ) * η_l ≤ (localDelta (θ t) jointG t η_l 2 i ω).ofLp 0 ∧
        (localDelta (θ t) jointG t η_l 2 i ω).ofLp 0 ≤ 50 * η_l ∧
        |(localDelta (θ t) jointG t η_l 2 i ω).ofLp 1| ≤ 5 * η_l) ∧
      (∀ i : Fin 3, ∀ ω : JointOmega,
        let u := localDelta (θ t) jointG t η_l 2 i ω + e t i ω
        (30 : ℝ) * η_l ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 50 * η_l ∧
        |u.ofLp 1| ≤ 10 * η_l ∧ |u.ofLp 1| < |u.ofLp 0|) := by
    intro t ht_lt hθ_b he_dep he_b hθ_dep
    have hloc := hloc_from_state t ht_lt hθ_dep hθ_b
    have hgb : ∀ i : Fin 3, ∀ k < 2, ∀ ω : JointOmega,
        (16 : ℝ) ≤ (localGrad (θ t) jointG t η_l i k ω).ofLp 0 ∧
        (localGrad (θ t) jointG t η_l i k ω).ofLp 0 ≤ 25 ∧
        |(localGrad (θ t) jointG t η_l i k ω).ofLp 1| ≤ 5 / 2 := by
      intro i k hk ω
      obtain ⟨h0_lb, h0_ub, h1_b⟩ := (hloc i k hk.le).2 ω
      have ht_r : (t : ℝ) ≤ 1 := by exact_mod_cast (by omega : t ≤ 1)
      have hk_r : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
      have h_err0 : ((t : ℝ) * 50 + (k : ℝ) * 25) * η_l ≤ 1 := by
        calc ((t : ℝ) * 50 + (k : ℝ) * 25) * η_l ≤ (1 * 50 + 1 * 25) * (1 / 200000) :=
              mul_le_mul (by nlinarith [ht_r, hk_r]) hη_l_le hη_l_pos.le (by norm_num)
          _ ≤ 1 := by norm_num
      have h_err1 : (k : ℝ) * (5 * η_l) ≤ 1 / 2 := by
        calc (k : ℝ) * (5 * η_l) ≤ 1 * (5 * (1 / 200000)) :=
              mul_le_mul hk_r (mul_le_mul_of_nonneg_left hη_l_le (by norm_num))
                (mul_nonneg (by norm_num) hη_l_pos.le) zero_le_one
          _ ≤ 1 / 2 := by norm_num
      have hc0 := abs_le.mp (show |jointCenters i 0| ≤ 1 by fin_cases i <;> simp [jointCenters])
      have hc1 : jointCenters i 1 = 0 := by fin_cases i <;> simp [jointCenters]
      have hrad_b := abs_le.mp (jointRadSign_abs (ω (.rad ⟨t, ht_lt⟩ i ⟨k, hk⟩))).le
      have hnoise0_b : -1 ≤ (EuclideanSpace.single (0 : Fin 2)
          (jointRadSign (ω (.rad ⟨t, ht_lt⟩ i ⟨k, hk⟩)))).ofLp 0 ∧
          (EuclideanSpace.single (0 : Fin 2)
            (jointRadSign (ω (.rad ⟨t, ht_lt⟩ i ⟨k, hk⟩)))).ofLp 0 ≤ 1 := by
        simpa [EuclideanSpace.single] using hrad_b
      have hnoise1 : (EuclideanSpace.single (0 : Fin 2)
          (jointRadSign (ω (.rad ⟨t, ht_lt⟩ i ⟨k, hk⟩)))).ofLp 1 = 0 := by
        simp [EuclideanSpace.single]
      have h1_prev := abs_le.mp h1_b
      simp only [localGrad_def, jointG, ht_lt, hk, ↓reduceDIte, PiLp.add_apply, jointGradF,
        PiLp.sub_apply, hc1, hnoise1, sub_zero, add_zero]
      refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hdb : ∀ i : Fin 3, ∀ ω : JointOmega,
        (30 : ℝ) * η_l ≤ (localDelta (θ t) jointG t η_l 2 i ω).ofLp 0 ∧
        (localDelta (θ t) jointG t η_l 2 i ω).ofLp 0 ≤ 50 * η_l ∧
        |(localDelta (θ t) jointG t η_l 2 i ω).ofLp 1| ≤ 5 * η_l := by
      intro i ω
      obtain ⟨g0_lb, g0_ub, g1_b⟩ := hgb i 0 (by decide) ω
      obtain ⟨g1_lb, g1_ub, g11_b⟩ := hgb i 1 (by decide) ω
      have h0_eq : (localDelta (θ t) jointG t η_l 2 i ω).ofLp 0 =
          η_l * ((localGrad (θ t) jointG t η_l i 0 ω).ofLp 0 +
            (localGrad (θ t) jointG t η_l i 1 ω).ofLp 0) := by
        simp only [localDelta_def, localGrad_def, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      have h1_eq : (localDelta (θ t) jointG t η_l 2 i ω).ofLp 1 =
          η_l * ((localGrad (θ t) jointG t η_l i 0 ω).ofLp 1 +
            (localGrad (θ t) jointG t η_l i 1 ω).ofLp 1) := by
        simp only [localDelta_def, localGrad_def, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      have hg1_sum : |(localGrad (θ t) jointG t η_l i 0 ω).ofLp 1 +
          (localGrad (θ t) jointG t η_l i 1 ω).ofLp 1| ≤ 5 :=
        (abs_add_le _ _).trans (by linarith)
      rw [h0_eq, h1_eq, abs_mul, abs_of_nonneg hη_l_pos.le]
      exact ⟨by nlinarith [hη_l_pos], by nlinarith [hη_l_pos],
        (mul_le_mul_of_nonneg_left hg1_sum hη_l_pos.le).trans_eq (by ring)⟩
    have hub : ∀ i : Fin 3, ∀ ω : JointOmega,
        let u := localDelta (θ t) jointG t η_l 2 i ω + e t i ω
        (30 : ℝ) * η_l ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 50 * η_l ∧
        |u.ofLp 1| ≤ 10 * η_l ∧ |u.ofLp 1| < |u.ofLp 0| := by
      intro i ω u
      obtain ⟨hΔ0_lb, hΔ0_ub, hΔ1_b⟩ := hdb i ω
      obtain ⟨he0, he1⟩ := he_b i ω
      have ht_r : (t : ℝ) ≤ 1 := by exact_mod_cast (by omega : t ≤ 1)
      have hu0 : u.ofLp 0 = (localDelta (θ t) jointG t η_l 2 i ω).ofLp 0 := by simp [u, he0]
      have hu1 : |u.ofLp 1| ≤ 10 * η_l := by
        change |(localDelta (θ t) jointG t η_l 2 i ω).ofLp 1 + (e t i ω).ofLp 1| ≤ 10 * η_l
        have h1 := (abs_add_le _ _).trans (add_le_add hΔ1_b he1)
        have h2 : (t : ℝ) * (5 * η_l) ≤ 5 * η_l := by nlinarith [ht_r, hη_l_pos]
        linarith
      have hlt : |u.ofLp 1| < |u.ofLp 0| := by
        have hu0_pos : 0 < u.ofLp 0 := by rw [hu0]; linarith
        rw [abs_of_pos hu0_pos, hu0]
        linarith
      exact ⟨by linarith, by linarith, hu1, hlt⟩
    exact ⟨hgb, hdb, hub⟩
  have h_ind : ∀ t ≤ 2,
      (∀ ω₁ ω₂ : JointOmega,
        (∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 → ω₁ idx = ω₂ idx) → θ t ω₁ = θ t ω₂) ∧
      (∀ i : Fin 3, ∀ ω₁ ω₂ : JointOmega,
        (∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 → ω₁ idx = ω₂ idx) → e t i ω₁ = e t i ω₂) ∧
      (∀ ω : JointOmega,
        20 - (t : ℝ) * (50 * η_l) ≤ (θ t ω) 0 ∧ (θ t ω) 0 ≤ 20 + (t : ℝ) * (50 * η_l) ∧
        (θ t ω) 1 = 2) ∧
      (∀ i : Fin 3, ∀ ω : JointOmega,
        (e t i ω) 0 = 0 ∧ |(e t i ω) 1| ≤ (t : ℝ) * (5 * η_l)) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun ω ↦ ?_, fun i ω ↦ ?_⟩
      · simp [θ, fedEfPartialSeq_zero, jointTheta0]
      · simp [e, fedEfPartialSeq_zero]
    | succ t ih =>
      have ht_lt : t < 2 := Nat.lt_of_succ_le ht
      obtain ⟨ih_θ, ih_e, ih_θb, ih_eb⟩ := ih ht_lt.le
      have hloc_step := hloc_from_state t ht_lt ih_θ ih_θb
      obtain ⟨_, hΔ_b, hu_gt⟩ := hgrad_from_state t ht_lt ih_θb ih_e ih_eb ih_θ
      have hΔ_dep : ∀ i : Fin 3, ∀ ω₁ ω₂ : JointOmega,
          (∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 + 2 → ω₁ idx = ω₂ idx) →
          localDelta (θ t) jointG t η_l 2 i ω₁ = localDelta (θ t) jointG t η_l 2 i ω₂ := by
        intro i ω₁ ω₂ hω
        rw [localDelta_def, localDelta_def, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add]
        have hg0 : localGrad (θ t) jointG t η_l i 0 ω₁ = localGrad (θ t) jointG t η_l i 0 ω₂ := by
          have hloc0 := (hloc_step i 0 (by decide)).1 ω₁ ω₂ fun idx hb ↦ hω idx (by omega)
          have hrad0 : ω₁ (.rad ⟨t, ht_lt⟩ i ⟨0, by decide⟩) =
              ω₂ (.rad ⟨t, ht_lt⟩ i ⟨0, by decide⟩) :=
            hω (.rad ⟨t, ht_lt⟩ i ⟨0, by decide⟩) (by simp [jointIdxBound])
          simp only [localGrad_def, jointG, ht_lt, show (0 : ℕ) < 2 by decide, ↓reduceDIte, hloc0]
          exact congrArg (fun b ↦ jointGradF i _ + EuclideanSpace.single 0 (jointRadSign b)) hrad0
        have hg1 : localGrad (θ t) jointG t η_l i 1 ω₁ = localGrad (θ t) jointG t η_l i 1 ω₂ := by
          have hloc1 := (hloc_step i 1 (by decide)).1 ω₁ ω₂ fun idx hb ↦ hω idx (by omega)
          have hrad1 : ω₁ (.rad ⟨t, ht_lt⟩ i ⟨1, by decide⟩) =
              ω₂ (.rad ⟨t, ht_lt⟩ i ⟨1, by decide⟩) :=
            hω (.rad ⟨t, ht_lt⟩ i ⟨1, by decide⟩) (by simp [jointIdxBound])
          simp only [localGrad_def, jointG, ht_lt, show (1 : ℕ) < 2 by decide, ↓reduceDIte, hloc1]
          exact congrArg (fun b ↦ jointGradF i _ + EuclideanSpace.single 0 (jointRadSign b)) hrad1
        rw [hg0, hg1, add_comm (localGrad (θ t) jointG t η_l i 0 ω₂)]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        rw [add_comm (localGrad (θ t) jointG t η_l i 1 ω₂)]
      have hC_eq : ∀ i : Fin 3, ∀ ω : JointOmega,
          let u := localDelta (θ t) jointG t η_l 2 i ω + e t i ω
          jointC u = WithLp.toLp 2 ![u.ofLp 0, 0] := fun i ω ↦
        topKApply_fin2_of_gt _ (hu_gt i ω).2.2.2
      have hM_dep : ∀ ω₁ ω₂ : JointOmega,
          (∀ idx : JointIdx, jointIdxBound idx ≤ (t + 1) * 2 → ω₁ idx = ω₂ idx) →
          jointMsamp t ω₁ = jointMsamp t ω₂ := fun ω₁ ω₂ hω ↦ by
        dsimp only [jointMsamp]
        rw [dite_eq_left ht_lt, dite_eq_left ht_lt]
        exact congrArg Subtype.val (hω (.samp ⟨t, ht_lt⟩) (by simp [jointIdxBound]))
      have hθ_succ_dep : ∀ ω₁ ω₂ : JointOmega,
          (∀ idx : JointIdx, jointIdxBound idx ≤ (t + 1) * 2 → ω₁ idx = ω₂ idx) →
          θ (t + 1) ω₁ = θ (t + 1) ω₂ := fun ω₁ ω₂ hω ↦ by
        have hlt : ∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 → ω₁ idx = ω₂ idx :=
          fun idx hb ↦ hω idx (by omega)
        have hlt2 : ∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 + 2 → ω₁ idx = ω₂ idx :=
          fun idx hb ↦ hω idx (by omega)
        dsimp only [θ]; rw [fedEfPartialSeq_succ, fedEfPartialSeq_succ]
        change θ t ω₁ - (1 : ℝ) • ((2 : ℝ)⁻¹ • ∑ i ∈ jointMsamp t ω₁,
            jointC (localDelta (θ t) jointG t η_l 2 i ω₁ + e t i ω₁)) =
          θ t ω₂ - (1 : ℝ) • ((2 : ℝ)⁻¹ • ∑ i ∈ jointMsamp t ω₂,
            jointC (localDelta (θ t) jointG t η_l 2 i ω₂ + e t i ω₂))
        rw [ih_θ ω₁ ω₂ hlt, hM_dep ω₁ ω₂ hω]
        congr 3
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hΔ_dep j ω₁ ω₂ hlt2, ih_e j ω₁ ω₂ hlt]
      have he_succ_dep : ∀ i : Fin 3, ∀ ω₁ ω₂ : JointOmega,
          (∀ idx : JointIdx, jointIdxBound idx ≤ (t + 1) * 2 → ω₁ idx = ω₂ idx) →
          e (t + 1) i ω₁ = e (t + 1) i ω₂ := fun i ω₁ ω₂ hω ↦ by
        have hlt : ∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 → ω₁ idx = ω₂ idx :=
          fun idx hb ↦ hω idx (by omega)
        have hlt2 : ∀ idx : JointIdx, jointIdxBound idx ≤ t * 2 + 2 → ω₁ idx = ω₂ idx :=
          fun idx hb ↦ hω idx (by omega)
        dsimp only [e]; rw [fedEfPartialSeq_succ, fedEfPartialSeq_succ]
        change (if i ∈ jointMsamp t ω₁ then
            e t i ω₁ + localDelta (θ t) jointG t η_l 2 i ω₁ -
              jointC (localDelta (θ t) jointG t η_l 2 i ω₁ + e t i ω₁) else e t i ω₁) =
          (if i ∈ jointMsamp t ω₂ then
            e t i ω₂ + localDelta (θ t) jointG t η_l 2 i ω₂ -
              jointC (localDelta (θ t) jointG t η_l 2 i ω₂ + e t i ω₂) else e t i ω₂)
        rw [hM_dep ω₁ ω₂ hω, ih_e i ω₁ ω₂ hlt, hΔ_dep i ω₁ ω₂ hlt2]
      have hθ_succ_b : ∀ ω : JointOmega,
          20 - ((t + 1 : ℕ) : ℝ) * (50 * η_l) ≤ (θ (t + 1) ω).ofLp 0 ∧
          (θ (t + 1) ω).ofLp 0 ≤ 20 + ((t + 1 : ℕ) : ℝ) * (50 * η_l) ∧
          (θ (t + 1) ω).ofLp 1 = 2 := by
        intro ω
        obtain ⟨h0_lb, h0_ub, h1_eq⟩ := ih_θb ω
        have hM_card : (jointMsamp t ω).card = 2 := by
          dsimp only [jointMsamp]; rw [dite_eq_left ht_lt]
          exact (Finset.mem_powersetCard.mp (ω (.samp ⟨t, ht_lt⟩)).2).2
        have hsum_coord : ∀ j : Fin 2,
            (∑ i ∈ jointMsamp t ω, jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp j =
              ∑ i ∈ jointMsamp t ω,
                (jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp j := by
          intro j
          induction (jointMsamp t ω) using Finset.induction with
          | empty => simp
          | insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
        have h0_sum_lb :
            (2 : ℝ) * (30 * η_l) ≤
              ∑ i ∈ jointMsamp t ω,
                (jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 0 := by
          have hterm : ∀ i ∈ jointMsamp t ω,
              30 * η_l ≤ (jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 0 := by
            intro i _
            rw [hC_eq i ω]
            simpa using (hu_gt i ω).1
          calc (2 : ℝ) * (30 * η_l) = ∑ _ ∈ jointMsamp t ω, (30 * η_l : ℝ) := by
                rw [Finset.sum_const, hM_card, nsmul_eq_mul]; norm_num
            _ ≤ _ := Finset.sum_le_sum hterm
        have h0_sum_ub :
            ∑ i ∈ jointMsamp t ω,
              (jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 0 ≤
            (2 : ℝ) * (50 * η_l) := by
          have hterm : ∀ i ∈ jointMsamp t ω,
              (jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 0 ≤ 50 * η_l := by
            intro i _
            rw [hC_eq i ω]
            simpa using (hu_gt i ω).2.1
          calc _ ≤ ∑ _ ∈ jointMsamp t ω, (50 * η_l : ℝ) := Finset.sum_le_sum hterm
            _ = (2 : ℝ) * (50 * η_l) := by
                rw [Finset.sum_const, hM_card, nsmul_eq_mul]; norm_num
        have h1_sum_eq :
            ∑ i ∈ jointMsamp t ω,
              (jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 1 = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [hC_eq i ω]
          simp
        have hθ0_eq : (θ (t + 1) ω).ofLp 0 =
            (θ t ω).ofLp 0 - (1 / 2 : ℝ) * ∑ i ∈ jointMsamp t ω,
              (jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 0 := by
          dsimp only [θ]; rw [fedEfPartialSeq_succ]
          change (θ t ω).ofLp 0 - (1 : ℝ) * ((2 : ℝ)⁻¹ *
              (∑ i ∈ jointMsamp t ω,
                jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 0) = _
          rw [hsum_coord 0]
          ring
        have hθ1_eq : (θ (t + 1) ω).ofLp 1 = (θ t ω).ofLp 1 := by
          dsimp only [θ]; rw [fedEfPartialSeq_succ]; dsimp only
          simp only [PiLp.sub_apply, PiLp.smul_apply, one_smul, smul_eq_mul]
          rw [hsum_coord 1, h1_sum_eq, mul_zero, sub_zero]
        push_cast
        refine ⟨by linarith, by linarith, by rw [hθ1_eq, h1_eq]⟩
      have he_succ_b : ∀ i : Fin 3, ∀ ω : JointOmega,
          (e (t + 1) i ω).ofLp 0 = 0 ∧
            |(e (t + 1) i ω).ofLp 1| ≤ ((t + 1 : ℕ) : ℝ) * (5 * η_l) := by
        intro i ω
        obtain ⟨he0, he1⟩ := ih_eb i ω
        obtain ⟨_, _, hΔ1_b⟩ := hΔ_b i ω
        dsimp only [e]; rw [fedEfPartialSeq_succ]; dsimp only
        by_cases hi : i ∈ jointMsamp t ω
        · rw [ite_eq_left hi]
          have hC_i := hC_eq i ω
          have h0 : (e t i ω + localDelta (θ t) jointG t η_l 2 i ω -
              jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 0 = 0 := by
            rw [hC_i]
            simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero]
            ring
          have h1 : |(e t i ω + localDelta (θ t) jointG t η_l 2 i ω -
              jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 1| ≤
              ((t + 1 : ℕ) : ℝ) * (5 * η_l) := by
            rw [hC_i]
            simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              sub_zero]
            have ha := (abs_add_le ((e t i ω).ofLp 1)
              ((localDelta (θ t) jointG t η_l 2 i ω).ofLp 1)).trans (add_le_add he1 hΔ1_b)
            push_cast
            linarith
          exact ⟨h0, h1⟩
        · rw [ite_eq_right hi]
          push_cast
          exact ⟨he0, he1.trans (by linarith)⟩
      exact ⟨hθ_succ_dep, he_succ_dep, hθ_succ_b, he_succ_b⟩
  refine ⟨h_ind, fun t ht i ω₁ ω₂ hω ↦ ?_, fun t ht i k hk ω₁ ω₂ hω ↦ ?_,
      fun t ht i k hk ω ↦ ?_, fun t ht i ω ↦ ?_⟩
  · obtain ⟨ih_θ, _, ih_θb, _⟩ := h_ind t ht.le
    have hloc_step := hloc_from_state t ht ih_θ ih_θb
    rw [localDelta_def, localDelta_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    have hg0 : localGrad (θ t) jointG t η_l i 0 ω₁ = localGrad (θ t) jointG t η_l i 0 ω₂ := by
      have hloc0 := (hloc_step i 0 (by decide)).1 ω₁ ω₂ fun idx hb ↦ hω idx (by omega)
      have hrad0 : ω₁ (.rad ⟨t, ht⟩ i ⟨0, by decide⟩) = ω₂ (.rad ⟨t, ht⟩ i ⟨0, by decide⟩) :=
        hω (.rad ⟨t, ht⟩ i ⟨0, by decide⟩) (by simp [jointIdxBound])
      simp only [localGrad_def, jointG, ht, show (0 : ℕ) < 2 by decide, ↓reduceDIte, hloc0]
      exact congrArg (fun b ↦ jointGradF i _ + EuclideanSpace.single 0 (jointRadSign b)) hrad0
    have hg1 : localGrad (θ t) jointG t η_l i 1 ω₁ = localGrad (θ t) jointG t η_l i 1 ω₂ := by
      have hloc1 := (hloc_step i 1 (by decide)).1 ω₁ ω₂ fun idx hb ↦ hω idx (by omega)
      have hrad1 : ω₁ (.rad ⟨t, ht⟩ i ⟨1, by decide⟩) = ω₂ (.rad ⟨t, ht⟩ i ⟨1, by decide⟩) :=
        hω (.rad ⟨t, ht⟩ i ⟨1, by decide⟩) (by simp [jointIdxBound])
      simp only [localGrad_def, jointG, ht, show (1 : ℕ) < 2 by decide, ↓reduceDIte, hloc1]
      exact congrArg (fun b ↦ jointGradF i _ + EuclideanSpace.single 0 (jointRadSign b)) hrad1
    rw [hg0, hg1, add_comm (localGrad (θ t) jointG t η_l i 0 ω₂)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [add_comm (localGrad (θ t) jointG t η_l i 1 ω₂)]
  · obtain ⟨ih_θ, _, ih_θb, _⟩ := h_ind t ht.le
    exact (hloc_from_state t ht ih_θ ih_θb i k hk.le).1 ω₁ ω₂ hω
  · obtain ⟨ih_θ, ih_e, ih_θb, ih_eb⟩ := h_ind t ht.le
    obtain ⟨hgb, _, _⟩ := hgrad_from_state t ht ih_θb ih_e ih_eb ih_θ
    obtain ⟨g_lb, g_ub, g1_b⟩ := hgb i k hk ω
    have h0_abs : |(localGrad (θ t) jointG t η_l i k ω).ofLp 0| ≤ 25 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h0_sq : ((localGrad (θ t) jointG t η_l i k ω).ofLp 0) ^ 2 ≤ 25 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h0_abs 2
    have h1_sq : ((localGrad (θ t) jointG t η_l i k ω).ofLp 1) ^ 2 ≤ (5 / 2) ^ 2 := by
      rw [← sq_abs ((localGrad (θ t) jointG t η_l i k ω).ofLp 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) g1_b 2
    have hsq : ‖localGrad (θ t) jointG t η_l i k ω‖ ^ 2 ≤ 30 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at hsqrt
  · obtain ⟨ih_θ, ih_e, ih_θb, ih_eb⟩ := h_ind t ht.le
    obtain ⟨_, _, hub⟩ := hgrad_from_state t ht ih_θb ih_e ih_eb ih_θ
    obtain ⟨h1, _, h3, h4⟩ := hub i ω
    exact ⟨h1, h3, h4⟩

/-- Joint non-degenerate intended-domain witness verifying that all assumptions of Theorem 4
(`fedEfPartial_convergence`, plus `HasBoundedGradients` from Theorem 3) are jointly consistent
on a genuinely heterogeneous ($n = 3$, $\sigma_g = \sqrt{2/3} > 0$), partial-participation
($m = 2 < n$), multi-step ($K = 2$), multi-dimensional ($d = 2$) problem over $T = 2$ rounds with
nonzero Rademacher gradient noise ($\sigma = 1$), non-identity Top-1 compressor
($q_{\mathcal{C}} = \sqrt{1/2}$), nontrivial compression discrepancy ($q_{\mathcal{A}} = 1/2$),
bounded stochastic gradients ($G = 30$), and uniform without-replacement client subsets
$\mathcal{M}_t \in \binom{[3]}{2}$. -/
theorem exists_joint_federated_witness :
    ∃ (n d T K m : ℕ) (Ω : Type) (m₀ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ m₀) (L q_C q_A q η η_l σ σ_g G : ℝ)
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
      (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (M : ℕ → Ω → Finset (Fin n))
      (θStar : EuclideanSpace ℝ (Fin d)),
      let C₁ : ℝ := q ^ 2 / (1 - q ^ 2) ^ 3
      2 ≤ n ∧ 2 ≤ d ∧ 2 ≤ T ∧ 2 ≤ K ∧ 1 ≤ m ∧ m < n ∧
      0 < L ∧ 0 < σ ∧ 0 < σ_g ∧ 0 < q_C ∧ 0 < q_A ∧ 0 < η ∧ 0 < η_l ∧ 0 < G ∧
      q_C ≤ q ∧ q_A ≤ q ∧ q < 1 ∧
      Measurable C ∧ IsDeviateCompressor C q_C ∧ IsSmoothClients L f gradF ∧
      HasBoundedVariance P ℱ gradF g
        (fun t ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta) T K η_l σ σ_g ∧
      HasCompressionDiscrepancy P C
        (fun t i ω ↦ localDelta
          (fun ω' ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω').theta) g t η_l K i ω)
        (fun t i ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).err i) T q_A ∧
      HasBoundedGradients g
        (fun t ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta) T K η_l G ∧
      IsUniformClientSampling P ℱ g
        (fun t ω ↦ (fedEfPartialSeq θ₀ C g M K m η η_l t ω).theta) M T K m η_l ∧
      6 * (K : ℝ) * L * η_l ≤ 1 ∧
      96 * (((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (K : ℝ) * L * η * η_l ≤ (m : ℝ) ∧
      53760 * ((n - m : ℕ) : ℝ) * C₁ * (K : ℝ) * L * η * η_l ≤ (m : ℝ) ^ 2 ∧
      4 * (K : ℝ) * L * η * η_l ≤ 1 ∧
      128 * C₁ * (n : ℝ) ^ 2 * (K : ℝ) * L * η * η_l ≤ (m : ℝ) ^ 2 ∧
      IsMinOn (clientAvgObj f) Set.univ θStar := by
  let _hp := isProbabilityMeasure_jointMeasure
  let q_C : ℝ := Real.sqrt (1 - (1 : ℝ) / 2)
  let q_A : ℝ := 1 / 2
  let q : ℝ := q_C
  let η : ℝ := 1
  let η_l : ℝ := 1 / 200000
  let σ : ℝ := 1
  let σ_g : ℝ := Real.sqrt (2 / 3)
  let G : ℝ := 30
  let θStar : EuclideanSpace ℝ (Fin 2) := 0
  let θ := fun t ω ↦ (fedEfPartialSeq jointTheta0 jointC jointG jointMsamp 2 2 1 η_l t ω).theta
  let e := fun t i ω ↦ (fedEfPartialSeq jointTheta0 jointC jointG jointMsamp 2 2 1 η_l t ω).err i
  have hη_l_pos : 0 < η_l := by dsimp only [η_l]; norm_num
  have hη_l_le : η_l ≤ 1 / 200000 := le_rfl
  obtain ⟨h_ind, hΔ_dep, hloc_dep, hgrad_b, hu_gt⟩ :=
    joint_localTheta_dep η_l hη_l_pos hη_l_le
  obtain ⟨hsmooth, hmin, hhet⟩ := joint_obj_smooth_het
  obtain ⟨hstep1, hstep2, hstep3, hstep4, hstep5⟩ := joint_step_bounds
  have hC_meas : Measurable jointC := measurable_topKApply (Fin 2) 1
  have hC : IsDeviateCompressor jointC q_C := by
    simpa [jointC, q_C] using
      isDeviateCompressor_topK (ι := Fin 2) (r := 1) (by decide) (by decide)
  have hqC_pos : 0 < q_C := Real.sqrt_pos.mpr (by norm_num)
  have hq1 : q < 1 := hC.lt_one
  have hqA_le : q_A ≤ q := by
    have hsq : q_A ^ 2 ≤ q ^ 2 := by
      dsimp only [q_A, q, q_C]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero hqC_pos.le hsq
  have hfil_le : ∀ k : ℕ,
      (⨆ idx ∈ (Finset.univ.filter (fun idx : JointIdx ↦ jointIdxBound idx ≤ k)),
        MeasurableSpace.comap (fun ω : JointOmega ↦ ω idx) inferInstance) ≤
      jointFiltration k := by
    intro k
    refine iSup₂_le fun idx hidx ↦ ?_
    exact le_iSup_of_le idx (le_iSup_of_le (Finset.mem_filter.mp hidx).2 le_rfl)
  have hvar : HasBoundedVariance jointMeasure jointFiltration jointGradF
      jointG θ 2 2 η_l σ σ_g := by
    refine ⟨by norm_num, Real.sqrt_nonneg _, fun t ht ↦ ?_, fun t ht i k hk ↦ ?_,
      fun t ht k hk i j hij ↦ ?_, fun t _ ↦ ?_⟩
    · have hsm : StronglyMeasurable[jointFiltration (t * 2)] (θ t) := by
        refine ((measurable_pi_coordSubset_j
          (Finset.univ.filter (fun idx : JointIdx ↦ jointIdxBound idx ≤ t * 2))
          fun ω₁ ω₂ hω ↦ (h_ind t ht.le).1 ω₁ ω₂ fun idx hb ↦
            hω idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).mono
          (hfil_le (t * 2)) le_rfl).stronglyMeasurable
      exact ⟨hsm, memLp_of_finite_norm_j _⟩
    · let idx : JointIdx := .rad ⟨t, ht⟩ i ⟨k, hk⟩
      let noise : JointOmega → EuclideanSpace ℝ (Fin 2) := fun ω ↦
        EuclideanSpace.single 0 (jointRadSign (ω idx))
      have hloc_sm : StronglyMeasurable[jointFiltration (t * 2 + k)]
          (localTheta (θ t) jointG t η_l i k) := by
        refine ((measurable_pi_coordSubset_j
          (Finset.univ.filter (fun j : JointIdx ↦ jointIdxBound j ≤ t * 2 + k))
          fun ω₁ ω₂ hω ↦ hloc_dep t ht i k hk ω₁ ω₂ fun j hb ↦
            hω j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).mono
          (hfil_le (t * 2 + k)) le_rfl).stronglyMeasurable
      have hgrad_sm : StronglyMeasurable[jointFiltration (t * 2 + k)]
          (fun ω ↦ jointGradF i (localTheta (θ t) jointG t η_l i k ω)) :=
        (hsmooth.2 i).continuous_grad.comp_stronglyMeasurable hloc_sm
      have hnoise_sm : StronglyMeasurable[jointFiltration (t * 2 + k + 1)] noise := by
        have hcomp : noise =
            (fun b : jointFiber idx ↦ EuclideanSpace.single (0 : Fin 2) (jointRadSign b)) ∘
              (fun ω : JointOmega ↦ ω idx) := rfl
        rw [hcomp]
        refine ((measurable_of_finite _).comp (measurable_iff_comap_le.mpr ?_)).stronglyMeasurable
        exact le_iSup_of_le idx (le_iSup_of_le (by simp [idx, jointIdxBound]) le_rfl)
      have hlg_eq : localGrad (θ t) jointG t η_l i k =
          (fun ω ↦ jointGradF i (localTheta (θ t) jointG t η_l i k ω)) + noise := by
        ext ω c
        simp [localGrad_def, jointG, ht, hk, noise, idx]
      have hlg_sm : StronglyMeasurable[jointFiltration (t * 2 + k + 1)]
          (localGrad (θ t) jointG t η_l i k) := by
        rw [hlg_eq]
        exact (hgrad_sm.mono (jointFiltration.mono (by omega))).add hnoise_sm
      have hnoise_indep : Indep (MeasurableSpace.comap (fun ω : JointOmega ↦ ω idx) inferInstance)
          (jointFiltration (t * 2 + k)) jointMeasure := by
        let S : Finset JointIdx :=
          Finset.univ.filter (fun j : JointIdx ↦ jointIdxBound j ≤ t * 2 + k)
        have hdisj : Disjoint ({idx} : Set JointIdx) (S : Set JointIdx) := by
          refine Set.disjoint_singleton_left.mpr fun hmem ↦ ?_
          have hb : jointIdxBound idx ≤ t * 2 + k :=
            (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2
          simp [idx, jointIdxBound] at hb
        have hind := indep_iSup_of_disjoint (fun j ↦ (measurable_pi_apply j).comap_le)
          joint_rad_iIndep hdisj
        have hlhs : MeasurableSpace.comap (fun ω : JointOmega ↦ ω idx) inferInstance ≤
            ⨆ j ∈ ({idx} : Set JointIdx),
              MeasurableSpace.comap (fun ω : JointOmega ↦ ω j) inferInstance :=
          le_iSup_of_le idx (le_iSup_of_le (Set.mem_singleton idx) le_rfl)
        have hrhs : jointFiltration (t * 2 + k) ≤
            ⨆ j ∈ (S : Set JointIdx),
              MeasurableSpace.comap (fun ω : JointOmega ↦ ω j) inferInstance := by
          refine iSup₂_le fun j hj ↦ ?_
          exact le_iSup_of_le j (le_iSup_of_le (Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)) le_rfl)
        exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hrhs) hlhs
      have hnoise_comap :
          StronglyMeasurable[MeasurableSpace.comap (fun ω : JointOmega ↦ ω idx) inferInstance]
            noise := by
        have hcomp : noise =
            (fun b : jointFiber idx ↦ EuclideanSpace.single (0 : Fin 2) (jointRadSign b)) ∘
              (fun ω : JointOmega ↦ ω idx) := rfl
        rw [hcomp]
        exact (measurable_of_finite _).comp
          (comap_measurable (fun ω : JointOmega ↦ ω idx)) |>.stronglyMeasurable
      have hce_grad :
          jointMeasure[fun ω ↦ jointGradF i (localTheta (θ t) jointG t η_l i k ω) |
            jointFiltration (t * 2 + k)] =
          fun ω ↦ jointGradF i (localTheta (θ t) jointG t η_l i k ω) :=
        condExp_of_stronglyMeasurable (jointFiltration.le _) hgrad_sm Integrable.of_finite
      have hce_noise :
          jointMeasure[noise | jointFiltration (t * 2 + k)] =ᵐ[jointMeasure]
            fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
        have _hsf : SigmaFinite (jointMeasure.trim (jointFiltration.le (t * 2 + k))) := by
          refine @MeasureTheory.IsFiniteMeasure.toSigmaFinite _ _
            (jointMeasure.trim (jointFiltration.le (t * 2 + k))) ?_
          exact ⟨by rw [trim_measurableSet_eq (jointFiltration.le (t * 2 + k)) MeasurableSet.univ]
                    exact measure_lt_top jointMeasure Set.univ⟩
        have h1 := condExp_indep_eq (m₁ := MeasurableSpace.comap (fun ω : JointOmega ↦ ω idx)
          inferInstance) (m₂ := jointFiltration (t * 2 + k)) (μ := jointMeasure)
          (measurable_pi_apply idx).comap_le (jointFiltration.le _) hnoise_comap hnoise_indep
        have hmean : ∫ ω : JointOmega, noise ω ∂jointMeasure = 0 :=
          joint_rad_vec_integral_zero _ _ _
        rwa [hmean] at h1
      have hce_tot :
          jointMeasure[localGrad (θ t) jointG t η_l i k | jointFiltration (t * 2 + k)] =ᵐ[
            jointMeasure]
            fun ω ↦ jointGradF i (localTheta (θ t) jointG t η_l i k ω) := by
        rw [hlg_eq]
        have hadd := condExp_add (μ := jointMeasure)
          (f := fun ω ↦ jointGradF i (localTheta (θ t) jointG t η_l i k ω))
          (g := noise) Integrable.of_finite Integrable.of_finite (jointFiltration (t * 2 + k))
        filter_upwards [hadd, hce_noise] with ω hω1 hω2
        rw [hω1, Pi.add_apply, hce_grad, hω2, add_zero]
      have hvar_eq :
          ∫ ω, ‖localGrad (θ t) jointG t η_l i k ω -
            jointGradF i (localTheta (θ t) jointG t η_l i k ω)‖ ^ 2 ∂jointMeasure ≤ σ ^ 2 := by
        have hpt : ∀ ω : JointOmega,
            ‖localGrad (θ t) jointG t η_l i k ω -
              jointGradF i (localTheta (θ t) jointG t η_l i k ω)‖ ^ 2 = 1 := fun ω ↦ by
          have hsub : localGrad (θ t) jointG t η_l i k ω -
              jointGradF i (localTheta (θ t) jointG t η_l i k ω) = noise ω := by
            rw [hlg_eq]; simp
          rw [hsub, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          change (EuclideanSpace.single (0 : Fin 2) (jointRadSign (ω idx))).ofLp 0 ^ 2 +
              (EuclideanSpace.single (0 : Fin 2) (jointRadSign (ω idx))).ofLp 1 ^ 2 = 1
          have h0 : (EuclideanSpace.single (0 : Fin 2) (jointRadSign (ω idx))).ofLp 0 =
              jointRadSign (ω idx) := by simp [EuclideanSpace.single]
          have h1 : (EuclideanSpace.single (0 : Fin 2) (jointRadSign (ω idx))).ofLp 1 = 0 := by
            simp [EuclideanSpace.single]
          rw [h0, h1, zero_pow two_ne_zero, add_zero, ← sq_abs]
          have habs : |jointRadSign (ω idx)| = 1 := by
            cases ω idx <;> simp [jointRadSign]
          rw [habs, one_pow]
        simp only [hpt, integral_const, smul_eq_mul, probReal_univ, σ, one_pow]
        norm_num
      exact ⟨hlg_sm, memLp_of_finite_norm_j _, hce_tot, hvar_eq⟩
    · let idx_i : JointIdx := .rad ⟨t, ht⟩ i ⟨k, hk⟩
      let idx_j : JointIdx := .rad ⟨t, ht⟩ j ⟨k, hk⟩
      have hne_idx : idx_i ≠ idx_j := fun h ↦ by
        injection h with _ heq _
        exact hij heq
      have hind_funs :
          (fun ω : JointOmega ↦ jointRadSign (ω idx_i)) ⟂ᵢ[jointMeasure]
            (fun ω : JointOmega ↦ jointRadSign (ω idx_j)) := by
        have hind_m : Indep
            (MeasurableSpace.comap (fun ω : JointOmega ↦ ω idx_i) inferInstance)
            (MeasurableSpace.comap (fun ω : JointOmega ↦ ω idx_j) inferInstance)
            jointMeasure :=
          joint_rad_iIndep.indep hne_idx
        have hm1 : Measurable[MeasurableSpace.comap (fun ω : JointOmega ↦ ω idx_i) inferInstance]
            (fun ω : JointOmega ↦ jointRadSign (ω idx_i)) := by
          let fi : JointOmega → jointFiber idx_i := fun ω ↦ ω idx_i
          have hfi : Measurable[MeasurableSpace.comap fi inferInstance] fi := comap_measurable fi
          have hcomp : (fun ω : JointOmega ↦ jointRadSign (ω idx_i)) =
              (fun b : jointFiber idx_i ↦ jointRadSign b) ∘ fi := rfl
          rw [hcomp]
          have hfin : Measurable (fun b : jointFiber idx_i ↦ jointRadSign b) := by
            let _m := instJointFiberMeas idx_i
            let _s := instJointFiberSing idx_i
            exact measurable_of_finite (fun b : jointFiber idx_i ↦ jointRadSign b)
          exact hfin.comp hfi
        have hm2 : Measurable[MeasurableSpace.comap (fun ω : JointOmega ↦ ω idx_j) inferInstance]
            (fun ω : JointOmega ↦ jointRadSign (ω idx_j)) := by
          let fj : JointOmega → jointFiber idx_j := fun ω ↦ ω idx_j
          have hfj : Measurable[MeasurableSpace.comap fj inferInstance] fj := comap_measurable fj
          have hcomp : (fun ω : JointOmega ↦ jointRadSign (ω idx_j)) =
              (fun b : jointFiber idx_j ↦ jointRadSign b) ∘ fj := rfl
          rw [hcomp]
          have hfin : Measurable (fun b : jointFiber idx_j ↦ jointRadSign b) := by
            let _m := instJointFiberMeas idx_j
            let _s := instJointFiberSing idx_j
            exact measurable_of_finite (fun b : jointFiber idx_j ↦ jointRadSign b)
          exact hfin.comp hfj
        rw [IndepFun_iff_Indep]
        refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_m hm2.comap_le)
          hm1.comap_le
      have hpt : (fun ω : JointOmega ↦
          ⟪localGrad (θ t) jointG t η_l i k ω - jointGradF i (localTheta (θ t) jointG t η_l i k ω),
           localGrad (θ t) jointG t η_l j k ω -
             jointGradF j (localTheta (θ t) jointG t η_l j k ω)⟫) =
          fun ω ↦ jointRadSign (ω idx_i) * jointRadSign (ω idx_j) := by
        ext ω
        simp only [localGrad_def, jointG, ht, hk, ↓reduceDIte, idx_i, idx_j, add_sub_cancel_left,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
          EuclideanSpace.single, Fin.isValue]
        change (if (0 : Fin 2) = 0 then jointRadSign (ω (.rad ⟨t, ht⟩ j ⟨k, hk⟩)) else 0) *
            (if (0 : Fin 2) = 0 then jointRadSign (ω (.rad ⟨t, ht⟩ i ⟨k, hk⟩)) else 0) +
          (if (1 : Fin 2) = 0 then jointRadSign (ω (.rad ⟨t, ht⟩ j ⟨k, hk⟩)) else 0) *
            (if (1 : Fin 2) = 0 then jointRadSign (ω (.rad ⟨t, ht⟩ i ⟨k, hk⟩)) else 0) =
          jointRadSign (ω (.rad ⟨t, ht⟩ i ⟨k, hk⟩)) *
            jointRadSign (ω (.rad ⟨t, ht⟩ j ⟨k, hk⟩))
        simp [mul_comm]
      rw [hpt, hind_funs.integral_fun_mul_eq_mul_integral
        (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable,
        joint_rad_integral_zero, zero_mul]
    · have hpt : ∀ ω : JointOmega,
          ((3 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin 3, ‖jointGradF i (θ t ω) - clientAvgGrad jointGradF (θ t ω)‖ ^ 2 =
            σ_g ^ 2 := fun ω ↦ by
        dsimp only [σ_g]
        push_cast
        exact hhet (θ t ω)
      have hfun : (fun ω : JointOmega ↦
          ((3 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin 3, ‖jointGradF i (θ t ω) - clientAvgGrad jointGradF (θ t ω)‖ ^ 2) =
          fun _ ↦ σ_g ^ 2 := funext hpt
      rw [hfun, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hdisc : HasCompressionDiscrepancy jointMeasure jointC
      (fun t i ω ↦ localDelta (θ t) jointG t η_l 2 i ω) e 2 q_A := by
    refine ⟨by norm_num, by norm_num, fun t ht ↦ ?_⟩
    have hpt : ∀ ω : JointOmega,
        ‖(3 : ℝ)⁻¹ • ∑ i : Fin 3, jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω) -
          (3 : ℝ)⁻¹ • ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)‖ ^ 2 ≤
        q_A ^ 2 *
          ‖(3 : ℝ)⁻¹ • ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)‖ ^ 2 := by
      intro ω
      have hC_i : ∀ i : Fin 3,
          jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω) =
            WithLp.toLp 2 ![(localDelta (θ t) jointG t η_l 2 i ω + e t i ω).ofLp 0, 0] :=
        fun i ↦ topKApply_fin2_of_gt _ (hu_gt t ht i ω).2.2
      have hsum_c : ∀ j : Fin 2, ∀ F : Fin 3 → EuclideanSpace ℝ (Fin 2),
          (∑ i : Fin 3, F i).ofLp j = ∑ i : Fin 3, (F i).ofLp j := fun j F ↦ by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]; rfl
      have hdiff0 : ((3 : ℝ)⁻¹ • ∑ i : Fin 3,
          jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω) -
          (3 : ℝ)⁻¹ • ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 0 = 0 := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsum_c 0]
        have heq : ∑ i : Fin 3, (jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 0 =
            ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω).ofLp 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hC_i i]; simp
        rw [heq, sub_self]
      have hdiff1 : ((3 : ℝ)⁻¹ • ∑ i : Fin 3,
          jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω) -
          (3 : ℝ)⁻¹ • ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 1 =
          -((3 : ℝ)⁻¹ * ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω).ofLp 1) := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsum_c 1]
        have hz :
            ∑ i : Fin 3, (jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 1 = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [hC_i i]; simp
        rw [hz, mul_zero, zero_sub]
      have hlhs_le :
          ‖(3 : ℝ)⁻¹ • ∑ i : Fin 3, jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω) -
            (3 : ℝ)⁻¹ • ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)‖ ^ 2 ≤
          100 * η_l ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hdiff0, hdiff1, zero_pow two_ne_zero,
          zero_add, neg_sq]
        have hsum_abs : |∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω).ofLp 1| ≤
            30 * η_l := by
          calc |∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω).ofLp 1|
              ≤ ∑ i : Fin 3, |(localDelta (θ t) jointG t η_l 2 i ω + e t i ω).ofLp 1| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin 3, (10 * η_l : ℝ) := Finset.sum_le_sum fun i _ ↦ (hu_gt t ht i ω).2.1
            _ = 30 * η_l := by simp; ring
        have havg_abs :
            |(3 : ℝ)⁻¹ * ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω).ofLp 1| ≤
            10 * η_l := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹)]
          have hmul := mul_le_mul_of_nonneg_left hsum_abs (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹)
          exact hmul.trans_eq (by ring)
        rw [← sq_abs
          ((3 : ℝ)⁻¹ * ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω).ofLp 1)]
        exact (pow_le_pow_left₀ (abs_nonneg _) havg_abs 2).trans_eq (by ring)
      have hrhs_ge :
          (30 * η_l) ^ 2 ≤
            ‖(3 : ℝ)⁻¹ • ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have h0_lb : 30 * η_l ≤ ((3 : ℝ)⁻¹ • ∑ i : Fin 3,
            (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 0 := by
          simp only [PiLp.smul_apply, smul_eq_mul, hsum_c 0]
          have hsum_lb : 90 * η_l ≤
              ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω).ofLp 0 := by
            calc (90 * η_l : ℝ) = ∑ _i : Fin 3, (30 * η_l : ℝ) := by simp; ring
              _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (hu_gt t ht i ω).1
          have hmul := mul_le_mul_of_nonneg_left hsum_lb (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹)
          exact (by ring : (30 * η_l : ℝ) = (3 : ℝ)⁻¹ * (90 * η_l)).symm ▸ hmul
        have h0_sq : (30 * η_l) ^ 2 ≤
            (((3 : ℝ)⁻¹ •
              ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 0) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h0_lb 2
        linarith [sq_nonneg (((3 : ℝ)⁻¹ • ∑ i : Fin 3,
          (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)).ofLp 1)]
      have hnum : 100 * η_l ^ 2 ≤ q_A ^ 2 * (30 * η_l) ^ 2 := by
        dsimp only [q_A]; nlinarith [sq_nonneg η_l]
      have hqA_nn : 0 ≤ q_A ^ 2 := sq_nonneg q_A
      linarith [mul_le_mul_of_nonneg_left hrhs_ge hqA_nn]
    change ∫ ω : JointOmega,
        ‖(3 : ℝ)⁻¹ • ∑ i : Fin 3, jointC (localDelta (θ t) jointG t η_l 2 i ω + e t i ω) -
          (3 : ℝ)⁻¹ • ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)‖ ^ 2
        ∂jointMeasure ≤
      q_A ^ 2 * ∫ ω : JointOmega,
        ‖(3 : ℝ)⁻¹ • ∑ i : Fin 3, (localDelta (θ t) jointG t η_l 2 i ω + e t i ω)‖ ^ 2
        ∂jointMeasure
    rw [← integral_const_mul]
    exact integral_mono Integrable.of_finite Integrable.of_finite hpt
  have hsamp : IsUniformClientSampling jointMeasure jointFiltration
      jointG θ jointMsamp 2 2 2 η_l := by
    refine ⟨by decide, by decide, fun t ht ↦ ⟨fun ω ↦ ?_, ?_, fun S hS ↦ ?_, ?_⟩⟩
    · dsimp only [jointMsamp]; rw [dite_eq_left ht]; exact (ω (.samp ⟨t, ht⟩)).2
    · have hfn : jointMsamp t = fun ω ↦ (ω (.samp ⟨t, ht⟩)).1 := by
        ext ω i; simp [jointMsamp, ht]
      rw [hfn]
      have hle : jointIdxBound (.samp ⟨t, ht⟩) ≤ (t + 1) * 2 := by simp [jointIdxBound]
      have hmeas_eval : Measurable[jointFiltration ((t + 1) * 2)]
          (fun ω : JointOmega ↦ ω (.samp ⟨t, ht⟩)) :=
        measurable_iff_comap_le.mpr
          (le_iSup_of_le (.samp ⟨t, ht⟩) (le_iSup_of_le hle le_rfl))
      exact (measurable_of_finite (fun x : jointFiber (.samp ⟨t, ht⟩) ↦ x.1)).comp hmeas_eval
    · have hfn : jointMsamp t = fun ω ↦ (ω (.samp ⟨t, ht⟩)).1 := by
        ext ω i; simp [jointMsamp, ht]
      rw [hfn]
      let idx : JointIdx := .samp ⟨t, ht⟩
      let μ₀ := Measure.uniformOfFinset (Finset.univ : Finset (jointFiber idx))
      have _hp0 : IsProbabilityMeasure μ₀ := isProbabilityMeasure_uniformOfFinset_univ_j
      have hmp : MeasurePreserving (Function.eval idx) jointMeasure μ₀ := by
        have _hp_all : ∀ j : JointIdx,
            IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (jointFiber j))) :=
          fun _ ↦ isProbabilityMeasure_uniformOfFinset_univ_j
        exact measurePreserving_eval (fun j : JointIdx ↦
          Measure.uniformOfFinset (Finset.univ : Finset (jointFiber j))) idx
      let x₀ : jointFiber idx := (⟨S, hS⟩ : ↥JointSm)
      have hpre : (fun ω : JointOmega ↦ (ω idx).1) ⁻¹' {S} = (Function.eval idx) ⁻¹' {x₀} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.eval]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      rw [hpre, hmp.measure_preimage (MeasurableSet.singleton x₀).nullMeasurableSet]
      dsimp only [μ₀]
      rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x₀), Finset.card_univ]
      have hcard_eq : Fintype.card (jointFiber idx) = JointSm.card := by
        dsimp only [idx, jointFiber]; exact Fintype.card_coe JointSm
      rw [hcard_eq]
      simp [JointSm, Finset.card_powersetCard]
    · have hfn : jointMsamp t = fun ω ↦ (ω (.samp ⟨t, ht⟩)).1 := by
        ext ω i; simp [jointMsamp, ht]
      rw [hfn]
      let idx : JointIdx := .samp ⟨t, ht⟩
      have hdisj : Disjoint ({idx} : Set JointIdx)
          ((Finset.univ.erase idx : Finset JointIdx) : Set JointIdx) :=
        Set.disjoint_singleton_left.mpr (by simp)
      have hind := indep_iSup_of_disjoint (fun j ↦ (measurable_pi_apply j).comap_le)
        joint_rad_iIndep hdisj
      have hlhs : MeasurableSpace.comap (fun ω : JointOmega ↦ (ω idx).1) inferInstance ≤
          ⨆ j ∈ ({idx} : Set JointIdx),
            MeasurableSpace.comap (fun ω : JointOmega ↦ ω j) inferInstance := by
        have hmeas_eval : Measurable[⨆ j ∈ ({idx} : Set JointIdx),
            MeasurableSpace.comap (fun ω : JointOmega ↦ ω j) inferInstance]
            (fun ω : JointOmega ↦ ω idx) :=
          measurable_iff_comap_le.mpr
            (le_iSup_of_le idx (le_iSup_of_le (Set.mem_singleton idx) le_rfl))
        exact ((measurable_of_finite (fun x : jointFiber idx ↦ x.1)).comp hmeas_eval).comap_le
      have hpre_le : roundPreSamplingSigma jointFiltration jointG θ 2 η_l t ≤
          ⨆ j ∈ ((Finset.univ.erase idx : Finset JointIdx) : Set JointIdx),
            MeasurableSpace.comap (fun ω : JointOmega ↦ ω j) inferInstance := by
        rw [roundPreSamplingSigma_def]
        refine sup_le ?_ (iSup_le fun i ↦ iSup_le fun k ↦ ?_)
        · refine iSup₂_le fun j hj ↦ ?_
          have hne : j ≠ idx := fun h ↦ by
            rw [h] at hj
            simp [idx, jointIdxBound] at hj
          exact le_iSup_of_le j (le_iSup_of_le (Finset.mem_coe.mpr
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)) le_rfl)
        · have hk_lt : k.1 < 2 := k.2
          have hdep : ∀ ω₁ ω₂ : JointOmega,
              (∀ j ∈ Finset.univ.erase idx, ω₁ j = ω₂ j) →
              localGrad (θ t) jointG t η_l i k.1 ω₁ = localGrad (θ t) jointG t η_l i k.1 ω₂ := by
            intro ω₁ ω₂ hω
            have hbound :
                ∀ j : JointIdx, jointIdxBound j ≤ t * 2 + k.1 → j ∈ Finset.univ.erase idx := by
              intro j hj
              refine Finset.mem_erase.mpr ⟨fun hjeq ↦ ?_, Finset.mem_univ _⟩
              rw [hjeq] at hj
              simp [idx, jointIdxBound] at hj
              omega
            have hloc := hloc_dep t ht i k.1 hk_lt ω₁ ω₂ fun j hj ↦ hω j (hbound j hj)
            have hrad_mem : JointIdx.rad ⟨t, ht⟩ i ⟨k.1, hk_lt⟩ ∈ Finset.univ.erase idx :=
              Finset.mem_erase.mpr ⟨by simp [idx], Finset.mem_univ _⟩
            have hrad := hω (.rad ⟨t, ht⟩ i ⟨k.1, hk_lt⟩) hrad_mem
            simp only [localGrad_def, jointG, ht, hk_lt, ↓reduceDIte]
            exact congrArg₂ (fun u b ↦ jointGradF i u + EuclideanSpace.single 0 (jointRadSign b))
              hloc hrad
          have hsm := measurable_pi_coordSubset_j (Finset.univ.erase idx) hdep
          refine hsm.comap_le.trans (iSup₂_le fun j hj ↦ ?_)
          exact le_iSup_of_le j (le_iSup_of_le (Finset.mem_coe.mpr hj) le_rfl)
      exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hpre_le) hlhs
  have hbg : HasBoundedGradients jointG θ 2 2 η_l G :=
    ⟨by norm_num, fun t ht i k hk ω ↦ hgrad_b t ht i k hk ω⟩
  exact ⟨3, 2, 2, 2, 2, JointOmega, inferInstance, jointMeasure, _hp, jointFiltration,
    1, q_C, q_A, q, η, η_l, σ, σ_g, G, jointF, jointGradF, jointTheta0, jointC, jointG,
    jointMsamp, θStar, by decide, by decide, by decide, by decide, by decide, by decide,
    one_pos, one_pos, Real.sqrt_pos.mpr (by norm_num), hqC_pos, by norm_num, one_pos, hη_l_pos,
    by norm_num, le_rfl, hqA_le, hq1, hC_meas, hC, hsmooth, hvar, hdisc, hbg, hsamp,
    hstep1, hstep2, hstep3, hstep4, hstep5, hmin⟩

end JointFederatedWitness

end Papers.arxiv_2211_14292
