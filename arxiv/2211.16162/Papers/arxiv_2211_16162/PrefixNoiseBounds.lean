module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Scalable Hierarchical Over-the-Air Federated Learning", arXiv:2211.16162 (v3),
   https://arxiv.org/abs/2211.16162. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_16162.RoundBracket
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Intra-Cluster and Local Prefix Noise Bounds

Defines `intraStepGradDrift`, `intraPrefixNoise`, and `localPrefixNoise`, establishes
`w_sub_trajIntra_eq` and `w_sub_trajLocal_eq`, and proves `L²` regularity, pre-round
orthogonality, and factored variance bounds (`weighted_intraPrefixNoise_props`,
`weighted_localPrefixNoise_props`) under standard Lean axioms.

* `Papers.«arxiv-2211.16162».integral_indep_finset_mul`, `intraStepGradDrift`, `intraPrefixNoise`,
  `localPrefixNoise`, `w_sub_trajIntra_eq`, `w_sub_trajLocal_eq`,
  `weighted_intraPrefixNoise_props`, `weighted_localPrefixNoise_props`.
* Source (`MultiAirFed_FINAL.tex`, `arXiv:2211.16162v3`): Appendix A
  (`\label{diffnorm}`, `\label{RHS2}`, `\label{2RHS2}`, `\label{new_var}`). See
  `README.md#formalization-notes` for weight-noise covariance factorization and chronological
  drift-noise separation.
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory BigOperators
open scoped RealInnerProductSpace

universe u₁ u₂ u₃

/-- Expectation of a product of measurable functions depending on disjoint finite subsets of an
independent `MultiAirFedSlot` family factors into the product of expectations. -/
theorem integral_indep_finset_mul {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃}
    {Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : (s : MultiAirFedSlot Cluster Device) → Ω → MultiAirFedSlotCodomain d Cluster Device Ξ s}
    (hind : iIndepFun Z P) (hMeas : ∀ s, Measurable (Z s))
    {S₁ S₂ : Finset (MultiAirFedSlot Cluster Device)} (hDisj : Disjoint S₁ S₂)
    {f : (∀ q : S₁, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) → ℝ}
    {g : (∀ q : S₂, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    ∫ ω, f (fun q ↦ Z q.1 ω) * g (fun q ↦ Z q.1 ω) ∂P =
      (∫ ω, f (fun q ↦ Z q.1 ω) ∂P) * (∫ ω, g (fun q ↦ Z q.1 ω) ∂P) := by
  let X₁ : Ω → ∀ q : S₁, MultiAirFedSlotCodomain d Cluster Device Ξ q.1 := fun ω q ↦ Z q.1 ω
  let X₂ : Ω → ∀ q : S₂, MultiAirFedSlotCodomain d Cluster Device Ξ q.1 := fun ω q ↦ Z q.1 ω
  have hX₁ : Measurable X₁ := Measurable.of_eval fun q ↦ hMeas q.1
  have hX₂ : Measurable X₂ := Measurable.of_eval fun q ↦ hMeas q.1
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable).mp
    (hind.indepFun_finset S₁ S₂ hDisj hMeas)
  have hF : AEStronglyMeasurable
      (fun p : (∀ q : S₁, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) ×
        (∀ q : S₂, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) ↦ f p.1 * g p.2)
      (Measure.map (fun ω ↦ (X₁ ω, X₂ ω)) P) :=
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aestronglyMeasurable
  rw [show (fun ω ↦ f (fun q ↦ Z q.1 ω) * g (fun q ↦ Z q.1 ω)) =
      fun ω ↦ (fun p : (∀ q : S₁, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) ×
        (∀ q : S₂, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) ↦ f p.1 * g p.2)
        (X₁ ω, X₂ ω) from rfl,
    ← integral_map (hX₁.prodMk hX₂).aemeasurable hF, hprod, integral_prod_mul,
    integral_map hX₁.aemeasurable hf.aestronglyMeasurable,
    integral_map hX₂.aemeasurable hg.aestronglyMeasurable]

private theorem adaptedBefore_measurable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂}
    {Ξ : Type u₃} {Ω α : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace α]
    {Z : (s : MultiAirFedSlot Cluster Device) → Ω → MultiAirFedSlotCodomain d Cluster Device Ξ s}
    (hMeas : ∀ s, Measurable (Z s)) {τ γ T : ℕ} {allow : Bool} {f : Ω → α}
    (hf : AdaptedBefore Z τ γ T allow f) : Measurable f := by
  rcases notMem_of_adaptedBefore (isActiveSetSlot_errUInter (Cluster := Cluster)
      (Device := Device) T) (by
        simp only [slotTime_errUInter]
        exact (((Nat.le_mul_of_pos_right T (Nat.succ_pos _)).trans (Nat.le_add_right _ _)).trans
          (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) hf with ⟨_, _, g, hg, hfg⟩
  exact (funext hfg) ▸ hg.comp (Measurable.of_eval fun q ↦ hMeas q.1)

private theorem adaptedBefore_finset_slots {d : ℕ} {Cluster : Type u₁} {Device : Type u₂}
    {Ξ : Type u₃} {Ω : Type*} [MeasurableSpace Ξ]
    {Z : (s : MultiAirFedSlot Cluster Device) → Ω → MultiAirFedSlotCodomain d Cluster Device Ξ s}
    (τ γ T : ℕ) (S : Finset (MultiAirFedSlot Cluster Device))
    (hSAct : ∀ s ∈ S, isActiveSetSlot s = true) :
    AdaptedBefore Z τ γ T true (fun ω (q : S) ↦ Z q.1 ω) := by
  classical induction S using Finset.induction_on with
  | empty =>
    rw [show (fun ω (q : (∅ : Finset (MultiAirFedSlot Cluster Device))) ↦ Z q.1 ω) =
        fun _ q ↦ (Finset.notMem_empty q.1 q.2).elim from
      funext fun _ ↦ funext fun q ↦ (Finset.notMem_empty q.1 q.2).elim]
    exact adaptedBefore_const Z τ γ T true _
  | @insert a S _ ih =>
    let ext : (∀ q : S, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) →
        MultiAirFedSlotCodomain d Cluster Device Ξ a →
        ∀ q : (insert a S : Finset (MultiAirFedSlot Cluster Device)),
          MultiAirFedSlotCodomain d Cluster Device Ξ q.1 :=
      fun p v q ↦ if hq : q.1 = a then cast (congrArg _ hq.symm) v else
        p ⟨q.1, Finset.mem_of_mem_insert_of_ne q.2 hq⟩
    have hExtMeas : Measurable (Function.uncurry ext) := by
      refine Measurable.of_eval fun ⟨s, hs⟩ ↦ ?_
      by_cases hq : s = a
      · subst hq; simpa [Function.uncurry, ext] using measurable_snd
      · rw [show (fun c ↦ Function.uncurry ext c ⟨s, hs⟩) =
            fun c ↦ c.1 ⟨s, Finset.mem_of_mem_insert_of_ne hs hq⟩ from
          funext fun c ↦ by simp [Function.uncurry, ext, hq]]
        exact (measurable_pi_apply (⟨s, Finset.mem_of_mem_insert_of_ne hs hq⟩ : S)).comp
          measurable_fst
    rw [show (fun ω (q : (insert a S : Finset (MultiAirFedSlot Cluster Device))) ↦ Z q.1 ω) =
        fun ω ↦ ext (fun q ↦ Z q.1 ω) (Z a ω) from funext fun ω ↦ funext fun ⟨s, hs⟩ ↦ by
      dsimp only [ext]; split_ifs with hq <;> [subst hq; skip] <;> rfl]
    exact adaptedBefore_comp₂ hExtMeas (ih fun s hs ↦ hSAct s (Finset.mem_insert_of_mem hs))
      (adaptedBefore_active_slot Z τ γ T (hSAct a (Finset.mem_insert_self a S)))

private theorem adaptedBefore_active_wgt {d : ℕ} {Cluster : Type u₁} {Device : Type u₂}
    {Ξ : Type u₃} {Ω : Type*} [MeasurableSpace Ξ]
    {Z : (s : MultiAirFedSlot Cluster Device) → Ω → MultiAirFedSlotCodomain d Cluster Device Ξ s}
    (τ γ T : ℕ) {wgt : Ω → ℝ} {S₀ : Finset (MultiAirFedSlot Cluster Device)}
    (hS₀Act : ∀ s ∈ S₀, isActiveSetSlot s = true)
    {f₀ : (∀ q : S₀, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) → ℝ}
    (hf₀Meas : Measurable f₀) (hwgtEq : ∀ ω, wgt ω = f₀ (fun q ↦ Z q.1 ω)) :
    AdaptedBefore Z τ γ T true (fun ω ↦ Real.sqrt (wgt ω)) :=
  (show wgt = fun ω ↦ f₀ (fun q ↦ Z q.1 ω) from funext hwgtEq) ▸
    adaptedBefore_comp (Real.continuous_sqrt.measurable.comp hf₀Meas)
      (adaptedBefore_finset_slots τ γ T S₀ hS₀Act)

section StochasticBridges
variable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
  (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
  (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
  (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
  (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (wInit : EuclideanSpace ℝ (Fin d))

/-- Intra-cluster average of true gradients at step `j` of round `r`. -/
noncomputable def intraStepGradDrift (r j : ℕ) (x : Cluster) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  intraClusterGradAvg (AIntra r j x ω) (fun y' ↦ gradF (trajIntra C μ τ γ gLoc AIntra AInter
    ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x y' ω))

theorem intraStepGradDrift_def :
    intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit = fun r j x ω ↦ intraClusterGradAvg (AIntra r j x ω) (fun y' ↦ gradF
        (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
          wInit r j x y' ω)) := by rfl

@[simp]
theorem intraStepGradDrift_apply (r j : ℕ) (x : Cluster) (ω : Ω) :
    intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r j x ω = intraClusterGradAvg (AIntra r j x ω) (fun y' ↦ gradF (trajIntra C
        μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x y'
        ω)) := by rfl

/-- Cumulative intra-cluster centered noise over the first `i` steps of round `r`. -/
noncomputable def intraPrefixNoise (r i : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  μ • ∑ j ∈ Finset.range i, (intraClusterGradAvg (AIntra r j x ω)
    (fun y' ↦ slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit (.xiIntra r j x y') ω) +
    ((AIntra r j x ω).card : ℝ)⁻¹ • slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter wInit (.errUIntra r j x) ω +
    ((AIntra r j x ω).card : ℝ)⁻¹ • slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter wInit (.errDIntra r j x y) ω)

theorem intraPrefixNoise_def :
    intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit = fun r i x y ω ↦ μ • ∑ j ∈ Finset.range i,
      (intraClusterGradAvg (AIntra r j x ω) (fun y' ↦ slotNoiseVal C μ τ γ gradF gLoc AIntra
        AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit (.xiIntra r j x y') ω) +
      ((AIntra r j x ω).card : ℝ)⁻¹ • slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra
        ξLocal εuIntra εdIntra εuInter εdInter wInit (.errUIntra r j x) ω +
      ((AIntra r j x ω).card : ℝ)⁻¹ • slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra
        ξLocal εuIntra εdIntra εuInter εdInter wInit (.errDIntra r j x y) ω) := by rfl

@[simp]
theorem intraPrefixNoise_apply (r i : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r i x y ω = μ • ∑ j ∈ Finset.range i, (intraClusterGradAvg (AIntra r j x ω)
      (fun y' ↦ slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter wInit (.xiIntra r j x y') ω) +
      ((AIntra r j x ω).card : ℝ)⁻¹ • slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra
        ξLocal εuIntra εdIntra εuInter εdInter wInit (.errUIntra r j x) ω +
      ((AIntra r j x ω).card : ℝ)⁻¹ • slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra
        ξLocal εuIntra εdIntra εuInter εdInter wInit (.errDIntra r j x y) ω) := by rfl

/-- Cumulative intra-cluster plus `k` local SGD steps of centered noise during round `r`. -/
noncomputable def localPrefixNoise (r k : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
    wInit r τ x y ω + μ • ∑ m ∈ Finset.range k, slotNoiseVal C μ τ γ gradF gLoc AIntra AInter
    ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit (.xiLocal r m x y) ω

theorem localPrefixNoise_def :
    localPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit = fun r k x y ω ↦
      intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r τ x y ω + μ • ∑ m ∈ Finset.range k, slotNoiseVal C μ τ γ gradF gLoc
        AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit (.xiLocal r m x y) ω :=
  by rfl

@[simp]
theorem localPrefixNoise_apply (r k : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    localPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r k x y ω =
      intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r τ x y ω + μ • ∑ m ∈ Finset.range k, slotNoiseVal C μ τ γ gradF gLoc
        AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit (.xiLocal r m x y) ω :=
  by rfl

/-- Exact drift-plus-noise decomposition of `w r x y ω - trajIntra ... r i x y ω`. -/
theorem w_sub_trajIntra_eq (r i : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r x y ω - trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit r i x y ω =
      μ • ∑ j ∈ Finset.range i, intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra
        ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω +
      intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r i x y ω := by
  rw [trajIntra_eq_sub_sum, sub_sub_cancel, intraPrefixNoise_apply, ← smul_add,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [intraStepGradDrift_apply, slotNoiseVal_xiIntra, slotNoiseVal_errUIntra,
    slotNoiseVal_errDIntra, intraClusterGradAvg_apply]
  conv_rhs =>
    rw [← add_assoc (_ • ∑ y' ∈ _, gradF _), ← add_assoc (_ • ∑ y' ∈ _, gradF _), ← smul_add,
      ← Finset.sum_add_distrib]
  simp only [add_sub_cancel]

/-- Exact drift-plus-noise decomposition of `w r x y ω - trajLocal ... r k x y ω`. -/
theorem w_sub_trajLocal_eq (r k : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r x y ω - trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit r k x y ω =
      μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra
        ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω +
      μ • ∑ m ∈ Finset.range k, gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit r m x y ω) +
      localPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r k x y ω := by
  have hLocDiff : trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r τ x y ω - trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit r k x y ω =
      μ • ∑ m ∈ Finset.range k, gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit r m x y ω) +
      μ • ∑ m ∈ Finset.range k, slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit (.xiLocal r m x y) ω := by
    rw [trajLocal_eq_sub_sum, sub_sub_cancel, ← smul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [slotNoiseVal_xiLocal, add_sub_cancel]
  rw [← sub_add_sub_cancel _ (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit r τ x y ω), w_sub_trajIntra_eq, hLocDiff,
    localPrefixNoise_apply]
  abel

section WithHypotheses
variable [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L σ B vuo vdo vu vd : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {μΞ : Cluster → Device → Measure Ξ}
  (hLip : TauCeti.HasLipschitzGrad L F gradF)
  (hgMeas : ∀ x y, Measurable (Function.uncurry (gLoc x y)))
  (hind : iIndepFun (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter) P)
  (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter s))
  (hB : 0 < B) (hVuo : 0 ≤ vuo) (hVdo : 0 ≤ vdo) (hVu : 0 ≤ vu) (hVd : 0 ≤ vd)
  (hξIntra : ∀ r i x y, P.map (ξIntra r i x y) = μΞ x y)
  (hξLocal : ∀ r k x y, P.map (ξLocal r k x y) = μΞ x y)
  (hgLp : ∀ x y w, MemLp (gLoc x y w) 2 (μΞ x y))
  (hgMean : ∀ x y w, ∫ z, gLoc x y w z ∂(μΞ x y) = gradF w)
  (hgVar : ∀ x y w, ∫ z, ‖gLoc x y w z - gradF w‖ ^ 2 ∂(μΞ x y) ≤ σ ^ 2 / B)
  (hErrUIntra : ∀ r i x, MemLp (εuIntra r i x) 2 P ∧ ∫ ω, εuIntra r i x ω ∂P = 0 ∧
    ∫ ω, ‖εuIntra r i x ω‖ ^ 2 ∂P ≤ vuo)
  (hErrDIntra : ∀ r i x y, MemLp (εdIntra r i x y) 2 P ∧ ∫ ω, εdIntra r i x y ω ∂P = 0 ∧
    ∫ ω, ‖εdIntra r i x y ω‖ ^ 2 ∂P ≤ vdo)
  (hErrUInter : ∀ r, MemLp (εuInter r) 2 P ∧ ∫ ω, εuInter r ω ∂P = 0 ∧
    ∫ ω, ‖εuInter r ω‖ ^ 2 ∂P ≤ vu)
  (hErrDInter : ∀ r x y, MemLp (εdInter r x y) 2 P ∧ ∫ ω, εdInter r x y ω ∂P = 0 ∧
    ∫ ω, ‖εdInter r x y ω‖ ^ 2 ∂P ≤ vd)

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
private theorem trajectory_regularity_device [Finite Device] (r : ℕ) :
    (∀ i ≤ τ, ∀ x y, AdaptedBefore (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter
      ξIntra ξLocal εuIntra εdIntra εuInter εdInter) τ γ (r * (2 * τ + γ + 3) + 2 * i) false
      (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r i x y) ∧
      MemLp (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit r i x y) 2 P) ∧
    (∀ k ≤ γ, ∀ x y, AdaptedBefore (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter
      ξIntra ξLocal εuIntra εdIntra εuInter εdInter) τ γ (r * (2 * τ + γ + 3) + 2 * τ + k) false
      (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r k x y) ∧
      MemLp (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit r k x y) 2 P) := by
  classical let _instD := Fintype.ofFinite Device
  let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter
  let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit
  let wIntra := trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit
  let wLoc := trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
    wInit
  let wPre := trajPreRef C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
    wInit
  let iv := slotIterVec C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
    wInit
  let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit
  let R (T : ℕ) (u : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
    AdaptedBefore Z τ γ T false u ∧ MemLp u 2 P
  have hMono : ∀ {T₁ T₂ u}, T₁ ≤ T₂ → R T₁ u → R T₂ u := fun hT hu ↦ ⟨hu.1.mono hT id, hu.2⟩
  have hAdd : ∀ {T u v}, R T u → R T v → R T (fun ω ↦ u ω + v ω) := fun hu hv ↦
    ⟨adaptedBefore_comp₂ continuous_add.measurable hu.1 hv.1, hu.2.add hv.2⟩
  have hSubSmul : ∀ {T u v}, R T u → R T v → R T (fun ω ↦ u ω - μ • v ω) := fun hu hv ↦
    ⟨adaptedBefore_comp₂ continuous_sub.measurable hu.1 (adaptedBefore_comp
      (continuous_const_smul μ).measurable hv.1), hu.2.sub (hv.2.const_smul μ)⟩
  have hBddSmul : ∀ {T} {c : Ω → ℝ} {u}, AdaptedBefore Z τ γ T false c → (∀ ω, |c ω| ≤ 1) →
      R T u → R T (fun ω ↦ c ω • u ω) := fun hcAd hcB hu ↦
    ⟨adaptedBefore_comp₂ continuous_smul.measurable hcAd hu.1,
      memLp_bdd_smul' (adaptedBefore_measurable hMeas hcAd) hcB hu.2⟩
  have hInvB : ∀ n : ℕ, |((n : ℝ)⁻¹)| ≤ 1 := fun n ↦ by
    rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact inv_nat_le_one n
  have hGLoc : ∀ {T} (s : MultiAirFedSlot Cluster Device) x y ξf, isActiveSetSlot s = false →
      slotTime τ γ s < T → AdaptedBefore Z τ γ T false ξf → R (slotTime τ γ s) (iv s) →
      (∀ ω, nv s ω = gLoc x y (iv s ω) (ξf ω) - gradF (iv s ω)) →
      R T (fun ω ↦ gLoc x y (iv s ω) (ξf ω)) := by
    intro T s x y ξf hs hTs hξAd hu hnv
    have hNLp : MemLp (nv s) 2 P := by
      simpa using (weighted_slot_noise_sum_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd
        hξIntra hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter {s}
        (by simp [hs]) (by simpa using hu.1) (fun _ _ ↦ (1 : ℝ))
        (by simp [adaptedBefore_const]) (M := 1) (fun _ _ _ ↦ by norm_num)).1
    exact ⟨adaptedBefore_comp₂ (hgMeas x y) (hu.1.mono hTs.le id) hξAd,
      (funext fun ω ↦ by rw [hnv ω, add_sub_cancel] :
        (fun ω ↦ gLoc x y (iv s ω) (ξf ω)) = fun ω ↦ gradF (iv s ω) + nv s ω) ▸
      (memLp_grad_comp hLip hu.2).add hNLp⟩
  have hStep : ∀ s, (∀ x y, R (s * (2 * τ + γ + 3)) (w s x y)) →
      (∀ i ≤ τ, ∀ x y, R (s * (2 * τ + γ + 3) + 2 * i) (wIntra s i x y)) ∧
      (∀ k ≤ γ, ∀ x y, R (s * (2 * τ + γ + 3) + 2 * τ + k) (wLoc s k x y)) ∧
      (∀ x y, R ((s + 1) * (2 * τ + γ + 3)) (w (s + 1) x y)) := by
    intro s hwS
    have hIntra : ∀ i ≤ τ, ∀ x y, R (s * (2 * τ + γ + 3) + 2 * i) (wIntra s i x y) := by
      intro i hi; induction i with
      | zero =>
        intro x y; rw [show wIntra s 0 x y = w s x y from by
          ext ω; simp [wIntra, trajIntra_zero, w]]; exact hwS x y
      | succ i ih =>
        have ih' := ih (Nat.le_of_succ_le hi); intro x y
        let T := s * (2 * τ + γ + 3) + 2 * (i + 1)
        have hASlot : AdaptedBefore Z τ γ T false (AIntra s i x) :=
          adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false
            (s := .aIntra s i x) (by simp only [slotTime_aIntra, T]; omega))
        have hG := fun y' ↦ hBddSmul (adaptedBefore_comp (measurable_finsetInd y') hASlot)
          (fun ω ↦ abs_finsetInd_le_one y' _) (hGLoc (T := T) (.xiIntra s i x y') x y'
            (ξIntra s i x y') rfl (by simp only [slotTime_xiIntra, T]; omega)
            (adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false
              (s := .xiIntra s i x y') (by simp only [slotTime_xiIntra, T]; omega)))
            (by dsimp only [iv]; rw [slotIterVec_xiIntra]
                exact hMono (by simp only [slotTime_xiIntra]; omega) (ih' x y')) (fun _ ↦ rfl))
        rw [show wIntra s (i + 1) x y = fun ω ↦ wIntra s i x y ω - μ •
            (((AIntra s i x ω).card : ℝ)⁻¹ •
              ((∑ y' : Device, finsetInd y' (AIntra s i x ω) • gLoc x y' (wIntra s i x y' ω)
                (ξIntra s i x y' ω)) + εuIntra s i x ω + εdIntra s i x y ω)) from by
          ext ω; simp only [wIntra, trajIntra_succ, intraClusterGradAvg_apply]
          conv_lhs => rw [sum_mem_eq_univ_finsetInd, ← smul_add, ← smul_add]]
        exact hSubSmul (hMono (by omega) (ih' x y)) (hBddSmul (adaptedBefore_inv_card_aIntra τ γ
          AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter (T := T)
          (by dsimp only [T]; omega) x)
          (fun ω ↦ hInvB _) (hAdd (hAdd ⟨adaptedBefore_finset_sum Finset.univ fun y' _ ↦
            (hG y').1, memLp_finset_sum_fun' Finset.univ fun y' _ ↦ (hG y').2⟩
            ⟨adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false
              (s := .errUIntra s i x) (by simp only [slotTime_errUIntra]; omega)),
              (hErrUIntra s i x).1⟩)
            ⟨adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false
              (s := .errDIntra s i x y) (by simp only [slotTime_errDIntra]; omega)),
              (hErrDIntra s i x y).1⟩))
    have hLoc : ∀ k ≤ γ, ∀ x y, R (s * (2 * τ + γ + 3) + 2 * τ + k) (wLoc s k x y) := by
      intro k hk; induction k with
      | zero =>
        intro x y; rw [show wLoc s 0 x y = wIntra s τ x y from by
          ext ω; simp [wLoc, trajLocal_zero, wIntra]]; exact hIntra τ le_rfl x y
      | succ k ih =>
        have ih' := ih (Nat.le_of_succ_le hk); intro x y
        let T := s * (2 * τ + γ + 3) + 2 * τ + (k + 1)
        have hG := hGLoc (T := T) (.xiLocal s k x y) x y (ξLocal s k x y) rfl
          (by simp only [slotTime_xiLocal, T]; omega)
          (adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false
            (s := .xiLocal s k x y) (by simp only [slotTime_xiLocal, T]; omega)))
          (by dsimp only [iv, wLoc]; rw [slotIterVec_xiLocal, slotTime_xiLocal]; exact ih' x y)
          (fun _ ↦ rfl)
        rw [show wLoc s (k + 1) x y = fun ω ↦ wLoc s k x y ω - μ • gLoc x y (wLoc s k x y ω)
            (ξLocal s k x y ω) from by ext ω; simp [wLoc, trajLocal_succ]]
        exact hSubSmul (hMono (by omega) (ih' x y)) hG
    let Tpre := s * (2 * τ + γ + 3) + 2 * τ + γ + 2
    have hAInter : AdaptedBefore Z τ γ Tpre false (fun ω x ↦ AInter s x ω) :=
      adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false (s := .aInter s)
        (by simp only [slotTime_aInter, Tpre]; omega))
    have hInvN := adaptedBefore_inv_card_aInter C τ γ AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter (r := s) (T := Tpre) (by dsimp only [Tpre]; omega)
    have hTerm : ∀ x ∈ C, ∀ y : Device, R Tpre _ := fun x _ y ↦ hBddSmul
      (adaptedBefore_comp ((measurable_finsetInd y).comp
        (measurable_pi_apply x : Measurable fun A : Cluster → Finset Device ↦ A x)) hAInter)
      (fun ω ↦ abs_finsetInd_le_one y _) (hMono (by omega) (hLoc γ le_rfl x y))
    have hPreReg : R Tpre (wPre s) := by
      rw [show wPre s = fun ω ↦ (totalActiveDevices C (fun x ↦ AInter s x ω) : ℝ)⁻¹ •
          ((∑ x ∈ C, ∑ y : Device, finsetInd y (AInter s x ω) • wLoc s γ x y ω) +
            εuInter s ω) from funext fun ω ↦ by
        simp only [wPre, trajPreRef_apply, wLoc, coreModelAvg_eq_all_active_avg, smul_add]
        congr 2; exact Finset.sum_congr rfl fun x _ ↦ sum_mem_eq_univ_finsetInd _ _]
      exact hBddSmul hInvN (fun ω ↦ hInvB _) (hAdd
        ⟨adaptedBefore_finset_sum C fun x hx ↦ adaptedBefore_finset_sum Finset.univ fun y _ ↦
          (hTerm x hx y).1, memLp_finset_sum_fun' C fun x hx ↦
          memLp_finset_sum_fun' Finset.univ fun y _ ↦ (hTerm x hx y).2⟩
        ⟨adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false
          (s := .errUInter s) (by simp only [slotTime_errUInter, Tpre]; omega)),
          (hErrUInter s).1⟩)
    refine ⟨hIntra, hLoc, fun x y ↦ ?_⟩
    let Tnext := (s + 1) * (2 * τ + γ + 3)
    have hTpreLe : Tpre ≤ Tnext := by dsimp only [Tpre, Tnext]; rw [add_mul, one_mul]; omega
    rw [show w (s + 1) x y = fun ω ↦ wPre s ω + (totalActiveDevices C (fun x' ↦ AInter s x' ω) :
        ℝ)⁻¹ • εdInter s x y ω from funext fun ω ↦ stochasticMultiAirFed_succ_eq_trajPreRef_add C
      μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit s x y ω]
    have hErrDAd : AdaptedBefore Z τ γ Tnext false (εdInter s x y) :=
      adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false (τ := τ) (γ := γ)
        (T := Tnext) (s := .errDInter s x y)
        (by simp only [slotTime_errDInter, Tnext]; rw [add_mul, one_mul]; omega))
    exact hAdd (hMono hTpreLe hPreReg) (hBddSmul (hInvN.mono hTpreLe id) (fun ω ↦ hInvB _)
      ⟨hErrDAd, (hErrDInter s x y).1⟩)
  have hwAll : ∀ s x y, R (s * (2 * τ + γ + 3)) (w s x y) := fun s ↦ by
    induction s with
    | zero =>
      intro x y; rw [show w 0 x y = fun _ ↦ wInit from by
        ext ω; simp [w, stochasticMultiAirFed_apply, noisyMultiAirFed_zero], Nat.zero_mul]
      exact ⟨adaptedBefore_const Z τ γ 0 false wInit, memLp_const wInit⟩
    | succ s ih => exact (hStep s ih).2.2
  have hNow := hStep r (hwAll r)
  exact ⟨hNow.1, hNow.2.1⟩

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
/-- Square-integrability, pre-round orthogonality, and factored second-moment bound for
`Real.sqrt (wgt ω) • intraPrefixNoise ... r i x y ω`. -/
theorem weighted_intraPrefixNoise_props [Finite Device] (r i : ℕ) (hi : i ≤ τ)
    (x : Cluster) (y : Device) {eInvAo eInvSqAo : ℝ}
    (hAIntraNE : ∀ j < i, ∀ ω, (AIntra r j x ω).Nonempty)
    (heInvAo : ∀ j < i, ∫ ω, ((AIntra r j x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvSqAo : ∀ j < i, ∫ ω, (((AIntra r j x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    {wgt : Ω → ℝ} (hwgt01 : ∀ ω, 0 ≤ wgt ω ∧ wgt ω ≤ 1)
    {S₀ : Finset (MultiAirFedSlot Cluster Device)}
    (hS₀Act : ∀ s ∈ S₀, isActiveSetSlot s = true)
    (hS₀Disj : ∀ j < i, .aIntra r j x ∉ S₀)
    {f₀ : (∀ q : S₀, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) → ℝ}
    (hf₀Meas : Measurable f₀)
    (hwgtEq : ∀ ω, wgt ω = f₀ (fun q ↦ multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter q.1 ω)) :
    let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter
    let sqw := fun ω ↦ Real.sqrt (wgt ω)
    let c := fun ω ↦ sqw ω • intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter wInit r i x y ω
    MemLp c 2 P ∧
      (∀ {ψ : Ω → EuclideanSpace ℝ (Fin d)}, MemLp ψ 2 P →
        AdaptedBefore Z τ γ (r * (2 * τ + γ + 3)) true ψ → ∫ ω, ⟪ψ ω, c ω⟫ ∂P = 0) ∧
      ∫ ω, ‖c ω‖ ^ 2 ∂P ≤ (∫ ω, wgt ω ∂P) *
        (μ ^ 2 * (i : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo))) := by
  let _instD := Fintype.ofFinite Device
  let _instDec : DecidableEq (MultiAirFedSlot Cluster Device) := Classical.decEq _
  intro Z sqw c
  let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit
  let I₁ : Finset (MultiAirFedSlot Cluster Device) :=
    (Finset.range i ×ˢ Finset.univ).image fun p : ℕ × Device ↦ .xiIntra r p.1 x p.2
  let I₂ : Finset (MultiAirFedSlot Cluster Device) :=
    (Finset.range i).image fun j ↦ .errUIntra r j x
  let I₃ : Finset (MultiAirFedSlot Cluster Device) :=
    (Finset.range i).image fun j ↦ .errDIntra r j x y
  let I : Finset (MultiAirFedSlot Cluster Device) := I₁ ∪ I₂ ∪ I₃
  let coeff : MultiAirFedSlot Cluster Device → Ω → ℝ
    | .xiIntra _ j _ y' => fun ω ↦
        sqw ω * μ * finsetInd y' (AIntra r j x ω) * ((AIntra r j x ω).card : ℝ)⁻¹
    | .errUIntra _ j _ => fun ω ↦ sqw ω * μ * ((AIntra r j x ω).card : ℝ)⁻¹
    | .errDIntra _ j _ _ => fun ω ↦ sqw ω * μ * ((AIntra r j x ω).card : ℝ)⁻¹
    | _ => fun _ ↦ 0
  have hDisj₁₂ : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩; cases h
  have hDisj₁₂₃ : Disjoint (I₁ ∪ I₂) I₃ := Finset.disjoint_left.mpr fun _ h₁₂ h₃ ↦ by
    rcases Finset.mem_image.mp h₃ with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h₁₂ with h | h <;>
      · rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h'
  have hSumI : ∀ {M : Type} [AddCommMonoid M] (F : MultiAirFedSlot Cluster Device → M),
      ∑ s ∈ I, F s = ∑ j ∈ Finset.range i,
        ((∑ y' : Device, F (.xiIntra r j x y')) + F (.errUIntra r j x) +
          F (.errDIntra r j x y)) := fun F ↦ by
    rw [Finset.sum_union hDisj₁₂₃, Finset.sum_union hDisj₁₂,
      Finset.sum_image (by rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl), Finset.sum_product,
      Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl),
      Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hReg := (trajectory_regularity_device C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r).1
  have hSlotProps : ∀ s ∈ I, isActiveSetSlot s = false ∧ r * (2 * τ + γ + 3) ≤ slotTime τ γ s ∧
      AdaptedBefore Z τ γ (slotTime τ γ s) false (slotIterVec C μ τ γ gLoc AIntra AInter ξIntra
        ξLocal εuIntra εdIntra εuInter εdInter wInit s) ∧
      AdaptedBefore Z τ γ (slotTime τ γ s) true (coeff s) ∧ (∀ ω, |coeff s ω| ≤ |μ|) := by
    intro s hs
    have hMul : ∀ {T} {a b : Ω → ℝ}, AdaptedBefore Z τ γ T true a →
        AdaptedBefore Z τ γ T true b → AdaptedBefore Z τ γ T true (fun ω ↦ a ω * b ω) :=
      fun ha hb ↦ adaptedBefore_comp₂ continuous_mul.measurable ha hb
    have hSqwAd : ∀ T, AdaptedBefore Z τ γ T true sqw := fun T ↦
      adaptedBefore_active_wgt τ γ T hS₀Act hf₀Meas hwgtEq
    have hAAd : ∀ j T, AdaptedBefore Z τ γ T true (AIntra r j x) := fun j T ↦
      adaptedBefore_comp measurable_down
        (adaptedBefore_active_slot Z τ γ T (isActiveSetSlot_aIntra r j x))
    have hSqwBdd : ∀ ω, |sqw ω| ≤ 1 := fun ω ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr (hwgt01 ω).2
    have hInvB : ∀ j ω, |((AIntra r j x ω).card : ℝ)⁻¹| ≤ 1 := fun j ω ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact inv_nat_le_one _
    have hBdd₂ : ∀ j ω, |sqw ω * μ * ((AIntra r j x ω).card : ℝ)⁻¹| ≤ |μ| := fun j ω ↦ by
      simp only [abs_mul]
      calc |sqw ω| * |μ| * |((AIntra r j x ω).card : ℝ)⁻¹| ≤ 1 * |μ| * 1 := by
            gcongr; exacts [hSqwBdd ω, hInvB j ω]
        _ = |μ| := by ring
    rcases Finset.mem_union.mp hs with hs₁₂ | hs₃
    · rcases Finset.mem_union.mp hs₁₂ with hs₁ | hs₂
      · rcases Finset.mem_image.mp hs₁ with ⟨p, hp, rfl⟩
        have hp' := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        let Ts := slotTime τ γ (.xiIntra r p.1 x p.2)
        refine ⟨isActiveSetSlot_xiIntra _ _ _ _, by simp only [slotTime_xiIntra]; omega,
          by rw [slotIterVec_xiIntra]
             exact adaptedBefore_mono (by simp only [slotTime_xiIntra]; omega) id
               (hReg p.1 (le_trans hp'.le hi) x p.2).1,
          hMul (hMul (hMul (hSqwAd Ts) (adaptedBefore_const Z τ γ Ts true μ))
            (adaptedBefore_comp (measurable_finsetInd p.2) (hAAd p.1 Ts)))
            (adaptedBefore_comp measurable_card.inv (hAAd p.1 Ts)), fun ω ↦ ?_⟩
        dsimp only [coeff]; simp only [abs_mul]
        calc |sqw ω| * |μ| * |finsetInd p.2 (AIntra r p.1 x ω)| *
              |((AIntra r p.1 x ω).card : ℝ)⁻¹| ≤ 1 * |μ| * 1 * 1 := by
              gcongr; exacts [hSqwBdd ω, abs_finsetInd_le_one p.2 _, hInvB p.1 ω]
          _ = |μ| := by ring
      · rcases Finset.mem_image.mp hs₂ with ⟨j, _, rfl⟩
        let Ts := slotTime (Device := Device) τ γ (.errUIntra r j x)
        exact ⟨isActiveSetSlot_errUIntra _ _ _, by simp only [slotTime_errUIntra]; omega,
          adaptedBefore_const Z τ γ _ false 0, hMul (hMul (hSqwAd Ts)
            (adaptedBefore_const Z τ γ Ts true μ)) (adaptedBefore_comp measurable_card.inv
            (hAAd j Ts)), hBdd₂ j⟩
    · rcases Finset.mem_image.mp hs₃ with ⟨j, _, rfl⟩
      let Ts := slotTime τ γ (.errDIntra r j x y)
      exact ⟨isActiveSetSlot_errDIntra _ _ _ _, by simp only [slotTime_errDIntra]; omega,
        adaptedBefore_const Z τ γ _ false 0, hMul (hMul (hSqwAd Ts)
          (adaptedBefore_const Z τ γ Ts true μ)) (adaptedBefore_comp measurable_card.inv
          (hAAd j Ts)), hBdd₂ j⟩
  have hcEq : c = fun ω ↦ ∑ s ∈ I, coeff s ω • nv s ω := funext fun ω ↦ by
    rw [hSumI]; dsimp only [c, coeff, nv]
    rw [intraPrefixNoise_apply, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_add, smul_add, intraClusterGradAvg_apply, sum_mem_eq_univ_finsetInd,
      smul_smul, Finset.smul_sum]; simp_rw [smul_smul]
    congr 1; congr 1; refine Finset.sum_congr rfl fun y' _ ↦ ?_; congr 1; ring
  have hW := weighted_slot_noise_sum_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter I
    (fun s hs ↦ (hSlotProps s hs).1) (fun s hs ↦ (hSlotProps s hs).2.2.1) coeff
    (fun s hs ↦ (hSlotProps s hs).2.2.2.1) (fun s hs ↦ (hSlotProps s hs).2.2.2.2)
  refine ⟨hcEq ▸ hW.1, fun hψLp hψAd ↦ hcEq ▸ hW.2.2 hψLp fun s hs ↦
      notMem_of_adaptedBefore (hSlotProps s hs).1 (hSlotProps s hs).2.1 hψAd, ?_⟩
  have hSumVar : ∑ s ∈ I, slotVarBound σ B vuo vdo vu vd s * ∫ ω, (coeff s ω) ^ 2 ∂P =
      ∑ j ∈ Finset.range i, ((σ ^ 2 / B) * ∑ y' : Device,
          ∫ ω, (coeff (.xiIntra r j x y') ω) ^ 2 ∂P +
        vuo * ∫ ω, (coeff (.errUIntra r j x) ω) ^ 2 ∂P +
        vdo * ∫ ω, (coeff (.errDIntra r j x y) ω) ^ 2 ∂P) := by
    rw [hSumI]; refine Finset.sum_congr rfl fun j _ ↦ by
      simp only [slotVarBound_xiIntra, slotVarBound_errUIntra, slotVarBound_errDIntra,
        Finset.mul_sum]
  have hWgtNN : 0 ≤ ∫ ω, wgt ω ∂P := integral_nonneg fun ω ↦ (hwgt01 ω).1
  have hTerm : ∀ j ∈ Finset.range i,
      (σ ^ 2 / B) * ∑ y' : Device, ∫ ω, (coeff (.xiIntra r j x y') ω) ^ 2 ∂P +
        vuo * ∫ ω, (coeff (.errUIntra r j x) ω) ^ 2 ∂P +
        vdo * ∫ ω, (coeff (.errDIntra r j x y) ω) ^ 2 ∂P ≤
      (∫ ω, wgt ω ∂P) * (μ ^ 2 * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo))) := by
    intro j hj; have hj' := Finset.mem_range.mp hj
    have hDisjJ : Disjoint S₀ {.aIntra r j x} :=
      Finset.disjoint_singleton_right.mpr (hS₀Disj j hj')
    have hFact : ∀ (φ : Finset Device → ℝ), Measurable φ →
        ∫ ω, (sqw ω * μ) ^ 2 * φ (AIntra r j x ω) ∂P =
          (∫ ω, wgt ω ∂P) * (μ ^ 2 * ∫ ω, φ (AIntra r j x ω) ∂P) := fun φ hφ ↦ by
      have hgM : Measurable fun p : (∀ q : ({.aIntra r j x} : Finset _),
          MultiAirFedSlotCodomain d Cluster Device Ξ q.1) ↦
          μ ^ 2 * φ (p ⟨.aIntra r j x, Finset.mem_singleton_self _⟩).down :=
        measurable_const.mul (hφ.comp (measurable_down.comp (measurable_pi_apply _)))
      rw [show (fun ω ↦ (sqw ω * μ) ^ 2 * φ (AIntra r j x ω)) = fun ω ↦ f₀ (fun q ↦ Z q.1 ω) *
          (μ ^ 2 * φ (Z (.aIntra r j x) ω).down) from funext fun ω ↦ by
        dsimp only [sqw, Z]
        rw [mul_pow, Real.sq_sqrt (hwgt01 ω).1, hwgtEq ω, multiAirFedPrimitiveDraw_aIntra]; ring,
        integral_indep_finset_mul hind hMeas hDisjJ hf₀Meas hgM,
        show (fun ω ↦ f₀ (fun q ↦ Z q.1 ω)) = wgt from funext fun ω ↦ (hwgtEq ω).symm]
      simp only [multiAirFedPrimitiveDraw_aIntra, integral_const_mul]
    have hInvSqEq : ∫ ω, (sqw ω * μ * ((AIntra r j x ω).card : ℝ)⁻¹) ^ 2 ∂P =
        (∫ ω, wgt ω ∂P) * (μ ^ 2 * ∫ ω, (((AIntra r j x ω).card : ℝ) ^ 2)⁻¹ ∂P) := by
      rw [show (fun ω ↦ (sqw ω * μ * ((AIntra r j x ω).card : ℝ)⁻¹) ^ 2) =
          fun ω ↦ (sqw ω * μ) ^ 2 * (((AIntra r j x ω).card : ℝ) ^ 2)⁻¹ from
        funext fun ω ↦ by ring]
      exact hFact _ (measurable_card.pow_const 2).inv
    have hMem : ∀ y' : Device, MultiAirFedSlot.xiIntra r j x y' ∈ I := fun y' ↦
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(j, y'), Finset.mem_product.mpr ⟨hj, Finset.mem_univ y'⟩, rfl⟩))
    have hXiSum : ∑ y' : Device, ∫ ω, (coeff (.xiIntra r j x y') ω) ^ 2 ∂P =
        (∫ ω, wgt ω ∂P) * (μ ^ 2 * ∫ ω, ((AIntra r j x ω).card : ℝ)⁻¹ ∂P) := by
      have hIntC : ∀ y' ∈ (Finset.univ : Finset Device), Integrable
          (fun ω ↦ (coeff (.xiIntra r j x y') ω) ^ 2) P := fun y' _ ↦ Integrable.of_bound
        ((adaptedBefore_measurable hMeas (hSlotProps _ (hMem y')).2.2.2.1).pow_const
          2).aestronglyMeasurable (μ ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) ((hSlotProps _ (hMem y')).2.2.2.2 ω) 2).trans_eq
          (sq_abs μ))
      rw [← integral_finsetSum Finset.univ hIntC,
        show (fun ω ↦ ∑ y' : Device, (coeff (.xiIntra r j x y') ω) ^ 2) =
          fun ω ↦ (sqw ω * μ) ^ 2 * ((AIntra r j x ω).card : ℝ)⁻¹ from funext fun ω ↦ by
        have hPos : ((AIntra r j x ω).card : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (hAIntraNE j hj' ω).card_pos).ne'
        dsimp only [coeff]
        simp_rw [mul_pow, finsetInd_sq, ← Finset.sum_mul, ← Finset.mul_sum,
          sum_univ_finsetInd_eq_card]
        field_simp]
      exact hFact _ measurable_card.inv
    rw [hXiSum]; dsimp only [coeff]; rw [hInvSqEq]
    calc (σ ^ 2 / B) * ((∫ ω, wgt ω ∂P) * (μ ^ 2 * ∫ ω, ((AIntra r j x ω).card : ℝ)⁻¹ ∂P)) +
          vuo * ((∫ ω, wgt ω ∂P) * (μ ^ 2 * ∫ ω, (((AIntra r j x ω).card : ℝ) ^ 2)⁻¹ ∂P)) +
          vdo * ((∫ ω, wgt ω ∂P) * (μ ^ 2 * ∫ ω, (((AIntra r j x ω).card : ℝ) ^ 2)⁻¹ ∂P))
      _ ≤ (σ ^ 2 / B) * ((∫ ω, wgt ω ∂P) * (μ ^ 2 * eInvAo)) +
          vuo * ((∫ ω, wgt ω ∂P) * (μ ^ 2 * eInvSqAo)) +
          vdo * ((∫ ω, wgt ω ∂P) * (μ ^ 2 * eInvSqAo)) := by
          have hSB : 0 ≤ σ ^ 2 / B := div_nonneg (sq_nonneg σ) hB.le
          gcongr; exacts [heInvAo j hj', heInvSqAo j hj', heInvSqAo j hj']
      _ = (∫ ω, wgt ω ∂P) * (μ ^ 2 * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo))) := by ring
  calc ∫ ω, ‖c ω‖ ^ 2 ∂P
    _ = ∫ ω, ‖∑ s ∈ I, coeff s ω • nv s ω‖ ^ 2 ∂P := by rw [hcEq]
    _ ≤ ∑ s ∈ I, slotVarBound σ B vuo vdo vu vd s * ∫ ω, (coeff s ω) ^ 2 ∂P := hW.2.1
    _ ≤ ∑ _j ∈ Finset.range i, (∫ ω, wgt ω ∂P) *
          (μ ^ 2 * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo))) :=
        hSumVar ▸ Finset.sum_le_sum hTerm
    _ = (∫ ω, wgt ω ∂P) * (μ ^ 2 * (i : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo))) :=
      by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
/-- Square-integrability, pre-round orthogonality, and factored second-moment bound for
`Real.sqrt (wgt ω) • localPrefixNoise ... r k x y ω`. -/
theorem weighted_localPrefixNoise_props [Finite Device] (r k : ℕ) (hk : k ≤ γ)
    (x : Cluster) (y : Device) {eInvAo eInvSqAo : ℝ}
    (hAIntraNE : ∀ j < τ, ∀ ω, (AIntra r j x ω).Nonempty)
    (heInvAo : ∀ j < τ, ∫ ω, ((AIntra r j x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvSqAo : ∀ j < τ, ∫ ω, (((AIntra r j x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    {wgt : Ω → ℝ} (hwgt01 : ∀ ω, 0 ≤ wgt ω ∧ wgt ω ≤ 1)
    {S₀ : Finset (MultiAirFedSlot Cluster Device)}
    (hS₀Act : ∀ s ∈ S₀, isActiveSetSlot s = true)
    (hS₀Disj : ∀ j < τ, .aIntra r j x ∉ S₀)
    {f₀ : (∀ q : S₀, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) → ℝ}
    (hf₀Meas : Measurable f₀)
    (hwgtEq : ∀ ω, wgt ω = f₀ (fun q ↦ multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter q.1 ω)) :
    let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter
    let sqw := fun ω ↦ Real.sqrt (wgt ω)
    let c := fun ω ↦ sqw ω • localPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter wInit r k x y ω
    MemLp c 2 P ∧
      (∀ {ψ : Ω → EuclideanSpace ℝ (Fin d)}, MemLp ψ 2 P →
        AdaptedBefore Z τ γ (r * (2 * τ + γ + 3)) true ψ → ∫ ω, ⟪ψ ω, c ω⟫ ∂P = 0) ∧
      ∫ ω, ‖c ω‖ ^ 2 ∂P ≤ (∫ ω, wgt ω ∂P) *
        (μ ^ 2 * ((τ : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
          (k : ℝ) * (σ ^ 2 / B))) := by
  let _instD := Fintype.ofFinite Device
  let _instDec : DecidableEq (MultiAirFedSlot Cluster Device) := Classical.decEq _
  intro Z sqw c
  let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit
  let c₁ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ sqw ω • intraPrefixNoise C μ τ γ gradF gLoc
    AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r τ x y ω
  let c₂ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (sqw ω * μ) • ∑ m ∈ Finset.range k, nv (.xiLocal r m x y) ω
  have hcEq : c = fun ω ↦ c₁ ω + c₂ ω := funext fun ω ↦ by
    dsimp only [c, c₁, c₂, nv]; rw [localPrefixNoise_apply, smul_add, smul_smul]
  rcases weighted_intraPrefixNoise_props C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
      hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r τ le_rfl x y hAIntraNE
      heInvAo heInvSqAo hwgt01 hS₀Act hS₀Disj hf₀Meas hwgtEq with ⟨hc₁Lp, hc₁Orth, hc₁Var⟩
  let hRegAll := trajectory_regularity_device C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hc₁Ad : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ) true c₁ := by
    let Tmid := r * (2 * τ + γ + 3) + 2 * τ
    have hW0 : AdaptedBefore Z τ γ Tmid false (stochasticMultiAirFed C μ τ γ gLoc AIntra AInter
        ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r x y) := by
      rw [show stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r x y = trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
          εdIntra εuInter εdInter wInit r 0 x y from funext fun ω ↦ (trajIntra_zero C μ τ γ gLoc
          AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r x y ω).symm]
      exact (hRegAll.1 0 (Nat.zero_le τ) x y).1.mono (by dsimp only [Tmid]; omega) id
    have hDrift : AdaptedBefore Z τ γ Tmid false (fun ω ↦ μ • ∑ j ∈ Finset.range τ,
        intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
          εdInter wInit r j x ω) := by
      refine adaptedBefore_comp (continuous_const_smul μ).measurable
        (adaptedBefore_finset_sum (Finset.range τ) fun j hj ↦ ?_)
      have hj' := Finset.mem_range.mp hj
      rw [show intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
          εdIntra εuInter εdInter wInit r j x = fun ω ↦ ((AIntra r j x ω).card : ℝ)⁻¹ •
          ∑ y' : Device, finsetInd y' (AIntra r j x ω) • gradF (trajIntra C μ τ γ gLoc AIntra
            AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x y' ω) from
        funext fun ω ↦ by
          rw [intraStepGradDrift_apply, intraClusterGradAvg_apply, sum_mem_eq_univ_finsetInd]]
      exact adaptedBefore_comp₂ continuous_smul.measurable
        (adaptedBefore_inv_card_aIntra τ γ AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
          εdInter (r := r) (i := j) (T := Tmid) (by dsimp only [Tmid]; omega) x)
        (adaptedBefore_finset_sum Finset.univ fun y' _ ↦ adaptedBefore_comp₂
          continuous_smul.measurable (adaptedBefore_comp (measurable_finsetInd y')
            (adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false
              (s := .aIntra r j x) (by simp only [slotTime_aIntra, Tmid]; omega))))
          (adaptedBefore_comp hLip.continuous_grad.measurable
            ((hRegAll.1 j hj'.le x y').1.mono (by dsimp only [Tmid]; omega) id)))
    have hSub : AdaptedBefore Z τ γ Tmid false (intraPrefixNoise C μ τ γ gradF gLoc AIntra
        AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r τ x y) := by
      rw [show intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r τ x y = fun ω ↦ (stochasticMultiAirFed C μ τ γ gLoc AIntra
          AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r x y ω - trajIntra C μ τ γ
          gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r τ x y ω) -
          μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra
          ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω from funext fun ω ↦ by
        rw [w_sub_trajIntra_eq]; abel]
      exact adaptedBefore_comp₂ continuous_sub.measurable (adaptedBefore_comp₂
        continuous_sub.measurable hW0 (hRegAll.1 τ le_rfl x y).1) hDrift
    exact adaptedBefore_comp₂ continuous_smul.measurable
      (adaptedBefore_active_wgt τ γ Tmid hS₀Act hf₀Meas hwgtEq) hSub.allowTrue
  let I₄ : Finset (MultiAirFedSlot Cluster Device) :=
    (Finset.range k).image fun m ↦ .xiLocal r m x y
  have hI₄Act : ∀ s ∈ I₄, isActiveSetSlot s = false := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨_, _, rfl⟩; exact isActiveSetSlot_xiLocal _ _ _ _
  have hTime₄ : ∀ s ∈ I₄, r * (2 * τ + γ + 3) + 2 * τ ≤ slotTime τ γ s := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨_, _, rfl⟩; simp only [slotTime_xiLocal]; omega
  have hc₂Eq : c₂ = fun ω ↦ ∑ s ∈ I₄, (sqw ω * μ) • nv s ω := funext fun ω ↦ by
    dsimp only [c₂]; rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl), Finset.smul_sum]
  have hW₂ := weighted_slot_noise_sum_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter I₄ hI₄Act
    (fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨m, hm, rfl⟩
      rw [slotIterVec_xiLocal, slotTime_xiLocal]
      exact (hRegAll.2 m (le_trans (Finset.mem_range.mp hm).le hk) x y).1)
    (fun _ ω ↦ sqw ω * μ)
    (fun _ _ ↦ adaptedBefore_comp (continuous_mul_const μ).measurable
      (adaptedBefore_active_wgt τ γ _ hS₀Act hf₀Meas hwgtEq))
    (fun _ _ ω ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg μ) (Real.sqrt_le_one.mpr (hwgt01 ω).2))
  have hc₂Lp : MemLp c₂ 2 P := hc₂Eq ▸ hW₂.1
  have hc₁Lp' : MemLp c₁ 2 P := hc₁Lp
  have hOrth₁₂ : ∫ ω, ⟪c₁ ω, c₂ ω⟫ ∂P = 0 := hc₂Eq ▸ hW₂.2.2 hc₁Lp' fun s hs ↦
    notMem_of_adaptedBefore (hI₄Act s hs) (hTime₄ s hs) hc₁Ad
  refine ⟨hcEq ▸ hc₁Lp'.add hc₂Lp, fun hψLp hψAd ↦ ?_, ?_⟩
  · rw [hcEq]; simp_rw [inner_add_right]
    rw [integral_add (hψLp.integrable_inner (𝕜 := ℝ) hc₁Lp')
        (hψLp.integrable_inner (𝕜 := ℝ) hc₂Lp), hc₁Orth hψLp hψAd, zero_add, hc₂Eq]
    exact hW₂.2.2 hψLp fun s hs ↦
      notMem_of_adaptedBefore (hI₄Act s hs) (le_trans (by omega) (hTime₄ s hs)) hψAd
  · have hc₂Var : ∫ ω, ‖c₂ ω‖ ^ 2 ∂P ≤ (∫ ω, wgt ω ∂P) * (μ ^ 2 * ((k : ℝ) * (σ ^ 2 / B))) := by
      have hSq : ∫ ω, (sqw ω * μ) ^ 2 ∂P = (∫ ω, wgt ω ∂P) * μ ^ 2 := by
        rw [show (fun ω ↦ (sqw ω * μ) ^ 2) = fun ω ↦ wgt ω * μ ^ 2 from funext fun ω ↦ by
          dsimp only [sqw]; rw [mul_pow, Real.sq_sqrt (hwgt01 ω).1], integral_mul_const]
      calc ∫ ω, ‖c₂ ω‖ ^ 2 ∂P
        _ = ∫ ω, ‖∑ s ∈ I₄, (sqw ω * μ) • nv s ω‖ ^ 2 ∂P := by rw [hc₂Eq]
        _ ≤ ∑ s ∈ I₄, slotVarBound σ B vuo vdo vu vd s * ∫ ω, (sqw ω * μ) ^ 2 ∂P := hW₂.2.1
        _ = (∫ ω, wgt ω ∂P) * (μ ^ 2 * ((k : ℝ) * (σ ^ 2 / B))) := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
          simp only [slotVarBound_xiLocal, hSq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
    have hI₁₂ : Integrable (fun ω ↦ ‖c₁ ω‖ ^ 2 + ‖c₂ ω‖ ^ 2) P :=
      (hc₁Lp'.integrable_norm_pow (by norm_num)).add (hc₂Lp.integrable_norm_pow (by norm_num))
    rw [hcEq, show (fun ω ↦ ‖c₁ ω + c₂ ω‖ ^ 2) = fun ω ↦ (‖c₁ ω‖ ^ 2 + ‖c₂ ω‖ ^ 2) +
        2 * ⟪c₁ ω, c₂ ω⟫ from funext fun ω ↦ by rw [norm_add_sq_real]; ring,
      integral_add hI₁₂ ((hc₁Lp'.integrable_inner (𝕜 := ℝ) hc₂Lp).const_mul 2),
      integral_add (hc₁Lp'.integrable_norm_pow (by norm_num))
        (hc₂Lp.integrable_norm_pow (by norm_num)),
      integral_const_mul, hOrth₁₂, mul_zero, add_zero]
    linarith

end WithHypotheses

end StochasticBridges

end Papers.arxiv_2211_16162
