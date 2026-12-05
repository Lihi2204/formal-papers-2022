module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Random Variables with
   Measurability Constraints with Application to Opportunistic Scheduling", arXiv:2207.02345,
   https://arxiv.org/abs/2207.02345. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2207_02345.Preliminaries

import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.Probability.Quantile

/-!
# Kallenberg Randomization and Sure Functional Representation

This module formalizes the randomization-based functional representation theorems for Michael J.
Neely, *Random Variables with Measurability Constraints with Application to Opportunistic
Scheduling* (`arXiv:2207.02345`, Section IV-A), proved under standard Lean axioms.

Given a random element `S : Ω → Ω_S` in an arbitrary measurable space `Ω_S`, a random element
`X : Ω → Ω_X` in a standard Borel space `Ω_X`, and an auxiliary uniform randomization variable
`U : Ω → unitInterval` independent of `(S, X)`, we establish:
1. Almost-sure functional representation `X =ᵐ[P] fun ω ↦ f (S ω, R ω)` via regular conditional
   distributions, probability integral transforms on atomless conditional laws, and generalized
   inverse quantiles, with `R` uniform on `[0, 1]`, independent of `S`, and
   `σ(S, X, U)`-measurable.
2. Everywhere ("sure") functional representation `∀ ω, X ω = g (S ω, W ω)` by modifying `(f, R)` on
   a null event via a measurable embedding of `Ω_X` into a Lebesgue-null Borel subset of `[0, 1]`.
3. Sequential and single-step constrained representations `X k ω = v k (S k ω, W k ω)` with
   `v k (s, r) ∈ C s` everywhere under `HasMeasurableChoice C` and `IsMeasurableConstraintGraph C`,
   preserving the exact randomization sequence `W` from the unconstrained representation, together
   with a concrete continuous-state benchmark instantiation.

## Main declarations

- **Almost-sure Kallenberg representation**:
  `exists_ae_eq_measurable_of_indep_uniform`.
- **Everywhere ("sure") functional representation**:
  `exists_eq_measurable_of_indep_uniform`.
- **Constrained sequential and single-step representations**:
  `exists_seq_eq_measurable_of_indep_uniform`,
  `exists_single_policy_eq_of_eq_measurable`,
  `exists_policy_eq_of_eq_measurable`,
  `exists_seq_policy_eq_of_indep_uniform`,
  `exists_single_policy_eq_of_indep_uniform`.
- **Concrete continuous-state benchmark instantiation**:
  `exists_seq_policy_eq_unitInterval_Icc`.

## Source correspondence

- `random-variable-representation17.tex`:
  - Section IV-A (`\subsection{Another representation}`, lines 643–736):
    - Theorem 1 (`\label{thm:kallenberg}`, Kallenberg Proposition 5.13, lines 651–657):
      `exists_ae_eq_measurable_of_indep_uniform`.
    - Corollary 2 (`\label{cor:sure-kallenberg}`, lines 661–694):
      `exists_eq_measurable_of_indep_uniform`.
    - Corollary 3(a) (`\label{cor:vk}`, lines 699–708):
      `exists_seq_eq_measurable_of_indep_uniform`.
    - Corollary 3(b) (`\label{cor:vk}`, lines 709–731, shared-`W` policy upgrade and combined
      representation):
      `exists_single_policy_eq_of_eq_measurable`, `exists_policy_eq_of_eq_measurable`,
      `exists_seq_policy_eq_of_indep_uniform`, `exists_single_policy_eq_of_indep_uniform`.
-/

public section

open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2207_02345

/-! ### Private sub-sigma-algebra and conditional quantile helpers -/

private theorem measurable_of_comap_le_subsigma {Ω α : Type*} {H : MeasurableSpace Ω}
    [mα : MeasurableSpace α] {f : Ω → α} (h : mα.comap f ≤ H) :
    Measurable[H] f :=
  fun _ hs ↦ h _ ⟨_, hs, rfl⟩

private theorem measurable_prodMk_subsigma {Ω α β : Type*} {H : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] {f : Ω → α} {g : Ω → β}
    (hf : Measurable[H] f) (hg : Measurable[H] g) :
    Measurable[H] (fun ω ↦ (f ω, g ω)) := by
  let _ : MeasurableSpace Ω := H
  exact hf.prodMk hg

private theorem measurableSet_eq_subsigma {Ω α : Type*} {H : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableEq α] {f g : Ω → α}
    (hf : Measurable[H] f) (hg : Measurable[H] g) :
    MeasurableSet[H] {ω | f ω = g ω} := by
  let _ : MeasurableSpace Ω := H
  exact measurableSet_eq_fun hf hg

private theorem measurable_piecewise_subsigma {Ω α : Type*} {H : MeasurableSpace Ω}
    [MeasurableSpace α] {s : Set Ω} [DecidablePred (· ∈ s)] {f g : Ω → α}
    (hs : MeasurableSet[H] s) (hf : Measurable[H] f) (hg : Measurable[H] g) :
    Measurable[H] (s.piecewise f g) := by
  let _ : MeasurableSpace Ω := H
  exact Measurable.piecewise hs hf hg

/-- Joint measurability of `(a, y) ↦ cdf (ν a) y` for a measurable family `ν` of probability
measures on `ℝ`. -/
private theorem measurable_cdf_family {α : Type*} [MeasurableSpace α]
    (ν : α → MeasureTheory.Measure ℝ) (hν : Measurable ν)
    (hprob : ∀ a, MeasureTheory.IsProbabilityMeasure (ν a)) :
    Measurable fun p : α × ℝ ↦ ProbabilityTheory.cdf (ν p.1) p.2 := by
  have hq_fam : Measurable fun q : α × Set.Ioo (0 : ℝ) 1 ↦ (ν q.1).quantile q.2 :=
    MeasureTheory.Measure.measurable_quantile_cdf_family ν hν hprob
  have hIoo : ∀ u : ℝ, 0 < u → u < 1 →
      MeasurableSet {p : α × ℝ | u ≤ ProbabilityTheory.cdf (ν p.1) p.2} := by
    intro u hu0 hu1
    let uIoo : Set.Ioo (0 : ℝ) 1 := ⟨u, hu0, hu1⟩
    have hqu : Measurable fun a : α ↦ (ν a).quantile u :=
      hq_fam.comp (measurable_id.prodMk (measurable_const (a := uIoo)))
    have heq : {p : α × ℝ | u ≤ ProbabilityTheory.cdf (ν p.1) p.2} =
        {p : α × ℝ | (ν p.1).quantile u ≤ p.2} := by
      ext p
      exact (MeasureTheory.Measure.quantile_le_iff (ν p.1) hu0 hu1).symm
    rw [heq]
    exact measurableSet_le (hqu.comp measurable_fst) measurable_snd
  refine measurable_of_Ici fun t ↦ ?_
  change MeasurableSet {p : α × ℝ | t ≤ ProbabilityTheory.cdf (ν p.1) p.2}
  rcases le_or_gt t 0 with ht0 | ht0
  · have heq : {p : α × ℝ | t ≤ ProbabilityTheory.cdf (ν p.1) p.2} = Set.univ :=
      Set.eq_univ_of_forall fun p ↦ ht0.trans (ProbabilityTheory.cdf_nonneg (ν p.1) p.2)
    rw [heq]
    exact MeasurableSet.univ
  · rcases lt_or_ge t 1 with ht1 | ht1
    · exact hIoo t ht0 ht1
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · have heq : {p : α × ℝ | (1 : ℝ) ≤ ProbabilityTheory.cdf (ν p.1) p.2} =
            ⋂ n : ℕ,
              {p : α × ℝ | 1 - 1 / ((n : ℝ) + 2) ≤ ProbabilityTheory.cdf (ν p.1) p.2} := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
          · have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
            linarith
          · by_contra hlt
            push Not at hlt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            linarith [h n]
        rw [heq]
        refine MeasurableSet.iInter fun n ↦ hIoo (1 - 1 / ((n : ℝ) + 2)) ?_ ?_
        · have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          linarith
        · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
      · have heq : {p : α × ℝ | t ≤ ProbabilityTheory.cdf (ν p.1) p.2} = ∅ :=
          Set.eq_empty_of_forall_notMem fun p hp ↦
            (hp.trans (ProbabilityTheory.cdf_le_one (ν p.1) p.2)).not_gt ht1'
        rw [heq]
        exact MeasurableSet.empty

/-- `[0, 1]`-valued cumulative distribution function of a family `ν` of measures on `ℝ`. -/
private noncomputable def cdfUnitFamily {α : Type*} (ν : α → MeasureTheory.Measure ℝ)
    (p : α × ℝ) : unitInterval :=
  ⟨ProbabilityTheory.cdf (ν p.1) p.2,
    ProbabilityTheory.cdf_nonneg (ν p.1) p.2,
    ProbabilityTheory.cdf_le_one (ν p.1) p.2⟩

private theorem measurable_cdfUnitFamily {α : Type*} [MeasurableSpace α]
    (ν : α → MeasureTheory.Measure ℝ) (hν : Measurable ν)
    (hprob : ∀ a, MeasureTheory.IsProbabilityMeasure (ν a)) :
    Measurable (cdfUnitFamily ν) :=
  (measurable_cdf_family ν hν hprob).subtype_mk

/-- Measurable retraction of `unitInterval` into `Set.Ioo (0 : ℝ) 1` fixing every interior point. -/
private noncomputable def toIooUnitInterval (r : unitInterval) : Set.Ioo (0 : ℝ) 1 := by
  classical
  exact if hr : (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then ⟨(r : ℝ), hr⟩ else ⟨1 / 2, by norm_num⟩

private theorem measurable_toIooUnitInterval : Measurable toIooUnitInterval := by
  classical
  have hval : Measurable (fun r : unitInterval ↦ (toIooUnitInterval r : ℝ)) := by
    have heq : (fun r : unitInterval ↦ (toIooUnitInterval r : ℝ)) =
        (Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 1).piecewise Subtype.val (fun _ ↦ (1 / 2 : ℝ)) := by
      ext r
      by_cases hr : (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1
      · have hmem : r ∈ Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 1 := hr
        rw [Set.piecewise_eq_of_mem _ _ _ hmem]
        simp [toIooUnitInterval, hr]
      · have hmem : r ∉ Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 1 := hr
        rw [Set.piecewise_eq_of_notMem _ _ _ hmem]
        simp [toIooUnitInterval, hr]
    rw [heq]
    exact Measurable.piecewise (measurableSet_Ioo.preimage measurable_subtype_coe)
      measurable_subtype_coe measurable_const
  exact hval.subtype_mk

private theorem coe_toIooUnitInterval_of_mem {r : unitInterval}
    (hr : (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (toIooUnitInterval r : ℝ) = (r : ℝ) := by
  simp [toIooUnitInterval, hr]

private theorem ae_coe_mem_Ioo_unitInterval :
    ∀ᵐ r : unitInterval ∂MeasureTheory.volume, (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hB : ({(0 : unitInterval), (1 : unitInterval)} : Set unitInterval).Countable :=
    (Set.countable_singleton 1).insert 0
  filter_upwards [hB.ae_notMem MeasureTheory.volume] with r hr
  have hr0 : (r : ℝ) ≠ 0 := fun h ↦ hr (Or.inl (Subtype.ext h))
  have hr1 : (r : ℝ) ≠ 1 := fun h ↦ hr (Or.inr (Subtype.ext h))
  exact ⟨lt_of_le_of_ne r.2.1 (Ne.symm hr0), lt_of_le_of_ne r.2.2 hr1⟩

/-- Probability integral transform into `unitInterval` for an atomless probability measure on `ℝ`.
-/
private theorem map_cdfUnit_eq_volume (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.NullSingletonClass μ] :
    μ.map (fun y : ℝ ↦ (⟨ProbabilityTheory.cdf μ y,
      ProbabilityTheory.cdf_nonneg μ y,
      ProbabilityTheory.cdf_le_one μ y⟩ : unitInterval)) = MeasureTheory.volume := by
  have hg : Measurable (fun y : ℝ ↦ (⟨ProbabilityTheory.cdf μ y,
      ProbabilityTheory.cdf_nonneg μ y,
      ProbabilityTheory.cdf_le_one μ y⟩ : unitInterval)) :=
    (ProbabilityTheory.cdf μ).mono.measurable.subtype_mk
  apply unitInterval.measurableEmbedding_coe.map_injective
  rw [MeasureTheory.Measure.map_map measurable_subtype_coe hg,
    unitInterval.measurePreserving_coe.map_eq]
  exact MeasureTheory.Measure.cdf_map_eq_volume_restrict μ

/-- Pushforward of `μ.prod volume` along an injective measurable map into `ℝ` has null singletons.
-/
private theorem nullSingletonClass_map_prod_unitInterval {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) {e : α × unitInterval → ℝ}
    (he : Measurable e) (hinj : Function.Injective e) :
    MeasureTheory.NullSingletonClass
      ((μ.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)).map e) := by
  refine ⟨fun r ↦ ?_⟩
  rw [MeasureTheory.Measure.map_apply he (measurableSet_singleton r)]
  by_cases hne : (e ⁻¹' {r}).Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hsub : e ⁻¹' {r} = ({p.1} : Set α) ×ˢ ({p.2} : Set unitInterval) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
      refine ⟨fun hq ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · have hqp : q = p := hinj (hq.trans hp.symm)
        exact ⟨congrArg Prod.fst hqp, congrArg Prod.snd hqp⟩
      · have hqp : q = p := Prod.ext h1 h2
        exact hqp ▸ hp
    rw [hsub, MeasureTheory.Measure.prod_prod, MeasureTheory.measure_singleton p.2, mul_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, MeasureTheory.measure_empty]

/-- Regular conditional distributions of `ω ↦ e (X ω, U ω)` given `S` are almost-everywhere
atomless when `e : Ω_X × unitInterval → ℝ` is an injective measurable map and `U` is uniform on
`[0, 1]` and independent of `(S, X)`. -/
private theorem ae_nullSingletonClass_condDistrib_of_indep_uniform
    {Ω Ω_S Ω_X : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    [MeasurableSpace Ω_S] [MeasurableSpace Ω_X] [StandardBorelSpace Ω_X]
    {S : Ω → Ω_S} {X : Ω → Ω_X} {U : Ω → unitInterval} {e : Ω_X × unitInterval → ℝ}
    (hS : Measurable S) (hX : Measurable X)
    (hU : IsUniformUnitInterval U P)
    (hU_indep : ProbabilityTheory.IndepFun U (fun ω ↦ (S ω, X ω)) P)
    (he : Measurable e) (hinj : Function.Injective e) :
    ∀ᵐ s ∂P.map S, MeasureTheory.NullSingletonClass
      ((ProbabilityTheory.condDistrib (fun ω ↦ e (X ω, U ω)) S P) s) := by
  have hneΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have _ : Nonempty Ω_X := ⟨X (Classical.arbitrary Ω)⟩
  let Y : Ω → ℝ := fun ω ↦ e (X ω, U ω)
  have hY : Measurable Y := he.comp (hX.prodMk hU.measurable)
  let ν : ProbabilityTheory.Kernel Ω_S ℝ := ProbabilityTheory.condDistrib Y S P
  let ηX : ProbabilityTheory.Kernel Ω_S Ω_X := ProbabilityTheory.condDistrib X S P
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let κ : ProbabilityTheory.Kernel Ω_S ℝ :=
    (ηX ×ₖ ProbabilityTheory.Kernel.const Ω_S μI).map e
  have hcomp_eq : ηX ⊗ₖ ProbabilityTheory.Kernel.const (Ω_S × Ω_X) μI =
      ηX ×ₖ ProbabilityTheory.Kernel.const Ω_S μI := by
    ext s A _
    rw [ProbabilityTheory.Kernel.compProd_apply_eq_compProd_sectR,
      ProbabilityTheory.Kernel.prod_apply]
    have hsect : ProbabilityTheory.Kernel.sectR
        (ProbabilityTheory.Kernel.const (Ω_S × Ω_X) μI) s =
        ProbabilityTheory.Kernel.const Ω_X μI := by
      ext x B _
      simp
    rw [hsect, MeasureTheory.Measure.compProd_const, ProbabilityTheory.Kernel.const_apply]
  have hSY_compProd : P.map (fun ω ↦ (S ω, Y ω)) = (P.map S) ⊗ₘ κ := by
    have hSX : Measurable (fun ω ↦ (S ω, X ω)) := hS.prodMk hX
    have hprod_law : P.map (fun ω ↦ ((S ω, X ω), U ω)) =
        (P.map (fun ω ↦ (S ω, X ω))).prod μI := by
      rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        hSX.aemeasurable hU.aemeasurable).mp hU_indep.symm, hU.map_eq]
    have hassoc_law : P.map (fun ω ↦ (S ω, (X ω, U ω))) =
        (P.map S) ⊗ₘ (ηX ×ₖ ProbabilityTheory.Kernel.const Ω_S μI) := by
      calc P.map (fun ω ↦ (S ω, (X ω, U ω)))
          = (P.map (fun ω ↦ ((S ω, X ω), U ω))).map MeasurableEquiv.prodAssoc := by
            rw [MeasureTheory.Measure.map_map MeasurableEquiv.prodAssoc.measurable
              (hSX.prodMk hU.measurable)]
            rfl
        _ = (((P.map S) ⊗ₘ ηX) ⊗ₘ
              ProbabilityTheory.Kernel.const (Ω_S × Ω_X) μI).map MeasurableEquiv.prodAssoc := by
            rw [hprod_law,
              ← ProbabilityTheory.compProd_map_condDistrib hS.aemeasurable hX.aemeasurable,
              MeasureTheory.Measure.compProd_const]
        _ = (P.map S) ⊗ₘ (ηX ⊗ₖ ProbabilityTheory.Kernel.const (Ω_S × Ω_X) μI) :=
            MeasureTheory.Measure.compProd_assoc'
        _ = (P.map S) ⊗ₘ (ηX ×ₖ ProbabilityTheory.Kernel.const Ω_S μI) := by
            rw [hcomp_eq]
    calc P.map (fun ω ↦ (S ω, Y ω))
        = (P.map (fun ω ↦ (S ω, (X ω, U ω)))).map (Prod.map id e) := by
          rw [MeasureTheory.Measure.map_map (measurable_id.prodMap he)
            (hS.prodMk (hX.prodMk hU.measurable))]
          rfl
      _ = ((P.map S) ⊗ₘ (ηX ×ₖ ProbabilityTheory.Kernel.const Ω_S μI)).map (Prod.map id e) := by
          rw [hassoc_law]
      _ = (P.map S) ⊗ₘ κ := (MeasureTheory.Measure.compProd_map he).symm
  have hν_ae_κ : ν =ᵐ[P.map S] κ :=
    ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hS hY hSY_compProd
  filter_upwards [hν_ae_κ] with s hs
  rw [hs, ProbabilityTheory.Kernel.map_apply _ he,
    ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.const_apply]
  exact nullSingletonClass_map_prod_unitInterval (ηX s) he hinj

/-- For a Markov kernel `ν : Kernel α ℝ` whose fibers are `μ`-almost-everywhere atomless, pushing
`μ ⊗ₘ ν` forward along `p ↦ (p.1, cdfUnitFamily ν p)` yields `μ.prod volume` and conditional
quantiles invert `cdfUnitFamily ν` `(μ ⊗ₘ ν)`-almost everywhere. -/
private theorem compProd_cdfUnitFamily_law_and_quantile_ae
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) [MeasureTheory.SFinite μ]
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν_noAtoms : ∀ᵐ s ∂μ, MeasureTheory.NullSingletonClass (ν s)) :
    (μ ⊗ₘ ν).map (fun p ↦ (p.1, cdfUnitFamily ν p)) =
        μ.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval) ∧
      ∀ᵐ p ∂(μ ⊗ₘ ν),
        (ν p.1).quantile (toIooUnitInterval (cdfUnitFamily ν p) : ℝ) = p.2 := by
  have hcdfUnit : Measurable (cdfUnitFamily ν) :=
    measurable_cdfUnitFamily ν ν.measurable inferInstance
  let Φ : α × ℝ → α × unitInterval := fun p ↦ (p.1, cdfUnitFamily ν p)
  have hΦ : Measurable Φ := measurable_fst.prodMk hcdfUnit
  let q₀ : α × unitInterval → ℝ :=
    fun p ↦ (ν p.1).quantile (toIooUnitInterval p.2 : ℝ)
  have hq₀ : Measurable q₀ :=
    (MeasureTheory.Measure.measurable_quantile_cdf_family ν ν.measurable inferInstance).comp
      (measurable_id.prodMap measurable_toIooUnitInterval)
  refine ⟨?_, ?_⟩
  · ext E hE
    rw [MeasureTheory.Measure.map_apply hΦ hE,
      MeasureTheory.Measure.compProd_apply (hE.preimage hΦ),
      MeasureTheory.Measure.prod_apply hE]
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hν_noAtoms] with s hs_atom
    have hcdf_s : Measurable (fun y : ℝ ↦ cdfUnitFamily ν (s, y)) :=
      hcdfUnit.comp (measurable_const.prodMk measurable_id)
    have hpre : Prod.mk s ⁻¹' (Φ ⁻¹' E) =
        (fun y : ℝ ↦ cdfUnitFamily ν (s, y)) ⁻¹' (Prod.mk s ⁻¹' E) := rfl
    rw [hpre, ← MeasureTheory.Measure.map_apply hcdf_s (measurable_prodMk_left hE)]
    have hmap_s : (ν s).map (fun y : ℝ ↦ cdfUnitFamily ν (s, y)) = MeasureTheory.volume :=
      @map_cdfUnit_eq_volume (ν s) inferInstance hs_atom
    rw [hmap_s]
  · have hset_meas : MeasurableSet {p : α × ℝ | q₀ (Φ p) = p.2} :=
      measurableSet_eq_fun (hq₀.comp hΦ) measurable_snd
    refine MeasureTheory.Measure.ae_compProd_of_ae_ae hset_meas ?_
    filter_upwards [hν_noAtoms] with s hs_atom
    have hcdf_s : Measurable (fun y : ℝ ↦ cdfUnitFamily ν (s, y)) :=
      hcdfUnit.comp (measurable_const.prodMk measurable_id)
    have hmap_s : (ν s).map (fun y : ℝ ↦ cdfUnitFamily ν (s, y)) = MeasureTheory.volume :=
      @map_cdfUnit_eq_volume (ν s) inferInstance hs_atom
    have hIoo_map :
        ∀ᵐ r : unitInterval ∂((ν s).map (fun y ↦ cdfUnitFamily ν (s, y))),
          (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      hmap_s.symm ▸ ae_coe_mem_Ioo_unitInterval
    have hIoo_ae : ∀ᵐ y ∂(ν s), (cdfUnitFamily ν (s, y) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      MeasureTheory.ae_of_ae_map hcdf_s.aemeasurable hIoo_map
    filter_upwards [hIoo_ae, MeasureTheory.Measure.quantile_cdf_ae (ν s)] with y hyIoo hyq
    rw [coe_toIooUnitInterval_of_mem hyIoo]
    exact hyq

/-! ### Almost-sure Kallenberg representation -/

/-- Randomization-based almost-sure functional representation: given a probability space `(Ω, P)`,
a measurable map `S : Ω → Ω_S` into an arbitrary measurable space, a measurable map `X : Ω → Ω_X`
into a standard Borel space, and a uniform `[0, 1]` random variable `U` independent of `(S, X)`,
there exist a measurable function `f : Ω_S × unitInterval → Ω_X` and a uniform `[0, 1]` random
variable `R` independent of `S` and `σ(S, X, U)`-measurable such that
`X =ᵐ[P] fun ω ↦ f (S ω, R ω)`. -/
theorem exists_ae_eq_measurable_of_indep_uniform
    {Ω Ω_S Ω_X : Type*} [mΩ : MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    [mS : MeasurableSpace Ω_S] [mX : MeasurableSpace Ω_X] [StandardBorelSpace Ω_X]
    {S : Ω → Ω_S} {X : Ω → Ω_X} {U : Ω → unitInterval}
    (hS : Measurable S) (hX : Measurable X)
    (hU : IsUniformUnitInterval U P)
    (hU_indep : ProbabilityTheory.IndepFun U (fun ω ↦ (S ω, X ω)) P) :
    ∃ (f : Ω_S × unitInterval → Ω_X) (R : Ω → unitInterval),
      Measurable f ∧
      IsUniformUnitInterval R P ∧
      ProbabilityTheory.IndepFun R S P ∧
      Measurable[mS.comap S ⊔ mX.comap X ⊔
        (inferInstance : MeasurableSpace unitInterval).comap U] R ∧
      (X =ᵐ[P] fun ω ↦ f (S ω, R ω)) := by
  have hneΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have _ : Nonempty Ω_X := ⟨X (Classical.arbitrary Ω)⟩
  let e : Ω_X × unitInterval → ℝ := MeasureTheory.embeddingReal (Ω_X × unitInterval)
  have he : MeasurableEmbedding e := MeasureTheory.measurableEmbedding_embeddingReal _
  let Y : Ω → ℝ := fun ω ↦ e (X ω, U ω)
  have hY : Measurable Y := he.measurable.comp (hX.prodMk hU.measurable)
  let ν : ProbabilityTheory.Kernel Ω_S ℝ := ProbabilityTheory.condDistrib Y S P
  have hν_noAtoms : ∀ᵐ s ∂P.map S, MeasureTheory.NullSingletonClass (ν s) :=
    ae_nullSingletonClass_condDistrib_of_indep_uniform P hS hX hU hU_indep
      he.measurable he.injective
  have hcdfUnit : Measurable (cdfUnitFamily ν) :=
    measurable_cdfUnitFamily ν ν.measurable inferInstance
  let R : Ω → unitInterval := fun ω ↦ cdfUnitFamily ν (S ω, Y ω)
  have hR_sub : Measurable[mS.comap S ⊔ mX.comap X ⊔
      (inferInstance : MeasurableSpace unitInterval).comap U] R := by
    let mSXU : MeasurableSpace Ω :=
      mS.comap S ⊔ mX.comap X ⊔ (inferInstance : MeasurableSpace unitInterval).comap U
    have hS_sub : Measurable[mSXU] S :=
      measurable_of_comap_le_subsigma (le_sup_of_le_left le_sup_left)
    have hX_sub : Measurable[mSXU] X :=
      measurable_of_comap_le_subsigma (le_sup_of_le_left le_sup_right)
    have hU_sub : Measurable[mSXU] U :=
      measurable_of_comap_le_subsigma le_sup_right
    have hY_sub : Measurable[mSXU] Y :=
      measurable_comp_of_subsigma (measurable_prodMk_subsigma hX_sub hU_sub) he.measurable
    exact measurable_comp_of_subsigma (measurable_prodMk_subsigma hS_sub hY_sub) hcdfUnit
  have hR : Measurable R := hcdfUnit.comp (hS.prodMk hY)
  let q₀ : Ω_S × unitInterval → ℝ :=
    fun p ↦ (ν p.1).quantile (toIooUnitInterval p.2 : ℝ)
  have hq₀ : Measurable q₀ :=
    (MeasureTheory.Measure.measurable_quantile_cdf_family ν ν.measurable inferInstance).comp
      (measurable_id.prodMap measurable_toIooUnitInterval)
  let f : Ω_S × unitInterval → Ω_X := fun p ↦ (he.invFun (q₀ p)).1
  have hf : Measurable f := measurable_fst.comp (he.measurable_invFun.comp hq₀)
  obtain ⟨hΦ_law, hcomp_ae⟩ := compProd_cdfUnitFamily_law_and_quantile_ae (P.map S) ν hν_noAtoms
  have hSR_law : P.map (fun ω ↦ (S ω, R ω)) = (P.map S).prod MeasureTheory.volume := by
    let Φ : Ω_S × ℝ → Ω_S × unitInterval := fun p ↦ (p.1, cdfUnitFamily ν p)
    have hΦ : Measurable Φ := measurable_fst.prodMk hcdfUnit
    have hmap_Φ : P.map (fun ω ↦ (S ω, R ω)) = ((P.map S) ⊗ₘ ν).map Φ := by
      rw [ProbabilityTheory.compProd_map_condDistrib hS.aemeasurable hY.aemeasurable,
        MeasureTheory.Measure.map_map hΦ (hS.prodMk hY)]
      rfl
    exact hmap_Φ.trans hΦ_law
  have _ : MeasureTheory.IsProbabilityMeasure (P.map S) :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hR_map : P.map R = MeasureTheory.volume := by
    calc P.map R
        = (P.map (fun ω ↦ (S ω, R ω))).map Prod.snd := by
          rw [MeasureTheory.Measure.map_map measurable_snd (hS.prodMk hR)]
          rfl
      _ = ((P.map S).prod MeasureTheory.volume).map Prod.snd := by rw [hSR_law]
      _ = MeasureTheory.volume := by simp [MeasureTheory.Measure.map_snd_prod]
  have hR_unif : IsUniformUnitInterval R P := isUniformUnitInterval_iff.mpr ⟨hR, hR_map⟩
  have hSR_indep : ProbabilityTheory.IndepFun S R P :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable hR.aemeasurable).mpr
      (by rw [hSR_law, hR_map])
  have hqY_ae : ∀ᵐ ω ∂P, q₀ (S ω, R ω) = Y ω := by
    rw [ProbabilityTheory.compProd_map_condDistrib hS.aemeasurable hY.aemeasurable] at hcomp_ae
    exact MeasureTheory.ae_of_ae_map (hS.prodMk hY).aemeasurable hcomp_ae
  have hXR_ae : X =ᵐ[P] fun ω ↦ f (S ω, R ω) := by
    filter_upwards [hqY_ae] with ω hω
    simp only [f, hω, Y, he.leftInverse_invFun (X ω, U ω)]
  exact ⟨f, R, hf, hR_unif, hSR_indep.symm, hR_sub, hXR_ae⟩

/-! ### Everywhere ("sure") Kallenberg representation -/

/-- Everywhere ("sure") randomization-based functional representation: under the same hypotheses as
`exists_ae_eq_measurable_of_indep_uniform`, there exist a measurable function
`g : Ω_S × unitInterval → Ω_X` and a uniform `[0, 1]` random variable `W` independent of `S` and
`σ(S, X, U)`-measurable such that `X ω = g (S ω, W ω)` holds for **every** `ω : Ω`. -/
theorem exists_eq_measurable_of_indep_uniform
    {Ω Ω_S Ω_X : Type*} [mΩ : MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    [mS : MeasurableSpace Ω_S] [mX : MeasurableSpace Ω_X] [StandardBorelSpace Ω_X]
    {S : Ω → Ω_S} {X : Ω → Ω_X} {U : Ω → unitInterval}
    (hS : Measurable S) (hX : Measurable X)
    (hU : IsUniformUnitInterval U P)
    (hU_indep : ProbabilityTheory.IndepFun U (fun ω ↦ (S ω, X ω)) P) :
    ∃ (g : Ω_S × unitInterval → Ω_X) (W : Ω → unitInterval),
      Measurable g ∧
      IsUniformUnitInterval W P ∧
      ProbabilityTheory.IndepFun W S P ∧
      Measurable[mS.comap S ⊔ mX.comap X ⊔
        (inferInstance : MeasurableSpace unitInterval).comap U] W ∧
      (∀ ω : Ω, X ω = g (S ω, W ω)) := by
  classical
  have hneΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have _ : Nonempty Ω_X := ⟨X (Classical.arbitrary Ω)⟩
  obtain ⟨f, R, hf, hR_unif, hR_indep, hR_sub, hXR_ae⟩ :=
    exists_ae_eq_measurable_of_indep_uniform P hS hX hU hU_indep
  obtain ⟨embNull, hemb, hD_meas, hD_null⟩ :=
    exists_measurableEmbedding_unitInterval_range_volume_zero Ω_X
  let D : Set unitInterval := Set.range embNull
  let E : Set Ω := {ω | X ω = f (S ω, R ω)} ∩ (R ⁻¹' Dᶜ)
  let W : Ω → unitInterval := E.piecewise R (embNull ∘ X)
  have hW_sub : Measurable[mS.comap S ⊔ mX.comap X ⊔
      (inferInstance : MeasurableSpace unitInterval).comap U] W := by
    let mSXU : MeasurableSpace Ω :=
      mS.comap S ⊔ mX.comap X ⊔ (inferInstance : MeasurableSpace unitInterval).comap U
    have hS_sub : Measurable[mSXU] S :=
      measurable_of_comap_le_subsigma (le_sup_of_le_left le_sup_left)
    have hX_sub : Measurable[mSXU] X :=
      measurable_of_comap_le_subsigma (le_sup_of_le_left le_sup_right)
    have hfSR_sub : Measurable[mSXU] (fun ω ↦ f (S ω, R ω)) :=
      measurable_comp_of_subsigma (measurable_prodMk_subsigma hS_sub hR_sub) hf
    have hE_sub : MeasurableSet[mSXU] E :=
      (measurableSet_eq_subsigma hX_sub hfSR_sub).inter (hR_sub hD_meas.compl)
    exact measurable_piecewise_subsigma hE_sub hR_sub
      (measurable_comp_of_subsigma hX_sub hemb.measurable)
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun hX (hf.comp (hS.prodMk hR_unif.measurable))).inter
      (hR_unif.measurable hD_meas.compl)
  have hW : Measurable W :=
    Measurable.piecewise hE hR_unif.measurable (hemb.measurable.comp hX)
  let g : Ω_S × unitInterval → Ω_X :=
    (Prod.snd ⁻¹' D).piecewise (hemb.invFun ∘ Prod.snd) f
  have hg : Measurable g :=
    Measurable.piecewise (hD_meas.preimage measurable_snd)
      (hemb.measurable_invFun.comp measurable_snd) hf
  have hRD_ae : ∀ᵐ ω ∂P, R ω ∉ D := by
    rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
    have hcompl : {ω : Ω | R ω ∉ D}ᶜ = R ⁻¹' D := by
      ext ω
      simp
    rw [hcompl, hR_unif.measure_preimage hD_meas, hD_null]
  have hWR_ae : W =ᵐ[P] R := by
    filter_upwards [hXR_ae, hRD_ae] with ω hXω hRω
    exact Set.piecewise_eq_of_mem _ _ _ ⟨hXω, hRω⟩
  have hW_unif : IsUniformUnitInterval W P := hR_unif.congr_ae hW hWR_ae
  have hW_indep : ProbabilityTheory.IndepFun W S P :=
    hR_indep.congr hWR_ae.symm Filter.EventuallyEq.rfl
  refine ⟨g, W, hg, hW_unif, hW_indep, hW_sub, fun ω ↦ ?_⟩
  by_cases hω : ω ∈ E
  · have hWR : W ω = R ω := Set.piecewise_eq_of_mem _ _ _ hω
    have hnotD : (S ω, W ω) ∉ Prod.snd ⁻¹' D := by
      simpa [hWR] using hω.2
    dsimp only [g]
    rw [Set.piecewise_eq_of_notMem _ _ _ hnotD, hWR]
    exact hω.1
  · have hWX : W ω = embNull (X ω) := Set.piecewise_eq_of_notMem _ _ _ hω
    have hmemD : (S ω, W ω) ∈ Prod.snd ⁻¹' D := by
      change W ω ∈ Set.range embNull
      exact ⟨X ω, hWX.symm⟩
    dsimp only [g]
    rw [Set.piecewise_eq_of_mem _ _ _ hmemD]
    simp only [Function.comp_apply, hWX, hemb.leftInverse_invFun (X ω)]

/-! ### Constrained sequential and single-step representations -/

/-- Unconstrained sequential representation for constrained state-decision sequences: if
`X k ω ∈ C (S k ω)` for all `k, ω` and `U` is uniform on `[0, 1]` and independent of the joint
sequence `k ↦ (S k, X k)`, then for each `k` there exist a measurable map
`g k : Ω_S × unitInterval → Ω_X` and a uniform `[0, 1]` random variable `W k` independent of `S k`
and `σ(S k, X k, U)`-measurable such that `X k ω = g k (S k ω, W k ω) ∈ C (S k ω)` everywhere. -/
theorem exists_seq_eq_measurable_of_indep_uniform
    {Ω Ω_S Ω_X : Type*} [mΩ : MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    [mS : MeasurableSpace Ω_S] [mX : MeasurableSpace Ω_X] [StandardBorelSpace Ω_X]
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → Ω_X} {C : Ω_S → Set Ω_X} {U : Ω → unitInterval}
    (hS : ∀ k, Measurable (S k)) (hX : ∀ k, Measurable (X k))
    (hXC : ∀ k ω, X k ω ∈ C (S k ω))
    (hU : IsUniformUnitInterval U P)
    (hU_indep : ProbabilityTheory.IndepFun U (fun ω k ↦ (S k ω, X k ω)) P) :
    ∃ (g : ℕ → Ω_S × unitInterval → Ω_X) (W : ℕ → Ω → unitInterval),
      (∀ k, Measurable (g k)) ∧
      (∀ k, IsUniformUnitInterval (W k) P) ∧
      (∀ k, ProbabilityTheory.IndepFun (W k) (S k) P) ∧
      (∀ k, Measurable[mS.comap (S k) ⊔ mX.comap (X k) ⊔
        (inferInstance : MeasurableSpace unitInterval).comap U] (W k)) ∧
      (∀ k ω, X k ω = g k (S k ω, W k ω) ∧ g k (S k ω, W k ω) ∈ C (S k ω)) := by
  have hstep : ∀ k : ℕ, ∃ (gk : Ω_S × unitInterval → Ω_X) (Wk : Ω → unitInterval),
      Measurable gk ∧
      IsUniformUnitInterval Wk P ∧
      ProbabilityTheory.IndepFun Wk (S k) P ∧
      Measurable[mS.comap (S k) ⊔ mX.comap (X k) ⊔
        (inferInstance : MeasurableSpace unitInterval).comap U] Wk ∧
      (∀ ω : Ω, X k ω = gk (S k ω, Wk ω)) := fun k ↦
    exists_eq_measurable_of_indep_uniform P (hS k) (hX k) hU
      (hU_indep.comp measurable_id (measurable_pi_apply k))
  choose g W hg hW_unif hW_indep hW_sub hXW using hstep
  refine ⟨g, W, hg, hW_unif, hW_indep, hW_sub, fun k ω ↦ ⟨hXW k ω, ?_⟩⟩
  rw [← hXW k ω]
  exact hXC k ω

/-- Single-step constraint-enforcing upgrade: under `HasMeasurableChoice C` and
`IsMeasurableConstraintGraph C`, any measurable representation `X ω = g (S ω, W ω)` of a
`C`-feasible decision `X ω ∈ C (S ω)` can be replaced by a measurable kernel
`v : Ω_S × unitInterval → Ω_X` satisfying `v (s, r) ∈ C s` for **all** `(s, r)` while preserving
`X ω = v (S ω, W ω)` with the exact same randomization variable `W`. -/
theorem exists_single_policy_eq_of_eq_measurable
    {Ω Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    {S : Ω → Ω_S} {X : Ω → Ω_X} {C : Ω_S → Set Ω_X}
    {g : Ω_S × unitInterval → Ω_X} {W : Ω → unitInterval}
    (hC_choice : HasMeasurableChoice C) (hC_graph : IsMeasurableConstraintGraph C)
    (hg : Measurable g)
    (hX_eq : ∀ ω, X ω = g (S ω, W ω))
    (hXC : ∀ ω, X ω ∈ C (S ω)) :
    ∃ v : Ω_S × unitInterval → Ω_X,
      Measurable v ∧
      (∀ s r, v (s, r) ∈ C s) ∧
      (∀ ω, X ω = v (S ω, W ω)) := by
  classical
  obtain ⟨ψ, hψ_meas, hψ_mem⟩ := hasMeasurableChoice_iff.mp hC_choice
  let A : Set (Ω_S × unitInterval) := {p | g p ∈ C p.1}
  have hA : MeasurableSet A := hC_graph.measurableSet_mem measurable_fst hg
  let v : Ω_S × unitInterval → Ω_X := A.piecewise g (ψ ∘ Prod.fst)
  have hv : Measurable v := Measurable.piecewise hA hg (hψ_meas.comp measurable_fst)
  refine ⟨v, hv, fun s r ↦ ?_, fun ω ↦ ?_⟩
  · dsimp only [v]
    by_cases hsr : (s, r) ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hsr]
      exact hsr
    · rw [Set.piecewise_eq_of_notMem _ _ _ hsr]
      exact hψ_mem s
  · have hmem : (S ω, W ω) ∈ A := by
      change g (S ω, W ω) ∈ C (S ω)
      rw [← hX_eq ω]
      exact hXC ω
    dsimp only [v]
    rw [Set.piecewise_eq_of_mem _ _ _ hmem]
    exact hX_eq ω

/-- Sequential shared-`W` constraint-enforcing upgrade: under `HasMeasurableChoice C` and
`IsMeasurableConstraintGraph C`, any measurable functions `g : ℕ → Ω_S × unitInterval → Ω_X` and
random variables `W : ℕ → Ω → unitInterval` satisfying `X k ω = g k (S k ω, W k ω)` and
`X k ω ∈ C (S k ω)` admit measurable functions `v : ℕ → Ω_S × unitInterval → Ω_X` with
`v k (s, r) ∈ C s` for all `(s, r)` and `X k ω = v k (S k ω, W k ω)` for the **exact same**
sequence `W`. -/
theorem exists_policy_eq_of_eq_measurable
    {Ω Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → Ω_X} {C : Ω_S → Set Ω_X}
    {g : ℕ → Ω_S × unitInterval → Ω_X} {W : ℕ → Ω → unitInterval}
    (hC_choice : HasMeasurableChoice C) (hC_graph : IsMeasurableConstraintGraph C)
    (hg : ∀ k, Measurable (g k))
    (hX_eq : ∀ k ω, X k ω = g k (S k ω, W k ω))
    (hXC : ∀ k ω, X k ω ∈ C (S k ω)) :
    ∃ v : ℕ → Ω_S × unitInterval → Ω_X,
      (∀ k, Measurable (v k)) ∧
      (∀ k s r, v k (s, r) ∈ C s) ∧
      (∀ k ω, X k ω = v k (S k ω, W k ω)) := by
  choose v hv hvC hXv using fun k ↦
    exists_single_policy_eq_of_eq_measurable hC_choice hC_graph (hg k) (hX_eq k) (hXC k)
  exact ⟨v, hv, hvC, hXv⟩

/-- Combined sequential constrained Kallenberg representation: under `HasMeasurableChoice C` and
`IsMeasurableConstraintGraph C`, any constrained sequence `X k ω ∈ C (S k ω)` accompanied by an
independent uniform `[0, 1]` randomization variable `U` admits uniform `[0, 1]` random variables
`W k` independent of `S k` and `σ(S k, X k, U)`-measurable together with measurable maps `g k` and
constraint-satisfying measurable kernels `v k` (`∀ s r, v k (s, r) ∈ C s`) sharing the same `W k`
such that `X k ω = g k (S k ω, W k ω) = v k (S k ω, W k ω)` for every `k` and `ω`. -/
theorem exists_seq_policy_eq_of_indep_uniform
    {Ω Ω_S Ω_X : Type*} [mΩ : MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    [mS : MeasurableSpace Ω_S] [mX : MeasurableSpace Ω_X] [StandardBorelSpace Ω_X]
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → Ω_X} {C : Ω_S → Set Ω_X} {U : Ω → unitInterval}
    (hC_choice : HasMeasurableChoice C) (hC_graph : IsMeasurableConstraintGraph C)
    (hS : ∀ k, Measurable (S k)) (hX : ∀ k, Measurable (X k))
    (hXC : ∀ k ω, X k ω ∈ C (S k ω))
    (hU : IsUniformUnitInterval U P)
    (hU_indep : ProbabilityTheory.IndepFun U (fun ω k ↦ (S k ω, X k ω)) P) :
    ∃ (W : ℕ → Ω → unitInterval) (g v : ℕ → Ω_S × unitInterval → Ω_X),
      (∀ k, IsUniformUnitInterval (W k) P) ∧
      (∀ k, ProbabilityTheory.IndepFun (W k) (S k) P) ∧
      (∀ k, Measurable[mS.comap (S k) ⊔ mX.comap (X k) ⊔
        (inferInstance : MeasurableSpace unitInterval).comap U] (W k)) ∧
      (∀ k, Measurable (g k)) ∧
      (∀ k, Measurable (v k)) ∧
      (∀ k s r, v k (s, r) ∈ C s) ∧
      (∀ k ω, X k ω = g k (S k ω, W k ω) ∧ g k (S k ω, W k ω) ∈ C (S k ω)) ∧
      (∀ k ω, X k ω = v k (S k ω, W k ω)) := by
  obtain ⟨g, W, hg, hW_unif, hW_indep, hW_sub, hXg⟩ :=
    exists_seq_eq_measurable_of_indep_uniform P hS hX hXC hU hU_indep
  obtain ⟨v, hv, hvC, hXv⟩ :=
    exists_policy_eq_of_eq_measurable hC_choice hC_graph hg (fun k ω ↦ (hXg k ω).1) hXC
  exact ⟨W, g, v, hW_unif, hW_indep, hW_sub, hg, hv, hvC, hXg, hXv⟩

/-- Single-step constrained Kallenberg representation: under `HasMeasurableChoice C` and
`IsMeasurableConstraintGraph C`, if `X ω ∈ C (S ω)` for all `ω` and `U` is uniform on `[0, 1]`
and independent of `(S, X)`, then there exist a measurable kernel `v : Ω_S × unitInterval → Ω_X`
with `∀ s r, v (s, r) ∈ C s` and a uniform `[0, 1]` random variable `W` independent of `S` and
`σ(S, X, U)`-measurable such that `X ω = v (S ω, W ω)` for every `ω`. -/
theorem exists_single_policy_eq_of_indep_uniform
    {Ω Ω_S Ω_X : Type*} [mΩ : MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    [mS : MeasurableSpace Ω_S] [mX : MeasurableSpace Ω_X] [StandardBorelSpace Ω_X]
    {S : Ω → Ω_S} {X : Ω → Ω_X} {C : Ω_S → Set Ω_X} {U : Ω → unitInterval}
    (hC_choice : HasMeasurableChoice C) (hC_graph : IsMeasurableConstraintGraph C)
    (hS : Measurable S) (hX : Measurable X)
    (hXC : ∀ ω, X ω ∈ C (S ω))
    (hU : IsUniformUnitInterval U P)
    (hU_indep : ProbabilityTheory.IndepFun U (fun ω ↦ (S ω, X ω)) P) :
    ∃ (v : Ω_S × unitInterval → Ω_X) (W : Ω → unitInterval),
      Measurable v ∧
      (∀ s r, v (s, r) ∈ C s) ∧
      IsUniformUnitInterval W P ∧
      ProbabilityTheory.IndepFun W S P ∧
      Measurable[mS.comap S ⊔ mX.comap X ⊔
        (inferInstance : MeasurableSpace unitInterval).comap U] W ∧
      (∀ ω, X ω = v (S ω, W ω)) := by
  obtain ⟨g, W, hg, hW_unif, hW_indep, hW_sub, hXg⟩ :=
    exists_eq_measurable_of_indep_uniform P hS hX hU hU_indep
  obtain ⟨v, hv, hvC, hXv⟩ :=
    exists_single_policy_eq_of_eq_measurable hC_choice hC_graph hg hXg hXC
  exact ⟨v, W, hv, hvC, hW_unif, hW_indep, hW_sub, hXv⟩

/-! ### Concrete continuous-state benchmark instantiation -/

/-- Non-vacuous continuous-state benchmark for `exists_seq_policy_eq_of_indep_uniform`: on the
product space `(unitInterval × unitInterval, volume.prod volume)` with state `S k ω = ω.1`,
independent uniform randomization `U ω = ω.2`, state-dependent interval constraints
`C s = Set.Icc 0 (s : ℝ) ⊆ ℝ`, and decisions `X k ω = (ω.1 : ℝ) / (k + 1)`, all hypotheses of the
constrained Kallenberg representation hold jointly and produce everywhere constraint-satisfying
measurable kernels `v k` and uniform `[0, 1]` variables `W k` independent of `S k`. -/
theorem exists_seq_policy_eq_unitInterval_Icc :
    let P : MeasureTheory.Measure (unitInterval × unitInterval) :=
      (MeasureTheory.volume : MeasureTheory.Measure unitInterval).prod MeasureTheory.volume
    let S : ℕ → unitInterval × unitInterval → unitInterval := fun _ ω ↦ ω.1
    let X : ℕ → unitInterval × unitInterval → ℝ := fun k ω ↦ (ω.1 : ℝ) / ((k : ℝ) + 1)
    let C : unitInterval → Set ℝ := fun s ↦ Set.Icc 0 (s : ℝ)
    ∃ (W : ℕ → unitInterval × unitInterval → unitInterval)
      (v : ℕ → unitInterval × unitInterval → ℝ),
      (∀ k, IsUniformUnitInterval (W k) P) ∧
      (∀ k, ProbabilityTheory.IndepFun (W k) (S k) P) ∧
      (∀ k, Measurable (v k)) ∧
      (∀ k s r, v k (s, r) ∈ C s) ∧
      (∀ k ω, X k ω = v k (S k ω, W k ω)) := by
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let P : MeasureTheory.Measure (unitInterval × unitInterval) := μI.prod μI
  let S : ℕ → unitInterval × unitInterval → unitInterval := fun _ ω ↦ ω.1
  let X : ℕ → unitInterval × unitInterval → ℝ := fun k ω ↦ (ω.1 : ℝ) / ((k : ℝ) + 1)
  let C : unitInterval → Set ℝ := fun s ↦ Set.Icc 0 (s : ℝ)
  let U : unitInterval × unitInterval → unitInterval := Prod.snd
  have hC_choice : HasMeasurableChoice C :=
    hasMeasurableChoice_iff.mpr ⟨fun _ ↦ 0, measurable_const, fun s ↦ ⟨le_rfl, s.2.1⟩⟩
  have hC_graph : IsMeasurableConstraintGraph C := by
    rw [isMeasurableConstraintGraph_iff]
    have heq : {p : unitInterval × ℝ | p.2 ∈ C p.1} =
        {p : unitInterval × ℝ | 0 ≤ p.2} ∩ {p : unitInterval × ℝ | p.2 ≤ (p.1 : ℝ)} := by
      ext p
      rfl
    rw [heq]
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_subtype_coe.comp measurable_fst))
  have hS : ∀ k, Measurable (S k) := fun _ ↦ measurable_fst
  have hX : ∀ k, Measurable (X k) := fun _ ↦
    (measurable_subtype_coe.comp measurable_fst).div_const _
  have hXC : ∀ k ω, X k ω ∈ C (S k ω) := fun k ω ↦ by
    refine ⟨div_nonneg ω.1.2.1 (by positivity), ?_⟩
    exact div_le_self ω.1.2.1 (by linarith)
  have hU : IsUniformUnitInterval U P :=
    isUniformUnitInterval_iff.mpr
      ⟨measurable_snd, by simp [P, U, μI, MeasureTheory.Measure.map_snd_prod]⟩
  have hU_fst : ProbabilityTheory.IndepFun U Prod.fst P :=
    (ProbabilityTheory.indepFun_prod (μ := μI) (ν := μI) measurable_id measurable_id).symm
  let φ : unitInterval → (ℕ → unitInterval × ℝ) :=
    fun s k ↦ (s, (s : ℝ) / ((k : ℝ) + 1))
  have hφ : Measurable φ :=
    Measurable.of_eval fun k ↦ measurable_id.prodMk (measurable_subtype_coe.div_const _)
  have hU_indep : ProbabilityTheory.IndepFun U (fun ω k ↦ (S k ω, X k ω)) P :=
    hU_fst.comp measurable_id hφ
  obtain ⟨W, _, v, hW_unif, hW_indep, _, _, hv, hvC, _, hXv⟩ :=
    exists_seq_policy_eq_of_indep_uniform P hC_choice hC_graph hS hX hXC hU hU_indep
  exact ⟨W, v, hW_unif, hW_indep, hv, hvC, hXv⟩

end Papers.arxiv_2207_02345
