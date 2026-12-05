module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Zero-sum continuous-time
   Markov games with one-side stopping", arXiv:2208.03701, https://arxiv.org/abs/2208.03701.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_03701.PathSpace
public import Papers.arxiv_2208_03701.Zachrisson

import PaperLib.Probability.MarkovProcess.RateEvolution
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Probability.Process.Progressive

/-!
# Dynkin Martingale Problem and Optional Sampling

This module formalizes the martingale problem characterizing generated path probabilities and
optional sampling for the Dynkin operator process
(Sections 2 and 4 of Yurii Averboukh, *Zero-sum continuous-time Markov games with one-side
stopping*, `arXiv:2208.03701`, `th39_markov_stopping_e.tex`).

## Main declarations

- `Papers.«arxiv-2208.03701».clampToHorizon` and `clampToHorizon_of_mem`: projection of real
  times onto a compact interval `[t₀, T]`.
- `Papers.«arxiv-2208.03701».dynkinProcess` (`\label{proc:phi}`) and
  `Papers.«arxiv-2208.03701».IsGeneratedProbability` (Definition 2.5, `\label{def:probability}`):
  the Dynkin compensated process and generated path probability predicate on `CadlagPath S T t₀`.
- `Papers.«arxiv-2208.03701».integral_dynkinProcess_stopped_eq`: optional sampling identity
  `𝔼[M_τ] = φ(t₀, i₀)` for horizon stopping times.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

public section

namespace Papers.arxiv_2208_03701

/-! ### 1. Horizon Projection, Dynkin Process, and Generated Probabilities -/

section DynkinMartingale

/-- Orthogonal projection of `s : ℝ` onto the compact time horizon `[t₀, T]`. -/
@[expose] def clampToHorizon (t₀ T : ℝ) (ht₀ : t₀ ≤ T) (s : ℝ) : Set.Icc t₀ T :=
  ⟨max t₀ (min s T), ⟨le_max_left _ _, max_le ht₀ (min_le_right _ _)⟩⟩

/-- Definitional expansion of `clampToHorizon`. -/
theorem clampToHorizon_def (t₀ T : ℝ) (ht₀ : t₀ ≤ T) :
    clampToHorizon t₀ T ht₀ = fun s ↦
      ⟨max t₀ (min s T), ⟨le_max_left _ _, max_le ht₀ (min_le_right _ _)⟩⟩ := rfl

/-- Coercion of `clampToHorizon t₀ T ht₀ s` to `ℝ`. -/
@[simp] theorem clampToHorizon_coe (t₀ T : ℝ) (ht₀ : t₀ ≤ T) (s : ℝ) :
    (clampToHorizon t₀ T ht₀ s : ℝ) = max t₀ (min s T) := rfl

/-- When `s ∈ [t₀, T]`, `clampToHorizon t₀ T ht₀ s` equals `⟨s, hs⟩`. -/
@[simp] theorem clampToHorizon_of_mem {t₀ T : ℝ} {ht₀ : t₀ ≤ T} {s : ℝ} (hs : s ∈ Set.Icc t₀ T) :
    clampToHorizon t₀ T ht₀ s = ⟨s, hs⟩ := by
  ext; simp [min_eq_left hs.2, max_eq_right hs.1]

lemma continuous_clampToHorizon (t₀ T : ℝ) (ht₀ : t₀ ≤ T) :
    Continuous (clampToHorizon t₀ T ht₀) :=
  Continuous.subtype_mk (by fun_prop) _

/-- Pointwise generator integrand `∂_t φ(s, ω(s)) + ∑_j Q_{ω(s), j}(s, α_s, β_s) φ(s, j)` of
`dynkinProcess`. -/
@[expose] noncomputable def dynkinIntegrand {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) {t₀ T : ℝ}
    (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
    (β : Set.Icc t₀ T → CadlagPath S T t₀ → V) (φ : ℝ → S → ℝ) (ht₀ : t₀ ≤ T)
    (ω : CadlagPath S T t₀) (s : ℝ) : ℝ :=
  deriv (fun r ↦ φ r (ω (clampToHorizon t₀ T ht₀ s))) s +
    ∑ j : S, Q s (α (clampToHorizon t₀ T ht₀ s) ω)
      (β (clampToHorizon t₀ T ht₀ s) ω) (ω (clampToHorizon t₀ T ht₀ s)) j * φ s j

/-- Pointwise evaluation of `dynkinIntegrand`. -/
@[simp] theorem dynkinIntegrand_apply {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) {t₀ T : ℝ}
    (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
    (β : Set.Icc t₀ T → CadlagPath S T t₀ → V) (φ : ℝ → S → ℝ) (ht₀ : t₀ ≤ T)
    (ω : CadlagPath S T t₀) (s : ℝ) :
    dynkinIntegrand Q α β φ ht₀ ω s =
      deriv (fun r ↦ φ r (ω (clampToHorizon t₀ T ht₀ s))) s +
        ∑ j : S, Q s (α (clampToHorizon t₀ T ht₀ s) ω)
          (β (clampToHorizon t₀ T ht₀ s) ω) (ω (clampToHorizon t₀ T ht₀ s)) j * φ s j := rfl

/-- The Dynkin process associated with strategies `α, β` and test function `φ` on `[t₀, T]`
(`\label{proc:phi}` in `th39_markov_stopping_e.tex`). -/
@[expose] noncomputable def dynkinProcess {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) {t₀ T : ℝ}
    (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
    (β : Set.Icc t₀ T → CadlagPath S T t₀ → V) (φ : ℝ → S → ℝ) (ht₀ : t₀ ≤ T)
    (t : Set.Icc t₀ T) (ω : CadlagPath S T t₀) : ℝ :=
  φ t.1 (ω t) - ∫ s in t₀..t.1,
    (deriv (fun r ↦ φ r (ω (clampToHorizon t₀ T ht₀ s))) s +
      ∑ j : S, Q s (α (clampToHorizon t₀ T ht₀ s) ω)
        (β (clampToHorizon t₀ T ht₀ s) ω) (ω (clampToHorizon t₀ T ht₀ s)) j * φ s j)

/-- Pointwise evaluation of `dynkinProcess`. -/
@[simp] theorem dynkinProcess_apply {S U V : Type*} [Fintype S] (Q : ℝ → U → V → Matrix S S ℝ)
    {t₀ T : ℝ} (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
    (β : Set.Icc t₀ T → CadlagPath S T t₀ → V) (φ : ℝ → S → ℝ) (ht₀ : t₀ ≤ T)
    (t : Set.Icc t₀ T) (ω : CadlagPath S T t₀) :
    dynkinProcess Q α β φ ht₀ t ω =
      φ t.1 (ω t) - ∫ s in t₀..t.1,
        (deriv (fun r ↦ φ r (ω (clampToHorizon t₀ T ht₀ s))) s +
          ∑ j : S, Q s (α (clampToHorizon t₀ T ht₀ s) ω)
            (β (clampToHorizon t₀ T ht₀ s) ω) (ω (clampToHorizon t₀ T ht₀ s)) j * φ s j) := rfl

private lemma dynkinProcess_eq_sub_integrand {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) {t₀ T : ℝ}
    (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
    (β : Set.Icc t₀ T → CadlagPath S T t₀ → V) (φ : ℝ → S → ℝ) (ht₀ : t₀ ≤ T)
    (t : Set.Icc t₀ T) (ω : CadlagPath S T t₀) :
    dynkinProcess Q α β φ ht₀ t ω =
      φ t.1 (ω t) - ∫ s in t₀..t.1, dynkinIntegrand Q α β φ ht₀ ω s := rfl

/-- A probability measure `P` on `D([t₀, T], S)` is generated by `(α, β, t₀, i₀)` if `P` starts
at `i₀` almost surely and `dynkinProcess Q α β φ ht₀` is a `(P, 𝔽_{t₀})`-martingale for every
`φ ∈ AC` constant outside `[0, T]` (Definition 2.5, `\label{def:probability}`). -/
@[expose] def IsGeneratedProbability {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) (T t₀ : ℝ) (ht₀ : t₀ ≤ T)
    (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
    (β : Set.Icc t₀ T → CadlagPath S T t₀ → V) (i₀ : S)
    (P : MeasureTheory.Measure (CadlagPath S T t₀)) : Prop :=
  MeasureTheory.IsProbabilityMeasure P ∧
  P {ω : CadlagPath S T t₀ | ω ⟨t₀, Set.left_mem_Icc.mpr ht₀⟩ = i₀} = 1 ∧
  ∀ φ : ℝ → S → ℝ, IsACOnHorizon T φ → IsConstantOutsideHorizon T φ →
    MeasureTheory.Martingale (dynkinProcess Q α β φ ht₀) (pathFiltration S T t₀) P

/-- Unfolding `IsGeneratedProbability` for `simp`. -/
@[simp] theorem isGeneratedProbability_iff {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) (T t₀ : ℝ) (ht₀ : t₀ ≤ T)
    (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
    (β : Set.Icc t₀ T → CadlagPath S T t₀ → V) (i₀ : S)
    (P : MeasureTheory.Measure (CadlagPath S T t₀)) :
    IsGeneratedProbability Q T t₀ ht₀ α β i₀ P ↔
      MeasureTheory.IsProbabilityMeasure P ∧
      P {ω : CadlagPath S T t₀ | ω ⟨t₀, Set.left_mem_Icc.mpr ht₀⟩ = i₀} = 1 ∧
      ∀ φ : ℝ → S → ℝ, IsACOnHorizon T φ → IsConstantOutsideHorizon T φ →
        MeasureTheory.Martingale (dynkinProcess Q α β φ ht₀) (pathFiltration S T t₀) P :=
  Iff.rfl

private lemma finSupCompact_helper {ι α : Type*} [Finite ι] [Nonempty ι] [TopologicalSpace α]
    {s : Set α} (hs : IsCompact s) (hs_ne : s.Nonempty) {f : ι → α → ℝ}
    (hf : ∀ i, ContinuousOn (f i) s) :
    ∃ C ≥ 0, ∀ i, ∀ q ∈ s, |f i q| ≤ C := by
  classical
  let _ := Fintype.ofFinite ι
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ sSup ((fun q ↦ |f i q|) '' s)
  have hle i q hq : |f i q| ≤ C :=
    (le_csSup (hs.image_of_continuousOn (hf i).norm).bddAbove ⟨q, hq, rfl⟩).trans
      (Finset.le_sup' (f := fun j : ι ↦ sSup ((fun r ↦ |f j r|) '' s)) (Finset.mem_univ i))
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨q₀, hq₀⟩ := hs_ne
  exact ⟨C, (abs_nonneg _).trans (hle i₀ q₀ hq₀), hle⟩

lemma exists_bound_Q {S U V : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃ M_Q ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ u v i j, |Q t u v i j| ≤ M_Q := by
  obtain ⟨C, hC0, hCle⟩ := finSupCompact_helper
    (isCompact_Icc.prod (isCompact_univ.prod isCompact_univ))
    ((Set.nonempty_Icc.mpr hT).prod (Set.univ_nonempty.prod Set.univ_nonempty))
    (fun p : S × S ↦ hData.continuousOn_Q p.1 p.2)
  exact ⟨C, hC0, fun t ht u v i j ↦ hCle (i, j) (t, u, v) ⟨ht, trivial, trivial⟩⟩

lemma exists_bound_G {S : Type*} [Fintype S] [Nonempty S]
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃ M_g ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ i, |g t i| ≤ M_g := by
  obtain ⟨C, hC0, hCle⟩ := finSupCompact_helper isCompact_Icc (Set.nonempty_Icc.mpr hT)
    hData.continuousOn_g
  exact ⟨C, hC0, fun t ht i ↦ hCle i t ht⟩

lemma exists_bound_H {S U V : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃ M_h ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ i u v, |h t i u v| ≤ M_h := by
  obtain ⟨C, hC0, hCle⟩ := finSupCompact_helper
    (isCompact_Icc.prod (isCompact_univ.prod isCompact_univ))
    ((Set.nonempty_Icc.mpr hT).prod (Set.univ_nonempty.prod Set.univ_nonempty))
    hData.continuousOn_h
  exact ⟨C, hC0, fun t ht i u v ↦ hCle i (t, u, v) ⟨ht, trivial, trivial⟩⟩

lemma exists_bound_phi {S : Type*} [Finite S] [Nonempty S] {T : ℝ}
    (hT : 0 ≤ T) {φ : ℝ → S → ℝ} (hφ_ac : IsACOnHorizon T φ) :
    ∃ M_φ ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ i, |φ t i| ≤ M_φ := by
  obtain ⟨C, hC0, hCle⟩ := finSupCompact_helper isCompact_Icc (Set.nonempty_Icc.mpr hT)
    (fun i : S ↦ by simpa [uIcc_of_le hT] using (hφ_ac i).continuousOn)
  exact ⟨C, hC0, fun t ht i ↦ hCle i t ht⟩

private lemma measurable_path_apply {S : Type*} [Finite S]
    {t₀ T : ℝ} (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (ω : CadlagPath S T t₀) :
    @Measurable (Set.Icc t₀ T) S inferInstance ⊤ ω := by
  classical
  let _ := Fintype.ofFinite S
  let ℱc : MeasureTheory.Filtration ℝ≥0 (⊤ : MeasurableSpace Unit) :=
    MeasureTheory.Filtration.const ℝ≥0 ⊤ le_top
  let X : ℝ≥0 → Unit → ℝ := fun r _ ↦ stateToReal (ω (clampToHorizon t₀ T ht₀T r))
  have hX_adapt : MeasureTheory.Adapted ℱc X := fun _ _ _ ↦ trivial
  have hX_rc : ∀ u : Unit, IsRightContinuous (fun r : ℝ≥0 ↦ X r u) := by
    intro _
    have hcomp := isCadlag_comp_strictMono_continuous (tZ := ⊥) (f := ω) ω.cadlag
      (fun _ _ h ↦ h) (by fun_prop)
    have hrc_path : IsRightContinuous (fun s : Set.Icc t₀ T ↦ stateToReal (ω s)) :=
      (isCadlag_discrete_comp hcomp stateToReal).1
    intro r
    have hmono : Monotone (fun x : ℝ≥0 ↦ clampToHorizon t₀ T ht₀T (x : ℝ)) := fun _ _ hxy ↦
      max_le_max_left t₀ (min_le_min_right T (NNReal.coe_le_coe.mpr hxy))
    have hcont : Continuous (fun x : ℝ≥0 ↦ clampToHorizon t₀ T ht₀T (x : ℝ)) :=
      (continuous_clampToHorizon t₀ T ht₀T).comp continuous_subtype_val
    exact Filter.Tendsto.comp (g := fun s : Set.Icc t₀ T ↦ stateToReal (ω s))
      (continuousWithinAt_Ioi_iff_Ici.mp (hrc_path (clampToHorizon t₀ T ht₀T r)))
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hcont.continuousAt.continuousWithinAt
        (eventually_nhdsWithin_of_forall fun _ h ↦ hmono (le_of_lt h)))
  have hX_prog := hX_adapt.isProgressive_of_isRightContinuous hX_rc
  let Tnn : ℝ≥0 := Real.toNNReal T
  let embed : Set.Icc t₀ T → Set.Iic Tnn × Unit := fun s ↦
    (⟨Real.toNNReal s.1, Real.toNNReal_le_toNNReal s.2.2⟩, ())
  have hembed : Measurable embed :=
    Measurable.prodMk (Measurable.subtype_mk
      (measurable_real_toNNReal.comp measurable_subtype_coe)) measurable_const
  have hfun_eq : (fun p : Set.Iic Tnn × Unit ↦ X p.1.1 p.2) ∘ embed =
      fun s : Set.Icc t₀ T ↦ stateToReal (ω s) := by
    ext s; simp [X, embed, Real.coe_toNNReal s.1 (ht₀₀.trans s.2.1)]
  have hcomp : Measurable (fun s : Set.Icc t₀ T ↦ stateToReal (ω s)) :=
    hfun_eq ▸ (hX_prog Tnn).comp hembed
  intro A _
  have hpre : ω ⁻¹' A = (fun s : Set.Icc t₀ T ↦ stateToReal (ω s)) ⁻¹' (stateToReal '' A) := by
    ext s; simp [stateToReal_injective.mem_set_image]
  rw [hpre]
  exact hcomp (Set.toFinite _).isClosed.measurableSet

private lemma measurable_memoryStrategy_eval {S U : Type*} [Fintype S]
    [MeasurableSpace U] {T t₀ : ℝ} (ht₀T : t₀ ≤ T)
    {α : Set.Icc t₀ T → CadlagPath S T t₀ → U} (hα : IsMemoryStrategy S U T t₀ α)
    (ω : CadlagPath S T t₀) :
    Measurable (fun s : ℝ ↦ α (clampToHorizon t₀ T ht₀T s) ω) := by
  let tT : Set.Icc t₀ T := ⟨T, Set.right_mem_Icc.mpr ht₀T⟩
  let embed : Set.Icc t₀ T → Set.Iic tT × CadlagPath S T t₀ := fun s ↦ (⟨s, s.2.2⟩, ω)
  have hembed : @Measurable (Set.Icc t₀ T) (Set.Iic tT × CadlagPath S T t₀)
      Subtype.instMeasurableSpace
      (Subtype.instMeasurableSpace.prod (pathFiltration S T t₀ tT)) embed :=
    Measurable.prodMk (Measurable.subtype_mk measurable_id) measurable_const
  exact ((hα tT).comp hembed).comp (continuous_clampToHorizon t₀ T ht₀T).measurable

lemma intervalIntegrable_dynkinIntegrand {S U V : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T t₀ : ℝ}
    (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T)
    {α : Set.Icc t₀ T → CadlagPath S T t₀ → U} (hα : IsMemoryStrategy S U T t₀ α)
    {β : Set.Icc t₀ T → CadlagPath S T t₀ → V} (hβ : IsMemoryStrategy S V T t₀ β)
    {φ : ℝ → S → ℝ} (hφ_ac : IsACOnHorizon T φ) (ω : CadlagPath S T t₀) :
    IntervalIntegrable (dynkinIntegrand Q α β φ ht₀T ω) volume t₀ T := by
  classical
  have hT : 0 ≤ T := ht₀₀.trans ht₀T
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T]
  let _ : MeasurableSpace S := ⊤
  have hω_meas : Measurable (fun s : ℝ ↦ ω (clampToHorizon t₀ T ht₀T s)) :=
    (measurable_path_apply ht₀₀ ht₀T ω).comp (continuous_clampToHorizon t₀ T ht₀T).measurable
  have hderiv_eq : (fun s : ℝ ↦ deriv (fun r ↦ φ r (ω (clampToHorizon t₀ T ht₀T s))) s) =
      fun s : ℝ ↦ ∑ i : S, if ω (clampToHorizon t₀ T ht₀T s) = i then
        deriv (fun r ↦ φ r i) s else 0 := by ext s; simp
  have hderiv_int : IntegrableOn
      (fun s : ℝ ↦ deriv (fun r ↦ φ r (ω (clampToHorizon t₀ T ht₀T s))) s) (Set.Icc t₀ T) := by
    rw [hderiv_eq]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hi_int : IntegrableOn (fun s ↦ deriv (fun r ↦ φ r i) s) (Set.Icc t₀ T) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
        (hφ_ac i).intervalIntegrable_deriv).mono_set (Set.Icc_subset_Icc_left ht₀₀)
    refine hi_int.norm.mono' ((measurable_deriv _).ite
      (hω_meas (show MeasurableSet[⊤] ({i} : Set S) from trivial))
      measurable_const).aestronglyMeasurable ?_
    filter_upwards with s
    by_cases hs : ω (clampToHorizon t₀ T ht₀T s) = i <;> simp [hs]
  obtain ⟨M_Q, hMQ0, hMQ⟩ := exists_bound_Q hT hData
  obtain ⟨M_φ, _, hMφ⟩ := exists_bound_phi hT hφ_ac
  have hα_meas := measurable_memoryStrategy_eval ht₀T hα ω
  have hβ_meas := measurable_memoryStrategy_eval ht₀T hβ ω
  have hgen_int : IntegrableOn (fun s : ℝ ↦
      ∑ j : S, Q s (α (clampToHorizon t₀ T ht₀T s) ω)
        (β (clampToHorizon t₀ T ht₀T s) ω) (ω (clampToHorizon t₀ T ht₀T s)) j * φ s j)
      (Set.Icc t₀ T) := by
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hφj_cont : ContinuousOn (fun s ↦ φ s j) (Set.Icc t₀ T) :=
      ((by simpa [uIcc_of_le hT] using (hφ_ac j).continuousOn) :
        ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)).mono (Set.Icc_subset_Icc_left ht₀₀)
    have hQ_meas : Measurable (fun s : ℝ ↦
        Q (clampToHorizon 0 T hT s).1 (α (clampToHorizon t₀ T ht₀T s) ω)
          (β (clampToHorizon t₀ T ht₀T s) ω) (ω (clampToHorizon t₀ T ht₀T s)) j) := by
      have hsub (i : S) : Measurable (fun s : ℝ ↦
          Q (clampToHorizon 0 T hT s).1 (α (clampToHorizon t₀ T ht₀T s) ω)
            (β (clampToHorizon t₀ T ht₀T s) ω) i j) :=
        ((hData.continuousOn_Q i j).comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
          fun q ↦ ⟨q.1.2, trivial, trivial⟩).measurable.comp
          ((continuous_clampToHorizon 0 T hT).measurable.prodMk (hα_meas.prodMk hβ_meas))
      have heq_sum : (fun s : ℝ ↦
          Q (clampToHorizon 0 T hT s).1 (α (clampToHorizon t₀ T ht₀T s) ω)
            (β (clampToHorizon t₀ T ht₀T s) ω) (ω (clampToHorizon t₀ T ht₀T s)) j) =
          fun s : ℝ ↦ ∑ i : S, if ω (clampToHorizon t₀ T ht₀T s) = i then
            Q (clampToHorizon 0 T hT s).1 (α (clampToHorizon t₀ T ht₀T s) ω)
              (β (clampToHorizon t₀ T ht₀T s) ω) i j else 0 := by ext s; simp
      rw [heq_sum]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (hsub i).ite (hω_meas (show MeasurableSet[⊤] ({i} : Set S) from trivial)) measurable_const
    have hae_meas : AEStronglyMeasurable (fun s : ℝ ↦
        Q s (α (clampToHorizon t₀ T ht₀T s) ω)
          (β (clampToHorizon t₀ T ht₀T s) ω) (ω (clampToHorizon t₀ T ht₀T s)) j * φ s j)
        (volume.restrict (Set.Icc t₀ T)) := by
      refine (hQ_meas.aestronglyMeasurable.mul
        (hφj_cont.aestronglyMeasurable measurableSet_Icc)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hcl0 : (clampToHorizon 0 T hT s).1 = s :=
        congrArg Subtype.val (clampToHorizon_of_mem ⟨ht₀₀.trans hs.1, hs.2⟩)
      simp only [Pi.mul_apply, hcl0]
    refine (integrableOn_const (C := M_Q * M_φ) (hs := measure_Icc_lt_top.ne)).mono' hae_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs0 : s ∈ Set.Icc 0 T := ⟨ht₀₀.trans hs.1, hs.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMQ s hs0 _ _ _ _) (hMφ s hs0 j) (abs_nonneg _) hMQ0
  exact hderiv_int.add hgen_int

private lemma isRightContinuous_dynkinProcess {S U V : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T t₀ : ℝ}
    (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T)
    {α : Set.Icc t₀ T → CadlagPath S T t₀ → U} (hα : IsMemoryStrategy S U T t₀ α)
    {β : Set.Icc t₀ T → CadlagPath S T t₀ → V} (hβ : IsMemoryStrategy S V T t₀ β)
    {φ : ℝ → S → ℝ} (hφ_ac : IsACOnHorizon T φ) (ω : CadlagPath S T t₀) :
    IsRightContinuous (fun t : Set.Icc t₀ T ↦ dynkinProcess Q α β φ ht₀T t ω) := by
  have hT : 0 ≤ T := ht₀₀.trans ht₀T
  have hint := intervalIntegrable_dynkinIntegrand ht₀₀ ht₀T hData hα hβ hφ_ac ω
  have hcont_Icc : ContinuousOn (fun x : ℝ ↦ ∫ s in t₀..x, dynkinIntegrand Q α β φ ht₀T ω s)
      (Set.Icc t₀ T) :=
    (intervalIntegral.continuousOn_primitive_Icc
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T).mp hint)).congr fun x hx ↦ by
      rw [intervalIntegral.integral_of_le hx.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hint_cont : Continuous (fun t : Set.Icc t₀ T ↦
      ∫ s in t₀..t.1, dynkinIntegrand Q α β φ ht₀T ω s) :=
    hcont_Icc.comp_continuous continuous_subtype_val fun t ↦ t.2
  let _ : TopologicalSpace S := ⊥
  intro t
  simp_rw [dynkinProcess_eq_sub_integrand]
  refine Filter.Tendsto.sub ?_ hint_cont.continuousAt.continuousWithinAt
  have hω_rc : ∀ᶠ s in 𝓝[>] t, ω s = ω t := by
    change ({ω t} : Set S) ∈ Filter.map (⇑ω) (𝓝[>] t)
    exact ω.cadlag.1 t (@IsOpen.mem_nhds S ⊥ _ ({ω t} : Set S) trivial rfl)
  have hφ_cont : Continuous (fun s : Set.Icc t₀ T ↦ φ s.1 (ω t)) :=
    ((by simpa [uIcc_of_le hT] using (hφ_ac (ω t)).continuousOn) :
      ContinuousOn (fun r ↦ φ r (ω t)) (Set.Icc 0 T)).comp_continuous
      continuous_subtype_val fun s ↦ ⟨ht₀₀.trans s.2.1, s.2.2⟩
  exact hφ_cont.continuousAt.continuousWithinAt.congr' (hω_rc.mono fun s hs ↦ by simp [hs])

private lemma uIcc_subset_uIcc_right {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Set.uIcc a b ⊆ Set.uIcc a c := by
  rw [uIcc_of_le hab, uIcc_of_le (hab.trans hbc)]
  exact Set.Icc_subset_Icc_right hbc

lemma abs_dynkinProcess_le {S U V : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T t₀ : ℝ}
    (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T)
    {α : Set.Icc t₀ T → CadlagPath S T t₀ → U} (hα : IsMemoryStrategy S U T t₀ α)
    {β : Set.Icc t₀ T → CadlagPath S T t₀ → V} (hβ : IsMemoryStrategy S V T t₀ β)
    {φ : ℝ → S → ℝ} (hφ_ac : IsACOnHorizon T φ) :
    ∃ C : ℝ, ∀ (t : Set.Icc t₀ T) (ω : CadlagPath S T t₀),
      |dynkinProcess Q α β φ ht₀T t ω| ≤ C := by
  have hT : 0 ≤ T := ht₀₀.trans ht₀T
  obtain ⟨M_Q, hMQ0, hMQ⟩ := exists_bound_Q hT hData
  obtain ⟨M_φ, _, hMφ⟩ := exists_bound_phi hT hφ_ac
  let D_int : ℝ := ∑ i : S, ∫ s in t₀..T, |deriv (fun r ↦ φ r i) s|
  refine ⟨M_φ + D_int + (T - t₀) * ((Fintype.card S : ℝ) * M_Q * M_φ), fun t ω ↦ ?_⟩
  rw [dynkinProcess_eq_sub_integrand]
  refine (abs_sub _ _).trans ?_
  have ht0 : t.1 ∈ Set.Icc 0 T := ⟨ht₀₀.trans t.2.1, t.2.2⟩
  have hsub_t := uIcc_subset_uIcc_right t.2.1 t.2.2
  have hint_t := (intervalIntegrable_dynkinIntegrand ht₀₀ ht₀T hData hα hβ hφ_ac ω).mono_set hsub_t
  have hderiv_norm_int (i : S) :
      IntervalIntegrable (fun s : ℝ ↦ |deriv (fun r ↦ φ r i) s|) volume t₀ T :=
    (hφ_ac i).intervalIntegrable_deriv.norm.mono_set (by
      rw [uIcc_of_le ht₀T, uIcc_of_le hT]; exact Set.Icc_subset_Icc_left ht₀₀)
  have hsum_deriv_int : IntervalIntegrable
      (fun s : ℝ ↦ ∑ i : S, |deriv (fun r ↦ φ r i) s|) volume t₀ T := by
    have h1 := IntervalIntegrable.sum Finset.univ fun i _ ↦ hderiv_norm_int i
    exact ⟨h1.1.congr_fun (fun s _ ↦ Finset.sum_apply s Finset.univ _) measurableSet_Ioc,
      h1.2.congr_fun (fun s _ ↦ Finset.sum_apply s Finset.univ _) measurableSet_Ioc⟩
  have hdom_int := (hsum_deriv_int.add
    (intervalIntegrable_const (c := (Fintype.card S : ℝ) * M_Q * M_φ))).mono_set hsub_t
  have habs_int : |∫ s in t₀..t.1, dynkinIntegrand Q α β φ ht₀T ω s| ≤
      ∫ s in t₀..t.1, ((∑ i : S, |deriv (fun r ↦ φ r i) s|) +
        (Fintype.card S : ℝ) * M_Q * M_φ) := by
    refine (intervalIntegral.abs_integral_le_integral_abs t.2.1).trans
      (intervalIntegral.integral_mono_on t.2.1 hint_t.abs hdom_int fun s hs ↦ ?_)
    have hs0 : s ∈ Set.Icc 0 T := ⟨ht₀₀.trans hs.1, hs.2.trans t.2.2⟩
    refine (abs_add_le _ _).trans (add_le_add
      (Finset.single_le_sum (f := fun i : S ↦ |deriv (fun r ↦ φ r i) s|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ _)) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.univ,
        |Q s (α (clampToHorizon t₀ T ht₀T s) ω) (β (clampToHorizon t₀ T ht₀T s) ω)
          (ω (clampToHorizon t₀ T ht₀T s)) j * φ s j| ≤ M_Q * M_φ := fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hMQ s hs0 _ _ _ _) (hMφ s hs0 j) (abs_nonneg _) hMQ0
    exact (Finset.sum_le_sum hterm).trans_eq
      (by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])
  have hdom_eval : ∫ s in t₀..t.1, ((∑ i : S, |deriv (fun r ↦ φ r i) s|) +
      (Fintype.card S : ℝ) * M_Q * M_φ) ≤
      D_int + (T - t₀) * ((Fintype.card S : ℝ) * M_Q * M_φ) := by
    rw [intervalIntegral.integral_add (hsum_deriv_int.mono_set hsub_t) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (sub_le_sub_right t.2.2 t₀) (by positivity))
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hderiv_norm_int i).mono_set hsub_t]
    exact Finset.sum_le_sum fun i _ ↦ intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (hderiv_norm_int i)
  linarith [hMφ t.1 ht0 (ω t)]

/-- **Dynkin Optional Sampling Identity**: for any generated probability `P`, test function
`φ ∈ AC`, and horizon stopping time `τ ∈ 𝒯_{t₀}`, `𝔼_P[M_τ] = φ(t₀, i₀)`
(Section 4, `th39_markov_stopping_e.tex`). -/
theorem integral_dynkinProcess_stopped_eq {S U V : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T t₀ : ℝ}
    (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T)
    {α : Set.Icc t₀ T → CadlagPath S T t₀ → U} (hα : IsMemoryStrategy S U T t₀ α)
    {β : Set.Icc t₀ T → CadlagPath S T t₀ → V} (hβ : IsMemoryStrategy S V T t₀ β)
    {i₀ : S} {P : MeasureTheory.Measure (CadlagPath S T t₀)}
    (hP : IsGeneratedProbability Q T t₀ ht₀T α β i₀ P)
    {φ : ℝ → S → ℝ} (hφ_ac : IsACOnHorizon T φ) (hφ_const : IsConstantOutsideHorizon T φ)
    {τ : CadlagPath S T t₀ → Set.Icc t₀ T} (hτ : IsHorizonStoppingTime S T t₀ τ) :
    ∫ ω, dynkinProcess Q α β φ ht₀T (τ ω) ω ∂P = φ t₀ i₀ := by
  let _ : MeasureTheory.IsProbabilityMeasure P := hP.1
  obtain ⟨C, hC⟩ := abs_dynkinProcess_le ht₀₀ ht₀T hData hα hβ hφ_ac
  rw [integral_stoppedValue_eq_of_isRightContinuous_of_bdd ht₀T (hP.2.2 φ hφ_ac hφ_const)
    (isRightContinuous_dynkinProcess ht₀₀ ht₀T hData hα hβ hφ_ac) hC hτ]
  have hae_init : ∀ᵐ ω ∂P,
      dynkinProcess Q α β φ ht₀T ⟨t₀, Set.left_mem_Icc.mpr ht₀T⟩ ω = φ t₀ i₀ := by
    have hae0 : ∀ᵐ ω ∂P, ω ⟨t₀, Set.left_mem_Icc.mpr ht₀T⟩ = i₀ := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff (measurable_evalPath_top
        ⟨t₀, Set.left_mem_Icc.mpr ht₀T⟩ (show MeasurableSet[⊤] ({i₀} : Set S) from trivial))).mpr
        hP.2.1
    filter_upwards [hae0] with ω hω
    simp [dynkinProcess_apply, hω]
  rw [integral_congr_ae hae_init, integral_const, probReal_univ, one_smul]

end DynkinMartingale

end Papers.arxiv_2208_03701

