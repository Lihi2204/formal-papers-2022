module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.Randomization
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2210_01516.ExchangeableRank
public import Papers.arxiv_2210_01516.Preliminaries

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.Probability.Kernel.ConditionalRandomization

/-!
# Conditional Randomisation $p$-Value Validity under Conditional Independence

This module formalizes, under standard Lean axioms, the finite-sample Conditional Randomisation
(CR) resampling probability measure, joint law $(S_0, S_1^*, \dots, S_B^*)$, $(B + 1)$-fold
exchangeability under conditional independence, exact Type-I error validity of CR resampling
$p$-values in both discrete PMF and general standard Borel `ProbabilityTheory.CondIndepFun`
settings, and a concrete non-vacuity witness on non-degenerate binary triples.

## Main declarations

* `Papers.arxiv_2210_01516.crResampleMeasure`,
  `Papers.arxiv_2210_01516.crResampleMeasure_singleton`: product CR resampling measure given
  a conditional PMF family $\kappa : \mathcal{Z} \to \mathrm{PMF}(\mathcal{X})$.
* `Papers.arxiv_2210_01516.crJointMeasure`,
  `Papers.arxiv_2210_01516.isExchangeable_crJointMeasure`,
  `Papers.arxiv_2210_01516.measureReal_resampledPValue_crJointMeasure_le`: joint CR law,
  $(B + 1)$-exchangeability, and Type-I error bound when $\kappa_z = p_{X \mid Z = z}$.
* `Papers.arxiv_2210_01516.isExchangeable_cr_of_condIndepFun`,
  `Papers.arxiv_2210_01516.measureReal_resampledPValue_cr_le_of_condIndepFun`,
  `Papers.arxiv_2210_01516.measureReal_resampledPValue_cr_sample_le`: general standard Borel
  $(B + 1)$-exchangeability and $p$-value validity under `ProbabilityTheory.CondIndepFun`.
* `Papers.arxiv_2210_01516.exists_nondegenerate_condIndepPMF`: non-vacuity witness satisfying
  positivity, conditional independence, and CR conditional-kernel matching.

## Source correspondence

In `Resampling_CMI_revised.tex` (`arXiv:2210.01516v2`):
* Section 3.2 `\label{CR scenario}` (lines 338–343): `crResampleMeasure`, `crJointMeasure`,
  `isExchangeable_crJointMeasure`, `measureReal_resampledPValue_crJointMeasure_le`,
  `isExchangeable_cr_of_condIndepFun`, `measureReal_resampledPValue_cr_le_of_condIndepFun`,
  `measureReal_resampledPValue_cr_sample_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2210_01516
open scoped Papers.arxiv_2210_01516

section ConditionalRandomisationValidity

private lemma pi_toMeasure_singleton {n : ℕ} {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) (s : Fin n → α) :
    (Measure.pi fun _ : Fin n ↦ p.toMeasure) {s} = ∏ i : Fin n, p (s i) := by
  rw [show ({s} : Set (Fin n → α)) = Set.univ.pi fun i ↦ {s i} by ext; simp [funext_iff],
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦
    p.toMeasure_apply_singleton (s i) (measurableSet_singleton (s i))

private lemma compProd_ofFunOfCountable_pi_singleton {α : Type*}
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (μ : Measure α) [SFinite μ] (B : ℕ) (ν : α → Measure α) [∀ a, IsProbabilityMeasure (ν a)]
    (s₀ : α) (sStar : Fin B → α) :
    (μ.compProd (ProbabilityTheory.Kernel.ofFunOfCountable
      fun a ↦ Measure.pi fun _ : Fin B ↦ ν a)) {(s₀, sStar)} =
      μ {s₀} * ∏ b : Fin B, ν s₀ {sStar b} := by
  have : ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.ofFunOfCountable
      fun a ↦ Measure.pi fun _ : Fin B ↦ ν a) :=
    ⟨fun a ↦ by change IsProbabilityMeasure (Measure.pi fun _ : Fin B ↦ ν a); infer_instance⟩
  rw [show ({(s₀, sStar)} : Set (α × (Fin B → α))) = {s₀} ×ˢ {sStar} by ext ⟨_, _⟩; simp,
    Measure.compProd_apply_prod (measurableSet_singleton s₀) (measurableSet_singleton sStar),
    lintegral_singleton]
  change (Measure.pi fun _ : Fin B ↦ ν s₀) {sStar} * μ {s₀} = _
  rw [show ({sStar} : Set (Fin B → α)) = Set.univ.pi fun b ↦ {sStar b} by ext; simp [funext_iff],
    Measure.pi_pi, mul_comm]

private lemma preimage_cons_comp_perm_singleton {α : Type*} {B : ℕ}
    (σ : Equiv.Perm (Fin (B + 1))) (w : Fin (B + 1) → α) :
    (fun (q : α × (Fin B → α)) (j : Fin (B + 1)) ↦ (Fin.cons q.1 q.2 : Fin (B + 1) → α) (σ j)) ⁻¹'
        {w} =
      {(w (σ⁻¹ 0), fun b : Fin B ↦ w (σ⁻¹ b.succ))} := by
  ext ⟨s₀, sStar⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨by simpa using h (σ⁻¹ 0), fun b ↦ by simpa using h (σ⁻¹ b.succ)⟩,
    fun ⟨h0, hb⟩ j ↦ ?_⟩
  suffices ∀ k : Fin (B + 1), (Fin.cons s₀ sStar : Fin (B + 1) → α) k = w (σ⁻¹ k) by
    simpa using this (σ j)
  exact Fin.cases h0 hb

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  have : IsEmpty Ω := not_nonempty_iff.mp h
  exact (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
    (by simpa [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)] using measure_univ (μ := P))

/-- Conditional Randomisation (CR) resampling measure given a conditional kernel family
$\kappa : \mathcal{Z} \to \mathrm{PMF}(\mathcal{X})$ and a fixed sample
`sample : Fin n → 𝒳 × 𝒴 × 𝒵`. -/
def crResampleMeasure {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    (κ : 𝒵 → PMF 𝒳) (sample : Fin n → 𝒳 × 𝒴 × 𝒵) : Measure (Fin n → 𝒳 × 𝒴 × 𝒵) :=
  Measure.pi fun i : Fin n ↦
    ((κ (sample i).2.2).map fun x ↦ (x, (sample i).2.1, (sample i).2.2)).toMeasure

/-- Definitional formula for `crResampleMeasure`. -/
theorem crResampleMeasure_def {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    (κ : 𝒵 → PMF 𝒳) (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    crResampleMeasure κ sample =
      Measure.pi fun i : Fin n ↦
        ((κ (sample i).2.2).map fun x ↦ (x, (sample i).2.1, (sample i).2.2)).toMeasure := by
  rfl

/-- For any conditional PMF family $\kappa$ and fixed sample, `crResampleMeasure κ sample` is a
probability measure. -/
scoped instance instIsProbabilityMeasureCrResampleMeasure {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    (κ : 𝒵 → PMF 𝒳) (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    IsProbabilityMeasure (crResampleMeasure κ sample) := by
  rw [crResampleMeasure_def]
  infer_instance

/-- Singleton mass of `crResampleMeasure κ sample` in `ℝ≥0∞`. -/
theorem crResampleMeasure_singleton {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵]
    (κ : 𝒵 → PMF 𝒳) (sample s' : Fin n → 𝒳 × 𝒴 × 𝒵) :
    crResampleMeasure κ sample {s'} =
      (by classical
          exact if ∀ i : Fin n, (s' i).2 = (sample i).2 then
            ∏ i : Fin n, κ (sample i).2.2 (s' i).1 else 0) := by
  classical
  rw [crResampleMeasure_def,
    show ({s'} : Set (Fin n → 𝒳 × 𝒴 × 𝒵)) = Set.univ.pi fun i ↦ {s' i} by ext; simp [funext_iff],
    Measure.pi_pi]
  have hcoord (i : Fin n) :
      ((κ (sample i).2.2).map fun x ↦ (x, (sample i).2.1, (sample i).2.2)).toMeasure {s' i} =
        if (s' i).2 = (sample i).2 then κ (sample i).2.2 (s' i).1 else 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply]
    rcases s' i with ⟨x', y', z'⟩
    rcases sample i with ⟨x, y, z⟩
    dsimp only
    by_cases hyz : (y', z') = (y, z)
    · injection hyz with hy hz
      subst hy hz
      simp
    · have hne : ∀ a : 𝒳, (x', y', z') ≠ (a, y, z) := fun a heq ↦
        hyz (Prod.ext (congrArg (Prod.fst ∘ Prod.snd) heq)
          (congrArg (Prod.snd ∘ Prod.snd) heq))
      simp [hne, hyz]
  simp_rw [hcoord]
  split_ifs with hall
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [hall i]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Joint law of the original i.i.d. sample $S_0 \sim p^{\otimes n}$ and $B$ conditionally
independent CR resampled samples $(S_1^*, \dots, S_B^*) \mid S_0 \sim
\mathrm{crResampleMeasure}(\kappa, S_0)^{\otimes B}$. -/
def crJointMeasure {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [Countable 𝒳] [Countable 𝒴] [Countable 𝒵]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵]
    (n B : ℕ) (p : PMF (𝒳 × 𝒴 × 𝒵)) (κ : 𝒵 → PMF 𝒳) :
    Measure ((Fin n → 𝒳 × 𝒴 × 𝒵) × (Fin B → Fin n → 𝒳 × 𝒴 × 𝒵)) :=
  (Measure.pi fun _ : Fin n ↦ p.toMeasure).compProd
    (ProbabilityTheory.Kernel.ofFunOfCountable
      fun s₀ : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ Measure.pi fun _ : Fin B ↦ crResampleMeasure κ s₀)

/-- Definitional formula for `crJointMeasure`. -/
theorem crJointMeasure_def {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [Countable 𝒳] [Countable 𝒴] [Countable 𝒵]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵]
    (n B : ℕ) (p : PMF (𝒳 × 𝒴 × 𝒵)) (κ : 𝒵 → PMF 𝒳) :
    crJointMeasure n B p κ =
      (Measure.pi fun _ : Fin n ↦ p.toMeasure).compProd
        (ProbabilityTheory.Kernel.ofFunOfCountable
          fun s₀ : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ Measure.pi fun _ : Fin B ↦ crResampleMeasure κ s₀) := by
  rfl

/-- `crJointMeasure n B p κ` is a probability measure. -/
scoped instance instIsProbabilityMeasureCrJointMeasure {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [Countable 𝒳] [Countable 𝒴] [Countable 𝒵]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵]
    (n B : ℕ) (p : PMF (𝒳 × 𝒴 × 𝒵)) (κ : 𝒵 → PMF 𝒳) :
    IsProbabilityMeasure (crJointMeasure n B p κ) := by
  have : ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.ofFunOfCountable
      fun s₀ : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ Measure.pi fun _ : Fin B ↦ crResampleMeasure κ s₀) :=
    ⟨fun s₀ ↦ by
      change IsProbabilityMeasure (Measure.pi fun _ : Fin B ↦ crResampleMeasure κ s₀)
      infer_instance⟩
  rw [crJointMeasure_def]
  infer_instance

/-- Under conditional independence `IsCondIndepPMF p` and exact conditional distribution matching
$\kappa_z(x) = p_{X, Z}(x, z) / p_Z(z)$ whenever $p_Z(z) > 0$, the $(B + 1)$-tuple
`(S₀, S₁*, ..., S_B*)` is exchangeable under `crJointMeasure n B p κ`. -/
theorem isExchangeable_crJointMeasure {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [Countable 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (n B : ℕ) {p : PMF (𝒳 × 𝒴 × 𝒵)} {κ : 𝒵 → PMF 𝒳} (hci : IsCondIndepPMF p)
    (hκ : ∀ z : 𝒵, 0 < (∑ x' : 𝒳, ∑ y' : 𝒴, (p (x', y', z)).toReal) →
      ∀ x : 𝒳, (κ z x).toReal =
        (∑ y' : 𝒴, (p (x, y', z)).toReal) /
          (∑ x' : 𝒳, ∑ y' : 𝒴, (p (x', y', z)).toReal)) :
    ProbabilityTheory.IsExchangeable
      (fun q : (Fin n → 𝒳 × 𝒴 × 𝒵) × (Fin B → Fin n → 𝒳 × 𝒴 × 𝒵) ↦ Fin.cons q.1 q.2)
      (crJointMeasure n B p κ) := by
  classical
  have hci' := isCondIndepPMF_iff_ennreal.mp hci
  let pYZ (y : 𝒴) (z : 𝒵) : ℝ≥0∞ := ∑ x' : 𝒳, p (x', y, z)
  have hfac (x : 𝒳) (y : 𝒴) (z : 𝒵) : p (x, y, z) = κ z x * pYZ y z := by
    let pZ : ℝ≥0∞ := ∑ x' : 𝒳, ∑ y' : 𝒴, p (x', y', z)
    have hpZ_top : pZ ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ p.apply_ne_top _
    by_cases hz : pZ = 0
    · have hle : pYZ y z ≤ pZ := by
        dsimp only [pYZ, pZ]
        rw [Finset.sum_comm]
        exact Finset.single_le_sum (f := fun y' ↦ ∑ x' : 𝒳, p (x', y', z))
          (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_univ y)
      have hyz0 : pYZ y z = 0 := nonpos_iff_eq_zero.mp (hle.trans_eq hz)
      have hxyz0 : p (x, y, z) = 0 := nonpos_iff_eq_zero.mp
        ((Finset.single_le_sum (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _))
          (Finset.mem_univ x)).trans_eq hyz0)
      rw [hxyz0, hyz0, mul_zero]
    · have hz_pos : 0 < ∑ x' : 𝒳, ∑ y' : 𝒴, (p (x', y', z)).toReal := by
        have htoR_pos : 0 < pZ.toReal := ENNReal.toReal_pos hz hpZ_top
        rwa [ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ p.apply_ne_top _,
          Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _] at htoR_pos
      have hκ_enn : κ z x * pZ = ∑ y' : 𝒴, p (x, y', z) := by
        refine (ENNReal.toReal_eq_toReal_iff'
          (ENNReal.mul_ne_top ((κ z).apply_ne_top x) hpZ_top)
          (ENNReal.sum_ne_top.mpr fun _ _ ↦ p.apply_ne_top _)).mp ?_
        have h := (div_eq_iff hz_pos.ne').mp (hκ z hz_pos x).symm
        rw [ENNReal.toReal_mul,
          ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ p.apply_ne_top _,
          Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _,
          ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]
        linarith
      rw [← mul_one (p (x, y, z)), ← ENNReal.mul_inv_cancel hz hpZ_top, ← mul_assoc, hci' x y z,
        ← hκ_enn, show κ z x * pZ * pYZ y z * pZ⁻¹ = κ z x * pYZ y z * (pZ * pZ⁻¹) by ring,
        ENNReal.mul_inv_cancel hz hpZ_top, mul_one]
  let P₀ := Measure.pi fun _ : Fin n ↦ p.toMeasure
  intro σ
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton w),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton w),
    preimage_cons_comp_perm_singleton σ w]
  have hpre_id := preimage_cons_comp_perm_singleton (1 : Equiv.Perm (Fin (B + 1))) w
  simp only [Equiv.Perm.one_apply, inv_one] at hpre_id
  rw [hpre_id, crJointMeasure_def,
    compProd_ofFunOfCountable_pi_singleton P₀ B (crResampleMeasure κ),
    compProd_ofFunOfCountable_pi_singleton P₀ B (crResampleMeasure κ)]
  by_cases hall : ∀ j : Fin (B + 1), ∀ i : Fin n, (w j i).2 = (w 0 i).2
  · have eval_form (u : Fin (B + 1) → Fin n → 𝒳 × 𝒴 × 𝒵)
        (hu : ∀ j : Fin (B + 1), ∀ i : Fin n, (u j i).2 = (w 0 i).2) :
        P₀ {u 0} * (∏ b : Fin B, crResampleMeasure κ (u 0) {u b.succ}) =
          (∏ i : Fin n, pYZ (w 0 i).2.1 (w 0 i).2.2) *
            ∏ j : Fin (B + 1), ∏ i : Fin n, κ (w 0 i).2.2 (u j i).1 := by
      have hp₀ : P₀ {u 0} = (∏ i : Fin n, κ (w 0 i).2.2 (u 0 i).1) *
          ∏ i : Fin n, pYZ (w 0 i).2.1 (w 0 i).2.2 := by
        rw [pi_toMeasure_singleton, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h2 := hu 0 i
        rcases h : u 0 i with ⟨x, y, z⟩
        rw [h] at h2
        dsimp only at h2 ⊢
        have hy : y = (w 0 i).2.1 := congrArg Prod.fst h2
        have hz : z = (w 0 i).2.2 := congrArg Prod.snd h2
        rw [hfac x y z, hy, hz]
      have hcr : (∏ b : Fin B, crResampleMeasure κ (u 0) {u b.succ}) =
          ∏ b : Fin B, ∏ i : Fin n, κ (w 0 i).2.2 (u b.succ i).1 := by
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [crResampleMeasure_singleton]
        split_ifs with h
        · exact Finset.prod_congr rfl fun i _ ↦ by rw [congrArg Prod.snd (hu 0 i)]
        · exact False.elim (h fun i ↦ (hu b.succ i).trans (hu 0 i).symm)
      rw [hp₀, hcr, Fin.prod_univ_succ]
      ring
    rw [eval_form (fun j ↦ w (σ⁻¹ j)) (fun j i ↦ hall (σ⁻¹ j) i), eval_form w hall]
    congr 1
    exact Equiv.prod_comp σ⁻¹ fun j ↦ ∏ i : Fin n, κ (w 0 i).2.2 (w j i).1
  · have hrhs : (∏ b : Fin B, crResampleMeasure κ (w 0) {w b.succ}) = 0 := by
      push Not at hall
      obtain ⟨j, i₀, hij⟩ := hall
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b₀, rfl⟩
      · exact False.elim (hij rfl)
      · refine Finset.prod_eq_zero (Finset.mem_univ b₀) ?_
        rw [crResampleMeasure_singleton]
        split_ifs with h
        · exact False.elim (hij (h i₀))
        · rfl
    have hlhs : (∏ b : Fin B, crResampleMeasure κ (w (σ⁻¹ 0)) {w (σ⁻¹ b.succ)}) = 0 := by
      have hnot : ¬ ∀ b : Fin B, ∀ i : Fin n, (w (σ⁻¹ b.succ) i).2 = (w (σ⁻¹ 0) i).2 :=
        fun h_all_b ↦ hall fun j i ↦ by
          have h_all_k : ∀ k : Fin (B + 1), ∀ i : Fin n, (w (σ⁻¹ k) i).2 = (w (σ⁻¹ 0) i).2 :=
            Fin.cases (fun _ ↦ rfl) h_all_b
          have h1 := h_all_k (σ j) i
          have h2 := h_all_k (σ 0) i
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1 h2
          exact h1.trans h2.symm
      push Not at hnot
      obtain ⟨b₁, i₁, hbi⟩ := hnot
      refine Finset.prod_eq_zero (Finset.mem_univ b₁) ?_
      rw [crResampleMeasure_singleton]
      split_ifs with h
      · exact False.elim (hbi (h i₁))
      · rfl
    rw [hlhs, hrhs, mul_zero, mul_zero]

private lemma measurable_fin_cons {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {B : ℕ} {f0 : Ω → α} {fs : Fin B → Ω → α}
    (hf0 : Measurable f0) (hfs : ∀ b, Measurable (fs b)) :
    Measurable (fun ω ↦ (Fin.cons (f0 ω) (fun b ↦ fs b ω) : Fin (B + 1) → α)) := by
  rw [measurable_pi_iff]
  intro j
  refine Fin.cases (motive := fun j ↦ Measurable fun ω ↦
    (Fin.cons (f0 ω) (fun b ↦ fs b ω) : Fin (B + 1) → α) j) hf0 hfs j

/-- Validity of $p$-values for the discrete Conditional Randomisation resampling scheme: if $p$
satisfies `IsCondIndepPMF p` and $\kappa_z$ matches $p_{X \mid Z = z}$ whenever $p_Z(z) > 0$, then
for every statistic $T$ and $\alpha \ge 0$,
$P_{\mathrm{CR}}(\hat p(T; S_0, S^*) \le \alpha) \le \alpha$. -/
theorem measureReal_resampledPValue_crJointMeasure_le {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [Countable 𝒵]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵]
    {n B : ℕ} {p : PMF (𝒳 × 𝒴 × 𝒵)} {κ : 𝒵 → PMF 𝒳} (hci : IsCondIndepPMF p)
    (hκ : ∀ z : 𝒵, 0 < (∑ x' : 𝒳, ∑ y' : 𝒴, (p (x', y', z)).toReal) →
      ∀ x : 𝒳, (κ z x).toReal =
        (∑ y' : 𝒴, (p (x, y', z)).toReal) /
          (∑ x' : 𝒳, ∑ y' : 𝒴, (p (x', y', z)).toReal))
    (T : (Fin n → 𝒳 × 𝒴 × 𝒵) → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (crJointMeasure n B p κ).real {q | resampledPValue T q.1 q.2 ≤ α} ≤ α := by
  have hW_meas :
      Measurable (fun q : (Fin n → 𝒳 × 𝒴 × 𝒵) × (Fin B → Fin n → 𝒳 × 𝒴 × 𝒵) ↦
        (Fin.cons q.1 q.2 : Fin (B + 1) → Fin n → 𝒳 × 𝒴 × 𝒵)) :=
    measurable_fin_cons measurable_fst fun b ↦ (measurable_pi_apply b).comp measurable_snd
  simpa using measureReal_resampledPValue_le (isExchangeable_crJointMeasure n B hci hκ)
    hW_meas.aemeasurable (measurable_of_countable T) hα

/-- General standard-Borel Conditional Randomisation $(B + 1)$-exchangeability under
`ProbabilityTheory.CondIndepFun`. -/
theorem isExchangeable_cr_of_condIndepFun {Ω 𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴]
    [MeasurableSpace 𝒵] {B : ℕ}
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {Z : Ω → 𝒵} {XStar : Fin B → Ω → 𝒳}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXStar : ∀ b, Measurable (XStar b))
    (hci : ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap Z inferInstance) hZ.comap_le X Y P)
    (h_res_indep : ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap Z inferInstance) hZ.comap_le
      (fun ω b ↦ XStar b ω) (fun ω ↦ (X ω, Y ω)) P)
    (h_res_iid : ProbabilityTheory.iCondIndepFun
      (MeasurableSpace.comap Z inferInstance) hZ.comap_le XStar P)
    (h_res_law : ∀ b : Fin B, P.map (fun ω ↦ (Z ω, XStar b ω)) = P.map (fun ω ↦ (Z ω, X ω))) :
    ProbabilityTheory.IsExchangeable
      (fun ω ↦ Fin.cons (X ω, Y ω, Z ω) (fun b : Fin B ↦ (XStar b ω, Y ω, Z ω))) P := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty 𝒳 := ⟨X (Classical.arbitrary Ω)⟩
  have : Nonempty 𝒴 := ⟨Y (Classical.arbitrary Ω)⟩
  let muI : Measure unitInterval := volume
  obtain ⟨fX, hfX, hfX_map⟩ := ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval
    (ProbabilityTheory.condDistrib X Z P)
  obtain ⟨fY, hfY, hfY_map⟩ := ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval
    (ProbabilityTheory.condDistrib Y Z P)
  have hcodeX :
      ((P.map Z).prod muI).map (fun p ↦ (p.1, fX p.1 p.2)) = P.map fun ω ↦ (Z ω, X ω) :=
    ((ProbabilityTheory.condDistrib X Z P).map_prod_eq_compProd_of_map muI fX hfX hfX_map).trans
      (ProbabilityTheory.compProd_map_condDistrib hZ.aemeasurable hX.aemeasurable)
  have hcodeY :
      ((P.map Z).prod muI).map (fun p ↦ (p.1, fY p.1 p.2)) = P.map fun ω ↦ (Z ω, Y ω) :=
    ((ProbabilityTheory.condDistrib Y Z P).map_prod_eq_compProd_of_map muI fY hfY hfY_map).trans
      (ProbabilityTheory.compProd_map_condDistrib hZ.aemeasurable hY.aemeasurable)
  have hcodeXY := hci.map_prod_prod_eq_of_map_prod_eq hZ hX hY hfX hfY hcodeX hcodeY
  have hcodeXStar := h_res_iid.map_prod_pi_eq_of_map_prod_eq hZ hXStar (fun _ ↦ hfX)
    fun b ↦ hcodeX.trans (h_res_law b).symm
  have hF_star : Measurable (Function.uncurry fun (z : 𝒵) (u : Fin B → unitInterval) ↦
      fun b : Fin B ↦ fX z (u b)) :=
    Measurable.of_eval fun b ↦
      hfX.comp (measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd))
  have hF_xy : Measurable (Function.uncurry fun (z : 𝒵) (uv : unitInterval × unitInterval) ↦
      (fX z uv.1, fY z uv.2)) :=
    (hfX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hfY.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hcodeAll := h_res_indep.map_prod_prod_eq_of_map_prod_eq hZ (Measurable.of_eval hXStar)
    (hX.prodMk hY) hF_star hF_xy hcodeXStar hcodeXY
  let μU : Measure (Fin (B + 1) → unitInterval) := volume
  let eNoise : (Fin (B + 1) → unitInterval) × unitInterval →
      (Fin B → unitInterval) × (unitInterval × unitInterval) :=
    fun uv ↦ (fun b : Fin B ↦ uv.1 b.succ, (uv.1 0, uv.2))
  have heNoise_mp :
      MeasurePreserving eNoise (μU.prod muI)
        ((Measure.pi fun _ : Fin B ↦ muI).prod (muI.prod muI)) := by
    have hcomp := (MeasureTheory.measurePreserving_prodAssoc
        (Measure.pi fun _ : Fin B ↦ muI) muI muI).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id muI)).comp
        ((volume_preserving_piFinSuccAbove (fun _ : Fin (B + 1) ↦ unitInterval) 0).prod
          (MeasurePreserving.id muI)))
    convert hcomp using 1
    funext ⟨u, v⟩
    rfl
  let Ψ : 𝒵 × (Fin B → 𝒳) × 𝒳 × 𝒴 → Fin (B + 1) → 𝒳 × 𝒴 × 𝒵 :=
    fun q ↦ Fin.cons (q.2.2.1, q.2.2.2, q.1) (fun b : Fin B ↦ (q.2.1 b, q.2.2.2, q.1))
  have hΨ_meas : Measurable Ψ := Measurable.of_eval (Fin.cases
    (motive := fun j ↦ Measurable fun q : 𝒵 × (Fin B → 𝒳) × 𝒳 × 𝒴 ↦
      (Fin.cons (q.2.2.1, q.2.2.2, q.1)
        (fun b : Fin B ↦ (q.2.1 b, q.2.2.2, q.1)) : Fin (B + 1) → 𝒳 × 𝒴 × 𝒵) j)
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk measurable_fst))
    fun b ↦ (((measurable_pi_apply b).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk measurable_fst)))
  let G : 𝒵 × ((Fin (B + 1) → unitInterval) × unitInterval) → Fin (B + 1) → 𝒳 × 𝒴 × 𝒵 :=
    fun p j ↦ (fX p.1 (p.2.1 j), fY p.1 p.2.2, p.1)
  have hG_meas : Measurable G := Measurable.of_eval fun j ↦
    (hfX.comp (measurable_fst.prodMk
      (((measurable_pi_apply j).comp measurable_fst).comp measurable_snd))).prodMk
      ((hfY.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
        measurable_fst)
  have hF_mid :
      Measurable fun p : 𝒵 × ((Fin B → unitInterval) × (unitInterval × unitInterval)) ↦
        (p.1, (fun b : Fin B ↦ fX p.1 (p.2.1 b)), (fX p.1 p.2.2.1, fY p.1 p.2.2.2)) :=
    measurable_fst.prodMk ((hF_star.comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).prodMk
      (hF_xy.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hlaw_W :
      ((P.map Z).prod (μU.prod muI)).map G =
        P.map (fun ω ↦ Fin.cons (X ω, Y ω, Z ω) (fun b : Fin B ↦ (XStar b ω, Y ω, Z ω))) := by
    rw [show P.map (fun ω ↦ Fin.cons (X ω, Y ω, Z ω) (fun b : Fin B ↦ (XStar b ω, Y ω, Z ω))) =
          (P.map fun ω ↦ (Z ω, (fun b : Fin B ↦ XStar b ω), (X ω, Y ω))).map Ψ by
        rw [Measure.map_map hΨ_meas
          (hZ.prodMk ((Measurable.of_eval hXStar).prodMk (hX.prodMk hY)))]; rfl,
      ← hcodeAll, ← ((MeasurePreserving.id (P.map Z)).prod heNoise_mp).map_eq,
      Measure.map_map hΨ_meas hF_mid,
      Measure.map_map (hΨ_meas.comp hF_mid) (measurable_id.prodMap heNoise_mp.measurable)]
    congr 1
    funext ⟨z, u, v⟩ j
    refine Fin.cases ?_ (fun b ↦ ?_) j <;> rfl
  have hW_meas :
      Measurable (fun ω ↦
        (Fin.cons (X ω, Y ω, Z ω) (fun b : Fin B ↦ (XStar b ω, Y ω, Z ω)) :
          Fin (B + 1) → 𝒳 × 𝒴 × 𝒵)) :=
    measurable_fin_cons (hX.prodMk (hY.prodMk hZ)) fun b ↦ (hXStar b).prodMk (hY.prodMk hZ)
  intro σ
  have hσ_mp : MeasurePreserving
      (Prod.map (id : 𝒵 → 𝒵)
        (Prod.map (fun (u : Fin (B + 1) → unitInterval) (j : Fin (B + 1)) ↦ u (σ j))
          (id : unitInterval → unitInterval)))
      ((P.map Z).prod (μU.prod muI)) ((P.map Z).prod (μU.prod muI)) := by
    have hperm : MeasurePreserving
        (fun (u : Fin (B + 1) → unitInterval) (j : Fin (B + 1)) ↦ u (σ j)) μU μU := by
      convert (volume_measurePreserving_piCongrLeft (fun _ : Fin (B + 1) ↦ unitInterval) σ).symm
        using 1
      ext u j
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
    exact (MeasurePreserving.id (P.map Z)).prod (hperm.prod (MeasurePreserving.id muI))
  have hperm_meas : Measurable
      (fun (w : Fin (B + 1) → 𝒳 × 𝒴 × 𝒵) (j : Fin (B + 1)) ↦ w (σ j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (σ j)
  have hcomp_perm :
      Measure.map (fun ω j ↦ (Fin.cons (X ω, Y ω, Z ω)
        (fun b : Fin B ↦ (XStar b ω, Y ω, Z ω)) : Fin (B + 1) → 𝒳 × 𝒴 × 𝒵) (σ j)) P =
      (P.map (fun ω ↦ (Fin.cons (X ω, Y ω, Z ω)
        (fun b : Fin B ↦ (XStar b ω, Y ω, Z ω)) : Fin (B + 1) → 𝒳 × 𝒴 × 𝒵))).map
        (fun w j ↦ w (σ j)) :=
    (Measure.map_map hperm_meas hW_meas).symm
  rw [hcomp_perm, ← hlaw_W, Measure.map_map hperm_meas hG_meas]
  have hG_σ : ((fun (w : Fin (B + 1) → 𝒳 × 𝒴 × 𝒵) (j : Fin (B + 1)) ↦ w (σ j)) ∘ G) =
      G ∘ Prod.map id (Prod.map (fun u j ↦ u (σ j)) id) := by rfl
  rw [hG_σ, ← Measure.map_map hG_meas hσ_mp.measurable, hσ_mp.map_eq]

/-- General standard-Borel Conditional Randomisation $p$-value validity under
`ProbabilityTheory.CondIndepFun`. -/
theorem measureReal_resampledPValue_cr_le_of_condIndepFun {Ω 𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴]
    [MeasurableSpace 𝒵] {B : ℕ}
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {Z : Ω → 𝒵} {XStar : Fin B → Ω → 𝒳}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXStar : ∀ b, Measurable (XStar b))
    (hci : ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap Z inferInstance) hZ.comap_le X Y P)
    (h_res_indep : ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap Z inferInstance) hZ.comap_le
      (fun ω b ↦ XStar b ω) (fun ω ↦ (X ω, Y ω)) P)
    (h_res_iid : ProbabilityTheory.iCondIndepFun
      (MeasurableSpace.comap Z inferInstance) hZ.comap_le XStar P)
    (h_res_law : ∀ b : Fin B, P.map (fun ω ↦ (Z ω, XStar b ω)) = P.map (fun ω ↦ (Z ω, X ω)))
    {T : 𝒳 × 𝒴 × 𝒵 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | resampledPValue T (X ω, Y ω, Z ω)
      (fun b : Fin B ↦ (XStar b ω, Y ω, Z ω)) ≤ α} ≤ α := by
  have hW_meas :
      Measurable (fun ω ↦
        (Fin.cons (X ω, Y ω, Z ω) (fun b : Fin B ↦ (XStar b ω, Y ω, Z ω)) :
          Fin (B + 1) → 𝒳 × 𝒴 × 𝒵)) :=
    measurable_fin_cons (hX.prodMk (hY.prodMk hZ)) fun b ↦ (hXStar b).prodMk (hY.prodMk hZ)
  simpa using measureReal_resampledPValue_le
    (isExchangeable_cr_of_condIndepFun hX hY hZ hXStar hci h_res_indep h_res_iid h_res_law)
    hW_meas.aemeasurable hT hα

/-- Sample-indexed Conditional Randomisation $p$-value validity on any standard Borel probability
space $(\Omega, P)$ under $\mathbf{X} \perp\!\!\!\perp \mathbf{Y} \mid \mathbf{Z}$. -/
theorem measureReal_resampledPValue_cr_sample_le {Ω 𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴]
    [MeasurableSpace 𝒵] {n B : ℕ}
    {X : Fin n → Ω → 𝒳} {Y : Fin n → Ω → 𝒴} {Z : Fin n → Ω → 𝒵}
    {XStar : Fin B → Fin n → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hZ : ∀ i, Measurable (Z i)) (hXStar : ∀ b i, Measurable (XStar b i))
    (hci : ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance)
      (Measurable.of_eval hZ).comap_le (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (h_res_indep : ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance)
      (Measurable.of_eval hZ).comap_le
      (fun ω b i ↦ XStar b i ω) (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) P)
    (h_res_iid : ProbabilityTheory.iCondIndepFun
      (MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance)
      (Measurable.of_eval hZ).comap_le (fun b ω i ↦ XStar b i ω) P)
    (h_res_law : ∀ b : Fin B,
      P.map (fun ω ↦ (fun i ↦ Z i ω, fun i ↦ XStar b i ω)) =
        P.map (fun ω ↦ (fun i ↦ Z i ω, fun i ↦ X i ω)))
    {T : (Fin n → 𝒳 × 𝒴 × 𝒵) → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | resampledPValue T (fun i ↦ (X i ω, Y i ω, Z i ω))
      (fun b i ↦ (XStar b i ω, Y i ω, Z i ω)) ≤ α} ≤ α := by
  let eSample : (Fin n → 𝒳) × (Fin n → 𝒴) × (Fin n → 𝒵) → (Fin n → 𝒳 × 𝒴 × 𝒵) :=
    fun q i ↦ (q.1 i, q.2.1 i, q.2.2 i)
  have heSample : Measurable eSample := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  have hpv_eq (ω : Ω) :
      resampledPValue (T ∘ eSample) (fun i ↦ X i ω, fun i ↦ Y i ω, fun i ↦ Z i ω)
        (fun b ↦ (fun i ↦ XStar b i ω, fun i ↦ Y i ω, fun i ↦ Z i ω)) =
      resampledPValue T (fun i ↦ (X i ω, Y i ω, Z i ω))
        (fun b i ↦ (XStar b i ω, Y i ω, Z i ω)) := by
    simp only [resampledPValue_def, Function.comp_apply, eSample]
  simp_rw [← hpv_eq]
  exact measureReal_resampledPValue_cr_le_of_condIndepFun
    (Measurable.of_eval hX) (Measurable.of_eval hY) (Measurable.of_eval hZ)
    (fun b ↦ Measurable.of_eval (hXStar b))
    hci h_res_indep h_res_iid h_res_law (hT.comp heSample) hα

/-- Non-vacuity witness on non-degenerate binary variables `Bool × Bool × Bool` satisfying all
standing positivity, conditional independence, and CR conditional-kernel hypotheses. -/
theorem exists_nondegenerate_condIndepPMF :
    ∃ (p : PMF (Bool × Bool × Bool)) (κ : Bool → PMF Bool),
      (∀ q, 0 < (p q).toReal) ∧ IsCondIndepPMF p ∧
      ∀ z : Bool, 0 < (∑ x' : Bool, ∑ y' : Bool, (p (x', y', z)).toReal) →
        ∀ x : Bool, (κ z x).toReal =
          (∑ y' : Bool, (p (x, y', z)).toReal) /
            (∑ x' : Bool, ∑ y' : Bool, (p (x', y', z)).toReal) := by
  let p : PMF (Bool × Bool × Bool) :=
    PMF.ofFintype (fun _ ↦ (8 : ℝ≥0∞)⁻¹) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        Nat.reduceMul, nsmul_eq_mul, Nat.cast_ofNat]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let κ : Bool → PMF Bool :=
    fun _ ↦ PMF.ofFintype (fun _ ↦ (2 : ℝ≥0∞)⁻¹) (by
      simp only [Fintype.univ_bool, Finset.sum_const, Finset.mem_singleton, Bool.true_eq_false,
        not_false_eq_true, Finset.card_insert_of_notMem, Finset.card_singleton, Nat.reduceAdd,
        nsmul_eq_mul, Nat.cast_ofNat]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  refine ⟨p, κ, fun q ↦ by simp [p], ?_, fun z _ x ↦ by simp [p, κ]; norm_num⟩
  rw [isCondIndepPMF_iff]
  intro x y z
  simp [p, ENNReal.toReal_inv]
  norm_num

end ConditionalRandomisationValidity

end Papers.arxiv_2210_01516

end
