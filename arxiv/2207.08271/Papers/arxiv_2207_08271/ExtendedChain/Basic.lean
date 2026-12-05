module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charly Andral, Randal Douc, Hugo Marival,
   Christian P. Robert, "The importance Markov chain", arXiv:2207.08271,
   https://arxiv.org/abs/2207.08271, DOI: https://doi.org/10.1016/j.spa.2024.104316. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.HarmonicSLLN
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Papers.arxiv_2207_08271.RejectionChain

/-!
# The Extended Importance Markov Chain: Definitions and Invariance

Formalization of Sections 4.1–4.2 of Charly Andral, Randal Douc, Hugo Marival, and Christian P.
Robert, *The Importance Markov Chain* (`arxiv2_main.tex`,
lines 440–554):
1. Scaled Radon–Nikodym importance weight `Papers.«arxiv-2207.08271».imcWeight`, unbiased replica
  kernel
   predicate `Papers.«arxiv-2207.08271».IsUnbiasedRepKernel`, replica acceptance probability
   `Papers.«arxiv-2207.08271».repAcceptProb`, shifted remaining-replica kernel
   `Papers.«arxiv-2207.08271».remRepKernel`, accepted transition sub-kernel
   `Papers.«arxiv-2207.08271».imcAcceptKernel`, acceptance level sets
   `Papers.«arxiv-2207.08271».imcAcceptSet`,
   extended Importance Markov Chain kernel `Papers.«arxiv-2207.08271».imcKernel`, and
   instrumental-replica
   pair kernel `Papers.«arxiv-2207.08271».imcInstAugKernel` with stationary joint measure
   `Papers.«arxiv-2207.08271».imcInstAugMeasure`.
2. Extended invariant measure `Papers.«arxiv-2207.08271».imcInvariantMeasure`, its three equivalent
   integral representations (raw replica sum, shifted remaining-replica sum, and tail-probability
   sum), `Papers.«arxiv-2207.08271».imcKernel`-invariance, and exact first-coordinate target
   marginal `π`.

## Main declarations

* `Papers.«arxiv-2207.08271».imcWeight`, `Papers.«arxiv-2207.08271».IsUnbiasedRepKernel`,
  `Papers.«arxiv-2207.08271».isUnbiasedRepKernel_iff_summable_tsum`,
  `Papers.«arxiv-2207.08271».repAcceptProb`, `Papers.«arxiv-2207.08271».remRepKernel`,
  `Papers.«arxiv-2207.08271».ofReal_repAcceptProb_mul_remRepKernel_singleton`,
  `Papers.«arxiv-2207.08271».repAcceptProb_mul_remRepKernel_real`.
* `Papers.«arxiv-2207.08271».imcAcceptKernel`, `Papers.«arxiv-2207.08271».imcAcceptSet`,
  `Papers.«arxiv-2207.08271».imcKernel`,
  `Papers.«arxiv-2207.08271».lintegral_imcKernel_zero_eq_tsum_markovChainLaw`,
  `Papers.«arxiv-2207.08271».imcInstAugKernel`, `Papers.«arxiv-2207.08271».imcInstAugMeasure`,
  `Papers.«arxiv-2207.08271».invariant_imcInstAugKernel`.
* `Papers.«arxiv-2207.08271».imcInvariantMeasure`,
  `Papers.«arxiv-2207.08271».lintegral_imcInvariantMeasure_raw`,
  `Papers.«arxiv-2207.08271».lintegral_imcInvariantMeasure_rem`,
  `Papers.«arxiv-2207.08271».lintegral_imcInvariantMeasure_tail`,
  `Papers.«arxiv-2207.08271».isProbabilityMeasure_imcInvariantMeasure`,
  `Papers.«arxiv-2207.08271».invariant_imcKernel_imcInvariantMeasure`,
  `Papers.«arxiv-2207.08271».map_fst_imcInvariantMeasure`.

## Source correspondence

* `arxiv2_main.tex`:
  * `\label{eq:def rho kappa}`, `\label{eq:def:rho:1}`, `\label{hyp:unbiased}`:
    `imcWeight`, `imcWeight_one`, `IsUnbiasedRepKernel`, `isUnbiasedRepKernel_iff_summable_tsum`.
  * `\label{eq:def:S}`, `\label{eq:R}`, `\label{eq:def:P}`, `\label{eq:def:P:Q-Rtilde}`,
    `\label{eq:cns}`, `\label{lemma:invMeas:Qbar}`:
    `repAcceptProb`, `remRepKernel`, `imcAcceptKernel`, `imcAcceptSet`, `imcKernel`,
    `lintegral_imcKernel`, `lintegral_imcKernel_zero_eq_tsum_markovChainLaw`,
    `imcInstAugKernel`, `imcInstAugMeasure`, `invariant_imcInstAugKernel`.
  * `\label{eq:def:pibar}`, `\label{eq:def;new:pibar}`, `\label{prop:invariance:imc}`,
    `\label{item:invarince:imc:two}`, `\label{item:invarince:imc:one}`:
    `imcInvariantMeasure`, `lintegral_imcInvariantMeasure_raw`,
    `lintegral_imcInvariantMeasure_rem`, `lintegral_imcInvariantMeasure_tail`,
    `isProbabilityMeasure_imcInvariantMeasure`, `invariant_imcKernel_imcInvariantMeasure`,
    `map_fst_imcInvariantMeasure`.

-/

public section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

open ProbabilityTheory

namespace Papers.arxiv_2207_08271

/-! ### 1. Importance Weight, Unbiased Replica Kernel, and Shifted Replica Kernel -/

section ReplicaAndWeight

variable {X : Type*} [MeasurableSpace X]

/-- Scaled Radon–Nikodym importance weight `ϱ(x) = κ * (dπ / dπ₀)(x)` of a target measure `π`
with respect to an instrumental measure `π₀` and scaling factor `κ : ℝ`. -/
noncomputable def imcWeight (π π₀ : Measure X) (κ : ℝ) (x : X) : ℝ :=
  κ * (π.rnDeriv π₀ x).toReal

theorem imcWeight_def (π π₀ : Measure X) (κ : ℝ) (x : X) :
    imcWeight π π₀ κ x = κ * (π.rnDeriv π₀ x).toReal := by rfl

@[simp, grind =]
theorem imcWeight_apply (π π₀ : Measure X) (κ : ℝ) (x : X) :
    imcWeight π π₀ κ x = κ * (π.rnDeriv π₀ x).toReal := by rfl

theorem imcWeight_one (π π₀ : Measure X) (x : X) :
    imcWeight π π₀ 1 x = (π.rnDeriv π₀ x).toReal := by rw [imcWeight_apply, one_mul]

theorem imcWeight_zero (π π₀ : Measure X) (x : X) : imcWeight π π₀ 0 x = 0 := by
  rw [imcWeight_apply, zero_mul]

theorem measurable_imcWeight (π π₀ : Measure X) (κ : ℝ) : Measurable (imcWeight π π₀ κ) :=
  measurable_const.mul (π.measurable_rnDeriv π₀).ennreal_toReal

theorem imcWeight_nonneg (π π₀ : Measure X) {κ : ℝ} (hκ : 0 ≤ κ) (x : X) :
    0 ≤ imcWeight π π₀ κ x := mul_nonneg hκ ENNReal.toReal_nonneg

theorem ofReal_imcWeight_ae_eq (π π₀ : Measure X) [SigmaFinite π] {κ : ℝ} (hκ : 0 ≤ κ) :
    (fun x ↦ ENNReal.ofReal (imcWeight π π₀ κ x)) =ᵐ[π₀]
      fun x ↦ ENNReal.ofReal κ * π.rnDeriv π₀ x := by
  filter_upwards [π.rnDeriv_ne_top π₀] with x htop
  rw [imcWeight_apply, ENNReal.ofReal_mul hκ, ENNReal.ofReal_toReal htop]

theorem withDensity_imcWeight_eq {π π₀ : Measure X} [SigmaFinite π] [SigmaFinite π₀]
    (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 ≤ κ) :
    π₀.withDensity (fun x ↦ ENNReal.ofReal (imcWeight π π₀ κ x)) = ENNReal.ofReal κ • π := by
  rw [withDensity_congr_ae (ofReal_imcWeight_ae_eq π π₀ hκ)]
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq π π₀ habs]
  ext s hs
  rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
    lintegral_const_mul _ (π.measurable_rnDeriv π₀)]

theorem lintegral_imcWeight {π π₀ : Measure X} [SigmaFinite π] [SigmaFinite π₀]
    (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫⁻ x, ENNReal.ofReal (imcWeight π π₀ κ x) ∂π₀ = ENNReal.ofReal κ * π Set.univ := by
  simpa [withDensity_apply _ MeasurableSet.univ] using
    congrArg (fun ν : Measure X ↦ ν Set.univ) (withDensity_imcWeight_eq habs hκ)

theorem integral_imcWeight {π π₀ : Measure X} [IsFiniteMeasure π] [SigmaFinite π₀]
    (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ x, imcWeight π π₀ κ x ∂π₀ = κ * π.real Set.univ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (imcWeight_nonneg π π₀ hκ))
      (measurable_imcWeight π π₀ κ).aestronglyMeasurable,
    lintegral_imcWeight habs hκ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ, measureReal_def]

/-- Unbiasedness predicate for a replica Markov kernel `R₀ : Kernel X ℕ` with respect to a
nonnegative weight function `ϱ : X → ℝ`: `R₀` is a Markov kernel, `0 ≤ ϱ x` everywhere, and the
expected replica count `∫⁻ n, (n : ℝ≥0∞) ∂(R₀ x)` equals `ENNReal.ofReal (ϱ x)` for every `x : X`
(guarding against `tsum = 0` divergence defaults). -/
def IsUnbiasedRepKernel (R₀ : Kernel X ℕ) (ϱ : X → ℝ) : Prop :=
  IsMarkovKernel R₀ ∧ (∀ x, 0 ≤ ϱ x) ∧
    ∀ x, ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x) = ENNReal.ofReal (ϱ x)

theorem isUnbiasedRepKernel_def (R₀ : Kernel X ℕ) (ϱ : X → ℝ) :
    IsUnbiasedRepKernel R₀ ϱ = (IsMarkovKernel R₀ ∧ (∀ x, 0 ≤ ϱ x) ∧
      ∀ x, ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x) = ENNReal.ofReal (ϱ x)) := by rfl

@[simp, grind =]
theorem isUnbiasedRepKernel_iff {R₀ : Kernel X ℕ} {ϱ : X → ℝ} :
    IsUnbiasedRepKernel R₀ ϱ ↔ IsMarkovKernel R₀ ∧ (∀ x, 0 ≤ ϱ x) ∧
      ∀ x, ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x) = ENNReal.ofReal (ϱ x) := by rfl

theorem IsUnbiasedRepKernel.isMarkovKernel {R₀ : Kernel X ℕ} {ϱ : X → ℝ}
    (h : IsUnbiasedRepKernel R₀ ϱ) : IsMarkovKernel R₀ := h.1

theorem IsUnbiasedRepKernel.nonneg {R₀ : Kernel X ℕ} {ϱ : X → ℝ}
    (h : IsUnbiasedRepKernel R₀ ϱ) (x : X) : 0 ≤ ϱ x := h.2.1 x

theorem IsUnbiasedRepKernel.lintegral_eq {R₀ : Kernel X ℕ} {ϱ : X → ℝ}
    (h : IsUnbiasedRepKernel R₀ ϱ) (x : X) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x) = ENNReal.ofReal (ϱ x) := h.2.2 x

theorem IsUnbiasedRepKernel.measurable_weight {R₀ : Kernel X ℕ} {ϱ : X → ℝ}
    (h : IsUnbiasedRepKernel R₀ ϱ) : Measurable ϱ := by
  have heq : ϱ = fun x ↦ (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x)).toReal :=
    funext fun x ↦ by rw [h.lintegral_eq x, ENNReal.toReal_ofReal (h.nonneg x)]
  rw [heq]
  exact ((Measure.measurable_lintegral (measurable_of_countable _)).comp
    R₀.measurable).ennreal_toReal

theorem IsUnbiasedRepKernel.tsum_ennreal_eq {R₀ : Kernel X ℕ} {ϱ : X → ℝ}
    (h : IsUnbiasedRepKernel R₀ ϱ) (x : X) :
    ∑' n : ℕ, R₀ x {n} * (n : ℝ≥0∞) = ENNReal.ofReal (ϱ x) := by
  rw [← h.lintegral_eq x, lintegral_countable' (fun n : ℕ ↦ (n : ℝ≥0∞))]
  exact tsum_congr fun n ↦ mul_comm _ _

/-- Equivalence between `IsUnbiasedRepKernel R₀ ϱ` and summability plus evaluation of the real
expectation series `∑' n : ℕ, (R₀ x).real {n} * (n : ℝ) = ϱ x` at every `x : X`. -/
theorem isUnbiasedRepKernel_iff_summable_tsum {R₀ : Kernel X ℕ} {ϱ : X → ℝ} :
    IsUnbiasedRepKernel R₀ ϱ ↔
      IsMarkovKernel R₀ ∧ ∀ x, Summable (fun n : ℕ ↦ (R₀ x).real {n} * (n : ℝ)) ∧
        ∑' n : ℕ, (R₀ x).real {n} * (n : ℝ) = ϱ x := by
  constructor
  · intro h
    have : IsMarkovKernel R₀ := h.isMarkovKernel
    refine ⟨this, fun x ↦ ?_⟩
    let u : ℕ → ℝ≥0∞ := fun n ↦ R₀ x {n} * (n : ℝ≥0∞)
    have hu_sum : ∑' n, u n = ENNReal.ofReal (ϱ x) := h.tsum_ennreal_eq x
    have hu_top : ∑' n, u n ≠ ⊤ := hu_sum ▸ ENNReal.ofReal_ne_top
    have hu_ne : ∀ n, u n ≠ ⊤ := fun n ↦
      ENNReal.mul_ne_top (measure_ne_top (R₀ x) {n}) (ENNReal.natCast_ne_top n)
    have htoReal : (fun n ↦ (u n).toReal) = fun n ↦ (R₀ x).real {n} * (n : ℝ) :=
      funext fun n ↦ by simp [u, measureReal_def]
    refine ⟨htoReal ▸ ENNReal.summable_toReal hu_top, ?_⟩
    rw [← htoReal, ← ENNReal.tsum_toReal_eq hu_ne, hu_sum, ENNReal.toReal_ofReal (h.nonneg x)]
  · rintro ⟨hM, hall⟩
    have : IsMarkovKernel R₀ := hM
    refine ⟨hM, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [← (hall x).2]
      exact tsum_nonneg fun n ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg n)
    · obtain ⟨hsumm, htsum⟩ := hall x
      rw [← htsum, ENNReal.ofReal_tsum_of_nonneg
          (fun n ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg n)) hsumm,
        lintegral_countable' (fun n : ℕ ↦ (n : ℝ≥0∞))]
      refine tsum_congr fun n ↦ ?_
      rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top (R₀ x) {n}), ENNReal.ofReal_natCast, mul_comm]

/-- Replica acceptance probability `ρ_{R₀}(x) = (R₀ x [1, ∞)).toReal` that at least one replica is
drawn from `R₀ x`. -/
noncomputable def repAcceptProb (R₀ : Kernel X ℕ) (x : X) : ℝ :=
  (R₀ x (Set.Ici 1)).toReal

theorem repAcceptProb_def (R₀ : Kernel X ℕ) (x : X) :
    repAcceptProb R₀ x = (R₀ x (Set.Ici 1)).toReal := by rfl

@[simp, grind =]
theorem repAcceptProb_apply (R₀ : Kernel X ℕ) (x : X) :
    repAcceptProb R₀ x = (R₀ x (Set.Ici 1)).toReal := by rfl

theorem measurable_repAcceptProb (R₀ : Kernel X ℕ) : Measurable (repAcceptProb R₀) :=
  (R₀.measurable_coe measurableSet_Ici).ennreal_toReal

theorem repAcceptProb_nonneg (R₀ : Kernel X ℕ) (x : X) : 0 ≤ repAcceptProb R₀ x :=
  ENNReal.toReal_nonneg

theorem ofReal_repAcceptProb (R₀ : Kernel X ℕ) [IsFiniteKernel R₀] (x : X) :
    ENNReal.ofReal (repAcceptProb R₀ x) = R₀ x (Set.Ici 1) :=
  ENNReal.ofReal_toReal (measure_ne_top (R₀ x) (Set.Ici 1))

theorem repAcceptProb_le_one (R₀ : Kernel X ℕ) [IsSubMarkovKernel R₀] (x : X) :
    repAcceptProb R₀ x ≤ 1 := by
  rw [repAcceptProb_apply]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using measure_le_one_of_isSubMarkovKernel R₀ x (Set.Ici 1))

theorem repAcceptProb_mem_Icc (R₀ : Kernel X ℕ) [IsSubMarkovKernel R₀] (x : X) :
    repAcceptProb R₀ x ∈ Set.Icc 0 1 := ⟨repAcceptProb_nonneg R₀ x, repAcceptProb_le_one R₀ x⟩

theorem repAcceptProb_eq_one_sub_zero (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] (x : X) :
    repAcceptProb R₀ x = 1 - (R₀ x).real {0} := by
  have huniv : ({0} : Set ℕ) ∪ Set.Ici 1 = Set.univ := by
    ext n; simp only [mem_union, mem_singleton_iff, mem_Ici, mem_univ, iff_true]; omega
  have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici 1) := by simp
  have hadd : (R₀ x).real {0} + repAcceptProb R₀ x = 1 := by
    change (R₀ x).real {0} + (R₀ x).real (Set.Ici 1) = 1
    rw [← measureReal_union hdisj measurableSet_Ici, huniv, probReal_univ]
  linarith

theorem ofReal_one_sub_repAcceptProb (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] (x : X) :
    ENNReal.ofReal (1 - repAcceptProb R₀ x) = R₀ x {0} := by
  rw [repAcceptProb_eq_one_sub_zero, sub_sub_cancel, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top (R₀ x) {0})]

theorem repAcceptProb_eq_zero_iff (R₀ : Kernel X ℕ) [IsFiniteKernel R₀] (x : X) :
    repAcceptProb R₀ x = 0 ↔ R₀ x (Set.Ici 1) = 0 := by
  rw [repAcceptProb_apply, ENNReal.toReal_eq_zero_iff]
  exact or_iff_left (measure_ne_top (R₀ x) (Set.Ici 1))

theorem repAcceptProb_le_unbiased_weight {R₀ : Kernel X ℕ} {ϱ : X → ℝ}
    (hunb : IsUnbiasedRepKernel R₀ ϱ) (x : X) : repAcceptProb R₀ x ≤ ϱ x := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  have hle : R₀ x (Set.Ici 1) ≤ ENNReal.ofReal (ϱ x) := by
    rw [← hunb.lintegral_eq x, ← lintegral_indicator_one measurableSet_Ici]
    refine lintegral_mono fun n ↦ ?_
    by_cases hn : 1 ≤ n
    · rw [indicator_of_mem hn, Pi.one_apply]; exact Nat.one_le_cast.mpr hn
    · rw [indicator_of_notMem hn]; exact zero_le
  exact (ENNReal.toReal_le_toReal (measure_ne_top (R₀ x) _) ENNReal.ofReal_ne_top).mpr hle
    |>.trans_eq (ENNReal.toReal_ofReal (hunb.nonneg x))

theorem repAcceptProb_eq_zero_iff_weight_eq_zero {R₀ : Kernel X ℕ} {ϱ : X → ℝ}
    (hunb : IsUnbiasedRepKernel R₀ ϱ) (x : X) : repAcceptProb R₀ x = 0 ↔ ϱ x = 0 := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  constructor
  · intro h0
    have hIci : R₀ x (Set.Ici 1) = 0 := (repAcceptProb_eq_zero_iff R₀ x).mp h0
    have hae : (fun n : ℕ ↦ (n : ℝ≥0∞)) =ᵐ[R₀ x] fun _ ↦ 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun n (hn : (n : ℝ≥0∞) ≠ 0) ↦ ?_) hIci
      have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
      exact mem_Ici.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
    have hlin : ENNReal.ofReal (ϱ x) = 0 := by
      rw [← hunb.lintegral_eq x, lintegral_congr_ae hae, lintegral_const, zero_mul]
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hlin) (hunb.nonneg x)
  · intro h0
    exact le_antisymm ((repAcceptProb_le_unbiased_weight hunb x).trans_eq h0)
      (repAcceptProb_nonneg R₀ x)

theorem integral_repAcceptProb_pos {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsFiniteMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ) :
    0 < ∫ x, repAcceptProb R₀ x ∂π₀ := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  have hint : Integrable (repAcceptProb R₀) π₀ :=
    Integrable.of_bound (measurable_repAcceptProb R₀).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (repAcceptProb_nonneg R₀ x)]
        exact repAcceptProb_le_one R₀ x)
  have hnn : 0 ≤ ∫ x, repAcceptProb R₀ x ∂π₀ := integral_nonneg (repAcceptProb_nonneg R₀)
  rcases eq_or_lt_of_le hnn with hzero | hpos
  · exfalso
    have hae_rep : repAcceptProb R₀ =ᵐ[π₀] 0 :=
      (integral_eq_zero_iff_of_nonneg (repAcceptProb_nonneg R₀) hint).mp hzero.symm
    have hae_w : imcWeight π π₀ κ =ᵐ[π₀] fun _ ↦ 0 := by
      filter_upwards [hae_rep, hϱ] with x hx hxeq
      exact hxeq ▸ (repAcceptProb_eq_zero_iff_weight_eq_zero hunb x).mp hx
    have hint_w := integral_imcWeight habs hκ.le
    rw [integral_congr_ae hae_w, integral_const, smul_zero, probReal_univ, mul_one] at hint_w
    linarith
  · exact hpos

private theorem measurable_remRepSum (R₀ : Kernel X ℕ) :
    Measurable fun x ↦
      Measure.sum (fun n : ℕ ↦ (R₀ x {n + 1} / R₀ x (Set.Ici 1)) • Measure.dirac n) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
    exact Measurable.tsum fun n ↦
      ((R₀.measurable_coe (measurableSet_singleton (n + 1))).div
        (R₀.measurable_coe measurableSet_Ici)).mul measurable_const

private theorem sum_succ_eq_apply_Ici_one (μ : Measure ℕ) :
    (∑' n : ℕ, μ {n + 1}) = μ (Set.Ici 1) := by
  have hiU : (⋃ n : ℕ, ({n + 1} : Set ℕ)) = Set.Ici 1 := by
    ext m; simp only [mem_iUnion, mem_singleton_iff, mem_Ici]
    exact ⟨fun ⟨n, hn⟩ ↦ by omega, fun hm ↦ ⟨m - 1, by omega⟩⟩
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ ({n + 1} : Set ℕ)) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (by omega)
  rw [← hiU, measure_iUnion hdisj fun n ↦ measurableSet_singleton (n + 1)]

/-- Shifted conditional remaining-replica Markov kernel `R(x, {n}) = R₀(x, {n + 1}) / R₀(x, [1, ∞))`
with fallback `Measure.dirac 0` when `R₀ x (Set.Ici 1) = 0` or `⊤`. -/
noncomputable def remRepKernel (R₀ : Kernel X ℕ) : Kernel X ℕ where
  toFun x :=
    if R₀ x (Set.Ici 1) = 0 ∨ R₀ x (Set.Ici 1) = ⊤ then Measure.dirac 0
    else Measure.sum (fun n : ℕ ↦ (R₀ x {n + 1} / R₀ x (Set.Ici 1)) • Measure.dirac n)
  measurable' :=
    Measurable.ite
      (((R₀.measurable_coe measurableSet_Ici) (measurableSet_singleton 0)).union
        ((R₀.measurable_coe measurableSet_Ici) (measurableSet_singleton ⊤)))
      measurable_const (measurable_remRepSum R₀)

theorem remRepKernel_def (R₀ : Kernel X ℕ) (x : X) :
    remRepKernel R₀ x =
      if R₀ x (Set.Ici 1) = 0 ∨ R₀ x (Set.Ici 1) = ⊤ then Measure.dirac 0
      else Measure.sum (fun n : ℕ ↦ (R₀ x {n + 1} / R₀ x (Set.Ici 1)) • Measure.dirac n) := by rfl

instance instIsMarkovKernelRemRepKernel (R₀ : Kernel X ℕ) : IsMarkovKernel (remRepKernel R₀) where
  isProbabilityMeasure x := ⟨by
    rw [remRepKernel_def]
    split_ifs with h
    · simp
    · push Not at h
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp_rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
        Pi.one_apply, smul_eq_mul, mul_one, div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, sum_succ_eq_apply_Ici_one, ENNReal.mul_inv_cancel h.1 h.2]⟩

@[simp]
theorem remRepKernel_of_apply_Ici_eq_zero {R₀ : Kernel X ℕ} {x : X}
    (h0 : R₀ x (Set.Ici 1) = 0) : remRepKernel R₀ x = Measure.dirac 0 := by
  rw [remRepKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h0) h]

theorem remRepKernel_apply_singleton_of_ne_zero {R₀ : Kernel X ℕ} [IsFiniteKernel R₀] {x : X}
    (h0 : R₀ x (Set.Ici 1) ≠ 0) (n : ℕ) :
    remRepKernel R₀ x {n} = R₀ x {n + 1} / R₀ x (Set.Ici 1) := by
  have htop : R₀ x (Set.Ici 1) ≠ ⊤ := measure_ne_top (R₀ x) (Set.Ici 1)
  rw [remRepKernel_def, ite_eq_right_iff.mpr fun h ↦ (h.elim h0 htop).elim,
    Measure.sum_smul_dirac_singleton]

theorem remRepKernel_real_singleton_of_ne_zero {R₀ : Kernel X ℕ} [IsFiniteKernel R₀] {x : X}
    (h0 : R₀ x (Set.Ici 1) ≠ 0) (n : ℕ) :
    (remRepKernel R₀ x).real {n} = (R₀ x).real {n + 1} / repAcceptProb R₀ x := by
  rw [measureReal_def, remRepKernel_apply_singleton_of_ne_zero h0 n, ENNReal.toReal_div,
    measureReal_def, repAcceptProb_apply]

theorem ofReal_repAcceptProb_mul_remRepKernel_singleton (R₀ : Kernel X ℕ) [IsFiniteKernel R₀]
    (x : X) (n : ℕ) :
    ENNReal.ofReal (repAcceptProb R₀ x) * remRepKernel R₀ x {n} = R₀ x {n + 1} := by
  by_cases h0 : R₀ x (Set.Ici 1) = 0
  · have hn0 : R₀ x {n + 1} = 0 :=
      measure_mono_null (singleton_subset_iff.mpr (mem_Ici.mpr (Nat.le_add_left 1 n))) h0
    simp [repAcceptProb_apply, h0, hn0]
  · rw [ofReal_repAcceptProb, remRepKernel_apply_singleton_of_ne_zero h0 n,
      ENNReal.mul_div_cancel h0 (measure_ne_top (R₀ x) (Set.Ici 1))]

theorem repAcceptProb_mul_remRepKernel_real (R₀ : Kernel X ℕ) [IsFiniteKernel R₀]
    (x : X) (n : ℕ) :
    repAcceptProb R₀ x * (remRepKernel R₀ x).real {n} = (R₀ x).real {n + 1} := by
  have h := congrArg ENNReal.toReal (ofReal_repAcceptProb_mul_remRepKernel_singleton R₀ x n)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (repAcceptProb_nonneg R₀ x),
    ← measureReal_def, ← measureReal_def] at h

theorem ofReal_repAcceptProb_mul_remRepKernel_Ici (R₀ : Kernel X ℕ) [IsFiniteKernel R₀]
    (x : X) (k : ℕ) :
    ENNReal.ofReal (repAcceptProb R₀ x) * remRepKernel R₀ x (Set.Ici k) =
      R₀ x (Set.Ici (k + 1)) := by
  have hiU₁ : (⋃ m : ℕ, ({k + m} : Set ℕ)) = Set.Ici k := by
    ext j; simp only [mem_iUnion, mem_singleton_iff, mem_Ici]
    exact ⟨fun ⟨m, hm⟩ ↦ by omega, fun hj ↦ ⟨j - k, by omega⟩⟩
  have hiU₂ : (⋃ m : ℕ, ({k + m + 1} : Set ℕ)) = Set.Ici (k + 1) := by
    ext j; simp only [mem_iUnion, mem_singleton_iff, mem_Ici]
    exact ⟨fun ⟨m, hm⟩ ↦ by omega, fun hj ↦ ⟨j - (k + 1), by omega⟩⟩
  have hdisj₁ : Pairwise (Disjoint on fun m : ℕ ↦ ({k + m} : Set ℕ)) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (by omega)
  have hdisj₂ : Pairwise (Disjoint on fun m : ℕ ↦ ({k + m + 1} : Set ℕ)) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (by omega)
  rw [← hiU₁, measure_iUnion hdisj₁ (fun m ↦ measurableSet_singleton (k + m)),
    ← ENNReal.tsum_mul_left, ← hiU₂,
    measure_iUnion hdisj₂ (fun m ↦ measurableSet_singleton (k + m + 1))]
  exact tsum_congr fun m ↦ ofReal_repAcceptProb_mul_remRepKernel_singleton R₀ x (k + m)

theorem repAcceptProb_mul_remRepKernel_real_Ici (R₀ : Kernel X ℕ) [IsFiniteKernel R₀]
    (x : X) (k : ℕ) :
    repAcceptProb R₀ x * (remRepKernel R₀ x).real (Set.Ici k) =
      (R₀ x).real (Set.Ici (k + 1)) := by
  have h := congrArg ENNReal.toReal (ofReal_repAcceptProb_mul_remRepKernel_Ici R₀ x k)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (repAcceptProb_nonneg R₀ x),
    ← measureReal_def, ← measureReal_def] at h

end ReplicaAndWeight

/-! ### 1B. Accepted Sub-Kernel, Extended IMC Kernel, and Instrumental-Replica Pair -/

section ExtendedKernel

variable {X : Type*} [MeasurableSpace X]

/-- Accepted-state transition sub-kernel `S = rejectionSubKernel Q (repAcceptProb R₀)`. -/
noncomputable def imcAcceptKernel (Q : Kernel X X) (R₀ : Kernel X ℕ) : Kernel X X :=
  rejectionSubKernel Q (repAcceptProb R₀)

theorem imcAcceptKernel_def (Q : Kernel X X) (R₀ : Kernel X ℕ) :
    imcAcceptKernel Q R₀ = rejectionSubKernel Q (repAcceptProb R₀) := by rfl

instance instIsSubMarkovKernelImcAcceptKernel (Q : Kernel X X) [IsSubMarkovKernel Q]
    (R₀ : Kernel X ℕ) : IsSubMarkovKernel (imcAcceptKernel Q R₀) := by
  rw [imcAcceptKernel_def]; infer_instance

theorem lintegral_imcAcceptKernel (Q : Kernel X X) [IsMarkovKernel Q] (R₀ : Kernel X ℕ)
    [IsSubMarkovKernel R₀] {h : X → ℝ≥0∞} (hh : Measurable h) (x : X) :
    ∫⁻ y, h y ∂(imcAcceptKernel Q R₀ x) = ∑' k : ℕ, ∫⁻ ω, h (ω (k + 1)) *
      ENNReal.ofReal (repAcceptProb R₀ (ω (k + 1)) *
        ∏ i ∈ Finset.Icc 1 k, (1 - repAcceptProb R₀ (ω i))) ∂
      markovChainLaw (Measure.dirac x) Q := by
  rw [imcAcceptKernel_def]
  exact lintegral_rejectionSubKernel Q (measurable_repAcceptProb R₀) (repAcceptProb_mem_Icc R₀) hh x

theorem integral_imcAcceptKernel_eq_add (Q : Kernel X X) [IsSubMarkovKernel Q] (R₀ : Kernel X ℕ)
    [IsSubMarkovKernel R₀] {h : X → ℝ} (hh : Measurable h) (hbdd : ∃ C, ∀ y, |h y| ≤ C) (x : X) :
    ∫ y, h y ∂(imcAcceptKernel Q R₀ x) =
      (∫ y, repAcceptProb R₀ y * h y ∂Q x) +
        ∫ y, (1 - repAcceptProb R₀ y) * (∫ z, h z ∂imcAcceptKernel Q R₀ y) ∂Q x := by
  rw [imcAcceptKernel_def]
  exact integral_rejectionSubKernel_eq_add Q (measurable_repAcceptProb R₀)
    (repAcceptProb_mem_Icc R₀) hh hbdd x

theorem invariant_imcAcceptKernel_withDensity {Q : Kernel X X} [IsMarkovKernel Q]
    {π₀ : Measure X} [IsFiniteMeasure π₀] (hQ : Q.Invariant π₀) (R₀ : Kernel X ℕ)
    [IsSubMarkovKernel R₀] :
    (imcAcceptKernel Q R₀).Invariant
      (π₀.withDensity (fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x))) := by
  rw [imcAcceptKernel_def]
  exact invariant_rejectionSubKernel_withDensity hQ (measurable_repAcceptProb R₀)
    (repAcceptProb_mem_Icc R₀)

/-- Acceptance level set `C_η = {x : X | η ≤ repAcceptProb R₀ x}`. -/
def imcAcceptSet (R₀ : Kernel X ℕ) (η : ℝ) : Set X := {x : X | η ≤ repAcceptProb R₀ x}

theorem imcAcceptSet_def (R₀ : Kernel X ℕ) (η : ℝ) :
    imcAcceptSet R₀ η = {x : X | η ≤ repAcceptProb R₀ x} := by rfl

@[simp, grind =]
theorem mem_imcAcceptSet_iff {R₀ : Kernel X ℕ} {η : ℝ} {x : X} :
    x ∈ imcAcceptSet R₀ η ↔ η ≤ repAcceptProb R₀ x := by rfl

theorem mem_imcAcceptSet_iff_one_sub_le {R₀ : Kernel X ℕ} {η : ℝ} {x : X} :
    x ∈ imcAcceptSet R₀ η ↔ 1 - repAcceptProb R₀ x ≤ 1 - η := by
  rw [mem_imcAcceptSet_iff]; constructor <;> intro h <;> linarith

theorem measurableSet_imcAcceptSet (R₀ : Kernel X ℕ) (η : ℝ) :
    MeasurableSet (imcAcceptSet R₀ η) :=
  measurableSet_le measurable_const (measurable_repAcceptProb R₀)

theorem antitone_imcAcceptSet (R₀ : Kernel X ℕ) : Antitone (imcAcceptSet R₀) :=
  fun _ _ hle _ hx ↦ hle.trans hx

@[simp]
theorem imcAcceptSet_zero (R₀ : Kernel X ℕ) : imcAcceptSet R₀ 0 = Set.univ :=
  eq_univ_of_forall (repAcceptProb_nonneg R₀)

/-- Extended Importance Markov Chain kernel `P : Kernel (X × ℕ) (X × ℕ)`:
from `(x, n + 1)` it steps deterministically to `(x, n)`, and from `(x, 0)` it draws a new accepted
state from `imcAcceptKernel Q R₀ x` paired with remaining replicas from `remRepKernel R₀`. -/
noncomputable def imcKernel (Q : Kernel X X) (R₀ : Kernel X ℕ) : Kernel (X × ℕ) (X × ℕ) :=
  Kernel.piecewise (MeasurableSet.univ.prod (measurableSet_singleton 0))
    ((imcAcceptKernel Q R₀ ⊗ₖ Kernel.prodMkLeft X (remRepKernel R₀)).comap Prod.fst measurable_fst)
    (Kernel.deterministic (fun p : X × ℕ ↦ (p.1, p.2 - 1))
      (measurable_fst.prodMk ((measurable_of_countable (fun n : ℕ ↦ n - 1)).comp measurable_snd)))

theorem imcKernel_def (Q : Kernel X X) (R₀ : Kernel X ℕ) :
    imcKernel Q R₀ =
      Kernel.piecewise (MeasurableSet.univ.prod (measurableSet_singleton 0))
        ((imcAcceptKernel Q R₀ ⊗ₖ Kernel.prodMkLeft X (remRepKernel R₀)).comap Prod.fst
          measurable_fst)
        (Kernel.deterministic (fun p : X × ℕ ↦ (p.1, p.2 - 1))
          (measurable_fst.prodMk
            ((measurable_of_countable (fun n : ℕ ↦ n - 1)).comp measurable_snd))) := by rfl

@[simp, grind =]
theorem imcKernel_succ (Q : Kernel X X) (R₀ : Kernel X ℕ) (x : X) (n : ℕ) :
    imcKernel Q R₀ (x, n + 1) = Measure.dirac (x, n) := by
  rw [imcKernel_def, Kernel.piecewise_apply, ite_eq_right_iff.mpr (by simp),
    Kernel.deterministic_apply, Nat.add_sub_cancel]

@[simp, grind =]
theorem imcKernel_zero (Q : Kernel X X) [IsSubMarkovKernel Q] (R₀ : Kernel X ℕ) (x : X) :
    imcKernel Q R₀ (x, 0) = (imcAcceptKernel Q R₀ x).compProd (remRepKernel R₀) := by
  rw [imcKernel_def, Kernel.piecewise_apply, ite_eq_left_iff.mpr (by simp), Kernel.comap_apply,
    Kernel.compProd_apply_eq_compProd_sectR]
  rfl

instance instIsSubMarkovKernelImcKernel (Q : Kernel X X) [IsSubMarkovKernel Q]
    (R₀ : Kernel X ℕ) : IsSubMarkovKernel (imcKernel Q R₀) where
  measure_univ_le_one := by
    rintro ⟨x, _ | n⟩
    · rw [imcKernel_zero, Measure.compProd_apply_univ]
      exact measure_le_one_of_isSubMarkovKernel (imcAcceptKernel Q R₀) x Set.univ
    · rw [imcKernel_succ]; simp

theorem isMarkovKernel_imcKernel_iff (Q : Kernel X X) [IsSubMarkovKernel Q] (R₀ : Kernel X ℕ) :
    IsMarkovKernel (imcKernel Q R₀) ↔ IsMarkovKernel (imcAcceptKernel Q R₀) := by
  constructor
  · intro hP
    refine ⟨fun x ↦ ⟨?_⟩⟩
    have h1 := (hP.isProbabilityMeasure (x, 0)).measure_univ
    rwa [imcKernel_zero, Measure.compProd_apply_univ] at h1
  · intro hS
    refine ⟨?_⟩
    rintro ⟨x, _ | n⟩
    · rw [imcKernel_zero]; infer_instance
    · rw [imcKernel_succ]; infer_instance

theorem imcKernel_pow_countdown (Q : Kernel X X) (R₀ : Kernel X ℕ) (x : X) {n k : ℕ}
    (hk : k ≤ n) : (imcKernel Q R₀ ^ k) (x, n) = Measure.dirac (x, n - k) := by
  induction k with
  | zero => simp [Kernel.one_def, Kernel.id_apply]
  | succ k ih =>
    have hpow : imcKernel Q R₀ ^ (k + 1) = imcKernel Q R₀ ∘ₖ (imcKernel Q R₀ ^ k) :=
      pow_succ' _ k
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hpow, Kernel.comp_apply, ih (Nat.le_of_succ_le hk),
      Measure.dirac_bind (imcKernel Q R₀).measurable, hsub, imcKernel_succ]

@[simp]
theorem imcKernel_pow_self_eq_dirac_zero (Q : Kernel X X) (R₀ : Kernel X ℕ) (x : X) (k : ℕ) :
    (imcKernel Q R₀ ^ k) (x, k) = Measure.dirac (x, 0) := by
  simpa using imcKernel_pow_countdown Q R₀ x (le_rfl : k ≤ k)

theorem lintegral_imcKernel_succ (Q : Kernel X X) (R₀ : Kernel X ℕ) {h : X × ℕ → ℝ≥0∞}
    (hh : Measurable h) (x : X) (n : ℕ) :
    ∫⁻ q, h q ∂(imcKernel Q R₀ (x, n + 1)) = h (x, n) := by
  rw [imcKernel_succ, lintegral_dirac' _ hh]

theorem lintegral_imcKernel_zero (Q : Kernel X X) [IsSubMarkovKernel Q] (R₀ : Kernel X ℕ)
    {h : X × ℕ → ℝ≥0∞} (hh : Measurable h) (x : X) :
    ∫⁻ q, h q ∂(imcKernel Q R₀ (x, 0)) =
      ∑' n' : ℕ, ∫⁻ x', remRepKernel R₀ x' {n'} * h (x', n') ∂(imcAcceptKernel Q R₀ x) := by
  rw [imcKernel_zero, Measure.lintegral_compProd hh]
  have hinner : ∀ x', (∫⁻ n', h (x', n') ∂remRepKernel R₀ x') =
      ∑' n' : ℕ, remRepKernel R₀ x' {n'} * h (x', n') := fun x' ↦ by
    rw [lintegral_countable' (fun n' ↦ h (x', n'))]
    exact tsum_congr fun n' ↦ mul_comm _ _
  simp_rw [hinner]
  exact lintegral_tsum fun n' ↦
    (((remRepKernel R₀).measurable_coe (measurableSet_singleton n')).mul
      (hh.comp (measurable_id.prodMk measurable_const))).aemeasurable

theorem lintegral_imcKernel (Q : Kernel X X) [IsSubMarkovKernel Q] (R₀ : Kernel X ℕ)
    {h : X × ℕ → ℝ≥0∞} (hh : Measurable h) (x : X) (n : ℕ) :
    ∫⁻ q, h q ∂(imcKernel Q R₀ (x, n)) =
      if n = 0 then
        ∑' n' : ℕ, ∫⁻ x', remRepKernel R₀ x' {n'} * h (x', n') ∂(imcAcceptKernel Q R₀ x)
      else h (x, n - 1) := by
  cases n with
  | zero => exact lintegral_imcKernel_zero Q R₀ hh x
  | succ m =>
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    exact lintegral_imcKernel_succ Q R₀ hh x m

theorem integral_imcKernel_succ (Q : Kernel X X) (R₀ : Kernel X ℕ) {h : X × ℕ → ℝ}
    (hh : Measurable h) (x : X) (n : ℕ) :
    ∫ q, h q ∂(imcKernel Q R₀ (x, n + 1)) = h (x, n) := by
  rw [imcKernel_succ, integral_dirac' h (x, n) hh.stronglyMeasurable]

theorem integral_imcKernel_zero (Q : Kernel X X) [IsSubMarkovKernel Q] (R₀ : Kernel X ℕ)
    {h : X × ℕ → ℝ} {x : X} (hint : Integrable h (imcKernel Q R₀ (x, 0))) :
    ∫ q, h q ∂(imcKernel Q R₀ (x, 0)) =
      ∫ x', (∫ n', h (x', n') ∂remRepKernel R₀ x') ∂(imcAcceptKernel Q R₀ x) := by
  rw [imcKernel_zero] at hint ⊢
  exact Measure.integral_compProd hint

theorem integral_imcKernel (Q : Kernel X X) [IsSubMarkovKernel Q] (R₀ : Kernel X ℕ)
    {h : X × ℕ → ℝ} (hh : Measurable h) {x : X} {n : ℕ}
    (hint : Integrable h (imcKernel Q R₀ (x, n))) :
    ∫ q, h q ∂(imcKernel Q R₀ (x, n)) =
      if n = 0 then ∫ x', (∫ n', h (x', n') ∂remRepKernel R₀ x') ∂(imcAcceptKernel Q R₀ x)
      else h (x, n - 1) := by
  cases n with
  | zero => exact integral_imcKernel_zero Q R₀ hint
  | succ m =>
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    exact integral_imcKernel_succ Q R₀ hh x m

/-- Equivalence between the `(imcAcceptKernel, remRepKernel)` decomposition at `(x, 0)` and the
raw `(Q, R₀)` trajectory double series over `k, ℓ : ℕ`. -/
theorem lintegral_imcKernel_zero_eq_tsum_markovChainLaw (Q : Kernel X X) [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] {h : X × ℕ → ℝ≥0∞} (hh : Measurable h) (x : X) :
    ∫⁻ p, h p ∂(imcKernel Q R₀ (x, 0)) =
      ∑' k : ℕ, ∑' ℓ : ℕ, ∫⁻ ω,
        h (ω (k + 1), ℓ) * R₀ (ω (k + 1)) {ℓ + 1} *
          (∏ i ∈ Finset.Icc 1 k, R₀ (ω i) {0}) ∂markovChainLaw (Measure.dirac x) Q := by
  rw [lintegral_imcKernel_zero Q R₀ hh x]
  have hℓ : ∀ ℓ : ℕ, ∫⁻ x', remRepKernel R₀ x' {ℓ} * h (x', ℓ) ∂(imcAcceptKernel Q R₀ x) =
      ∑' k : ℕ, ∫⁻ ω,
        h (ω (k + 1), ℓ) * R₀ (ω (k + 1)) {ℓ + 1} *
          (∏ i ∈ Finset.Icc 1 k, R₀ (ω i) {0}) ∂markovChainLaw (Measure.dirac x) Q := fun ℓ ↦ by
    have hmℓ : Measurable fun x' ↦ remRepKernel R₀ x' {ℓ} * h (x', ℓ) :=
      ((remRepKernel R₀).measurable_coe (measurableSet_singleton ℓ)).mul
        (hh.comp (measurable_id.prodMk measurable_const))
    rw [lintegral_imcAcceptKernel Q R₀ hmℓ x]
    refine tsum_congr fun k ↦ lintegral_congr fun ω ↦ ?_
    rw [ENNReal.ofReal_mul (repAcceptProb_nonneg R₀ _),
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (repAcceptProb_le_one R₀ _)]
    simp_rw [ofReal_one_sub_repAcceptProb R₀]
    calc (remRepKernel R₀ (ω (k + 1)) {ℓ} * h (ω (k + 1), ℓ)) *
          (ENNReal.ofReal (repAcceptProb R₀ (ω (k + 1))) *
            ∏ i ∈ Finset.Icc 1 k, R₀ (ω i) {0})
      _ = h (ω (k + 1), ℓ) *
            (ENNReal.ofReal (repAcceptProb R₀ (ω (k + 1))) *
              remRepKernel R₀ (ω (k + 1)) {ℓ}) *
            ∏ i ∈ Finset.Icc 1 k, R₀ (ω i) {0} := by ring
      _ = h (ω (k + 1), ℓ) * R₀ (ω (k + 1)) {ℓ + 1} *
            ∏ i ∈ Finset.Icc 1 k, R₀ (ω i) {0} := by
          rw [ofReal_repAcceptProb_mul_remRepKernel_singleton]
  simp_rw [hℓ]
  exact tsum_comm

/-- Semi-Markov instrumental-replica pair transition kernel `Q̄` sending `(x, n)` to
`(Q x).compProd R₀`. -/
noncomputable def imcInstAugKernel (Q : Kernel X X) (R₀ : Kernel X ℕ) : Kernel (X × ℕ) (X × ℕ) :=
  (Q ⊗ₖ Kernel.prodMkLeft X R₀).comap Prod.fst measurable_fst

theorem imcInstAugKernel_def (Q : Kernel X X) (R₀ : Kernel X ℕ) :
    imcInstAugKernel Q R₀ = (Q ⊗ₖ Kernel.prodMkLeft X R₀).comap Prod.fst measurable_fst := by rfl

@[simp, grind =]
theorem imcInstAugKernel_apply (Q : Kernel X X) [IsSFiniteKernel Q] (R₀ : Kernel X ℕ)
    [IsSFiniteKernel R₀] (p : X × ℕ) :
    imcInstAugKernel Q R₀ p = (Q p.1).compProd R₀ := by
  rw [imcInstAugKernel_def, Kernel.comap_apply, Kernel.compProd_apply_eq_compProd_sectR]
  rfl

instance instIsMarkovKernelImcInstAugKernel (Q : Kernel X X) [IsMarkovKernel Q]
    (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] : IsMarkovKernel (imcInstAugKernel Q R₀) := by
  rw [imcInstAugKernel_def]; infer_instance

/-- Joint instrumental-replica distribution `π̂(dx dn) = π₀(dx) R₀(x, dn)` on `X × ℕ`. -/
noncomputable def imcInstAugMeasure (π₀ : Measure X) (R₀ : Kernel X ℕ) : Measure (X × ℕ) :=
  π₀.compProd R₀

theorem imcInstAugMeasure_def (π₀ : Measure X) (R₀ : Kernel X ℕ) :
    imcInstAugMeasure π₀ R₀ = π₀.compProd R₀ := by rfl

@[simp, grind =]
theorem imcInstAugMeasure_apply (π₀ : Measure X) [SFinite π₀] (R₀ : Kernel X ℕ)
    [IsSFiniteKernel R₀] {s : Set (X × ℕ)} (hs : MeasurableSet s) :
    imcInstAugMeasure π₀ R₀ s = ∫⁻ x, R₀ x (Prod.mk x ⁻¹' s) ∂π₀ := by
  rw [imcInstAugMeasure_def, Measure.compProd_apply hs]

instance instIsProbabilityMeasureImcInstAugMeasure (π₀ : Measure X) [IsProbabilityMeasure π₀]
    (R₀ : Kernel X ℕ) [IsMarkovKernel R₀] : IsProbabilityMeasure (imcInstAugMeasure π₀ R₀) := by
  rw [imcInstAugMeasure_def]; infer_instance

private theorem measurable_kernel_nat_sect {R₀ : Kernel X ℕ} {h : X × ℕ → ℝ≥0∞}
    (hh : Measurable h) : Measurable fun x : X ↦ ∫⁻ n : ℕ, h (x, n) ∂(R₀ x) := by
  have heq : (fun x : X ↦ ∫⁻ n : ℕ, h (x, n) ∂(R₀ x)) =
      fun x : X ↦ ∑' n : ℕ, h (x, n) * R₀ x {n} :=
    funext fun x ↦ lintegral_countable' (fun n ↦ h (x, n))
  rw [heq]
  exact Measurable.tsum fun n ↦
    (hh.comp (measurable_id.prodMk measurable_const)).mul
      (R₀.measurable_coe (measurableSet_singleton n))

theorem invariant_imcInstAugKernel {Q : Kernel X X} [IsSFiniteKernel Q] (R₀ : Kernel X ℕ)
    [IsMarkovKernel R₀] {π₀ : Measure X} [SFinite π₀] (hQ : Q.Invariant π₀) :
    (imcInstAugKernel Q R₀).Invariant (imcInstAugMeasure π₀ R₀) := by
  ext s hs
  rw [Measure.bind_apply hs (imcInstAugKernel Q R₀).aemeasurable, imcInstAugMeasure_def,
    Measure.lintegral_compProd ((imcInstAugKernel Q R₀).measurable_coe hs)]
  have hinner : ∀ x : X, (∫⁻ n, imcInstAugKernel Q R₀ (x, n) s ∂R₀ x) =
      ∫⁻ x', (∫⁻ n', s.indicator 1 (x', n') ∂R₀ x') ∂(Q x) := fun x ↦ by
    simp_rw [imcInstAugKernel_apply Q R₀]
    rw [lintegral_const, measure_univ, mul_one, ← lintegral_indicator_one hs,
      Measure.lintegral_compProd (measurable_one.indicator hs)]
  simp_rw [hinner]
  rw [← Measure.lintegral_bind Q.aemeasurable
      (measurable_kernel_nat_sect (measurable_one.indicator hs)).aemeasurable, hQ.def,
    ← lintegral_indicator_one hs, Measure.lintegral_compProd (measurable_one.indicator hs)]

theorem lintegral_snd_mul_imcInstAugMeasure {π π₀ : Measure X} [SigmaFinite π] [SigmaFinite π₀]
    (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 ≤ κ) {ϱ : X → ℝ} (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ)
    {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, (p.2 : ℝ≥0∞) * f p.1 ∂(imcInstAugMeasure π₀ R₀) =
      ENNReal.ofReal κ * ∫⁻ x, f x ∂π := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  have hm : Measurable fun p : X × ℕ ↦ (p.2 : ℝ≥0∞) * f p.1 :=
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp measurable_snd).mul
      (hf.comp measurable_fst)
  rw [imcInstAugMeasure_def, Measure.lintegral_compProd hm]
  have hinner : ∀ x : X, (∫⁻ n : ℕ, (n : ℝ≥0∞) * f x ∂R₀ x) = ENNReal.ofReal (ϱ x) * f x :=
    fun x ↦ by rw [lintegral_mul_const _ (measurable_of_countable _), hunb.lintegral_eq x]
  simp_rw [hinner]
  have hae : (fun x ↦ ENNReal.ofReal (ϱ x) * f x) =ᵐ[π₀]
      fun x ↦ ENNReal.ofReal (imcWeight π π₀ κ x) * f x := by
    filter_upwards [hϱ] with x hx; rw [hx]
  rw [lintegral_congr_ae hae]
  have hwd := lintegral_withDensity_eq_lintegral_mul π₀
    (f := fun x ↦ ENNReal.ofReal (imcWeight π π₀ κ x))
    (ENNReal.measurable_ofReal.comp (measurable_imcWeight π π₀ κ)) hf
  simp only [Pi.mul_apply] at hwd
  rw [← hwd, withDensity_imcWeight_eq habs hκ, lintegral_smul_measure, smul_eq_mul]

end ExtendedKernel

/-! ### 2. Extended Invariant Probability Measure and Existence -/

section InvariantMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Extended invariant measure `π̄` on `X × ℕ` associated with an instrumental measure `π₀`,
replica kernel `R₀`, and scaling factor `κ : ℝ`. -/
noncomputable def imcInvariantMeasure (π₀ : Measure X) (R₀ : Kernel X ℕ) (κ : ℝ) :
    Measure (X × ℕ) :=
  (ENNReal.ofReal κ)⁻¹ •
    Measure.sum fun k : ℕ ↦
      (π₀.withDensity (fun x ↦ R₀ x (Set.Ici (k + 1)))).map (fun x ↦ (x, k))

theorem imcInvariantMeasure_def (π₀ : Measure X) (R₀ : Kernel X ℕ) (κ : ℝ) :
    imcInvariantMeasure π₀ R₀ κ =
      (ENNReal.ofReal κ)⁻¹ •
        Measure.sum fun k : ℕ ↦
          (π₀.withDensity (fun x ↦ R₀ x (Set.Ici (k + 1)))).map (fun x ↦ (x, k)) := by rfl

@[simp, grind =]
theorem imcInvariantMeasure_apply (π₀ : Measure X) (R₀ : Kernel X ℕ) (κ : ℝ) {s : Set (X × ℕ)}
    (hs : MeasurableSet s) :
    imcInvariantMeasure π₀ R₀ κ s =
      (ENNReal.ofReal κ)⁻¹ *
        ∑' k : ℕ, ∫⁻ x in (fun x ↦ (x, k)) ⁻¹' s, R₀ x (Set.Ici (k + 1)) ∂π₀ := by
  rw [imcInvariantMeasure_def, smul_apply, Measure.sum_apply _ hs, smul_eq_mul]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hmk : Measurable fun x : X ↦ (x, k) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply hmk hs, withDensity_apply _ (hmk hs)]

theorem lintegral_imcInvariantMeasure_Ici (π₀ : Measure X) (R₀ : Kernel X ℕ) (κ : ℝ)
    {h : X × ℕ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p ∂(imcInvariantMeasure π₀ R₀ κ) =
      (ENNReal.ofReal κ)⁻¹ * ∑' k : ℕ, ∫⁻ x, R₀ x (Set.Ici (k + 1)) * h (x, k) ∂π₀ := by
  rw [imcInvariantMeasure_def, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hmk : Measurable fun x : X ↦ (x, k) := measurable_id.prodMk measurable_const
  rw [lintegral_map hh hmk]
  simpa only [Pi.mul_apply, Function.comp_apply] using
    lintegral_withDensity_eq_lintegral_mul π₀ (R₀.measurable_coe measurableSet_Ici) (hh.comp hmk)

theorem lintegral_imcInvariantMeasure_tail (π₀ : Measure X) (R₀ : Kernel X ℕ) [IsFiniteKernel R₀]
    (κ : ℝ) {h : X × ℕ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p ∂(imcInvariantMeasure π₀ R₀ κ) =
      (ENNReal.ofReal κ)⁻¹ * ∑' k : ℕ, ∫⁻ x,
        ENNReal.ofReal (repAcceptProb R₀ x) * remRepKernel R₀ x (Set.Ici k) * h (x, k) ∂π₀ := by
  rw [lintegral_imcInvariantMeasure_Ici π₀ R₀ κ hh]
  simp_rw [ofReal_repAcceptProb_mul_remRepKernel_Ici]

private theorem tsum_Ici_succ_mul_eq_tsum_range (μ : Measure ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, μ (Set.Ici (k + 1)) * f k) =
      ∑' m : ℕ, μ {m + 1} * ∑ k ∈ Finset.range (m + 1), f k := by
  have htail : ∀ k : ℕ, μ (Set.Ici (k + 1)) = ∑' m : ℕ, if k < m + 1 then μ {m + 1} else 0 :=
    fun k ↦ by
      rw [← lintegral_indicator_one measurableSet_Ici,
        lintegral_countable' ((Set.Ici (k + 1)).indicator 1),
        tsum_eq_zero_add' CompleteLattice.summable]
      have h0 : (Set.Ici (k + 1)).indicator (1 : ℕ → ℝ≥0∞) 0 * μ {0} = 0 := by simp
      rw [h0, zero_add]
      refine tsum_congr fun m ↦ ?_
      by_cases hkm : k < m + 1
      · simp [hkm, show m + 1 ∈ Set.Ici (k + 1) from mem_Ici.mpr (by omega)]
      · simp [hkm, show m + 1 ∉ Set.Ici (k + 1) from fun hc ↦ hkm (mem_Ici.mp hc)]
  calc (∑' k : ℕ, μ (Set.Ici (k + 1)) * f k)
    _ = ∑' k : ℕ, ∑' m : ℕ, (if k < m + 1 then μ {m + 1} * f k else 0) := by
        refine tsum_congr fun k ↦ ?_
        rw [htail k, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun m ↦ by split_ifs <;> simp
    _ = ∑' m : ℕ, ∑' k : ℕ, (if k < m + 1 then μ {m + 1} * f k else 0) := tsum_comm
    _ = ∑' m : ℕ, μ {m + 1} * ∑ k ∈ Finset.range (m + 1), f k := by
        refine tsum_congr fun m ↦ ?_
        rw [tsum_eq_sum (s := Finset.range (m + 1)) fun k hk ↦
          ite_eq_right_iff.mpr fun hlt ↦ (hk (Finset.mem_range.mpr hlt)).elim]
        rw [Finset.sum_congr rfl fun k hk ↦
          ite_eq_left_iff.mpr fun hnot ↦ (hnot (Finset.mem_range.mp hk)).elim,
          ← Finset.mul_sum]

/-- Tail-sum identity `∑' k, μ (Ici (k + 1)) = ∫⁻ n, n ∂μ` for any measure `μ` on `ℕ`. -/
theorem tsum_Ici_succ_eq_lintegral_nat (μ : Measure ℕ) :
    ∑' k : ℕ, μ (Set.Ici (k + 1)) = ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂μ := by
  have h1 := tsum_Ici_succ_mul_eq_tsum_range μ (fun _ ↦ (1 : ℝ≥0∞))
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  rw [h1, lintegral_countable' (fun n : ℕ ↦ (n : ℝ≥0∞))]
  conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  exact tsum_congr fun m ↦ mul_comm (μ {m + 1}) ((m + 1 : ℕ) : ℝ≥0∞)

theorem lintegral_imcInvariantMeasure_raw (π₀ : Measure X) (R₀ : Kernel X ℕ) (κ : ℝ)
    {h : X × ℕ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p ∂(imcInvariantMeasure π₀ R₀ κ) =
      (ENNReal.ofReal κ)⁻¹ * ∑' n : ℕ,
        ∫⁻ x, R₀ x {n} * (∑ k ∈ Finset.range n, h (x, k)) ∂π₀ := by
  rw [lintegral_imcInvariantMeasure_Ici π₀ R₀ κ hh]
  congr 1
  have hm1 : ∀ k : ℕ, Measurable fun x : X ↦ R₀ x (Set.Ici (k + 1)) * h (x, k) := fun k ↦
    (R₀.measurable_coe measurableSet_Ici).mul (hh.comp (measurable_id.prodMk measurable_const))
  have hm2 : ∀ m : ℕ, Measurable fun x : X ↦
      R₀ x {m + 1} * ∑ k ∈ Finset.range (m + 1), h (x, k) := fun m ↦
    (R₀.measurable_coe (measurableSet_singleton (m + 1))).mul
      (Finset.measurable_sum _ fun k _ ↦ hh.comp (measurable_id.prodMk measurable_const))
  rw [← lintegral_tsum fun k ↦ (hm1 k).aemeasurable,
    lintegral_congr fun x ↦ tsum_Ici_succ_mul_eq_tsum_range (R₀ x) (fun k ↦ h (x, k)),
    lintegral_tsum fun m ↦ (hm2 m).aemeasurable]
  conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp

theorem lintegral_imcInvariantMeasure_rem (π₀ : Measure X) (R₀ : Kernel X ℕ) [IsFiniteKernel R₀]
    (κ : ℝ) {h : X × ℕ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p ∂(imcInvariantMeasure π₀ R₀ κ) =
      (ENNReal.ofReal κ)⁻¹ * ∑' ℓ : ℕ,
        ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) * remRepKernel R₀ x {ℓ} *
          (∑ k ∈ Finset.range (ℓ + 1), h (x, k)) ∂π₀ := by
  rw [lintegral_imcInvariantMeasure_raw π₀ R₀ κ hh]
  congr 1
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, lintegral_const, zero_mul, zero_add]
  simp_rw [ofReal_repAcceptProb_mul_remRepKernel_singleton]

theorem map_fst_imcInvariantMeasure_eq_withDensity (π₀ : Measure X) (R₀ : Kernel X ℕ) (κ : ℝ) :
    (imcInvariantMeasure π₀ R₀ κ).map Prod.fst =
      (ENNReal.ofReal κ)⁻¹ • π₀.withDensity (fun x ↦ ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x)) := by
  ext A hA
  have hind_meas : Measurable ((Prod.fst ⁻¹' A).indicator (1 : X × ℕ → ℝ≥0∞)) :=
    measurable_one.indicator (measurable_fst hA)
  rw [Measure.map_apply measurable_fst hA, ← lintegral_indicator_one (measurable_fst hA),
    lintegral_imcInvariantMeasure_raw π₀ R₀ κ hind_meas, smul_apply, withDensity_apply _ hA,
    smul_eq_mul]
  congr 1
  have hsum_k : ∀ (n : ℕ) (x : X),
      (∑ k ∈ Finset.range n, (Prod.fst ⁻¹' A).indicator (1 : X × ℕ → ℝ≥0∞) (x, k)) =
        (n : ℝ≥0∞) * A.indicator 1 x := fun n x ↦ by
    have hpt : ∀ k, (Prod.fst ⁻¹' A).indicator (1 : X × ℕ → ℝ≥0∞) (x, k) = A.indicator 1 x :=
      fun _ ↦ rfl
    simp_rw [hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hsum_k]
  have hm_n : ∀ n : ℕ, Measurable fun x : X ↦ R₀ x {n} * ((n : ℝ≥0∞) * A.indicator 1 x) :=
    fun n ↦ (R₀.measurable_coe (measurableSet_singleton n)).mul
      (measurable_const.mul (measurable_one.indicator hA))
  rw [← lintegral_tsum fun n ↦ (hm_n n).aemeasurable, ← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  have hlin : ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x) = ∑' n : ℕ, R₀ x {n} * (n : ℝ≥0∞) := by
    rw [lintegral_countable' (fun n : ℕ ↦ (n : ℝ≥0∞))]
    exact tsum_congr fun n ↦ mul_comm _ _
  by_cases hx : x ∈ A <;> simp [hx, hlin]

/-- Invariance of `imcInvariantMeasure π₀ R₀ κ` under `imcKernel Q R₀` whenever `Q.Invariant π₀`. -/
theorem invariant_imcKernel_imcInvariantMeasure {Q : Kernel X X} [IsMarkovKernel Q]
    {R₀ : Kernel X ℕ} [IsSubMarkovKernel R₀] {π₀ : Measure X} [IsFiniteMeasure π₀]
    (hQ : Q.Invariant π₀) (κ : ℝ) :
    (imcKernel Q R₀).Invariant (imcInvariantMeasure π₀ R₀ κ) := by
  let S := imcAcceptKernel Q R₀
  let R := remRepKernel R₀
  let P := imcKernel Q R₀
  let ν_acc := π₀.withDensity (fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x))
  have hm_acc : Measurable fun x ↦ ENNReal.ofReal (repAcceptProb R₀ x) :=
    ENNReal.measurable_ofReal.comp (measurable_repAcceptProb R₀)
  have hS_inv : S.Invariant ν_acc := invariant_imcAcceptKernel_withDensity hQ R₀
  ext s hs
  rw [Measure.bind_apply hs P.aemeasurable,
    lintegral_imcInvariantMeasure_tail π₀ R₀ κ (P.measurable_coe hs),
    ← lintegral_indicator_one hs,
    lintegral_imcInvariantMeasure_tail π₀ R₀ κ (measurable_one.indicator hs)]
  congr 1
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have hk0 : ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) * R x (Set.Ici 0) * P (x, 0) s ∂π₀ =
      ∑' n' : ℕ, ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) * R x {n'} *
        s.indicator 1 (x, n') ∂π₀ := by
    have hIci0 : ∀ x, R x (Set.Ici 0) = 1 := fun x ↦ by
      rw [show Set.Ici (0 : ℕ) = Set.univ from eq_univ_of_forall Nat.zero_le]
      exact measure_univ
    simp_rw [hIci0, mul_one]
    have hP0_meas : Measurable fun x ↦ P (x, 0) s :=
      (P.measurable_coe hs).comp (measurable_id.prodMk measurable_const)
    have hm_R : Measurable fun x' ↦ ∫⁻ n', s.indicator 1 (x', n') ∂R x' :=
      measurable_kernel_nat_sect (measurable_one.indicator hs)
    have hbind_S : ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) * P (x, 0) s ∂π₀ =
        ∫⁻ x', (∫⁻ n', s.indicator 1 (x', n') ∂R x') ∂ν_acc := by
      have hP0_eq : ∀ x, P (x, 0) s =
          ∫⁻ x', (∫⁻ n', s.indicator 1 (x', n') ∂R x') ∂(S x) := fun x ↦ by
        rw [← lintegral_indicator_one hs, imcKernel_zero,
          Measure.lintegral_compProd (measurable_one.indicator hs)]
      have hwd := lintegral_withDensity_eq_lintegral_mul π₀ hm_acc hP0_meas
      simp only [Pi.mul_apply] at hwd
      rw [← hwd]
      simp_rw [hP0_eq]
      rw [← Measure.lintegral_bind S.aemeasurable hm_R.aemeasurable, hS_inv.def]
    rw [hbind_S, lintegral_withDensity_eq_lintegral_mul π₀ hm_acc hm_R]
    simp only [Pi.mul_apply]
    have hcount : ∀ x, ENNReal.ofReal (repAcceptProb R₀ x) *
          (∫⁻ n', s.indicator 1 (x, n') ∂R x) =
        ∑' n' : ℕ, ENNReal.ofReal (repAcceptProb R₀ x) * R x {n'} * s.indicator 1 (x, n') :=
      fun x ↦ by
        rw [lintegral_countable' (fun n' ↦ s.indicator 1 (x, n')), ← ENNReal.tsum_mul_left]
        refine tsum_congr fun n' ↦ ?_
        rw [mul_comm (s.indicator 1 (x, n')), mul_assoc]
    simp_rw [hcount]
    exact lintegral_tsum fun n' ↦
      ((hm_acc.mul (R.measurable_coe (measurableSet_singleton n'))).mul
        ((measurable_one.indicator hs).comp (measurable_id.prodMk measurable_const))).aemeasurable
  have hk_succ : ∀ n' : ℕ,
      ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) * R x (Set.Ici (n' + 1)) * P (x, n' + 1) s ∂π₀ =
        ∫⁻ x, ENNReal.ofReal (repAcceptProb R₀ x) * R x (Set.Ici (n' + 1)) *
          s.indicator 1 (x, n') ∂π₀ := fun n' ↦ by
    refine lintegral_congr fun x ↦ ?_
    rw [imcKernel_succ, Measure.dirac_apply' _ hs]
  rw [tsum_congr hk_succ, hk0, ← tsum_add]
  refine tsum_congr fun n' ↦ ?_
  have hm_l : Measurable fun x : X ↦
      ENNReal.ofReal (repAcceptProb R₀ x) * R x {n'} * s.indicator 1 (x, n') :=
    (hm_acc.mul (R.measurable_coe (measurableSet_singleton n'))).mul
      ((measurable_one.indicator hs).comp (measurable_id.prodMk measurable_const))
  rw [← lintegral_add_left hm_l]
  refine lintegral_congr fun x ↦ ?_
  have hIci_split : R x {n'} + R x (Set.Ici (n' + 1)) = R x (Set.Ici n') := by
    have hu : ({n'} : Set ℕ) ∪ Set.Ici (n' + 1) = Set.Ici n' := by
      ext j; simp only [mem_union, mem_singleton_iff, mem_Ici]; omega
    have hd : Disjoint ({n'} : Set ℕ) (Set.Ici (n' + 1)) :=
      Set.disjoint_singleton_left.mpr (fun hmem ↦ Nat.not_succ_le_self n' hmem)
    rw [← measure_union hd measurableSet_Ici, hu]
  calc ENNReal.ofReal (repAcceptProb R₀ x) * R x {n'} * s.indicator 1 (x, n') +
        ENNReal.ofReal (repAcceptProb R₀ x) * R x (Set.Ici (n' + 1)) * s.indicator 1 (x, n')
    _ = ENNReal.ofReal (repAcceptProb R₀ x) * (R x {n'} + R x (Set.Ici (n' + 1))) *
          s.indicator 1 (x, n') := by ring
    _ = ENNReal.ofReal (repAcceptProb R₀ x) * R x (Set.Ici n') *
          s.indicator 1 (x, n') := by rw [hIci_split]

theorem map_fst_imcInvariantMeasure {π π₀ : Measure X} [SigmaFinite π] [SigmaFinite π₀]
    (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ} (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ)
    {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ) :
    (imcInvariantMeasure π₀ R₀ κ).map Prod.fst = π := by
  rw [map_fst_imcInvariantMeasure_eq_withDensity]
  have hae : (fun x ↦ ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(R₀ x)) =ᵐ[π₀]
      fun x ↦ ENNReal.ofReal (imcWeight π π₀ κ x) := by
    filter_upwards [hϱ] with x hx; rw [hunb.lintegral_eq x, hx]
  rw [withDensity_congr_ae hae, withDensity_imcWeight_eq habs hκ.le, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hκ).ne' ENNReal.ofReal_ne_top, one_smul]

theorem isProbabilityMeasure_imcInvariantMeasure {π π₀ : Measure X} [IsProbabilityMeasure π]
    [SigmaFinite π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ) :
    IsProbabilityMeasure (imcInvariantMeasure π₀ R₀ κ) := by
  refine ⟨?_⟩
  have hmap := congrArg (fun ν : Measure X ↦ ν Set.univ)
    (map_fst_imcInvariantMeasure habs hκ hϱ hunb)
  rwa [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    IsProbabilityMeasure.measure_univ (μ := π)] at hmap

end InvariantMeasure

end Papers.arxiv_2207_08271
