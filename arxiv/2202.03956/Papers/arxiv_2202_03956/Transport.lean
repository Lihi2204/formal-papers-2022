module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Michael Gastpar,
   "From Generalisation Error to Transportation-cost Inequalities and Back", arXiv:2202.03956
   (v1), https://arxiv.org/abs/2202.03956. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Transport
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.InformationTheory.Renyi.Hellinger
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Transportation-Cost Inequalities, Bobkov–Götze Duality, and Hamming Spaces

This module formalizes the transportation-cost framework of Amedeo Roberto Esposito and Michael
Gastpar, *From Generalisation Error to Transportation-cost Inequalities and Back*
(`arXiv:2202.03956v1`, Section II):

* **Section II, Definition 1 ($p$-Wasserstein distance)**:
  `Papers.arxiv_2202_03956.wassersteinDist` defines the real-valued `p`-Wasserstein distance
  `(TauCeti.wassersteinEDist p μ ν).toReal`, and
  `Papers.arxiv_2202_03956.wassersteinEDist_eq_iInf_lintegral_rpow` expresses
  `TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν` for `1 ≤ p` directly as the infimum over
  couplings of `(∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / p)`.
* **Section II, Definition 2 ($L^p$-Transportation-Cost Inequality `T_p(c)`)**:
  `Papers.arxiv_2202_03956.HasLpTransportEntropy` defines `T_p(c)` via
  `TauCeti.wassersteinEDist p μ ν ^ 2 ≤ 2 * c * klDiv ν μ` for all probability measures `ν ≪ μ`
  with finite relative entropy, together with `Papers.arxiv_2202_03956.hasLpTransportEntropy_def`,
  `Papers.arxiv_2202_03956.hasLpTransportEntropy_iff`,
  `Papers.arxiv_2202_03956.HasLpTransportEntropy.mono`, and the `p = 1` identification
  `Papers.arxiv_2202_03956.hasLpTransportEntropy_one_iff_hasTransportEntropy` with
  `InformationTheory.HasTransportEntropy`.
* **Section II, Theorem$^\diamond$ (Bobkov–Götze equivalence)**:
  `Papers.arxiv_2202_03956.bobkovGotze_equivalence` and
  `Papers.arxiv_2202_03956.bobkovGotze_integral_exp_equivalence` establish the equivalence between
  `T₁(c)` and `c`-sub-Gaussian concentration of centered `1`-Lipschitz functions.
* **Section II, Example 1 (Discrete space with Hamming metric)**:
  `Papers.arxiv_2202_03956.two_mul_wassersteinEDist_one_eq_etvDist_of_discrete` and
  `Papers.arxiv_2202_03956.wassersteinEDist_one_eq_ofReal_tvDist_div_two_of_discrete` identify the
  `1`-Wasserstein distance on a discrete metric space with total variation (noting Mathlib's
  `MeasureTheory.tvDist μ ν = (etvDist μ ν).toReal` carries the signed-measure norm factor `2`),
  `Papers.arxiv_2202_03956.hasTransportEntropy_quarter_of_discrete` and
  `Papers.arxiv_2202_03956.hasLpTransportEntropy_one_quarter_of_discrete` deduce `T₁(1 / 4)` from
  Pinsker's inequality, and `Papers.arxiv_2202_03956.hamming_unit_dist_eq`,
  `Papers.arxiv_2202_03956.hasTransportEntropy_hamming_unit_quarter`,
  `Papers.arxiv_2202_03956.hasTransportEntropy_hamming_bool_quarter`, and
  `Papers.arxiv_2202_03956.exists_hamming_bool_wassersteinEDist_one_ne_ofReal_tvDist` instantiate
  the results on Mathlib's `Hamming`.

## Main declarations

* `Papers.arxiv_2202_03956.wassersteinDist`,
  `Papers.arxiv_2202_03956.wassersteinDist_def`: real-valued `p`-Wasserstein distance
  `(TauCeti.wassersteinEDist p μ ν).toReal`.
* `Papers.arxiv_2202_03956.wassersteinEDist_eq_iInf_lintegral_rpow`: infimum-of-couplings
  representation of `TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν` for `1 ≤ p`.
* `Papers.arxiv_2202_03956.HasLpTransportEntropy`,
  `Papers.arxiv_2202_03956.hasLpTransportEntropy_def`,
  `Papers.arxiv_2202_03956.hasLpTransportEntropy_iff`,
  `Papers.arxiv_2202_03956.HasLpTransportEntropy.mono`,
  `Papers.arxiv_2202_03956.hasLpTransportEntropy_one_iff_hasTransportEntropy`:
  $L^p$-transportation-cost inequality `T_p(c)` and equivalence with `HasTransportEntropy` at
  `p = 1`.
* `Papers.arxiv_2202_03956.bobkovGotze_equivalence`,
  `Papers.arxiv_2202_03956.bobkovGotze_integral_exp_equivalence`: Bobkov–Götze equivalence in
  `HasSubgaussianMGF` and exponential-integral forms.
* `Papers.arxiv_2202_03956.two_mul_wassersteinEDist_one_eq_etvDist_of_discrete`,
  `Papers.arxiv_2202_03956.wassersteinEDist_one_eq_ofReal_tvDist_div_two_of_discrete`,
  `Papers.arxiv_2202_03956.hasTransportEntropy_quarter_of_discrete`,
  `Papers.arxiv_2202_03956.hasLpTransportEntropy_one_quarter_of_discrete`: discrete Hamming metric
  identification with total variation and `T₁(1 / 4)` Pinsker bound.
* `Papers.arxiv_2202_03956.hamming_unit_dist_eq`,
  `Papers.arxiv_2202_03956.hasTransportEntropy_hamming_unit_quarter`,
  `Papers.arxiv_2202_03956.hasTransportEntropy_hamming_bool_quarter`,
  `Papers.arxiv_2202_03956.exists_hamming_bool_wassersteinEDist_one_ne_ofReal_tvDist`:
  single-coordinate `Hamming (fun _ : Unit ↦ α)` and concrete `Hamming (fun _ : Unit ↦ Bool)`
  instantiations.

## Source correspondence

* `conference_041818.tex` (`arXiv:2202.03956v1`):
  Section II Definition 1 (lines 150–153), Definition 2 (, Eq. `(3)`),
  Theorem$^\diamond$ (Eqs. `(4)`–`(5)`), and Example 1 (lines 185–187).

## Formalization Notes

* Theorem$^\diamond$ (Eq. `(4)`, lines 176–178 of `arXiv:2202.03956v1`) omits the centering
  condition `∫ x, f x ∂μ = 0` on `1`-Lipschitz functions `f`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_03956

/-! ### Real-valued Wasserstein distance and Section II Definition 1 -/

section DefinitionOne

/-- Real-valued `p`-Wasserstein distance between measures `μ` and `ν`, defined as
`(TauCeti.wassersteinEDist p μ ν).toReal`. -/
noncomputable def wassersteinDist {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (p : ℝ≥0∞) (μ ν : Measure X) : ℝ :=
  (TauCeti.wassersteinEDist p μ ν).toReal

/-- Definitional unfolding of `Papers.arxiv_2202_03956.wassersteinDist`. -/
theorem wassersteinDist_def {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (p : ℝ≥0∞) (μ ν : Measure X) :
    wassersteinDist p μ ν = (TauCeti.wassersteinEDist p μ ν).toReal := by rfl

/-- Infimum-of-couplings representation of the `p`-Wasserstein distance: for `1 ≤ p` and a jointly
measurable ground extended distance, `TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν` equals the
infimum over all couplings `γ` of `μ` and `ν` of `(∫⁻ z, edist z.1 z.2 ^ p ∂γ) ^ (1 / p)`. -/
theorem wassersteinEDist_eq_iInf_lintegral_rpow {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ} (hp : 1 ≤ p) (μ ν : Measure X) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν =
      ⨅ (γ : Measure (X × X)) (_ : TauCeti.IsCoupling γ μ ν),
        (∫⁻ z, edist z.1 z.2 ^ p ∂γ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [TauCeti.wassersteinEDist_eq_transportCost_rpow hd hq0 hqtop μ ν,
    ENNReal.toReal_ofReal hp0.le, TauCeti.transportCost_def]
  refine le_antisymm
    (le_iInf₂ fun γ hγ ↦ ENNReal.rpow_le_rpow (iInf₂_le γ hγ) (by positivity)) ?_
  set R : ℝ≥0∞ := ⨅ (γ : Measure (X × X)) (_ : TauCeti.IsCoupling γ μ ν),
    (∫⁻ z, edist z.1 z.2 ^ p ∂γ) ^ (1 / p)
  have hRp : R ^ p ≤ ⨅ (γ : Measure (X × X)) (_ : TauCeti.IsCoupling γ μ ν),
      ∫⁻ z, edist z.1 z.2 ^ p ∂γ := by
    refine le_iInf₂ fun γ hγ ↦ ?_
    calc R ^ p ≤ ((∫⁻ z, edist z.1 z.2 ^ p ∂γ) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow (iInf₂_le γ hγ) hp0.le
      _ = ∫⁻ z, edist z.1 z.2 ^ p ∂γ := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  calc R = (R ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (⨅ (γ : Measure (X × X)) (_ : TauCeti.IsCoupling γ μ ν),
          ∫⁻ z, edist z.1 z.2 ^ p ∂γ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hRp (by positivity)

end DefinitionOne

/-! ### Section II Definition 2: $L^p$-Transportation-Cost Inequality $T_p(c)$ -/

section LpTransportEntropy

private lemma wassersteinEDist_comm_raw {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (p : ℝ≥0∞) (μ ν : Measure X) :
    TauCeti.wassersteinEDist p μ ν = TauCeti.wassersteinEDist p ν μ := by
  have hle (A B : Measure X) : TauCeti.wassersteinEDist p B A ≤ TauCeti.wassersteinEDist p A B := by
    refine TauCeti.le_wassersteinEDist fun γ hγ ↦ ?_
    refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_map_swap_iff.2 hγ) p).trans_eq ?_
    change eLpNorm (fun z : X × X ↦ edist z.1 z.2) p
      (γ.map (MeasurableEquiv.prodComm : X × X ≃ᵐ X × X)) = _
    rw [MeasurableEquiv.prodComm.measurableEmbedding.eLpNorm_map_measure]
    exact eLpNorm_congr_ae (.of_forall fun z ↦ edist_comm z.2 z.1)
  exact le_antisymm (hle ν μ) (hle μ ν)

/-- A measure `μ` satisfies the $L^p$-transportation-cost inequality `T_p(c)` (`c : ℝ≥0`) if for
every probability measure `ν` with `ν ≪ μ` and `klDiv ν μ ≠ ∞`,
`TauCeti.wassersteinEDist p μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv ν μ`. -/
def HasLpTransportEntropy {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (p : ℝ≥0∞) (μ : Measure X) (c : ℝ≥0) : Prop :=
  ∀ ν : Measure X, IsProbabilityMeasure ν → ν ≪ μ → klDiv ν μ ≠ ∞ →
    TauCeti.wassersteinEDist p μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv ν μ

/-- Definitional unfolding of `Papers.arxiv_2202_03956.HasLpTransportEntropy`. -/
theorem hasLpTransportEntropy_def {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (p : ℝ≥0∞) (μ : Measure X) (c : ℝ≥0) :
    HasLpTransportEntropy p μ c =
      (∀ ν : Measure X, IsProbabilityMeasure ν → ν ≪ μ → klDiv ν μ ≠ ∞ →
        TauCeti.wassersteinEDist p μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv ν μ) := by rfl

/-- Logical characterization of `Papers.arxiv_2202_03956.HasLpTransportEntropy`. -/
@[simp, grind =]
theorem hasLpTransportEntropy_iff {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    {p : ℝ≥0∞} {μ : Measure X} {c : ℝ≥0} :
    HasLpTransportEntropy p μ c ↔
      ∀ ν : Measure X, IsProbabilityMeasure ν → ν ≪ μ → klDiv ν μ ≠ ∞ →
        TauCeti.wassersteinEDist p μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv ν μ := by rfl

/-- Monotonicity of `HasLpTransportEntropy` in the constant `c`: if `μ` satisfies `T_p(c₁)` and
`c₁ ≤ c₂`, then `μ` satisfies `T_p(c₂)`. -/
theorem HasLpTransportEntropy.mono {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    {p : ℝ≥0∞} {μ : Measure X} {c₁ c₂ : ℝ≥0}
    (h : HasLpTransportEntropy p μ c₁) (hc : c₁ ≤ c₂) :
    HasLpTransportEntropy p μ c₂ := by
  intro ν hν hνμ hkl
  refine (h ν hν hνμ hkl).trans ?_
  gcongr

/-- At exponent `p = 1`, `HasLpTransportEntropy 1 μ c` is equivalent to
`InformationTheory.HasTransportEntropy μ c`. -/
theorem hasLpTransportEntropy_one_iff_hasTransportEntropy {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {c : ℝ≥0} :
    HasLpTransportEntropy 1 μ c ↔ HasTransportEntropy μ c := by
  rw [hasLpTransportEntropy_iff, hasTransportEntropy_iff]
  refine ⟨fun h ν hν hkl ↦ ?_, fun h ν hν _ hkl ↦ ?_⟩
  · rw [wassersteinEDist_comm_raw]
    exact h ν hν (klDiv_ne_top_iff.mp hkl).1 hkl
  · rw [wassersteinEDist_comm_raw]
    exact h ν hν hkl

end LpTransportEntropy

/-! ### Section II Theorem$^\diamond$: Bobkov–Götze Equivalence -/

section BobkovGotze

/-- **Bobkov–Götze equivalence**: for a probability measure `μ` with finite first moment on a
second-countable pseudometric space equipped with a standard Borel `σ`-algebra containing the open
sets, every `1`-Lipschitz function `f : X → ℝ` has `c`-sub-Gaussian centered moment-generating
function under `μ` if and only if `μ` satisfies `HasLpTransportEntropy 1 μ c`. -/
theorem bobkovGotze_equivalence {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ) (c : ℝ≥0) :
    (∀ f : X → ℝ, LipschitzWith 1 f →
        HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) c μ) ↔
      HasLpTransportEntropy 1 μ c :=
  (hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF hμ).symm.trans
    hasLpTransportEntropy_one_iff_hasTransportEntropy.symm

/-- **Bobkov–Götze equivalence (explicit exponential-integral form)**: under the hypotheses of
`bobkovGotze_equivalence`, `HasLpTransportEntropy 1 μ c` holds if and only if for every
`1`-Lipschitz `f : X → ℝ` and every `lam : ℝ`, `x ↦ Real.exp (lam * (f x - ∫ y, f y ∂μ))` is
`μ`-integrable and its integral is at most `Real.exp (c * lam ^ 2 / 2)`. -/
theorem bobkovGotze_integral_exp_equivalence {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ) (c : ℝ≥0) :
    (∀ f : X → ℝ, LipschitzWith 1 f → ∀ lam : ℝ,
        Integrable (fun x ↦ Real.exp (lam * (f x - ∫ y, f y ∂μ))) μ ∧
          ∫ x, Real.exp (lam * (f x - ∫ y, f y ∂μ)) ∂μ ≤ Real.exp (c * lam ^ 2 / 2)) ↔
      HasLpTransportEntropy 1 μ c :=
  (hasTransportEntropy_iff_forall_lipschitzWith_integral_exp_le hμ).symm.trans
    hasLpTransportEntropy_one_iff_hasTransportEntropy.symm

end BobkovGotze

/-! ### Section II Example 1: Discrete Space with Hamming Metric -/

section DiscreteHamming

private lemma dist_le_one_of_discrete {X : Type*} [MetricSpace X]
    (hd : ∀ x y : X, (x = y → dist x y = 0) ∧ (x ≠ y → dist x y = 1)) (x y : X) :
    dist x y ≤ 1 := by
  by_cases h : x = y
  · rw [(hd x y).1 h]; exact zero_le_one
  · rw [(hd x y).2 h]

private lemma hasFiniteMoment_one_of_discrete {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    (hd : ∀ x y : X, (x = y → dist x y = 0) ∧ (x ≠ y → dist x y = 1))
    (μ : Measure X) [IsProbabilityMeasure μ] :
    TauCeti.HasFiniteMoment 1 μ := by
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  refine TauCeti.hasFiniteMoment_def.mpr ⟨x₀, MemLp.of_eNorm_bound (C := 1)
    measurable_edist_right.aestronglyMeasurable ENNReal.one_ne_top (.of_forall fun y ↦ ?_)⟩
  rw [eNorm_eq_self, edist_dist, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (dist_le_one_of_discrete hd x₀ y)

/-- On a metric space with the discrete Hamming metric (`dist x y = 0` for `x = y` and `1`
for `x ≠ y`), twice the `1`-Wasserstein distance between two probability measures equals Mathlib's
extended total variation distance `etvDist μ ν`. -/
theorem two_mul_wassersteinEDist_one_eq_etvDist_of_discrete {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X]
    (hd : ∀ x y : X, (x = y → dist x y = 0) ∧ (x ≠ y → dist x y = 1))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    2 * TauCeti.wassersteinEDist 1 μ ν = etvDist μ ν := by
  have hμ := hasFiniteMoment_one_of_discrete hd μ
  have hν := hasFiniteMoment_one_of_discrete hd ν
  rw [TauCeti.wassersteinEDist_one_eq_iSup hμ hν, etvDist_eq_two_mul_iSup_sub (by simp)]
  congr 1
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) (iSup₂_le fun A hA ↦ ?_)
  · obtain ⟨x₀⟩ := μ.nonempty_of_neZero
    have hosc : ∀ x y : X, |f x - f y| ≤ 1 := fun x y ↦ by
      have h1 := hf.dist_le_mul x y
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
      exact h1.trans (dist_le_one_of_discrete hd x y)
    have hne : (Set.range f).Nonempty := ⟨f x₀, x₀, rfl⟩
    have hbddAbove : BddAbove (Set.range f) := ⟨f x₀ + 1, by
      rintro _ ⟨y, rfl⟩
      linarith [(abs_le.mp (hosc y x₀)).2]⟩
    have hbddBelow : BddBelow (Set.range f) := ⟨f x₀ - 1, by
      rintro _ ⟨y, rfl⟩
      linarith [(abs_le.mp (hosc y x₀)).1]⟩
    set a : ℝ := sInf (Set.range f)
    set b : ℝ := sSup (Set.range f)
    have hba : b - a ≤ 1 := by
      have h1 : ∀ y : X, b - 1 ≤ f y := fun y ↦ by
        have hby : b ≤ f y + 1 := csSup_le hne (by
          rintro _ ⟨x, rfl⟩
          linarith [(abs_le.mp (hosc x y)).2])
        linarith
      have h2 : b - 1 ≤ a := le_csInf hne (by rintro _ ⟨y, rfl⟩; exact h1 y)
      linarith
    let c : ℝ := (a + b) / 2
    let g : X → ℝ := fun x ↦ f x - c
    have hg_bd : ∀ x : X, |g x| ≤ 1 / 2 := fun x ↦ by
      have hax : a ≤ f x := csInf_le hbddBelow ⟨x, rfl⟩
      have hxb : f x ≤ b := le_csSup hbddAbove ⟨x, rfl⟩
      rw [abs_le]
      constructor <;> dsimp [g, c] <;> linarith
    have hg_int_diff : ∫ x, f x ∂μ - ∫ x, f x ∂ν = ∫ x, g x ∂μ - ∫ x, g x ∂ν := by
      rw [integral_sub (hμ.integrable_of_lipschitzWith hf) (integrable_const _),
        integral_sub (hν.integrable_of_lipschitzWith hf) (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul, sub_sub_sub_cancel_right]
    set ρ : Measure X := μ + ν
    have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
    have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
    have hg_meas : Measurable g := (hf.continuous.sub continuous_const).measurable
    have hp_int : Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal * g x) ρ := by
      refine ((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ρ)).const_mul (1 / 2)).mono'
        ((μ.measurable_rnDeriv ρ).ennreal_toReal.mul hg_meas).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_bd x) ENNReal.toReal_nonneg
    have hq_int : Integrable (fun x ↦ (ν.rnDeriv ρ x).toReal * g x) ρ := by
      refine ((Measure.integrable_toReal_rnDeriv (μ := ν) (ν := ρ)).const_mul (1 / 2)).mono'
        ((ν.measurable_rnDeriv ρ).ennreal_toReal.mul hg_meas).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_bd x) ENNReal.toReal_nonneg
    have hdiff_eq : ∫ x, g x ∂μ - ∫ x, g x ∂ν =
        ∫ x, g x * ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) ∂ρ := by
      rw [← integral_toReal_rnDeriv_mul hμρ, ← integral_toReal_rnDeriv_mul hνρ,
        ← integral_sub hp_int hq_int]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      ring
    have hrn_diff_int : Integrable (fun x ↦ |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal|) ρ :=
      (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
    have hprod_int :
        Integrable (fun x ↦ g x * ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal)) ρ := by
      refine (hp_int.sub hq_int).congr (.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply]
      ring
    have hle_real : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤
        (1 / 2 : ℝ) * ∫ x, |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal| ∂ρ := by
      rw [hg_int_diff, hdiff_eq, ← integral_const_mul]
      refine integral_mono hprod_int (hrn_diff_int.const_mul (1 / 2)) fun x ↦ ?_
      calc g x * ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal)
          ≤ |g x * ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal)| := le_abs_self _
        _ = |g x| * |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal| := abs_mul _ _
        _ ≤ (1 / 2) * |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal| :=
            mul_le_mul_of_nonneg_right (hg_bd x) (abs_nonneg _)
    have hetv_eq : ENNReal.ofReal
        (∫ x, |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal| ∂ρ) = etvDist μ ν := by
      rw [etvDist_eq_lintegral_rnDeriv,
        ofReal_integral_eq_lintegral_ofReal hrn_diff_int (.of_forall fun _ ↦ abs_nonneg _)]
    calc ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν)
        ≤ ENNReal.ofReal
            ((1 / 2 : ℝ) * ∫ x, |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal| ∂ρ) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (1 / 2) * etvDist μ ν := by
          rw [ENNReal.ofReal_mul (by norm_num), hetv_eq]
      _ = ⨆ (B : Set X) (_ : MeasurableSet B), μ B - ν B := by
          rw [etvDist_eq_two_mul_iSup_sub (by simp), ← mul_assoc,
            ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
            ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  · classical
    let f : X → ℝ := A.indicator 1
    have hf : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      by_cases hxy : x = y
      · rw [hxy, sub_self, abs_zero, dist_self]
      · rw [(hd x y).2 hxy]
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [f, hx, hy]
    refine le_iSup₂_of_le f hf ?_
    dsimp only [f]
    rw [integral_indicator_one hA, integral_indicator_one hA]
    by_cases hle : ν A ≤ μ A
    · rw [ENNReal.ofReal_sub _ measureReal_nonneg,
        ofReal_measureReal (measure_ne_top μ A), ofReal_measureReal (measure_ne_top ν A)]
    · rw [tsub_eq_zero_of_le (le_of_not_ge hle)]
      exact bot_le

/-- On a metric space with the discrete Hamming metric (`dist x y = 0` for `x = y` and `1`
for `x ≠ y`), the `1`-Wasserstein distance between two probability measures equals
`ENNReal.ofReal (tvDist μ ν / 2)` (half of Mathlib's signed-measure total variation norm
`tvDist μ ν`). -/
theorem wassersteinEDist_one_eq_ofReal_tvDist_div_two_of_discrete {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [StandardBorelSpace X]
    (hd : ∀ x y : X, (x = y → dist x y = 0) ∧ (x ≠ y → dist x y = 1))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν = ENNReal.ofReal (tvDist μ ν / 2) := by
  have h2 := two_mul_wassersteinEDist_one_eq_etvDist_of_discrete hd μ ν
  have hetv_top : etvDist μ ν ≠ ∞ := etvDist_ne_top μ ν
  rw [tvDist, ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_div,
    ENNReal.ofReal_toReal (ENNReal.div_ne_top hetv_top (by norm_num)), ← h2,
    div_eq_mul_inv, mul_right_comm,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- Every probability measure `μ` on a metric space with the discrete Hamming metric
(`dist x y = 0` for `x = y` and `1` for `x ≠ y`) satisfies `HasTransportEntropy μ (1 / 4)`
(`T₁(1 / 4)`). -/
theorem hasTransportEntropy_quarter_of_discrete {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X]
    (hd : ∀ x y : X, (x = y → dist x y = 0) ∧ (x ≠ y → dist x y = 1))
    (μ : Measure X) [IsProbabilityMeasure μ] :
    HasTransportEntropy μ (1 / 4) := by
  rw [hasTransportEntropy_iff]
  intro ν hν _
  have hw : TauCeti.wassersteinEDist 1 ν μ = etvDist ν μ / 2 := by
    rw [← two_mul_wassersteinEDist_one_eq_etvDist_of_discrete hd ν μ,
      div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_mul]
  calc TauCeti.wassersteinEDist 1 ν μ ^ 2
      = (etvDist ν μ / 2) ^ 2 := by rw [hw]
    _ = etvDist ν μ ^ 2 / 4 := by
        rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow,
          show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num, ← div_eq_mul_inv]
    _ ≤ (2 * klDiv ν μ) / 4 := by
        gcongr
        exact TauCeti.etvDist_sq_le_two_mul_klDiv
    _ = 2 * ((1 / 4 : ℝ≥0) : ℝ≥0∞) * klDiv ν μ := by
        rw [show ((1 / 4 : ℝ≥0) : ℝ≥0∞) = 1 / 4 by norm_num]
        simp only [div_eq_mul_inv, one_mul]
        ring

/-- Every probability measure `μ` on a metric space with the discrete Hamming metric
(`dist x y = 0` for `x = y` and `1` for `x ≠ y`) satisfies `HasLpTransportEntropy 1 μ (1 / 4)`. -/
theorem hasLpTransportEntropy_one_quarter_of_discrete {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X]
    (hd : ∀ x y : X, (x = y → dist x y = 0) ∧ (x ≠ y → dist x y = 1))
    (μ : Measure X) [IsProbabilityMeasure μ] :
    HasLpTransportEntropy 1 μ (1 / 4) :=
  hasLpTransportEntropy_one_iff_hasTransportEntropy.mpr
    (hasTransportEntropy_quarter_of_discrete hd μ)

/-- Distance characterization on Mathlib's single-coordinate Hamming space
`Hamming (fun _ : Unit ↦ α)`: `dist x y = 0` when `x = y` and `1` when `x ≠ y`. -/
theorem hamming_unit_dist_eq {α : Type*} [DecidableEq α]
    (x y : Hamming (fun _ : Unit ↦ α)) :
    (x = y → dist x y = 0) ∧ (x ≠ y → dist x y = 1) := by
  refine ⟨fun h ↦ by rw [h, dist_self], fun h ↦ ?_⟩
  rw [Hamming.dist_eq_hammingDist]
  have hne : Hamming.ofHamming x ≠ Hamming.ofHamming y := Hamming.ofHamming_inj.not.mpr h
  have hpos : 0 < hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) :=
    hammingDist_pos.mpr hne
  have hle : hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) ≤ 1 := by
    simpa using (hammingDist_le_card_fintype (x := Hamming.ofHamming x) (y := Hamming.ofHamming y))
  have heq : hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) = 1 := by omega
  rw [heq, Nat.cast_one]

/-- Borel measurable space on `Hamming (fun _ : Unit ↦ α)`. -/
local instance instMeasurableSpaceHammingUnit {α : Type*} [DecidableEq α] :
    MeasurableSpace (Hamming (fun _ : Unit ↦ α)) :=
  borel (Hamming (fun _ : Unit ↦ α))

/-- `Hamming (fun _ : Unit ↦ α)` is a Borel space. -/
local instance instBorelSpaceHammingUnit {α : Type*} [DecidableEq α] :
    BorelSpace (Hamming (fun _ : Unit ↦ α)) :=
  ⟨rfl⟩

/-- `Hamming (fun _ : Unit ↦ α)` is a Polish space when `α` is countable. -/
local instance instPolishSpaceHammingUnit {α : Type*} [Countable α] [DecidableEq α] :
    PolishSpace (Hamming (fun _ : Unit ↦ α)) := by
  have : Countable (Hamming (fun _ : Unit ↦ α)) := inferInstanceAs (Countable (Unit → α))
  have : CompleteSpace (Hamming (fun _ : Unit ↦ α)) :=
    Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
      rcases Metric.cauchySeq_iff.mp hu 1 zero_lt_one with ⟨N, hN⟩
      refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
      have hd : dist (u n) (u N) < 1 := hN n hn N le_rfl
      by_contra hne
      rw [(hamming_unit_dist_eq (u n) (u N)).2 hne] at hd
      exact lt_irrefl 1 hd
  infer_instance

local instance instStandardBorelSpaceHammingUnit {α : Type*} [Countable α] [DecidableEq α] :
    StandardBorelSpace (Hamming (fun _ : Unit ↦ α)) :=
  ⟨⟨_, inferInstance, inferInstance⟩⟩

/-- Every probability measure `μ` on `Hamming (fun _ : Unit ↦ α)` (`α` countable with decidable
equality) satisfies `HasTransportEntropy μ (1 / 4)` (`T₁(1 / 4)`). -/
theorem hasTransportEntropy_hamming_unit_quarter {α : Type*} [Countable α] [DecidableEq α]
    (μ : Measure (Hamming (fun _ : Unit ↦ α))) [IsProbabilityMeasure μ] :
    HasTransportEntropy μ (1 / 4) := by
  have : Countable (Hamming (fun _ : Unit ↦ α)) := inferInstanceAs (Countable (Unit → α))
  exact hasTransportEntropy_quarter_of_discrete hamming_unit_dist_eq μ

/-- Every probability measure `μ` on `Hamming (fun _ : Unit ↦ Bool)` satisfies
`HasTransportEntropy μ (1 / 4)`. -/
theorem hasTransportEntropy_hamming_bool_quarter
    (μ : Measure (Hamming (fun _ : Unit ↦ Bool))) [IsProbabilityMeasure μ] :
    HasTransportEntropy μ (1 / 4) :=
  hasTransportEntropy_hamming_unit_quarter μ

/-- Concrete non-vacuous witness on `Hamming (fun _ : Unit ↦ Bool)`: `HasTransportEntropy` holds
at `1 / 4` for the uniform law on `Hamming (fun _ : Unit ↦ Bool)`, while `W₁(δ_true, δ_false) = 1`
and `ENNReal.ofReal (tvDist δ_true δ_false) = 2` reflect Mathlib's total-variation norm
convention. -/
theorem exists_hamming_bool_wassersteinEDist_one_ne_ofReal_tvDist :
    let t : Hamming (fun _ : Unit ↦ Bool) := Hamming.toHamming (fun _ : Unit ↦ true)
    let f : Hamming (fun _ : Unit ↦ Bool) := Hamming.toHamming (fun _ : Unit ↦ false)
    let μ : Measure (Hamming (fun _ : Unit ↦ Bool)) :=
      (2⁻¹ : ℝ≥0) • Measure.dirac t + (2⁻¹ : ℝ≥0) • Measure.dirac f
    IsProbabilityMeasure μ ∧ HasTransportEntropy μ (1 / 4) ∧
      TauCeti.wassersteinEDist 1 (Measure.dirac t) (Measure.dirac f) = 1 ∧
      ENNReal.ofReal (tvDist (Measure.dirac t) (Measure.dirac f)) = 2 := by
  let t : Hamming (fun _ : Unit ↦ Bool) := Hamming.toHamming (fun _ : Unit ↦ true)
  let f : Hamming (fun _ : Unit ↦ Bool) := Hamming.toHamming (fun _ : Unit ↦ false)
  let μ : Measure (Hamming (fun _ : Unit ↦ Bool)) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac t + (2⁻¹ : ℝ≥0) • Measure.dirac f
  have htf : t ≠ f := fun h ↦ Bool.noConfusion (congrFun (congrArg Hamming.ofHamming h) ())
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ENNReal.smul_def,
      smul_eq_mul, mul_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ← one_div]
    exact ENNReal.add_halves 1⟩
  have hw : TauCeti.wassersteinEDist 1 (Measure.dirac t) (Measure.dirac f) = 1 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero t f, edist_dist,
      (hamming_unit_dist_eq t f).2 htf, ENNReal.ofReal_one]
  have htv : ENNReal.ofReal (tvDist (Measure.dirac t) (Measure.dirac f)) = 2 := by
    rw [tvDist_dirac_left]
    have hzero : (Measure.dirac f).real {t} = 0 := by
      rw [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton t),
        Set.indicator_of_notMem (by simpa using htf.symm), ENNReal.toReal_zero]
    rw [hzero]
    norm_num
  exact ⟨hμ, hasTransportEntropy_hamming_bool_quarter μ, hw, htv⟩

end DiscreteHamming

end Papers.arxiv_2202_03956

end
