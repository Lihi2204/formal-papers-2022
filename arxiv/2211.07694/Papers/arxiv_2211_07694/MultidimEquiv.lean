module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.Defs
public import Papers.arxiv_2211_07694.CompatibilityOptimality
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Multidimensional Measures of Risk: Equivalence and Smooth Monotone Curves

This module formalizes the first part of Section 7 (`\label{section:multidim}`) of
Ennaji–Mérigot–Nenna–Pass, establishing the equivalence between worst-case maximal correlation risk
maximization and $(d + 1)$-marginal optimal transport (eq. (19)) together with explicit comonotone
curve pushforward solutions and integral value formulas when the reference measure concentrates on a
smooth monotone curve (Proposition 33), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.07694».augMultidimMarginals`,
  `Papers.«arxiv-2211.07694».multidimPairPushforward`: augmented $(d + 1)$-marginal family
  $(\nu, \mu_1, \dots, \mu_d)$ and 2-marginal pushforward $(b(x_1, \dots, x_d), x_0)_\# \pi$.
* `Papers.«arxiv-2211.07694».exists_isCoupling_eq_maximalCorrelationRisk`,
  `Papers.«arxiv-2211.07694».isCoupling_multidimPairPushforward`,
  `Papers.«arxiv-2211.07694».exists_isMultiCoupling_multidimPairPushforward_eq`,
  `Papers.«arxiv-2211.07694».sSup_maximalCorrelationRisk_eq_multiOTSupValue`,
  `Papers.«arxiv-2211.07694».isOptimalMultiPlan_multidimSurplus_iff`: attainment of
  `maximalCorrelationRisk` on Polish spaces and gluing equivalence with eq. (19).
* `Papers.«arxiv-2211.07694».sComonotoneCoupling_univ_cons_volume_Ioo`,
  `Papers.«arxiv-2211.07694».isOptimalMultiPlan_curvePushforward_comonotone`,
  `Papers.«arxiv-2211.07694».multiOTSupValue_multidimSurplus_curve_eq_integral`: Proposition 33
  and explicit integral value formula on smooth monotone curves.

## Source correspondence

* Section 7, eq. (19) (`\label{eqn: multi-dimensional problem}`):
  `augMultidimMarginals`, `multidimPairPushforward`,
  `exists_isCoupling_eq_maximalCorrelationRisk`,
  `isCoupling_multidimPairPushforward`,
  `exists_isMultiCoupling_multidimPairPushforward_eq`,
  `sSup_maximalCorrelationRisk_eq_multiOTSupValue`,
  `isOptimalMultiPlan_multidimSurplus_iff`.
* Section 7, Proposition 33 (`main.tex` L903–911):
  `sComonotoneCoupling_univ_cons_volume_Ioo`,
  `isOptimalMultiPlan_curvePushforward_comonotone`,
  `multiOTSupValue_multidimSurplus_curve_eq_integral`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2211_07694

open scoped FinCases

/-! ### 1. Augmented marginals and equivalence with `(d + 1)`-marginal OT (eq. (19)) -/

/-- The augmented `(d + 1)`-tuple of marginals `(ν, μ_1, ..., μ_d)` on
`Fin.cases (EuclideanSpace ℝ (Fin n)) X` for the multi-dimensional problem eq. (19). -/
def augMultidimMarginals {d n : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (μ : ∀ j, Measure (X j)) :
    ∀ i : Fin (d + 1),
      Measure (Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i) :=
  Fin.cases
    (motive := fun i ↦
      Measure (Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i))
    ν μ

/-- Definitional equality for `augMultidimMarginals`. -/
theorem augMultidimMarginals_def {d n : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (μ : ∀ j, Measure (X j)) :
    augMultidimMarginals ν μ =
      Fin.cases
        (motive := fun i ↦
          Measure (Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i))
        ν μ := by
  rfl

/-- The `0`-th coordinate of `augMultidimMarginals ν μ` is `ν`. -/
@[simp, grind =]
theorem augMultidimMarginals_zero {d n : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (μ : ∀ j, Measure (X j)) :
    augMultidimMarginals ν μ 0 = ν := by
  rfl

/-- The `(j + 1)`-st coordinate of `augMultidimMarginals ν μ` is `μ j`. -/
@[simp, grind =]
theorem augMultidimMarginals_succ {d n : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (μ : ∀ j, Measure (X j)) (j : Fin d) :
    augMultidimMarginals ν μ j.succ = μ j := by
  rfl

/-- The two-marginal pushforward `((x_0, x_1, ..., x_d) ↦ (b(x_1, ..., x_d), x_0))_# π` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` associated with output `b` and augmented
plan `π`. -/
def multidimPairPushforward {d n : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (b : (∀ j, X j) → EuclideanSpace ℝ (Fin n))
    (π : Measure (∀ i : Fin (d + 1),
      Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i)) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  π.map (fun x ↦ (b (fun j ↦ x j.succ), (x 0 : EuclideanSpace ℝ (Fin n))))

/-- Definitional equality for `multidimPairPushforward`. -/
theorem multidimPairPushforward_def {d n : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (b : (∀ j, X j) → EuclideanSpace ℝ (Fin n))
    (π : Measure (∀ i : Fin (d + 1),
      Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i)) :
    multidimPairPushforward b π =
      π.map (fun x ↦ (b (fun j ↦ x j.succ), (x 0 : EuclideanSpace ℝ (Fin n)))) := by
  rfl

/-- Evaluating `multidimPairPushforward b π` on a measurable set when `b` is measurable. -/
@[simp, grind =]
theorem multidimPairPushforward_apply {d n : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    {b : (∀ j, X j) → EuclideanSpace ℝ (Fin n)} (hb : Measurable b)
    (π : Measure (∀ i : Fin (d + 1),
      Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i))
    {s : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    multidimPairPushforward b π s =
      π ((fun x ↦ (b (fun j ↦ x j.succ), (x 0 : EuclideanSpace ℝ (Fin n)))) ⁻¹' s) :=
  Measure.map_apply ((hb.comp measurable_tailProj).prodMk (measurable_pi_apply 0)) hs

private def multidimHead {d n : ℕ} {X : Fin d → Type}
    (x : ∀ i : Fin (d + 1),
      Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i) :
    EuclideanSpace ℝ (Fin n) :=
  x 0

private def multidimTail {d n : ℕ} {X : Fin d → Type}
    (x : ∀ i : Fin (d + 1),
      Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i) :
    ∀ j : Fin d, X j :=
  fun j ↦ x j.succ

private lemma measurable_multidimHead {d n : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)] :
    Measurable (multidimHead (n := n) (X := X)) :=
  measurable_pi_apply (0 : Fin (d + 1))

private lemma measurable_multidimTail {d n : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)] :
    Measurable (multidimTail (n := n) (X := X)) :=
  measurable_tailProj

private lemma measurable_multidimPairMap {d n : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    {b : (∀ j, X j) → EuclideanSpace ℝ (Fin n)} (hb : Measurable b) :
    Measurable (fun x : ∀ i : Fin (d + 1),
        Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i ↦
      (b (multidimTail x), multidimHead x)) :=
  (hb.comp measurable_multidimTail).prodMk measurable_multidimHead

private lemma multidimPairPushforward_eq_map {d n : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] (b : (∀ j, X j) → EuclideanSpace ℝ (Fin n))
    (π : Measure (∀ i : Fin (d + 1),
      Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i)) :
    multidimPairPushforward b π = π.map (fun x ↦ (b (multidimTail x), multidimHead x)) :=
  multidimPairPushforward_def b π

private lemma tailMarginal_multidim_eq_map {d n : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)]
    (π : Measure (∀ i : Fin (d + 1),
      Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i)) :
    (tailMarginal π : Measure (∀ j : Fin d, X j)) = π.map multidimTail :=
  tailMarginal_def π

private lemma multidimSurplus_eq_inner {d n : ℕ} {X : Fin d → Type}
    (b : (∀ j, X j) → EuclideanSpace ℝ (Fin n)) :
    multidimSurplus b = fun x ↦ inner ℝ (b (multidimTail x)) (multidimHead x) :=
  multidimSurplus_def b

private lemma isProbabilityMeasure_map_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩

private lemma integrable_inner_of_isCoupling {n : ℕ}
    {ν η : Measure (EuclideanSpace ℝ (Fin n))}
    (hν_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) ν)
    {M : ℝ} (_hM : 0 ≤ M) (hη_bdd : ∀ᵐ z ∂η, ‖z‖ ≤ M)
    {ρ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hρ : TauCeti.IsCoupling ρ η ν) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      inner ℝ p.1 p.2) ρ := by
  have hae_M : ∀ᵐ p ∂ρ, ‖p.1‖ ≤ M := hρ.measurePreserving_fst.quasiMeasurePreserving.ae hη_bdd
  have hsnd_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.2‖) ρ := hρ.integrable_comp_snd hν_int
  refine (hsnd_int.const_mul M).mono'
    (continuous_fst.inner continuous_snd).aestronglyMeasurable ?_
  filter_upwards [hae_M] with p hp
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm p.1 p.2).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg p.2))

/-- **Existence of an optimal 2-marginal coupling for `maximalCorrelationRisk`**: for probability
measures `η` and `ν` on `EuclideanSpace ℝ (Fin n)` with `ν` having finite first moment and `η`
almost everywhere norm-bounded, the inner product is integrable under every coupling of `η` and `ν`
and there exists a coupling `ρ` of `η` and `ν` attaining `maximalCorrelationRisk ν η`. -/
theorem exists_isCoupling_eq_maximalCorrelationRisk {n : ℕ}
    {ν η : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (hν_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) ν)
    (hη_bdd : ∃ M : ℝ, ∀ᵐ z ∂η, ‖z‖ ≤ M) :
    (∀ σ, TauCeti.IsCoupling σ η ν →
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        inner ℝ p.1 p.2) σ ∧
      ∫ p, inner ℝ p.1 p.2 ∂σ ≤ maximalCorrelationRisk ν η) ∧
    ∃ ρ, TauCeti.IsCoupling ρ η ν ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        inner ℝ p.1 p.2) ρ ∧
      ∫ p, inner ℝ p.1 p.2 ∂ρ = maximalCorrelationRisk ν η := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨M₀, hM₀⟩ := hη_bdd
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hη_M : ∀ᵐ z ∂η, ‖z‖ ≤ M := hM₀.mono fun z hz ↦ hz.trans (le_max_left M₀ 0)
  let g : E × E → ℝ := fun p ↦ M * ‖p.2‖ - inner ℝ p.1 p.2
  let c : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (g p)
  have hc_cont : Continuous c :=
    ENNReal.continuous_ofReal.comp
      ((continuous_const.mul continuous_snd.norm).sub (continuous_fst.inner continuous_snd))
  obtain ⟨ρ, hρ_opt⟩ := TauCeti.exists_isOptimalCoupling η ν hc_cont.lowerSemicontinuous
  obtain ⟨hρ_coup, hρ_min⟩ := TauCeti.isOptimalCoupling_iff.mp hρ_opt
  have hg_eval : ∀ {σ : Measure (E × E)}, TauCeti.IsCoupling σ η ν →
      Integrable (fun p : E × E ↦ inner ℝ p.1 p.2) σ ∧
      0 ≤ ∫ p, g p ∂σ ∧
      ∫ p, g p ∂σ = M * (∫ y, ‖y‖ ∂ν) - ∫ p, inner ℝ p.1 p.2 ∂σ ∧
      ∫⁻ p, c p ∂σ = ENNReal.ofReal (∫ p, g p ∂σ) := fun {σ} hσ ↦ by
    have hint_in := integrable_inner_of_isCoupling hν_int hM_nn hη_M hσ
    have hint_n2 : Integrable (fun p : E × E ↦ ‖p.2‖) σ := hσ.integrable_comp_snd hν_int
    have hint_g : Integrable g σ := (hint_n2.const_mul M).sub hint_in
    have hae_nn : 0 ≤ᵐ[σ] g :=
      (hσ.measurePreserving_fst.quasiMeasurePreserving.ae hη_M).mono fun p hp ↦ by
        dsimp [g]
        have h1 : inner ℝ p.1 p.2 ≤ |inner ℝ p.1 p.2| := le_abs_self _
        have h2 : |inner ℝ p.1 p.2| ≤ M * ‖p.2‖ :=
          (abs_real_inner_le_norm p.1 p.2).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg p.2))
        linarith
    have hint_snd_eq : ∫ p, ‖p.2‖ ∂σ = ∫ y, ‖y‖ ∂ν :=
      hσ.integral_comp_snd hν_int.aestronglyMeasurable
    refine ⟨hint_in, integral_nonneg_of_ae hae_nn, ?_,
      (ofReal_integral_eq_lintegral_ofReal hint_g hae_nn).symm⟩
    dsimp [g]
    rw [integral_sub (hint_n2.const_mul M) hint_in, integral_const_mul, hint_snd_eq]
  obtain ⟨hρ_int, _, hρ_g_eq, hρ_lint⟩ := hg_eval hρ_coup
  have hmax : ∀ σ, TauCeti.IsCoupling σ η ν →
      ∫ p, inner ℝ p.1 p.2 ∂σ ≤ ∫ p, inner ℝ p.1 p.2 ∂ρ := fun σ hσ ↦ by
    obtain ⟨_, hσ_nn, hσ_g_eq, hσ_lint⟩ := hg_eval hσ
    have hle_ofReal : ENNReal.ofReal (∫ p, g p ∂ρ) ≤ ENNReal.ofReal (∫ p, g p ∂σ) := by
      rw [← hρ_lint, ← hσ_lint]
      exact hρ_min σ hσ
    have hle_real := (ENNReal.ofReal_le_ofReal_iff hσ_nn).mp hle_ofReal
    linarith [hρ_g_eq, hσ_g_eq]
  have hsup_eq : ∫ p, inner ℝ p.1 p.2 ∂ρ = maximalCorrelationRisk ν η := by
    rw [maximalCorrelationRisk_apply]
    refine le_antisymm ?_ ?_
    · refine le_csSup ⟨∫ p, inner ℝ p.1 p.2 ∂ρ, ?_⟩ ⟨ρ, ⟨hρ_coup, hρ_int⟩, rfl⟩
      rintro _ ⟨σ, ⟨hσ, _⟩, rfl⟩
      exact hmax σ hσ
    · refine csSup_le ⟨_, ⟨ρ, ⟨hρ_coup, hρ_int⟩, rfl⟩⟩ ?_
      rintro _ ⟨σ, ⟨hσ, _⟩, rfl⟩
      exact hmax σ hσ
  refine ⟨fun σ hσ ↦ ⟨(hg_eval hσ).1, hsup_eq ▸ hmax σ hσ⟩,
    ρ, hρ_coup, hρ_int, hsup_eq⟩

private lemma isMultiCoupling_tailMarginal_augMultidim {d n : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {μ : ∀ j, Measure (X j)}
    {π : Measure (∀ i : Fin (d + 1),
      Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i)}
    (hπ : TauCeti.Measure.IsMultiCoupling π (augMultidimMarginals ν μ)) :
    TauCeti.Measure.IsMultiCoupling (tailMarginal π : Measure (∀ j, X j)) μ where
  marginal_eq j := ((isMultiCoupling_tailMarginal hπ).marginal_eq j).trans
    (augMultidimMarginals_succ ν μ j)

/-- For any augmented `(d + 1)`-marginal coupling `π` of `augMultidimMarginals ν μ` and measurable
output `b`, `multidimPairPushforward b π` is a coupling of `(tailMarginal π).map b` and `ν`. -/
theorem isCoupling_multidimPairPushforward {d n : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] {b : (∀ j, X j) → EuclideanSpace ℝ (Fin n)} (hb : Measurable b)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} {μ : ∀ j, Measure (X j)}
    {π : Measure (∀ i : Fin (d + 1),
      Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i)}
    (hπ : TauCeti.Measure.IsMultiCoupling π (augMultidimMarginals ν μ)) :
    TauCeti.IsCoupling (multidimPairPushforward b π)
      ((tailMarginal π : Measure (∀ j, X j)).map b) ν := by
  have hΦ := measurable_multidimPairMap hb
  refine ⟨?_, ?_⟩
  · have h1 : (multidimPairPushforward b π).fst = (π.map multidimTail).map b := by
      rw [multidimPairPushforward_eq_map, Measure.fst, Measure.map_map measurable_fst hΦ,
        Measure.map_map hb measurable_multidimTail]
      rfl
    exact h1.trans (congrArg (fun γ : Measure (∀ j, X j) ↦ γ.map b)
      (tailMarginal_multidim_eq_map π).symm)
  · rw [multidimPairPushforward_eq_map, Measure.snd, Measure.map_map measurable_snd hΦ]
    exact (hπ.marginal_eq 0).trans (augMultidimMarginals_zero ν μ)

private lemma integral_multidimSurplus_eq_pair {d n : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] {b : (∀ j, X j) → EuclideanSpace ℝ (Fin n)} (hb : Measurable b)
    (π : Measure (∀ i : Fin (d + 1),
      Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i)) :
    ∫ x, multidimSurplus b x ∂π =
      ∫ z, inner ℝ z.1 z.2 ∂(multidimPairPushforward b π) := by
  rw [multidimPairPushforward_eq_map,
    integral_map (f := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      inner ℝ z.1 z.2) (measurable_multidimPairMap hb).aemeasurable
      (continuous_fst.inner continuous_snd).aestronglyMeasurable,
    multidimSurplus_eq_inner]

private lemma integrable_multidimSurplus_of_bdd {d n : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] {ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) ν)
    {μ : ∀ j, Measure (X j)}
    {b : (∀ j, X j) → EuclideanSpace ℝ (Fin n)} (hb : Measurable b)
    (hb_bdd : ∃ M : ℝ, ∀ x, ‖b x‖ ≤ M)
    {π : Measure (∀ i : Fin (d + 1),
      Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i)}
    (hπ : TauCeti.Measure.IsMultiCoupling π (augMultidimMarginals ν μ)) :
    Integrable (multidimSurplus b) π ∧
      ∫ x, multidimSurplus b x ∂π ≤
        maximalCorrelationRisk ν ((tailMarginal π : Measure (∀ j, X j)).map b) := by
  have _ : IsProbabilityMeasure π := by
    have _ : IsProbabilityMeasure (augMultidimMarginals ν μ 0) :=
      (augMultidimMarginals_zero ν μ).symm.ndrec (motive := fun m ↦ IsProbabilityMeasure m)
        ‹IsProbabilityMeasure ν›
    exact hπ.isProbabilityMeasure 0
  let γ : Measure (∀ j, X j) := tailMarginal π
  have _ : IsProbabilityMeasure γ := isProbabilityMeasure_tailMarginal π
  have _ : IsProbabilityMeasure (γ.map b) := isProbabilityMeasure_map_measurable γ hb
  obtain ⟨M, hM⟩ := hb_bdd
  have hmap_bdd : ∃ M' : ℝ, ∀ᵐ z ∂(γ.map b), ‖z‖ ≤ M' := by
    refine ⟨M, ?_⟩
    rw [ae_map_iff hb.aemeasurable (isClosed_le continuous_norm continuous_const).measurableSet]
    exact Eventually.of_forall hM
  have hcoup : TauCeti.IsCoupling (multidimPairPushforward b π) (γ.map b) ν :=
    isCoupling_multidimPairPushforward hb hπ
  obtain ⟨hpair_int, hpair_le⟩ :=
    (exists_isCoupling_eq_maximalCorrelationRisk hν_int hmap_bdd).1 _ hcoup
  rw [multidimPairPushforward_eq_map] at hpair_int
  have hsurp_int : Integrable (multidimSurplus b) π := by
    rw [multidimSurplus_eq_inner]
    exact (integrable_map_measure (continuous_fst.inner continuous_snd).aestronglyMeasurable
      (measurable_multidimPairMap hb).aemeasurable).mp hpair_int
  exact ⟨hsurp_int, (integral_multidimSurplus_eq_pair hb π).trans_le hpair_le⟩

private lemma measurable_finCons_multidim {d n : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × (∀ j, X j) ↦
      Fin.cons (α := Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X)
        p.1 p.2.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.cases ?_ ?_ i
  · exact measurable_fst
  · intro j
    exact (measurable_pi_apply j).comp measurable_snd.snd

/-- **Multi-dimensional Polish gluing lemma**: for any probability coupling `γ` of `μ` on Polish
Borel spaces `X j` (`d ≥ 1`) and any coupling `η` of `γ.map b` and `ν`, there exists an augmented
`(d + 1)`-marginal coupling `π` of `augMultidimMarginals ν μ` with `tailMarginal π = γ` and
`multidimPairPushforward b π = η`. -/
theorem exists_isMultiCoupling_multidimPairPushforward_eq {d n : ℕ} [NeZero d]
    {X : Fin d → Type} [∀ j, TopologicalSpace (X j)] [∀ j, PolishSpace (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    {b : (∀ j, X j) → EuclideanSpace ℝ (Fin n)} (hb : Measurable b)
    {γ : Measure (∀ j, X j)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    {η : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hη : TauCeti.IsCoupling η (γ.map b) ν) :
    ∃ π : Measure (∀ i : Fin (d + 1),
        Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i),
      TauCeti.Measure.IsMultiCoupling π (augMultidimMarginals ν μ) ∧
      (tailMarginal π : Measure (∀ j, X j)) = γ ∧
      multidimPairPushforward b π = η := by
  let E := EuclideanSpace ℝ (Fin n)
  let Z := ∀ j : Fin d, X j
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  let τ : Measure (E × E) := η.map Prod.swap
  let σ : Measure (E × Z) := γ.map (fun z ↦ (b z, z))
  have _ : IsProbabilityMeasure σ :=
    isProbabilityMeasure_map_measurable γ (hb.prodMk measurable_id)
  have hτ_fst : τ.fst = ν := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
    exact hη.snd_eq
  have hτ_snd : τ.snd = γ.map b := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
    exact hη.fst_eq
  have hσ_fst : σ.fst = γ.map b := Measure.fst_map_prodMk hb measurable_id
  have hσ_snd : σ.snd = γ := (Measure.snd_map_prodMk hb measurable_id).trans Measure.map_id
  obtain ⟨ξ, hξ₁, hξ₂⟩ :=
    MeasureTheory.Measure.exists_glue_of_standardBorel_right τ σ (hτ_snd.trans hσ_fst.symm)
  let Ψ : E × E × Z → ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) E X i :=
    fun p ↦ Fin.cons (α := Fin.cases (motive := fun _ ↦ Type) E X) p.1 p.2.2
  have hΨ : Measurable Ψ := measurable_finCons_multidim
  let π := ξ.map Ψ
  have htail : (tailMarginal π : Measure Z) = γ := by
    rw [tailMarginal_multidim_eq_map, Measure.map_map measurable_multidimTail hΨ]
    have hcomp : multidimTail (n := n) (X := X) ∘ Ψ = Prod.snd ∘ Prod.snd := by ext p j; rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_snd, ← Measure.snd, ← Measure.snd,
      hξ₂, hσ_snd]
  have hmulti : TauCeti.Measure.IsMultiCoupling π (augMultidimMarginals ν μ) := ⟨fun i ↦ by
    refine Fin.cases ?_ ?_ i
    · rw [augMultidimMarginals_zero]
      change π.map multidimHead = ν
      rw [Measure.map_map measurable_multidimHead hΨ]
      have hcomp : multidimHead (n := n) (X := X) ∘ Ψ =
          Prod.fst ∘ Prod.map id Prod.fst := by ext p; rfl
      rw [hcomp, ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst),
        ← Measure.fst, hξ₁, hτ_fst]
    · intro j
      rw [augMultidimMarginals_succ]
      change π.map (fun x ↦ multidimTail x j) = μ j
      rw [← hγ.marginal_eq j, ← htail, tailMarginal_multidim_eq_map,
        Measure.map_map (measurable_pi_apply j) measurable_multidimTail]
      rfl⟩
  have hpair : multidimPairPushforward b π = η := by
    have hΦ := measurable_multidimPairMap hb
    rw [multidimPairPushforward_eq_map, Measure.map_map hΦ hΨ]
    have hcomp : (fun x ↦ (b (multidimTail x), multidimHead x)) ∘ Ψ =
        fun p : E × E × Z ↦ (b p.2.2, p.1) := by
      ext p <;> rfl
    rw [hcomp]
    have hae_eq : (fun p : E × E × Z ↦ (b p.2.2, p.1)) =ᵐ[ξ]
        Prod.swap ∘ Prod.map id Prod.fst := by
      have hgraph : MeasurableSet {q : E × Z | q.1 = b q.2} :=
        measurableSet_eq_fun measurable_fst (hb.comp measurable_snd)
      have hσ_ae : ∀ᵐ q ∂σ, q.1 = b q.2 := by
        rw [ae_iff]
        change (γ.map (fun z ↦ (b z, z))) {q : E × Z | q.1 = b q.2}ᶜ = 0
        rw [Measure.map_apply (f := fun z ↦ (b z, z)) (hb.prodMk measurable_id) hgraph.compl]
        have hpre : (fun z ↦ (b z, z)) ⁻¹' {q : E × Z | q.1 = b q.2}ᶜ = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h rfl
        rw [hpre, measure_empty]
      have hξ_snd : MeasurePreserving Prod.snd ξ σ := ⟨measurable_snd, hξ₂⟩
      filter_upwards [hξ_snd.quasiMeasurePreserving.ae hσ_ae] with p hp
      exact Prod.ext hp.symm rfl
    rw [Measure.map_congr hae_eq,
      ← Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst), hξ₁]
    dsimp [τ]
    rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  exact ⟨π, hmulti, htail, hpair⟩

/-- **Equivalence of worst-case maximal correlation risk and `(d + 1)`-marginal optimal transport
(eq. (19), values)**: for Polish Borel spaces `X j` (`d ≥ 1`), probability marginals `μ j`,
reference probability measure `ν` on `EuclideanSpace ℝ (Fin n)` with finite first moment, and a
bounded measurable output `b`, maximizing `maximalCorrelationRisk ν (γ.map b)` over couplings `γ`
of `μ` equals `multiOTSupValue (augMultidimMarginals ν μ) (multidimSurplus b)`. -/
theorem sSup_maximalCorrelationRisk_eq_multiOTSupValue {d n : ℕ} [NeZero d]
    {X : Fin d → Type} [∀ j, TopologicalSpace (X j)] [∀ j, PolishSpace (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) ν)
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    {b : (∀ j, X j) → EuclideanSpace ℝ (Fin n)} (hb : Measurable b)
    (hb_bdd : ∃ M : ℝ, ∀ x, ‖b x‖ ≤ M) :
    sSup ((fun γ ↦ maximalCorrelationRisk ν (γ.map b)) ''
        {γ | TauCeti.Measure.IsMultiCoupling γ μ}) =
      multiOTSupValue (augMultidimMarginals ν μ) (multidimSurplus b) := by
  obtain ⟨M₀, hM₀⟩ := hb_bdd
  let M : ℝ := max M₀ 0
  have hM : ∀ x, ‖b x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_left M₀ 0)
  have hupper_risk : ∀ {γ : Measure (∀ j, X j)}, TauCeti.Measure.IsMultiCoupling γ μ →
      maximalCorrelationRisk ν (γ.map b) ≤ M * ∫ y, ‖y‖ ∂ν := fun {γ} hγ ↦ by
    have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
    have _ : IsProbabilityMeasure (γ.map b) := isProbabilityMeasure_map_measurable γ hb
    have hmap_bdd : ∀ᵐ z ∂(γ.map b), ‖z‖ ≤ M := by
      rw [ae_map_iff hb.aemeasurable (isClosed_le continuous_norm continuous_const).measurableSet]
      exact Eventually.of_forall hM
    obtain ⟨_, ρ, hρ_coup, hρ_int, hρ_eq⟩ :=
      exists_isCoupling_eq_maximalCorrelationRisk hν_int ⟨M, hmap_bdd⟩
    rw [← hρ_eq]
    have hae_M : ∀ᵐ p ∂ρ, ‖p.1‖ ≤ M :=
      hρ_coup.measurePreserving_fst.quasiMeasurePreserving.ae hmap_bdd
    have hsnd_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.2‖) ρ := hρ_coup.integrable_comp_snd hν_int
    have hle : ∫ p, inner ℝ p.1 p.2 ∂ρ ≤ ∫ p, M * ‖p.2‖ ∂ρ :=
      integral_mono_ae hρ_int (hsnd_int.const_mul M) <| hae_M.mono fun p hp ↦
        (le_abs_self _).trans ((abs_real_inner_le_norm p.1 p.2).trans
          (mul_le_mul_of_nonneg_right hp (norm_nonneg p.2)))
    have hsnd_eq : ∫ p, ‖p.2‖ ∂ρ = ∫ y, ‖y‖ ∂ν :=
      hρ_coup.integral_comp_snd hν_int.aestronglyMeasurable
    simpa [integral_const_mul, hsnd_eq] using hle
  have _ : ∀ i, IsProbabilityMeasure (augMultidimMarginals ν μ i) :=
    Fin.cases (motive := fun i ↦ IsProbabilityMeasure (augMultidimMarginals ν μ i))
      ((augMultidimMarginals_zero ν μ).symm.ndrec (motive := fun m ↦ IsProbabilityMeasure m)
        ‹IsProbabilityMeasure ν›)
      (fun j ↦ (augMultidimMarginals_succ ν μ j).symm.ndrec
        (motive := fun m ↦ IsProbabilityMeasure m) (inferInstance : IsProbabilityMeasure (μ j)))
  let π_prod := Measure.pi (augMultidimMarginals ν μ)
  have hπ_prod_coup : TauCeti.Measure.IsMultiCoupling π_prod (augMultidimMarginals ν μ) :=
    TauCeti.Measure.isMultiCoupling_pi (augMultidimMarginals ν μ)
  have hπ_prod_int := (integrable_multidimSurplus_of_bdd hν_int hb ⟨M, hM⟩ hπ_prod_coup).1
  have hbdd_ot : BddAbove ((fun π ↦ ∫ x, multidimSurplus b x ∂π) ''
      {π | TauCeti.Measure.IsMultiCoupling π (augMultidimMarginals ν μ) ∧
        Integrable (multidimSurplus b) π}) := by
    refine ⟨M * ∫ y, ‖y‖ ∂ν, ?_⟩
    rintro _ ⟨π, ⟨hπ, _⟩, rfl⟩
    exact (integrable_multidimSurplus_of_bdd hν_int hb ⟨M, hM⟩ hπ).2.trans
      (hupper_risk (isMultiCoupling_tailMarginal_augMultidim hπ))
  have hbdd_risk : BddAbove ((fun γ ↦ maximalCorrelationRisk ν (γ.map b)) ''
      {γ | TauCeti.Measure.IsMultiCoupling γ μ}) := by
    refine ⟨M * ∫ y, ‖y‖ ∂ν, ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩
    exact hupper_risk hγ
  rw [multiOTSupValue_apply]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨Measure.pi μ, TauCeti.Measure.isMultiCoupling_pi μ, rfl⟩⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
    have _ : IsProbabilityMeasure (γ.map b) := isProbabilityMeasure_map_measurable γ hb
    obtain ⟨_, η, hη_coup, _, hη_eq⟩ :=
      exists_isCoupling_eq_maximalCorrelationRisk (η := γ.map b) hν_int
        ⟨M, by
          rw [ae_map_iff hb.aemeasurable
            (isClosed_le continuous_norm continuous_const).measurableSet]
          exact Eventually.of_forall hM⟩
    obtain ⟨π, hπ_coup, _, hπ_pair⟩ :=
      exists_isMultiCoupling_multidimPairPushforward_eq hb hγ hη_coup
    have hπ_int := (integrable_multidimSurplus_of_bdd hν_int hb ⟨M, hM⟩ hπ_coup).1
    have hint_eq : maximalCorrelationRisk ν (γ.map b) = ∫ x, multidimSurplus b x ∂π := by
      rw [← hη_eq, ← hπ_pair, integral_multidimSurplus_eq_pair hb π]
    dsimp only
    rw [hint_eq]
    exact le_csSup hbdd_ot ⟨π, ⟨hπ_coup, hπ_int⟩, rfl⟩
  · refine csSup_le ⟨_, ⟨π_prod, ⟨hπ_prod_coup, hπ_prod_int⟩, rfl⟩⟩ ?_
    rintro _ ⟨π, ⟨hπ, _⟩, rfl⟩
    exact (integrable_multidimSurplus_of_bdd hν_int hb ⟨M, hM⟩ hπ).2.trans
      (le_csSup hbdd_risk
        ⟨(tailMarginal π : Measure (∀ j, X j)), isMultiCoupling_tailMarginal_augMultidim hπ, rfl⟩)

/-- **Equivalence of worst-case maximal correlation risk and `(d + 1)`-marginal optimal transport
(eq. (19), optimizers)**: a measure `π` is an optimal `(d + 1)`-marginal plan for
`augMultidimMarginals ν μ` and `multidimSurplus b` if and only if `π` couples
`augMultidimMarginals ν μ`, `tailMarginal π` maximizes `maximalCorrelationRisk ν (γ'.map b)` among
couplings of `μ`, and `multidimPairPushforward b π` attains
`maximalCorrelationRisk ν ((tailMarginal π).map b)`. -/
theorem isOptimalMultiPlan_multidimSurplus_iff {d n : ℕ} [NeZero d]
    {X : Fin d → Type} [∀ j, TopologicalSpace (X j)] [∀ j, PolishSpace (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) ν)
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    {b : (∀ j, X j) → EuclideanSpace ℝ (Fin n)} (hb : Measurable b)
    (hb_bdd : ∃ M : ℝ, ∀ x, ‖b x‖ ≤ M)
    {π : Measure (∀ i : Fin (d + 1),
      Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i)} :
    IsOptimalMultiPlan (augMultidimMarginals ν μ) (multidimSurplus b) π ↔
      TauCeti.Measure.IsMultiCoupling π (augMultidimMarginals ν μ) ∧
      (∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ →
        maximalCorrelationRisk ν (γ'.map b) ≤
          maximalCorrelationRisk ν ((tailMarginal π : Measure (∀ j, X j)).map b)) ∧
      ∫ z, inner ℝ z.1 z.2 ∂(multidimPairPushforward b π) =
        maximalCorrelationRisk ν ((tailMarginal π : Measure (∀ j, X j)).map b) := by
  let γ₀ : Measure (∀ j, X j) := tailMarginal π
  constructor
  · intro hopt
    obtain ⟨hπ, _, hmax⟩ := isOptimalMultiPlan_iff.mp hopt
    have hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ := isMultiCoupling_tailMarginal_augMultidim hπ
    have hle_self : ∫ x, multidimSurplus b x ∂π ≤ maximalCorrelationRisk ν (γ₀.map b) :=
      (integrable_multidimSurplus_of_bdd hν_int hb hb_bdd hπ).2
    have hge_all : ∀ γ' : Measure (∀ j, X j), TauCeti.Measure.IsMultiCoupling γ' μ →
        maximalCorrelationRisk ν (γ'.map b) ≤ ∫ x, multidimSurplus b x ∂π := fun γ' hγ' ↦ by
      have _ : IsProbabilityMeasure γ' := hγ'.isProbabilityMeasure 0
      have _ : IsProbabilityMeasure (γ'.map b) := isProbabilityMeasure_map_measurable γ' hb
      obtain ⟨M, hM⟩ := hb_bdd
      obtain ⟨_, η', hη'_coup, _, hη'_eq⟩ :=
        exists_isCoupling_eq_maximalCorrelationRisk (η := γ'.map b) hν_int
          ⟨M, by
            rw [ae_map_iff hb.aemeasurable
              (isClosed_le continuous_norm continuous_const).measurableSet]
            exact Eventually.of_forall hM⟩
      obtain ⟨π', hπ'_coup, _, hπ'_pair⟩ :=
        exists_isMultiCoupling_multidimPairPushforward_eq hb hγ' hη'_coup
      have hπ'_int := (integrable_multidimSurplus_of_bdd hν_int hb ⟨M, hM⟩ hπ'_coup).1
      calc maximalCorrelationRisk ν (γ'.map b)
          = ∫ z, inner ℝ z.1 z.2 ∂η' := hη'_eq.symm
        _ = ∫ x, multidimSurplus b x ∂π' := by
            rw [← hπ'_pair, integral_multidimSurplus_eq_pair hb π']
        _ ≤ ∫ x, multidimSurplus b x ∂π := hmax π' hπ'_coup hπ'_int
    refine ⟨hπ, fun γ' hγ' ↦ (hge_all γ' hγ').trans hle_self, ?_⟩
    rw [← integral_multidimSurplus_eq_pair hb π]
    exact le_antisymm hle_self (hge_all γ₀ hγ₀)
  · rintro ⟨hπ, hmax_γ, hpair_eq⟩
    obtain ⟨hπ_int, _⟩ := integrable_multidimSurplus_of_bdd hν_int hb hb_bdd hπ
    refine isOptimalMultiPlan_iff.mpr ⟨hπ, hπ_int, fun π' hπ' _ ↦ ?_⟩
    calc ∫ x, multidimSurplus b x ∂π'
        ≤ maximalCorrelationRisk ν ((tailMarginal π' : Measure (∀ j, X j)).map b) :=
          (integrable_multidimSurplus_of_bdd hν_int hb hb_bdd hπ').2
      _ ≤ maximalCorrelationRisk ν (γ₀.map b) :=
          hmax_γ (tailMarginal π') (isMultiCoupling_tailMarginal_augMultidim hπ')
      _ = ∫ z, inner ℝ z.1 z.2 ∂(multidimPairPushforward b π) := hpair_eq.symm
      _ = ∫ x, multidimSurplus b x ∂π := (integral_multidimSurplus_eq_pair hb π).symm

/-! ### 2. Smooth monotone reference curves & supermodular outputs (Proposition 33) -/

/-- When the `0`-th marginal is `volume.restrict (Set.Ioo 0 1)`, the comonotone coupling
`sComonotoneCoupling Set.univ (Fin.cons (volume.restrict (Set.Ioo 0 1)) μ)` coincides with
`((m ↦ (m, F_{μ_1}⁻¹(m), ..., F_{μ_d}⁻¹(m)))_# Leb_{(0, 1)})`. -/
theorem sComonotoneCoupling_univ_cons_volume_Ioo {d : ℕ} (μ : Fin d → Measure ℝ) :
    sComonotoneCoupling Set.univ (Fin.cons (volume.restrict (Set.Ioo (0 : ℝ) 1)) μ) =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
        (fun m ↦ Fin.cons m (fun j ↦ (μ j).quantile m)) := by
  let U := volume.restrict (Set.Ioo (0 : ℝ) 1)
  rw [sComonotoneCoupling_univ]
  have hU_q : U.quantile =ᵐ[U] id := by
    have hq := Measure.quantile_map_volume_Ioo_ae (monotoneOn_id (s := Set.Ioo (0 : ℝ) 1))
    rwa [Measure.map_id] at hq
  refine Measure.map_congr (hU_q.mono fun m hm ↦ funext fun i ↦ ?_)
  refine Fin.cases ?_ ?_ i
  · simpa using hm
  · intro j; simp

private lemma deriv_nonneg_of_monotoneOn_Icc {a b₀ : ℝ} (hab : a < b₀) {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Set.Icc a b₀)) {m : ℝ} (hm : m ∈ Set.Icc a b₀)
    (hd : DifferentiableAt ℝ g m) : 0 ≤ deriv g m := by
  rcases lt_or_eq_of_le hm.2 with hlt | hmeq
  · have htend := hd.hasDerivAt.tendsto_slope_zero_right
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with t ht
    have hmt : m + t ∈ Set.Icc a b₀ := ⟨by linarith [hm.1, ht.1], by linarith [ht.2]⟩
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hmono hm hmt (by linarith [ht.1])))
  · subst hmeq
    have htend := hd.hasDerivAt.tendsto_slope_zero_left
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hab)] with t ht
    have hmt : m + t ∈ Set.Icc a m := ⟨by linarith [hab, ht.1], by linarith [ht.2]⟩
    have hle : g (m + t) - g m ≤ 0 := sub_nonpos.mpr (hmono hmt hm (by linarith [ht.2]))
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le) hle

private lemma partialDeriv_nonneg_of_isCoordMonotoneWrt_univ {d : ℕ} {a b_hi : Fin d → ℝ}
    {g : (Fin d → ℝ) → ℝ} (hmono : IsCoordMonotoneWrt a b_hi Set.univ g)
    {j : Fin d} (hab : a j < b_hi j) {z : Fin d → ℝ} (hz : z ∈ box a b_hi)
    (hd : DifferentiableAt ℝ g z) : 0 ≤ partialDeriv j g z := by
  let φ : ℝ → Fin d → ℝ := fun t ↦ Function.update z j t
  have hφ_deriv : ∀ t, HasFDerivAt φ
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single j (1 : ℝ))) t := fun t ↦ by
    have heq : φ = fun s : ℝ ↦ Function.update z j 0 + s • Pi.single j (1 : ℝ) := by
      ext s r; by_cases hrj : r = j <;> [subst hrj; skip] <;> simp [φ, *]
    rw [heq]
    simpa using ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single j (1 : ℝ))).hasFDerivAt.const_add
      (Function.update z j 0)
  have hφz : φ (z j) = z := Function.update_eq_self j z
  have hgφ_hd : HasDerivAt (g ∘ φ) (partialDeriv j g z) (z j) := by
    have hd' : HasFDerivAt g (fderiv ℝ g z) (φ (z j)) := by rw [hφz]; exact hd.hasFDerivAt
    simpa [partialDeriv_apply] using (hd'.comp (z j) (hφ_deriv (z j))).hasDerivAt
  have hgφ_mono : MonotoneOn (g ∘ φ) (Set.Icc (a j) (b_hi j)) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have hz₁ : φ t₁ ∈ box a b_hi := mem_box_iff.mpr fun r ↦ by
      by_cases hrj : r = j <;> [subst hrj; skip] <;> simp [φ, *, mem_box_iff.mp hz r, ht₁.1, ht₁.2]
    have hz₂ : φ t₂ ∈ box a b_hi := mem_box_iff.mpr fun r ↦ by
      by_cases hrj : r = j <;> [subst hrj; skip] <;> simp [φ, *, mem_box_iff.mp hz r, ht₂.1, ht₂.2]
    exact ((isCoordMonotoneWrt_iff.mp hmono) j).1 (Set.mem_univ j) (φ t₁) hz₁ (φ t₂) hz₂
      (fun r hr ↦ by simp [φ, hr]) (by simpa [φ] using hle)
  rw [← hgφ_hd.deriv]
  exact deriv_nonneg_of_monotoneOn_Icc hab hgφ_mono (mem_box_iff.mp hz j) hgφ_hd.differentiableAt

private lemma fderiv_apply_single_eq_deriv {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (i : Fin m) (hd : DifferentiableAt ℝ φ x) :
    fderiv ℝ φ x (Pi.single i 1) = deriv (fun t : ℝ ↦ φ (x + t • Pi.single i 1)) 0 := by
  have haff : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hd0 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • Pi.single i 1) := by
    simpa using hd.hasFDerivAt
  exact (hd0.comp_hasDerivAt 0 haff).deriv.symm

private lemma isSupermodularOn_clampedCurveSurplus {d n : ℕ} {a b_hi : Fin d → ℝ}
    (hab_le : ∀ j, a j ≤ b_hi j) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf_c2 : ∀ k : Fin n, ∀ m ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun t ↦ f t k) m)
    (hf_nonneg : ∀ k : Fin n, ∀ m ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f m k)
    (hf_mono : ∀ k : Fin n, MonotoneOn (fun t ↦ f t k) (Set.Icc (0 : ℝ) 1))
    {b : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hb_super : ∀ k : Fin n, IsSupermodularOn a b_hi (fun y ↦ b y k))
    (hb_mono : ∀ k : Fin n, IsCoordMonotoneWrt a b_hi Set.univ (fun y ↦ b y k)) :
    IsSupermodularOn (Fin.cons 0 a) (Fin.cons 1 b_hi)
      (fun x : Fin (d + 1) → ℝ ↦
        ∑ k : Fin n, f (x 0) k *
          b (fun j ↦ if a j < b_hi j then x j.succ else a j) k) := by
  classical
  let c₀ : Fin d → ℝ := fun j ↦ if a j < b_hi j then 0 else a j
  let A : (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      if a j < b_hi j then ContinuousLinearMap.proj j.succ else 0
  let L : (Fin (d + 1) → ℝ) → (Fin d → ℝ) := fun x ↦ c₀ + A x
  have hL_eq : ∀ x : Fin (d + 1) → ℝ,
      (fun j ↦ if a j < b_hi j then x j.succ else a j) = L x := by
    intro x; ext j; dsimp [L, c₀, A]; split_ifs <;> simp
  simp_rw [hL_eq]
  have hL_c2 : ContDiff ℝ 2 L := contDiff_const.add A.contDiff
  have hL_box : ∀ x ∈ box (Fin.cons 0 a) (Fin.cons 1 b_hi), L x ∈ box a b_hi := fun x hx ↦ by
    rw [mem_box_iff] at hx ⊢
    intro j
    dsimp [L, c₀, A]
    split_ifs with hlt
    · simpa using hx j.succ
    · simp [hab_le j]
  let P₀ : (Fin (d + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let term (k : Fin n) (x : Fin (d + 1) → ℝ) : ℝ := f (P₀ x) k * b (L x) k
  have hterm_c2 (k : Fin n) {x : Fin (d + 1) → ℝ}
      (hx : x ∈ box (Fin.cons 0 a) (Fin.cons 1 b_hi)) : ContDiffAt ℝ 2 (term k) x := by
    have hx0 : P₀ x ∈ Set.Icc (0 : ℝ) 1 := by simpa [P₀] using mem_box_iff.mp hx 0
    have hfk : ContDiffAt ℝ 2 ((fun t ↦ f t k) ∘ P₀) x :=
      (hf_c2 k _ hx0).comp x P₀.contDiff.contDiffAt
    have hbk : ContDiffAt ℝ 2 ((fun z ↦ b z k) ∘ L) x :=
      ((isC2OnBox_iff.mp (isSupermodularOn_iff.mp (hb_super k)).1) (L x) (hL_box x hx)).comp x
        hL_c2.contDiffAt
    exact hfk.mul hbk
  let S : (Fin (d + 1) → ℝ) → ℝ := fun x ↦ ∑ k : Fin n, term k x
  have hS_c2 : IsC2OnBox (Fin.cons 0 a) (Fin.cons 1 b_hi) S := isC2OnBox_iff.mpr fun x hx ↦ by
    change ContDiffAt ℝ 2 (fun y ↦ ∑ k ∈ Finset.univ, term k y) x
    exact ContDiffAt.sum fun k _ ↦ hterm_c2 k hx
  change IsSupermodularOn (Fin.cons 0 a) (Fin.cons 1 b_hi) S
  refine isSupermodularOn_iff.mpr ⟨hS_c2, fun i l hil x hx ↦ ?_⟩
  have hpd_j (j : Fin d) : ∀ᶠ y in 𝓝 x,
      partialDeriv j.succ S y =
        ∑ k : Fin n, f (y 0) k *
          (if a j < b_hi j then partialDeriv j (fun z ↦ b z k) (L y) else 0) := by
    have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := by simpa using mem_box_iff.mp hx 0
    have hev_f : ∀ k : Fin n, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun t ↦ f t k) (y 0) := fun k ↦
      P₀.continuous.continuousAt.eventually ((hf_c2 k (x 0) hx0).eventually (by decide))
    have hev_b : ∀ k : Fin n, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun z ↦ b z k) (L y) := fun k ↦
      hL_c2.continuous.continuousAt.eventually
        (((isC2OnBox_iff.mp (isSupermodularOn_iff.mp (hb_super k)).1) (L x)
          (hL_box x hx)).eventually (by decide))
    filter_upwards [Filter.eventually_all.mpr hev_f, Filter.eventually_all.mpr hev_b]
      with y hyf hyb
    have hdir : ∀ k : Fin n, HasDerivAt (fun t : ℝ ↦ term k (y + t • Pi.single j.succ 1))
        (f (y 0) k * (if a j < b_hi j then partialDeriv j (fun z ↦ b z k) (L y) else 0)) 0 := by
      intro k
      have hy0_eq : ∀ t : ℝ, P₀ (y + t • Pi.single j.succ 1) = y 0 := fun t ↦ by simp [P₀]
      by_cases hlt : a j < b_hi j
      · have hLy_eq : ∀ t : ℝ, L (y + t • Pi.single j.succ 1) = L y + t • Pi.single j 1 := by
          intro t; ext r; dsimp [L, c₀, A]
          by_cases hrj : r = j
          · subst hrj; simp [hlt]
          · split_ifs with hlr
            · have hne : r.succ ≠ j.succ := fun h ↦ hrj (Fin.succ_inj.mp h)
              simp [Pi.single_eq_of_ne hrj, Pi.single_eq_of_ne hne]
            · simp [Pi.single_eq_of_ne hrj]
        have hb_line : HasDerivAt (fun t : ℝ ↦ b (L y + t • Pi.single j 1) k)
            (partialDeriv j (fun z ↦ b z k) (L y)) 0 := by
          rw [partialDeriv_apply]
          have haff : HasDerivAt (fun t : ℝ ↦ L y + t • Pi.single j (1 : ℝ))
              (Pi.single j 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add (L y)
          have hfd0 : HasFDerivAt (fun z ↦ b z k) (fderiv ℝ (fun z ↦ b z k) (L y))
              (L y + (0 : ℝ) • Pi.single j 1) := by
            simpa using ((hyb k).differentiableAt (by norm_num)).hasFDerivAt
          exact hfd0.comp_hasDerivAt 0 haff
        have heq_fn : (fun t : ℝ ↦ term k (y + t • Pi.single j.succ 1)) =
            fun t : ℝ ↦ f (y 0) k * b (L y + t • Pi.single j 1) k := by
          ext t; simp [term, hy0_eq t, hLy_eq t]
        rw [heq_fn]
        simpa only [hlt, ↓reduceIte] using hb_line.const_mul (f (y 0) k)
      · have hLy_eq : ∀ t : ℝ, L (y + t • Pi.single j.succ 1) = L y := by
          intro t; ext r; dsimp [L, c₀, A]
          split_ifs with hlr
          · have hrj : r ≠ j := fun h ↦ hlt (h ▸ hlr)
            have hne : r.succ ≠ j.succ := fun h ↦ hrj (Fin.succ_inj.mp h)
            simp [Pi.single_eq_of_ne hne]
          · rfl
        have heq_fn : (fun t : ℝ ↦ term k (y + t • Pi.single j.succ 1)) =
            fun _ : ℝ ↦ f (y 0) k * b (L y) k := by
          ext t; simp [term, hy0_eq t, hLy_eq t]
        rw [heq_fn]
        simpa only [hlt, ↓reduceIte, mul_zero] using
          (hasDerivAt_const (0 : ℝ) (f (y 0) k * b (L y) k))
    have hsum_dir : HasDerivAt (fun t : ℝ ↦ S (y + t • Pi.single j.succ 1))
        (∑ k : Fin n, f (y 0) k *
          (if a j < b_hi j then partialDeriv j (fun z ↦ b z k) (L y) else 0)) 0 :=
      HasDerivAt.fun_sum fun k _ ↦ hdir k
    have hS_diff_y : DifferentiableAt ℝ S y := by
      have hc2_y : ContDiffAt ℝ 2 (fun z ↦ ∑ k ∈ Finset.univ, term k z) y :=
        ContDiffAt.sum fun k _ ↦ by
          have hfk_y : ContDiffAt ℝ 2 ((fun t ↦ f t k) ∘ P₀) y :=
            (hyf k).comp y P₀.contDiff.contDiffAt
          have hbk_y : ContDiffAt ℝ 2 ((fun z ↦ b z k) ∘ L) y :=
            (hyb k).comp y hL_c2.contDiffAt
          exact hfk_y.mul hbk_y
      exact hc2_y.differentiableAt (by norm_num)
    rw [partialDeriv_apply, fderiv_apply_single_eq_deriv j.succ hS_diff_y, hsum_dir.deriv]
  have hmp_0_succ : ∀ j : Fin d, 0 ≤ mixedPartial 0 j.succ S x := fun j ↦ by
    let ev : ((Fin (d + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single j.succ 1)
    have hdf_pd : DifferentiableAt ℝ (partialDeriv j.succ S) x := by
      rw [partialDeriv_def]
      exact ev.hasFDerivAt.differentiableAt.comp x
        (((isC2OnBox_iff.mp hS_c2 x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero)
    rw [mixedPartial_apply, fderiv_apply_single_eq_deriv 0 hdf_pd]
    have haff0 : Continuous (fun t : ℝ ↦ x + t • Pi.single (0 : Fin (d + 1)) (1 : ℝ)) := by
      fun_prop
    have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ),
        partialDeriv j.succ S (x + t • Pi.single (0 : Fin (d + 1)) (1 : ℝ)) =
          ∑ k : Fin n, f (x 0 + t) k *
            (if a j < b_hi j then partialDeriv j (fun z ↦ b z k) (L x) else 0) := by
      have h0 : x + (0 : ℝ) • Pi.single (0 : Fin (d + 1)) (1 : ℝ) = x := by simp
      filter_upwards [haff0.continuousAt.eventually (h0.symm ▸ hpd_j j)] with t ht
      have hLx : L (x + t • Pi.single (0 : Fin (d + 1)) (1 : ℝ)) = L x := by
        ext r; dsimp [L, c₀, A]; split_ifs <;> simp
      have hx0t :
          (x + t • (Pi.single (0 : Fin (d + 1)) (1 : ℝ) : Fin (d + 1) → ℝ)) 0 = x 0 + t := by simp
      simpa [hLx, hx0t] using ht
    have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := by simpa using mem_box_iff.mp hx 0
    have hd_rhs : HasDerivAt
        (fun t : ℝ ↦ ∑ k : Fin n, f (x 0 + t) k *
          (if a j < b_hi j then partialDeriv j (fun z ↦ b z k) (L x) else 0))
        (∑ k : Fin n, deriv (fun s ↦ f s k) (x 0) *
          (if a j < b_hi j then partialDeriv j (fun z ↦ b z k) (L x) else 0)) 0 := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hdfk := (hf_c2 k (x 0) hx0).differentiableAt (by norm_num)
      have hdfk0 : HasDerivAt (fun s ↦ f s k) (deriv (fun s ↦ f s k) (x 0)) (x 0 + 0) := by
        simpa using hdfk.hasDerivAt
      have h1 : HasDerivAt (fun t : ℝ ↦ f (x 0 + t) k) (deriv (fun s ↦ f s k) (x 0)) 0 := by
        have hcomp := hdfk0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
        rw [mul_one] at hcomp
        exact hcomp
      exact h1.mul_const _
    rw [Filter.EventuallyEq.deriv_eq hev_t, hd_rhs.deriv]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ ?_
    · exact deriv_nonneg_of_monotoneOn_Icc zero_lt_one (hf_mono k) hx0
        ((hf_c2 k (x 0) hx0).differentiableAt (by norm_num))
    · split_ifs with hlt
      · exact partialDeriv_nonneg_of_isCoordMonotoneWrt_univ (hb_mono k) hlt (hL_box x hx)
          (((isC2OnBox_iff.mp (isSupermodularOn_iff.mp (hb_super k)).1) (L x)
            (hL_box x hx)).differentiableAt (by norm_num))
      · exact le_rfl
  revert hil
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases (fun h00 ↦ (h00 rfl).elim) (fun j _ ↦ hmp_0_succ j) l
  · intro i₁
    refine Fin.cases ?_ ?_ l
    · intro _
      rw [mixedPartial_comm i₁.succ 0 (isC2OnBox_iff.mp hS_c2 x hx)]
      exact hmp_0_succ i₁
    · intro i₂ hne
      have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hne (congrArg Fin.succ h)
      let ev : ((Fin (d + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single i₂.succ 1)
      have hdf_pd : DifferentiableAt ℝ (partialDeriv i₂.succ S) x := by
        rw [partialDeriv_def]
        exact ev.hasFDerivAt.differentiableAt.comp x
          (((isC2OnBox_iff.mp hS_c2 x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero)
      rw [mixedPartial_apply, fderiv_apply_single_eq_deriv i₁.succ hdf_pd]
      have haff1 : Continuous (fun t : ℝ ↦ x + t • Pi.single i₁.succ (1 : ℝ)) := by fun_prop
      by_cases hlt1 : a i₁ < b_hi i₁
      · by_cases hlt2 : a i₂ < b_hi i₂
        · have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ),
              partialDeriv i₂.succ S (x + t • Pi.single i₁.succ (1 : ℝ)) =
                ∑ k : Fin n, f (x 0) k *
                  partialDeriv i₂ (fun z ↦ b z k) (L x + t • Pi.single i₁ 1) := by
            have h0 : x + (0 : ℝ) • Pi.single i₁.succ (1 : ℝ) = x := by simp
            filter_upwards [haff1.continuousAt.eventually (h0.symm ▸ hpd_j i₂)] with t ht
            have hLx : L (x + t • Pi.single i₁.succ (1 : ℝ)) = L x + t • Pi.single i₁ 1 := by
              ext r; dsimp [L, c₀, A]
              by_cases hri : r = i₁
              · subst hri; simp [hlt1]
              · split_ifs with hlr
                · have hne' : r.succ ≠ i₁.succ := fun h ↦ hri (Fin.succ_inj.mp h)
                  simp [Pi.single_eq_of_ne hri, Pi.single_eq_of_ne hne']
                · simp [Pi.single_eq_of_ne hri]
            have hx0t :
                (x + t • (Pi.single i₁.succ (1 : ℝ) : Fin (d + 1) → ℝ)) 0 = x 0 := by simp
            simpa [hlt2, hLx, hx0t] using ht
          have hd_rhs : HasDerivAt
              (fun t : ℝ ↦ ∑ k : Fin n, f (x 0) k *
                partialDeriv i₂ (fun z ↦ b z k) (L x + t • Pi.single i₁ 1))
              (∑ k : Fin n, f (x 0) k * mixedPartial i₁ i₂ (fun z ↦ b z k) (L x)) 0 := by
            refine HasDerivAt.fun_sum fun k _ ↦ ?_
            let ev_b : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
              ContinuousLinearMap.apply ℝ ℝ (Pi.single i₂ 1)
            have hbk_c2 := (isC2OnBox_iff.mp (isSupermodularOn_iff.mp (hb_super k)).1) (L x)
              (hL_box x hx)
            have hdf_bk : DifferentiableAt ℝ (partialDeriv i₂ (fun z ↦ b z k)) (L x) := by
              rw [partialDeriv_def]
              exact ev_b.hasFDerivAt.differentiableAt.comp (L x)
                ((hbk_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
            have haff_b : HasDerivAt (fun t : ℝ ↦ L x + t • Pi.single i₁ (1 : ℝ))
                (Pi.single i₁ 1) 0 := by
              simpa using
                ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i₁ (1 : ℝ))).const_add (L x)
            have hdf_bk0 : HasFDerivAt (partialDeriv i₂ (fun z ↦ b z k))
                (fderiv ℝ (partialDeriv i₂ (fun z ↦ b z k)) (L x))
                (L x + (0 : ℝ) • Pi.single i₁ 1) := by
              simpa using hdf_bk.hasFDerivAt
            have h1 : HasDerivAt
                (fun t : ℝ ↦ partialDeriv i₂ (fun z ↦ b z k) (L x + t • Pi.single i₁ 1))
                (mixedPartial i₁ i₂ (fun z ↦ b z k) (L x)) 0 := by
              rw [mixedPartial_apply]
              exact hdf_bk0.comp_hasDerivAt 0 haff_b
            exact h1.const_mul (f (x 0) k)
          rw [Filter.EventuallyEq.deriv_eq hev_t, hd_rhs.deriv]
          have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := by simpa using mem_box_iff.mp hx 0
          exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hf_nonneg k (x 0) hx0)
            ((isSupermodularOn_iff.mp (hb_super k)).2 i₁ i₂ hi₁₂ (L x) (hL_box x hx))
        · have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ),
              partialDeriv i₂.succ S (x + t • Pi.single i₁.succ (1 : ℝ)) = 0 := by
            have h0 : x + (0 : ℝ) • Pi.single i₁.succ (1 : ℝ) = x := by simp
            filter_upwards [haff1.continuousAt.eventually (h0.symm ▸ hpd_j i₂)] with t ht
            simpa [hlt2] using ht
          rw [Filter.EventuallyEq.deriv_eq hev_t, deriv_const]
      · have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ),
            partialDeriv i₂.succ S (x + t • Pi.single i₁.succ (1 : ℝ)) =
              ∑ k : Fin n, f (x 0) k *
                (if a i₂ < b_hi i₂ then partialDeriv i₂ (fun z ↦ b z k) (L x) else 0) := by
          have h0 : x + (0 : ℝ) • Pi.single i₁.succ (1 : ℝ) = x := by simp
          filter_upwards [haff1.continuousAt.eventually (h0.symm ▸ hpd_j i₂)] with t ht
          have hLx : L (x + t • Pi.single i₁.succ (1 : ℝ)) = L x := by
            ext r; dsimp [L, c₀, A]
            split_ifs with hlr
            · have hri : r ≠ i₁ := fun h ↦ hlt1 (h ▸ hlr)
              have hne' : r.succ ≠ i₁.succ := fun h ↦ hri (Fin.succ_inj.mp h)
              simp [Pi.single_eq_of_ne hne']
            · rfl
          have hx0t :
              (x + t • (Pi.single i₁.succ (1 : ℝ) : Fin (d + 1) → ℝ)) 0 = x 0 := by simp
          simpa [hLx, hx0t] using ht
        rw [Filter.EventuallyEq.deriv_eq hev_t, deriv_const]

private lemma continuous_iccExtend_curve {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf_c2 : ∀ k : Fin n, ∀ m ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun t ↦ f t k) m) :
    Continuous (Set.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) ((Set.Icc 0 1).domRestrict f)) := by
  have hf_cont_sub : Continuous ((Set.Icc (0 : ℝ) 1).domRestrict f) := by
    have hpi : Continuous (fun m : Set.Icc (0 : ℝ) 1 ↦ fun k : Fin n ↦ f m.1 k) :=
      continuous_pi fun k ↦ continuousOn_iff_continuous_domRestrict.mp
        (fun m hm ↦ (hf_c2 k m hm).continuousAt.continuousWithinAt)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp hpi
  exact hf_cont_sub.Icc_extend'

/-- **Proposition 33**: for one-dimensional marginals `μ : Fin d → Measure ℝ` supported on compact
intervals `[a j, b_hi j]`, a smooth curve `f : ℝ → EuclideanSpace ℝ (Fin n)` whose components are
$C^2$, nonnegative, and monotone nondecreasing on `[0, 1]`, and an output
`b : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)` whose components are supermodular and coordinatewise
nondecreasing on `box a b_hi`, pushing forward the comonotone coupling
`sComonotoneCoupling Set.univ (Fin.cons (volume.restrict (Set.Ioo 0 1)) μ)` along
`(m, x_1, ..., x_d) ↦ (f m, x_1, ..., x_d)` yields an optimal `(d + 1)`-marginal plan for
`augMultidimMarginals ((volume.restrict (Set.Ioo 0 1)).map f) μ` and `multidimSurplus b`. -/
theorem isOptimalMultiPlan_curvePushforward_comonotone {d n : ℕ}
    {a b_hi : Fin d → ℝ} {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b_hi j)) = 1)
    {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf_c2 : ∀ k : Fin n, ∀ m ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun t ↦ f t k) m)
    (hf_nonneg : ∀ k : Fin n, ∀ m ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f m k)
    (hf_mono : ∀ k : Fin n, MonotoneOn (fun t ↦ f t k) (Set.Icc (0 : ℝ) 1))
    {b : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)} (hb_meas : Measurable b)
    (hb_super : ∀ k : Fin n, IsSupermodularOn a b_hi (fun y ↦ b y k))
    (hb_mono : ∀ k : Fin n, IsCoordMonotoneWrt a b_hi Set.univ (fun y ↦ b y k)) :
    IsOptimalMultiPlan
      (augMultidimMarginals ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map f) μ)
      (multidimSurplus b)
      ((sComonotoneCoupling Set.univ (Fin.cons (volume.restrict (Set.Ioo (0 : ℝ) 1)) μ)).map
        (fun x ↦ Fin.cases
          (motive := fun i ↦
            Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) (fun _ ↦ ℝ) i)
          (f (x 0)) (fun j ↦ x j.succ))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Y : Fin (d + 1) → Type := Fin.cases (motive := fun _ ↦ Type) E (fun _ ↦ ℝ)
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hab_le : ∀ j, a j ≤ b_hi j := fun j ↦ by
    by_contra hlt; push Not at hlt
    have hem : Set.Icc (a j) (b_hi j) = ∅ := Set.Icc_eq_empty hlt.not_ge
    exact zero_ne_one ((hem ▸ hsupp j).symm.trans measure_empty).symm
  let f_ext : ℝ → E := Set.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) ((Set.Icc 0 1).domRestrict f)
  have hf_ext_cont : Continuous f_ext := continuous_iccExtend_curve hf_c2
  have hf_ext_eq : ∀ m ∈ Set.Icc (0 : ℝ) 1, f_ext m = f m :=
    fun m hm ↦ Set.IccExtend_of_mem zero_le_one _ hm
  have hf_ae_U : f =ᵐ[U] f_ext :=
    (ae_restrict_mem measurableSet_Ioo).mono fun m hm ↦
      (hf_ext_eq m (Set.Ioo_subset_Icc_self hm)).symm
  let ν : Measure E := U.map f
  have hν_eq : ν = U.map f_ext := Measure.map_congr hf_ae_U
  have _ : IsProbabilityMeasure ν :=
    hν_eq ▸ isProbabilityMeasure_map_measurable U hf_ext_cont.measurable
  let μ_cons : Fin (d + 1) → Measure ℝ := Fin.cons U μ
  have _ : ∀ i, IsProbabilityMeasure (μ_cons i) :=
    Fin.cases (motive := fun i ↦ IsProbabilityMeasure (μ_cons i))
      ‹IsProbabilityMeasure U› (fun j ↦ (inferInstance : IsProbabilityMeasure (μ j)))
  let a_cons : Fin (d + 1) → ℝ := @Fin.cons d (fun _ ↦ ℝ) 0 a
  let b_cons : Fin (d + 1) → ℝ := @Fin.cons d (fun _ ↦ ℝ) 1 b_hi
  have hsupp_cons : ∀ i, μ_cons i (Set.Icc (a_cons i) (b_cons i)) = 1 :=
    Fin.cases (motive := fun i ↦ μ_cons i (Set.Icc (a_cons i) (b_cons i)) = 1)
      (by
        change U (Set.Icc (0 : ℝ) 1) = 1
        rw [Measure.restrict_apply measurableSet_Icc,
          Set.inter_eq_right.mpr Set.Ioo_subset_Icc_self, Real.volume_Ioo]
        norm_num)
      (fun j ↦ hsupp j)
  let S_clamped : (Fin (d + 1) → ℝ) → ℝ := fun x ↦
    ∑ k : Fin n, f (x 0) k * b (fun j ↦ if a j < b_hi j then x j.succ else a j) k
  have hS_sm := isSupermodularOn_clampedCurveSurplus hab_le hf_c2 hf_nonneg hf_mono
    hb_super hb_mono
  have hπ₀_opt : IsOptimalMultiPlan μ_cons S_clamped (sComonotoneCoupling Set.univ μ_cons) :=
    isOptimalMultiPlan_sComonotoneCoupling_of_weak hS_sm.isCompatibleWrt_univ hsupp_cons
  let π₀ := sComonotoneCoupling Set.univ μ_cons
  let Φ : (Fin (d + 1) → ℝ) → ∀ i, Y i :=
    fun x ↦ Fin.cases (motive := fun i ↦ Y i) (f (x 0)) (fun j ↦ x j.succ)
  let Φ_ext : (Fin (d + 1) → ℝ) → ∀ i, Y i :=
    fun x ↦ Fin.cases (motive := fun i ↦ Y i) (f_ext (x 0)) (fun j ↦ x j.succ)
  have hΦ_ext_meas : Measurable Φ_ext := by
    refine Measurable.of_eval fun i ↦ Fin.cases ?_ ?_ i
    · exact hf_ext_cont.measurable.comp (measurable_pi_apply 0)
    · intro j; exact measurable_pi_apply j.succ
  have hΦ_ae_of_coup : ∀ {π' : Measure (Fin (d + 1) → ℝ)},
      TauCeti.Measure.IsMultiCoupling π' μ_cons → Φ =ᵐ[π'] Φ_ext := fun {π'} hπ' ↦ by
    have hm0 : MeasurePreserving (Function.eval (0 : Fin (d + 1))) π' U :=
      ⟨measurable_pi_apply 0, hπ'.marginal_eq 0⟩
    filter_upwards [hm0.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)] with x hx0
    ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
    exact (hf_ext_eq (x 0) (Set.Ioo_subset_Icc_self hx0)).symm
  have hS_ae_of_coup : ∀ {π' : Measure (Fin (d + 1) → ℝ)},
      TauCeti.Measure.IsMultiCoupling π' μ_cons →
      (multidimSurplus b ∘ Φ_ext) =ᵐ[π'] S_clamped := fun {π'} hπ' ↦ by
    have hsub : (box a_cons b_cons)ᶜ ⊆
        ⋃ i : Fin (d + 1), Function.eval i ⁻¹' (Set.Icc (a_cons i) (b_cons i))ᶜ := fun x hx ↦ by
      rw [Set.mem_compl_iff, mem_box_iff, not_forall] at hx
      obtain ⟨i, hi⟩ := hx; exact Set.mem_iUnion.mpr ⟨i, hi⟩
    have hnull : π' (box a_cons b_cons)ᶜ = 0 := by
      refine measure_mono_null hsub ((measure_iUnion_null_iff).mpr fun i ↦ ?_)
      rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl,
        hπ'.marginal_eq i, prob_compl_eq_zero_iff measurableSet_Icc]
      exact hsupp_cons i
    filter_upwards [ae_iff.mpr hnull] with x hx
    rw [mem_box_iff] at hx
    have hclamp : (fun j ↦ if a j < b_hi j then x j.succ else a j) = fun j ↦ x j.succ := by
      ext j; split_ifs with hlt
      · rfl
      · have hj : a j ≤ x j.succ ∧ x j.succ ≤ b_hi j := hx j.succ
        linarith
    have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0
    have hhead : multidimHead (Φ_ext x) = f (x 0) := hf_ext_eq (x 0) hx0
    have htail : multidimTail (Φ_ext x) = fun j ↦ x j.succ := rfl
    change multidimSurplus b (Φ_ext x) = S_clamped x
    rw [congr_fun (multidimSurplus_eq_inner b) (Φ_ext x), hhead, htail, PiLp.inner_apply]
    dsimp [S_clamped]
    rw [hclamp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  obtain ⟨hπ₀_coup, hπ₀_int, hπ₀_max⟩ := isOptimalMultiPlan_iff.mp hπ₀_opt
  have hmap_eq : π₀.map Φ = π₀.map Φ_ext := Measure.map_congr (hΦ_ae_of_coup hπ₀_coup)
  rw [hmap_eq]
  have hpush_coup :
      TauCeti.Measure.IsMultiCoupling (π₀.map Φ_ext) (augMultidimMarginals ν μ) := ⟨fun i ↦ by
    refine Fin.cases ?_ ?_ i
    · change (π₀.map Φ_ext).map multidimHead = augMultidimMarginals ν μ 0
      rw [augMultidimMarginals_zero, Measure.map_map measurable_multidimHead hΦ_ext_meas]
      have hcomp : multidimHead ∘ Φ_ext = f_ext ∘ Function.eval (0 : Fin (d + 1)) := by
        ext x; rfl
      rw [hcomp, ← Measure.map_map hf_ext_cont.measurable (measurable_pi_apply 0),
        hπ₀_coup.marginal_eq 0]
      exact hν_eq.symm
    · intro j
      rw [augMultidimMarginals_succ, Measure.map_map (measurable_pi_apply j.succ) hΦ_ext_meas]
      exact hπ₀_coup.marginal_eq j.succ⟩
  have hsurp_meas : Measurable (multidimSurplus b) := by
    rw [multidimSurplus_eq_inner]
    exact (continuous_fst.inner continuous_snd).measurable.comp
      (measurable_multidimPairMap hb_meas)
  have hpush_int : Integrable (multidimSurplus b) (π₀.map Φ_ext) :=
    (integrable_map_measure hsurp_meas.aestronglyMeasurable hΦ_ext_meas.aemeasurable).mpr
      (hπ₀_int.congr (hS_ae_of_coup hπ₀_coup).symm)
  refine isOptimalMultiPlan_iff.mpr ⟨hpush_coup, hpush_int, fun π hπ hπ_int ↦ ?_⟩
  let P : (∀ i, Y i) → E × (Fin d → ℝ) := fun z ↦ (multidimHead z, multidimTail z)
  let P_inv : E × (Fin d → ℝ) → ∀ i, Y i :=
    fun p ↦ Fin.cases (motive := fun i ↦ Y i) p.1 p.2
  have hP_meas : Measurable P := measurable_multidimHead.prodMk measurable_multidimTail
  have hPinv_meas : Measurable P_inv := by
    refine Measurable.of_eval fun i ↦ Fin.cases measurable_fst (fun j ↦ ?_) i
    exact (measurable_pi_apply j).comp measurable_snd
  have hPinv_P : P_inv ∘ P = id := by
    ext z i; refine Fin.cases rfl (fun _ ↦ rfl) i
  have _ : IsProbabilityMeasure π := by
    have _ : IsProbabilityMeasure (augMultidimMarginals ν μ 0) :=
      (augMultidimMarginals_zero ν μ).symm.ndrec (motive := fun m ↦ IsProbabilityMeasure m)
        ‹IsProbabilityMeasure ν›
    exact hπ.isProbabilityMeasure 0
  let τ : Measure (ℝ × E) := U.map (fun m ↦ (m, f_ext m))
  let σ : Measure (E × (Fin d → ℝ)) := π.map P
  have _ : IsProbabilityMeasure σ := isProbabilityMeasure_map_measurable π hP_meas
  have hτ_fst : τ.fst = U :=
    (Measure.fst_map_prodMk measurable_id hf_ext_cont.measurable).trans Measure.map_id
  have hτ_snd : τ.snd = ν := by
    rw [hν_eq]
    exact Measure.snd_map_prodMk measurable_id hf_ext_cont.measurable
  have hσ_fst : σ.fst = ν := by
    rw [Measure.fst, Measure.map_map measurable_fst hP_meas]
    exact (hπ.marginal_eq 0).trans (augMultidimMarginals_zero ν μ)
  obtain ⟨ξ, hξ₁, hξ₂⟩ :=
    MeasureTheory.Measure.exists_glue_of_standardBorel_right τ σ (hτ_snd.trans hσ_fst.symm)
  let Ψ : ℝ × E × (Fin d → ℝ) → Fin (d + 1) → ℝ := fun p ↦ Fin.cons p.1 p.2.2
  have hΨ_meas : Measurable Ψ := by
    refine Measurable.of_eval fun i ↦ Fin.cases measurable_fst (fun j ↦ ?_) i
    exact (measurable_pi_apply j).comp measurable_snd.snd
  let π' : Measure (Fin (d + 1) → ℝ) := ξ.map Ψ
  have hπ'_coup : TauCeti.Measure.IsMultiCoupling π' μ_cons := ⟨fun i ↦ by
    refine Fin.cases ?_ ?_ i
    · rw [Measure.map_map (measurable_pi_apply 0) hΨ_meas]
      have hcomp : Function.eval (0 : Fin (d + 1)) ∘ Ψ =
          Prod.fst ∘ Prod.map id Prod.fst := by ext p; rfl
      rw [hcomp, ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst),
        ← Measure.fst, hξ₁, hτ_fst]
      rfl
    · intro j
      rw [Measure.map_map (measurable_pi_apply j.succ) hΨ_meas]
      have hcomp : Function.eval j.succ ∘ Ψ =
          Function.eval j ∘ Prod.snd ∘ Prod.snd := by ext p; rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply j) (measurable_snd.comp measurable_snd),
        ← Measure.map_map measurable_snd measurable_snd, ← Measure.snd, ← Measure.snd, hξ₂,
        Measure.snd, Measure.map_map measurable_snd hP_meas,
        Measure.map_map (measurable_pi_apply j) (measurable_snd.comp hP_meas)]
      exact (hπ.marginal_eq j.succ).trans (augMultidimMarginals_succ ν μ j)⟩
  have hπ'_push : π'.map Φ_ext = π := by
    rw [Measure.map_map hΦ_ext_meas hΨ_meas]
    have hae_ξ : (Φ_ext ∘ Ψ) =ᵐ[ξ] (P_inv ∘ Prod.snd) := by
      have hgraph : MeasurableSet {q : ℝ × E | q.2 = f_ext q.1} :=
        measurableSet_eq_fun measurable_snd (hf_ext_cont.measurable.comp measurable_fst)
      have hτ_ae : ∀ᵐ q ∂τ, q.2 = f_ext q.1 := by
        rw [ae_iff]
        change (U.map (fun m ↦ (m, f_ext m))) {q : ℝ × E | q.2 = f_ext q.1}ᶜ = 0
        rw [Measure.map_apply (f := fun m ↦ (m, f_ext m))
          (measurable_id.prodMk hf_ext_cont.measurable) hgraph.compl]
        have hpre : (fun m ↦ (m, f_ext m)) ⁻¹' {q : ℝ × E | q.2 = f_ext q.1}ᶜ = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h rfl
        rw [hpre, measure_empty]
      have hξ_fst2 : MeasurePreserving (Prod.map id Prod.fst) ξ τ :=
        ⟨measurable_id.prodMap measurable_fst, hξ₁⟩
      filter_upwards [hξ_fst2.quasiMeasurePreserving.ae hτ_ae] with p hp
      ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
      exact hp.symm
    rw [Measure.map_congr hae_ξ, ← Measure.map_map hPinv_meas measurable_snd, ← Measure.snd, hξ₂]
    dsimp [σ]
    rw [Measure.map_map hPinv_meas hP_meas, hPinv_P, Measure.map_id]
  have hπ'_int_S : Integrable S_clamped π' :=
    ((integrable_map_measure (hπ'_push.symm ▸ hπ_int.aestronglyMeasurable)
      hΦ_ext_meas.aemeasurable).mp (hπ'_push.symm ▸ hπ_int)).congr (hS_ae_of_coup hπ'_coup)
  calc ∫ z, multidimSurplus b z ∂π
      = ∫ z, multidimSurplus b z ∂(π'.map Φ_ext) := by rw [hπ'_push]
    _ = ∫ x, (multidimSurplus b ∘ Φ_ext) x ∂π' :=
        integral_map hΦ_ext_meas.aemeasurable hsurp_meas.aestronglyMeasurable
    _ = ∫ x, S_clamped x ∂π' := integral_congr_ae (hS_ae_of_coup hπ'_coup)
    _ ≤ ∫ x, S_clamped x ∂π₀ := hπ₀_max π' hπ'_coup hπ'_int_S
    _ = ∫ x, (multidimSurplus b ∘ Φ_ext) x ∂π₀ :=
        integral_congr_ae (hS_ae_of_coup hπ₀_coup).symm
    _ = ∫ z, multidimSurplus b z ∂(π₀.map Φ_ext) :=
        (integral_map hΦ_ext_meas.aemeasurable hsurp_meas.aestronglyMeasurable).symm

private lemma multiOTSupValue_eq_integral_of_isOptimalMultiPlan {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {s : (∀ i, X i) → ℝ}
    {π : Measure (∀ i, X i)} (hopt : IsOptimalMultiPlan μ s π) :
    multiOTSupValue μ s = ∫ x, s x ∂π := by
  obtain ⟨hπ, hs, hmax⟩ := isOptimalMultiPlan_iff.mp hopt
  rw [multiOTSupValue_apply]
  refine le_antisymm (csSup_le ⟨_, ⟨π, ⟨hπ, hs⟩, rfl⟩⟩ ?_) (le_csSup ⟨∫ x, s x ∂π, ?_⟩ ?_)
  · rintro _ ⟨π', ⟨hπ', hs'⟩, rfl⟩; exact hmax π' hπ' hs'
  · rintro _ ⟨π', ⟨hπ', hs'⟩, rfl⟩; exact hmax π' hπ' hs'
  · exact ⟨π, ⟨hπ, hs⟩, rfl⟩

/-- **Explicit integral value formula for Proposition 33**: under the hypotheses of
`isOptimalMultiPlan_curvePushforward_comonotone`, the optimal multi-marginal value equals
`∫ m in Set.Ioo 0 1, inner ℝ (b (fun j ↦ (μ j).quantile m)) (f m)`. -/
theorem multiOTSupValue_multidimSurplus_curve_eq_integral {d n : ℕ}
    {a b_hi : Fin d → ℝ} {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b_hi j)) = 1)
    {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf_c2 : ∀ k : Fin n, ∀ m ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun t ↦ f t k) m)
    (hf_nonneg : ∀ k : Fin n, ∀ m ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f m k)
    (hf_mono : ∀ k : Fin n, MonotoneOn (fun t ↦ f t k) (Set.Icc (0 : ℝ) 1))
    {b : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)} (hb_meas : Measurable b)
    (hb_super : ∀ k : Fin n, IsSupermodularOn a b_hi (fun y ↦ b y k))
    (hb_mono : ∀ k : Fin n, IsCoordMonotoneWrt a b_hi Set.univ (fun y ↦ b y k)) :
    multiOTSupValue
        (augMultidimMarginals ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map f) μ)
        (multidimSurplus b) =
      ∫ m in Set.Ioo (0 : ℝ) 1, inner ℝ (b (fun j ↦ (μ j).quantile m)) (f m) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Y : Fin (d + 1) → Type := Fin.cases (motive := fun _ ↦ Type) E (fun _ ↦ ℝ)
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let f_ext : ℝ → E := Set.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) ((Set.Icc 0 1).domRestrict f)
  have hf_ext_cont : Continuous f_ext := continuous_iccExtend_curve hf_c2
  have hf_ext_eq : ∀ m ∈ Set.Icc (0 : ℝ) 1, f_ext m = f m :=
    fun m hm ↦ Set.IccExtend_of_mem zero_le_one _ hm
  have hopt := isOptimalMultiPlan_curvePushforward_comonotone hsupp hf_c2 hf_nonneg hf_mono
    hb_meas hb_super hb_mono
  rw [multiOTSupValue_eq_integral_of_isOptimalMultiPlan hopt,
    sComonotoneCoupling_univ_cons_volume_Ioo]
  let Q : ℝ → Fin (d + 1) → ℝ := fun m ↦ Fin.cons m (fun j ↦ (μ j).quantile m)
  have hQ_meas : Measurable Q := by
    refine Measurable.of_eval fun i ↦ Fin.cases measurable_id (fun j ↦ ?_) i
    exact Measure.measurable_quantile (μ j)
  let Φ : (Fin (d + 1) → ℝ) → ∀ i, Y i :=
    fun x ↦ Fin.cases (motive := fun i ↦ Y i) (f (x 0)) (fun j ↦ x j.succ)
  let Φ_ext : (Fin (d + 1) → ℝ) → ∀ i, Y i :=
    fun x ↦ Fin.cases (motive := fun i ↦ Y i) (f_ext (x 0)) (fun j ↦ x j.succ)
  have hΦ_ext_meas : Measurable Φ_ext := by
    refine Measurable.of_eval fun i ↦ Fin.cases ?_ ?_ i
    · exact hf_ext_cont.measurable.comp (measurable_pi_apply 0)
    · intro j; exact measurable_pi_apply j.succ
  have hΦ_ae : Φ =ᵐ[U.map Q] Φ_ext := by
    have hset : MeasurableSet {x : Fin (d + 1) → ℝ | x 0 ∈ Set.Ioo (0 : ℝ) 1} :=
      measurableSet_Ioo.preimage (measurable_pi_apply 0)
    have hae_Ioo : ∀ᵐ x ∂(U.map Q), x 0 ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_map_iff hQ_meas.aemeasurable hset]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_Ioo] with x hx0
    ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
    exact (hf_ext_eq (x 0) (Set.Ioo_subset_Icc_self hx0)).symm
  have hsurp_meas : Measurable (multidimSurplus b) := by
    rw [multidimSurplus_eq_inner]
    exact (continuous_fst.inner continuous_snd).measurable.comp
      (measurable_multidimPairMap hb_meas)
  rw [Measure.map_congr hΦ_ae, Measure.map_map hΦ_ext_meas hQ_meas,
    integral_map (hΦ_ext_meas.comp hQ_meas).aemeasurable hsurp_meas.aestronglyMeasurable]
  refine integral_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun m hm ↦ ?_
  have hhead : multidimHead (Φ_ext (Q m)) = f m := hf_ext_eq m (Set.Ioo_subset_Icc_self hm)
  have htail : multidimTail (Φ_ext (Q m)) = fun j ↦ (μ j).quantile m := rfl
  change multidimSurplus b (Φ_ext (Q m)) = inner ℝ (b (fun j ↦ (μ j).quantile m)) (f m)
  rw [congr_fun (multidimSurplus_eq_inner b) (Φ_ext (Q m)), hhead, htail]

end Papers.arxiv_2211_07694
