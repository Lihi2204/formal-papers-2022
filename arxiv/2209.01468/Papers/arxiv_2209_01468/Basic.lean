module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meisam Mohammady, "Randomized Privacy
   Budget Differential Privacy", arXiv:2209.01468 (v1), https://arxiv.org/abs/2209.01468. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions, Classical Laplace Mechanism, and Randomized Laplace Mixtures

This module formalizes the foundational definitions and baseline mechanism guarantees of
Meisam Mohammady, *Randomized Privacy Budget Differential Privacy* (`arXiv:2209.01468v1`):

1. **Differential privacy and usefulness**: measure-valued and seed-pushforward
   $(\varepsilon, \delta)$-differential privacy (`IsMechanismApproxDP`, `IsMechanismPureDP`,
   `IsSeedMechanismApproxDP`) over arbitrary database adjacency relations, exact equivalences with
   `InformationTheory.IsDifferentiallyPrivate` and `InformationTheory.IsSeedDifferentiallyPrivate`,
   and $(\zeta, \gamma)$-usefulness (`IsUseful`).
2. **Baseline scalar and vector Laplace mechanisms**: pure $\varepsilon$-differential privacy of the
   scalar and $k$-dimensional Laplace mechanisms (`laplaceScalarMechanism_isPureDP`,
   `laplaceMechanism_isPureDP`) and exact $(\zeta, e^{-\zeta / b})$-usefulness of the scalar
   Laplace mechanism (`laplaceScalarMechanism_isUseful`).
3. **Randomized privacy-budget Laplace mechanism**: the mixture law
   $\mathcal{M}_q(d, \nu) = \int \mathrm{Lap}(q(d), u^{-1})\,\mathrm{d}\nu(u)$
   (`randLaplaceMechanism`), its probability-measure property, and its Lebesgue mixture density
   $p_\nu(x - q(d)) = \frac{1}{2} \int u e^{-u |x - q(d)|}\,\mathrm{d}\nu(u)$
   (`randLaplaceDensity`, `randLaplaceMechanism_eq_withDensity`).

## Main declarations

- `Papers.«arxiv-2209.01468».IsMechanismApproxDP`,
  `Papers.«arxiv-2209.01468».IsMechanismPureDP`,
  `Papers.«arxiv-2209.01468».IsSeedMechanismApproxDP`:
  differential privacy definitions over general adjacency relations and bridges to
  `InformationTheory.IsDifferentiallyPrivate`.
- `Papers.«arxiv-2209.01468».IsUseful`, `Papers.«arxiv-2209.01468».isUseful_real_iff`:
  $(\zeta, \gamma)$-usefulness of a database query mechanism.
- `Papers.«arxiv-2209.01468».laplaceScalarMechanism_isPureDP`,
  `Papers.«arxiv-2209.01468».laplaceMechanism_isPureDP`,
  `Papers.«arxiv-2209.01468».laplaceScalarMechanism_isUseful`:
  pure differential privacy and usefulness of the classical Laplace mechanism.
- `Papers.«arxiv-2209.01468».randLaplaceMechanism`,
  `Papers.«arxiv-2209.01468».isProbabilityMeasure_randLaplaceMechanism`,
  `Papers.«arxiv-2209.01468».randLaplaceDensity`,
  `Papers.«arxiv-2209.01468».randLaplaceMechanism_eq_withDensity`:
  randomized inverse-scale Laplace mechanism and its explicit Lebesgue density.

## Source correspondence

From `main.tex` (`arXiv:2209.01468v1`):

- Section 2 (`Backgrounds`, lines 69–84):
  - Definition 2.1 (lines 70–77): `IsMechanismApproxDP`, `IsMechanismPureDP`,
    `IsSeedMechanismApproxDP`, `isMechanismApproxDP_iff_isDifferentiallyPrivate`.
  - Definition 2.2 (`\label{defn:useful}`, lines 79–84): `IsUseful`, `isUseful_real_iff`.
- Section 3 (`Randomized Parameter DP`, lines 86–135):
  - Theorem 3.1 (`\label{thm: Lap mech}`, lines 112–118): `laplaceScalarMechanism_isPureDP`,
    `laplaceMechanism_isPureDP`, `laplaceScalarMechanism_isUseful`.
  - Randomized Laplace mixture (line 88 & lines 239–245): `randLaplaceMechanism`,
    `randLaplaceDensity`, `randLaplaceMechanism_eq_withDensity`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Papers.arxiv_2209_01468

/-! ### Differential privacy and usefulness definitions -/

section DifferentialPrivacyDefs

variable {D R : Type*} [MeasurableSpace R]

/-- A measure-valued mechanism $M : D \to \mathrm{Measure}\,R$ is
$(\varepsilon, \delta)$-differentially private with respect to adjacency relation $\mathrm{Adj}$
on $D$ if $M(d) \approx_{\varepsilon, \delta} M(d')$ for all adjacent $d, d' \in D$. -/
def IsMechanismApproxDP (Adj : D → D → Prop) (M : D → Measure R) (ε δ : ℝ) : Prop :=
  ∀ ⦃d d' : D⦄, Adj d d' → IsApproxIndistinguishable ε δ (M d) (M d')

/-- Unfolding formula for `IsMechanismApproxDP`. -/
lemma isMechanismApproxDP_def (Adj : D → D → Prop) (M : D → Measure R) (ε δ : ℝ) :
    IsMechanismApproxDP Adj M ε δ =
      (∀ ⦃d d' : D⦄, Adj d d' → IsApproxIndistinguishable ε δ (M d) (M d')) := rfl

/-- Characterization of `IsMechanismApproxDP`. -/
@[simp, grind =]
lemma isMechanismApproxDP_iff {Adj : D → D → Prop} {M : D → Measure R} {ε δ : ℝ} :
    IsMechanismApproxDP Adj M ε δ ↔
      ∀ ⦃d d' : D⦄, Adj d d' → IsApproxIndistinguishable ε δ (M d) (M d') := Iff.rfl

/-- A measure-valued mechanism $M : D \to \mathrm{Measure}\,R$ is $\varepsilon$-differentially
private (pure DP) with respect to $\mathrm{Adj}$ if it is $(\varepsilon, 0)$-differentially
private. -/
def IsMechanismPureDP (Adj : D → D → Prop) (M : D → Measure R) (ε : ℝ) : Prop :=
  IsMechanismApproxDP Adj M ε 0

/-- Unfolding formula for `IsMechanismPureDP`. -/
lemma isMechanismPureDP_def (Adj : D → D → Prop) (M : D → Measure R) (ε : ℝ) :
    IsMechanismPureDP Adj M ε = IsMechanismApproxDP Adj M ε 0 := rfl

/-- Characterization of `IsMechanismPureDP`. -/
@[simp, grind =]
lemma isMechanismPureDP_iff {Adj : D → D → Prop} {M : D → Measure R} {ε : ℝ} :
    IsMechanismPureDP Adj M ε ↔ IsMechanismApproxDP Adj M ε 0 := Iff.rfl

/-- Monotonicity in $(\varepsilon, \delta)$ for `IsMechanismApproxDP`. -/
lemma IsMechanismApproxDP.mono {Adj : D → D → Prop} {M : D → Measure R} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : IsMechanismApproxDP Adj M ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsMechanismApproxDP Adj M ε₂ δ₂ :=
  fun _ _ hadj ↦ (h hadj).mono hε hδ

/-- Monotonicity in $\varepsilon$ for `IsMechanismPureDP`. -/
lemma IsMechanismPureDP.mono {Adj : D → D → Prop} {M : D → Measure R} {ε₁ ε₂ : ℝ}
    (h : IsMechanismPureDP Adj M ε₁) (hε : ε₁ ≤ ε₂) :
    IsMechanismPureDP Adj M ε₂ :=
  IsMechanismApproxDP.mono h hε le_rfl

/-- Post-processing invariance of `IsMechanismApproxDP` under measurable maps. -/
theorem IsMechanismApproxDP.map {R' : Type*} [MeasurableSpace R'] {Adj : D → D → Prop}
    {M : D → Measure R} {ε δ : ℝ} (h : IsMechanismApproxDP Adj M ε δ)
    {f : R → R'} (hf : Measurable f) :
    IsMechanismApproxDP Adj (fun d ↦ (M d).map f) ε δ :=
  fun _ _ hadj ↦ (h hadj).map hf

/-- A sample-space mechanism $M : D \to \Omega \to R$ under probability measure $P$ on $\Omega$ is
$(\varepsilon, \delta)$-differentially private if its pushforward law $d \mapsto P_*(M(d))$ is
$(\varepsilon, \delta)$-differentially private. -/
def IsSeedMechanismApproxDP {Ω : Type*} [MeasurableSpace Ω] (Adj : D → D → Prop)
    (M : D → Ω → R) (P : Measure Ω) (ε δ : ℝ) : Prop :=
  IsMechanismApproxDP Adj (fun d ↦ P.map (M d)) ε δ

/-- Unfolding formula for `IsSeedMechanismApproxDP`. -/
lemma isSeedMechanismApproxDP_def {Ω : Type*} [MeasurableSpace Ω] (Adj : D → D → Prop)
    (M : D → Ω → R) (P : Measure Ω) (ε δ : ℝ) :
    IsSeedMechanismApproxDP Adj M P ε δ =
      IsMechanismApproxDP Adj (fun d ↦ P.map (M d)) ε δ := rfl

/-- Characterization of `IsSeedMechanismApproxDP`. -/
@[simp, grind =]
lemma isSeedMechanismApproxDP_iff {Ω : Type*} [MeasurableSpace Ω] {Adj : D → D → Prop}
    {M : D → Ω → R} {P : Measure Ω} {ε δ : ℝ} :
    IsSeedMechanismApproxDP Adj M P ε δ ↔
      IsMechanismApproxDP Adj (fun d ↦ P.map (M d)) ε δ := Iff.rfl

/-- On $n$-record datasets $\mathrm{Fin}\,n \to Z$ equipped with `AdjacentDatasets`,
`IsMechanismApproxDP` coincides with `InformationTheory.IsDifferentiallyPrivate`. -/
theorem isMechanismApproxDP_iff_isDifferentiallyPrivate {Z : Type*} {n : ℕ}
    (M : (Fin n → Z) → Measure R) (ε δ : ℝ) :
    IsMechanismApproxDP AdjacentDatasets M ε δ ↔ IsDifferentiallyPrivate M ε δ := by
  rw [isMechanismApproxDP_iff, isDifferentiallyPrivate_iff]

/-- On $n$-record datasets $\mathrm{Fin}\,n \to Z$ equipped with `AdjacentDatasets`,
`IsSeedMechanismApproxDP` coincides with `InformationTheory.IsSeedDifferentiallyPrivate`. -/
theorem isSeedMechanismApproxDP_iff_isSeedDifferentiallyPrivate {Z Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} (M : (Fin n → Z) → Ω → R) (P : Measure Ω) (ε δ : ℝ) :
    IsSeedMechanismApproxDP AdjacentDatasets M P ε δ ↔
      IsSeedDifferentiallyPrivate M P ε δ := by
  rw [isSeedMechanismApproxDP_iff, isSeedDifferentiallyPrivate_iff,
    isMechanismApproxDP_iff_isDifferentiallyPrivate]

end DifferentialPrivacyDefs

section UsefulnessDefs

variable {D R : Type*} [MeasurableSpace R] [PseudoMetricSpace R]

/-- A database mechanism $M : D \to \mathrm{Measure}\,R$ is $(\zeta, \gamma)$-useful for query
$q : D \to R$ if for every database $d \in D$, the output lies within distance $\zeta$ of $q(d)$
with probability at least $1 - \gamma$. -/
def IsUseful (q : D → R) (M : D → Measure R) (ζ γ : ℝ) : Prop :=
  ∀ d : D, 1 - γ ≤ (M d).real (Metric.closedBall (q d) ζ)

/-- Unfolding formula for `IsUseful`. -/
lemma isUseful_def (q : D → R) (M : D → Measure R) (ζ γ : ℝ) :
    IsUseful q M ζ γ = (∀ d : D, 1 - γ ≤ (M d).real (Metric.closedBall (q d) ζ)) := rfl

/-- Characterization of `IsUseful`. -/
@[simp, grind =]
lemma isUseful_iff {q : D → R} {M : D → Measure R} {ζ γ : ℝ} :
    IsUseful q M ζ γ ↔ ∀ d : D, 1 - γ ≤ (M d).real (Metric.closedBall (q d) ζ) := Iff.rfl

/-- On $\mathbb{R}$, $(\zeta, \gamma)$-usefulness states that
$\mathbb{P}_{M(d)}([q(d) - \zeta, q(d) + \zeta]) \ge 1 - \gamma$ for every $d \in D$. -/
theorem isUseful_real_iff {q : D → ℝ} {M : D → Measure ℝ} {ζ γ : ℝ} :
    IsUseful q M ζ γ ↔ ∀ d : D, 1 - γ ≤ (M d).real (Set.Icc (q d - ζ) (q d + ζ)) := by
  simp only [isUseful_iff, Real.closedBall_eq_Icc]

end UsefulnessDefs

/-! ### Classical Laplace mechanism guarantees -/

section ClassicalLaplace

variable {D : Type*}

/-- Scalar Laplace mechanism privacy guarantee: if $q : D \to \mathbb{R}$ has sensitivity at most
$\Delta$ under $\mathrm{Adj}$ and $b > 0$ satisfies $\Delta \le \varepsilon b$ (i.e.
$b \ge \Delta / \varepsilon$), then $d \mapsto \mathrm{Lap}(q(d), b)$ is
$\varepsilon$-differentially private. -/
theorem laplaceScalarMechanism_isPureDP {Adj : D → D → Prop} {q : D → ℝ} {Δ ε b : ℝ}
    (hb : 0 < b) (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δ) (hΔb : Δ ≤ ε * b) :
    IsMechanismPureDP Adj (fun d ↦ TauCeti.Probability.laplaceMeasure (q d) b) ε := by
  rw [isMechanismPureDP_iff, isMechanismApproxDP_iff]
  intro d d' hadj
  have hle : |q d - q d'| / b ≤ ε := (div_le_iff₀ hb).mpr ((hq hadj).trans hΔb)
  exact (isApproxIndistinguishable_laplaceMeasure hb (q d) (q d')).mono hle le_rfl

/-- Vector Laplace mechanism privacy guarantee: if $q : D \to \mathbb{R}^k$ has $\ell_1$-sensitivity
at most $\Delta_1$ under $\mathrm{Adj}$ and $b > 0$ satisfies $\Delta_1 \le \varepsilon b$, then
$d \mapsto \mathrm{Lap}(q(d), b)^k$ is $\varepsilon$-differentially private. -/
theorem laplaceMechanism_isPureDP {k : ℕ} {Adj : D → D → Prop} {q : D → (Fin k → ℝ)}
    {Δ₁ ε b : ℝ} (hb : 0 < b)
    (hq : ∀ ⦃d d' : D⦄, Adj d d' → ∑ i : Fin k, |q d i - q d' i| ≤ Δ₁) (hΔb : Δ₁ ≤ ε * b) :
    IsMechanismPureDP Adj (fun d ↦ laplacePiMeasure (q d) b) ε := by
  rw [isMechanismPureDP_iff, isMechanismApproxDP_iff]
  intro d d' hadj
  have hle : (∑ i : Fin k, |q d i - q d' i|) / b ≤ ε := (div_le_iff₀ hb).mpr ((hq hadj).trans hΔb)
  exact (isApproxIndistinguishable_laplacePiMeasure hb (q d) (q d')).mono hle le_rfl

/-- Scalar Laplace usefulness formula: for $b > 0$ and $\zeta \ge 0$, the scalar Laplace mechanism
$d \mapsto \mathrm{Lap}(q(d), b)$ has exact ball probability
$\mathbb{P}(|M_q(d) - q(d)| \le \zeta) = 1 - e^{-\zeta / b}$. -/
theorem laplaceMeasure_real_Icc_eq {b ζ : ℝ} (hb : 0 < b) (hζ : 0 ≤ ζ) (μ : ℝ) :
    (TauCeti.Probability.laplaceMeasure μ b).real (Set.Icc (μ - ζ) (μ + ζ)) =
      1 - Real.exp (-ζ / b) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ
  have hcompl : (Set.Icc (μ - ζ) (μ + ζ))ᶜ = Set.Iio (μ - ζ) ∪ Set.Ioi (μ + ζ) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union, Set.mem_Iio,
      Set.mem_Ioi]
  have hdisj : Disjoint (Set.Iio (μ - ζ)) (Set.Ioi (μ + ζ)) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    linarith [Set.mem_Iio.mp hx1, Set.mem_Ioi.mp hx2]
  have hIoi : (TauCeti.Probability.laplaceMeasure μ b).real (Set.Ioi (μ + ζ)) =
      Real.exp (-ζ / b) / 2 := by
    rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb (by linarith)]
    ring_nf
  have hIio : (TauCeti.Probability.laplaceMeasure μ b).real (Set.Iio (μ - ζ)) =
      Real.exp (-ζ / b) / 2 := by
    have hns : NullSingletonClass (TauCeti.Probability.laplaceMeasure μ b) := by
      rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
      infer_instance
    have heq : (TauCeti.Probability.laplaceMeasure μ b).real (Set.Iio (μ - ζ)) =
        (TauCeti.Probability.laplaceMeasure μ b).real (Set.Iic (μ - ζ)) := by
      simp only [measureReal_def, ← Set.Iic_sdiff_right,
        measure_sdiff_null (measure_singleton (μ - ζ))]
    rw [heq, TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (by linarith)]
    ring_nf
  have hcompl_real : (TauCeti.Probability.laplaceMeasure μ b).real (Set.Icc (μ - ζ) (μ + ζ))ᶜ =
      1 - (TauCeti.Probability.laplaceMeasure μ b).real (Set.Icc (μ - ζ) (μ + ζ)) := by
    simp only [measureReal_def, prob_compl_eq_one_sub measurableSet_Icc]
    rw [ENNReal.toReal_sub_of_le (prob_le_one) (by simp), ENNReal.toReal_one]
  rw [hcompl, measureReal_union hdisj measurableSet_Ioi, hIio, hIoi] at hcompl_real
  linarith

/-- Scalar Laplace mechanism usefulness: for $b > 0$ and $\zeta \ge 0$,
$d \mapsto \mathrm{Lap}(q(d), b)$ is $(\zeta, e^{-\zeta / b})$-useful. -/
theorem laplaceScalarMechanism_isUseful (q : D → ℝ) {b ζ : ℝ} (hb : 0 < b) (hζ : 0 ≤ ζ) :
    IsUseful q (fun d ↦ TauCeti.Probability.laplaceMeasure (q d) b) ζ (Real.exp (-ζ / b)) := by
  rw [isUseful_real_iff]
  intro d
  rw [laplaceMeasure_real_Icc_eq hb hζ (q d)]

end ClassicalLaplace

/-! ### Randomized privacy-budget Laplace mechanism and mixture density -/

section RandomizedLaplace

variable {D : Type*}

/-- The Randomized DP Laplace mechanism $\mathcal{M}_q(d, \nu)$ obtained by drawing the inverse
scale parameter $u = 1/b$ from probability measure $\nu$ and releasing
$\mathrm{Lap}(q(d), u^{-1})$. -/
noncomputable def randLaplaceMechanism (q : D → ℝ) (ν : Measure ℝ) (d : D) : Measure ℝ :=
  ν.bind fun u ↦ TauCeti.Probability.laplaceMeasure (q d) u⁻¹

/-- Unfolding formula for `randLaplaceMechanism`. -/
lemma randLaplaceMechanism_def (q : D → ℝ) (ν : Measure ℝ) (d : D) :
    randLaplaceMechanism q ν d =
      ν.bind fun u ↦ TauCeti.Probability.laplaceMeasure (q d) u⁻¹ := rfl

/-- Pointwise evaluation of `randLaplaceMechanism`. -/
@[simp, grind =]
lemma randLaplaceMechanism_apply (q : D → ℝ) (ν : Measure ℝ) (d : D) :
    randLaplaceMechanism q ν d =
      ν.bind fun u ↦ TauCeti.Probability.laplaceMeasure (q d) u⁻¹ := rfl

/-- Measurability of the Laplace kernel $u \mapsto \mathrm{Lap}(\mu, u^{-1})$. -/
lemma measurable_laplaceMeasure_inv (μ : ℝ) :
    Measurable fun u : ℝ ↦ TauCeti.Probability.laplaceMeasure μ u⁻¹ :=
  TauCeti.Probability.measurable_laplaceMeasure.comp (measurable_const.prodMk measurable_inv)

/-- Whenever $\nu$ is a probability measure supported on $(0, \infty)$, $\mathcal{M}_q(d, \nu)$
is a probability measure for every database $d \in D$. -/
theorem isProbabilityMeasure_randLaplaceMechanism (q : D → ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hpos : ∀ᵐ u ∂ν, 0 < u) (d : D) :
    IsProbabilityMeasure (randLaplaceMechanism q ν d) := by
  refine ⟨?_⟩
  rw [randLaplaceMechanism_def,
    Measure.bind_apply MeasurableSet.univ (measurable_laplaceMeasure_inv (q d)).aemeasurable]
  have h1 : (fun u ↦ TauCeti.Probability.laplaceMeasure (q d) u⁻¹ Set.univ) =ᵐ[ν] fun _ ↦ 1 := by
    filter_upwards [hpos] with u hu
    have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (q d) u⁻¹) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (inv_pos.mpr hu) (q d)
    exact measure_univ
  rw [lintegral_congr_ae h1, lintegral_one, measure_univ]

/-- The Lebesgue mixture density profile
$p_\nu(w) = \frac{1}{2} \int u e^{-u |w|}\,\mathrm{d}\nu(u)$ of the Randomized DP Laplace noise
around $0$. -/
noncomputable def randLaplaceDensity (ν : Measure ℝ) (w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u, u * Real.exp (-u * |w|) ∂ν

/-- Unfolding formula for `randLaplaceDensity`. -/
lemma randLaplaceDensity_def (ν : Measure ℝ) (w : ℝ) :
    randLaplaceDensity ν w = (1 / 2 : ℝ) * ∫ u, u * Real.exp (-u * |w|) ∂ν := rfl

/-- Pointwise evaluation of `randLaplaceDensity`. -/
@[simp, grind =]
lemma randLaplaceDensity_apply (ν : Measure ℝ) (w : ℝ) :
    randLaplaceDensity ν w = (1 / 2 : ℝ) * ∫ u, u * Real.exp (-u * |w|) ∂ν := rfl

/-- Symmetry of `randLaplaceDensity`: $p_\nu(-w) = p_\nu(w)$. -/
lemma randLaplaceDensity_neg (ν : Measure ℝ) (w : ℝ) :
    randLaplaceDensity ν (-w) = randLaplaceDensity ν w := by
  simp only [randLaplaceDensity_def, abs_neg]

/-- Nonnegativity of `randLaplaceDensity` when $\nu$ is supported on $[0, \infty)$. -/
lemma randLaplaceDensity_nonneg {ν : Measure ℝ} (hnonneg : ∀ᵐ u ∂ν, 0 ≤ u) (w : ℝ) :
    0 ≤ randLaplaceDensity ν w := by
  rw [randLaplaceDensity_def]
  refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
  filter_upwards [hnonneg] with u hu
  exact mul_nonneg hu (Real.exp_nonneg _)

/-- For $u > 0$, the Laplace density at $x$ with location $\mu$ and scale $u^{-1}$ equals
$\frac{1}{2} u e^{-u |x - \mu|}$. -/
lemma laplacePDFReal_inv_eq {u : ℝ} (hu : 0 < u) (μ x : ℝ) :
    TauCeti.Probability.laplacePDFReal μ u⁻¹ x =
      (1 / 2 : ℝ) * (u * Real.exp (-u * |x - μ|)) := by
  rw [TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hu)]
  have hdiv : -|x - μ| / u⁻¹ = -u * |x - μ| := by
    rw [div_inv_eq_mul]; ring
  rw [hdiv]
  field_simp [hu.ne']

/-- Measurability of `randLaplaceDensity ν`. -/
lemma measurable_randLaplaceDensity (ν : Measure ℝ) [SFinite ν] :
    Measurable (randLaplaceDensity ν) := by
  unfold randLaplaceDensity
  refine measurable_const.mul (StronglyMeasurable.measurable ?_)
  have hcont : Continuous (fun p : ℝ × ℝ ↦ p.1 * Real.exp (-p.1 * |p.2|)) := by fun_prop
  exact StronglyMeasurable.integral_prod_left hcont.stronglyMeasurable

/-- If $\nu$ is a finite measure supported on $(0, \infty)$ with
$\int u\,\mathrm{d}\nu(u) < \infty$, then `randLaplaceMechanism q ν d` has Lebesgue density
$x \mapsto \mathrm{ENNReal.ofReal}(\mathrm{randLaplaceDensity}\ \nu\ (x - q(d)))$. -/
theorem randLaplaceMechanism_eq_withDensity (q : D → ℝ) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hpos : ∀ᵐ u ∂ν, 0 < u) (hint : Integrable id ν) (d : D) :
    randLaplaceMechanism q ν d =
      volume.withDensity fun x ↦ ENNReal.ofReal (randLaplaceDensity ν (x - q d)) := by
  ext E hE
  rw [randLaplaceMechanism_def,
    Measure.bind_apply hE (measurable_laplaceMeasure_inv (q d)).aemeasurable,
    withDensity_apply _ hE]
  have h_ae_eq : (fun u ↦ TauCeti.Probability.laplaceMeasure (q d) u⁻¹ E) =ᵐ[ν]
      fun u ↦ ∫⁻ x in E, ENNReal.ofReal ((1 / 2 : ℝ) * (u * Real.exp (-u * |x - q d|))) := by
    filter_upwards [hpos] with u hu
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity, withDensity_apply _ hE]
    refine setLIntegral_congr_fun hE (fun x _ ↦ ?_)
    rw [TauCeti.Probability.laplacePDF_eq_ofReal, laplacePDFReal_inv_eq hu (q d) x]
  rw [lintegral_congr_ae h_ae_eq]
  have hmeas_prod : Measurable (Function.uncurry fun (x u : ℝ) ↦
      ENNReal.ofReal ((1 / 2 : ℝ) * (u * Real.exp (-u * |x - q d|)))) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact (continuous_const.mul (continuous_snd.mul (Real.continuous_exp.comp
      (continuous_snd.neg.mul (continuous_abs.comp (continuous_fst.sub continuous_const))))))
  rw [← lintegral_lintegral_swap (μ := volume.restrict E) (ν := ν) hmeas_prod.aemeasurable]
  refine setLIntegral_congr_fun hE (fun x _ ↦ ?_)
  rw [randLaplaceDensity_def]
  have hint_x : Integrable (fun u : ℝ ↦ u * Real.exp (-u * |x - q d|)) ν := by
    refine hint.norm.mono' ?_ ?_
    · exact (continuous_id.mul (Real.continuous_exp.comp
        (continuous_id.neg.mul continuous_const))).aestronglyMeasurable
    · filter_upwards [hpos] with u hu
      have hexp_le : Real.exp (-u * |x - q d|) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [abs_nonneg (x - q d)]
      simp only [id_eq, Real.norm_of_nonneg (mul_nonneg hu.le (Real.exp_nonneg _)),
        Real.norm_eq_abs, abs_of_pos hu]
      nlinarith
  have hnonneg_x : 0 ≤ᵐ[ν] fun u : ℝ ↦ u * Real.exp (-u * |x - q d|) := by
    filter_upwards [hpos] with u hu
    exact mul_nonneg hu.le (Real.exp_nonneg _)
  simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hint_x hnonneg_x]

end RandomizedLaplace

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: on `Fin 2 → Bool`, the first-coordinate indicator query perturbed by
`randLaplaceMechanism` under a Dirac inverse-scale distribution $\delta_1$ is
$(1, 0)$-differentially private and $(1, e^{-1})$-useful. -/
lemma exists_isMechanismPureDP_and_isUseful_bool :
    ∃ (q : (Fin 2 → Bool) → ℝ) (M : (Fin 2 → Bool) → Measure ℝ),
      IsMechanismPureDP AdjacentDatasets M 1 ∧ IsUseful q M 1 (Real.exp (-1)) := by
  let q : (Fin 2 → Bool) → ℝ := fun d ↦ if d 0 then 1 else 0
  let M : (Fin 2 → Bool) → Measure ℝ := fun d ↦ TauCeti.Probability.laplaceMeasure (q d) 1
  refine ⟨q, M, ?_, ?_⟩
  · refine laplaceScalarMechanism_isPureDP (Δ := 1) zero_lt_one (fun d d' _ ↦ ?_) (by norm_num)
    dsimp [q]; cases d 0 <;> cases d' 0 <;> norm_num
  · simpa [M] using laplaceScalarMechanism_isUseful q zero_lt_one zero_le_one

/-- Negative witness: on `Fin 2 → Bool`, the $(1, 0)$-private scalar Laplace mechanism fails
$(1 / 2, 0)$-differential privacy. -/
lemma not_isMechanismPureDP_bool_laplace_half :
    ¬ IsMechanismPureDP AdjacentDatasets
      (fun (d : Fin 2 → Bool) ↦ TauCeti.Probability.laplaceMeasure (if d 0 then 1 else 0) 1)
      (1 / 2) := by
  rw [isMechanismPureDP_iff, isMechanismApproxDP_iff_isDifferentiallyPrivate]
  simpa using not_isDifferentiallyPrivate_bool_laplaceScalar_half zero_lt_one

end Witnesses

end Papers.arxiv_2209_01468
