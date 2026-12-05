module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cunha, Gauthier Gidel, Fabian
   Pedregosa, Damien Scieur, Courtney Paquette, "Only Tails Matter: Average-Case Universality
   and Robustness in the Convex Regime", arXiv:2206.09901v1, https://arxiv.org/abs/2206.09901.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2206_09901.AverageCase
public import Papers.arxiv_2206_09901.Methods

import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.LiouvilleEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Edge-Concentrated Spectral Distributions and Gradient Descent Average-Case Rates

Formalization of edge-concentrated spectral distributions, universal Beta-density sandwiches,
slow-logarithmic oscillatory counterexample measures, random SPD quadratic realizations, and
average-case convergence rates of constant-stepsize gradient descent from Cunha, Gidel,
Pedregosa, Scieur, and Paquette, *Only Tails Matter: Average-Case Universality and Robustness in
the Convex Regime* (`arXiv:2206.09901v1`), under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.HasEdgeConcentration`, `ProbabilityTheory.hasEdgeConcentration_iff`,
  `ProbabilityTheory.betaSpectralDist_hasEdgeConcentration`,
  `ProbabilityTheory.marchenkoPasturScaled_one_hasEdgeConcentration`.
* `ProbabilityTheory.exists_density_sandwich_of_hasEdgeConcentration`,
  `ProbabilityTheory.exists_setIntegral_betaSpectralDist_sandwich`,
  `ProbabilityTheory.exists_integral_betaSpectralDist_sandwich`,
  `ProbabilityTheory.integral_isTheta_betaSpectralDist`,
  `ProbabilityTheory.isTheta_of_betaSpectralDist`,
  `ProbabilityTheory.ae_mem_Ioo_of_hasEdgeConcentration`,
  `ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration`,
  `ProbabilityTheory.integral_sq_mul_pow_pos_of_hasEdgeConcentration`.
* `ProbabilityTheory.oscillatoryNormConst`, `ProbabilityTheory.oscillatoryEdgeDist`,
  `ProbabilityTheory.oscillatoryEdgeDist_hasEdgeConcentration`,
  `ProbabilityTheory.exists_oscillatoryEdgeDist_not_tendsto_of_bound`,
  `ProbabilityTheory.exists_oscillatoryEdgeDist_not_tendsto`.
* `ProbabilityTheory.integrable_trace_pow_of_hasFiniteMoments`,
  `ProbabilityTheory.exists_randomQuad_of_esd`.
* `Optimization.integral_gdPoly_sq_tail_isBigO`,
  `Optimization.integral_betaSpectralDist_gdPoly_sq_mul_pow`,
  `Optimization.integral_betaSpectralDist_gdPoly_sq_mul_pow_eq_gamma`,
  `Optimization.integral_gdPoly_sq_mul_pow_isTheta`,
  `Optimization.integral_gdPoly_sq_Iio_isTheta`,
  `Optimization.integral_gdPoly_sq_mul_id_isTheta`,
  `Optimization.integral_gdPoly_sq_mul_sq_isTheta`,
  `Optimization.expected_gdIter_averageCase_rates`.

## Source correspondence

* `main.tex` (Section 4, lines 450–462, 599–611; Appendix C,
  lines 1039–1059): Standing Assumption 4.1 (`HasEdgeConcentration`), oscillatory counterexample
  mechanism for Theorems 4.1 and 4.4, and Theorem 4.5 (`\label{the: gd rates}`,
  `\label{eq: closed form}`).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Asymptotics ENNReal NNReal Polynomial ProbabilityTheory Topology

namespace Papers.arxiv_2206_09901

namespace ProbabilityTheory

/-! ### 1. Edge-Concentrated Spectral Measures -/

/-- Edge-concentration condition on `(0, L)` (`0 < L`, `-1 < τ`, `-1 < ξ`): `ν` is a probability
measure with a positive continuous Lebesgue density `w` on `(0, L)` satisfying `w(x) = Θ(x ^ ξ)`
near `0` and `w(x) = Θ((L - x) ^ τ)` near `L`. -/
def HasEdgeConcentration (L τ ξ : ℝ) (ν : Measure ℝ) : Prop :=
  0 < L ∧ -1 < τ ∧ -1 < ξ ∧ IsProbabilityMeasure ν ∧
    ∃ w : ℝ → ℝ, ContinuousOn w (Set.Ioo 0 L) ∧ (∀ x ∈ Set.Ioo 0 L, 0 < w x) ∧
      ν = (MeasureTheory.volume.restrict (Set.Ioo 0 L)).withDensity
        (fun x ↦ ENNReal.ofReal (w x)) ∧
      (∃ δ₀ > 0, ∃ c₀ > 0, ∃ C₀ > 0, ∀ x ∈ Set.Ioo 0 (min δ₀ L),
        c₀ * x ^ ξ ≤ w x ∧ w x ≤ C₀ * x ^ ξ) ∧
      (∃ δ₁ > 0, ∃ c₁ > 0, ∃ C₁ > 0, ∀ x ∈ Set.Ioo (max 0 (L - δ₁)) L,
        c₁ * (L - x) ^ τ ≤ w x ∧ w x ≤ C₁ * (L - x) ^ τ)

theorem hasEdgeConcentration_def (L τ ξ : ℝ) (ν : Measure ℝ) :
    HasEdgeConcentration L τ ξ ν =
      (0 < L ∧ -1 < τ ∧ -1 < ξ ∧ IsProbabilityMeasure ν ∧
        ∃ w : ℝ → ℝ, ContinuousOn w (Set.Ioo 0 L) ∧ (∀ x ∈ Set.Ioo 0 L, 0 < w x) ∧
          ν = (MeasureTheory.volume.restrict (Set.Ioo 0 L)).withDensity
            (fun x ↦ ENNReal.ofReal (w x)) ∧
          (∃ δ₀ > 0, ∃ c₀ > 0, ∃ C₀ > 0, ∀ x ∈ Set.Ioo 0 (min δ₀ L),
            c₀ * x ^ ξ ≤ w x ∧ w x ≤ C₀ * x ^ ξ) ∧
          (∃ δ₁ > 0, ∃ c₁ > 0, ∃ C₁ > 0, ∀ x ∈ Set.Ioo (max 0 (L - δ₁)) L,
            c₁ * (L - x) ^ τ ≤ w x ∧ w x ≤ C₁ * (L - x) ^ τ)) := by rfl

theorem hasEdgeConcentration_iff {L τ ξ : ℝ} {ν : Measure ℝ} :
    HasEdgeConcentration L τ ξ ν ↔
      0 < L ∧ -1 < τ ∧ -1 < ξ ∧ IsProbabilityMeasure ν ∧
        ∃ w : ℝ → ℝ, ContinuousOn w (Set.Ioo 0 L) ∧ (∀ x ∈ Set.Ioo 0 L, 0 < w x) ∧
          ν = (MeasureTheory.volume.restrict (Set.Ioo 0 L)).withDensity
            (fun x ↦ ENNReal.ofReal (w x)) ∧
          (∃ δ₀ > 0, ∃ c₀ > 0, ∃ C₀ > 0, ∀ x ∈ Set.Ioo 0 (min δ₀ L),
            c₀ * x ^ ξ ≤ w x ∧ w x ≤ C₀ * x ^ ξ) ∧
          (∃ δ₁ > 0, ∃ c₁ > 0, ∃ C₁ > 0, ∀ x ∈ Set.Ioo (max 0 (L - δ₁)) L,
            c₁ * (L - x) ^ τ ≤ w x ∧ w x ≤ C₁ * (L - x) ^ τ) := by rfl

namespace HasEdgeConcentration

/-- Strict positivity of the upper spectral endpoint `L`. -/
theorem L_pos {L τ ξ : ℝ} {ν : Measure ℝ} (hν : HasEdgeConcentration L τ ξ ν) : 0 < L := hν.1
/-- Integrability threshold `-1 < τ` at the upper spectral edge `L`. -/
theorem τ_gt {L τ ξ : ℝ} {ν : Measure ℝ} (hν : HasEdgeConcentration L τ ξ ν) : -1 < τ := hν.2.1
/-- Integrability threshold `-1 < ξ` at the lower spectral edge `0`. -/
theorem ξ_gt {L τ ξ : ℝ} {ν : Measure ℝ} (hν : HasEdgeConcentration L τ ξ ν) : -1 < ξ := hν.2.2.1
/-- Every edge-concentrated spectral distribution is a probability measure. -/
theorem isProbabilityMeasure {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : HasEdgeConcentration L τ ξ ν) : IsProbabilityMeasure ν := hν.2.2.2.1

end HasEdgeConcentration

/-! ### 2. Non-Vacuity and Canonical Spectral Distributions -/

private lemma rpow_sandwich_on_Icc {a b : ℝ} (ha : 0 < a) {u : ℝ} (hu : u ∈ Set.Icc a b) (s : ℝ) :
    min (a ^ s) (b ^ s) ≤ u ^ s ∧ u ^ s ≤ max (a ^ s) (b ^ s) := by
  rcases le_or_gt 0 s with hs | hs
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow ha.le hu.1 hs),
      (Real.rpow_le_rpow (ha.le.trans hu.1) hu.2 hs).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (ha.trans_le hu.1) hu.2 hs.le),
      (Real.rpow_le_rpow_of_nonpos ha hu.1 hs.le).trans (le_max_left _ _)⟩

private lemma continuousOn_betaKernel {L τ ξ : ℝ} :
    ContinuousOn (fun x : ℝ ↦ x ^ ξ * (L - x) ^ τ) (Set.Ioo 0 L) := fun x hx ↦
  ((Real.continuousAt_rpow_const x ξ (Or.inl hx.1.ne')).mul
    ((continuousAt_const.sub continuousAt_id).rpow_const
      (Or.inl (sub_pos.mpr hx.2).ne'))).continuousWithinAt

private lemma betaSpectralDist_eq_restrict_withDensity {L τ ξ : ℝ} (hL : 0 < L) :
    betaSpectralDist L τ ξ = (volume.restrict (Set.Ioo 0 L)).withDensity fun x ↦
      ENNReal.ofReal ((L ^ (ξ + τ + 1) * _root_.ProbabilityTheory.beta (ξ + 1) (τ + 1))⁻¹ *
        (x ^ ξ * (L - x) ^ τ)) := by
  rw [betaSpectralDist_eq_withDensity hL, ← withDensity_indicator measurableSet_Ioo]
  congr 1; funext x
  by_cases hx : x ∈ Set.Ioo 0 L
  · have hx' : 0 < x ∧ x < L := hx
    rw [Set.indicator_of_mem hx, ite_eq_left_iff.mpr fun hnot ↦ absurd hx' hnot]; ring_nf
  · have hnot : ¬ (0 < x ∧ x < L) := hx
    rw [Set.indicator_of_notMem hx, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ENNReal.ofReal_zero]

/-- Every generalized Beta spectral distribution `betaSpectralDist L τ ξ` (`0 < L`, `-1 < τ`,
`-1 < ξ`) satisfies `HasEdgeConcentration L τ ξ`. -/
theorem betaSpectralDist_hasEdgeConcentration {L τ ξ : ℝ} (hL : 0 < L) (hτ : -1 < τ)
    (hξ : -1 < ξ) : HasEdgeConcentration L τ ξ (betaSpectralDist L τ ξ) := by
  let κ : ℝ := (L ^ (ξ + τ + 1) * _root_.ProbabilityTheory.beta (ξ + 1) (τ + 1))⁻¹
  have hκ : 0 < κ := inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos hL _)
    (_root_.ProbabilityTheory.beta_pos (by linarith) (by linarith)))
  let w : ℝ → ℝ := fun x ↦ κ * (x ^ ξ * (L - x) ^ τ)
  refine ⟨hL, hτ, hξ, isProbabilityMeasure_betaSpectralDist hτ hξ, w,
    continuousOn_const.mul continuousOn_betaKernel, fun x hx ↦ mul_pos hκ
      (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)),
    betaSpectralDist_eq_restrict_withDensity hL, ?_, ?_⟩
  · refine ⟨L / 2, by positivity, κ * min ((L / 2) ^ τ) (L ^ τ),
      mul_pos hκ (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hL _)),
      κ * max ((L / 2) ^ τ) (L ^ τ),
      mul_pos hκ (lt_max_of_lt_left (Real.rpow_pos_of_pos (by positivity) _)), fun x hx ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := rpow_sandwich_on_Icc (by positivity)
      (⟨by linarith [hx.2, min_le_left (L / 2) L], by linarith [hx.1]⟩ :
        L - x ∈ Set.Icc (L / 2) L) τ
    have hxξ : 0 ≤ κ * x ^ ξ := mul_nonneg hκ.le (Real.rpow_nonneg hx.1.le _)
    dsimp [w]; exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hlo hxξ],
      by nlinarith [mul_le_mul_of_nonneg_left hhi hxξ]⟩
  · refine ⟨L / 2, by positivity, κ * min ((L / 2) ^ ξ) (L ^ ξ),
      mul_pos hκ (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hL _)),
      κ * max ((L / 2) ^ ξ) (L ^ ξ),
      mul_pos hκ (lt_max_of_lt_left (Real.rpow_pos_of_pos (by positivity) _)), fun x hx ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := rpow_sandwich_on_Icc (by positivity)
      (⟨by linarith [hx.1, le_max_right (0 : ℝ) (L - L / 2)], hx.2.le⟩ : x ∈ Set.Icc (L / 2) L) ξ
    have hLτ : 0 ≤ κ * (L - x) ^ τ := mul_nonneg hκ.le (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
    dsimp [w]; exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hlo hLτ],
      by nlinarith [mul_le_mul_of_nonneg_right hhi hLτ]⟩

/-- At aspect ratio `r = 1` and `0 < σSq`, the scaled Marchenko–Pastur distribution satisfies
`HasEdgeConcentration (4 * σSq) (1 / 2) (-1 / 2)`. -/
theorem marchenkoPasturScaled_one_hasEdgeConcentration {σSq : ℝ≥0} (hσ : 0 < σSq) :
    HasEdgeConcentration (4 * (σSq : ℝ)) (1 / 2) (-(1 / 2 : ℝ)) (marchenkoPasturScaled 1 σSq) := by
  have hσ_pos : (0 : ℝ) < σSq := hσ
  rw [marchenkoPasturScaled_one_eq_betaSpectralDist hσ]
  exact betaSpectralDist_hasEdgeConcentration (by positivity) (by norm_num) (by norm_num)

/-! ### 3. Global Two-Sided Beta Sandwich, Finite Moments, and Strict Positivity -/

private lemma div_prod_sandwich {c C m M p q w : ℝ} (hc : 0 < c) (hC : 0 < C) (hm : 0 < m)
    (hM : 0 < M) (hp : 0 ≤ p) (hw : c * p ≤ w ∧ w ≤ C * p) (hq : m ≤ q ∧ q ≤ M) :
    (c / M) * (p * q) ≤ w ∧ w ≤ (C / m) * (p * q) :=
  ⟨((div_mul_eq_mul_div _ _ _).trans_le <| (div_le_iff₀ hM).mpr <|
      (mul_assoc c p q).symm.trans_le (mul_le_mul_of_nonneg_left hq.2 (mul_nonneg hc.le hp))).trans
    hw.1,
   hw.2.trans <| ((le_div_iff₀ hm).mpr <|
      (mul_le_mul_of_nonneg_left hq.1 (mul_nonneg hC.le hp)).trans_eq (mul_assoc C p q)).trans_eq
    (div_mul_eq_mul_div _ _ _).symm⟩

/-- Compactness upgrade of `HasEdgeConcentration`: local edge `Θ`-bounds near `0` and `L` together
with positivity and continuity on `(0, L)` yield a global two-sided sandwich against the Beta
kernel `x ^ ξ * (L - x) ^ τ` on `(0, L)`. -/
theorem exists_density_sandwich_of_hasEdgeConcentration {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : HasEdgeConcentration L τ ξ ν) :
    ∃ w : ℝ → ℝ, ContinuousOn w (Set.Ioo 0 L) ∧ (∀ x ∈ Set.Ioo 0 L, 0 < w x) ∧
      ν = (MeasureTheory.volume.restrict (Set.Ioo 0 L)).withDensity
        (fun x ↦ ENNReal.ofReal (w x)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ x ∈ Set.Ioo 0 L, c * (x ^ ξ * (L - x) ^ τ) ≤ w x ∧ w x ≤ C * (x ^ ξ * (L - x) ^ τ) := by
  rcases hν with ⟨hL, _, _, _, w, hw_cont, hw_pos, hν_eq,
    ⟨δ₀, hδ₀, c₀, hc₀, C₀, hC₀, h0⟩, ⟨δ₁, hδ₁, c₁, hc₁, C₁, hC₁, h1⟩⟩
  refine ⟨w, hw_cont, hw_pos, hν_eq, ?_⟩
  let a : ℝ := min (δ₀ / 2) (L / 3); let b : ℝ := L - min (δ₁ / 2) (L / 3)
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  have ha_le : a ≤ L / 3 := min_le_right _ _
  have hb_ge : 2 * L / 3 ≤ b := by linarith [min_le_right (δ₁ / 2) (L / 3)]
  have hab : a < b := by linarith
  have hb_lt : b < L := by
    linarith [show 0 < min (δ₁ / 2) (L / 3) from lt_min (by positivity) (by positivity)]
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 L := fun x hx ↦ ⟨ha_pos.trans_le hx.1, hx.2.trans_lt hb_lt⟩
  let u : ℝ → ℝ := fun x ↦ x ^ ξ * (L - x) ^ τ
  have hu_pos : ∀ x ∈ Set.Ioo 0 L, 0 < u x := fun x hx ↦
    mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
  let q : ℝ → ℝ := fun x ↦ w x / u x
  have hq_cont : ContinuousOn q (Set.Icc a b) :=
    (hw_cont.mono hsub).div (continuousOn_betaKernel.mono hsub) fun x hx ↦ (hu_pos x (hsub hx)).ne'
  obtain ⟨xmin, hxmin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab.le⟩ hq_cont
  obtain ⟨xmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ hq_cont
  have hqmin : 0 < q xmin := div_pos (hw_pos _ (hsub hxmin)) (hu_pos _ (hsub hxmin))
  let mL := min ((2 * L / 3) ^ τ) (L ^ τ); let ML := max ((2 * L / 3) ^ τ) (L ^ τ)
  let m0 := min ((2 * L / 3) ^ ξ) (L ^ ξ); let M0 := max ((2 * L / 3) ^ ξ) (L ^ ξ)
  have hmL : 0 < mL := lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hL _)
  have hML : 0 < ML := lt_max_of_lt_left (Real.rpow_pos_of_pos (by positivity) _)
  have hm0 : 0 < m0 := lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hL _)
  have hM0 : 0 < M0 := lt_max_of_lt_left (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨min (c₀ / ML) (min (c₁ / M0) (q xmin)), max (C₀ / mL) (max (C₁ / m0) (q xmax)),
    lt_min (div_pos hc₀ hML) (lt_min (div_pos hc₁ hM0) hqmin),
    lt_max_of_lt_left (div_pos hC₀ hmL), fun x hx ↦ ?_⟩
  have hux_nn : 0 ≤ u x := (hu_pos x hx).le
  rcases lt_or_ge x a with hxa | hax
  · obtain ⟨hlo, hhi⟩ := div_prod_sandwich hc₀ hC₀ hmL hML (Real.rpow_nonneg hx.1.le ξ)
      (h0 x ⟨hx.1, lt_min (by linarith [min_le_left (δ₀ / 2) (L / 3)]) (by linarith)⟩)
      (rpow_sandwich_on_Icc (by positivity)
        (⟨by linarith, by linarith [hx.1]⟩ : L - x ∈ Set.Icc (2 * L / 3) L) τ)
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hux_nn).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hux_nn)⟩
  · rcases le_or_gt x b with hxb | hbx
    · have hux : 0 < u x := hu_pos x hx
      exact ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
          hux_nn).trans ((le_div_iff₀ hux).mp (hmin ⟨hax, hxb⟩)),
        ((div_le_iff₀ hux).mp (hmax ⟨hax, hxb⟩)).trans
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hux_nn)⟩
    · obtain ⟨hlo, hhi⟩ := div_prod_sandwich hc₁ hC₁ hm0 hM0
        (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) τ)
        (h1 x ⟨max_lt (by linarith) (by linarith [min_le_left (δ₁ / 2) (L / 3)]), hx.2⟩)
        (rpow_sandwich_on_Icc (by positivity)
          (⟨by linarith, hx.2.le⟩ : x ∈ Set.Icc (2 * L / 3) L) ξ)
      rw [mul_comm ((L - x) ^ τ) (x ^ ξ)] at hlo hhi
      exact ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
          hux_nn).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hux_nn)⟩

/-- Every measure satisfying `HasEdgeConcentration L τ ξ ν` is supported almost everywhere on
`(0, L)`. -/
theorem ae_mem_Ioo_of_hasEdgeConcentration {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : HasEdgeConcentration L τ ξ ν) : ∀ᵐ x ∂ν, x ∈ Set.Ioo 0 L := by
  rcases hν with ⟨_, _, _, _, w, _, _, rfl, _, _⟩
  rw [ae_iff, show {x : ℝ | x ∉ Set.Ioo 0 L} = (Set.Ioo 0 L)ᶜ from rfl,
    withDensity_apply _ measurableSet_Ioo.compl, Measure.restrict_restrict measurableSet_Ioo.compl,
    Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

/-- Every measure satisfying `HasEdgeConcentration L τ ξ ν` is supported almost everywhere on
`[0, ∞)`. -/
theorem ae_nonneg_of_hasEdgeConcentration {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : HasEdgeConcentration L τ ξ ν) : ∀ᵐ x ∂ν, 0 ≤ x :=
  (ae_mem_Ioo_of_hasEdgeConcentration hν).mono fun _ hx ↦ hx.1.le

/-- For `HasEdgeConcentration L τ ξ ν`, `ν (Set.Ioi 0) = 1`. -/
theorem measure_Ioi_zero_of_hasEdgeConcentration {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : HasEdgeConcentration L τ ξ ν) : ν (Set.Ioi 0) = 1 := by
  have := hν.isProbabilityMeasure
  exact (prob_compl_eq_zero_iff measurableSet_Ioi).mp <|
    ae_iff.mp ((ae_mem_Ioo_of_hasEdgeConcentration hν).mono fun _ hx ↦ hx.1)

/-- Every measure satisfying `HasEdgeConcentration L τ ξ ν` has finite polynomial moments of all
orders. -/
theorem hasFiniteMoments_of_hasEdgeConcentration {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : HasEdgeConcentration L τ ξ ν) : MeasureTheory.HasFiniteMoments ν := by
  have := hν.isProbabilityMeasure
  exact MeasureTheory.hasFiniteMoments_of_ae_abs_le (R := L)
    ((ae_mem_Ioo_of_hasEdgeConcentration hν).mono fun _ hx ↦
      abs_le.mpr ⟨by linarith [hx.1, hx.2], hx.2.le⟩)

private lemma setIntegral_eq_of_density {L : ℝ} {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ioo 0 L)) (hw_pos : ∀ x ∈ Set.Ioo 0 L, 0 < w x)
    {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ x in s, f x ∂((volume.restrict (Set.Ioo 0 L)).withDensity fun x ↦ ENNReal.ofReal (w x)) =
      ∫ x in s ∩ Set.Ioo 0 L, w x * f x := by
  have hae : AEMeasurable (fun x ↦ ENNReal.ofReal (w x)) (volume.restrict (s ∩ Set.Ioo 0 L)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hw_cont.mono Set.inter_subset_right).aemeasurable (hs.inter measurableSet_Ioo))
  rw [restrict_withDensity hs, Measure.restrict_restrict hs,
    integral_withDensity_eq_integral_toReal_smul₀ hae
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (hs.inter measurableSet_Ioo) fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (hw_pos x hx.2).le, smul_eq_mul]

private lemma integrableOn_mul_of_density {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : HasEdgeConcentration L τ ξ ν) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ioo 0 L)) (hw_pos : ∀ x ∈ Set.Ioo 0 L, 0 < w x)
    (hν_eq : ν = (volume.restrict (Set.Ioo 0 L)).withDensity fun x ↦ ENNReal.ofReal (w x))
    {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x ↦ w x * f x) (s ∩ Set.Ioo 0 L) volume := by
  have := hν.isProbabilityMeasure
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 L) hf.continuousOn
  have hint_s : Integrable f (ν.restrict s) :=
    (Integrable.of_bound hf.aestronglyMeasurable M <|
      (ae_mem_Ioo_of_hasEdgeConcentration hν).mono fun x hx ↦ hM x ⟨hx.1.le, hx.2.le⟩).integrableOn
  rw [hν_eq, restrict_withDensity hs, Measure.restrict_restrict hs] at hint_s
  have hae : AEMeasurable (fun x ↦ Real.toNNReal (w x)) (volume.restrict (s ∩ Set.Ioo 0 L)) :=
    measurable_real_toNNReal.comp_aemeasurable
      ((hw_cont.mono Set.inter_subset_right).aemeasurable (hs.inter measurableSet_Ioo))
  refine ((integrable_withDensity_iff_integrable_coe_smul₀ hae).mp hint_s).congr ?_
  filter_upwards [ae_restrict_mem (hs.inter measurableSet_Ioo)] with x hx
  rw [Real.coe_toNNReal _ (hw_pos x hx.2).le, smul_eq_mul]

/-- Two-sided set-integral sandwich between any `ν` satisfying `HasEdgeConcentration L τ ξ ν` and
`betaSpectralDist L τ ξ` for measurable sets `s` and continuous `f` nonnegative on `s ∩ (0, L)`. -/
theorem exists_setIntegral_betaSpectralDist_sandwich {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : HasEdgeConcentration L τ ξ ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (s : Set ℝ), MeasurableSet s → ∀ f : ℝ → ℝ, Continuous f →
        (∀ x ∈ s ∩ Set.Ioo 0 L, 0 ≤ f x) →
        c * ∫ x in s, f x ∂(betaSpectralDist L τ ξ) ≤ ∫ x in s, f x ∂ν ∧
          ∫ x in s, f x ∂ν ≤ C * ∫ x in s, f x ∂(betaSpectralDist L τ ξ) := by
  have hL := hν.L_pos; have hτ := hν.τ_gt; have hξ := hν.ξ_gt
  obtain ⟨w, hw_cont, hw_pos, hν_eq, c₀, C₀, hc₀, hC₀, hsand⟩ :=
    exists_density_sandwich_of_hasEdgeConcentration hν
  let Z : ℝ := L ^ (ξ + τ + 1) * _root_.ProbabilityTheory.beta (ξ + 1) (τ + 1)
  have hZ : 0 < Z := mul_pos (Real.rpow_pos_of_pos hL _)
    (_root_.ProbabilityTheory.beta_pos (by linarith) (by linarith))
  let wB : ℝ → ℝ := fun x ↦ Z⁻¹ * (x ^ ξ * (L - x) ^ τ)
  have hwB_cont : ContinuousOn wB (Set.Ioo 0 L) := continuousOn_const.mul continuousOn_betaKernel
  have hwB_pos : ∀ x ∈ Set.Ioo 0 L, 0 < wB x := fun x hx ↦ mul_pos (inv_pos.mpr hZ)
    (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _))
  have hB_eq := betaSpectralDist_eq_restrict_withDensity (τ := τ) (ξ := ξ) hL
  refine ⟨c₀ * Z, C₀ * Z, mul_pos hc₀ hZ, mul_pos hC₀ hZ, fun s hs f hf hf_nn ↦ ?_⟩
  have hint_ν := integrableOn_mul_of_density hν hw_cont hw_pos hν_eq hs hf
  have hint_B := integrableOn_mul_of_density (betaSpectralDist_hasEdgeConcentration hL hτ hξ)
    hwB_cont hwB_pos hB_eq hs hf
  rw [show ∫ x in s, f x ∂ν = ∫ x in s ∩ Set.Ioo 0 L, w x * f x from
      hν_eq ▸ setIntegral_eq_of_density hw_cont hw_pos hs f,
    show ∫ x in s, f x ∂(betaSpectralDist L τ ξ) = ∫ x in s ∩ Set.Ioo 0 L, wB x * f x from
      hB_eq ▸ setIntegral_eq_of_density hwB_cont hwB_pos hs f,
    ← integral_const_mul, ← integral_const_mul]
  refine ⟨setIntegral_mono_on (hint_B.const_mul _) hint_ν (hs.inter measurableSet_Ioo) fun x hx ↦
      by rw [show c₀ * Z * (wB x * f x) = c₀ * (x ^ ξ * (L - x) ^ τ) * f x by
           dsimp [wB]; field_simp [hZ.ne']]
         exact mul_le_mul_of_nonneg_right (hsand x hx.2).1 (hf_nn x hx),
    setIntegral_mono_on hint_ν (hint_B.const_mul _) (hs.inter measurableSet_Ioo) fun x hx ↦
      by rw [show C₀ * Z * (wB x * f x) = C₀ * (x ^ ξ * (L - x) ^ τ) * f x by
           dsimp [wB]; field_simp [hZ.ne']]
         exact mul_le_mul_of_nonneg_right (hsand x hx.2).2 (hf_nn x hx)⟩

/-- Global integral sandwich between any `ν` satisfying `HasEdgeConcentration L τ ξ ν` and
`betaSpectralDist L τ ξ` for continuous functions nonnegative on `[0, L]`. -/
theorem exists_integral_betaSpectralDist_sandwich {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : HasEdgeConcentration L τ ξ ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ f : ℝ → ℝ, Continuous f → (∀ x ∈ Set.Icc 0 L, 0 ≤ f x) →
        c * ∫ x, f x ∂(betaSpectralDist L τ ξ) ≤ ∫ x, f x ∂ν ∧
          ∫ x, f x ∂ν ≤ C * ∫ x, f x ∂(betaSpectralDist L τ ξ) := by
  obtain ⟨c, C, hc, hC, hsand⟩ := exists_setIntegral_betaSpectralDist_sandwich hν
  exact ⟨c, C, hc, hC, fun f hf hf_nn ↦ by
    simpa only [Measure.restrict_univ] using
      hsand Set.univ MeasurableSet.univ f hf fun x hx ↦ hf_nn x ⟨hx.2.1.le, hx.2.2.le⟩⟩

/-- Asymptotic `=Θ[atTop]` equivalence between integrals against `ν` and integrals against
`betaSpectralDist L τ ξ` for continuous observables nonnegative on `[0, L]`. -/
theorem integral_isTheta_betaSpectralDist {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : HasEdgeConcentration L τ ξ ν) {g : ℕ → ℝ → ℝ} (hg_cont : ∀ t, Continuous (g t))
    (hg_nonneg : ∀ t, ∀ x ∈ Set.Icc 0 L, 0 ≤ g t x) :
    (fun t : ℕ ↦ ∫ x, g t x ∂ν) =Θ[Filter.atTop]
      (fun t : ℕ ↦ ∫ x, g t x ∂(betaSpectralDist L τ ξ)) := by
  obtain ⟨c, C, hc, _, hsand⟩ := exists_integral_betaSpectralDist_sandwich hν
  have hB_nn : ∀ t, 0 ≤ ∫ x, g t x ∂(betaSpectralDist L τ ξ) := fun t ↦
    integral_nonneg_of_ae ((ae_mem_Icc_betaSpectralDist hν.L_pos).mono (hg_nonneg t))
  have hν_nn : ∀ t, 0 ≤ ∫ x, g t x ∂ν := fun t ↦ integral_nonneg_of_ae <|
    (ae_mem_Ioo_of_hasEdgeConcentration hν).mono fun x hx ↦ hg_nonneg t x ⟨hx.1.le, hx.2.le⟩
  refine ⟨Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun t ↦ ?_),
    Asymptotics.IsBigO.of_bound c⁻¹ (Filter.Eventually.of_forall fun t ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (hν_nn t), Real.norm_of_nonneg (hB_nn t)]
    exact (hsand (g t) (hg_cont t) (hg_nonneg t)).2
  · rw [Real.norm_of_nonneg (hB_nn t), Real.norm_of_nonneg (hν_nn t)]
    exact (le_inv_mul_iff₀ hc).mpr (hsand (g t) (hg_cont t) (hg_nonneg t)).1

/-- Transfer of `=Θ[atTop]` rates from `betaSpectralDist L τ ξ` to any `ν` satisfying
`HasEdgeConcentration L τ ξ ν`. -/
theorem isTheta_of_betaSpectralDist {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : HasEdgeConcentration L τ ξ ν) {g : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
    (hg_cont : ∀ t, Continuous (g t)) (hg_nonneg : ∀ t, ∀ x ∈ Set.Icc 0 L, 0 ≤ g t x)
    (hr : (fun t : ℕ ↦ ∫ x, g t x ∂(betaSpectralDist L τ ξ)) =Θ[Filter.atTop] r) :
    (fun t : ℕ ↦ ∫ x, g t x ∂ν) =Θ[Filter.atTop] r :=
  (integral_isTheta_betaSpectralDist hν hg_cont hg_nonneg).trans hr

/-- Strict positivity of every weighted squared-polynomial moment `∫ Q(x)^2 x^k dν` (`Q ≠ 0`)
under `HasEdgeConcentration L τ ξ ν`. -/
theorem integral_sq_mul_pow_pos_of_hasEdgeConcentration {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : HasEdgeConcentration L τ ξ ν) {Q : ℝ[X]} (hQ : Q ≠ 0) (k : ℕ) :
    0 < ∫ x, Q.eval x ^ 2 * x ^ k ∂ν := by
  have hL := hν.L_pos
  obtain ⟨w, hw_cont, hw_pos, hν_eq, _, _, _, _, _⟩ :=
    exists_density_sandwich_of_hasEdgeConcentration hν
  have hex : ∃ x₀ ∈ Set.Ioo 0 L, Q.eval x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact Set.Ioo_infinite hL ((Q.roots.toFinset.finite_toSet).subset fun x hx ↦ by
      simp [Polynomial.mem_roots hQ, hall x hx])
  obtain ⟨x₀, hx₀, hQx₀⟩ := hex
  let f : ℝ → ℝ := fun x ↦ Q.eval x ^ 2 * x ^ k
  have hf_cont : Continuous f := (Q.continuous.pow 2).mul (continuous_pow k)
  have hfx₀ : 0 < f x₀ := mul_pos (sq_pos_of_ne_zero hQx₀) (pow_pos hx₀.1 k)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := x₀)) (f x₀ / 2) (by linarith)
  let r : ℝ := min (δ / 2) (min (x₀ / 2) ((L - x₀) / 2))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  have hsub : Set.Icc (x₀ - r) (x₀ + r) ⊆ Set.Ioo 0 L := fun x hx ↦
    ⟨by linarith [hx.1, min_le_right (δ / 2) (min (x₀ / 2) ((L - x₀) / 2)),
        min_le_left (x₀ / 2) ((L - x₀) / 2)],
     by linarith [hx.2, min_le_right (δ / 2) (min (x₀ / 2) ((L - x₀) / 2)),
        min_le_right (x₀ / 2) ((L - x₀) / 2)]⟩
  obtain ⟨xmin, hxmin, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨x₀, by linarith, by linarith⟩ (hw_cont.mono hsub)
  have hwmin : 0 < w xmin := hw_pos xmin (hsub hxmin)
  have hint := integrableOn_mul_of_density hν hw_cont hw_pos hν_eq MeasurableSet.univ hf_cont
  rw [Set.univ_inter] at hint
  have hu := setIntegral_eq_of_density hw_cont hw_pos MeasurableSet.univ f
  rw [Measure.restrict_univ, Set.univ_inter, ← hν_eq] at hu
  have h1 : ∫ _ in Set.Icc (x₀ - r) (x₀ + r), w xmin * (f x₀ / 2) ≤
      ∫ x in Set.Icc (x₀ - r) (x₀ + r), w x * f x :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Icc
      fun x hx ↦ by
        have hb := @hball x (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1, min_le_left (δ / 2) (min (x₀ / 2) ((L - x₀) / 2))],
            by linarith [hx.2, min_le_left (δ / 2) (min (x₀ / 2) ((L - x₀) / 2))]⟩)
        rw [Real.dist_eq, abs_lt] at hb
        exact mul_le_mul (hmin hx) (by linarith) (by positivity) (hw_pos x (hsub hx)).le
  have h2 : ∫ x in Set.Icc (x₀ - r) (x₀ + r), w x * f x ≤ ∫ x in Set.Ioo 0 L, w x * f x :=
    setIntegral_mono_set hint ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      mul_nonneg (hw_pos x hx).le (mul_nonneg (sq_nonneg _) (pow_nonneg hx.1.le k)))
      hsub.eventuallySubset
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul, show x₀ + r - (x₀ - r) = 2 * r by ring] at h1
  rw [hu]
  linarith [mul_pos (by positivity : 0 < 2 * r) (mul_pos hwmin (by linarith : 0 < f x₀ / 2))]

/-! ### 4. Slow-Logarithmic Oscillatory Density -/

private def oscillatoryRaw (A η x : ℝ) : ℝ := 1 + A * (1 + Real.sin (η * Real.log x))

private lemma oscillatoryRaw_bounds {A : ℝ} (hA : 0 ≤ A) (η x : ℝ) :
    1 ≤ oscillatoryRaw A η x ∧ oscillatoryRaw A η x ≤ 1 + 2 * A :=
  ⟨by dsimp [oscillatoryRaw]; nlinarith [Real.neg_one_le_sin (η * Real.log x)],
   by dsimp [oscillatoryRaw]; nlinarith [Real.sin_le_one (η * Real.log x)]⟩

private lemma measurable_oscillatoryRaw (A η : ℝ) : Measurable (oscillatoryRaw A η) :=
  measurable_const.add <| measurable_const.mul <| measurable_const.add <|
    Real.continuous_sin.measurable.comp (measurable_const.mul Real.measurable_log)

private lemma continuousOn_oscillatoryRaw (A η : ℝ) :
    ContinuousOn (oscillatoryRaw A η) (Set.Ioo 0 1) :=
  continuousOn_const.add <| continuousOn_const.mul <| continuousOn_const.add <|
    Real.continuous_sin.comp_continuousOn <|
      continuousOn_const.mul (Real.continuousOn_log.mono fun _ hx ↦ hx.1.ne')

private lemma integrableOn_oscillatoryRaw {A : ℝ} (hA : 0 ≤ A) (η : ℝ) :
    IntegrableOn (oscillatoryRaw A η) (Set.Ioo (0 : ℝ) 1) volume := by
  refine Measure.integrableOn_of_bounded (by simp)
    (measurable_oscillatoryRaw A η).aestronglyMeasurable (M := 1 + 2 * A)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  obtain ⟨h1, h2⟩ := oscillatoryRaw_bounds hA η x
  rw [Real.norm_of_nonneg (by linarith)]; exact h2

/-- Normalization constant `Z(A, η) = ∫_{0}^{1} (1 + A (1 + sin (η log x))) dx` for the
slow-logarithmic oscillatory density on `(0, 1)`. -/
def oscillatoryNormConst (A η : ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, (1 + A * (1 + Real.sin (η * Real.log x)))

theorem oscillatoryNormConst_def (A η : ℝ) :
    oscillatoryNormConst A η =
      ∫ x in Set.Ioo (0 : ℝ) 1, (1 + A * (1 + Real.sin (η * Real.log x))) := by rfl

private lemma oscillatoryNormConst_bounds {A : ℝ} (hA : 0 ≤ A) (η : ℝ) :
    1 ≤ oscillatoryNormConst A η ∧ oscillatoryNormConst A η ≤ 1 + 2 * A := by
  have hint := integrableOn_oscillatoryRaw hA η
  have hvol : ∀ c : ℝ, ∫ _ in Set.Ioo (0 : ℝ) 1, c = c := fun c ↦ by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul]
  change 1 ≤ ∫ x in Set.Ioo (0 : ℝ) 1, oscillatoryRaw A η x ∧
    (∫ x in Set.Ioo (0 : ℝ) 1, oscillatoryRaw A η x) ≤ 1 + 2 * A
  exact ⟨(hvol 1).symm.trans_le <| setIntegral_mono_on (integrableOn_const (by simp)) hint
      measurableSet_Ioo fun x _ ↦ (oscillatoryRaw_bounds hA η x).1,
    (setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioo fun x _ ↦
      (oscillatoryRaw_bounds hA η x).2).trans_eq (hvol (1 + 2 * A))⟩

/-- Normalized probability measure on `(0, 1)` with slow-logarithmic oscillatory density
`Z(A, η)⁻¹ * (1 + A * (1 + sin (η * log x)))`. -/
def oscillatoryEdgeDist (A η : ℝ) : Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun x ↦
    ENNReal.ofReal ((oscillatoryNormConst A η)⁻¹ * (1 + A * (1 + Real.sin (η * Real.log x))))

theorem oscillatoryEdgeDist_def (A η : ℝ) :
    oscillatoryEdgeDist A η =
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun x ↦
        ENNReal.ofReal
          ((oscillatoryNormConst A η)⁻¹ * (1 + A * (1 + Real.sin (η * Real.log x)))) := by rfl

/-- For `0 < A` and `0 < η`, `oscillatoryEdgeDist A η` satisfies `HasEdgeConcentration 1 0 0`. -/
theorem oscillatoryEdgeDist_hasEdgeConcentration {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    HasEdgeConcentration 1 0 0 (oscillatoryEdgeDist A η) := by
  have hZ : 0 < oscillatoryNormConst A η := by linarith [(oscillatoryNormConst_bounds hA.le η).1]
  let w : ℝ → ℝ := fun x ↦ (oscillatoryNormConst A η)⁻¹ * oscillatoryRaw A η x
  have hw_bounds : ∀ x : ℝ, (oscillatoryNormConst A η)⁻¹ ≤ w x ∧
      w x ≤ (oscillatoryNormConst A η)⁻¹ * (1 + 2 * A) := fun x ↦
    ⟨(mul_one _).symm.trans_le <|
        mul_le_mul_of_nonneg_left (oscillatoryRaw_bounds hA.le η x).1 (inv_pos.mpr hZ).le,
     mul_le_mul_of_nonneg_left (oscillatoryRaw_bounds hA.le η x).2 (inv_pos.mpr hZ).le⟩
  have hprob : IsProbabilityMeasure (oscillatoryEdgeDist A η) := by
    refine ⟨?_⟩
    rw [oscillatoryEdgeDist_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (w x) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_oscillatoryRaw hA.le η).const_mul _)
      (Filter.Eventually.of_forall fun x ↦ ((inv_pos.mpr hZ).trans_le (hw_bounds x).1).le)]
    change ENNReal.ofReal (∫ x in Set.Ioo (0 : ℝ) 1,
      (oscillatoryNormConst A η)⁻¹ * oscillatoryRaw A η x) = 1
    rw [integral_const_mul]
    change ENNReal.ofReal ((oscillatoryNormConst A η)⁻¹ * oscillatoryNormConst A η) = 1
    rw [inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]
  exact ⟨zero_lt_one, by norm_num, by norm_num, hprob, w,
    continuousOn_const.mul (continuousOn_oscillatoryRaw A η),
    fun x _ ↦ (inv_pos.mpr hZ).trans_le (hw_bounds x).1, rfl,
    ⟨min 1 η, lt_min zero_lt_one hη, _, inv_pos.mpr hZ,
      (oscillatoryNormConst A η)⁻¹ * (1 + 2 * A), mul_pos (inv_pos.mpr hZ) (by positivity),
      fun x _ ↦ by simpa only [Real.rpow_zero, mul_one] using hw_bounds x⟩,
    ⟨min 1 η, lt_min zero_lt_one hη, _, inv_pos.mpr hZ,
      (oscillatoryNormConst A η)⁻¹ * (1 + 2 * A), mul_pos (inv_pos.mpr hZ) (by positivity),
      fun x _ ↦ by simpa only [Real.rpow_zero, mul_one] using hw_bounds x⟩⟩

private lemma intervalIntegrable_oscillatoryRaw_mul {A : ℝ} (hA : 0 ≤ A) (η : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) (u v : ℝ) :
    IntervalIntegrable (fun x ↦ oscillatoryRaw A η x * f x) volume u v := by
  rw [intervalIntegrable_iff]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.uIcc u v) hf.continuousOn
  refine Measure.integrableOn_of_bounded (by simp [Set.uIoc])
    ((measurable_oscillatoryRaw A η).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (M := (1 + 2 * A) * max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  obtain ⟨h1, h2⟩ := oscillatoryRaw_bounds hA η x
  rw [norm_mul, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul h2 ((hM x (Set.uIoc_subset_uIcc hx)).trans (le_max_left M 0))
    (norm_nonneg _) (by positivity)

private lemma oscillatory_phase_bound {η γ u₀ δ α : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hδ : 0 < δ)
    (hΔ : η * Real.log (δ⁻¹) ≤ u₀ / 2) (ht1 : 1 ≤ ⌊Real.exp α⌋₊)
    (hstep : η * γ / (⌊Real.exp α⌋₊ : ℝ) ≤ u₀ / 2) {x : ℝ}
    (hx : x ∈ Set.Icc (δ * (⌊Real.exp α⌋₊ : ℝ) ^ (-γ)) (δ⁻¹ * (⌊Real.exp α⌋₊ : ℝ) ^ (-γ))) :
    |η * Real.log x - (-η * γ * α)| ≤ u₀ := by
  set t : ℕ := ⌊Real.exp α⌋₊
  have hrate : 0 < η * γ := mul_pos hη hγ
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < Real.exp α := Real.exp_pos α
  have hlog_le : Real.log (t : ℝ) ≤ α :=
    (Real.log_exp α).symm ▸ Real.log_le_log ht_pos (Nat.floor_le hexp_pos.le)
  have hα_sub : α - Real.log (t : ℝ) ≤ 1 / (t : ℝ) := by
    rw [show α - Real.log (t : ℝ) = Real.log (Real.exp α / (t : ℝ)) by
      rw [Real.log_div hexp_pos.ne' ht_pos.ne', Real.log_exp]]
    exact (Real.log_le_sub_one_of_pos (div_pos hexp_pos ht_pos)).trans <|
      (sub_le_sub_right (div_le_div_of_nonneg_right (Nat.lt_floor_add_one (Real.exp α)).le
        ht_pos.le) 1).trans_eq (by field_simp [ht_pos.ne']; ring)
  have hrpow_pos : 0 < (t : ℝ) ^ (-γ) := Real.rpow_pos_of_pos ht_pos _
  have hlog_lo := Real.log_le_log (mul_pos hδ hrpow_pos) hx.1
  have hlog_hi := Real.log_le_log ((mul_pos hδ hrpow_pos).trans_le hx.1) hx.2
  rw [Real.log_mul hδ.ne' hrpow_pos.ne', Real.log_rpow ht_pos,
    show Real.log δ = -Real.log (δ⁻¹) by rw [Real.log_inv, neg_neg]] at hlog_lo
  rw [Real.log_mul (inv_ne_zero hδ.ne') hrpow_pos.ne', Real.log_rpow ht_pos] at hlog_hi
  have h1 : |η * Real.log x - (-η * γ * Real.log (t : ℝ))| ≤ u₀ / 2 :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h2 : |(-η * γ * Real.log (t : ℝ)) - (-η * γ * α)| ≤ u₀ / 2 := by
    rw [show (-η * γ * Real.log (t : ℝ)) - (-η * γ * α) = η * γ * (α - Real.log (t : ℝ)) by ring,
      abs_of_nonneg (mul_nonneg hrate.le (sub_nonneg.mpr hlog_le))]
    exact (mul_le_mul_of_nonneg_left hα_sub hrate.le).trans (by simpa [div_eq_mul_inv] using hstep)
  exact (by ring_nf : |η * Real.log x - (-η * γ * α)| =
      |(η * Real.log x - (-η * γ * Real.log (t : ℝ))) +
        ((-η * γ * Real.log (t : ℝ)) - (-η * γ * α))|).trans_le
    ((abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (add_halves u₀)))

private lemma intervalIntegral_three_split {h : ℝ → ℝ}
    (hh : ∀ u v, IntervalIntegrable h volume u v) (a b : ℝ) :
    ∫ x in (0 : ℝ)..1, h x =
      (∫ x in (0 : ℝ)..a, h x) + (∫ x in a..b, h x) + (∫ x in b..1, h x) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hh 0 a) (hh a 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hh a b) (hh b 1), add_assoc]

private lemma oscillatory_trough_step {f : ℝ → ℝ} (hf : Continuous f)
    (hf_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) {rval c₀ C₀ η φ a b : ℝ}
    (hr : 0 < rval) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hc₀_le : c₀ * rval ≤ ∫ x in (0 : ℝ)..1, f x) (hC₀_ge : (∫ x in (0 : ℝ)..1, f x) ≤ C₀ * rval)
    (h0a : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (htail : (∫ x in (0 : ℝ)..a, f x) + (∫ x in b..1, f x) ≤ (c₀ ^ 2 / (32 * C₀)) * rval)
    (hsin : Real.sin φ = -1)
    (hph : ∀ x ∈ Set.Icc a b, |η * Real.log x - φ| ≤ 1 / (4 * (4 * C₀ / c₀))) :
    (∫ x in (0 : ℝ)..1, oscillatoryRaw (4 * C₀ / c₀) η x * f x) / rval ≤ 2 * C₀ := by
  set A : ℝ := 4 * C₀ / c₀; have hA : 0 < A := by positivity
  have hc₀_le_C₀ : c₀ ≤ C₀ := le_of_mul_le_mul_right (hc₀_le.trans hC₀_ge) hr
  have hg_int : ∀ u v, IntervalIntegrable f volume u v := fun u v ↦ hf.intervalIntegrable u v
  have hw_int : ∀ u v, IntervalIntegrable (fun x ↦ oscillatoryRaw A η x * f x) volume u v :=
    fun u v ↦ intervalIntegrable_oscillatoryRaw_mul hA.le η hf u v
  have hw_le_const : ∀ u v K, u ≤ v → 0 ≤ u → v ≤ 1 →
      (∀ x ∈ Set.Icc u v, oscillatoryRaw A η x ≤ K) →
      ∫ x in u..v, oscillatoryRaw A η x * f x ≤ K * ∫ x in u..v, f x :=
    fun u v K huv hu0 hv1 hK ↦ (intervalIntegral.integral_const_mul K _).symm ▸
      intervalIntegral.integral_mono_on huv (hw_int u v) ((hg_int u v).const_mul K) fun x hx ↦
        mul_le_mul_of_nonneg_right (hK x hx) (hf_nn x ⟨hu0.trans hx.1, hx.2.trans hv1⟩)
  have hmid_le := hw_le_const a b (5 / 4) hab h0a hb1 fun x hx ↦ by
    have hlip := Real.abs_sin_sub_sin_le (η * Real.log x) φ; rw [hsin, sub_neg_eq_add] at hlip
    have hmul : A * (1 + Real.sin (η * Real.log x)) ≤ A * (1 / (4 * A)) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hlip).2, hph x hx]) hA.le
    dsimp [oscillatoryRaw]; linarith [show A * (1 / (4 * A)) = 1 / 4 by field_simp [hA.ne']]
  have ht1 := hw_le_const 0 a (1 + 2 * A) h0a le_rfl (hab.trans hb1)
    fun x _ ↦ (oscillatoryRaw_bounds hA.le η x).2
  have ht2 := hw_le_const b 1 (1 + 2 * A) hb1 (h0a.trans hab) le_rfl
    fun x _ ↦ (oscillatoryRaw_bounds hA.le η x).2
  have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..a, f x := intervalIntegral.integral_nonneg h0a fun x hx ↦
    hf_nn x ⟨hx.1, hx.2.trans (hab.trans hb1)⟩
  have hnn2 : 0 ≤ ∫ x in b..1, f x := intervalIntegral.integral_nonneg hb1 fun x hx ↦
    hf_nn x ⟨(h0a.trans hab).trans hx.1, hx.2⟩
  have h12A : (1 + 2 * A) * (c₀ ^ 2 / (32 * C₀)) ≤ (3 / 4 : ℝ) * C₀ := by
    have h1A : 1 ≤ A := (le_div_iff₀ hc₀).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right (by linarith : 1 + 2 * A ≤ 3 * A) (by positivity)).trans <|
      (by dsimp [A]; field_simp [hc₀.ne', hC₀.ne']; ring :
        (3 * A) * (c₀ ^ 2 / (32 * C₀)) = (3 / 8 : ℝ) * c₀).trans_le (by linarith)
  have herr : (1 + 2 * A) * ((∫ x in (0 : ℝ)..a, f x) + (∫ x in b..1, f x)) ≤
      (3 / 4 : ℝ) * C₀ * rval :=
    (mul_le_mul_of_nonneg_left htail (by positivity)).trans <|
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h12A hr.le)
  rw [div_le_iff₀ hr, intervalIntegral_three_split hw_int a b]
  linarith [intervalIntegral_three_split hg_int a b]

private lemma oscillatory_peak_step {f : ℝ → ℝ} (hf : Continuous f)
    (hf_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) {rval c₀ C₀ η φ a b : ℝ}
    (hr : 0 < rval) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hc₀_le : c₀ * rval ≤ ∫ x in (0 : ℝ)..1, f x) (hC₀_ge : (∫ x in (0 : ℝ)..1, f x) ≤ C₀ * rval)
    (h0a : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (htail : (∫ x in (0 : ℝ)..a, f x) + (∫ x in b..1, f x) ≤ (c₀ ^ 2 / (32 * C₀)) * rval)
    (hsin : Real.sin φ = 1) (hph : ∀ x ∈ Set.Icc a b, |η * Real.log x - φ| ≤ 1 / 4) :
    3 * C₀ ≤ (∫ x in (0 : ℝ)..1, oscillatoryRaw (4 * C₀ / c₀) η x * f x) / rval := by
  set A : ℝ := 4 * C₀ / c₀; have hA : 0 < A := by positivity
  have hc₀_le_C₀ : c₀ ≤ C₀ := le_of_mul_le_mul_right (hc₀_le.trans hC₀_ge) hr
  have hg_int : ∀ u v, IntervalIntegrable f volume u v := fun u v ↦ hf.intervalIntegrable u v
  have hw_int : ∀ u v, IntervalIntegrable (fun x ↦ oscillatoryRaw A η x * f x) volume u v :=
    fun u v ↦ intervalIntegrable_oscillatoryRaw_mul hA.le η hf u v
  have hmid_ge : ((7 / 4 : ℝ) * A) * (∫ x in a..b, f x) ≤
      ∫ x in a..b, oscillatoryRaw A η x * f x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ((hg_int a b).const_mul _) (hw_int a b)
      fun x hx ↦ ?_
    have hlip := Real.abs_sin_sub_sin_le (η * Real.log x) φ; rw [hsin] at hlip
    exact mul_le_mul_of_nonneg_right
      (by dsimp [oscillatoryRaw]; nlinarith [(abs_le.mp hlip).1, hph x hx])
      (hf_nn x ⟨h0a.trans hx.1, hx.2.trans hb1⟩)
  have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..a, oscillatoryRaw A η x * f x :=
    intervalIntegral.integral_nonneg h0a fun x hx ↦ mul_nonneg
      (by linarith [(oscillatoryRaw_bounds hA.le η x).1])
      (hf_nn x ⟨hx.1, hx.2.trans (hab.trans hb1)⟩)
  have hnn2 : 0 ≤ ∫ x in b..1, oscillatoryRaw A η x * f x :=
    intervalIntegral.integral_nonneg hb1 fun x hx ↦ mul_nonneg
      (by linarith [(oscillatoryRaw_bounds hA.le η x).1])
      (hf_nn x ⟨(h0a.trans hab).trans hx.1, hx.2⟩)
  have herr_le : (c₀ ^ 2 / (32 * C₀)) * rval ≤ (c₀ / 32) * rval := mul_le_mul_of_nonneg_right
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)) hr.le
  have hmid_mass : (31 / 32 : ℝ) * c₀ * rval ≤ ∫ x in a..b, f x := by
    linarith [intervalIntegral_three_split hg_int a b]
  have hprod : 3 * C₀ * rval ≤ ((7 / 4 : ℝ) * A) * (∫ x in a..b, f x) :=
    (by nlinarith [mul_pos hC₀ hr] : 3 * C₀ * rval ≤ (217 / 32 : ℝ) * C₀ * rval).trans <|
      (by dsimp [A]; field_simp [hc₀.ne']; ring :
        (217 / 32 : ℝ) * C₀ * rval = ((7 / 4 : ℝ) * A) * ((31 / 32 : ℝ) * c₀ * rval)).trans_le
        (mul_le_mul_of_nonneg_left hmid_mass (by positivity))
  rw [le_div_iff₀ hr, intervalIntegral_three_split hw_int a b]; linarith

/-- Oscillatory non-convergence criterion under explicit tail error: if nonnegative continuous
observables `g t` on `[0, 1]` satisfy `c₀ * r t ≤ ∫_0^1 g t ≤ C₀ * r t` and concentrate around
`t ^ (-γ)` (`γ > 0`) up to error `(c₀ ^ 2 / (32 * C₀)) * r t`, then there exists `ν` satisfying
`HasEdgeConcentration 1 0 0 ν` for which `(∫ x, g t x ∂ν) / r t` has no real limit as `t → ∞`. -/
theorem exists_oscillatoryEdgeDist_not_tendsto_of_bound {g : ℕ → ℝ → ℝ}
    (hg_cont : ∀ t, Continuous (g t)) (hg_nonneg : ∀ t, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t x)
    {r : ℕ → ℝ} (hr_pos : ∀ᶠ t : ℕ in Filter.atTop, 0 < r t)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (h_sand : ∀ᶠ t : ℕ in Filter.atTop,
      c₀ * r t ≤ (∫ x in (0 : ℝ)..1, g t x) ∧ (∫ x in (0 : ℝ)..1, g t x) ≤ C₀ * r t)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (h_tail : ∀ᶠ t : ℕ in Filter.atTop,
      (∫ x in (0 : ℝ)..(δ * (t : ℝ) ^ (-γ)), g t x) +
        (∫ x in (min 1 (δ⁻¹ * (t : ℝ) ^ (-γ)))..1, g t x) ≤ (c₀ ^ 2 / (32 * C₀)) * r t) :
    ∃ ν : Measure ℝ, HasEdgeConcentration 1 0 0 ν ∧
      ¬ ∃ L_lim : ℝ, Filter.Tendsto (fun t : ℕ ↦ (∫ x, g t x ∂ν) / r t) Filter.atTop
        (nhds L_lim) := by
  let A : ℝ := 4 * C₀ / c₀; have hA : 0 < A := by positivity
  let u₀ : ℝ := min (1 / (4 * A)) (1 / 4); have hu₀ : 0 < u₀ := lt_min (by positivity) (by norm_num)
  have hlogδ : 0 < Real.log (δ⁻¹) := Real.log_pos ((one_lt_inv₀ hδ.1).mpr hδ.2)
  let η : ℝ := u₀ / (2 * (Real.log (δ⁻¹) + 1)); have hη : 0 < η := div_pos hu₀ (by positivity)
  have hΔ : η * Real.log (δ⁻¹) ≤ u₀ / 2 := by
    dsimp [η]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  refine ⟨oscillatoryEdgeDist A η, oscillatoryEdgeDist_hasEdgeConcentration hA hη, ?_⟩
  rintro ⟨L_lim, hlim⟩
  let Z : ℝ := oscillatoryNormConst A η
  have hZ : 0 < Z := by linarith [(oscillatoryNormConst_bounds hA.le η).1]
  let J : ℕ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, oscillatoryRaw A η x * g t x
  have hJ_eq : ∀ t, Z * ((∫ x, g t x ∂oscillatoryEdgeDist A η) / r t) = J t / r t := fun t ↦ by
    let w : ℝ → ℝ := fun x ↦ Z⁻¹ * oscillatoryRaw A η x
    have hint := setIntegral_eq_of_density (w := w)
      (continuousOn_const.mul (continuousOn_oscillatoryRaw A η))
      (fun x _ ↦ mul_pos (inv_pos.mpr hZ) (by linarith [(oscillatoryRaw_bounds hA.le η x).1]))
      MeasurableSet.univ (g t)
    rw [Measure.restrict_univ, Set.univ_inter] at hint
    change Z * ((∫ x, g t x ∂((volume.restrict (Set.Ioo 0 1)).withDensity
      fun x ↦ ENNReal.ofReal (w x))) / r t) = J t / r t
    rw [hint, show (fun x : ℝ ↦ w x * g t x) = fun x ↦ Z⁻¹ * (oscillatoryRaw A η x * g t x) by
        ext x; dsimp [w]; ring,
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    change Z * ((Z⁻¹ * J t) / r t) = J t / r t
    rw [← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
  have hJ_lim : Filter.Tendsto (fun t : ℕ ↦ J t / r t) Filter.atTop (nhds (Z * L_lim)) := by
    simpa only [hJ_eq] using hlim.const_mul Z
  have hev_close : ∀ᶠ t : ℕ in Filter.atTop, |J t / r t - Z * L_lim| < C₀ / 2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hJ_lim (C₀ / 2) (by positivity)
  have hev_pow : ∀ᶠ t : ℕ in Filter.atTop, (t : ℝ) ^ (-γ) < δ :=
    ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hδ.1)
  have hev_step : ∀ᶠ t : ℕ in Filter.atTop, η * γ / (t : ℝ) ≤ u₀ / 2 :=
    ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < u₀ / 2))).mono fun _ ht ↦ ht.le
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp <| hev_close.and <| hr_pos.and <| h_sand.and <|
    h_tail.and <| hev_pow.and <| hev_step.and (Filter.eventually_ge_atTop 1)
  obtain ⟨k, hk⟩ := exists_nat_gt (((N₀ : ℝ) + 1) * (η * γ) / (2 * Real.pi))
  have hrate : 0 < η * γ := mul_pos hη hγ
  have hk_bound : (N₀ : ℝ) + 1 ≤ (2 * Real.pi * (k : ℝ)) / (η * γ) :=
    (le_div_iff₀ hrate).mpr (by linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk])
  let α₁ : ℝ := (2 * Real.pi * (k : ℝ) + Real.pi / 2) / (η * γ)
  let α₂ : ℝ := (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2) / (η * γ)
  have hα₁_ge : (N₀ : ℝ) + 1 ≤ α₁ := by
    dsimp [α₁]; rw [add_div]; linarith [show (0 : ℝ) ≤ Real.pi / 2 / (η * γ) by positivity]
  have hα₂_ge : (N₀ : ℝ) + 1 ≤ α₂ := by
    dsimp [α₂]; rw [add_div]; linarith [show (0 : ℝ) ≤ 3 * Real.pi / 2 / (η * γ) by positivity]
  let t₁ : ℕ := ⌊Real.exp α₁⌋₊; let t₂ : ℕ := ⌊Real.exp α₂⌋₊
  obtain ⟨hcl₁, hr₁, ⟨hc₀₁, hC₀₁⟩, htail₁, hpow₁, hstep₁, ht1₁⟩ :=
    hN₀ t₁ (Nat.le_floor (by linarith [Real.add_one_le_exp α₁]))
  obtain ⟨hcl₂, hr₂, ⟨hc₀₂, hC₀₂⟩, htail₂, hpow₂, hstep₂, ht1₂⟩ :=
    hN₀ t₂ (Nat.le_floor (by linarith [Real.add_one_le_exp α₂]))
  have hsin₁ : Real.sin (-η * γ * α₁) = -1 := by
    rw [show -η * γ * α₁ = -(Real.pi / 2 + (k : ℕ) * (2 * Real.pi)) by
      dsimp [α₁]; field_simp [hrate.ne']; ring,
      Real.sin_neg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin₂ : Real.sin (-η * γ * α₂) = 1 := by
    rw [show -η * γ * α₂ = -(-Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) by
      dsimp [α₂]; push_cast; field_simp [hrate.ne']; ring,
      Real.sin_neg, Real.sin_add_nat_mul_two_pi, neg_div, Real.sin_neg, Real.sin_pi_div_two,
      neg_neg]
  have hb₁ : δ⁻¹ * (t₁ : ℝ) ^ (-γ) < 1 := (inv_mul_lt_iff₀ hδ.1).mpr (by simpa using hpow₁)
  have hb₂ : δ⁻¹ * (t₂ : ℝ) ^ (-γ) < 1 := (inv_mul_lt_iff₀ hδ.1).mpr (by simpa using hpow₂)
  rw [min_eq_right hb₁.le] at htail₁; rw [min_eq_right hb₂.le] at htail₂
  have hδ_le_inv : δ ≤ δ⁻¹ := hδ.2.le.trans ((one_lt_inv₀ hδ.1).mpr hδ.2).le
  have htrough : J t₁ / r t₁ ≤ 2 * C₀ :=
    oscillatory_trough_step (hg_cont t₁) (hg_nonneg t₁) hr₁ hc₀ hC₀ hc₀₁ hC₀₁
      (mul_nonneg hδ.1.le (Real.rpow_nonneg (Nat.cast_nonneg t₁) _))
      (mul_le_mul_of_nonneg_right hδ_le_inv (Real.rpow_nonneg (Nat.cast_nonneg t₁) _))
      hb₁.le htail₁ hsin₁ fun x hx ↦
        (oscillatory_phase_bound hη hγ hδ.1 hΔ ht1₁ hstep₁ hx).trans (min_le_left _ _)
  have hpeak : 3 * C₀ ≤ J t₂ / r t₂ :=
    oscillatory_peak_step (hg_cont t₂) (hg_nonneg t₂) hr₂ hc₀ hC₀ hc₀₂ hC₀₂
      (mul_nonneg hδ.1.le (Real.rpow_nonneg (Nat.cast_nonneg t₂) _))
      (mul_le_mul_of_nonneg_right hδ_le_inv (Real.rpow_nonneg (Nat.cast_nonneg t₂) _))
      hb₂.le htail₂ hsin₂ fun x hx ↦
        (oscillatory_phase_bound hη hγ hδ.1 hΔ ht1₂ hstep₂ hx).trans (min_le_right _ _)
  linarith [abs_lt.mp hcl₁, abs_lt.mp hcl₂]

/-- Oscillatory non-convergence criterion under `∀ ε > 0, ∃ δ ∈ (0, 1)` scale concentration around
`t ^ (-γ)` (`γ > 0`) on `(0, 1)`. -/
theorem exists_oscillatoryEdgeDist_not_tendsto {g : ℕ → ℝ → ℝ}
    (hg_cont : ∀ t, Continuous (g t)) (hg_nonneg : ∀ t, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t x)
    {r : ℕ → ℝ} (hr_pos : ∀ᶠ t : ℕ in Filter.atTop, 0 < r t)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (h_sand : ∀ᶠ t : ℕ in Filter.atTop,
      c₀ * r t ≤ (∫ x in (0 : ℝ)..1, g t x) ∧ (∫ x in (0 : ℝ)..1, g t x) ≤ C₀ * r t)
    {γ : ℝ} (hγ : 0 < γ)
    (h_conc : ∀ ε > 0, ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ t : ℕ in Filter.atTop,
      (∫ x in (0 : ℝ)..(δ * (t : ℝ) ^ (-γ)), g t x) +
        (∫ x in (min 1 (δ⁻¹ * (t : ℝ) ^ (-γ)))..1, g t x) ≤ ε * r t) :
    ∃ ν : Measure ℝ, HasEdgeConcentration 1 0 0 ν ∧
      ¬ ∃ L_lim : ℝ, Filter.Tendsto (fun t : ℕ ↦ (∫ x, g t x ∂ν) / r t) Filter.atTop
        (nhds L_lim) := by
  obtain ⟨δ, hδ, h_tail⟩ := h_conc (c₀ ^ 2 / (32 * C₀)) (by positivity)
  exact exists_oscillatoryEdgeDist_not_tendsto_of_bound hg_cont hg_nonneg hr_pos hc₀ hC₀ h_sand
    hγ hδ h_tail

/-! ### 5. Random SPD Matrix Realization and Trace-Moment Integrability -/

/-- Whenever `expectedSpectralDist hd H hH` has finite polynomial moments, every matrix trace power
`ω ↦ (H ω ^ m).trace` is integrable. -/
theorem integrable_trace_pow_of_hasFiniteMoments {Ω : Type*} [MeasureSpace Ω] {d : ℕ}
    (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef)
    (hH_meas : AEMeasurable H ℙ)
    (hmom : MeasureTheory.HasFiniteMoments (expectedSpectralDist hd H hH)) (m : ℕ) :
    Integrable (fun ω ↦ (H ω ^ m).trace) ℙ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hae_emp : AEMeasurable (empiricalSpectralDist hd H hH) ℙ :=
    (measurable_subtype_coe.comp Matrix.measurable_spectralMeasure).comp_aemeasurable
      (hH_meas.subtype_mk :
        AEMeasurable (Set.codRestrict H {A | A.IsHermitian} fun ω ↦ (hH ω).isHermitian) ℙ)
  have hfin := (MeasureTheory.hasFiniteMoments_iff.mp hmom m).hasFiniteIntegral
  rw [HasFiniteIntegral, expectedSpectralDist_def,
    Measure.lintegral_bind hae_emp (continuous_pow m).measurable.eNorm.aemeasurable] at hfin
  have hω : ∀ ω, ∫⁻ lam, ‖lam ^ m‖ₑ ∂(empiricalSpectralDist hd H hH ω) =
      ‖(d : ℝ)⁻¹ * (H ω ^ m).trace‖ₑ := fun ω ↦ by
    rw [empiricalSpectralDist_def, Matrix.lintegral_spectralMeasure, Fintype.card_fin]
    have heig : ∀ i : Fin d, 0 ≤ (hH ω).isHermitian.eigenvalues i ^ m := fun i ↦
      pow_nonneg ((hH ω).eigenvalues_pos i).le m
    have htr_eq : ∑ i : Fin d, (hH ω).isHermitian.eigenvalues i ^ m = (H ω ^ m).trace := by
      simpa using ((hH ω).isHermitian.trace_pow_eq_sum_eigenvalues_pow m).symm
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (heig _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ heig i, htr_eq, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hd), ← ENNReal.ofReal_mul (by positivity),
      abs_of_nonneg (mul_nonneg (by positivity) (htr_eq ▸ Finset.sum_nonneg fun i _ ↦ heig i))]
  simp_rw [hω] at hfin
  have htr_cont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ (A ^ m).trace) := by
    change Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ ∑ i : Fin d, (A ^ m) i i); fun_prop
  simpa [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hd.ne' : (d : ℝ) ≠ 0)] using
    Integrable.const_mul
      ⟨((htr_cont.const_mul (d : ℝ)⁻¹).measurable.comp_aemeasurable hH_meas).aestronglyMeasurable,
        hfin⟩ (d : ℝ)

private lemma posDef_smul_one {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [show c • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun _ ↦ c) by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply], Matrix.posDef_diagonal_iff]
  exact fun _ ↦ hc

private lemma spectralMeasure_smul_one {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    (have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
     ((c • (1 : Matrix (Fin d) (Fin d) ℝ)).spectralMeasure (posDef_smul_one hc).isHermitian :
       Measure ℝ)) = Measure.dirac c := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let hA := (posDef_smul_one (d := d) hc).isHermitian
  have heig : ∀ i : Fin d, hA.eigenvalues i = c := fun i ↦ by
    have hv := hA.mulVec_eigenvectorBasis i; simp only [Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    exact (smul_left_injective ℝ
      (fun hz ↦ by simp [WithLp.ofLp_injective 2 hz] at hnorm) hv).symm
  ext s hs; rw [Matrix.spectralMeasure_apply _ hA hs, Measure.dirac_apply' c hs]; simp_rw [heig]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, Fintype.card_fin,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hd.ne') (ENNReal.natCast_ne_top _), one_mul]

/-- Random SPD quadratic realization (`d ≥ 1`): for any probability measure `ν` supported on
`(0, ∞)` with finite moments and any radius `R > 0`, there exists a probability space `(Ω, mΩ)`
carrying a measurable pointwise positive-definite random Hessian `H` and independent
square-integrable `x₀, xStar` with isotropic covariance `R ^ 2 • I_d`, integrable trace powers,
and exact expected spectral distribution `expectedSpectralDist hd H hH = ν`. -/
theorem exists_randomQuad_of_esd {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν_pos : ν (Set.Ioi 0) = 1)
    (hν_mom : MeasureTheory.HasFiniteMoments ν) :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (H : Ω → Matrix (Fin d) (Fin d) ℝ) (hH : ∀ ω, (H ω).PosDef)
      (xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)),
      Measurable H ∧ Measurable xStar ∧ Measurable x₀ ∧
      H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω) ∧
      MeasureTheory.MemLp (fun ω ↦ x₀ ω - xStar ω) 2 ℙ ∧
      (∀ i j : Fin d,
        MeasureTheory.Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ) ∧
      (∀ i j : Fin d,
        ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ =
          R ^ 2 * (if i = j then 1 else 0)) ∧
      (∀ m : ℕ, MeasureTheory.Integrable (fun ω ↦ (H ω ^ m).trace) ℙ) ∧
      expectedSpectralDist hd H hH = ν := by
  let B := Fin d → Bool
  let μz : Measure B := ((Fintype.card B : ℝ≥0∞))⁻¹ • Measure.count
  have hcard_pos : 0 < Fintype.card B := Fintype.card_pos
  have hμz_prob : IsProbabilityMeasure μz := ⟨by
    simp [μz, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard_pos.ne')
      (ENNReal.natCast_ne_top _)]⟩
  let P : Measure (ℝ × B) := ν.prod μz; let mΩ : MeasureSpace (ℝ × B) := ⟨P⟩
  let lam : ℝ → ℝ := fun x ↦ if 0 < x then x else 1
  have hlam_pos : ∀ x, 0 < lam x := fun x ↦ by
    dsimp [lam]; split_ifs with hx <;> [exact hx; exact zero_lt_one]
  have hlam_meas : Measurable lam :=
    Measurable.ite measurableSet_Ioi measurable_id measurable_const
  let Hmat : ℝ → Matrix (Fin d) (Fin d) ℝ := fun x ↦ lam x • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hHmat_meas : Measurable Hmat :=
    (Continuous.measurable (by fun_prop :
      Continuous fun c : ℝ ↦ c • (1 : Matrix (Fin d) (Fin d) ℝ))).comp hlam_meas
  let H : ℝ × B → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ Hmat ω.1
  have hH : ∀ ω, (H ω).PosDef := fun ω ↦ posDef_smul_one (hlam_pos ω.1)
  have hH_meas : Measurable H := hHmat_meas.comp measurable_fst
  let rvec : B → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (fun i : Fin d ↦ if z i then R else -R)
  have hrvec_meas : Measurable rvec := measurable_of_countable rvec
  let xStar : ℝ × B → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  let x₀ : ℝ × B → EuclideanSpace ℝ (Fin d) := fun ω ↦ rvec ω.2
  have hx₀_meas : Measurable x₀ := hrvec_meas.comp measurable_snd
  have hIndep : H ⟂ᵢ[P] (fun ω ↦ x₀ ω - xStar ω) := by
    rw [show (fun ω : ℝ × B ↦ x₀ ω - xStar ω) = fun ω ↦ rvec ω.2 from funext fun _ ↦ sub_zero _]
    exact _root_.ProbabilityTheory.indepFun_prod hHmat_meas hrvec_meas
  have hrvec_sq : ∀ z : B, ∀ i : Fin d, (rvec z i) ^ 2 = R ^ 2 := fun z i ↦ by
    change (if z i then R else -R) ^ 2 = R ^ 2; split_ifs <;> ring
  have hrvec_abs : ∀ z : B, ∀ i : Fin d, |rvec z i| = R := fun z i ↦ by
    change |if z i then R else -R| = R
    split_ifs <;> [exact abs_of_pos hR; (rw [abs_neg]; exact abs_of_pos hR)]
  have hmemLp : MemLp (fun ω ↦ x₀ ω - xStar ω) 2 P :=
    MemLp.of_bound (hx₀_meas.sub measurable_const).aestronglyMeasurable
      (Real.sqrt ((d : ℝ) * R ^ 2)) (Filter.Eventually.of_forall fun ω ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _), sub_zero, EuclideanSpace.norm_sq_eq]; dsimp only [x₀]
        simp_rw [Real.norm_eq_abs, sq_abs, hrvec_sq, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; rfl)
  have hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) P :=
    fun i j ↦ Integrable.of_bound
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        (hx₀_meas.sub measurable_const)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
          (hx₀_meas.sub measurable_const)))).aestronglyMeasurable (R ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [sub_zero, Real.norm_eq_abs, abs_mul]; dsimp only [x₀]; rw [hrvec_abs, hrvec_abs, sq])
  have hcov : ∀ i j : Fin d, ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂P =
      R ^ 2 * (if i = j then 1 else 0) := fun i j ↦ by
    let g : B → ℝ := fun z ↦ rvec z i * rvec z j
    have hfun : (fun ω : ℝ × B ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) = fun ω ↦ g ω.2 :=
      funext fun ω ↦ by simp [x₀, xStar, g]
    rw [hfun, show P = ν.prod μz from rfl, integral_prod _ (hfun ▸ hv_int i j)]; dsimp only
    rw [show ∫ z : B, g z ∂μz = (Fintype.card B : ℝ)⁻¹ * ∑ z : B, g z by
      rw [integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]]
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      simp_rw [show ∀ z : B, g z = R ^ 2 from fun z ↦ by dsimp [g]; rw [← sq, hrvec_sq],
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hcard_pos.ne') _
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero]
      let σ : B ≃ B :=
        { toFun := fun z ↦ Function.update z i (!z i)
          invFun := fun z ↦ Function.update z i (!z i)
          left_inv := fun z ↦ by ext k; by_cases hk : k = i <;> simp [hk]
          right_inv := fun z ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
      have hflip : ∀ z : B, g (σ z) = -g z := fun z ↦ by
        change (if (Function.update z i (!z i)) i then R else -R) *
            (if (Function.update z i (!z i)) j then R else -R) =
          -((if z i then R else -R) * (if z j then R else -R))
        rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]
        cases z i <;> cases z j <;> simp
      have hsum_eq : ∑ z : B, g z = -(∑ z : B, g z) := by
        conv_lhs => rw [← Equiv.sum_comp σ g]
        simp_rw [hflip, Finset.sum_neg_distrib]
      rw [show ∑ z : B, g z = 0 by linarith, mul_zero]
  have hESD : @expectedSpectralDist (ℝ × B) d mΩ hd H hH = ν := by
    change P.bind (@empiricalSpectralDist (ℝ × B) d hd H hH) = ν
    rw [show @empiricalSpectralDist (ℝ × B) d hd H hH =
        fun ω ↦ Measure.dirac ((lam ∘ Prod.fst) ω) from
      funext fun ω ↦ (empiricalSpectralDist_def hd H hH ω).trans
        (spectralMeasure_smul_one hd (hlam_pos ω.1)),
      Measure.bind_dirac_eq_map P (hlam_meas.comp measurable_fst),
      ← Measure.map_map hlam_meas measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    have hae_pos : ∀ᵐ x ∂ν, 0 < x := by
      rw [ae_iff, show {x : ℝ | ¬ (0 < x)} = (Set.Ioi 0)ᶜ by ext x; simp]
      exact (prob_compl_eq_zero_iff measurableSet_Ioi).mpr hν_pos
    rw [Measure.map_congr (g := id) (hae_pos.mono fun x hx ↦ by simp [lam, hx]), Measure.map_id]
  have hP_prob : IsProbabilityMeasure P := inferInstance
  exact ⟨ℝ × B, mΩ, hP_prob, H, hH, xStar, x₀, hH_meas, measurable_const, hx₀_meas, hIndep,
    hmemLp, hv_int, hcov, fun m ↦ @integrable_trace_pow_of_hasFiniteMoments (ℝ × B) mΩ d hd H hH
      hH_meas.aemeasurable (hESD.symm ▸ hν_mom) m, hESD⟩

end ProbabilityTheory

/-! ### 6. Gradient Descent Average-Case Rates -/

namespace Optimization

private lemma integrable_gdPoly_sq_mul_pow {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) (t l : ℕ) :
    Integrable (fun x : ℝ ↦ ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l) ν := by
  rw [show (fun x : ℝ ↦ ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l) =
      fun x ↦ (Polynomial.gdPoly L t ^ 2 * Polynomial.X ^ l).eval x by ext x; simp]
  exact MeasureTheory.integrable_eval_of_hasFiniteMoments
    (ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hν) _

/-- Exponential away-from-zero tail bound for gradient descent: for any `ν` satisfying
`HasEdgeConcentration L τ ξ ν`, `ε ∈ (0, L)`, and `l : ℕ`, the spectral integral of
`gdPoly L t ^ 2 * λ ^ l` over `[ε, ∞)` decays as `O((1 - ε / L) ^ (2 * t))`. -/
theorem integral_gdPoly_sq_tail_isBigO {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 L)
    (l : ℕ) :
    (fun t : ℕ ↦ ∫ x in Set.Ici ε, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l ∂ν) =O[Filter.atTop]
      (fun t : ℕ ↦ (1 - ε / L) ^ (2 * t)) := by
  have hL := hν.L_pos; have := hν.isProbabilityMeasure
  have hq_pos : 0 < 1 - ε / L := sub_pos.mpr ((div_lt_one hL).mpr hε.2)
  refine Asymptotics.IsBigO.of_bound (L ^ l) (Filter.Eventually.of_forall fun t ↦ ?_)
  let g : ℝ → ℝ := fun x ↦ ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l
  have hae_mem : ∀ᵐ x ∂ν.restrict (Set.Ici ε), x ∈ Set.Ici ε ∧ x ∈ Set.Ioo 0 L :=
    (ae_restrict_iff' measurableSet_Ici).mpr
      ((ProbabilityTheory.ae_mem_Ioo_of_hasEdgeConcentration hν).mono fun _ hx hεx ↦ ⟨hεx, hx⟩)
  have hae_le : g ≤ᵐ[ν.restrict (Set.Ici ε)] fun _ ↦ L ^ l * (1 - ε / L) ^ (2 * t) :=
    hae_mem.mono fun x ⟨hxε, hx⟩ ↦ by
      dsimp [g]; rw [Polynomial.gdPoly_def]
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← pow_mul']
      have h1x : 0 ≤ 1 - L⁻¹ * x :=
        (by ring : L⁻¹ * x = x / L) ▸ sub_nonneg.mpr ((div_le_one hL).mpr hx.2.le)
      have h1x_le : 1 - L⁻¹ * x ≤ 1 - ε / L :=
        (by ring : L⁻¹ * x = x / L) ▸ sub_le_sub_left (div_le_div_of_nonneg_right hxε hL.le) 1
      exact (mul_le_mul (pow_le_pow_left₀ h1x h1x_le (2 * t))
        (pow_le_pow_left₀ hx.1.le hx.2.le l) (pow_nonneg hx.1.le l)
        (pow_nonneg hq_pos.le _)).trans_eq (mul_comm _ _)
  have hprob_le : ν.real (Set.Ici ε) ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  rw [Real.norm_of_nonneg (integral_nonneg_of_ae <|
      hae_mem.mono fun _ ⟨_, hx⟩ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx.1.le l)),
    Real.norm_of_nonneg (pow_nonneg hq_pos.le _)]
  exact (integral_mono_ae (integrable_gdPoly_sq_mul_pow hν t l).integrableOn
      (integrableOn_const (measure_ne_top ν _)) hae_le).trans <|
    (by rw [setIntegral_const, smul_eq_mul] :
      ∫ _ in Set.Ici ε, (L ^ l * (1 - ε / L) ^ (2 * t)) ∂ν =
        ν.real (Set.Ici ε) * (L ^ l * (1 - ε / L) ^ (2 * t))).trans_le <|
      (mul_le_mul_of_nonneg_right hprob_le (by positivity)).trans_eq (one_mul _)

/-- Exact Beta closed form for gradient descent on `betaSpectralDist L τ ξ` (`0 < L`, `-1 < τ`,
`-1 < ξ`): `∫ gdPoly(λ)^2 λ^l dμ_{τ,ξ} = L^l B(ξ + l + 1, 2t + τ + 1) / B(ξ + 1, τ + 1)`. -/
theorem integral_betaSpectralDist_gdPoly_sq_mul_pow {L τ ξ : ℝ} (hL : 0 < L) (hτ : -1 < τ)
    (hξ : -1 < ξ) (l t : ℕ) :
    ∫ x, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l
        ∂(ProbabilityTheory.betaSpectralDist L τ ξ) =
      L ^ l * _root_.ProbabilityTheory.beta (ξ + (l : ℝ) + 1) (2 * (t : ℝ) + τ + 1) /
        _root_.ProbabilityTheory.beta (ξ + 1) (τ + 1) := by
  rw [ProbabilityTheory.integral_betaSpectralDist_eq hL hτ hξ]; simp only [smul_eq_mul]
  let φ : ℝ → ℝ := fun u ↦ L * u
  have hφ_img : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 L := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo, φ]
    exact ⟨fun ⟨u, ⟨hu0, hu1⟩, hux⟩ ↦
        hux ▸ ⟨mul_pos hL hu0, by simpa using mul_lt_mul_of_pos_left hu1 hL⟩,
      fun ⟨hx0, hxL⟩ ↦ ⟨x / L, ⟨div_pos hx0 hL, (div_lt_one hL).mpr hxL⟩, mul_div_cancel₀ x hL.ne'⟩⟩
  have hφ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ L (Set.Ioo 0 1) u :=
    fun u _ ↦ ((hasDerivAt_id u).const_mul L).hasDerivWithinAt.congr_deriv (mul_one L)
  rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hL.ne' h)]
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1,
      |L| • ((φ u ^ ξ * (L - φ u) ^ τ) * (((Polynomial.gdPoly L t).eval (φ u)) ^ 2 * φ u ^ l)) =
      (L ^ (ξ + τ + 1) * L ^ l) * ∫ u in (0 : ℝ)..1,
        u ^ ((ξ + (l : ℝ) + 1) - 1) * (1 - u) ^ ((2 * (t : ℝ) + τ + 1) - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hgd : ((Polynomial.gdPoly L t).eval (φ u)) ^ 2 = (1 - u) ^ (2 * (t : ℝ)) := by
      rw [Polynomial.gdPoly_def]
      simp only [φ, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, inv_mul_cancel_left₀ hL.ne',
        ← pow_mul']
      rw [← Real.rpow_natCast (1 - u) (2 * t), Nat.cast_mul, Nat.cast_ofNat]
    rw [smul_eq_mul, abs_of_pos hL, hgd, Real.mul_rpow hL.le hu.1.le,
      show (L - φ u) ^ τ = L ^ τ * (1 - u) ^ τ by
        rw [show L - φ u = L * (1 - u) by dsimp [φ]; ring, Real.mul_rpow hL.le hu1.le],
      show φ u ^ l = L ^ l * u ^ (l : ℝ) by dsimp [φ]; rw [mul_pow, Real.rpow_natCast]]
    exact (by ring : L * ((L ^ ξ * u ^ ξ * (L ^ τ * (1 - u) ^ τ)) *
        ((1 - u) ^ (2 * (t : ℝ)) * (L ^ l * u ^ (l : ℝ)))) =
      ((L * L ^ ξ * L ^ τ) * L ^ l) *
        ((u ^ ξ * u ^ (l : ℝ)) * ((1 - u) ^ τ * (1 - u) ^ (2 * (t : ℝ))))).trans <| by
      rw [show L * L ^ ξ * L ^ τ = L ^ (ξ + τ + 1) by
          rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_one]; ring,
        ← Real.rpow_add hu.1, ← Real.rpow_add hu1]
      ring_nf
  rw [hcongr, TauCeti.integral_rpow_mul_one_sub_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith [Nat.cast_nonneg (α := ℝ) t])]
  field_simp [(Real.rpow_pos_of_pos hL (ξ + τ + 1)).ne',
    (_root_.ProbabilityTheory.beta_pos (by linarith : 0 < ξ + 1) (by linarith : 0 < τ + 1)).ne']

/-- Gamma-ratio form of `integral_betaSpectralDist_gdPoly_sq_mul_pow`. -/
theorem integral_betaSpectralDist_gdPoly_sq_mul_pow_eq_gamma {L τ ξ : ℝ} (hL : 0 < L)
    (hτ : -1 < τ) (hξ : -1 < ξ) (l t : ℕ) :
    ∫ x, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l
        ∂(ProbabilityTheory.betaSpectralDist L τ ξ) =
      (L ^ l * Real.Gamma (ξ + (l : ℝ) + 1) / _root_.ProbabilityTheory.beta (ξ + 1) (τ + 1)) *
        (Real.Gamma (2 * (t : ℝ) + (τ + 1)) /
          Real.Gamma (2 * (t : ℝ) + ((l : ℝ) + ξ + τ + 2))) := by
  rw [integral_betaSpectralDist_gdPoly_sq_mul_pow hL hτ hξ l t,
    show _root_.ProbabilityTheory.beta (ξ + (l : ℝ) + 1) (2 * (t : ℝ) + τ + 1) =
      Real.Gamma (ξ + (l : ℝ) + 1) * Real.Gamma (2 * (t : ℝ) + τ + 1) /
        Real.Gamma ((ξ + (l : ℝ) + 1) + (2 * (t : ℝ) + τ + 1)) from rfl,
    show (ξ + (l : ℝ) + 1) + (2 * (t : ℝ) + τ + 1) = 2 * (t : ℝ) + ((l : ℝ) + ξ + τ + 2) by ring,
    show 2 * (t : ℝ) + τ + 1 = 2 * (t : ℝ) + (τ + 1) by ring]; ring

/-- Average-case polynomial moment rate for gradient descent: for every `ν` satisfying
`HasEdgeConcentration L τ ξ ν` and every `l : ℕ`,
`∫ gdPoly(λ)^2 λ^l dν = Θ(t ^ (-(ξ + l + 1)))`. -/
theorem integral_gdPoly_sq_mul_pow_isTheta {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) (l : ℕ) :
    (fun t : ℕ ↦ ∫ x, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l ∂ν) =Θ[Filter.atTop]
      (fun t : ℕ ↦ (t : ℝ) ^ (-(ξ + (l : ℝ) + 1))) := by
  have hL := hν.L_pos; have hτ := hν.τ_gt; have hξ := hν.ξ_gt
  refine ProbabilityTheory.isTheta_of_betaSpectralDist hν
    (fun t ↦ (((Polynomial.gdPoly L t).continuous).pow 2).mul (continuous_pow l))
    (fun t x hx ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx.1 l)) ?_
  obtain ⟨c, C, hc, _, hGam⟩ :=
    Real.isTheta_Gamma_two_mul_add_div_Gamma_two_mul_add (τ + 1) ((l : ℝ) + ξ + τ + 2)
  have hexp : (τ + 1) - ((l : ℝ) + ξ + τ + 2) = -(ξ + (l : ℝ) + 1) := by ring
  let K := L ^ l * Real.Gamma (ξ + (l : ℝ) + 1) / _root_.ProbabilityTheory.beta (ξ + 1) (τ + 1)
  have hK : 0 < K := div_pos
    (mul_pos (pow_pos hL l) (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])))
    (_root_.ProbabilityTheory.beta_pos (by linarith) (by linarith))
  have hG_theta : (fun t : ℕ ↦ Real.Gamma (2 * (t : ℝ) + (τ + 1)) /
      Real.Gamma (2 * (t : ℝ) + ((l : ℝ) + ξ + τ + 2))) =Θ[Filter.atTop]
      (fun t : ℕ ↦ (t : ℝ) ^ (-(ξ + (l : ℝ) + 1))) := by
    refine ⟨Asymptotics.IsBigO.of_bound C ?_, Asymptotics.IsBigO.of_bound c⁻¹ ?_⟩ <;>
      (filter_upwards [hGam, Filter.eventually_ge_atTop 1] with t ht ht1
       have hr : 0 < (t : ℝ) ^ (-(ξ + (l : ℝ) + 1)) :=
         Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
       rw [hexp] at ht
       rw [Real.norm_of_nonneg (le_trans (mul_nonneg hc.le hr.le) ht.1), Real.norm_of_nonneg hr.le])
    · exact ht.2
    · exact (le_inv_mul_iff₀ hc).mpr ht.1
  rw [show (fun t : ℕ ↦ ∫ x, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l
        ∂(ProbabilityTheory.betaSpectralDist L τ ξ)) =
      fun t : ℕ ↦ K * (Real.Gamma (2 * (t : ℝ) + (τ + 1)) /
        Real.Gamma (2 * (t : ℝ) + ((l : ℝ) + ξ + τ + 2))) from
    funext fun t ↦ integral_betaSpectralDist_gdPoly_sq_mul_pow_eq_gamma hL hτ hξ l t]
  exact hG_theta.const_mul_left hK.ne'

/-- Near-zero localization of the gradient descent moment integral: for any `ε ∈ (0, L)`, the
integral over `(-∞, ε)` already carries the full `Θ(t ^ (-(ξ + l + 1)))` rate. -/
theorem integral_gdPoly_sq_Iio_isTheta {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 L)
    (l : ℕ) :
    (fun t : ℕ ↦ ∫ x in Set.Iio ε, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l ∂ν) =Θ[Filter.atTop]
      (fun t : ℕ ↦ (t : ℝ) ^ (-(ξ + (l : ℝ) + 1))) := by
  have hL := hν.L_pos; have hfull := integral_gdPoly_sq_mul_pow_isTheta hν l
  have hq_pos : 0 < 1 - ε / L := sub_pos.mpr ((div_lt_one hL).mpr hε.2)
  let r_inv : ℝ := ((1 - ε / L) ^ 2)⁻¹
  have hr_inv : 1 < r_inv := (one_lt_inv₀ (pow_pos hq_pos 2)).mpr
    (pow_lt_one₀ hq_pos.le (sub_lt_self 1 (div_pos hε.1 hL)) two_ne_zero)
  have hgeom_o : (fun t : ℕ ↦ (1 - ε / L) ^ (2 * t)) =o[Filter.atTop]
      (fun t : ℕ ↦ (t : ℝ) ^ (-(ξ + (l : ℝ) + 1))) := by
    rw [Asymptotics.isLittleO_iff_tendsto' ((Filter.eventually_ge_atTop 1).mono fun t ht h0 ↦
      absurd h0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne')]
    refine squeeze_zero_norm' ?_
      (tendsto_pow_const_div_const_pow_of_one_lt ⌈ξ + (l : ℝ) + 1⌉₊ hr_inv)
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hq_pos.le _)
        (Real.rpow_pos_of_pos ht_pos _).le),
      div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, neg_neg,
      show (1 - ε / L) ^ (2 * t) = (r_inv ^ t)⁻¹ by
        dsimp [r_inv]; rw [inv_pow, inv_inv, ← pow_mul], inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((Real.rpow_natCast _ _).symm ▸
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr ht) (Nat.le_ceil _)) (by positivity)
  have htail_o := (integral_gdPoly_sq_tail_isBigO hν hε l).trans_isLittleO hgeom_o
  have hadd_eq : ∀ t : ℕ,
      (∫ x in Set.Iio ε, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l ∂ν) +
        (∫ x in Set.Ici ε, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l ∂ν) =
      ∫ x, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l ∂ν := fun t ↦ by
    simpa only [Set.compl_Iio] using
      integral_add_compl (s := Set.Iio ε) measurableSet_Iio (integrable_gdPoly_sq_mul_pow hν t l)
  refine ⟨?_, hfull.2.trans (Asymptotics.IsBigO.of_bound 2 ?_)⟩
  · rw [show (fun t : ℕ ↦ ∫ x in Set.Iio ε, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l ∂ν) =
        fun t ↦ (∫ x, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l ∂ν) -
          (∫ x in Set.Ici ε, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l ∂ν) from
      funext fun t ↦ eq_sub_of_add_eq (hadd_eq t)]
    exact hfull.1.sub htail_o.isBigO
  · filter_upwards [(htail_o.trans_isBigO hfull.2).bound (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have hnn_s : ∀ s : Set ℝ, MeasurableSet s →
        0 ≤ ∫ x in s, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l ∂ν := fun s hs ↦
      integral_nonneg_of_ae <| (ae_restrict_iff' hs).mpr <|
        (ProbabilityTheory.ae_nonneg_of_hasEdgeConcentration hν).mono fun _ hx _ ↦
          mul_nonneg (sq_nonneg _) (pow_nonneg hx l)
    have hnn_io := hnn_s (Set.Iio ε) measurableSet_Iio
    have hnn_ci := hnn_s (Set.Ici ε) measurableSet_Ici
    have hnn_all : 0 ≤ ∫ x, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ l ∂ν := by
      linarith [hadd_eq t]
    rw [Real.norm_of_nonneg hnn_ci, Real.norm_of_nonneg hnn_all] at ht
    rw [Real.norm_of_nonneg hnn_all, Real.norm_of_nonneg hnn_io]; linarith [hadd_eq t]

/-- Specialization of `integral_gdPoly_sq_mul_pow_isTheta` at `l = 1` (objective gap rate
`Θ(t ^ (-(ξ + 2)))`). -/
theorem integral_gdPoly_sq_mul_id_isTheta {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) :
    (fun t : ℕ ↦ ∫ x, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ∂ν) =Θ[Filter.atTop]
      (fun t : ℕ ↦ (t : ℝ) ^ (-(ξ + 2))) := by
  have h := integral_gdPoly_sq_mul_pow_isTheta hν 1
  simp only [pow_one, Nat.cast_one] at h; rwa [show -(ξ + 1 + 1) = -(ξ + 2) by ring] at h

/-- Specialization of `integral_gdPoly_sq_mul_pow_isTheta` at `l = 2` (squared gradient norm rate
`Θ(t ^ (-(ξ + 3)))`). -/
theorem integral_gdPoly_sq_mul_sq_isTheta {L τ ξ : ℝ} {ν : Measure ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ ν) :
    (fun t : ℕ ↦ ∫ x, ((Polynomial.gdPoly L t).eval x) ^ 2 * x ^ 2 ∂ν) =Θ[Filter.atTop]
      (fun t : ℕ ↦ (t : ℝ) ^ (-(ξ + 3))) := by
  have h := integral_gdPoly_sq_mul_pow_isTheta hν 2
  rwa [show -(ξ + ((2 : ℕ) : ℝ) + 1) = -(ξ + 3) by push_cast; ring] at h

/-- Average-case convergence rates of constant-stepsize gradient descent `gdIter H xStar L x₀` on
random SPD quadratics whose expected spectral distribution satisfies `HasEdgeConcentration L τ ξ`
with independent initialization error of covariance `R ^ 2 • I_d` (`R ≠ 0`): expected objective
gap `Θ(t ^ (-(ξ + 2)))`, expected squared gradient norm `Θ(t ^ (-(ξ + 3)))`, and expected squared
iterate distance `Θ(t ^ (-(ξ + 1)))`. -/
theorem expected_gdIter_averageCase_rates {Ω : Type*} [MeasureSpace Ω] {d : ℕ} (hd : 0 < d)
    {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ)
    {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ} (hR : R ≠ 0)
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ = R ^ 2 * (if i = j then 1 else 0))
    {L τ ξ : ℝ}
    (hν : ProbabilityTheory.HasEdgeConcentration L τ ξ
      (ProbabilityTheory.expectedSpectralDist hd H hH)) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ gdIter (H ω) (xStar ω) L (x₀ ω) t
    ((fun t : ℕ ↦ ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ)
        =Θ[Filter.atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(ξ + 2)))) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2 ∂ℙ)
        =Θ[Filter.atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(ξ + 3)))) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖x t ω - xStar ω‖ ^ 2 ∂ℙ)
        =Θ[Filter.atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(ξ + 1)))) := by
  intro x
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hR2_ne : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have hH_int : ∀ m : ℕ, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ :=
    ProbabilityTheory.integrable_trace_pow_of_hasFiniteMoments hd hH hH_meas
      (ProbabilityTheory.hasFiniteMoments_of_hasEdgeConcentration hν)
  have hx_poly : ∀ t ω, x t ω - xStar ω =
      Polynomial.aeval (H ω).toEuclideanLin (Polynomial.gdPoly L t) (x₀ ω - xStar ω) :=
    fun t ω ↦ gdIter_eq_aeval_gdPoly (H ω) (xStar ω) L (x₀ ω) t
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun t : ℕ ↦
        ∫ ω, (quadObj (H ω) (xStar ω) (x t ω) - quadObj (H ω) (xStar ω) (xStar ω)) ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2 / 2) * ∫ lam, ((Polynomial.gdPoly L t).eval lam) ^ 2 * lam
          ∂(ProbabilityTheory.expectedSpectralDist hd H hH) from funext fun t ↦ by
      simp only [quadObj_at_xStar, sub_zero]
      exact ProbabilityTheory.expected_quadObj_eq hd hH hH_meas x t (Polynomial.gdPoly L t)
        (hx_poly t) hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_gdPoly_sq_mul_id_isTheta hν).const_mul_left
      (div_ne_zero (mul_ne_zero hd_ne hR2_ne) two_ne_zero)
  · rw [show (fun t : ℕ ↦ ∫ ω, ‖quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2 ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2) * ∫ lam, ((Polynomial.gdPoly L t).eval lam) ^ 2 * lam ^ 2
          ∂(ProbabilityTheory.expectedSpectralDist hd H hH) from funext fun t ↦
      ProbabilityTheory.expected_sq_norm_quadGrad_eq hd hH hH_meas x t (Polynomial.gdPoly L t)
        (hx_poly t) hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m]
    exact (integral_gdPoly_sq_mul_sq_isTheta hν).const_mul_left (mul_ne_zero hd_ne hR2_ne)
  · rw [show (fun t : ℕ ↦ ∫ ω, ‖x t ω - xStar ω‖ ^ 2 ∂ℙ) =
        fun t : ℕ ↦ ((d : ℝ) * R ^ 2) * ∫ lam, ((Polynomial.gdPoly L t).eval lam) ^ 2
          ∂(ProbabilityTheory.expectedSpectralDist hd H hH) from funext fun t ↦
      ProbabilityTheory.expected_sq_norm_sub_eq hd hH hH_meas x t (Polynomial.gdPoly L t)
        (hx_poly t) hv_meas hv_int hIndep hcov fun m _ ↦ hH_int m]
    have h0 := integral_gdPoly_sq_mul_pow_isTheta hν 0
    simp only [pow_zero, mul_one, Nat.cast_zero, add_zero] at h0
    exact h0.const_mul_left (mul_ne_zero hd_ne hR2_ne)

end Optimization

end Papers.arxiv_2206_09901

end
