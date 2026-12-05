module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana C. Briozzo, Colin Rogers, Domingo
   A. Tarzia, "A Class of Moving Boundary Problems with a Source Term. Application of a
   Reciprocal Transformation", arXiv:2207.08907, https://arxiv.org/abs/2207.08907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08907.Defs
public import Papers.arxiv_2207_08907.CanonicalConnection
public import Papers.arxiv_2207_08907.ReciprocalCalculus
public import Papers.arxiv_2207_08907.ReciprocalTransformation
public import Papers.arxiv_2207_08907.ReciprocalInverse
public import Papers.arxiv_2207_08907.SimilarityODE
public import Papers.arxiv_2207_08907.SimilaritySolution

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Parametric Evolution Solution

This module synthesizes Sections 2, 3, and 4 of Briozzo, Rogers, and Tarzia (`arXiv:2207.08907`):

* `similarity_stefan_to_burgers` connects `theorem_4_1_existence` via `stefan_to_burgers` to an
  explicit similarity Burgers moving-boundary solution agreeing with `similarityXStarParametric`.
* `similarityJacobianDenom_pos_iff` proves `D(y, 1) > 0` on `[0, 2 γ]` iff
  `L0 * (L0 - Tm0) * γ^2 < Tm0^2`; `theorem_4_5`, `theorem_4_5_of_denom_pos`, and
  `theorem_4_5_c41_iii` apply `theorem_3_1_on` (`t0 > 0`) to obtain `(Ψ, X0*, X1*)`
  (`\eqref{sol}`–`\eqref{front0}`).
* `theorem_4_5_uniqueness_on` and `theorem_4_5_uniqueness` establish uniqueness of
  `(Ψ, X0*, X1*)` in the reciprocal similarity class via `theorem_3_2_on` and
  `burgers_to_stefan_on`.

Counterexamples (`printed_eq_4_21_bc_ii_counterexample`,
`printed_eq_4_22_x0_integral_counterexample`, `theorem_4_5_order_and_invertibility_counterexample`)
and intended-domain non-vacuity (`nonvacuous_full_chain_similarity`) live in
`Papers.arxiv_2207_08907.SimilarityCounterexamples`.

## Main declarations

* `Papers.arxiv_2207_08907.similarity_stefan_to_burgers`
* `Papers.arxiv_2207_08907.similarityEvolutionAuxCorrected` and
  `Papers.arxiv_2207_08907.evolutionSourceAux_similarity_eq`
* `Papers.arxiv_2207_08907.similarityJacobianDenom` and
  `Papers.arxiv_2207_08907.similarityJacobianDenom_pos_iff`
* `Papers.arxiv_2207_08907.theorem_4_5`, `Papers.arxiv_2207_08907.theorem_4_5_of_denom_pos`,
  `Papers.arxiv_2207_08907.theorem_4_5_c41_iii`,
  `Papers.arxiv_2207_08907.theorem_4_5_uniqueness_on`, and
  `Papers.arxiv_2207_08907.theorem_4_5_uniqueness`

## Source correspondence & Formalization Notes

* `main.tex`: Theorem 4.5 (`\eqref{C1}`–`\eqref{front0}`,
  lines 499–535).
* In `\eqref{ache1}` (`main.tex:512`), the first term of `H(t)` omits the factor `t` in its
  denominator; `similarityEvolutionAuxCorrected` restores `L0 γ^2 (L0 - Tm0)^2 t` from
  `\eqref{ache}` (`main.tex:198`).
* In `\eqref{c41}(ii)` and `\eqref{c51}` (`main.tex:505, 509`), the lower limit `0` is singular
  for `X0*(t) = C0 / (δ √t)` as `t → 0^+` and omits `exp(-δ ∫_{X0*}^{X1*} σ Ψ dσ)`; `theorem_4_5`
  uses `IsEvolutionSourceSolutionFrom t0` (`t0 > 0`).
* Theorem 4.5 omits the sharp condition `L0 * (L0 - Tm0) * γ^2 < Tm0^2`, which fails for
  `Tm0 = 0` and for `(q, L0, Tm0) = (40, 2, 1)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_08907

open Filter MeasureTheory Set
open scoped Topology

private lemma deriv_similarityStefanBoundary_eq (γ : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (similarityStefanBoundary γ) t = γ / Real.sqrt t := by
  have heq : similarityStefanBoundary γ = fun τ : ℝ ↦ 2 * γ * τ ^ ((1 : ℝ) / 2) := by
    ext τ; simp [similarityStefanBoundary_def, Real.sqrt_eq_rpow]
  have hd : HasDerivAt (fun τ : ℝ ↦ 2 * γ * τ ^ ((1 : ℝ) / 2))
      (2 * γ * (((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2 - 1))) t :=
    (Real.hasStrictDerivAt_rpow_const (Or.inl ht.ne')).hasDerivAt.const_mul (2 * γ)
  rw [heq, hd.deriv, show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg ht.le,
    ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr ht).ne']

/-- Applying `stefan_to_burgers` to `theorem_4_1_existence` produces an explicit solution of
the Burgers moving-boundary problem agreeing on `t > 0` with `similarityXStarParametric`. -/
theorem similarity_stefan_to_burgers {δ q L0 Tm0 : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0) :
    let γ := similarityRoot hq hL0 hTm0
    let L : ℝ → ℝ := fun t ↦ L0 * Real.sqrt t
    let Tm : ℝ → ℝ := fun t ↦ Tm0 * Real.sqrt t
    let S : ℝ → ℝ := similarityStefanBoundary γ
    let xStar := stefanToBurgers δ (stefanCumulativeC L Tm S) (similarityStefanTemp q L0 γ) S
    IsBurgersMovingBoundarySolution δ q L Tm (stefanCumulativeC L Tm S) xStar S ∧
      (∀ t, 0 < t → stefanCumulativeC L Tm S t = γ * (L0 - Tm0) * t) ∧
      (∀ y t, 0 < t → xStar y t = similarityXStarParametric δ q L0 Tm0 γ y t) := by
  intro γ L Tm S xStar
  have hStefan := theorem_4_1_existence hq hL0 hTm0
  have hC_lin : ∀ t, 0 < t → stefanCumulativeC L Tm S t = γ * (L0 - Tm0) * t :=
    fun _ ht ↦ stefanCumulativeC_similarity_eq L0 Tm0 γ ht.le
  have hC_pos : ∀ t, 0 < t → 0 < stefanCumulativeC L Tm S t := fun t ht ↦ by
    rw [hC_lin t ht]; exact mul_pos (mul_pos (similarityRoot_pos hq hL0 hTm0) (sub_pos.mpr hLT)) ht
  have hC_diff : ∀ t, 0 < t → DifferentiableAt ℝ (stefanCumulativeC L Tm S) t := fun t ht ↦
    ((hasDerivAt_id t).const_mul (γ * (L0 - Tm0))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun τ hτ ↦ hC_lin τ hτ) |>.differentiableAt
  have hC_ode : ∀ t, 0 < t →
      deriv (stefanCumulativeC L Tm S) t = (L t - Tm t) * deriv S t := fun t ht ↦ by
    have hev : stefanCumulativeC L Tm S =ᶠ[𝓝 t] fun τ ↦ γ * (L0 - Tm0) * τ :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun τ hτ ↦ hC_lin τ hτ
    rw [hev.deriv_eq, (by simp : deriv (fun τ ↦ γ * (L0 - Tm0) * τ) t = γ * (L0 - Tm0)),
      deriv_similarityStefanBoundary_eq γ ht]
    dsimp [L, Tm]; field_simp [(Real.sqrt_pos.mpr ht).ne']
  have hΦ_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
      0 < hopfColePotential (stefanCumulativeC L Tm S) (similarityStefanTemp q L0 γ) S y t := by
    intro t ht y hy
    rw [hopfColePotential_def, hC_lin t ht, ← hopfColePotential_def,
      hopfColePotential_similarity_eq q L0 Tm0 γ y ht]
    exact similarityTheta_pos hq hL0 hTm0 hLT ht hy
  refine ⟨stefan_to_burgers hStefan hδ (stefanCumulativeC_zero L Tm S) hC_pos hC_diff hC_ode
      ((contDiffOn_similarityStefanTemp q L0 γ).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
      hΦ_pos, hC_lin, fun y t ht ↦ ?_⟩
  simp only [xStar, stefanToBurgers_def, hopfColePotential_def, hC_lin t ht]
  exact stefanToBurgers_similarity_eq δ q L0 Tm0 γ y ht

/-- Corrected auxiliary boundary integrand `H(t)` in `\eqref{ache1}` (`main.tex:512`). -/
def similarityEvolutionAuxCorrected
    (δ L0 Tm0 γ : ℝ) (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(Tm0 ^ 3 / (L0 * γ ^ 2 * (L0 - Tm0) ^ 2 * t)) +
    δ * (Tm0 / L0) * (1 / Ψ (X1 t) t) - δ / Ψ (X1 t) t +
    Tm0 ^ 2 / (γ ^ 2 * (L0 - Tm0) ^ 2 * t) + δ / Ψ (X0 t) t - δ ^ 2 * X0 t ^ 2

theorem similarityEvolutionAuxCorrected_def
    (δ L0 Tm0 γ : ℝ) (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (t : ℝ) :
    similarityEvolutionAuxCorrected δ L0 Tm0 γ Ψ X0 X1 t =
      -(Tm0 ^ 3 / (L0 * γ ^ 2 * (L0 - Tm0) ^ 2 * t)) +
        δ * (Tm0 / L0) * (1 / Ψ (X1 t) t) - δ / Ψ (X1 t) t +
        Tm0 ^ 2 / (γ ^ 2 * (L0 - Tm0) ^ 2 * t) + δ / Ψ (X0 t) t - δ ^ 2 * X0 t ^ 2 :=
  rfl

/-- Under `L(t) = L0 * √t`, `Tm(t) = Tm0 * √t`, and `C(t) = γ * (L0 - Tm0) * t` (`t > 0`),
`evolutionSourceAux` evaluates identically to `similarityEvolutionAuxCorrected`. -/
theorem evolutionSourceAux_similarity_eq
    (δ L0 Tm0 γ : ℝ) (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    evolutionSourceAux δ (fun τ ↦ L0 * Real.sqrt τ) (fun τ ↦ Tm0 * Real.sqrt τ)
      (fun τ ↦ γ * (L0 - Tm0) * τ) Ψ X0 X1 t =
      similarityEvolutionAuxCorrected δ L0 Tm0 γ Ψ X0 X1 t := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  simp only [evolutionSourceAux_def, similarityEvolutionAuxCorrected_def]
  have h1 : (Tm0 * Real.sqrt t) ^ 3 / ((L0 * Real.sqrt t) * (γ * (L0 - Tm0) * t) ^ 2) =
      Tm0 ^ 3 / (L0 * γ ^ 2 * (L0 - Tm0) ^ 2 * t) := by
    rw [mul_pow, pow_succ (Real.sqrt t) 2, hsq]; field_simp [hst, ht.ne']
  have h2 : Tm0 * Real.sqrt t / (L0 * Real.sqrt t) = Tm0 / L0 := by field_simp [hst]
  have h4 : (Tm0 * Real.sqrt t) ^ 2 / (γ * (L0 - Tm0) * t) ^ 2 =
      Tm0 ^ 2 / (γ ^ 2 * (L0 - Tm0) ^ 2 * t) := by
    rw [mul_pow, hsq]; field_simp [ht.ne']
  rw [h1, h2, h4]

/-- Parametric Jacobian denominator `T_y(y, t) Θ(y, t) + T(y, t)^2` (`\eqref{sol}`). -/
def similarityJacobianDenom (q L0 Tm0 γ y t : ℝ) : ℝ :=
  deriv (fun z ↦ similarityStefanTemp q L0 γ z t) y * similarityTheta q L0 Tm0 γ y t +
    similarityStefanTemp q L0 γ y t ^ 2

theorem similarityJacobianDenom_def (q L0 Tm0 γ y t : ℝ) :
    similarityJacobianDenom q L0 Tm0 γ y t =
      deriv (fun z ↦ similarityStefanTemp q L0 γ z t) y * similarityTheta q L0 Tm0 γ y t +
        similarityStefanTemp q L0 γ y t ^ 2 := rfl

/-- Exact algebraic criterion for positivity of `similarityJacobianDenom` on `[0, 2 γ]` at
`t = 1`: `D(y, 1) > 0` for all `y ∈ [0, 2 γ]` iff `L0 * (L0 - Tm0) * γ^2 < Tm0^2`. -/
theorem similarityJacobianDenom_pos_iff {q L0 Tm0 : ℝ}
    (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0) :
    let γ := similarityRoot hq hL0 hTm0
    (∀ y ∈ Icc 0 (2 * γ), 0 < similarityJacobianDenom q L0 Tm0 γ y 1) ↔
      L0 * (L0 - Tm0) * γ ^ 2 < Tm0 ^ 2 :=
  similarityJacobianDenom_unit_pos_iff hq hL0 hTm0 hLT

private lemma similarityStefanTemp_scale (q L0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    similarityStefanTemp q L0 γ y t =
      Real.sqrt t * similarityStefanTemp q L0 γ (y / Real.sqrt t) 1 := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [similarityStefanTemp_eq_profile q L0 γ y ht,
    similarityStefanTemp_eq_profile q L0 γ (y / Real.sqrt t) zero_lt_one]
  simp only [Real.sqrt_one]
  rw [show y / Real.sqrt t / (2 * 1) = y / (2 * Real.sqrt t) by field_simp [hst]]; ring

private lemma deriv_similarityStefanTemp_y_scale (q L0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun z ↦ similarityStefanTemp q L0 γ z t) y =
      deriv (fun z ↦ similarityStefanTemp q L0 γ z 1) (y / Real.sqrt t) := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [deriv_similarityStefanTemp_y q L0 γ y ht,
    deriv_similarityStefanTemp_y q L0 γ (y / Real.sqrt t) zero_lt_one]
  simp only [Real.sqrt_one, show y / Real.sqrt t / (2 * 1) = y / (2 * Real.sqrt t) by field_simp]

private lemma similarityTheta_scale (q L0 Tm0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    similarityTheta q L0 Tm0 γ y t = t * similarityTheta q L0 Tm0 γ (y / Real.sqrt t) 1 := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  simp only [similarityTheta_def, Real.sqrt_one]
  rw [show y / Real.sqrt t / (2 * 1) = y / (2 * Real.sqrt t) by field_simp [hst],
    show (y / Real.sqrt t) ^ 2 / (4 * 1) = y ^ 2 / (4 * t) by rw [div_pow, hsq]; ring]; ring

/-- Parabolic self-similar scaling `D(y, t) = t * D(y / √t, 1)` for `t > 0`. -/
theorem similarityJacobianDenom_scale (q L0 Tm0 γ y : ℝ) {t : ℝ} (ht : 0 < t) :
    similarityJacobianDenom q L0 Tm0 γ y t =
      t * similarityJacobianDenom q L0 Tm0 γ (y / Real.sqrt t) 1 := by
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  simp only [similarityJacobianDenom_def]
  rw [deriv_similarityStefanTemp_y_scale q L0 γ y ht, similarityTheta_scale q L0 Tm0 γ y ht,
    similarityStefanTemp_scale q L0 γ y ht, mul_pow, hsq]; ring

private lemma deriv_similarityXStarParametric_space {δ q L0 Tm0 γ y : ℝ}
    (hδ : 0 < δ) {t : ℝ} (ht : 0 < t)
    (hΘ_pos : 0 < similarityTheta q L0 Tm0 γ y t)
    (hdenom_pos : 0 < similarityJacobianDenom q L0 Tm0 γ y t) :
    deriv (fun z ↦ similarityXStarParametric δ q L0 Tm0 γ z t) y =
      1 / similarityPsiParametric δ q L0 Tm0 γ y t ∧
      0 < deriv (fun z ↦ similarityXStarParametric δ q L0 Tm0 γ z t) y := by
  have hΘ_ne : δ * similarityTheta q L0 Tm0 γ y t ≠ 0 := mul_ne_zero hδ.ne' hΘ_pos.ne'
  have hT_cont : Continuous (fun u ↦ similarityStefanTemp q L0 γ u t) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_similarityStefanTemp_y q L0 γ u ht).continuousAt
  have hd_T := (hasDerivAt_similarityStefanTemp_y q L0 γ y ht).differentiableAt.hasDerivAt
  have hd_Θ : HasDerivAt (fun z ↦ similarityTheta q L0 Tm0 γ z t)
      (-similarityStefanTemp q L0 γ y t) y := by
    have heq : (fun z ↦ similarityTheta q L0 Tm0 γ z t) =
        fun z ↦ hopfColePotential (fun τ ↦ γ * (L0 - Tm0) * τ)
          (similarityStefanTemp q L0 γ) (similarityStefanBoundary γ) z t :=
      funext fun z ↦ (hopfColePotential_similarity_eq q L0 Tm0 γ z ht).symm
    rw [heq]; simp only [hopfColePotential_def]
    exact ((hasDerivAt_const y (γ * (L0 - Tm0) * t)).sub
      (intervalIntegral.integral_hasDerivAt_right
        (hT_cont.intervalIntegrable (similarityStefanBoundary γ t) y)
        (hT_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hT_cont.continuousAt)).congr_deriv
      (by ring)
  have hd_x : HasDerivAt (fun z ↦ similarityXStarParametric δ q L0 Tm0 γ z t)
      (δ * similarityJacobianDenom q L0 Tm0 γ y t /
        (δ * similarityTheta q L0 Tm0 γ y t) ^ 2) y := by
    refine (hd_T.div (hd_Θ.const_mul δ) hΘ_ne).congr_deriv ?_
    simp only [similarityJacobianDenom_def]; ring
  rw [hd_x.deriv]
  refine ⟨?_, div_pos (mul_pos hδ hdenom_pos) (sq_pos_of_ne_zero hΘ_ne)⟩
  simp only [similarityPsiParametric_def, similarityJacobianDenom_def]
  field_simp [hδ.ne', hΘ_pos.ne', hdenom_pos.ne']

/-- Open upper-half-plane domain where `similarityTheta q L0 Tm0 γ y t > 0`. -/
lemma isOpen_similarityThetaPosDomain (q L0 Tm0 γ : ℝ) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ 0 < similarityTheta q L0 Tm0 γ p.1 p.2} :=
  (contDiffOn_similarityTheta q L0 Tm0 γ).continuousOn.isOpen_inter_preimage
    (isOpen_lt continuous_const continuous_snd) isOpen_Ioi

/-- `C^3` joint smoothness of the similarity Burgers coordinate `x*(y, t)` on
`isOpen_similarityThetaPosDomain q L0 Tm0 γ`. -/
lemma contDiffOn_similarity_xStar {δ q L0 Tm0 γ : ℝ} (hδ : 0 < δ) :
    ContDiffOn ℝ 3
      (Function.uncurry (stefanToBurgers δ
        (stefanCumulativeC (fun τ ↦ L0 * Real.sqrt τ) (fun τ ↦ Tm0 * Real.sqrt τ)
          (similarityStefanBoundary γ))
        (similarityStefanTemp q L0 γ) (similarityStefanBoundary γ)))
      {p : ℝ × ℝ | 0 < p.2 ∧ 0 < similarityTheta q L0 Tm0 γ p.1 p.2} := by
  let L : ℝ → ℝ := fun τ ↦ L0 * Real.sqrt τ; let Tm : ℝ → ℝ := fun τ ↦ Tm0 * Real.sqrt τ
  let S : ℝ → ℝ := similarityStefanBoundary γ; let C := stefanCumulativeC L Tm S
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ 0 < similarityTheta q L0 Tm0 γ p.1 p.2}
  have hΦ_eq : ∀ p ∈ U, hopfColePotential C (similarityStefanTemp q L0 γ) S p.1 p.2 =
      similarityTheta q L0 Tm0 γ p.1 p.2 := fun p hp ↦ by
    rw [hopfColePotential_def, show C p.2 = γ * (L0 - Tm0) * p.2 from
        stefanCumulativeC_similarity_eq L0 Tm0 γ hp.1.le,
      ← hopfColePotential_similarity_eq q L0 Tm0 γ p.1 hp.1, hopfColePotential_def]
  have hΦ_reg : ContDiffOn ℝ 3
      (Function.uncurry (hopfColePotential C (similarityStefanTemp q L0 γ) S)) U :=
    ((contDiffOn_similarityTheta q L0 Tm0 γ).mono fun p (hp : p ∈ U) ↦ hp.1).congr hΦ_eq
  exact ((contDiffOn_similarityStefanTemp q L0 γ).mono fun p (hp : p ∈ U) ↦ hp.1).div
    (contDiffOn_const.mul hΦ_reg) fun p hp ↦ by rw [hΦ_eq p hp]; exact mul_ne_zero hδ.ne' hp.2.ne'

/-- Strict spatial monotonicity `x*_y(y, t) > 0` on `[0, S(t)]` under the sharp Jacobian
condition `L0 * (L0 - Tm0) * γ^2 < Tm0^2`. -/
lemma similarity_x_y_pos {δ q L0 Tm0 : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0)
    (hJac : L0 * (L0 - Tm0) * similarityRoot hq hL0 hTm0 ^ 2 < Tm0 ^ 2) :
    let γ := similarityRoot hq hL0 hTm0; let S : ℝ → ℝ := similarityStefanBoundary γ
    let C := stefanCumulativeC (fun τ ↦ L0 * Real.sqrt τ) (fun τ ↦ Tm0 * Real.sqrt τ) S
    let xStar := stefanToBurgers δ C (similarityStefanTemp q L0 γ) S
    ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y := by
  intro γ S C xStar t ht y hy
  have hdenom_pos := (similarityJacobianDenom_pos_iff hq hL0 hTm0 hLT).mpr hJac
  have hx_eq := (similarity_stefan_to_burgers hδ hq hL0 hTm0 hLT).2.2
  have heq : (fun z ↦ xStar z t) = fun z ↦ similarityXStarParametric δ q L0 Tm0 γ z t :=
    funext fun z ↦ hx_eq z t ht
  have hden_y : 0 < similarityJacobianDenom q L0 Tm0 γ y t := by
    rw [similarityJacobianDenom_scale q L0 Tm0 γ y ht]
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    exact mul_pos ht (hdenom_pos (y / Real.sqrt t)
      ⟨div_nonneg hy.1 hst.le, (div_le_iff₀ hst).mpr hy.2⟩)
  rw [heq]
  exact (deriv_similarityXStarParametric_space hδ ht
    (similarityTheta_pos hq hL0 hTm0 hLT ht hy) hden_y).2

private lemma similarityX1_formula {δ L0 Tm0 γ t : ℝ} (hδ : δ ≠ 0) (hγ : γ ≠ 0)
    (hLT : L0 - Tm0 ≠ 0) (ht : 0 < t) :
    Tm0 * Real.sqrt t / (δ * (γ * (L0 - Tm0) * t)) =
      similarityC1 L0 Tm0 γ / (δ * Real.sqrt t) := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  simp only [similarityC1_def]
  rw [div_eq_div_iff (mul_ne_zero hδ (mul_ne_zero (mul_ne_zero hγ hLT) ht.ne'))
    (mul_ne_zero hδ hst)]
  calc Tm0 * Real.sqrt t * (δ * Real.sqrt t) = Tm0 * δ * (Real.sqrt t * Real.sqrt t) := by ring
    _ = Tm0 * δ * t := by rw [Real.mul_self_sqrt ht.le]
    _ = Tm0 / (γ * (L0 - Tm0)) * (δ * (γ * (L0 - Tm0) * t)) := by field_simp [hγ, hLT]

/-- Theorem 4.5 (`\eqref{C1}`–`\eqref{front0}`, `main.tex:499–563`): under the sharp algebraic
invertibility condition `L0 * (L0 - Tm0) * γ^2 < Tm0^2`, applying `theorem_3_1_on` (`t0 > 0`)
produces the explicit parametric solution `(Ψ, X0*, X1*)` of the two-free-boundary evolution
problem with source term. -/
theorem theorem_4_5 {t0 δ q L0 Tm0 : ℝ}
    (ht0 : 0 < t0) (hδ : 0 < δ) (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0)
    (hJac : L0 * (L0 - Tm0) * similarityRoot hq hL0 hTm0 ^ 2 < Tm0 ^ 2) :
    let γ := similarityRoot hq hL0 hTm0
    let L : ℝ → ℝ := fun t ↦ L0 * Real.sqrt t; let Tm : ℝ → ℝ := fun t ↦ Tm0 * Real.sqrt t
    let S : ℝ → ℝ := similarityStefanBoundary γ; let C := stefanCumulativeC L Tm S
    let xStar := stefanToBurgers δ C (similarityStefanTemp q L0 γ) S
    let Ψ := burgersToEvolutionPsi xStar S
    let X0 := burgersLeftBoundary xStar; let X1 := burgersRightBoundary xStar S
    IsEvolutionSourceSolutionFrom t0 δ q L Tm C Ψ X0 X1 ∧
      (∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
        xStar y t = similarityXStarParametric δ q L0 Tm0 γ y t) ∧
      (∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
        Ψ (similarityXStarParametric δ q L0 Tm0 γ y t) t =
          similarityPsiParametric δ q L0 Tm0 γ y t) ∧
      (∀ t, 0 < t → X0 t = similarityC0 q L0 Tm0 γ / (δ * Real.sqrt t)) ∧
      (∀ t, 0 < t → X1 t = similarityC1 L0 Tm0 γ / (δ * Real.sqrt t)) := by
  intro γ L Tm S C xStar Ψ X0 X1
  have hSim := similarity_stefan_to_burgers hδ hq hL0 hTm0 hLT
  have hC_lin := hSim.2.1; have hx_eq := hSim.2.2
  have hdenom_pos := (similarityJacobianDenom_pos_iff hq hL0 hTm0 hLT).mpr hJac
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ 0 < similarityTheta q L0 Tm0 γ p.1 p.2}
  have hU_open : IsOpen U := isOpen_similarityThetaPosDomain q L0 Tm0 γ
  have hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U := fun t ht y hy ↦
    ⟨ht, similarityTheta_pos hq hL0 hTm0 hLT ht hy⟩
  have hx_reg : ContDiffOn ℝ 3 (Function.uncurry xStar) U := contDiffOn_similarity_xStar hδ
  have hx_y_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), 0 < deriv (fun z ↦ xStar z t) y :=
    similarity_x_y_pos hδ hq hL0 hTm0 hLT hJac
  have hL_ne : ∀ t, 0 < t → L t ≠ 0 := fun t ht ↦ mul_ne_zero hL0.ne' (Real.sqrt_pos.mpr ht).ne'
  have hH_int : ∀ t, 0 < t →
      IntervalIntegrable (evolutionSourceAux δ L Tm C Ψ X0 X1) volume t0 t := fun t ht ↦
    (intervalIntegrable_evolutionSourceAux_of_continuousOn hSim.1 hU_open hU_sub hx_reg hx_y_pos
      (continuousOn_const.mul Real.continuous_sqrt.continuousOn) hL_ne
      (continuousOn_const.mul Real.continuous_sqrt.continuousOn)).2 ht0 ht
  refine ⟨theorem_3_1_on ht0 hSim.1 hU_open hU_sub hx_reg hx_y_pos hL_ne hH_int,
    fun t ht y _ ↦ hx_eq y t ht, fun t ht y hy ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have heq_f : (fun z ↦ xStar z t) = fun z ↦ similarityXStarParametric δ q L0 Tm0 γ z t :=
      funext fun z ↦ hx_eq z t ht
    have hden_y : 0 < similarityJacobianDenom q L0 Tm0 γ y t := by
      rw [similarityJacobianDenom_scale q L0 Tm0 γ y ht]
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      exact mul_pos ht (hdenom_pos (y / Real.sqrt t)
        ⟨div_nonneg hy.1 hst.le, (div_le_iff₀ hst).mpr hy.2⟩)
    dsimp only [Ψ]
    rw [← congrFun heq_f y, burgersToEvolutionPsi_apply (hx_y_pos t ht) hy, heq_f,
      (deriv_similarityXStarParametric_space hδ ht
        (similarityTheta_pos hq hL0 hTm0 hLT ht hy) hden_y).1, one_div_one_div]
  · dsimp only [X0, xStar, C]; rw [burgersLeftBoundary_of_pos ht, hx_eq 0 t ht]
    have hcongr : similarityXStarParametric δ q L0 Tm0 γ 0 t = similarityX0 δ q L0 Tm0 γ t := by
      simp only [similarityX0_def, stefanToBurgers_def,
        hopfColePotential_similarity_eq _ _ _ _ _ ht, similarityXStarParametric_def]
    rw [hcongr, similarityX0_eq δ q L0 Tm0 γ ht]
  · dsimp only [X1, xStar, C]
    rw [burgersRightBoundary_of_pos ht, hSim.1.hbc_S_val t ht, hC_lin t ht]
    exact similarityX1_formula hδ.ne' (similarityRoot_pos hq hL0 hTm0).ne'
      (sub_ne_zero.mpr hLT.ne') ht

/-- Variant of `theorem_4_5` assuming positivity of `similarityJacobianDenom` on `[0, 2 γ]`. -/
theorem theorem_4_5_of_denom_pos {t0 δ q L0 Tm0 : ℝ}
    (ht0 : 0 < t0) (hδ : 0 < δ) (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0)
    (hdenom_pos : ∀ y ∈ Icc 0 (2 * similarityRoot hq hL0 hTm0),
      0 < similarityJacobianDenom q L0 Tm0 (similarityRoot hq hL0 hTm0) y 1) :
    let γ := similarityRoot hq hL0 hTm0
    let S : ℝ → ℝ := similarityStefanBoundary γ
    let C := stefanCumulativeC (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t) S
    let xStar := stefanToBurgers δ C (similarityStefanTemp q L0 γ) S
    let Ψ := burgersToEvolutionPsi xStar S
    let X0 := burgersLeftBoundary xStar; let X1 := burgersRightBoundary xStar S
    IsEvolutionSourceSolutionFrom t0 δ q (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
      C Ψ X0 X1 ∧
      (∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
        xStar y t = similarityXStarParametric δ q L0 Tm0 γ y t) ∧
      (∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
        Ψ (similarityXStarParametric δ q L0 Tm0 γ y t) t =
          similarityPsiParametric δ q L0 Tm0 γ y t) ∧
      (∀ t, 0 < t → X0 t = similarityC0 q L0 Tm0 γ / (δ * Real.sqrt t)) ∧
      (∀ t, 0 < t → X1 t = similarityC1 L0 Tm0 γ / (δ * Real.sqrt t)) :=
  theorem_4_5 ht0 hδ hq hL0 hTm0 hLT
    ((similarityJacobianDenom_pos_iff hq hL0 hTm0 hLT).mp hdenom_pos)

/-- Verification of `\eqref{c41}(iii)` (`main.tex:506`) for the solution of `theorem_4_5`. -/
theorem theorem_4_5_c41_iii {δ q L0 Tm0 : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0)
    (hJac : L0 * (L0 - Tm0) * similarityRoot hq hL0 hTm0 ^ 2 < Tm0 ^ 2) :
    let γ := similarityRoot hq hL0 hTm0
    let L : ℝ → ℝ := fun t ↦ L0 * Real.sqrt t; let Tm : ℝ → ℝ := fun t ↦ Tm0 * Real.sqrt t
    let S : ℝ → ℝ := similarityStefanBoundary γ; let C := stefanCumulativeC L Tm S
    let xStar := stefanToBurgers δ C (similarityStefanTemp q L0 γ) S
    let Ψ := burgersToEvolutionPsi xStar S; let X1 := burgersRightBoundary xStar S
    ∀ t, 0 < t →
      γ / Real.sqrt t =
        Ψ (X1 t) t * deriv X1 t + deriv (fun z ↦ Ψ z t) (X1 t) / Ψ (X1 t) t ^ 2 +
          2 * δ * X1 t := by
  intro γ L Tm S C xStar Ψ X1 t ht
  have hbc := (theorem_4_5 zero_lt_one hδ hq hL0 hTm0 hLT hJac).1.hbc_iii t ht
  have hdC : deriv C t = γ * (L0 - Tm0) := by
    have hev : C =ᶠ[𝓝 t] fun τ ↦ γ * (L0 - Tm0) * τ :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun τ hτ ↦
        stefanCumulativeC_similarity_eq L0 Tm0 γ hτ.le
    rw [hev.deriv_eq]; simp
  rw [hdC, show L t - Tm t = (L0 - Tm0) * Real.sqrt t by dsimp [L, Tm]; ring] at hbc
  have hLT_ne : L0 - Tm0 ≠ 0 := sub_ne_zero.mpr hLT.ne'
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h1 : γ * (L0 - Tm0) / ((L0 - Tm0) * Real.sqrt t) = γ / Real.sqrt t := by
    field_simp [hLT_ne, hst]
  have h2 := congrArg (fun z ↦ z / ((L0 - Tm0) * Real.sqrt t)) hbc
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hLT_ne hst)] at h2; rw [← h1, h2]

private lemma similarity_stefan_uniqueness_of_sol {q L0 Tm0 γ' : ℝ}
    (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hγ' : 0 < γ')
    {T' : ℝ → ℝ → ℝ} {η₀ : ℝ → ℝ}
    (hSol : IsStefanSolution q (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
      T' (similarityStefanBoundary γ'))
    (hη₀_def : ∀ w : ℝ, η₀ w = (1 / 2) * T' (2 * w) 1)
    (hT'_scale : ∀ t, 0 < t → ∀ y ∈ Icc 0 (similarityStefanBoundary γ' t),
      T' y t = 2 * Real.sqrt t * η₀ (y / (2 * Real.sqrt t)))
    (hη₀_diff_Icc : ∀ ξ ∈ Icc 0 γ', DifferentiableAt ℝ η₀ ξ)
    (hη₀'_cont : ContinuousOn (deriv η₀) (Icc 0 γ'))
    (hη₀'_diff_Ioo : ∀ ξ ∈ Ioo 0 γ', DifferentiableAt ℝ (deriv η₀) ξ)
    (hTy_at1 : ∀ ξ ∈ Icc 0 γ', deriv (fun z ↦ T' z 1) (2 * ξ) = deriv η₀ ξ)
    (hTyy_at1 : ∀ ξ ∈ Ioo 0 γ',
      deriv (fun z ↦ deriv (fun w ↦ T' w 1) z) (2 * ξ) = (1 / 2) * deriv (deriv η₀) ξ)
    (hTt_at1 : ∀ ξ ∈ Ioo 0 γ', deriv (fun τ ↦ T' (2 * ξ) τ) 1 = η₀ ξ - ξ * deriv η₀ ξ) :
    γ' = similarityRoot hq hL0 hTm0 ∧
      ∀ t, 0 < t → ∀ y ∈ Icc 0 (similarityStefanBoundary γ' t),
        T' y t = similarityStefanTemp q L0 (similarityRoot hq hL0 hTm0) y t := by
  let S : ℝ → ℝ := similarityStefanBoundary γ'
  have hS1 : S 1 = 2 * γ' := by simp [S, similarityStefanBoundary_def, Real.sqrt_one]
  have hode : ∀ ξ ∈ Ioo 0 γ', (1 / 2) * deriv (deriv η₀) ξ + ξ * deriv η₀ ξ - η₀ ξ = 0 :=
    fun ξ hξ ↦ by
    have hp := hSol.hpde (2 * ξ) 1
      ⟨zero_lt_one, by linarith [hξ.1], by change 2 * ξ < S 1; rw [hS1]; linarith [hξ.2]⟩
    rw [hTt_at1 ξ hξ, hTyy_at1 ξ hξ] at hp; linarith
  have hη₀_on : ∀ ξ ∈ Icc 0 γ', η₀ ξ = similarityProfile (η₀ 0) (deriv η₀ 0) ξ :=
    similarityProfile_ode_uniqueness_on hγ'
      (fun x hx ↦ (hη₀_diff_Icc x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hη₀_diff_Icc x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt)
      hη₀'_cont (fun x hx ↦ (hη₀'_diff_Ioo x hx).differentiableWithinAt) hode
  set A₀ := η₀ 0; set B₀ := deriv η₀ 0
  have hderiv_Icc : ∀ ξ ∈ Icc 0 γ', deriv η₀ ξ = deriv (similarityProfile A₀ B₀) ξ := fun ξ hξ ↦
    (uniqueDiffOn_Icc hγ' ξ hξ).eq_deriv (Icc 0 γ') (hη₀_diff_Icc ξ hξ).hasDerivAt.hasDerivWithinAt
      (((by rw [deriv_similarityProfile]; exact hasDerivAt_similarityProfile A₀ B₀ ξ :
          HasDerivAt (similarityProfile A₀ B₀) (deriv (similarityProfile A₀ B₀) ξ) ξ
        ).hasDerivWithinAt).congr (fun x hx ↦ hη₀_on x hx) (hη₀_on ξ hξ))
  have hB : B₀ = -q := by
    have hf0 := hSol.hFixed_flux 1 zero_lt_one
    rw [show (0 : ℝ) = 2 * 0 by ring, hTy_at1 0 ⟨le_rfl, hγ'.le⟩,
      hderiv_Icc 0 ⟨le_rfl, hγ'.le⟩, deriv_similarityProfile_zero] at hf0; exact hf0
  have hSderiv1 : deriv (similarityStefanBoundary γ') 1 = γ' :=
    (((Real.hasDerivAt_sqrt one_ne_zero).const_mul (2 * γ')).congr_deriv
      (by simp only [Real.sqrt_one]; ring)).deriv
  have hd : Real.sqrt Real.pi * TauCeti.Real.erf γ' ≠ 0 :=
    mul_ne_zero (by positivity) (TauCeti.Real.erf_pos hγ').ne'
  have hA : A₀ = similarityStefanCoeffA q L0 γ' := by
    have hsf := hSol.hStefan_flux 1 zero_lt_one
    change -deriv (fun z ↦ T' z 1) (S 1) =
      L0 * Real.sqrt 1 * deriv (similarityStefanBoundary γ') 1 at hsf
    rw [hS1, hTy_at1 γ' ⟨hγ'.le, le_rfl⟩, hSderiv1, Real.sqrt_one,
      hderiv_Icc γ' ⟨hγ'.le, le_rfl⟩, deriv_similarityProfile, hB] at hsf
    simp only [similarityStefanCoeffA_def]; rw [eq_div_iff hd]; linarith
  have hGF : transcendentalG q L0 γ' = transcendentalF L0 Tm0 γ' := by
    have hst := hSol.hStefan_temp 1 zero_lt_one
    simp only [similarityStefanBoundary_def, Real.sqrt_one, mul_one] at hst
    have h2η : 2 * η₀ γ' = T' (2 * γ') 1 := by rw [hη₀_def γ']; ring
    rw [← h2η, hη₀_on γ' ⟨hγ'.le, le_rfl⟩, hA, hB, similarityProfile_def,
      similarityBasisPhi_def, similarityBasisPsi_def] at hst
    simp only [similarityStefanCoeffA_def] at hst
    have hmul := congrArg (fun z ↦ z * (Real.sqrt Real.pi * TauCeti.Real.erf γ') *
        Real.exp (γ' ^ 2)) hst
    have hexp : Real.exp (-γ' ^ 2) * Real.exp (γ' ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hdiv : (q - L0 * γ') / (Real.sqrt Real.pi * TauCeti.Real.erf γ') *
        (Real.exp (-γ' ^ 2) + Real.sqrt Real.pi * γ' * TauCeti.Real.erf γ') *
        (Real.sqrt Real.pi * TauCeti.Real.erf γ') =
        (q - L0 * γ') * (Real.exp (-γ' ^ 2) + Real.sqrt Real.pi * γ' * TauCeti.Real.erf γ') := by
      rw [mul_right_comm, div_mul_cancel₀ _ hd]
    rw [transcendentalG_def, transcendentalF_def]
    have halg : 2 * ((q - L0 * γ') / (Real.sqrt Real.pi * TauCeti.Real.erf γ') *
        (Real.exp (-γ' ^ 2) + Real.sqrt Real.pi * γ' * TauCeti.Real.erf γ') + -q * γ') *
        (Real.sqrt Real.pi * TauCeti.Real.erf γ') * Real.exp (γ' ^ 2) =
        2 * (q - L0 * γ') * (Real.exp (-γ' ^ 2) * Real.exp (γ' ^ 2)) -
          2 * L0 * γ' ^ 2 * Real.exp (γ' ^ 2) * Real.sqrt Real.pi * TauCeti.Real.erf γ' := by
      linear_combination 2 * Real.exp (γ' ^ 2) * hdiv
    rw [halg, hexp] at hmul; linarith
  have hγ_eq : γ' = similarityRoot hq hL0 hTm0 := similarityRoot_unique hq hL0 hTm0 hγ' hGF
  refine ⟨hγ_eq, fun t ht y hy ↦ ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hy' : y ≤ 2 * γ' * Real.sqrt t := by simpa [similarityStefanBoundary_def] using hy.2
  have hξ_mem : y / (2 * Real.sqrt t) ∈ Icc 0 γ' :=
    ⟨div_nonneg hy.1 (by positivity), (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  rw [hT'_scale t ht y hy, similarityStefanTemp_eq_profile q L0 (similarityRoot hq hL0 hTm0) y ht,
    hη₀_on _ hξ_mem, hA, hB, ← hγ_eq]

private lemma exists_interval_slice_of_Icc_4_5 {a b t : ℝ} {U : Set (ℝ × ℝ)}
    (hab : a ≤ b) (hU_open : IsOpen U) (hU_sub : ∀ x ∈ Icc a b, (x, t) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Ioo (a - r) (b + r) ⊆ (fun z : ℝ ↦ (z, t)) ⁻¹' U := by
  obtain ⟨r, hr_pos, hthick⟩ := isCompact_Icc.exists_thickening_subset_open
    (hU_open.preimage (continuous_id.prodMk continuous_const)) hU_sub
  refine ⟨r, hr_pos, fun x hx ↦ hthick (Metric.mem_thickening_iff.mpr ?_)⟩
  rcases lt_or_ge x a with hxa | hxa
  · exact ⟨a, left_mem_Icc.mpr hab, by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxa)]; linarith [hx.1]⟩
  · rcases lt_or_ge b x with hbx | hbx
    · exact ⟨b, right_mem_Icc.mpr hab, by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hbx)]; linarith [hx.2]⟩
    · exact ⟨x, ⟨hxa, hbx⟩, by simpa using hr_pos⟩

private lemma reciprocalCoordinate_cd1_of_on {Ψ : ℝ → ℝ → ℝ} {X0 X1 : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {t : ℝ} (hX_le : X0 t ≤ X1 t) (hU_open : IsOpen U)
    (hU_sub : ∀ x ∈ Icc (X0 t) (X1 t), (x, t) ∈ U)
    (hΨ_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ) U) :
    (∀ w ∈ Icc (X0 t) (X1 t), HasDerivAt (fun z ↦ reciprocalCoordinate Ψ X0 z t) (Ψ w t) w) ∧
      (∀ w ∈ Icc (X0 t) (X1 t), ContDiffAt ℝ 1 (fun z ↦ reciprocalCoordinate Ψ X0 z t) w) := by
  obtain ⟨r, _, hsub⟩ := exists_interval_slice_of_Icc_4_5 hX_le hU_open hU_sub
  have hΨ_I : ContDiffOn ℝ 1 (fun z ↦ Ψ z t) (Ioo (X0 t - r) (X1 t + r)) :=
    (hΨ_reg.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hz ↦ hsub hz)
  have huIcc_sub : ∀ u ∈ Ioo (X0 t - r) (X1 t + r),
      uIcc (X0 t) u ⊆ Ioo (X0 t - r) (X1 t + r) := fun u hu z hz ↦ by
    rw [mem_uIcc] at hz; rcases hz with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hd_on : ∀ u ∈ Ioo (X0 t - r) (X1 t + r),
      HasDerivAt (fun z ↦ reciprocalCoordinate Ψ X0 z t) (Ψ u t) u := fun u hu ↦ by
    simp only [reciprocalCoordinate_def]
    exact intervalIntegral.integral_hasDerivAt_right
      ((hΨ_I.continuousOn.mono (huIcc_sub u hu)).intervalIntegrable)
      (hΨ_I.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hΨ_I.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hu))
  have hcd_I : ContDiffOn ℝ 1 (fun z ↦ reciprocalCoordinate Ψ X0 z t)
      (Ioo (X0 t - r) (X1 t + r)) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1) from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun u hu ↦ (hd_on u hu).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), (hΨ_I.of_le bot_le).congr fun u hu ↦ (hd_on u hu).deriv⟩
  refine ⟨fun w hw ↦ hd_on w ⟨by linarith [hw.1], by linarith [hw.2]⟩, fun w hw ↦
    (hcd_I w ⟨by linarith [hw.1], by linarith [hw.2]⟩).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hw.1], by linarith [hw.2]⟩)⟩

private lemma intervalIntegrable_cont_slice {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {a b t : ℝ}
    (hab : a ≤ b) (hU_open : IsOpen U) (hU_sub : ∀ y ∈ Icc a b, (y, t) ∈ U)
    (hf_reg : ContDiffOn ℝ 2 (Function.uncurry f) U) :
    (ContinuousOn (fun u ↦ f u t) (Icc a b)) ∧
      (∀ u ∈ Icc a b, StronglyMeasurableAtFilter (fun w ↦ f w t) (𝓝 u)) ∧
      (∀ u ∈ Icc a b, ContinuousAt (fun w ↦ f w t) u) := by
  obtain ⟨r, _, hsub⟩ := exists_interval_slice_of_Icc_4_5 hab hU_open hU_sub
  have hf_I : ContinuousOn (fun z ↦ f z t) (Ioo (a - r) (b + r)) :=
    hf_reg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hz ↦ hsub hz)
  refine ⟨hf_I.mono fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    fun u hu ↦ hf_I.stronglyMeasurableAtFilter isOpen_Ioo u ⟨by linarith [hu.1],
      by linarith [hu.2]⟩,
    fun u hu ↦ hf_I.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [hu.1], by linarith [hu.2]⟩)⟩

private lemma intervalIntegrable_evolutionSourceAux_similarity_of_on
    {t0 δ L0 Tm0 γ' : ℝ} (ht0 : 0 < t0) (hL0 : 0 < L0)
    {Ψ' : ℝ → ℝ → ℝ} {X0' X1' : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hC_pos : ∀ t, 0 < t → 0 < stefanCumulativeC (fun τ ↦ L0 * Real.sqrt τ)
      (fun τ ↦ Tm0 * Real.sqrt τ) (similarityStefanBoundary γ') t)
    (hX_lt : ∀ t, 0 < t → X0' t < X1' t)
    (hX0_diff : ∀ t, 0 < t → DifferentiableAt ℝ X0' t)
    (hX1_diff : ∀ t, 0 < t → DifferentiableAt ℝ X1' t)
    (hU_sub : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0' t) (X1' t), (xStarVal, t) ∈ U)
    (hΨ'_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ') U)
    (hΨ'_pos : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0' t) (X1' t), 0 < Ψ' xStarVal t) :
    ∀ t, 0 < t →
      IntervalIntegrable (evolutionSourceAux δ (fun τ ↦ L0 * Real.sqrt τ)
        (fun τ ↦ Tm0 * Real.sqrt τ)
        (stefanCumulativeC (fun τ ↦ L0 * Real.sqrt τ) (fun τ ↦ Tm0 * Real.sqrt τ)
          (similarityStefanBoundary γ')) Ψ' X0' X1') volume t0 t := by
  let L : ℝ → ℝ := fun τ ↦ L0 * Real.sqrt τ
  let Tm : ℝ → ℝ := fun τ ↦ Tm0 * Real.sqrt τ
  let C' : ℝ → ℝ := stefanCumulativeC L Tm (similarityStefanBoundary γ')
  have hL_cont : ContinuousOn L (Ioi (0 : ℝ)) :=
    continuousOn_const.mul Real.continuous_sqrt.continuousOn
  have hL_ne : ∀ τ ∈ Ioi (0 : ℝ), L τ ≠ 0 :=
    fun τ (hτ : 0 < τ) ↦ mul_ne_zero hL0.ne' (Real.sqrt_pos.mpr hτ).ne'
  have hTm_cont : ContinuousOn Tm (Ioi (0 : ℝ)) :=
    continuousOn_const.mul Real.continuous_sqrt.continuousOn
  have hC_cont : ContinuousOn C' (Ioi (0 : ℝ)) :=
    (continuousOn_const.mul continuousOn_id :
      ContinuousOn (fun τ : ℝ ↦ (γ' * (L0 - Tm0)) * τ) (Ioi (0 : ℝ))).congr
      fun τ (hτ : 0 < τ) ↦ stefanCumulativeC_similarity_eq L0 Tm0 γ' hτ.le
  have hC_ne : ∀ τ ∈ Ioi (0 : ℝ), C' τ ≠ 0 := fun τ (hτ : 0 < τ) ↦ (hC_pos τ hτ).ne'
  have hX0_cont : ContinuousOn X0' (Ioi (0 : ℝ)) :=
    fun τ (hτ : 0 < τ) ↦ (hX0_diff τ hτ).continuousAt.continuousWithinAt
  have hX1_cont : ContinuousOn X1' (Ioi (0 : ℝ)) :=
    fun τ (hτ : 0 < τ) ↦ (hX1_diff τ hτ).continuousAt.continuousWithinAt
  have hΨ0_cont : ContinuousOn (fun τ ↦ Ψ' (X0' τ) τ) (Ioi (0 : ℝ)) :=
    hΨ'_reg.continuousOn.comp (hX0_cont.prodMk continuousOn_id) fun τ (hτ : 0 < τ) ↦
      hU_sub τ hτ (X0' τ) (left_mem_Icc.mpr (hX_lt τ hτ).le)
  have hΨ1_cont : ContinuousOn (fun τ ↦ Ψ' (X1' τ) τ) (Ioi (0 : ℝ)) :=
    hΨ'_reg.continuousOn.comp (hX1_cont.prodMk continuousOn_id) fun τ (hτ : 0 < τ) ↦
      hU_sub τ hτ (X1' τ) (right_mem_Icc.mpr (hX_lt τ hτ).le)
  have hΨ0_ne : ∀ τ ∈ Ioi (0 : ℝ), Ψ' (X0' τ) τ ≠ 0 :=
    fun τ (hτ : 0 < τ) ↦ (hΨ'_pos τ hτ (X0' τ) (left_mem_Icc.mpr (hX_lt τ hτ).le)).ne'
  have hΨ1_ne : ∀ τ ∈ Ioi (0 : ℝ), Ψ' (X1' τ) τ ≠ 0 :=
    fun τ (hτ : 0 < τ) ↦ (hΨ'_pos τ hτ (X1' τ) (right_mem_Icc.mpr (hX_lt τ hτ).le)).ne'
  have ht1 : ContinuousOn (fun τ ↦ -(Tm τ ^ 3 / (L τ * C' τ ^ 2))) (Ioi (0 : ℝ)) :=
    ((hTm_cont.pow 3).div (hL_cont.mul (hC_cont.pow 2))
      fun τ hτ ↦ mul_ne_zero (hL_ne τ hτ) (pow_ne_zero 2 (hC_ne τ hτ))).neg
  have ht2 : ContinuousOn (fun τ ↦ δ * (Tm τ / L τ) * (1 / Ψ' (X1' τ) τ)) (Ioi (0 : ℝ)) :=
    (continuousOn_const.mul (hTm_cont.div hL_cont hL_ne)).mul
      (continuousOn_const.div hΨ1_cont hΨ1_ne)
  have ht3 : ContinuousOn (fun τ ↦ δ / Ψ' (X1' τ) τ) (Ioi (0 : ℝ)) :=
    continuousOn_const.div hΨ1_cont hΨ1_ne
  have ht4 : ContinuousOn (fun τ ↦ Tm τ ^ 2 / C' τ ^ 2) (Ioi (0 : ℝ)) :=
    (hTm_cont.pow 2).div (hC_cont.pow 2) fun τ hτ ↦ pow_ne_zero 2 (hC_ne τ hτ)
  have ht5 : ContinuousOn (fun τ ↦ δ / Ψ' (X0' τ) τ) (Ioi (0 : ℝ)) :=
    continuousOn_const.div hΨ0_cont hΨ0_ne
  have ht6 : ContinuousOn (fun τ ↦ δ ^ 2 * X0' τ ^ 2) (Ioi (0 : ℝ)) :=
    continuousOn_const.mul (hX0_cont.pow 2)
  have hH_cont : ContinuousOn (evolutionSourceAux δ L Tm C' Ψ' X0' X1') (Ioi (0 : ℝ)) :=
    ((((ht1.add ht2).sub ht3).add ht4).add ht5).sub ht6
  intro t ht
  exact (hH_cont.mono fun τ (hτ : τ ∈ uIcc t0 t) ↦
    lt_of_lt_of_le (lt_min ht0 ht) hτ.1).intervalIntegrable

/-- Uniqueness of `(Ψ, X0*, X1*)` in the reciprocal similarity class (`Theorem 4.5`) on an open
neighborhood `U` of `{(x*, t) | 0 < t ∧ X0'(t) ≤ x* ≤ X1'(t)}`: any basepoint-`t0` (`t0 > 0`)
`C^2` evolution solution `(Ψ', X0', X1')` with `Ψ' > 0`, reciprocal moving boundary
`S' = similarityStefanBoundary γ'`, and self-similar recovered Stefan temperature
`T'(y, t) = 2 √t η(y / (2 √t))` coincides with the explicit parametric solution of
`theorem_4_5`. -/
theorem theorem_4_5_uniqueness_on {t0 δ q L0 Tm0 γ' : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0) (hγ' : 0 < γ')
    {η : ℝ → ℝ} {Ψ' : ℝ → ℝ → ℝ} {X0' X1' : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hEvol : IsEvolutionSourceSolutionFrom t0 δ q
      (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
      (stefanCumulativeC (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
        (similarityStefanBoundary γ')) Ψ' X0' X1')
    (hU_open : IsOpen U)
    (hU_sub : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0' t) (X1' t), (xStarVal, t) ∈ U)
    (hΨ'_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ') U)
    (hΨ'_pos : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0' t) (X1' t), 0 < Ψ' xStarVal t)
    (hS'_eq : evolutionInvBoundaryS Ψ' X0' X1' = similarityStefanBoundary γ')
    (hT'_sim : ∀ t, 0 < t → ∀ y ∈ Icc 0 (similarityStefanBoundary γ' t),
      burgersToStefan δ
        (stefanCumulativeC (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
          (similarityStefanBoundary γ'))
        (evolutionToBurgers Ψ' X0' X1') (similarityStefanBoundary γ') y t =
        2 * Real.sqrt t * η (y / (2 * Real.sqrt t))) :
    let γ := similarityRoot hq hL0 hTm0
    γ' = γ ∧
      (∀ t, 0 < t → ∀ y ∈ Icc 0 (similarityStefanBoundary γ t),
        Ψ' (similarityXStarParametric δ q L0 Tm0 γ y t) t =
          similarityPsiParametric δ q L0 Tm0 γ y t) ∧
      (∀ t, 0 < t → X0' t = similarityC0 q L0 Tm0 γ / (δ * Real.sqrt t)) ∧
      (∀ t, 0 < t → X1' t = similarityC1 L0 Tm0 γ / (δ * Real.sqrt t)) := by
  intro γ
  let L : ℝ → ℝ := fun t ↦ L0 * Real.sqrt t; let Tm : ℝ → ℝ := fun t ↦ Tm0 * Real.sqrt t
  let S' : ℝ → ℝ := similarityStefanBoundary γ'; let C' := stefanCumulativeC L Tm S'
  let xStar' := evolutionToBurgers Ψ' X0' X1'; let T' := burgersToStefan δ C' xStar' S'
  have hL_ne : ∀ t, 0 < t → L t ≠ 0 := fun t ht ↦ mul_ne_zero hL0.ne' (Real.sqrt_pos.mpr ht).ne'
  have hH_int : ∀ t, 0 < t →
      IntervalIntegrable (evolutionSourceAux δ L Tm C' Ψ' X0' X1') volume t0 t :=
    intervalIntegrable_evolutionSourceAux_similarity_of_on hEvol.ht0 hL0 hEvol.hC_pos
      hEvol.hX_lt hEvol.hX0_diff hEvol.hX1_diff hU_sub hΨ'_reg hΨ'_pos
  have hBurgers : IsBurgersMovingBoundarySolution δ q L Tm C' xStar' S' := by
    have hb := theorem_3_2_on hEvol hU_open hU_sub hΨ'_reg hΨ'_pos hL_ne
      (stefanCumulativeC_zero L Tm S') hH_int
    rwa [hS'_eq] at hb
  obtain ⟨V, hV_open, hV_sub_inv, hx'_reg⟩ :=
    contDiffOn_evolutionToBurgers_of_on hEvol hU_open hU_sub hΨ'_reg hΨ'_pos
  have hV_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S' t), (y, t) ∈ V := fun t ht y hy ↦
    hV_sub_inv t ht y (by rwa [hS'_eq])
  have hStefan' : IsStefanSolution q L Tm T' S' :=
    burgers_to_stefan_on hBurgers hV_open hV_sub hx'_reg
  have hS'1 : S' 1 = 2 * γ' := by simp [S', similarityStefanBoundary_def, Real.sqrt_one]
  have hmem_Icc : ∀ ξ ∈ Icc 0 γ', 2 * ξ ∈ Icc 0 (S' 1) := fun ξ hξ ↦ by
    rw [hS'1]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  let η₀ : ℝ → ℝ := fun ξ ↦ (1 / 2) * T' (2 * ξ) 1
  have hη₀_eq_η : ∀ ξ ∈ Icc 0 γ', η₀ ξ = η ξ := fun ξ hξ ↦ by
    have h1 := hT'_sim 1 zero_lt_one (2 * ξ) (hmem_Icc ξ hξ)
    simp only [Real.sqrt_one, mul_one, show 2 * ξ / 2 = ξ by ring] at h1
    change (1 / 2) * T' (2 * ξ) 1 = η ξ; change T' (2 * ξ) 1 = 2 * η ξ at h1; rw [h1]; ring
  have hT'_eq_η₀ : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S' t),
      T' y t = 2 * Real.sqrt t * η₀ (y / (2 * Real.sqrt t)) := fun t ht y hy ↦ by
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hy2 : y ≤ 2 * γ' * Real.sqrt t := by simpa [S', similarityStefanBoundary_def] using hy.2
    rw [hη₀_eq_η _ ⟨div_nonneg hy.1 (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩]
    exact hT'_sim t ht y hy
  have hη₀_diff_Icc : ∀ ξ ∈ Icc 0 γ', DifferentiableAt ℝ η₀ ξ := fun ξ hξ ↦
    ((hStefan'.hTy_diff 1 zero_lt_one (2 * ξ) (hmem_Icc ξ hξ)).comp ξ
      (differentiable_id.const_mul 2 ξ)).const_mul (1 / 2)
  have hTy_at1 : ∀ ξ ∈ Icc 0 γ', deriv (fun z ↦ T' z 1) (2 * ξ) = deriv η₀ ξ := fun ξ hξ ↦ by
    have h2 := ((hStefan'.hTy_diff 1 zero_lt_one (2 * ξ) (hmem_Icc ξ hξ)).hasDerivAt.comp ξ
      (by simpa using (hasDerivAt_id ξ).const_mul 2)).const_mul (1 / 2 : ℝ)
    change HasDerivAt η₀ _ ξ at h2; rw [h2.deriv]; ring
  have hη₀'_cont : ContinuousOn (deriv η₀) (Icc 0 γ') := by
    obtain ⟨r, _, hsub⟩ := exists_interval_slice_of_Icc_4_5 (hStefan'.hS_pos 1 zero_lt_one).le
      hV_open (fun u hu ↦ hV_sub 1 zero_lt_one u hu)
    have hx'_I : ContDiffOn ℝ 2 (fun z ↦ xStar' z 1) (Ioo (0 - r) (S' 1 + r)) :=
      hx'_reg.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz ↦ hsub hz)
    have hT'_I : ContinuousOn (fun z ↦ deriv (fun w ↦ T' w 1) z) (Icc 0 (S' 1)) := by
      have hx_c := (hx'_I.of_le one_le_two).continuousOn
      have hderiv_c : ContinuousOn (fun z ↦ deriv (fun w ↦ xStar' w 1) z) (Ioo (0 - r) (S' 1 +
        r)) :=
        ((hx'_I.continuousOn_fderivWithin isOpen_Ioo.uniqueDiffOn
          one_le_two).clm_apply continuousOn_const).congr fun z hz ↦ by
          dsimp only [ContinuousLinearMap.comp_apply]
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffOn z hz)
            ((hx'_I.differentiableOn two_ne_zero z hz).differentiableAt (isOpen_Ioo.mem_nhds hz)),
            fderiv_apply_one_eq_deriv]
      have hT'_eq : EqOn (fun z ↦ deriv (fun w ↦ T' w 1) z)
          (fun z ↦ δ * C' 1 * Real.exp (-δ * ∫ σ in S' 1..z, xStar' σ 1) *
            (deriv (fun w ↦ xStar' w 1) z - δ * xStar' z 1 ^ 2)) (Icc 0 (S' 1)) := fun z hz ↦ by
        have hz_I : z ∈ Ioo (0 - r) (S' 1 + r) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hdx : HasDerivAt (fun w ↦ xStar' w 1) (deriv (fun w ↦ xStar' w 1) z) z :=
          ((hx'_I.differentiableOn two_ne_zero z hz_I).differentiableAt
            (isOpen_Ioo.mem_nhds hz_I)).hasDerivAt
        have hint : HasDerivAt (fun w ↦ ∫ σ in S' 1..w, xStar' σ 1) (xStar' z 1) z :=
          intervalIntegral.integral_hasDerivAt_right ((hx_c.mono (by
            rw [uIcc_of_ge hz.2]; exact fun u hu ↦ ⟨by linarith [hz.1, hu.1], by linarith [hu.2]⟩)
            ).intervalIntegrable) (hx_c.stronglyMeasurableAtFilter isOpen_Ioo z hz_I)
            (hx_c.continuousAt (isOpen_Ioo.mem_nhds hz_I))
        exact (((hdx.const_mul (δ * C' 1)).mul
          ((hint.const_mul (-δ)).exp)).congr_deriv (by ring)).deriv
      refine ContinuousOn.congr ?_ hT'_eq
      have h0S : uIcc (0 : ℝ) (S' 1) = Icc 0 (S' 1) := uIcc_of_le (hStefan'.hS_pos 1 zero_lt_one).le
      have hint_c : ContinuousOn (fun z ↦ ∫ σ in S' 1..z, xStar' σ 1) (Icc 0 (S' 1)) := by
        have hint0 := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
          (a := S' 1) (b₁ := 0) (b₂ := S' 1)
          ((hx_c.mono (fun z (hz : z ∈ uIcc (0 : ℝ) (S' 1)) ↦ by
            rw [h0S] at hz; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)).intervalIntegrable)
          (by rw [h0S]; exact right_mem_Icc.mpr (hStefan'.hS_pos 1 zero_lt_one).le)
        rwa [h0S] at hint0
      have hsub_I : Icc 0 (S' 1) ⊆ Ioo (0 - r) (S' 1 + r) := fun z hz ↦
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hint_c))).mul
        ((hderiv_c.mono hsub_I).sub (continuousOn_const.mul ((hx_c.mono hsub_I).pow 2)))
    exact (hT'_I.comp (continuous_const.mul continuous_id).continuousOn
      fun ξ hξ ↦ hmem_Icc ξ hξ).congr fun ξ hξ ↦ (hTy_at1 ξ hξ).symm
  have hcongr_Ty : ∀ ξ ∈ Ioo 0 γ',
      (fun z ↦ deriv (fun w ↦ T' w 1) z) =ᶠ[𝓝 (2 * ξ)] fun z ↦ deriv η₀ (z / 2) := fun ξ hξ ↦ by
    have hy_mem : 2 * ξ ∈ Ioo 0 (S' 1) := by
      rw [hS'1]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    filter_upwards [Ioo_mem_nhds hy_mem.1 hy_mem.2] with z hz
    rw [hS'1] at hz; have h2z : 2 * (z / 2) = z := by ring
    simpa [h2z] using hTy_at1 (z / 2) ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hη₀'_diff_Ioo : ∀ ξ ∈ Ioo 0 γ', DifferentiableAt ℝ (deriv η₀) ξ := fun ξ hξ ↦ by
    have hy_mem : 2 * ξ ∈ Ioo 0 (S' 1) := by
      rw [hS'1]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hhalf_diff := (hStefan'.hTyy_diff 1 zero_lt_one (2 * ξ) hy_mem).congr_of_eventuallyEq
      (hcongr_Ty ξ hξ).symm
    have heq : deriv η₀ = fun w : ℝ ↦ deriv η₀ ((2 * w) / 2) := by ext w; ring_nf
    rw [heq]; exact hhalf_diff.comp ξ (differentiable_id.const_mul 2 ξ)
  have hTyy_at1 : ∀ ξ ∈ Ioo 0 γ',
      deriv (fun z ↦ deriv (fun w ↦ T' w 1) z) (2 * ξ) = (1 / 2) * deriv (deriv η₀) ξ :=
        fun ξ hξ ↦ by
    rw [(hcongr_Ty ξ hξ).deriv_eq]
    have hη'_at : HasDerivAt (deriv η₀) (deriv (deriv η₀) ξ) ((2 * ξ) / 2) := by
      rw [show (2 * ξ) / 2 = ξ by ring]; exact (hη₀'_diff_Ioo ξ hξ).hasDerivAt
    exact ((hη'_at.comp (2 * ξ) ((hasDerivAt_id (2 * ξ)).div_const 2)).congr_deriv
      (mul_comm _ _)).deriv
  have hTt_at1 : ∀ ξ ∈ Ioo 0 γ', deriv (fun τ ↦ T' (2 * ξ) τ) 1 = η₀ ξ - ξ * deriv η₀ ξ :=
      fun ξ hξ ↦ by
    have hev : (fun τ ↦ T' (2 * ξ) τ) =ᶠ[𝓝 1]
        fun τ ↦ 2 * Real.sqrt τ * η₀ (2 * ξ / (2 * Real.sqrt τ)) := by
      have hratio : ContinuousAt (fun τ ↦ (2 * ξ) / (2 * Real.sqrt τ)) 1 :=
        continuousAt_const.div (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
          (by norm_num [Real.sqrt_one])
      filter_upwards [Ioi_mem_nhds zero_lt_one,
        hratio.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa [Real.sqrt_one] using hξ))]
        with τ hτ hmem
      have hst : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
      have h2 : (2 * ξ) / (2 * Real.sqrt τ) < γ' := hmem.2; rw [div_lt_iff₀ (by positivity)] at h2
      exact hT'_eq_η₀ τ hτ (2 * ξ) ⟨by linarith [hξ.1], by
        change 2 * ξ ≤ S' τ; dsimp only [S', similarityStefanBoundary_def]; linarith⟩
    rw [hev.deriv_eq]
    have hsqrt : HasDerivAt Real.sqrt (1 / 2) 1 := by
      simpa [Real.sqrt_one] using Real.hasDerivAt_sqrt one_ne_zero
    have h1 : HasDerivAt (fun τ ↦ 2 * Real.sqrt τ) 1 1 := (hsqrt.const_mul 2).congr_deriv (by ring)
    have hinv : HasDerivAt (fun τ ↦ (2 * Real.sqrt τ)⁻¹) (-(1 : ℝ) / 4) 1 :=
      (h1.inv (by norm_num [Real.sqrt_one])).congr_deriv (by norm_num [Real.sqrt_one])
    have harg : HasDerivAt (fun τ ↦ (2 * ξ) / (2 * Real.sqrt τ)) (-(ξ / 2)) 1 :=
      (hinv.const_mul (2 * ξ)).congr_deriv (by ring)
    have hη_at : HasDerivAt η₀ (deriv η₀ ξ) ((2 * ξ) / (2 * Real.sqrt 1)) := by
      simpa [Real.sqrt_one] using (hη₀_diff_Icc ξ ⟨hξ.1.le, hξ.2.le⟩).hasDerivAt
    have hmul := h1.fun_mul (hη_at.comp 1 harg)
    change HasDerivAt (fun τ ↦ 2 * Real.sqrt τ * η₀ (2 * ξ / (2 * Real.sqrt τ))) _ 1 at hmul
    rw [hmul.deriv]; dsimp only [Function.comp_apply]
    simp only [Real.sqrt_one, show 2 * ξ / (2 * 1) = ξ by ring]; ring
  obtain ⟨hγ_eq, hT_eq⟩ := similarity_stefan_uniqueness_of_sol hq hL0 hTm0 hγ' hStefan'
    (fun _ ↦ rfl) hT'_eq_η₀ hη₀_diff_Icc hη₀'_cont hη₀'_diff_Ioo hTy_at1 hTyy_at1 hTt_at1
  let S : ℝ → ℝ := similarityStefanBoundary γ; let C := stefanCumulativeC L Tm S
  have hS_eq : S' = S := by dsimp [S', S]; rw [hγ_eq]
  have hC_eq : C' = C := by dsimp [C', C]; rw [hS_eq]
  have hC_lin : ∀ t, 0 < t → C t = γ * (L0 - Tm0) * t :=
    fun _ ht ↦ stefanCumulativeC_similarity_eq L0 Tm0 γ ht.le
  have hΦ_pos : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
      0 < hopfColePotential C (similarityStefanTemp q L0 γ) S y t := fun t ht y hy ↦ by
    rw [hopfColePotential_def, hC_lin t ht, ← hopfColePotential_def,
      hopfColePotential_similarity_eq q L0 Tm0 γ y ht]
    exact similarityTheta_pos hq hL0 hTm0 hLT ht hy
  have hx_param : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
      xStar' y t = similarityXStarParametric δ q L0 Tm0 γ y t := fun t ht y hy ↦ by
    have hy' : y ∈ Icc 0 (S' t) := by rwa [hS_eq]
    obtain ⟨hx'_cont, hx'_meas, hx'_cat⟩ :=
      intervalIntegrable_cont_slice (hStefan'.hS_pos t ht).le hV_open (hV_sub t ht) hx'_reg
    have hsub : uIcc (S' t) y ⊆ Icc 0 (S' t) := by
      rw [uIcc_of_ge hy'.2]; exact fun u hu ↦ ⟨hy.1.trans hu.1, hu.2⟩
    have hright_inv := stefanToBurgers_burgersToStefan hδ (hBurgers.hC_pos t ht)
      (hx'_cont.mono hsub) (fun u hu ↦ hx'_meas u (hsub hu)) (fun u hu ↦ hx'_cat u (hsub hu))
    change stefanToBurgers δ C' T' S' y t = xStar' y t at hright_inv
    rw [← hright_inv, hC_eq, hS_eq, stefanToBurgers_def, hopfColePotential_def, hC_lin t ht]
    have hint_eq : ∫ u in S t..y, T' u t = ∫ u in S t..y, similarityStefanTemp q L0 γ u t :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_ge hy.2] at hu
        exact hT_eq t ht u (by change u ∈ Icc 0 (S' t); rw [hS_eq]; exact ⟨hy.1.trans hu.1, hu.2⟩)
    rw [hint_eq, hT_eq t ht y hy', ← hopfColePotential_def, ← stefanToBurgers_def,
      stefanToBurgers_similarity_eq δ q L0 Tm0 γ y ht]
  have hrec_info : ∀ t, 0 < t →
      (∀ w ∈ Icc (X0' t) (X1' t),
        HasDerivAt (fun z ↦ reciprocalCoordinate Ψ' X0' z t) (Ψ' w t) w) ∧
      (∀ w ∈ Icc (X0' t) (X1' t), ContDiffAt ℝ 1 (fun z ↦ reciprocalCoordinate Ψ' X0' z t) w) ∧
      (∀ w ∈ Icc (X0' t) (X1' t),
        0 < deriv (fun z ↦ reciprocalCoordinate Ψ' X0' z t) w) := fun t ht ↦ by
    obtain ⟨hd, hcd⟩ := reciprocalCoordinate_cd1_of_on (hEvol.hX_lt t ht).le hU_open
      (hU_sub t ht) hΨ'_reg
    exact ⟨hd, hcd, fun w hw ↦ by rw [(hd w hw).deriv]; exact hΨ'_pos t ht w hw⟩
  have hx'_zero : ∀ t, 0 < t → xStar' 0 t = X0' t := fun t ht ↦ by
    simp only [xStar', evolutionToBurgers_def]
    rw [← (by simp : reciprocalCoordinate Ψ' X0' (X0' t) t = 0)]
    exact spatialInvOn_left_inv (hrec_info t ht).2.2 (left_mem_Icc.mpr (hEvol.hX_lt t ht).le)
  have hS_pos : ∀ t, 0 < t → 0 < S t := fun t ht ↦ by
    simp only [S, similarityStefanBoundary_def]
    exact mul_pos (mul_pos (by norm_num) (similarityRoot_pos hq hL0 hTm0)) (Real.sqrt_pos.mpr ht)
  refine ⟨hγ_eq, fun t ht y hy ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hd_rec, hcd_rec, hrec_pos⟩ := hrec_info t ht
    have hy_rec : y ∈ Icc (reciprocalCoordinate Ψ' X0' (X0' t) t)
        (reciprocalCoordinate Ψ' X0' (X1' t) t) := by
      have h1 : evolutionInvBoundaryS Ψ' X0' X1' t = S t := by rw [hS'_eq]; exact congrFun hS_eq t
      rwa [reciprocalCoordinate_left, ← reciprocalBoundaryS_eq_reciprocalCoordinate,
        ← evolutionInvBoundaryS_of_pos ht, h1]
    have hd_inv := hasDerivAt_spatialInvOn_space_of_at (hEvol.hX_lt t ht).le hcd_rec hrec_pos hy_rec
    obtain ⟨hx_mem, _⟩ := spatialInvOn_mem_and_apply (hEvol.hX_lt t ht).le hrec_pos hy_rec
    have hd_rec_val : deriv (fun z ↦ reciprocalCoordinate Ψ' X0' z t) (xStar' y t) =
        Ψ' (xStar' y t) t := (hd_rec (xStar' y t) hx_mem).deriv
    change HasDerivAt (fun z ↦ xStar' z t)
      (1 / deriv (fun z ↦ reciprocalCoordinate Ψ' X0' z t) (xStar' y t)) y at hd_inv
    rw [hd_rec_val, hx_param t ht y hy] at hd_inv
    have hT_cont : Continuous (fun u ↦ similarityStefanTemp q L0 γ u t) :=
      continuous_iff_continuousAt.mpr fun u ↦
        (hasDerivAt_similarityStefanTemp_y q L0 γ u ht).continuousAt
    have hd_T := (hasDerivAt_similarityStefanTemp_y q L0 γ y ht).differentiableAt.hasDerivAt
    have hd_Φ : HasDerivAt (fun z ↦ hopfColePotential C (similarityStefanTemp q L0 γ) S z t)
        (-similarityStefanTemp q L0 γ y t) y := by
      simp only [hopfColePotential_def]
      exact ((hasDerivAt_const y (C t)).sub
        (intervalIntegral.integral_hasDerivAt_right (hT_cont.intervalIntegrable (S t) y)
          (hT_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hT_cont.continuousAt)).congr_deriv
        (by ring)
    have hd_quot := hd_T.div (hd_Φ.const_mul δ) (mul_ne_zero hδ.ne' (hΦ_pos t ht y hy).ne')
    have hcongr_w : EqOn (fun z ↦ xStar' z t)
        (fun z ↦ stefanToBurgers δ C (similarityStefanTemp q L0 γ) S z t) (Icc 0 (S t)) :=
      fun z hz ↦ by
        dsimp only; rw [hx_param t ht z hz, ← stefanToBurgers_similarity_eq δ q L0 Tm0 γ z ht,
          stefanToBurgers_def, hopfColePotential_def, ← hC_lin t ht, ← hopfColePotential_def,
          ← stefanToBurgers_def]
    have h_eq := (uniqueDiffOn_Icc (hS_pos t ht) y hy).eq_deriv (Icc 0 (S t))
      hd_inv.hasDerivWithinAt (hd_quot.hasDerivWithinAt.congr hcongr_w (hcongr_w hy))
    have hΦ_eq_t : hopfColePotential C (similarityStefanTemp q L0 γ) S y t =
        similarityTheta q L0 Tm0 γ y t := by
      rw [hopfColePotential_def, hC_lin t ht, ← hopfColePotential_def,
        hopfColePotential_similarity_eq q L0 Tm0 γ y ht]
    have hrhs_eq : (deriv (fun z ↦ similarityStefanTemp q L0 γ z t) y *
          (δ * hopfColePotential C (similarityStefanTemp q L0 γ) S y t) -
          similarityStefanTemp q L0 γ y t * (δ * -similarityStefanTemp q L0 γ y t)) /
          (δ * hopfColePotential C (similarityStefanTemp q L0 γ) S y t) ^ 2 =
          1 / similarityPsiParametric δ q L0 Tm0 γ y t := by
      rw [hΦ_eq_t]; simp only [similarityPsiParametric_def]
      field_simp [hδ.ne', (similarityTheta_pos hq hL0 hTm0 hLT ht hy).ne']; ring
    rw [hrhs_eq] at h_eq; exact inv_injective (by simpa [one_div] using h_eq)
  · rw [← hx'_zero t ht, hx_param t ht 0 (left_mem_Icc.mpr (hS_pos t ht).le)]
    have hcongr : similarityXStarParametric δ q L0 Tm0 γ 0 t = similarityX0 δ q L0 Tm0 γ t := by
      simp only [similarityX0_def, stefanToBurgers_def,
        hopfColePotential_similarity_eq _ _ _ _ _ ht, similarityXStarParametric_def]
    rw [hcongr, similarityX0_eq δ q L0 Tm0 γ ht]
  · rw [hEvol.hX1_eq t ht]; change Tm t / (δ * C' t) = _; rw [hC_eq, hC_lin t ht]
    exact similarityX1_formula hδ.ne' (similarityRoot_pos hq hL0 hTm0).ne'
      (sub_ne_zero.mpr hLT.ne') ht

/-- Upper-half-plane specialization of `theorem_4_5_uniqueness_on`. -/
theorem theorem_4_5_uniqueness {t0 δ q L0 Tm0 γ' : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0) (hγ' : 0 < γ')
    {η : ℝ → ℝ} {Ψ' : ℝ → ℝ → ℝ} {X0' X1' : ℝ → ℝ}
    (hEvol : IsEvolutionSourceSolutionFrom t0 δ q
      (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
      (stefanCumulativeC (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
        (similarityStefanBoundary γ')) Ψ' X0' X1')
    (hΨ'_reg : ContDiffOn ℝ 2 (Function.uncurry Ψ') {p : ℝ × ℝ | 0 < p.2})
    (hΨ'_pos : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0' t) (X1' t), 0 < Ψ' xStarVal t)
    (hS'_eq : evolutionInvBoundaryS Ψ' X0' X1' = similarityStefanBoundary γ')
    (hT'_sim : ∀ t, 0 < t → ∀ y ∈ Icc 0 (similarityStefanBoundary γ' t),
      burgersToStefan δ
        (stefanCumulativeC (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t)
          (similarityStefanBoundary γ'))
        (evolutionToBurgers Ψ' X0' X1') (similarityStefanBoundary γ') y t =
        2 * Real.sqrt t * η (y / (2 * Real.sqrt t))) :
    let γ := similarityRoot hq hL0 hTm0
    γ' = γ ∧
      (∀ t, 0 < t → ∀ y ∈ Icc 0 (similarityStefanBoundary γ t),
        Ψ' (similarityXStarParametric δ q L0 Tm0 γ y t) t =
          similarityPsiParametric δ q L0 Tm0 γ y t) ∧
      (∀ t, 0 < t → X0' t = similarityC0 q L0 Tm0 γ / (δ * Real.sqrt t)) ∧
      (∀ t, 0 < t → X1' t = similarityC1 L0 Tm0 γ / (δ * Real.sqrt t)) :=
  theorem_4_5_uniqueness_on hδ hq hL0 hTm0 hLT hγ' hEvol
    (isOpen_lt continuous_const continuous_snd) (fun _ ht _ _ ↦ ht) hΨ'_reg hΨ'_pos
    hS'_eq hT'_sim

end Papers.arxiv_2207_08907
