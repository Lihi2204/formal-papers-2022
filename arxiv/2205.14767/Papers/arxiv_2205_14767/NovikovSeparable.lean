module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14767.NovikovSimilarity
public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Separable Solutions of Novikov's Equation ($\alpha = 0$) and Bessel Quadrature

This module formalizes the final part of Section 3.3 (separable $\alpha = 0$ scaling similarity
solutions and Theorem 3.11) of L. E. Barnes, A. N. W. Hone, M. Senthilvelan, and S. Stalin,
*Similarity reductions of peakon equations: integrable cubic equations* (`arXiv:2205.14767v1`),
under standard Lean axioms:
1. Singular $\alpha = 0$ branch $R_\sigma(Z) = \sigma \sqrt{Z / 3}$ ($\sigma = \pm 1$), vanishing
   of the first integral and of both numerator and denominator of the second-order $R$-ODE, and
   reduction of the second Sawada–Kotera equation to the second-order $Q$-ODE.
2. Reduction of the second-order $Q$-ODE via $v_+ = -\frac{1}{2} Q_Z / Q + 1 / Q$ to a Riccati
   equation coupled with the inhomogeneous linear $Q$-ODE $\frac{1}{2} Q_Z + v Q = 1$, and
   Cole–Hopf transformation $v = -(\log \psi)_Z$ to a linear Schrödinger equation.
3. Change of variables $\psi(Z) = Z^{1/2} \phi(\eta)$ ($\eta = 4 (Z / 3)^{3/4}$) to the order-0
   Bessel ($\sigma = -1$, `Real.besselJ 0`, `Real.besselY 0`) and modified Bessel ($\sigma = 1$,
   `Real.besselI 0`, `Real.besselK 0`) equations, Wronskian non-degeneracy, and positivity.
4. Quadrature $Q(Z) = 2 \psi(Z)^2 \big(\int_{Z_0}^Z \psi(s)^{-2}\,\mathrm{d}s + C\big)$,
   projective scale invariance, Theorem 3.11 for all $\sigma, \varepsilon \in \{-1, 1\}$, smooth
   local-inverse bridge to Novikov's PDE, and unconditional smooth spacetime witnesses for both
   the modified Bessel and Bessel branches.

## Main declarations
* `Papers.arxiv_2205_14767.novikovSepSingularR`,
  `Papers.arxiv_2205_14767.novikovSepSecondOrderQODE`,
  `Papers.arxiv_2205_14767.novikovSimSKSecondODE_singularR_iff_secondOrderQODE`.
* `Papers.arxiv_2205_14767.novikovSepRiccatiODE`,
  `Papers.arxiv_2205_14767.novikovSepLinearQODE`,
  `Papers.arxiv_2205_14767.novikovSepSchrodingerODE`,
  `Papers.arxiv_2205_14767.novikovSepSecondOrderQODE_iff_riccatiODE`,
  `Papers.arxiv_2205_14767.novikovSepRiccatiODE_coleHopf_iff_schrodingerODE`.
* `Papers.arxiv_2205_14767.novikovSepBesselPsi`,
  `Papers.arxiv_2205_14767.novikovSepModBesselPsi`,
  `Papers.arxiv_2205_14767.novikovSepQuadratureQ`,
  `Papers.arxiv_2205_14767.novikovSep_solves_thirdOrderODE`,
  `Papers.arxiv_2205_14767.novikovSep_exists_smooth_spacetime_solution`,
  `Papers.arxiv_2205_14767.novikovSep_exists_modBessel_smooth_spacetime_witness`,
  `Papers.arxiv_2205_14767.novikovSep_exists_bessel_smooth_spacetime_witness`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real ContDiff

namespace Papers.arxiv_2205_14767

private theorem hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := hf.add hg
private theorem hasDerivAt_fun_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := hf.sub hg
private theorem hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg
private theorem hasDerivAt_fun_div {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hne : g x ≠ 0) :
    HasDerivAt (fun y ↦ f y / g y) ((f' * g x - f x * g') / g x ^ 2) x := hf.div hg hne
private theorem hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f') x := by
  have hfun : (fun y ↦ f y ^ 2) = fun y ↦ f y * f y := by ext y; ring
  rw [hfun]; convert hasDerivAt_fun_mul hf hf using 1; ring

/-! ### 1. Singular $\alpha = 0$ Branch $R_\sigma = \sigma \sqrt{Z / 3}$ and $Q$-ODE -/

/-- At $\alpha = 0$, `novikovSimCoord 0 x t` reduces to $x$. -/
theorem novikovSimCoord_zero (x t : ℝ) : novikovSimCoord 0 x t = x := by
  simp [novikovSimCoord_def]

/-- At $\alpha = 0$, `novikovSimAnsatz 0 U` coincides with `cubicSeparableAnsatz U`. -/
theorem novikovSimAnsatz_zero_apply (U : ℝ → ℝ) (x t : ℝ) :
    novikovSimAnsatz 0 U x t = cubicSeparableAnsatz U x t := by
  rw [novikovSimAnsatz_def, novikovSimCoord_zero, cubicSeparableAnsatz_def]; congr 2; ring

/-- Function-level identity `novikovSimAnsatz 0 U = cubicSeparableAnsatz U`. -/
theorem novikovSimAnsatz_zero_eq_cubicSeparableAnsatz (U : ℝ → ℝ) :
    novikovSimAnsatz 0 U = cubicSeparableAnsatz U := by
  ext x t; exact novikovSimAnsatz_zero_apply U x t

/-- Singular $\alpha = 0$ branch $R_\sigma(Z) = \sigma \sqrt{Z / 3}$ ($\sigma \in \{-1, 1\}$). -/
def novikovSepSingularR (σ Z : ℝ) : ℝ := σ * Real.sqrt (Z / 3)

@[simp, grind =] theorem novikovSepSingularR_def (σ Z : ℝ) :
    novikovSepSingularR σ Z = σ * Real.sqrt (Z / 3) := by rfl

/-- For $\sigma^2 = 1$ and $Z \ge 0$, $R_\sigma(Z)^2 = Z / 3$. -/
theorem novikovSepSingularR_sq {σ Z : ℝ} (hσ : σ ^ 2 = 1) (hZ : 0 ≤ Z) :
    novikovSepSingularR σ Z ^ 2 = Z / 3 := by
  rw [novikovSepSingularR_def, mul_pow, hσ, one_mul, Real.sq_sqrt (by positivity)]

/-- For $\sigma^2 = 1$ and $Z \ge 0$, $R_\sigma$ solves `novikovSimFirstIntegralRel 0 Q R Z`. -/
theorem novikovSimFirstIntegralRel_zero_singularR (Q : ℝ → ℝ) {σ Z : ℝ}
    (hσ : σ ^ 2 = 1) (hZ : 0 ≤ Z) :
    novikovSimFirstIntegralRel 0 Q (novikovSepSingularR σ) Z := by
  rw [novikovSimFirstIntegralRel_iff, novikovSepSingularR_sq hσ hZ]; ring

/-- First derivative $R_\sigma'(Z) = \sigma / (6 \sqrt{Z / 3})$ for $Z > 0$. -/
theorem hasDerivAt_novikovSepSingularR (σ : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    HasDerivAt (novikovSepSingularR σ) (σ / (6 * Real.sqrt (Z / 3))) Z := by
  have hs_pos : 0 < Real.sqrt (Z / 3) := Real.sqrt_pos.mpr (by positivity)
  refine ((((hasDerivAt_id' Z).div_const 3).sqrt (by positivity)).const_mul σ).congr_deriv ?_
  change σ * ((1 / 3 : ℝ) / (2 * Real.sqrt (Z / 3))) = _
  field_simp [hs_pos.ne']; ring

/-- Pointwise formula for `deriv (novikovSepSingularR σ) Z` on $Z > 0$. -/
theorem deriv_novikovSepSingularR (σ : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    deriv (novikovSepSingularR σ) Z = σ / (6 * Real.sqrt (Z / 3)) :=
  (hasDerivAt_novikovSepSingularR σ hZ).deriv

/-- Second derivative $R_\sigma''(Z) = -\sigma / (36 \sqrt{Z / 3}^3)$ for $Z > 0$. -/
theorem deriv_deriv_novikovSepSingularR (σ : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    deriv (deriv (novikovSepSingularR σ)) Z = -σ / (36 * Real.sqrt (Z / 3) ^ 3) := by
  have hev : deriv (novikovSepSingularR σ) =ᶠ[𝓝 Z] fun Y ↦ σ / (6 * Real.sqrt (Y / 3)) := by
    filter_upwards [Ioi_mem_nhds hZ] with Y hY using deriv_novikovSepSingularR σ hY
  set s := Real.sqrt (Z / 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hd_den : HasDerivAt (fun Y ↦ 6 * Real.sqrt (Y / 3)) (1 / s) Z := by
    refine (((hasDerivAt_id' Z).div_const 3).sqrt (by positivity) |>.const_mul 6).congr_deriv ?_
    change 6 * ((1 / 3 : ℝ) / (2 * s)) = 1 / s; field_simp [hs_pos.ne']; ring
  have hd2 := (hasDerivAt_fun_div (hasDerivAt_const Z σ) hd_den
    (by positivity)).congr_of_eventuallyEq hev
  rw [hd2.deriv]; field_simp [hs_pos.ne']; ring

/-- For $\sigma^2 = 1$ and $Z > 0$, $(Q, R_\sigma)$ satisfies `novikovSimSKConservationODE`. -/
theorem novikovSimSKConservationODE_singularR (Q : ℝ → ℝ) {σ Z : ℝ}
    (hσ : σ ^ 2 = 1) (hZ : 0 < Z) (hQ : DifferentiableAt ℝ Q Z) (hQZ : Q Z ≠ 0) :
    novikovSimSKConservationODE Q (novikovSepSingularR σ) Z := by
  refine novikovSimSKConservationODE_of_firstIntegralRel 0 Q (novikovSepSingularR σ) Z hQ
    (hasDerivAt_novikovSepSingularR σ hZ).differentiableAt hQZ ?_
  filter_upwards [Ioi_mem_nhds hZ] with Y hY
    using novikovSimFirstIntegralRel_zero_singularR Q hσ hY.le

/-- Both the denominator $R(Z)^2 - \frac{1}{3} Z$ and the bracketed numerator of
`novikovSimSecondOrderRRHS 0 R Z` vanish along $R = R_\sigma$ ($\sigma^2 = 1$, $Z > 0$). -/
theorem novikovSepSingularR_vanishes_secondOrderR_denom_and_num {σ Z : ℝ}
    (hσ : σ ^ 2 = 1) (hZ : 0 < Z) :
    let R := novikovSepSingularR σ
    R Z ^ 2 - 1 / 3 * Z = 0 ∧
      R Z * deriv R Z ^ 2 - R Z ^ 2 / Z * deriv R Z + 3 / Z * R Z ^ 4 - 2 * R Z ^ 2 +
        (1 / 12 - 3 * (0 : ℝ) ^ 2) / Z * R Z + 1 / 3 * Z = 0 := by
  dsimp only; set s := Real.sqrt (Z / 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hZ_eq : Z = 3 * s ^ 2 := by have := Real.sq_sqrt (by positivity : 0 ≤ Z / 3); linarith
  refine ⟨by rw [novikovSepSingularR_sq hσ hZ.le]; ring, ?_⟩
  rw [deriv_novikovSepSingularR σ hZ, novikovSepSingularR_def,
    show Real.sqrt (Z / 3) = s from rfl, hZ_eq]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> { field_simp [hs_pos.ne']; ring }

/-- Identity $(R_\sigma''(Z) + 1) / R_\sigma(Z) = -\frac{1}{4 Z^2} + \frac{\sigma}{\sqrt{Z / 3}}$
for $\sigma^2 = 1$ and $Z > 0$. -/
theorem novikovSepSingularR_deriv2_add_one_div {σ Z : ℝ} (hσ : σ ^ 2 = 1) (hZ : 0 < Z) :
    (deriv (deriv (novikovSepSingularR σ)) Z + 1) / novikovSepSingularR σ Z =
      -1 / (4 * Z ^ 2) + σ / Real.sqrt (Z / 3) := by
  set s := Real.sqrt (Z / 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hZ_eq : Z = 3 * s ^ 2 := by have := Real.sq_sqrt (by positivity : 0 ≤ Z / 3); linarith
  rw [deriv_deriv_novikovSepSingularR σ hZ, novikovSepSingularR_def,
    show Real.sqrt (Z / 3) = s from rfl, hZ_eq]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> { field_simp [hs_pos.ne']; ring }

/-- Second-order ODE $\frac{(\sqrt{Q})_{ZZ}}{\sqrt{Q}} + \frac{1}{Q^2} = -\frac{1}{4 Z^2} +
\frac{\sigma}{\sqrt{Z / 3}}$ governing $Q(Z)$ at $\alpha = 0$ with branch sign $\sigma$. -/
def novikovSepSecondOrderQODE (σ : ℝ) (Q : ℝ → ℝ) (Z : ℝ) : Prop :=
  deriv (deriv (fun Y ↦ Real.sqrt (Q Y))) Z / Real.sqrt (Q Z) + 1 / Q Z ^ 2 =
    -1 / (4 * Z ^ 2) + σ / Real.sqrt (Z / 3)

@[simp, grind =] theorem novikovSepSecondOrderQODE_iff (σ : ℝ) (Q : ℝ → ℝ) (Z : ℝ) :
    novikovSepSecondOrderQODE σ Q Z ↔
      deriv (deriv (fun Y ↦ Real.sqrt (Q Y))) Z / Real.sqrt (Q Z) + 1 / Q Z ^ 2 =
        -1 / (4 * Z ^ 2) + σ / Real.sqrt (Z / 3) := Iff.rfl

/-- Substituting $R_\sigma(Z) = \sigma \sqrt{Z / 3}$ ($\sigma^2 = 1$, $Z > 0$) into
`novikovSimSKSecondODE Q R_\sigma Z` yields `novikovSepSecondOrderQODE σ Q Z`. -/
theorem novikovSimSKSecondODE_singularR_iff_secondOrderQODE (Q : ℝ → ℝ) {σ Z : ℝ}
    (hσ : σ ^ 2 = 1) (hZ : 0 < Z) :
    novikovSimSKSecondODE Q (novikovSepSingularR σ) Z ↔ novikovSepSecondOrderQODE σ Q Z := by
  rw [novikovSimSKSecondODE_iff, novikovSepSecondOrderQODE_iff,
    novikovSepSingularR_deriv2_add_one_div hσ hZ]

/-- Reformulation of `novikovSepSecondOrderQODE σ Q Z` in terms of `negSKPotentialVHat Q Z`. -/
theorem novikovSepSecondOrderQODE_iff_negSKPotentialVHat (σ : ℝ) (Q : ℝ → ℝ) (Z : ℝ) :
    novikovSepSecondOrderQODE σ Q Z ↔
      negSKPotentialVHat Q Z = 1 / (4 * Z ^ 2) - σ / Real.sqrt (Z / 3) := by
  rw [novikovSepSecondOrderQODE_iff, negSKPotentialVHat_def, neg_div, neg_div]
  constructor <;> intro h <;> linarith

/-! ### 2. Riccati Equation, Inhomogeneous Linear $Q$-ODE, and Schrödinger Equation -/

/-- Riccati equation $v'(Z) - v(Z)^2 = \frac{1}{4 Z^2} - \frac{\sigma}{\sqrt{Z / 3}}$
at $\alpha = 0$. -/
def novikovSepRiccatiODE (σ : ℝ) (v : ℝ → ℝ) (Z : ℝ) : Prop :=
  deriv v Z - v Z ^ 2 = 1 / (4 * Z ^ 2) - σ / Real.sqrt (Z / 3)

@[simp, grind =] theorem novikovSepRiccatiODE_iff (σ : ℝ) (v : ℝ → ℝ) (Z : ℝ) :
    novikovSepRiccatiODE σ v Z ↔
      deriv v Z - v Z ^ 2 = 1 / (4 * Z ^ 2) - σ / Real.sqrt (Z / 3) := Iff.rfl

/-- Equivalence between `novikovSepRiccatiODE` and `skMiuraMap`. -/
theorem novikovSepRiccatiODE_iff_skMiuraMap (σ : ℝ) (v : ℝ → ℝ) (Z : ℝ) :
    novikovSepRiccatiODE σ v Z ↔ skMiuraMap v Z = 1 / (4 * Z ^ 2) - σ / Real.sqrt (Z / 3) := by
  rw [novikovSepRiccatiODE_iff, skMiuraMap_def]

/-- Inhomogeneous linear ODE $\frac{1}{2} Q'(Z) + v(Z) Q(Z) = 1$ reconstructing $Q$ from $v_+$. -/
def novikovSepLinearQODE (v Q : ℝ → ℝ) (Z : ℝ) : Prop := 1 / 2 * deriv Q Z + v Z * Q Z = 1

@[simp, grind =] theorem novikovSepLinearQODE_iff (v Q : ℝ → ℝ) (Z : ℝ) :
    novikovSepLinearQODE v Q Z ↔ 1 / 2 * deriv Q Z + v Z * Q Z = 1 := Iff.rfl

/-- When $Q(Z) \neq 0$, `novikovSepLinearQODE v Q Z` holds iff
$v(Z) = \mathrm{negSKModifiedField}(1, Q, Z)$. -/
theorem novikovSepLinearQODE_iff_eq_negSKModifiedFieldPlus (v Q : ℝ → ℝ) {Z : ℝ} (hQZ : Q Z ≠ 0) :
    novikovSepLinearQODE v Q Z ↔ v Z = negSKModifiedField 1 Q Z := by
  rw [novikovSepLinearQODE_iff, negSKModifiedField_def]
  constructor <;> intro h <;> { field_simp [hQZ] at h ⊢; linarith }

/-- When $Q(Z) \neq 0$, $v_+ = \mathrm{negSKModifiedField}(1, Q)$ solves
`novikovSepLinearQODE v_+ Q Z`. -/
theorem novikovSepLinearQODE_negSKModifiedFieldPlus (Q : ℝ → ℝ) {Z : ℝ} (hQZ : Q Z ≠ 0) :
    novikovSepLinearQODE (negSKModifiedField 1 Q) Q Z :=
  (novikovSepLinearQODE_iff_eq_negSKModifiedFieldPlus _ Q hQZ).mpr rfl

/-- For positive $C^2$ $Q$ near $Z$ and $\varepsilon^2 = 1$, `novikovSepSecondOrderQODE σ Q Z`
holds iff `negSKModifiedField ε Q` satisfies `novikovSepRiccatiODE σ` at $Z$. -/
theorem novikovSepSecondOrderQODE_iff_riccatiODE (σ ε : ℝ) (Q : ℝ → ℝ) (Z : ℝ)
    (hε : ε ^ 2 = 1) (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y)
    (hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y) (hQ2 : DifferentiableAt ℝ (deriv Q) Z) :
    novikovSepSecondOrderQODE σ Q Z ↔ novikovSepRiccatiODE σ (negSKModifiedField ε Q) Z := by
  rw [novikovSepSecondOrderQODE_iff_negSKPotentialVHat, novikovSepRiccatiODE_iff_skMiuraMap,
    skMiuraMap_negSKModifiedField_eq_negSKPotentialVHat ε Q Z hε hQpos hQ1 hQ2]

/-- Specialization of `novikovSepSecondOrderQODE_iff_riccatiODE` to
$v_+ = \mathrm{negSKModifiedField}(1, Q)$. -/
theorem novikovSepSecondOrderQODE_iff_riccatiODE_plus (σ : ℝ) (Q : ℝ → ℝ) (Z : ℝ)
    (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y) (hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y)
    (hQ2 : DifferentiableAt ℝ (deriv Q) Z) :
    novikovSepSecondOrderQODE σ Q Z ↔ novikovSepRiccatiODE σ (negSKModifiedField 1 Q) Z :=
  novikovSepSecondOrderQODE_iff_riccatiODE σ 1 Q Z (by norm_num) hQpos hQ1 hQ2

/-- Converse Riccati-to-$Q$ reconstruction: if $v$ solves `novikovSepRiccatiODE σ v Z` and $Q > 0$
($C^2$ near $Z$) solves `novikovSepLinearQODE v Q` near $Z$, then $Q$ solves
`novikovSepSecondOrderQODE σ Q Z`. -/
theorem novikovSepSecondOrderQODE_of_riccati_and_linearQODE (σ : ℝ) (v Q : ℝ → ℝ) (Z : ℝ)
    (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y) (hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y)
    (hQ2 : DifferentiableAt ℝ (deriv Q) Z) (hricc : novikovSepRiccatiODE σ v Z)
    (hlin : ∀ᶠ Y in 𝓝 Z, novikovSepLinearQODE v Q Y) :
    novikovSepSecondOrderQODE σ Q Z := by
  have hev : v =ᶠ[𝓝 Z] negSKModifiedField 1 Q := by
    filter_upwards [hQpos, hlin] with Y hYpos hYlin
      using (novikovSepLinearQODE_iff_eq_negSKModifiedFieldPlus v Q hYpos.ne').mp hYlin
  rw [novikovSepSecondOrderQODE_iff_riccatiODE_plus σ Q Z hQpos hQ1 hQ2, novikovSepRiccatiODE_iff,
    ← hev.deriv_eq, ← hev.self_of_nhds]
  exact (novikovSepRiccatiODE_iff σ v Z).mp hricc

/-- Cole–Hopf logarithmic-derivative map $v(Z) = -\psi'(Z) / \psi(Z) = -(\log \psi)'(Z)$. -/
def novikovSepColeHopfV (ψ : ℝ → ℝ) (Z : ℝ) : ℝ := -deriv ψ Z / ψ Z

@[simp, grind =] theorem novikovSepColeHopfV_def (ψ : ℝ → ℝ) (Z : ℝ) :
    novikovSepColeHopfV ψ Z = -deriv ψ Z / ψ Z := by rfl

/-- When $\psi(Z) \neq 0$ and $\psi$ is differentiable at $Z$,
$v(Z) = -\frac{\mathrm{d}}{\mathrm{d}Z} \log \psi(Z)$. -/
theorem novikovSepColeHopfV_eq_neg_deriv_log (ψ : ℝ → ℝ) {Z : ℝ} (hψ0 : ψ Z ≠ 0)
    (hψ : DifferentiableAt ℝ ψ Z) :
    novikovSepColeHopfV ψ Z = -deriv (fun Y ↦ Real.log (ψ Y)) Z := by
  rw [novikovSepColeHopfV_def, (hψ.hasDerivAt.log hψ0).deriv]; ring

/-- Linear Schrödinger equation
$\psi''(Z) + \big(\frac{1}{4 Z^2} - \frac{\sigma}{\sqrt{Z / 3}}\big) \psi(Z) = 0$. -/
def novikovSepSchrodingerODE (σ : ℝ) (ψ : ℝ → ℝ) (Z : ℝ) : Prop :=
  deriv (deriv ψ) Z + (1 / (4 * Z ^ 2) - σ / Real.sqrt (Z / 3)) * ψ Z = 0

@[simp, grind =] theorem novikovSepSchrodingerODE_iff (σ : ℝ) (ψ : ℝ → ℝ) (Z : ℝ) :
    novikovSepSchrodingerODE σ ψ Z ↔
      deriv (deriv ψ) Z + (1 / (4 * Z ^ 2) - σ / Real.sqrt (Z / 3)) * ψ Z = 0 := Iff.rfl

/-- Cole–Hopf equivalence between `novikovSepRiccatiODE` and `novikovSepSchrodingerODE`. -/
theorem novikovSepRiccatiODE_coleHopf_iff_schrodingerODE (σ : ℝ) (ψ : ℝ → ℝ) {Z : ℝ}
    (hψ0 : ψ Z ≠ 0) (hψ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ ψ Y)
    (hψ2 : DifferentiableAt ℝ (deriv ψ) Z) :
    novikovSepRiccatiODE σ (novikovSepColeHopfV ψ) Z ↔ novikovSepSchrodingerODE σ ψ Z := by
  have hd : HasDerivAt (novikovSepColeHopfV ψ)
      (-deriv (deriv ψ) Z / ψ Z + (deriv ψ Z / ψ Z) ^ 2) Z := by
    refine (hasDerivAt_fun_div hψ2.hasDerivAt.neg hψ1.self_of_nhds.hasDerivAt hψ0).congr_deriv ?_
    change (-deriv (deriv ψ) Z * ψ Z - -deriv ψ Z * deriv ψ Z) / ψ Z ^ 2 = _
    field_simp [hψ0]; ring
  rw [novikovSepRiccatiODE_iff, novikovSepSchrodingerODE_iff, hd.deriv, novikovSepColeHopfV_def,
    show (-deriv ψ Z / ψ Z) ^ 2 = (deriv ψ Z / ψ Z) ^ 2 by ring, add_sub_cancel_right]
  constructor <;> intro h
  · rw [div_eq_iff hψ0] at h; linarith
  · rw [div_eq_iff hψ0]; linarith

/-! ### 3. Eta Change of Variables and Order-0 Bessel & Modified Bessel Solutions -/

/-- Wavefunction transformation $\psi(Z) = Z^{1/2} \phi(\eta)$ with $\eta = 4 (Z / 3)^{3/4}$. -/
def novikovSepPsiFromPhi (φ : ℝ → ℝ) (Z : ℝ) : ℝ := Real.sqrt Z * φ (novikovSimEtaCoord Z)

@[simp, grind =] theorem novikovSepPsiFromPhi_def (φ : ℝ → ℝ) (Z : ℝ) :
    novikovSepPsiFromPhi φ Z = Real.sqrt Z * φ (novikovSimEtaCoord Z) := by rfl

private theorem sqrt_eq_sqrt_three_mul_quarter_sq {Z : ℝ} (hZ : 0 < Z) :
    Real.sqrt Z = Real.sqrt 3 * ((Z / 3) ^ (1 / 4 : ℝ)) ^ 2 := by
  rcases novikovSimEtaCoord_quarter_powers hZ with ⟨hq_pos, hZ_eq, -, -, -⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  rw [hZ_eq, Real.sqrt_mul (by norm_num), show q ^ 4 = (q ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

private theorem hasDerivAt_novikovSepPsiFromPhi (φ : ℝ → ℝ) {Z : ℝ} (hZ : 0 < Z)
    (hφ : DifferentiableAt ℝ φ (novikovSimEtaCoord Z)) :
    HasDerivAt (novikovSepPsiFromPhi φ)
      (1 / (2 * Real.sqrt Z) * φ (novikovSimEtaCoord Z) +
        Real.sqrt 3 * (Z / 3) ^ (1 / 4 : ℝ) * deriv φ (novikovSimEtaCoord Z)) Z := by
  rcases novikovSimEtaCoord_quarter_powers hZ with ⟨hq_pos, -, -, hqm1, -⟩
  refine (hasDerivAt_fun_mul ((hasDerivAt_id' Z).sqrt hZ.ne')
    (hφ.hasDerivAt.comp Z (hasDerivAt_novikovSimEtaCoord hZ))).congr_deriv ?_
  change 1 / (2 * Real.sqrt Z) * φ (novikovSimEtaCoord Z) +
    Real.sqrt Z * (deriv φ (novikovSimEtaCoord Z) * (Z / 3) ^ (-1 / 4 : ℝ)) = _
  rw [sqrt_eq_sqrt_three_mul_quarter_sq hZ, hqm1]; field_simp [hq_pos.ne']

/-- Chain-rule identity transforming the Schrödinger operator on $\psi(Z) = \sqrt{Z}\,\phi(\eta)$
($\eta = 4 (Z / 3)^{3/4}$, $Z > 0$) to $\frac{\sqrt{3}}{\eta^2}\big(\eta^2 \phi''(\eta) +
\eta \phi'(\eta) - \sigma \eta^2 \phi(\eta)\big)$. -/
theorem novikovSepPsiFromPhi_schrodinger_residual (σ : ℝ) (φ : ℝ → ℝ) {Z : ℝ} (hZ : 0 < Z)
    (hφ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ φ (novikovSimEtaCoord Y))
    (hφ2 : DifferentiableAt ℝ (deriv φ) (novikovSimEtaCoord Z)) :
    deriv (deriv (novikovSepPsiFromPhi φ)) Z +
        (1 / (4 * Z ^ 2) - σ / Real.sqrt (Z / 3)) * novikovSepPsiFromPhi φ Z =
      Real.sqrt 3 / novikovSimEtaCoord Z ^ 2 *
        (novikovSimEtaCoord Z ^ 2 * deriv (deriv φ) (novikovSimEtaCoord Z) +
          novikovSimEtaCoord Z * deriv φ (novikovSimEtaCoord Z) -
          σ * novikovSimEtaCoord Z ^ 2 * φ (novikovSimEtaCoord Z)) := by
  rcases novikovSimEtaCoord_quarter_powers hZ with ⟨hq_pos, hZ_eq, hη_eq, hqm1, hqm3⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ); set η := novikovSimEtaCoord Z
  have hev : deriv (novikovSepPsiFromPhi φ) =ᶠ[𝓝 Z] fun Y ↦
      1 / (2 * Real.sqrt Y) * φ (novikovSimEtaCoord Y) +
        Real.sqrt 3 * (Y / 3) ^ (1 / 4 : ℝ) * deriv φ (novikovSimEtaCoord Y) := by
    filter_upwards [Ioi_mem_nhds hZ, hφ1] with Y hY hYφ
      using (hasDerivAt_novikovSepPsiFromPhi φ hY hYφ).deriv
  have hsZ : Real.sqrt Z = Real.sqrt 3 * q ^ 2 := sqrt_eq_sqrt_three_mul_quarter_sq hZ
  have hsZ3 : Real.sqrt (Z / 3) = q ^ 2 := by
    rw [hZ_eq, show 3 * q ^ 4 / 3 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hd_inv : HasDerivAt (fun Y ↦ 1 / (2 * Real.sqrt Y))
      (-1 / (4 * (Real.sqrt 3) ^ 3 * q ^ 6)) Z := by
    refine (hasDerivAt_fun_div (hasDerivAt_const Z (1 : ℝ))
      (((hasDerivAt_id' Z).sqrt hZ.ne').const_mul 2) (by positivity)).congr_deriv ?_
    change (0 * (2 * Real.sqrt Z) - 1 * (2 * (1 / (2 * Real.sqrt Z)))) / (2 * Real.sqrt Z) ^ 2 = _
    rw [hsZ]; field_simp [hs3_pos.ne', hq_pos.ne']; ring
  have hd_q : HasDerivAt (fun Y ↦ Real.sqrt 3 * (Y / 3) ^ (1 / 4 : ℝ))
      (Real.sqrt 3 / (12 * q ^ 3)) Z := by
    refine ((((hasDerivAt_id' Z).div_const 3).rpow_const (p := (1 / 4 : ℝ))
      (Or.inl (by positivity))).const_mul (Real.sqrt 3)).congr_deriv ?_
    rw [show (1 / 4 - 1 : ℝ) = -3 / 4 by ring, hqm3]; field_simp [hq_pos.ne']; ring
  have hd_φ : HasDerivAt (fun Y ↦ φ (novikovSimEtaCoord Y)) (deriv φ η * q⁻¹) Z := by
    rw [← hqm1]; exact hφ1.self_of_nhds.hasDerivAt.comp Z (hasDerivAt_novikovSimEtaCoord hZ)
  have hd_φ' : HasDerivAt (fun Y ↦ deriv φ (novikovSimEtaCoord Y))
      (deriv (deriv φ) η * q⁻¹) Z := by
    rw [← hqm1]; exact hφ2.hasDerivAt.comp Z (hasDerivAt_novikovSimEtaCoord hZ)
  have hd2 := (hasDerivAt_fun_add (hasDerivAt_fun_mul hd_inv hd_φ)
    (hasDerivAt_fun_mul hd_q hd_φ')).congr_of_eventuallyEq hev
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_cube : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
    rw [show (Real.sqrt 3) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 by ring, hs3_sq]
  set φ₀ := φ η; set φ₁ := deriv φ η; set φ₂ := deriv (deriv φ) η
  rw [hd2.deriv, novikovSepPsiFromPhi_def, show φ (novikovSimEtaCoord Z) = φ₀ from rfl,
    show (Z / 3) ^ (1 / 4 : ℝ) = q from rfl, hsZ, hsZ3, hZ_eq, hη_eq, hs3_cube]
  field_simp [hs3_pos.ne', hq_pos.ne']; rw [hs3_sq]; ring

/-- Equivalence between `novikovSepSchrodingerODE σ (novikovSepPsiFromPhi φ) Z` and the order-0
Bessel / modified Bessel ODE
$\eta^2 \phi''(\eta) + \eta \phi'(\eta) - \sigma \eta^2 \phi(\eta) = 0$. -/
theorem novikovSepSchrodingerODE_psiFromPhi_iff (σ : ℝ) (φ : ℝ → ℝ) {Z : ℝ} (hZ : 0 < Z)
    (hφ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ φ (novikovSimEtaCoord Y))
    (hφ2 : DifferentiableAt ℝ (deriv φ) (novikovSimEtaCoord Z)) :
    novikovSepSchrodingerODE σ (novikovSepPsiFromPhi φ) Z ↔
      novikovSimEtaCoord Z ^ 2 * deriv (deriv φ) (novikovSimEtaCoord Z) +
        novikovSimEtaCoord Z * deriv φ (novikovSimEtaCoord Z) -
        σ * novikovSimEtaCoord Z ^ 2 * φ (novikovSimEtaCoord Z) = 0 := by
  rcases novikovSimEtaCoord_quarter_powers hZ with ⟨_, -, hη_eq, -, -⟩
  have hη_pos : 0 < novikovSimEtaCoord Z := by rw [hη_eq]; positivity
  have hpref : Real.sqrt 3 / novikovSimEtaCoord Z ^ 2 ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (pow_ne_zero 2 hη_pos.ne')
  rw [novikovSepSchrodingerODE_iff, novikovSepPsiFromPhi_schrodinger_residual σ φ hZ hφ1 hφ2,
    mul_eq_zero, or_iff_right hpref]

/-- Wronskian transformation under $\psi_i(Z) = \sqrt{Z}\,\phi_i(\eta(Z))$ ($Z > 0$). -/
theorem novikovSepPsiFromPhi_wronskian (φ₁ φ₂ : ℝ → ℝ) {Z : ℝ} (hZ : 0 < Z)
    (hφ₁ : DifferentiableAt ℝ φ₁ (novikovSimEtaCoord Z))
    (hφ₂ : DifferentiableAt ℝ φ₂ (novikovSimEtaCoord Z)) :
    novikovSepPsiFromPhi φ₁ Z * deriv (novikovSepPsiFromPhi φ₂) Z -
        deriv (novikovSepPsiFromPhi φ₁) Z * novikovSepPsiFromPhi φ₂ Z =
      3 / 4 * novikovSimEtaCoord Z *
        (φ₁ (novikovSimEtaCoord Z) * deriv φ₂ (novikovSimEtaCoord Z) -
          deriv φ₁ (novikovSimEtaCoord Z) * φ₂ (novikovSimEtaCoord Z)) := by
  rcases novikovSimEtaCoord_quarter_powers hZ with ⟨hq_pos, -, hη_eq, -, -⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  set u₁ := φ₁ (novikovSimEtaCoord Z); set v₁ := deriv φ₁ (novikovSimEtaCoord Z)
  set u₂ := φ₂ (novikovSimEtaCoord Z); set v₂ := deriv φ₂ (novikovSimEtaCoord Z)
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [(hasDerivAt_novikovSepPsiFromPhi φ₁ hZ hφ₁).deriv,
    (hasDerivAt_novikovSepPsiFromPhi φ₂ hZ hφ₂).deriv, novikovSepPsiFromPhi_def,
    novikovSepPsiFromPhi_def, show (Z / 3) ^ (1 / 4 : ℝ) = q from rfl,
    show φ₁ (novikovSimEtaCoord Z) = u₁ from rfl,
    show deriv φ₁ (novikovSimEtaCoord Z) = v₁ from rfl,
    show φ₂ (novikovSimEtaCoord Z) = u₂ from rfl,
    show deriv φ₂ (novikovSimEtaCoord Z) = v₂ from rfl,
    sqrt_eq_sqrt_three_mul_quarter_sq hZ, hη_eq]
  field_simp [hs3_ne, hq_pos.ne']; rw [hs3_sq]; ring

private theorem novikovSimEtaCoord_pos {Z : ℝ} (hZ : 0 < Z) : 0 < novikovSimEtaCoord Z := by
  rw [novikovSimEtaCoord_def]; positivity

private theorem contDiffAt_novikovSimEtaCoord {Z : ℝ} (hZ : 0 < Z) :
    ContDiffAt ℝ ∞ novikovSimEtaCoord Z := by
  change ContDiffAt ℝ ∞ (fun Y : ℝ ↦ 4 * (Y / 3) ^ (3 / 4 : ℝ)) Z
  exact contDiffAt_const.mul
    ((contDiffAt_id.div_const 3).rpow_const_of_ne (div_pos hZ (by norm_num)).ne')

private theorem linearComb_psiFromPhi_solves_schrodinger (σ A B : ℝ) (f₁ f₂ : ℝ → ℝ) {Z : ℝ}
    (hZ : 0 < Z) (hf₁ : ∀ {w}, 0 < w → ContDiffAt ℝ ∞ f₁ w)
    (hf₂ : ∀ {w}, 0 < w → ContDiffAt ℝ ∞ f₂ w)
    (hode₁ : let η := novikovSimEtaCoord Z
      η ^ 2 * deriv (deriv f₁) η + η * deriv f₁ η - σ * η ^ 2 * f₁ η = 0)
    (hode₂ : let η := novikovSimEtaCoord Z
      η ^ 2 * deriv (deriv f₂) η + η * deriv f₂ η - σ * η ^ 2 * f₂ η = 0) :
    novikovSepSchrodingerODE σ (novikovSepPsiFromPhi (fun η ↦ A * f₁ η + B * f₂ η)) Z := by
  set φ : ℝ → ℝ := fun η ↦ A * f₁ η + B * f₂ η
  have hφ_cd : ∀ {w}, 0 < w → ContDiffAt ℝ ∞ φ w := fun hw ↦
    (contDiffAt_const.mul (hf₁ hw)).add (contDiffAt_const.mul (hf₂ hw))
  have hη : 0 < novikovSimEtaCoord Z := novikovSimEtaCoord_pos hZ
  have hφ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ φ (novikovSimEtaCoord Y) := by
    filter_upwards [Ioi_mem_nhds hZ] with Y hY
      using (hφ_cd (novikovSimEtaCoord_pos hY)).differentiableAt (by simp)
  have hφ2 : DifferentiableAt ℝ (deriv φ) (novikovSimEtaCoord Z) :=
    ((hφ_cd hη).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  rw [novikovSepSchrodingerODE_psiFromPhi_iff σ φ hZ hφ1 hφ2]
  set η := novikovSimEtaCoord Z
  have hd1_ev : deriv φ =ᶠ[𝓝 η] fun w ↦ A * deriv f₁ w + B * deriv f₂ w := by
    filter_upwards [Ioi_mem_nhds hη] with w hw
    exact (hasDerivAt_fun_add (((hf₁ hw).differentiableAt (by simp)).hasDerivAt.const_mul A)
      (((hf₂ hw).differentiableAt (by simp)).hasDerivAt.const_mul B)).deriv
  have hd2 : deriv (deriv φ) η = A * deriv (deriv f₁) η + B * deriv (deriv f₂) η := by
    rw [hd1_ev.deriv_eq]
    have hd2₁ := (((hf₁ hη).derivWithin (m := ∞) (by simp)).differentiableAt
      (by simp)).hasDerivAt.const_mul A
    have hd2₂ := (((hf₂ hη).derivWithin (m := ∞) (by simp)).differentiableAt
      (by simp)).hasDerivAt.const_mul B
    exact (hasDerivAt_fun_add hd2₁ hd2₂).deriv
  rw [hd2, hd1_ev.self_of_nhds]; dsimp only [φ] at *
  linear_combination A * hode₁ + B * hode₂

private theorem not_both_zero_of_wronskian {ψ₁ ψ₂ : ℝ → ℝ} {A B Z W : ℝ}
    (hAB : A ≠ 0 ∨ B ≠ 0) (hW : W ≠ 0) (hw : ψ₁ Z * deriv ψ₂ Z - deriv ψ₁ Z * ψ₂ Z = W)
    (hd₁ : DifferentiableAt ℝ ψ₁ Z) (hd₂ : DifferentiableAt ℝ ψ₂ Z) :
    (A * ψ₁ Z + B * ψ₂ Z) ≠ 0 ∨ deriv (fun Y ↦ A * ψ₁ Y + B * ψ₂ Y) Z ≠ 0 := by
  by_contra! hboth; rcases hboth with ⟨h0, hd0⟩
  have hd0' : A * deriv ψ₁ Z + B * deriv ψ₂ Z = 0 :=
    (hasDerivAt_fun_add (hd₁.hasDerivAt.const_mul A)
      (hd₂.hasDerivAt.const_mul B)).deriv.symm.trans hd0
  rcases hAB with hA | hB
  · exact hW (mul_left_cancel₀ hA (by linear_combination deriv ψ₂ Z * h0 - ψ₂ Z * hd0' - A * hw))
  · exact hW (mul_left_cancel₀ hB (by linear_combination ψ₁ Z * hd0' - deriv ψ₁ Z * h0 - B * hw))

/-- General order-0 Bessel wavefunction $\psi(Z) = \sqrt{Z}\big(A J_0(4 (Z / 3)^{3/4}) +
B Y_0(4 (Z / 3)^{3/4})\big)$ for the $\sigma = -1$ ($R = -\sqrt{Z / 3}$) branch. -/
def novikovSepBesselPsi (A B Z : ℝ) : ℝ :=
  Real.sqrt Z * (A * Real.besselJ 0 (novikovSimEtaCoord Z) +
    B * Real.besselY 0 (novikovSimEtaCoord Z))

@[simp, grind =] theorem novikovSepBesselPsi_def (A B Z : ℝ) :
    novikovSepBesselPsi A B Z =
      Real.sqrt Z * (A * Real.besselJ 0 (novikovSimEtaCoord Z) +
        B * Real.besselY 0 (novikovSimEtaCoord Z)) := by rfl

/-- Representation of `novikovSepBesselPsi A B` via `novikovSepPsiFromPhi`. -/
theorem novikovSepBesselPsi_eq_psiFromPhi (A B : ℝ) :
    novikovSepBesselPsi A B =
      novikovSepPsiFromPhi (fun η ↦ A * Real.besselJ 0 η + B * Real.besselY 0 η) := by rfl

/-- `novikovSepBesselPsi A B` is $C^\infty$ at every $Z > 0$. -/
theorem contDiffAt_novikovSepBesselPsi (A B : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    ContDiffAt ℝ ∞ (novikovSepBesselPsi A B) Z := by
  have hJ : ContDiff ℝ ∞ (Real.besselJ 0) := by simpa using Real.contDiff_besselJ_natCast 0
  have hY := (Real.contDiffOn_besselY_Ioi 0).contDiffAt (Ioi_mem_nhds (novikovSimEtaCoord_pos hZ))
  exact (contDiffAt_id.sqrt hZ.ne').mul
    (((contDiffAt_const.mul hJ.contDiffAt).add (contDiffAt_const.mul hY)).comp Z
      (contDiffAt_novikovSimEtaCoord hZ))

/-- `novikovSepBesselPsi A B` is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_novikovSepBesselPsi (A B : ℝ) :
    ContDiffOn ℝ ∞ (novikovSepBesselPsi A B) (Ioi 0) :=
  fun _ hZ ↦ (contDiffAt_novikovSepBesselPsi A B hZ).contDiffWithinAt

/-- For all $A, B \in \mathbb{R}$ and $Z > 0$, `novikovSepBesselPsi A B` solves
`novikovSepSchrodingerODE (-1)` at $Z$. -/
theorem novikovSepBesselPsi_solves_schrodingerODE (A B : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    novikovSepSchrodingerODE (-1) (novikovSepBesselPsi A B) Z := by
  have hJ : ContDiff ℝ ∞ (Real.besselJ 0) := by simpa using Real.contDiff_besselJ_natCast 0
  have hodeJ := Real.besselJ_zero_ode (novikovSimEtaCoord Z)
  have hodeY := Real.sq_mul_deriv_deriv_besselY0_add (novikovSimEtaCoord_pos hZ)
  rw [novikovSepBesselPsi_eq_psiFromPhi]
  exact linearComb_psiFromPhi_solves_schrodinger (-1) A B (Real.besselJ 0) (Real.besselY 0) hZ
    (fun _ ↦ hJ.contDiffAt)
    (fun hw ↦ (Real.contDiffOn_besselY_Ioi 0).contDiffAt (Ioi_mem_nhds hw))
    (by dsimp only; linear_combination novikovSimEtaCoord Z * hodeJ)
    (by dsimp only; linear_combination hodeY)

/-- Constant Wronskian $\frac{3}{2\pi}$ of $\psi_J = \mathrm{novikovSepBesselPsi}(1, 0)$ and
$\psi_Y = \mathrm{novikovSepBesselPsi}(0, 1)$ on $Z > 0$. -/
theorem novikovSepBesselPsi_wronskian {Z : ℝ} (hZ : 0 < Z) :
    novikovSepBesselPsi 1 0 Z * deriv (novikovSepBesselPsi 0 1) Z -
      deriv (novikovSepBesselPsi 1 0) Z * novikovSepBesselPsi 0 1 Z = 3 / (2 * Real.pi) := by
  have hη : 0 < novikovSimEtaCoord Z := novikovSimEtaCoord_pos hZ
  have hf1 : novikovSepBesselPsi 1 0 = novikovSepPsiFromPhi (Real.besselJ 0) := by
    ext Y; simp [novikovSepBesselPsi_def, novikovSepPsiFromPhi_def]
  have hf2 : novikovSepBesselPsi 0 1 = novikovSepPsiFromPhi (Real.besselY 0) := by
    ext Y; simp [novikovSepBesselPsi_def, novikovSepPsiFromPhi_def]
  rw [hf1, hf2, novikovSepPsiFromPhi_wronskian _ _ hZ
    (Real.hasDerivAt_besselJ_zero _).differentiableAt
    (Real.hasDerivAt_besselY0 hη).differentiableAt,
    Real.deriv_besselJ_zero, Real.deriv_besselY0 hη]
  have hw := Real.besselJ_mul_besselY_sub 0 hη; simp only [zero_add] at hw
  have h_eq : Real.besselJ 0 (novikovSimEtaCoord Z) * -Real.besselY 1 (novikovSimEtaCoord Z) -
      -Real.besselJ 1 (novikovSimEtaCoord Z) * Real.besselY 0 (novikovSimEtaCoord Z) =
      2 / (Real.pi * novikovSimEtaCoord Z) := by linear_combination -hw
  rw [h_eq]; field_simp [Real.pi_ne_zero, hη.ne']; ring

/-- Wronskian non-degeneracy: when $A \neq 0 \vee B \neq 0$, `novikovSepBesselPsi A B` and its
derivative never vanish simultaneously on $(0, \infty)$. -/
theorem novikovSepBesselPsi_not_both_zero {A B Z : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) (hZ : 0 < Z) :
    novikovSepBesselPsi A B Z ≠ 0 ∨ deriv (novikovSepBesselPsi A B) Z ≠ 0 := by
  have hlin : novikovSepBesselPsi A B =
      fun Y ↦ A * novikovSepBesselPsi 1 0 Y + B * novikovSepBesselPsi 0 1 Y := by
    ext Y; simp [novikovSepBesselPsi_def]; ring
  rw [hlin]
  exact not_both_zero_of_wronskian hAB
    (div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    (novikovSepBesselPsi_wronskian hZ)
    ((contDiffAt_novikovSepBesselPsi 1 0 hZ).differentiableAt (by simp))
    ((contDiffAt_novikovSepBesselPsi 0 1 hZ).differentiableAt (by simp))

/-- General order-0 modified Bessel wavefunction $\psi(Z) = \sqrt{Z}\big(A I_0(4 (Z / 3)^{3/4}) +
B K_0(4 (Z / 3)^{3/4})\big)$ for the $\sigma = 1$ ($R = +\sqrt{Z / 3}$) branch. -/
def novikovSepModBesselPsi (A B Z : ℝ) : ℝ :=
  Real.sqrt Z * (A * Real.besselI 0 (novikovSimEtaCoord Z) +
    B * Real.besselK 0 (novikovSimEtaCoord Z))

@[simp, grind =] theorem novikovSepModBesselPsi_def (A B Z : ℝ) :
    novikovSepModBesselPsi A B Z =
      Real.sqrt Z * (A * Real.besselI 0 (novikovSimEtaCoord Z) +
        B * Real.besselK 0 (novikovSimEtaCoord Z)) := by rfl

/-- Representation of `novikovSepModBesselPsi A B` via `novikovSepPsiFromPhi`. -/
theorem novikovSepModBesselPsi_eq_psiFromPhi (A B : ℝ) :
    novikovSepModBesselPsi A B =
      novikovSepPsiFromPhi (fun η ↦ A * Real.besselI 0 η + B * Real.besselK 0 η) := by rfl

/-- `novikovSepModBesselPsi A B` is $C^\infty$ at every $Z > 0$. -/
theorem contDiffAt_novikovSepModBesselPsi (A B : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    ContDiffAt ℝ ∞ (novikovSepModBesselPsi A B) Z := by
  have hI : ContDiff ℝ ∞ (Real.besselI 0) := by simpa using Real.contDiff_besselI_int 0
  have hK := (Real.contDiffOn_besselK_Ioi 0).contDiffAt (Ioi_mem_nhds (novikovSimEtaCoord_pos hZ))
  exact (contDiffAt_id.sqrt hZ.ne').mul
    (((contDiffAt_const.mul hI.contDiffAt).add (contDiffAt_const.mul hK)).comp Z
      (contDiffAt_novikovSimEtaCoord hZ))

/-- `novikovSepModBesselPsi A B` is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_novikovSepModBesselPsi (A B : ℝ) :
    ContDiffOn ℝ ∞ (novikovSepModBesselPsi A B) (Ioi 0) :=
  fun _ hZ ↦ (contDiffAt_novikovSepModBesselPsi A B hZ).contDiffWithinAt

/-- For all $A, B \in \mathbb{R}$ and $Z > 0$, `novikovSepModBesselPsi A B` solves
`novikovSepSchrodingerODE 1` at $Z$. -/
theorem novikovSepModBesselPsi_solves_schrodingerODE (A B : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    novikovSepSchrodingerODE 1 (novikovSepModBesselPsi A B) Z := by
  have hI : ContDiff ℝ ∞ (Real.besselI 0) := by simpa using Real.contDiff_besselI_int 0
  have hodeI : novikovSimEtaCoord Z ^ 2 * deriv (deriv (Real.besselI 0)) (novikovSimEtaCoord Z) +
      novikovSimEtaCoord Z * deriv (Real.besselI 0) (novikovSimEtaCoord Z) -
      novikovSimEtaCoord Z ^ 2 * Real.besselI 0 (novikovSimEtaCoord Z) = 0 := by
    simpa using Real.sq_mul_deriv_deriv_besselI_int_sub 0 (novikovSimEtaCoord Z)
  have hodeK : novikovSimEtaCoord Z ^ 2 * deriv (deriv (Real.besselK 0)) (novikovSimEtaCoord Z) +
      novikovSimEtaCoord Z * deriv (Real.besselK 0) (novikovSimEtaCoord Z) -
      novikovSimEtaCoord Z ^ 2 * Real.besselK 0 (novikovSimEtaCoord Z) = 0 := by
    simpa using Real.sq_mul_deriv_deriv_besselK_sub 0 (novikovSimEtaCoord_pos hZ)
  rw [novikovSepModBesselPsi_eq_psiFromPhi]
  exact linearComb_psiFromPhi_solves_schrodinger 1 A B (Real.besselI 0) (Real.besselK 0) hZ
    (fun _ ↦ hI.contDiffAt)
    (fun hw ↦ (Real.contDiffOn_besselK_Ioi 0).contDiffAt (Ioi_mem_nhds hw))
    (by dsimp only; linear_combination hodeI) (by dsimp only; linear_combination hodeK)

/-- Constant Wronskian $-\frac{3}{4}$ of $\psi_I = \mathrm{novikovSepModBesselPsi}(1, 0)$ and
$\psi_K = \mathrm{novikovSepModBesselPsi}(0, 1)$ on $Z > 0$. -/
theorem novikovSepModBesselPsi_wronskian {Z : ℝ} (hZ : 0 < Z) :
    novikovSepModBesselPsi 1 0 Z * deriv (novikovSepModBesselPsi 0 1) Z -
      deriv (novikovSepModBesselPsi 1 0) Z * novikovSepModBesselPsi 0 1 Z = -3 / 4 := by
  have hη : 0 < novikovSimEtaCoord Z := novikovSimEtaCoord_pos hZ
  have hI : ContDiff ℝ ∞ (Real.besselI 0) := by simpa using Real.contDiff_besselI_int 0
  have hf1 : novikovSepModBesselPsi 1 0 = novikovSepPsiFromPhi (Real.besselI 0) := by
    ext Y; simp [novikovSepModBesselPsi_def, novikovSepPsiFromPhi_def]
  have hf2 : novikovSepModBesselPsi 0 1 = novikovSepPsiFromPhi (Real.besselK 0) := by
    ext Y; simp [novikovSepModBesselPsi_def, novikovSepPsiFromPhi_def]
  rw [hf1, hf2, novikovSepPsiFromPhi_wronskian _ _ hZ
    (hI.contDiffAt.differentiableAt (by simp)) (Real.hasDerivAt_besselK 0 hη).differentiableAt,
    Real.wronskian_besselI_besselK 0 hη]
  field_simp [hη.ne']

/-- Wronskian non-degeneracy: when $A \neq 0 \vee B \neq 0$, `novikovSepModBesselPsi A B` and its
derivative never vanish simultaneously on $(0, \infty)$. -/
theorem novikovSepModBesselPsi_not_both_zero {A B Z : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) (hZ : 0 < Z) :
    novikovSepModBesselPsi A B Z ≠ 0 ∨ deriv (novikovSepModBesselPsi A B) Z ≠ 0 := by
  have hlin : novikovSepModBesselPsi A B =
      fun Y ↦ A * novikovSepModBesselPsi 1 0 Y + B * novikovSepModBesselPsi 0 1 Y := by
    ext Y; simp [novikovSepModBesselPsi_def]; ring
  rw [hlin]
  exact not_both_zero_of_wronskian hAB (by norm_num : (-3 / 4 : ℝ) ≠ 0)
    (novikovSepModBesselPsi_wronskian hZ)
    ((contDiffAt_novikovSepModBesselPsi 1 0 hZ).differentiableAt (by simp))
    ((contDiffAt_novikovSepModBesselPsi 0 1 hZ).differentiableAt (by simp))

/-- Strict positivity of `novikovSepModBesselPsi A B Z` for $Z > 0$ when $A, B \ge 0$ and
$A + B > 0$. -/
theorem novikovSepModBesselPsi_pos {A B Z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    (hZ : 0 < Z) : 0 < novikovSepModBesselPsi A B Z := by
  have hI : 0 < Real.besselI 0 (novikovSimEtaCoord Z) := Real.besselI_zero_left_pos _
  have hK : 0 < Real.besselK 0 (novikovSimEtaCoord Z) :=
    Real.besselK_pos 0 (novikovSimEtaCoord_pos hZ)
  rw [novikovSepModBesselPsi_def]; refine mul_pos (Real.sqrt_pos.mpr hZ) ?_
  rcases lt_or_eq_of_le hA with hAp | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos hAp hI) (mul_nonneg hB hK.le)
  · simpa using mul_pos (by linarith : 0 < B) hK

/-! ### 4. Quadrature for $Q(Z)$, Scale Invariance, Theorem 3.11, and Smooth Spacetime Bridge -/

private theorem uIcc_subset_ball {a b r : ℝ} (hb : b ∈ Metric.ball a r) :
    uIcc a b ⊆ Metric.ball a r := fun s hs ↦ by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb ⊢
  rcases le_total a b with hle | hle
  · rw [uIcc_of_le hle] at hs; constructor <;> linarith [hs.1, hs.2]
  · rw [uIcc_of_ge hle] at hs; constructor <;> linarith [hs.1, hs.2]

private theorem uIcc_subset_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    uIcc a b ⊆ Ioi 0 := fun s hs ↦ by
  change 0 < s
  rcases le_total a b with hle | hle
  · rw [uIcc_of_le hle] at hs; linarith [hs.1]
  · rw [uIcc_of_ge hle] at hs; linarith [hs.1]

private theorem eventually_hasStrictDerivAt_intervalIntegral {g : ℝ → ℝ} {Z₀ Z₁ : ℝ}
    (hg_int : IntervalIntegrable g volume Z₀ Z₁) (hg_cont : ∀ᶠ Y in 𝓝 Z₁, ContinuousAt g Y) :
    ∀ᶠ Y in 𝓝 Z₁, HasStrictDerivAt (fun W ↦ ∫ s in Z₀..W, g s) (g Y) Y := by
  rcases Metric.eventually_nhds_iff_ball.mp hg_cont with ⟨r, hr, hball⟩
  have hc_on : ContinuousOn g (Metric.ball Z₁ r) := continuousOn_of_forall_continuousAt hball
  have hmeas := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) Metric.isOpen_ball hball
  filter_upwards [Metric.ball_mem_nhds Z₁ hr] with Y hY
  exact intervalIntegral.integral_hasStrictDerivAt_right
    (hg_int.trans (hc_on.mono (uIcc_subset_ball hY)).intervalIntegrable) (hmeas Y hY) (hball Y hY)

private theorem contDiffAt_infty_intervalIntegral {g : ℝ → ℝ} {Z₀ Z₁ : ℝ}
    (hg_int : IntervalIntegrable g volume Z₀ Z₁) (hg : ContDiffAt ℝ ∞ g Z₁) :
    ContDiffAt ℝ ∞ (fun W ↦ ∫ s in Z₀..W, g s) Z₁ := by
  have hg_cont : ∀ᶠ Y in 𝓝 Z₁, ContinuousAt g Y :=
    ((hg.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ hY ↦ hY.continuousAt
  have hsd := eventually_hasStrictDerivAt_intervalIntegral hg_int hg_cont
  rw [contDiffAt_infty]; intro n; cases n with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    rcases eventually_nhds_iff.mp hsd with ⟨u, hu_sd, hu_open, hZ₁u⟩
    exact ⟨u, hu_open.mem_nhds hZ₁u,
      continuousOn_of_forall_continuousAt fun Y hY ↦ (hu_sd Y hY).hasDerivAt.continuousAt⟩
  | succ m =>
    rw [Nat.cast_add_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun Y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g Y), ?_, ?_⟩
    · rcases eventually_nhds_iff.mp hsd with ⟨u, hu_sd, hu_open, hZ₁u⟩
      exact ⟨u, hu_open.mem_nhds hZ₁u, fun Y hY ↦ (hu_sd Y hY).hasDerivAt.hasFDerivAt⟩
    · change ContDiffAt ℝ m ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)) ∘ g) Z₁
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt.comp Z₁
        (contDiffAt_infty.mp hg m)

/-- Quadrature $Q(Z) = 2 \psi(Z)^2 \big(\int_{Z_0}^Z (\psi(s)^2)^{-1}\,\mathrm{d}s + C\big)$
for the solution of the linear and second-order $Q$-ODEs at $\alpha = 0$. -/
def novikovSepQuadratureQ (ψ : ℝ → ℝ) (Z₀ C Z : ℝ) : ℝ :=
  2 * ψ Z ^ 2 * ((∫ s in Z₀..Z, (ψ s ^ 2)⁻¹) + C)

@[simp, grind =] theorem novikovSepQuadratureQ_def (ψ : ℝ → ℝ) (Z₀ C Z : ℝ) :
    novikovSepQuadratureQ ψ Z₀ C Z = 2 * ψ Z ^ 2 * ((∫ s in Z₀..Z, (ψ s ^ 2)⁻¹) + C) := by rfl

/-- Projective scale invariance of `novikovSepQuadratureQ` under $\psi \mapsto \lambda \psi$,
$C \mapsto \lambda^{-2} C$ ($\lambda \neq 0$). -/
theorem novikovSepQuadratureQ_scale_invariance (ψ : ℝ → ℝ) (Z₀ C Z : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    novikovSepQuadratureQ (fun s ↦ lam * ψ s) Z₀ (lam ^ (-2 : ℤ) * C) Z =
      novikovSepQuadratureQ ψ Z₀ C Z := by
  have hfun : (fun s ↦ ((lam * ψ s) ^ 2)⁻¹) = fun s ↦ (lam ^ 2)⁻¹ * (ψ s ^ 2)⁻¹ := by
    ext s; rw [mul_pow, mul_inv]
  rw [novikovSepQuadratureQ_def, novikovSepQuadratureQ_def, hfun,
    intervalIntegral.integral_const_mul, show lam ^ (-2 : ℤ) = (lam ^ 2)⁻¹ by simp [zpow_ofNat]]
  field_simp [pow_ne_zero 2 hlam]

/-- Projective scale invariance for `novikovSepBesselPsi`. -/
theorem novikovSepQuadratureQ_besselPsi_scale (A B Z₀ C Z : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    novikovSepQuadratureQ (novikovSepBesselPsi (lam * A) (lam * B)) Z₀ (lam ^ (-2 : ℤ) * C) Z =
      novikovSepQuadratureQ (novikovSepBesselPsi A B) Z₀ C Z := by
  have hpsi : novikovSepBesselPsi (lam * A) (lam * B) =
      fun s ↦ lam * novikovSepBesselPsi A B s := by
    ext s; simp [novikovSepBesselPsi_def]; ring
  rw [hpsi, novikovSepQuadratureQ_scale_invariance _ Z₀ C Z hlam]

/-- Ratio form of projective invariance for `novikovSepBesselPsi`: when $B \neq 0$, $Q(Z)$ depends
only on $A / B$ and $B^2 C$. -/
theorem novikovSepQuadratureQ_besselPsi_ratio (A Z₀ C Z : ℝ) {B : ℝ} (hB : B ≠ 0) :
    novikovSepQuadratureQ (novikovSepBesselPsi A B) Z₀ C Z =
      novikovSepQuadratureQ (novikovSepBesselPsi (A / B) 1) Z₀ (B ^ 2 * C) Z := by
  have h := novikovSepQuadratureQ_besselPsi_scale (A / B) 1 Z₀ (B ^ 2 * C) Z hB
  have hBC : B ^ (-2 : ℤ) * (B ^ 2 * C) = C := by
    rw [show B ^ (-2 : ℤ) = (B ^ 2)⁻¹ by simp [zpow_ofNat]]; field_simp [pow_ne_zero 2 hB]
  rw [mul_div_cancel₀ A hB, mul_one, hBC] at h; exact h

/-- Projective scale invariance for `novikovSepModBesselPsi`. -/
theorem novikovSepQuadratureQ_modBesselPsi_scale (A B Z₀ C Z : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    novikovSepQuadratureQ (novikovSepModBesselPsi (lam * A) (lam * B)) Z₀ (lam ^ (-2 : ℤ) * C) Z =
      novikovSepQuadratureQ (novikovSepModBesselPsi A B) Z₀ C Z := by
  have hpsi : novikovSepModBesselPsi (lam * A) (lam * B) =
      fun s ↦ lam * novikovSepModBesselPsi A B s := by
    ext s; simp [novikovSepModBesselPsi_def]; ring
  rw [hpsi, novikovSepQuadratureQ_scale_invariance _ Z₀ C Z hlam]

/-- First derivative of `novikovSepQuadratureQ ψ Z₀ C` at $Z$. -/
theorem hasDerivAt_novikovSepQuadratureQ (ψ : ℝ → ℝ) (Z₀ C : ℝ) {Z : ℝ}
    (hψ_int : IntervalIntegrable (fun s ↦ (ψ s ^ 2)⁻¹) volume Z₀ Z)
    (hψ0 : ψ Z ≠ 0) (hψ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ ψ Y) :
    HasDerivAt (novikovSepQuadratureQ ψ Z₀ C)
      (4 * ψ Z * deriv ψ Z * ((∫ s in Z₀..Z, (ψ s ^ 2)⁻¹) + C) + 2) Z := by
  have hg_cont : ∀ᶠ Y in 𝓝 Z, ContinuousAt (fun s ↦ (ψ s ^ 2)⁻¹) Y := by
    filter_upwards [hψ1, hψ1.self_of_nhds.continuousAt.eventually_ne hψ0] with Y hY1 hY0
      using (hY1.continuousAt.pow 2).inv₀ (pow_ne_zero 2 hY0)
  have hint_d := (eventually_hasStrictDerivAt_intervalIntegral hψ_int
    hg_cont).self_of_nhds.hasDerivAt.add_const C
  refine (hasDerivAt_fun_mul ((hasDerivAt_sq hψ1.self_of_nhds.hasDerivAt).const_mul 2)
    hint_d).congr_deriv ?_
  change 2 * (2 * ψ Z * deriv ψ Z) * ((∫ s in Z₀..Z, (ψ s ^ 2)⁻¹) + C) +
    2 * ψ Z ^ 2 * (ψ Z ^ 2)⁻¹ = _
  field_simp [pow_ne_zero 2 hψ0]; ring

/-- By the Fundamental Theorem of Calculus, `novikovSepQuadratureQ ψ Z₀ C` solves
`novikovSepLinearQODE (novikovSepColeHopfV ψ) Q Z`. -/
theorem novikovSepQuadratureQ_solves_linearQODE (ψ : ℝ → ℝ) (Z₀ C : ℝ) {Z : ℝ}
    (hψ_int : IntervalIntegrable (fun s ↦ (ψ s ^ 2)⁻¹) volume Z₀ Z)
    (hψ0 : ψ Z ≠ 0) (hψ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ ψ Y) :
    novikovSepLinearQODE (novikovSepColeHopfV ψ) (novikovSepQuadratureQ ψ Z₀ C) Z := by
  rw [novikovSepLinearQODE_iff, (hasDerivAt_novikovSepQuadratureQ ψ Z₀ C hψ_int hψ0 hψ1).deriv,
    novikovSepColeHopfV_def, novikovSepQuadratureQ_def]
  field_simp [hψ0]; ring

/-- Smoothness of `novikovSepQuadratureQ ψ Z₀ C` at $Z$ when $\psi$ is $C^\infty$ and non-zero. -/
theorem contDiffAt_novikovSepQuadratureQ (ψ : ℝ → ℝ) (Z₀ C : ℝ) {Z : ℝ}
    (hψ_int : IntervalIntegrable (fun s ↦ (ψ s ^ 2)⁻¹) volume Z₀ Z)
    (hψ0 : ψ Z ≠ 0) (hψ : ContDiffAt ℝ ∞ ψ Z) :
    ContDiffAt ℝ ∞ (novikovSepQuadratureQ ψ Z₀ C) Z :=
  (contDiffAt_const.mul (hψ.pow 2)).mul
    ((contDiffAt_infty_intervalIntegral hψ_int ((hψ.pow 2).inv (pow_ne_zero 2 hψ0))).add
      contDiffAt_const)

/-- If $\psi$ solves `novikovSepSchrodingerODE σ ψ Z`, is $C^2$ and non-zero near $Z$, and
`novikovSepQuadratureQ ψ Z₀ C Z > 0`, then $Q = \mathrm{novikovSepQuadratureQ}(\psi, Z_0, C)$
solves `novikovSepSecondOrderQODE σ Q Z`. -/
theorem novikovSepQuadratureQ_solves_secondOrderQODE (σ : ℝ) (ψ : ℝ → ℝ) (Z₀ C : ℝ) {Z : ℝ}
    (hψ_int : IntervalIntegrable (fun s ↦ (ψ s ^ 2)⁻¹) volume Z₀ Z)
    (hψ0 : ψ Z ≠ 0) (hψ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ ψ Y)
    (hψ2 : DifferentiableAt ℝ (deriv ψ) Z) (hschro : novikovSepSchrodingerODE σ ψ Z)
    (hQposZ : 0 < novikovSepQuadratureQ ψ Z₀ C Z) :
    novikovSepSecondOrderQODE σ (novikovSepQuadratureQ ψ Z₀ C) Z := by
  set Q := novikovSepQuadratureQ ψ Z₀ C
  have hψ0_ev : ∀ᶠ Y in 𝓝 Z, ψ Y ≠ 0 := hψ1.self_of_nhds.continuousAt.eventually_ne hψ0
  have hg_cont : ∀ᶠ Y in 𝓝 Z, ContinuousAt (fun s ↦ (ψ s ^ 2)⁻¹) Y := by
    filter_upwards [hψ1, hψ0_ev] with Y hY1 hY0
      using (hY1.continuousAt.pow 2).inv₀ (pow_ne_zero 2 hY0)
  rcases Metric.eventually_nhds_iff_ball.mp (hψ1.and (hψ0_ev.and hg_cont)) with ⟨r, hr, hball⟩
  have hc_on : ContinuousOn (fun s ↦ (ψ s ^ 2)⁻¹) (Metric.ball Z r) :=
    continuousOn_of_forall_continuousAt fun Y hY ↦ (hball Y hY).2.2
  have hint_ev : ∀ᶠ Y in 𝓝 Z, IntervalIntegrable (fun s ↦ (ψ s ^ 2)⁻¹) volume Z₀ Y := by
    filter_upwards [Metric.ball_mem_nhds Z hr] with Y hY
      using hψ_int.trans (hc_on.mono (uIcc_subset_ball hY)).intervalIntegrable
  have hQ_d_ev : ∀ᶠ Y in 𝓝 Z, HasDerivAt Q
      (4 * ψ Y * deriv ψ Y * ((∫ s in Z₀..Y, (ψ s ^ 2)⁻¹) + C) + 2) Y := by
    filter_upwards [hint_ev, hψ0_ev, hψ1.eventually_nhds] with Y hYint hY0 hY1
      using hasDerivAt_novikovSepQuadratureQ ψ Z₀ C hYint hY0 hY1
  have hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y := hQ_d_ev.mono fun _ hY ↦ hY.differentiableAt
  have hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y :=
    hQ1.self_of_nhds.continuousAt.eventually (lt_mem_nhds hQposZ)
  have hint_diff : DifferentiableAt ℝ (fun Y ↦ (∫ s in Z₀..Y, (ψ s ^ 2)⁻¹) + C) Z :=
    ((eventually_hasStrictDerivAt_intervalIntegral hψ_int
      hg_cont).self_of_nhds.hasDerivAt.add_const C).differentiableAt
  have hQ2 : DifferentiableAt ℝ (deriv Q) Z :=
    ((((hψ1.self_of_nhds.const_mul 4).mul hψ2).mul hint_diff).add_const 2).congr_of_eventuallyEq
      (hQ_d_ev.mono fun _ hY ↦ hY.deriv)
  have hlin_ev : ∀ᶠ Y in 𝓝 Z, novikovSepLinearQODE (novikovSepColeHopfV ψ) Q Y := by
    filter_upwards [hint_ev, hψ0_ev, hψ1.eventually_nhds] with Y hYint hY0 hY1
      using novikovSepQuadratureQ_solves_linearQODE ψ Z₀ C hYint hY0 hY1
  exact novikovSepSecondOrderQODE_of_riccati_and_linearQODE σ _ Q Z hQpos hQ1 hQ2
    ((novikovSepRiccatiODE_coleHopf_iff_schrodingerODE σ ψ hψ0 hψ1 hψ2).mpr hschro) hlin_ev

/-- Order-0 Bessel quadrature $Q(Z)$ solves `novikovSepSecondOrderQODE (-1) Q Z` when $\psi$ is
non-vanishing on $[Z_0, Z] \subseteq (0, \infty)$ and $Q(Z) > 0$. -/
theorem novikovSepBesselQuadrature_solves_secondOrderQODE (A B Z₀ C : ℝ) {Z : ℝ}
    (hZ₀ : 0 < Z₀) (hZ : 0 < Z) (hψ_ne : ∀ s ∈ uIcc Z₀ Z, novikovSepBesselPsi A B s ≠ 0)
    (hQposZ : 0 < novikovSepQuadratureQ (novikovSepBesselPsi A B) Z₀ C Z) :
    novikovSepSecondOrderQODE (-1) (novikovSepQuadratureQ (novikovSepBesselPsi A B) Z₀ C) Z := by
  have hψ_cont : ContinuousOn (fun s ↦ (novikovSepBesselPsi A B s ^ 2)⁻¹) (uIcc Z₀ Z) :=
    (((contDiffOn_novikovSepBesselPsi A B).continuousOn.mono (uIcc_subset_Ioi hZ₀ hZ)).pow 2).inv₀
      fun s hs ↦ pow_ne_zero 2 (hψ_ne s hs)
  have hψ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (novikovSepBesselPsi A B) Y := by
    filter_upwards [Ioi_mem_nhds hZ] with Y hY
      using (contDiffAt_novikovSepBesselPsi A B hY).differentiableAt (by simp)
  exact novikovSepQuadratureQ_solves_secondOrderQODE (-1) _ Z₀ C hψ_cont.intervalIntegrable
    (hψ_ne Z right_mem_uIcc) hψ1
    (((contDiffAt_novikovSepBesselPsi A B hZ).derivWithin (m := ∞) (by simp)).differentiableAt
      (by simp))
    (novikovSepBesselPsi_solves_schrodingerODE A B hZ) hQposZ

/-- Order-0 modified Bessel quadrature $Q(Z)$ solves `novikovSepSecondOrderQODE 1 Q Z` whenever
$\psi$ is non-vanishing on $[Z_0, Z] \subseteq (0, \infty)$ and $Q(Z) > 0$. -/
theorem novikovSepModBesselQuadrature_solves_secondOrderQODE (A B Z₀ C : ℝ) {Z : ℝ}
    (hZ₀ : 0 < Z₀) (hZ : 0 < Z) (hψ_ne : ∀ s ∈ uIcc Z₀ Z, novikovSepModBesselPsi A B s ≠ 0)
    (hQposZ : 0 < novikovSepQuadratureQ (novikovSepModBesselPsi A B) Z₀ C Z) :
    novikovSepSecondOrderQODE 1 (novikovSepQuadratureQ (novikovSepModBesselPsi A B) Z₀ C) Z := by
  have hψ_cont : ContinuousOn (fun s ↦ (novikovSepModBesselPsi A B s ^ 2)⁻¹) (uIcc Z₀ Z) :=
    (((contDiffOn_novikovSepModBesselPsi A B).continuousOn.mono
      (uIcc_subset_Ioi hZ₀ hZ)).pow 2).inv₀ fun s hs ↦ pow_ne_zero 2 (hψ_ne s hs)
  have hψ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (novikovSepModBesselPsi A B) Y := by
    filter_upwards [Ioi_mem_nhds hZ] with Y hY
      using (contDiffAt_novikovSepModBesselPsi A B hY).differentiableAt (by simp)
  exact novikovSepQuadratureQ_solves_secondOrderQODE 1 _ Z₀ C hψ_cont.intervalIntegrable
    (hψ_ne Z right_mem_uIcc) hψ1
    (((contDiffAt_novikovSepModBesselPsi A B hZ).derivWithin (m := ∞) (by simp)).differentiableAt
      (by simp))
    (novikovSepModBesselPsi_solves_schrodingerODE A B hZ) hQposZ

/-- Parametric velocity profile $U(Z) = \varepsilon \sqrt{\frac{Z}{3 Q(Z)}}$
($\varepsilon = \pm 1$) for separable solutions of Novikov's equation (Theorem 3.11). -/
def novikovSepProfileU (ε : ℝ) (Q : ℝ → ℝ) (Z : ℝ) : ℝ := ε * Real.sqrt (Z / (3 * Q Z))

@[simp, grind =] theorem novikovSepProfileU_def (ε : ℝ) (Q : ℝ → ℝ) (Z : ℝ) :
    novikovSepProfileU ε Q Z = ε * Real.sqrt (Z / (3 * Q Z)) := by rfl

/-- Parametric spatial coordinate $z(Z) = \int_{Z_0}^Z Q(s)^{-1}\,\mathrm{d}s + c$
(Theorem 3.11). -/
def novikovSepCoordZ (Q : ℝ → ℝ) (Z₀ c Z : ℝ) : ℝ := (∫ s in Z₀..Z, (Q s)⁻¹) + c

@[simp, grind =] theorem novikovSepCoordZ_def (Q : ℝ → ℝ) (Z₀ c Z : ℝ) :
    novikovSepCoordZ Q Z₀ c Z = (∫ s in Z₀..Z, (Q s)⁻¹) + c := by rfl

/-- **Theorem 3.11 (Parametric ODE Theorem)**: for any branch signs
$\sigma, \varepsilon \in \{-1, 1\}$ ($\sigma^2 = 1$, $\varepsilon^2 = 1$), any positive $C^2$
solution $Q$ of `novikovSepSecondOrderQODE σ Q` near $Z > 0$, and any $C^3$ profile $U$ near
$z(Z) = \mathrm{novikovSepCoordZ}(Q, Z_0, c, Z)$ satisfying
$U(z(Y)) = \mathrm{novikovSepProfileU}(\varepsilon, Q, Y)$ near $Z$, the reduced momentum is
$M(z(Z)) = \varepsilon \sigma Q(Z)^{3/2}$ and $U$ solves `novikovSimThirdOrderODE 0 U (z(Z))`. -/
theorem novikovSep_solves_thirdOrderODE {σ ε Z₀ c Z : ℝ} (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (hZ : 0 < Z) (Q U : ℝ → ℝ)
    (hQ_int : IntervalIntegrable (fun s ↦ (Q s)⁻¹) volume Z₀ Z)
    (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y)
    (hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y)
    (hQ2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv Q) Y)
    (hQode : ∀ᶠ Y in 𝓝 Z, novikovSepSecondOrderQODE σ Q Y)
    (hU1 : ∀ᶠ w in 𝓝 (novikovSepCoordZ Q Z₀ c Z), DifferentiableAt ℝ U w)
    (hU2 : ∀ᶠ w in 𝓝 (novikovSepCoordZ Q Z₀ c Z), DifferentiableAt ℝ (deriv U) w)
    (hU3 : DifferentiableAt ℝ (deriv (deriv U)) (novikovSepCoordZ Q Z₀ c Z))
    (hparam : ∀ᶠ Y in 𝓝 Z, U (novikovSepCoordZ Q Z₀ c Y) = novikovSepProfileU ε Q Y) :
    novikovSimProfileM U (novikovSepCoordZ Q Z₀ c Z) = ε * σ * Q Z ^ (3 / 2 : ℝ) ∧
      novikovSimThirdOrderODE 0 U (novikovSepCoordZ Q Z₀ c Z) := by
  set z := novikovSepCoordZ Q Z₀ c; set R := novikovSepSingularR σ
  set sQ : ℝ → ℝ := fun Y ↦ Real.sqrt (Q Y)
  have hZ_ev : ∀ᶠ Y in 𝓝 Z, 0 < Y := eventually_gt_nhds hZ
  have hQinv_cont : ∀ᶠ Y in 𝓝 Z, ContinuousAt (fun s ↦ (Q s)⁻¹) Y := by
    filter_upwards [hQ1, hQpos] with Y hY1 hYpos using hY1.continuousAt.inv₀ hYpos.ne'
  have hz_deriv : ∀ᶠ Y in 𝓝 Z, HasDerivAt z (Q Y)⁻¹ Y := by
    filter_upwards [eventually_hasStrictDerivAt_intervalIntegral hQ_int hQinv_cont] with Y hY
      using hY.hasDerivAt.add_const c
  have hz_cont : ContinuousAt z Z := hz_deriv.self_of_nhds.continuousAt
  have hprof_eq : ∀ {Y : ℝ}, 0 < Y → 0 < Q Y →
      novikovSepProfileU ε Q Y = ε * σ * (R Y / sQ Y) := fun {Y} hY _ ↦ by
    dsimp only [R, sQ]
    rw [novikovSepProfileU_def, show Y / (3 * Q Y) = (Y / 3) / Q Y by ring,
      Real.sqrt_div (by positivity), novikovSepSingularR_def]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring
  have hsQ_diff : ∀ᶠ Y in 𝓝 Z,
      HasDerivAt sQ (deriv sQ Y) Y ∧ DifferentiableAt ℝ (deriv sQ) Y := by
    have hsQ1_ev : ∀ᶠ Y in 𝓝 Z, HasDerivAt sQ (deriv Q Y / (2 * sQ Y)) Y := by
      filter_upwards [hQpos, hQ1] with Y hYpos hY1 using hY1.hasDerivAt.sqrt hYpos.ne'
    filter_upwards [hsQ1_ev, hsQ1_ev.eventually_nhds, hQpos, hQ1, hQ2] with Y hsQY hsQY_ev hYpos
      hY1 hY2
    have heqY : deriv sQ =ᶠ[𝓝 Y] fun W ↦ deriv Q W / (2 * sQ W) :=
      hsQY_ev.mono fun _ hW ↦ hW.deriv
    exact ⟨hsQY.congr_deriv heqY.self_of_nhds.symm,
      (hY2.div ((hY1.sqrt hYpos.ne').const_mul 2)
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hYpos).ne')).congr_of_eventuallyEq heqY⟩
  have hU'_ev : (fun Y ↦ deriv U (z Y)) =ᶠ[𝓝 Z]
      fun Y ↦ ε * σ * (deriv R Y * sQ Y - R Y * deriv sQ Y) := by
    filter_upwards [hZ_ev, hQpos, hz_deriv, hz_cont.eventually hU1, hsQ_diff,
      hparam.eventually_nhds, hZ_ev.eventually_nhds, hQpos.eventually_nhds] with Y hY hQY hzY hUY
      ⟨hsQY, _⟩ hpY hY_ev hQY_ev
    have hsQY_pos : 0 < sQ Y := Real.sqrt_pos.mpr hQY
    have heq_loc : (fun W ↦ U (z W)) =ᶠ[𝓝 Y] fun W ↦ ε * σ * (R W / sQ W) := by
      filter_upwards [hpY, hY_ev, hQY_ev] with W hW1 hW2 hW3 using hW1.trans (hprof_eq hW2 hW3)
    have hrhs := (hasDerivAt_fun_div
      (hasDerivAt_novikovSepSingularR σ hY).differentiableAt.hasDerivAt hsQY
      hsQY_pos.ne').const_mul (ε * σ)
    have hd_eq : deriv U (z Y) * (Q Y)⁻¹ =
        ε * σ * ((deriv R Y * sQ Y - R Y * deriv sQ Y) / sQ Y ^ 2) :=
      (hUY.hasDerivAt.comp Y hzY).unique (hrhs.congr_of_eventuallyEq heq_loc)
    rw [Real.sq_sqrt hQY.le] at hd_eq
    apply mul_right_cancel₀ (inv_ne_zero hQY.ne'); rw [hd_eq]; field_simp [hQY.ne']
  have hM_ev : (fun Y ↦ U (z Y) - deriv (deriv U) (z Y)) =ᶠ[𝓝 Z]
      fun Y ↦ ε * σ * Q Y ^ (3 / 2 : ℝ) := by
    filter_upwards [hZ_ev, hQpos, hz_deriv, hz_cont.eventually hU2, hsQ_diff, hQode, hparam,
      hU'_ev.eventually_nhds] with Y hY hQY hzY hU2Y ⟨hsQY, hsQ2Y⟩ hodeY hpY hU'Y_ev
    have hR1Y := (hasDerivAt_novikovSepSingularR σ hY).differentiableAt.hasDerivAt
    have hR2Y : DifferentiableAt ℝ (deriv R) Y := by
      have hevR : deriv R =ᶠ[𝓝 Y] fun W ↦ σ / (6 * Real.sqrt (W / 3)) := by
        filter_upwards [eventually_gt_nhds hY] with W hW using deriv_novikovSepSingularR σ hW
      exact ((differentiableAt_const σ).div
        (((differentiableAt_id.div_const 3).sqrt (div_pos hY (by norm_num)).ne').const_mul 6)
        (by positivity)).congr_of_eventuallyEq hevR
    have hrhs2 : HasDerivAt (fun W ↦ ε * σ * (deriv R W * sQ W - R W * deriv sQ W))
        (ε * σ * (deriv (deriv R) Y * sQ Y - R Y * deriv (deriv sQ) Y)) Y :=
      ((hasDerivAt_fun_sub (hasDerivAt_fun_mul hR2Y.hasDerivAt hsQY)
        (hasDerivAt_fun_mul hR1Y hsQ2Y.hasDerivAt)).const_mul (ε * σ)).congr_deriv (by ring)
    have hd2_eq := (hU2Y.hasDerivAt.comp Y hzY).unique (hrhs2.congr_of_eventuallyEq hU'Y_ev)
    have hU''Y : deriv (deriv U) (z Y) =
        ε * σ * Q Y * (deriv (deriv R) Y * sQ Y - R Y * deriv (deriv sQ) Y) := by
      apply mul_right_cancel₀ (inv_ne_zero hQY.ne'); rw [hd2_eq]; field_simp [hQY.ne']
    have hsk := (novikovSimSKSecondODE_singularR_iff_secondOrderQODE Q hσ hY).mpr hodeY
    rw [novikovSimSKSecondODE_iff] at hsk
    have hsQY_pos : 0 < sQ Y := Real.sqrt_pos.mpr hQY
    have hRY_ne : R Y ≠ 0 := fun h0 ↦ by
      have hsq := novikovSepSingularR_sq hσ hY.le
      rw [show novikovSepSingularR σ = R from rfl, h0] at hsq; norm_num at hsq; linarith
    have hQ_sQ : Q Y = sQ Y ^ 2 := (Real.sq_sqrt hQY.le).symm
    have hQ32 : Q Y ^ (3 / 2 : ℝ) = sQ Y ^ 3 := by
      rw [hQ_sQ, ← Real.rpow_natCast (sQ Y) 2, ← Real.rpow_mul hsQY_pos.le,
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    change U (z Y) - deriv (deriv U) (z Y) = ε * σ * Q Y ^ (3 / 2 : ℝ)
    rw [hpY, hprof_eq hY hQY, hU''Y, hQ32]
    rw [show deriv (deriv (fun W ↦ Real.sqrt (Q W))) Y = deriv (deriv sQ) Y from rfl,
      show Real.sqrt (Q Y) = sQ Y from rfl, show novikovSepSingularR σ = R from rfl] at hsk
    rw [hQ_sQ] at hsk ⊢; field_simp [hsQY_pos.ne', hRY_ne] at hsk ⊢
    linear_combination ε * σ * hsk
  have hMZ0 : U (z Z) - deriv (deriv U) (z Z) = ε * σ * Q Z ^ (3 / 2 : ℝ) := hM_ev.self_of_nhds
  refine ⟨by rw [novikovSimProfileM_def]; exact hMZ0, ?_⟩
  have hQZ : 0 < Q Z := hQpos.self_of_nhds
  have hdM_eq := ((hasDerivAt_fun_sub hU1.self_of_nhds.hasDerivAt hU3.hasDerivAt).comp Z
    hz_deriv.self_of_nhds).unique (((hQ1.self_of_nhds.hasDerivAt.rpow_const (p := (3 / 2 : ℝ))
      (Or.inl hQZ.ne')).const_mul (ε * σ)).congr_of_eventuallyEq hM_ev)
  have hUsq_ev : (fun Y ↦ U (z Y) ^ 2) =ᶠ[𝓝 Z] fun Y ↦ Y / (3 * Q Y) := by
    filter_upwards [hparam, hZ_ev, hQpos] with Y hpY hY hQY
    rw [hpY, novikovSepProfileU_def, mul_pow, hε, one_mul, Real.sq_sqrt (by positivity)]
  have hUsqZ : U (z Z) ^ 2 = Z / (3 * Q Z) := hUsq_ev.self_of_nhds
  have hdUsq_eq := ((hasDerivAt_sq hU1.self_of_nhds.hasDerivAt).comp Z
    hz_deriv.self_of_nhds).unique ((hasDerivAt_fun_div (hasDerivAt_id' Z)
      (hQ1.self_of_nhds.hasDerivAt.const_mul 3) (by positivity)).congr_of_eventuallyEq hUsq_ev)
  have hQ12 : Q Z ^ (3 / 2 - 1 : ℝ) * Q Z = Q Z ^ (3 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (Q Z)]; rw [← Real.rpow_add hQZ]; congr 1; ring
  have h3dM : deriv (deriv (deriv U)) (z Z) - deriv U (z Z) =
      -(ε * σ) * (3 / 2) * Q Z ^ (3 / 2 : ℝ) * deriv Q Z := by
    apply mul_right_cancel₀ (inv_ne_zero hQZ.ne')
    have h1 : (deriv U (z Z) - deriv (deriv (deriv U)) (z Z)) * (Q Z)⁻¹ =
        ε * σ * (deriv Q Z * (3 / 2) * Q Z ^ (3 / 2 - 1 : ℝ)) := hdM_eq
    have h2 : -(ε * σ) * (3 / 2) * Q Z ^ (3 / 2 : ℝ) * deriv Q Z * (Q Z)⁻¹ =
        -(ε * σ * (deriv Q Z * (3 / 2) * Q Z ^ (3 / 2 - 1 : ℝ))) := by
      rw [← hQ12]; field_simp [hQZ.ne']
    linarith
  have hUU' : 3 * U (z Z) * deriv U (z Z) - 1 / 2 = -Z * deriv Q Z / (2 * Q Z) := by
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 / 3 : ℝ) ≠ 0) (inv_ne_zero hQZ.ne'))
    have h1 : 2 * U (z Z) * deriv U (z Z) * (Q Z)⁻¹ =
        (1 * (3 * Q Z) - Z * (3 * deriv Q Z)) / (3 * Q Z) ^ 2 := hdUsq_eq
    field_simp [hQZ.ne'] at h1 ⊢; linarith
  rw [novikovSimThirdOrderODE_iff, novikovSimThirdOrderResidual_def, add_zero, hUsqZ, h3dM, hUU',
    show deriv (deriv U) (z Z) - U (z Z) = -(U (z Z) - deriv (deriv U) (z Z)) by ring, hMZ0]
  field_simp [hQZ.ne']; ring

private theorem contDiffAt_derivs3 {U : ℝ → ℝ} {x : ℝ} (hU : ContDiffAt ℝ ∞ U x) :
    (∀ᶠ w in 𝓝 x, DifferentiableAt ℝ U w) ∧
      (∀ᶠ w in 𝓝 x, DifferentiableAt ℝ (deriv U) w) ∧
      DifferentiableAt ℝ (deriv (deriv U)) x := by
  have h1 : ContDiffAt ℝ 1 U x := hU.of_le (by simp)
  have hd1 : ContDiffAt ℝ 1 (deriv U) x :=
    (hU.derivWithin (m := ∞) (by simp)).of_le (by simp)
  have hd2 := (hU.derivWithin (m := ∞) (by simp)).derivWithin (m := ∞) (by simp)
  exact ⟨(h1.eventually (by simp)).mono fun _ hw ↦ hw.differentiableAt (by simp),
    (hd1.eventually (by simp)).mono fun _ hw ↦ hw.differentiableAt (by simp),
    hd2.differentiableAt (by simp)⟩

/-- **Local-Inverse Smooth Spacetime Solution Theorem (Theorem 3.11 PDE Bridge)**: given any
$\sigma, \varepsilon \in \{-1, 1\}$, $Z_1 > 0$, $Z_0, c \in \mathbb{R}$, and $Q : \mathbb{R} \to
\mathbb{R}$ that is positive at $Z_1$, $C^\infty$ near $Z_1$, has $Q^{-1}$ interval-integrable on
$[Z_0, Z_1]$, and solves `novikovSepSecondOrderQODE σ Q` near $Z_1$, local inversion of
`novikovSepCoordZ Q Z₀ c` yields an open neighborhood $S$ of $z_1 = \mathrm{novikovSepCoordZ}(Q,
Z_0, c, Z_1)$, a $C^\infty$ local inverse $Z_{\mathrm{inv}}$, and a $C^\infty$ profile $U$ on $S$
solving `novikovSimThirdOrderODE 0 U` such that `cubicSeparableAnsatz U` is $C^\infty$ on
$S \times (0, \infty)$ and solves Novikov's PDE in both momentum and expanded forms. -/
theorem novikovSep_exists_smooth_spacetime_solution {σ ε Z₀ c Z₁ : ℝ}
    (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1) (hZ₁ : 0 < Z₁) (Q : ℝ → ℝ)
    (hQpos : 0 < Q Z₁) (hQ_cd : ∀ᶠ Y in 𝓝 Z₁, ContDiffAt ℝ ∞ Q Y)
    (hQ_int : IntervalIntegrable (fun s ↦ (Q s)⁻¹) volume Z₀ Z₁)
    (hQode : ∀ᶠ Y in 𝓝 Z₁, novikovSepSecondOrderQODE σ Q Y) :
    ∃ (S : Set ℝ) (Z_inv U : ℝ → ℝ),
      IsOpen S ∧ novikovSepCoordZ Q Z₀ c Z₁ ∈ S ∧
      ContDiffOn ℝ ∞ Z_inv S ∧ ContDiffOn ℝ ∞ U S ∧
      Z_inv (novikovSepCoordZ Q Z₀ c Z₁) = Z₁ ∧
      (∀ z ∈ S, 0 < Z_inv z ∧ 0 < Q (Z_inv z) ∧
        novikovSepCoordZ Q Z₀ c (Z_inv z) = z ∧
        U z = novikovSepProfileU ε Q (Z_inv z) ∧
        0 < ε * U z ∧
        novikovSimProfileM U z = ε * σ * Q (Z_inv z) ^ (3 / 2 : ℝ) ∧
        novikovSimThirdOrderODE 0 U z) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (cubicSeparableAnsatz U)) (S ×ˢ Ioi 0) ∧
      (∀ x ∈ S, ∀ t > 0,
        novikovMomentumResidual (cubicSeparableAnsatz U) x t = 0 ∧
          novikovExpandedResidual (cubicSeparableAnsatz U) x t = 0) := by
  set zf := novikovSepCoordZ Q Z₀ c; set z₁ := zf Z₁
  rcases Metric.eventually_nhds_iff_ball.mp
      ((eventually_gt_nhds hZ₁).and ((hQ_cd.self_of_nhds.continuousAt.eventually
        (lt_mem_nhds hQpos)).and (hQ_cd.and hQode))) with ⟨r, hr, hball⟩
  have hQinv_on : ContinuousOn (fun s ↦ (Q s)⁻¹) (Metric.ball Z₁ r) :=
    continuousOn_of_forall_continuousAt fun Y hY ↦
      (hball Y hY).2.2.1.continuousAt.inv₀ (hball Y hY).2.1.ne'
  have hint_on :
      ∀ {Y}, Y ∈ Metric.ball Z₁ r → IntervalIntegrable (fun s ↦ (Q s)⁻¹) volume Z₀ Y :=
    fun hY ↦ hQ_int.trans (hQinv_on.mono (uIcc_subset_ball hY)).intervalIntegrable
  have hzf_cd_on : ∀ {Y}, Y ∈ Metric.ball Z₁ r → ContDiffAt ℝ ∞ zf Y := fun {Y} hY ↦
    (contDiffAt_infty_intervalIntegral (hint_on hY)
      ((hball Y hY).2.2.1.inv (hball Y hY).2.1.ne')).add contDiffAt_const
  let equivAt (Y : ℝ) (hY : 0 < Q Y) : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (Q Y)⁻¹ (inv_ne_zero hY.ne'))
  have hzf_fderiv_on : ∀ {Y}, (hY : Y ∈ Metric.ball Z₁ r) →
      HasFDerivAt zf (equivAt Y (hball Y hY).2.1 : ℝ →L[ℝ] ℝ) Y := fun {Y} hY ↦ by
    have hcont_ev : ∀ᶠ W in 𝓝 Y, ContinuousAt (fun s ↦ (Q s)⁻¹) W := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hY] with W hW
        using (hball W hW).2.2.1.continuousAt.inv₀ (hball W hW).2.1.ne'
    have hsd : HasStrictDerivAt zf (Q Y)⁻¹ Y :=
      ((eventually_hasStrictDerivAt_intervalIntegral (hint_on hY)
        hcont_ev).self_of_nhds).add_const c
    exact (hsd.hasStrictFDerivAt_equiv (inv_ne_zero (hball Y hY).2.1.ne')).hasFDerivAt
  have hZ₁_ball : Z₁ ∈ Metric.ball Z₁ r := Metric.mem_ball_self hr
  let e := (hzf_cd_on hZ₁_ball).toOpenPartialHomeomorph zf (hzf_fderiv_on hZ₁_ball) (by simp)
  have he_coe : (e : ℝ → ℝ) = zf :=
    ContDiffAt.toOpenPartialHomeomorph_coe (hzf_cd_on hZ₁_ball) (hzf_fderiv_on hZ₁_ball) (by simp)
  set Z_inv : ℝ → ℝ := ⇑e.symm
  set S : Set ℝ := e.target ∩ Z_inv ⁻¹' Metric.ball Z₁ r
  have hS_open : IsOpen S := e.isOpen_inter_preimage_symm Metric.isOpen_ball
  have hZinv_z₁ : Z_inv z₁ = Z₁ := by
    dsimp only [Z_inv, z₁]; rw [← he_coe]
    exact e.left_inv (ContDiffAt.mem_toOpenPartialHomeomorph_source
      (hzf_cd_on hZ₁_ball) (hzf_fderiv_on hZ₁_ball) (by simp))
  have hz₁S : z₁ ∈ S := ⟨ContDiffAt.image_mem_toOpenPartialHomeomorph_target
    (hzf_cd_on hZ₁_ball) (hzf_fderiv_on hZ₁_ball) (by simp), by simp [hZinv_z₁, hr]⟩
  have hZinv_cd : ∀ {z}, z ∈ S → ContDiffAt ℝ ∞ Z_inv z := fun {z} hz ↦ by
    apply e.contDiffAt_symm hz.1 (f₀' := equivAt (Z_inv z) (hball _ hz.2).2.1)
    · rw [he_coe]; exact hzf_fderiv_on hz.2
    · rw [he_coe]; exact hzf_cd_on hz.2
  set U : ℝ → ℝ := fun z ↦ novikovSepProfileU ε Q (Z_inv z)
  have hU_cd : ∀ {z}, z ∈ S → ContDiffAt ℝ ∞ U z := fun {z} hz ↦ by
    rcases hball (Z_inv z) hz.2 with ⟨hYpos, hQYpos, hQcdY, _⟩
    have hprof : ContDiffAt ℝ ∞ (novikovSepProfileU ε Q) (Z_inv z) := by
      change ContDiffAt ℝ ∞ (fun W ↦ ε * Real.sqrt (W / (3 * Q W))) (Z_inv z)
      exact contDiffAt_const.mul ((contDiffAt_id.div (contDiffAt_const.mul hQcdY)
        (by positivity)).sqrt (div_pos hYpos (by positivity)).ne')
    exact hprof.comp z (hZinv_cd hz)
  have hans_on : ContDiffOn ℝ ∞ (Function.uncurry (cubicSeparableAnsatz U)) (S ×ˢ Ioi 0) := by
    intro p hp
    change ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ ↦ q.2 ^ (-(1 / 2 : ℝ)) * U q.1) (S ×ˢ Ioi 0) p
    exact ((contDiffAt_snd.rpow_const_of_ne (ne_of_gt hp.2)).mul
      ((hU_cd hp.1).comp p contDiffAt_fst)).contDiffWithinAt
  have hS_all : ∀ z ∈ S, 0 < Z_inv z ∧ 0 < Q (Z_inv z) ∧ zf (Z_inv z) = z ∧
      U z = novikovSepProfileU ε Q (Z_inv z) ∧ 0 < ε * U z ∧
      novikovSimProfileM U z = ε * σ * Q (Z_inv z) ^ (3 / 2 : ℝ) ∧
      novikovSimThirdOrderODE 0 U z := by
    intro z hz; set Y₁ := Z_inv z
    have hzf_z : zf Y₁ = z := by dsimp only [Y₁, Z_inv]; rw [← he_coe]; exact e.right_inv hz.1
    rcases hball Y₁ hz.2 with ⟨hY₁_pos, hQY₁_pos, _, _⟩
    have hnhdsY₁ : e.source ∩ Metric.ball Z₁ r ∈ 𝓝 Y₁ :=
      (e.open_source.inter Metric.isOpen_ball).mem_nhds ⟨e.map_target hz.1, hz.2⟩
    have hQpos_ev : ∀ᶠ Y in 𝓝 Y₁, 0 < Q Y :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz.2) fun Y hY ↦ (hball Y hY).2.1
    have hQ1_ev : ∀ᶠ Y in 𝓝 Y₁, DifferentiableAt ℝ Q Y :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz.2)
        fun Y hY ↦ (hball Y hY).2.2.1.differentiableAt (by simp)
    have hQ2_ev : ∀ᶠ Y in 𝓝 Y₁, DifferentiableAt ℝ (deriv Q) Y :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz.2) fun Y hY ↦
        ((hball Y hY).2.2.1.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
    have hQode_ev : ∀ᶠ Y in 𝓝 Y₁, novikovSepSecondOrderQODE σ Q Y :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz.2) fun Y hY ↦ (hball Y hY).2.2.2
    have hparam_ev : ∀ᶠ Y in 𝓝 Y₁, U (zf Y) = novikovSepProfileU ε Q Y := by
      filter_upwards [hnhdsY₁] with Y hY
      dsimp only [U, Z_inv]; rw [← he_coe, e.left_inv hY.1]
    rcases contDiffAt_derivs3 (hzf_z.symm ▸ hU_cd hz) with ⟨hU1_ev, hU2_ev, hU3_at⟩
    rcases novikovSep_solves_thirdOrderODE hσ hε hY₁_pos Q U (hint_on hz.2) hQpos_ev hQ1_ev
      hQ2_ev hQode_ev hU1_ev hU2_ev hU3_at hparam_ev with ⟨hM_at, hode_at⟩
    rw [show novikovSepCoordZ Q Z₀ c Y₁ = z from hzf_z] at hM_at hode_at
    have hεU : 0 < ε * U z := by
      dsimp only [U]; rw [novikovSepProfileU_def, ← mul_assoc, ← sq, hε, one_mul]
      exact Real.sqrt_pos.mpr (div_pos hY₁_pos (by positivity))
    exact ⟨hY₁_pos, hQY₁_pos, hzf_z, rfl, hεU, hM_at, hode_at⟩
  refine ⟨S, Z_inv, U, hS_open, hz₁S, fun _ hz ↦ (hZinv_cd hz).contDiffWithinAt,
    fun _ hz ↦ (hU_cd hz).contDiffWithinAt, hZinv_z₁, hS_all, hans_on, fun x hx t ht ↦ ?_⟩
  rcases contDiffAt_derivs3 (hU_cd hx) with ⟨hU1, hU2, hU3⟩
  rw [← novikovSimAnsatz_zero_eq_cubicSeparableAnsatz]
  exact novikovSimAnsatz_solves_novikovPDE 0 U x ht
    (by rw [novikovSimCoord_zero]; exact hU1) (by rw [novikovSimCoord_zero]; exact hU2)
    (by rw [novikovSimCoord_zero]; exact hU3)
    (by rw [novikovSimCoord_zero]; exact (hS_all x hx).2.2.2.2.2.2)

/-- **Concrete Unconditional Modified-Bessel Spacetime Witness ($\sigma = 1$, $I_0 + K_0$)**:
setting $A = 1$, $B = 1$, $Z_0 = 3$, $C = 1$, $c = 0$, and $\varepsilon = 1$ yields a $C^\infty$
separable solution $u(x, t) = t^{-1/2} U(x)$ of Novikov's PDE around $(0, 1)$ with $U(0) > 0$
and positive momentum $M(0) > 0$. -/
theorem novikovSep_exists_modBessel_smooth_spacetime_witness :
    let ψ := novikovSepModBesselPsi 1 1
    let Q := novikovSepQuadratureQ ψ 3 1
    ∃ (S : Set ℝ) (Z_inv U : ℝ → ℝ),
      IsOpen S ∧ (0 : ℝ) ∈ S ∧
      ContDiffOn ℝ ∞ Z_inv S ∧ ContDiffOn ℝ ∞ U S ∧
      Z_inv 0 = 3 ∧
      (∀ z ∈ S, 0 < Z_inv z ∧
        novikovSepCoordZ Q 3 0 (Z_inv z) = z ∧
        U z = novikovSepProfileU 1 Q (Z_inv z) ∧
        0 < U z ∧ 0 < novikovSimProfileM U z ∧
        novikovSimThirdOrderODE 0 U z) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (cubicSeparableAnsatz U)) (S ×ˢ Ioi 0) ∧
      (∀ x ∈ S, ∀ t > 0,
        novikovMomentumResidual (cubicSeparableAnsatz U) x t = 0 ∧
          novikovExpandedResidual (cubicSeparableAnsatz U) x t = 0) := by
  dsimp only; set ψ := novikovSepModBesselPsi 1 1; set Q := novikovSepQuadratureQ ψ 3 1
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hψ_pos : ∀ {Y}, 0 < Y → 0 < ψ Y := fun hY ↦
    novikovSepModBesselPsi_pos (by norm_num) (by norm_num) (by norm_num) hY
  have hQ3_pos : 0 < Q 3 := by
    have hQ3 : Q 3 = 2 * ψ 3 ^ 2 := by
      dsimp only [Q]; rw [novikovSepQuadratureQ_def, intervalIntegral.integral_same]; ring
    rw [hQ3]; exact mul_pos two_pos (sq_pos_of_pos (hψ_pos h3))
  have hQ_cd : ∀ᶠ Y in 𝓝 (3 : ℝ), ContDiffAt ℝ ∞ Q Y := by
    filter_upwards [eventually_gt_nhds h3] with Y hY
    have hcont : ContinuousOn (fun s ↦ (ψ s ^ 2)⁻¹) (uIcc 3 Y) :=
      (((contDiffOn_novikovSepModBesselPsi 1 1).continuousOn.mono (uIcc_subset_Ioi h3 hY)).pow
        2).inv₀ fun s hs ↦ pow_ne_zero 2 (hψ_pos (uIcc_subset_Ioi h3 hY hs)).ne'
    exact contDiffAt_novikovSepQuadratureQ ψ 3 1 hcont.intervalIntegrable (hψ_pos hY).ne'
      (contDiffAt_novikovSepModBesselPsi 1 1 hY)
  have hQode_ev : ∀ᶠ Y in 𝓝 (3 : ℝ), novikovSepSecondOrderQODE 1 Q Y := by
    filter_upwards [eventually_gt_nhds h3,
      hQ_cd.self_of_nhds.continuousAt.eventually (lt_mem_nhds hQ3_pos)] with Y hY hQY
    exact novikovSepModBesselQuadrature_solves_secondOrderQODE 1 1 3 1 h3 hY
      (fun s hs ↦ (hψ_pos (uIcc_subset_Ioi h3 hY hs)).ne') hQY
  have hz3 : novikovSepCoordZ Q 3 0 3 = 0 := by
    rw [novikovSepCoordZ_def, intervalIntegral.integral_same, add_zero]
  rcases novikovSep_exists_smooth_spacetime_solution (σ := 1) (ε := 1) (Z₀ := 3) (c := 0)
      (by norm_num) (by norm_num) h3 Q hQ3_pos hQ_cd IntervalIntegrable.refl hQode_ev with
    ⟨S, Z_inv, U, hS_open, hzS, hZinv_cd, hU_cd, hZinv_0, hS_all, hans_cd, hpde⟩
  rw [hz3] at hzS hZinv_0
  refine ⟨S, Z_inv, U, hS_open, hzS, hZinv_cd, hU_cd, hZinv_0, fun z hz ↦ ?_, hans_cd, hpde⟩
  rcases hS_all z hz with ⟨hZpos, hQZpos, hcoord, hUeq, hUpos, hMeq, hode⟩
  rw [one_mul] at hUpos
  exact ⟨hZpos, hcoord, hUeq, hUpos,
    by rw [hMeq, one_mul, one_mul]; exact Real.rpow_pos_of_pos hQZpos _, hode⟩

/-- **Concrete Unconditional Bessel Spacetime Witness ($\sigma = -1$, $J_0$)**: evaluating at
$Z_0 = \mathrm{novikovSimZFromEta}(\mathrm{besselJZero}(1) / 2) > 0$ (strictly below the first
positive zero of $J_0$) with $A = 1$, $B = 0$, $C = 1$, $c = 0$, and $\varepsilon = 1$ yields a
$C^\infty$ separable Bessel solution $u(x, t) = t^{-1/2} U(x)$ of Novikov's PDE around $(0, 1)$
with $U(0) > 0$ and negative momentum $M(0) < 0$. -/
theorem novikovSep_exists_bessel_smooth_spacetime_witness :
    let Z₀ := novikovSimZFromEta (Real.besselJZero 1 / 2)
    let ψ := novikovSepBesselPsi 1 0
    let Q := novikovSepQuadratureQ ψ Z₀ 1
    0 < Z₀ ∧
    ∃ (S : Set ℝ) (Z_inv U : ℝ → ℝ),
      IsOpen S ∧ (0 : ℝ) ∈ S ∧
      ContDiffOn ℝ ∞ Z_inv S ∧ ContDiffOn ℝ ∞ U S ∧
      Z_inv 0 = Z₀ ∧
      (∀ z ∈ S, 0 < Z_inv z ∧
        novikovSepCoordZ Q Z₀ 0 (Z_inv z) = z ∧
        U z = novikovSepProfileU 1 Q (Z_inv z) ∧
        0 < U z ∧ novikovSimProfileM U z < 0 ∧
        novikovSimThirdOrderODE 0 U z) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (cubicSeparableAnsatz U)) (S ×ˢ Ioi 0) ∧
      (∀ x ∈ S, ∀ t > 0,
        novikovMomentumResidual (cubicSeparableAnsatz U) x t = 0 ∧
          novikovExpandedResidual (cubicSeparableAnsatz U) x t = 0) := by
  dsimp only; set η₀ := Real.besselJZero 1 / 2; set Z₀ := novikovSimZFromEta η₀
  set ψ := novikovSepBesselPsi 1 0; set Q := novikovSepQuadratureQ ψ Z₀ 1
  have hj1_pos : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
  have hη₀_pos : 0 < η₀ := half_pos hj1_pos
  have hZ₀_pos : 0 < Z₀ := by dsimp only [Z₀]; rw [novikovSimZFromEta_def]; positivity
  refine ⟨hZ₀_pos, ?_⟩
  have hJ_ne : Real.besselJ 0 η₀ ≠ 0 := fun h0 ↦ by
    rcases (Real.besselJ_zero_eq_zero_iff_exists_besselJZero hη₀_pos).mp h0 with ⟨k, hk, hηk⟩
    have := Real.strictMono_besselJZero.monotone hk; dsimp only [η₀] at hηk; linarith
  have hψZ₀_ne : ψ Z₀ ≠ 0 := by
    dsimp only [ψ]
    rw [novikovSepBesselPsi_def, novikovSimEtaCoord_zFromEta hη₀_pos.le, one_mul, zero_mul,
      add_zero]
    exact mul_ne_zero (Real.sqrt_pos.mpr hZ₀_pos).ne' hJ_ne
  have hQZ₀_pos : 0 < Q Z₀ := by
    have hQZ₀ : Q Z₀ = 2 * ψ Z₀ ^ 2 := by
      dsimp only [Q]; rw [novikovSepQuadratureQ_def, intervalIntegral.integral_same]; ring
    rw [hQZ₀]; exact mul_pos two_pos (sq_pos_of_ne_zero hψZ₀_ne)
  have hψ_cd0 : ContDiffAt ℝ ∞ ψ Z₀ := contDiffAt_novikovSepBesselPsi 1 0 hZ₀_pos
  rcases Metric.eventually_nhds_iff_ball.mp
      ((eventually_gt_nhds hZ₀_pos).and (hψ_cd0.continuousAt.eventually_ne hψZ₀_ne)) with
    ⟨r, hr, hball⟩
  have hQ_cd : ∀ᶠ Y in 𝓝 Z₀, ContDiffAt ℝ ∞ Q Y := by
    filter_upwards [Metric.ball_mem_nhds Z₀ hr] with Y hY
    have hcont : ContinuousOn (fun s ↦ (ψ s ^ 2)⁻¹) (uIcc Z₀ Y) :=
      (((contDiffOn_novikovSepBesselPsi 1 0).continuousOn.mono
        (uIcc_subset_Ioi hZ₀_pos (hball Y hY).1)).pow 2).inv₀
        fun s hs ↦ pow_ne_zero 2 (hball s (uIcc_subset_ball hY hs)).2
    exact contDiffAt_novikovSepQuadratureQ ψ Z₀ 1 hcont.intervalIntegrable (hball Y hY).2
      (contDiffAt_novikovSepBesselPsi 1 0 (hball Y hY).1)
  have hQode_ev : ∀ᶠ Y in 𝓝 Z₀, novikovSepSecondOrderQODE (-1) Q Y := by
    filter_upwards [Metric.ball_mem_nhds Z₀ hr,
      hQ_cd.self_of_nhds.continuousAt.eventually (lt_mem_nhds hQZ₀_pos)] with Y hY hQY
    exact novikovSepBesselQuadrature_solves_secondOrderQODE 1 0 Z₀ 1 hZ₀_pos (hball Y hY).1
      (fun s hs ↦ (hball s (uIcc_subset_ball hY hs)).2) hQY
  have hzZ₀ : novikovSepCoordZ Q Z₀ 0 Z₀ = 0 := by
    rw [novikovSepCoordZ_def, intervalIntegral.integral_same, add_zero]
  rcases novikovSep_exists_smooth_spacetime_solution (σ := -1) (ε := 1) (Z₀ := Z₀) (c := 0)
      (by norm_num) (by norm_num) hZ₀_pos Q hQZ₀_pos hQ_cd IntervalIntegrable.refl hQode_ev with
    ⟨S, Z_inv, U, hS_open, hzS, hZinv_cd, hU_cd, hZinv_0, hS_all, hans_cd, hpde⟩
  rw [hzZ₀] at hzS hZinv_0
  refine ⟨S, Z_inv, U, hS_open, hzS, hZinv_cd, hU_cd, hZinv_0, fun z hz ↦ ?_, hans_cd, hpde⟩
  rcases hS_all z hz with ⟨hZpos, hQZpos, hcoord, hUeq, hUpos, hMeq, hode⟩
  rw [one_mul] at hUpos
  have hMneg : novikovSimProfileM U z < 0 := by
    rw [hMeq]; have := Real.rpow_pos_of_pos hQZpos (3 / 2 : ℝ); linarith
  exact ⟨hZpos, hcoord, hUeq, hUpos, hMneg, hode⟩

end Papers.arxiv_2205_14767
end
