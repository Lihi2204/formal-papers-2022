module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Aramini, Nicolò Brizio, Stefano
   Negro, Roberto Tateo, "Deforming the ODE/IM correspondence with
   $\mathrm{T}\bar{\mathrm{T}}$", arXiv:2212.13957 (v1), https://arxiv.org/abs/2212.13957, DOI:
   https://doi.org/10.1007/JHEP03(2023)084. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13957.Defs
public import TauCeti.Analysis.ODE.LiouvilleTransformation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Monster Potential and Liouville Transformation

Formalization of the monster potential and Liouville transformation in Appendix A of
`arXiv:2212.13957v1` (Eqs. `(A.4)`, `(A.6)`–`(A.10)`): the real and complex-singularity monster
potentials `monsterPot`/`monsterPotC`, the Liouville coordinate and wave-function transformation
`wkbYCoord`/`wkbPsiHat` organizing the WKB expansion in a single small parameter `ε`, the exact
Liouville potential and Schrödinger reductions (`liouvillePotential_monsterPot`,
`monster_liouville_schrodinger_iff`, `monsterPotC_liouville_eq`,
`monsterPotC_liouville_schrodinger_iff`), and explicit counterexamples for the printed statement
clarifications in `(A.4)` and `(A.8)`.

## Main declarations

* `Papers.arxiv_2212_13957.monsterPot`, `monsterPotC`, `wkbLambda`, `wkbEps`, `wkbYCoord`,
  `wkbPsiHat`, `wkbPotQ`, `wkbXiPot`, `wkbXiPotC`: real and complex-singularity monster potentials,
  Liouville wave-function rescaling, and transformed WKB potentials.
* `Papers.arxiv_2212_13957.psiCFT_wkbYCoord_eq_wkbPsiHat`,
  `wkbPsiHat_eq_const_mul_liouvilleTransform`, `liouvillePotential_monsterPot`,
  `monster_liouville_schrodinger_iff`, `monsterPotC_liouville_eq`,
  `monsterPotC_liouville_schrodinger_iff`: exact Liouville transformations for real and complex
  cone singularities.
* `Papers.arxiv_2212_13957.erratum_eqA4_monsterPot_counterexample`,
  `erratum_eqA8_wkbPotQ_counterexample`: witnesses for statement clarifications in `(A.4)` and
  `(A.8)`.

## Source correspondence

`main.tex` (`arXiv:2212.13957v1`), Appendix A, equations
`\eqref{u:monster}`–`\eqref{eq:xi}` (`(A.4)`, `(A.6)`–`(A.10)`).

## Formalization notes

1. In `(A.4)` (`\eqref{u:monster}`), the centrifugal term is printed as `l(l+1)/y` with
   `+2 d²/dy² ∑ log(...)` instead of `l(l+1)/y² - 2 d²/dy² ∑ log(...)` required by
   `\eqref{eq:ms}`–`\eqref{eq:xi}`.
2. In `(A.8)` (`q(\hat{y})`), the prefactor is printed as `\hat{y}^{1/\lambda}` instead of
   `\hat{y}^{1/\lambda - 2}`.
-/

public section

open Complex Filter TauCeti
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2212_13957

/-! ### Monster potential, Liouville transformation, and discrepancies in (A.4) and (A.8) -/

section MonsterLiouville

/-- The corrected monster potential `V(y, {y_a}_{a=1}^L)` on `(0, ∞)`. -/
noncomputable def monsterPot (l α : ℝ) {L : ℕ} (ys : Fin L → ℝ) (y : ℝ) : ℝ :=
  l * (l + 1) / y ^ 2 -
    2 * ∑ a : Fin L, deriv (deriv (fun u : ℝ ↦ Real.log (u ^ (2 * α + 2) - ys a))) y

/-- The literal printed monster potential with `1/y` and `+2` log-sum sign. -/
noncomputable def monsterPotPrinted (l α : ℝ) {L : ℕ} (ys : Fin L → ℝ) (y : ℝ) : ℝ :=
  l * (l + 1) / y +
    2 * ∑ a : Fin L, deriv (deriv (fun u : ℝ ↦ Real.log (u ^ (2 * α + 2) - ys a))) y

/-- The WKB angular-momentum parameter `λ = l + 1/2`. -/
noncomputable def wkbLambda (l : ℝ) : ℝ := l + 1 / 2

/-- The WKB expansion parameter `ε = E^{-(α + 1)/(2α)}`. -/
noncomputable def wkbEps (α E : ℝ) : ℝ := E ^ (-(α + 1) / (2 * α))

/-- The Liouville coordinate change `y(\hat{y}) = E^{1/(2α)} \hat{y}^{1/(2l + 1)}`. -/
noncomputable def wkbYCoord (α l E yHat : ℝ) : ℝ :=
  E ^ (1 / (2 * α)) * yHat ^ (1 / (2 * l + 1))

/-- The Liouville-transformed wave function
`\hat{\psi}_{\mathrm{CFT}}(\hat{y}) = E^{l/(2\alpha)} \hat{y}^{l/(2l+1)} \psi_{\mathrm{CFT}}(y)`
with `y = wkbYCoord α l E \hat{y}`. -/
noncomputable def wkbPsiHat (α l E : ℝ) (ψCFT : ℝ → ℝ) (yHat : ℝ) : ℝ :=
  E ^ (l / (2 * α)) * yHat ^ (l / (2 * l + 1)) * ψCFT (wkbYCoord α l E yHat)

/-- The corrected leading WKB potential
`q(\hat{y}) = (1/(4λ²)) \hat{y}^{1/λ - 2} (\hat{y}^{α/λ} - 1)`. -/
noncomputable def wkbPotQ (α lam yHat : ℝ) : ℝ :=
  (1 / (4 * lam ^ 2)) * yHat ^ (1 / lam - 2) * (yHat ^ (α / lam) - 1)

/-- The literal printed leading WKB potential with `\hat{y}^{1/λ}`. -/
noncomputable def wkbPotQPrinted (α lam yHat : ℝ) : ℝ :=
  (1 / (4 * lam ^ 2)) * yHat ^ (1 / lam) * (yHat ^ (α / lam) - 1)

/-- The subleading WKB excited-state potential `\xi_L(\hat{y}, ε)`. -/
noncomputable def wkbXiPot (α lam : ℝ) {L : ℕ} (ys : Fin L → ℝ) (eps yHat : ℝ) : ℝ :=
  -(1 / lam) * ∑ a : Fin L,
      deriv (deriv (fun u : ℝ ↦ Real.log (u ^ ((α + 1) / lam) - eps ^ 2 * ys a))) yHat +
    ((2 * lam - 1) / lam ^ 3) * (α + 1) ^ 2 * yHat ^ ((α + 1) / lam - 2) *
      ∑ a : Fin L, eps ^ 2 * ys a / (yHat ^ ((α + 1) / lam) - eps ^ 2 * ys a) ^ 2

lemma monsterPot_def (l α : ℝ) {L : ℕ} (ys : Fin L → ℝ) (y : ℝ) :
    monsterPot l α ys y = l * (l + 1) / y ^ 2 -
      2 * ∑ a : Fin L, deriv (deriv (fun u : ℝ ↦ Real.log (u ^ (2 * α + 2) - ys a))) y := by rfl

lemma monsterPotPrinted_def (l α : ℝ) {L : ℕ} (ys : Fin L → ℝ) (y : ℝ) :
    monsterPotPrinted l α ys y = l * (l + 1) / y +
      2 * ∑ a : Fin L, deriv (deriv (fun u : ℝ ↦ Real.log (u ^ (2 * α + 2) - ys a))) y := by rfl

lemma wkbLambda_def (l : ℝ) : wkbLambda l = l + 1 / 2 := by rfl
lemma wkbEps_def (α E : ℝ) : wkbEps α E = E ^ (-(α + 1) / (2 * α)) := by rfl
lemma wkbYCoord_def (α l E yHat : ℝ) :
    wkbYCoord α l E yHat = E ^ (1 / (2 * α)) * yHat ^ (1 / (2 * l + 1)) := by rfl
lemma wkbPsiHat_def :
    wkbPsiHat = fun (α l E : ℝ) (ψCFT : ℝ → ℝ) (yHat : ℝ) ↦
      E ^ (l / (2 * α)) * yHat ^ (l / (2 * l + 1)) * ψCFT (wkbYCoord α l E yHat) := by rfl
@[simp] lemma wkbPsiHat_apply (α l E : ℝ) (ψCFT : ℝ → ℝ) (yHat : ℝ) :
    wkbPsiHat α l E ψCFT yHat =
      E ^ (l / (2 * α)) * yHat ^ (l / (2 * l + 1)) * ψCFT (wkbYCoord α l E yHat) := by rfl
lemma wkbPotQ_def (α lam yHat : ℝ) :
    wkbPotQ α lam yHat =
      (1 / (4 * lam ^ 2)) * yHat ^ (1 / lam - 2) * (yHat ^ (α / lam) - 1) := by rfl
lemma wkbPotQPrinted_def (α lam yHat : ℝ) :
    wkbPotQPrinted α lam yHat =
      (1 / (4 * lam ^ 2)) * yHat ^ (1 / lam) * (yHat ^ (α / lam) - 1) := by rfl
lemma wkbXiPot_def (α lam : ℝ) {L : ℕ} (ys : Fin L → ℝ) (eps yHat : ℝ) :
    wkbXiPot α lam ys eps yHat =
      -(1 / lam) * ∑ a : Fin L,
          deriv (deriv (fun u : ℝ ↦ Real.log (u ^ ((α + 1) / lam) - eps ^ 2 * ys a))) yHat +
        ((2 * lam - 1) / lam ^ 3) * (α + 1) ^ 2 * yHat ^ ((α + 1) / lam - 2) *
          ∑ a : Fin L, eps ^ 2 * ys a / (yHat ^ ((α + 1) / lam) - eps ^ 2 * ys a) ^ 2 := by rfl

/-- First derivative of `log(u^m - c)` for `u > 0` and `u^m ≠ c`. -/
lemma deriv_log_rpow_sub (m c : ℝ) {u : ℝ} (hu : 0 < u) (hne : u ^ m - c ≠ 0) :
    deriv (fun t : ℝ ↦ Real.log (t ^ m - c)) u = m * u ^ (m - 1) / (u ^ m - c) := by
  have h1 := (((hasDerivAt_id u).rpow_const (p := m) (Or.inl hu.ne')).sub_const c).log hne
  simpa only [id_eq, one_mul] using h1.deriv

/-- Second derivative of `log(u^m - c)` for `u > 0` and `u^m ≠ c`. -/
lemma deriv_deriv_log_rpow_sub (m c : ℝ) {u : ℝ} (hu : 0 < u) (hne : u ^ m - c ≠ 0) :
    deriv (deriv (fun t : ℝ ↦ Real.log (t ^ m - c))) u =
      m * u ^ (m - 2) * (-u ^ m - (m - 1) * c) / (u ^ m - c) ^ 2 := by
  have hev : deriv (fun t : ℝ ↦ Real.log (t ^ m - c)) =ᶠ[𝓝 u]
      fun t : ℝ ↦ m * t ^ (m - 1) / (t ^ m - c) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ m - c) u :=
      ((Real.contDiffAt_rpow_const_of_ne (n := 1) hu.ne').continuousAt).sub continuousAt_const
    filter_upwards [Ioi_mem_nhds hu, hcont.eventually_ne hne] with t ht htne
    exact deriv_log_rpow_sub m c ht htne
  have hd_num := ((hasDerivAt_id u).rpow_const (p := m - 1) (Or.inl hu.ne')).const_mul m
  have hd_den := ((hasDerivAt_id u).rpow_const (p := m) (Or.inl hu.ne')).sub_const c
  have hd' : deriv (fun t : ℝ ↦ m * t ^ (m - 1) / (t ^ m - c)) u =
      (m * (1 * (m - 1) * u ^ (m - 1 - 1)) * (u ^ m - c) -
        m * u ^ (m - 1) * (1 * m * u ^ (m - 1))) / (u ^ m - c) ^ 2 :=
    (hd_num.fun_div hd_den hne).deriv
  rw [hev.deriv_eq, hd']
  have hpow : u ^ (m - 1 - 1) = u ^ (m - 2) := by congr 1; ring
  have hpow2 : u ^ (m - 1) * u ^ (m - 1) = u ^ (m - 2) * u ^ m := by
    rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
  rw [hpow]
  calc (m * (1 * (m - 1) * u ^ (m - 2)) * (u ^ m - c) -
        m * u ^ (m - 1) * (1 * m * u ^ (m - 1))) / (u ^ m - c) ^ 2
      = (m * (m - 1) * (u ^ (m - 2) * u ^ m) - m * (m - 1) * u ^ (m - 2) * c -
          m * m * (u ^ (m - 1) * u ^ (m - 1))) / (u ^ m - c) ^ 2 := by ring
    _ = m * u ^ (m - 2) * (-u ^ m - (m - 1) * c) / (u ^ m - c) ^ 2 := by rw [hpow2]; ring

/-- Explicit rational evaluation of `monsterPot` for `y > 0` away from roots. -/
theorem monsterPot_eq (l α : ℝ) {L : ℕ} (ys : Fin L → ℝ) {y : ℝ}
    (hy : 0 < y) (hne : ∀ a : Fin L, y ^ (2 * α + 2) - ys a ≠ 0) :
    monsterPot l α ys y = l * (l + 1) / y ^ 2 -
      2 * ∑ a : Fin L, (2 * α + 2) * y ^ (2 * α) * (-y ^ (2 * α + 2) - (2 * α + 1) * ys a) /
        (y ^ (2 * α + 2) - ys a) ^ 2 := by
  rw [monsterPot_def]; congr 2; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [deriv_deriv_log_rpow_sub (2 * α + 2) (ys a) hy (hne a),
    show 2 * α + 2 - 2 = 2 * α by ring, show 2 * α + 2 - 1 = 2 * α + 1 by ring]

/-- Complex-singularity monster potential `V(y, {y_a}_{a=1}^L)` for `y_a ∈ ℂ`. -/
noncomputable def monsterPotC (l α : ℝ) {L : ℕ} (ys : Fin L → ℂ) (y : ℂ) : ℂ :=
  (l : ℂ) * ((l : ℂ) + 1) / y ^ 2 -
    2 * ∑ a : Fin L,
      deriv (deriv (fun u : ℂ ↦ Complex.log (u ^ ((2 * α + 2 : ℝ) : ℂ) - ys a))) y

/-- Complex-singularity subleading WKB excited-state potential `\xi_L(\hat{y}, ε)` for
`y_a ∈ ℂ`. -/
noncomputable def wkbXiPotC (α lam : ℝ) {L : ℕ} (ys : Fin L → ℂ) (eps yHat : ℂ) : ℂ :=
  -(1 / (lam : ℂ)) * ∑ a : Fin L,
      deriv (deriv (fun u : ℂ ↦
        Complex.log (u ^ (((α + 1) / lam : ℝ) : ℂ) - eps ^ 2 * ys a))) yHat +
    (((2 * lam - 1) / lam ^ 3 : ℝ) : ℂ) * ((α + 1 : ℝ) : ℂ) ^ 2 *
      yHat ^ (((α + 1) / lam - 2 : ℝ) : ℂ) *
      ∑ a : Fin L, eps ^ 2 * ys a / (yHat ^ (((α + 1) / lam : ℝ) : ℂ) - eps ^ 2 * ys a) ^ 2

lemma monsterPotC_def (l α : ℝ) {L : ℕ} (ys : Fin L → ℂ) (y : ℂ) :
    monsterPotC l α ys y = (l : ℂ) * ((l : ℂ) + 1) / y ^ 2 -
      2 * ∑ a : Fin L,
        deriv (deriv (fun u : ℂ ↦ Complex.log (u ^ ((2 * α + 2 : ℝ) : ℂ) - ys a))) y := by rfl

lemma wkbXiPotC_def (α lam : ℝ) {L : ℕ} (ys : Fin L → ℂ) (eps yHat : ℂ) :
    wkbXiPotC α lam ys eps yHat =
      -(1 / (lam : ℂ)) * ∑ a : Fin L,
          deriv (deriv (fun u : ℂ ↦
            Complex.log (u ^ (((α + 1) / lam : ℝ) : ℂ) - eps ^ 2 * ys a))) yHat +
        (((2 * lam - 1) / lam ^ 3 : ℝ) : ℂ) * ((α + 1 : ℝ) : ℂ) ^ 2 *
          yHat ^ (((α + 1) / lam - 2 : ℝ) : ℂ) *
          ∑ a : Fin L,
            eps ^ 2 * ys a / (yHat ^ (((α + 1) / lam : ℝ) : ℂ) - eps ^ 2 * ys a) ^ 2 := by
  rfl

private lemma deriv_clog_cpow_sub (m : ℝ) (c : ℂ) {u : ℂ} (hu : u ∈ Complex.slitPlane)
    (hne : u ^ (m : ℂ) - c ∈ Complex.slitPlane) :
    deriv (fun t : ℂ ↦ Complex.log (t ^ (m : ℂ) - c)) u =
      (m : ℂ) * u ^ ((m - 1 : ℝ) : ℂ) / (u ^ (m : ℂ) - c) := by
  have h1 : HasDerivAt (fun t : ℂ ↦ t ^ (m : ℂ) - c)
      ((m : ℂ) * u ^ ((m - 1 : ℝ) : ℂ)) u := by
    have hd := ((hasDerivAt_id u).cpow_const (c := (m : ℂ)) hu).sub_const c
    rw [id_eq, mul_one, show (m : ℂ) - 1 = ((m - 1 : ℝ) : ℂ) by push_cast; ring] at hd
    exact hd
  exact (h1.clog hne).deriv

private lemma deriv_deriv_clog_cpow_sub (m : ℝ) (c : ℂ) {u : ℂ} (hu : u ∈ Complex.slitPlane)
    (hne : u ^ (m : ℂ) - c ∈ Complex.slitPlane) :
    deriv (deriv (fun t : ℂ ↦ Complex.log (t ^ (m : ℂ) - c))) u =
      (m : ℂ) * u ^ ((m - 2 : ℝ) : ℂ) * (-u ^ (m : ℂ) - ((m - 1 : ℝ) : ℂ) * c) /
        (u ^ (m : ℂ) - c) ^ 2 := by
  have hev : deriv (fun t : ℂ ↦ Complex.log (t ^ (m : ℂ) - c)) =ᶠ[𝓝 u]
      fun t : ℂ ↦ (m : ℂ) * t ^ ((m - 1 : ℝ) : ℂ) / (t ^ (m : ℂ) - c) := by
    have hcont : ContinuousAt (fun t : ℂ ↦ t ^ (m : ℂ) - c) u :=
      ((differentiableAt_id.cpow_const hu).continuousAt).sub continuousAt_const
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hu,
      hcont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hne)] with t ht htne
    exact deriv_clog_cpow_sub m c ht htne
  have hd_num : HasDerivAt (fun t : ℂ ↦ (m : ℂ) * t ^ ((m - 1 : ℝ) : ℂ))
      ((m : ℂ) * (((m - 1 : ℝ) : ℂ) * u ^ ((m - 2 : ℝ) : ℂ))) u := by
    have hd := ((hasDerivAt_id u).cpow_const (c := ((m - 1 : ℝ) : ℂ)) hu).const_mul (m : ℂ)
    rw [id_eq, mul_one,
      show ((m - 1 : ℝ) : ℂ) - 1 = ((m - 2 : ℝ) : ℂ) by push_cast; ring] at hd
    exact hd
  have hd_den : HasDerivAt (fun t : ℂ ↦ t ^ (m : ℂ) - c)
      ((m : ℂ) * u ^ ((m - 1 : ℝ) : ℂ)) u := by
    have hd := ((hasDerivAt_id u).cpow_const (c := (m : ℂ)) hu).sub_const c
    rw [id_eq, mul_one, show (m : ℂ) - 1 = ((m - 1 : ℝ) : ℂ) by push_cast; ring] at hd
    exact hd
  have hden_ne : u ^ (m : ℂ) - c ≠ 0 := Complex.slitPlane_ne_zero hne
  have hu_ne : u ≠ 0 := Complex.slitPlane_ne_zero hu
  rw [hev.deriv_eq, (hd_num.fun_div hd_den hden_ne).deriv]
  have hB : ((m - 1 : ℝ) : ℂ) = (m : ℂ) - 1 := by push_cast; ring
  rw [hB]
  set A : ℂ := (m : ℂ)
  set U2 : ℂ := u ^ ((m - 2 : ℝ) : ℂ)
  set U1 : ℂ := u ^ (A - 1)
  set Um : ℂ := u ^ (m : ℂ)
  have hpow2 : U1 * U1 = U2 * Um := by
    simp only [U1, U2, Um, A, ← Complex.cpow_add _ _ hu_ne]; congr 1; push_cast; ring
  calc (A * ((A - 1) * U2) * (Um - c) - A * U1 * (A * U1)) / (Um - c) ^ 2
      = (A * (A - 1) * (U2 * Um) - A * (A - 1) * U2 * c - A * A * (U1 * U1)) /
          (Um - c) ^ 2 := by ring
    _ = A * U2 * (-Um - (A - 1) * c) / (Um - c) ^ 2 := by rw [hpow2]; ring

/-- Explicit rational evaluation of `monsterPotC` for complex singularities `y_a ∈ ℂ`
away from the logarithmic branch cut. -/
theorem monsterPotC_eq (l α : ℝ) {L : ℕ} (ys : Fin L → ℂ) {y : ℂ}
    (hy : y ∈ Complex.slitPlane)
    (hcut : ∀ a : Fin L, y ^ ((2 * α + 2 : ℝ) : ℂ) - ys a ∈ Complex.slitPlane) :
    monsterPotC l α ys y = (l : ℂ) * ((l : ℂ) + 1) / y ^ 2 -
      2 * ∑ a : Fin L, ((2 * α + 2 : ℝ) : ℂ) * y ^ ((2 * α : ℝ) : ℂ) *
        (-y ^ ((2 * α + 2 : ℝ) : ℂ) - ((2 * α + 1 : ℝ) : ℂ) * ys a) /
        (y ^ ((2 * α + 2 : ℝ) : ℂ) - ys a) ^ 2 := by
  rw [monsterPotC_def]; congr 2; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [deriv_deriv_clog_cpow_sub (2 * α + 2) (ys a) hy (hcut a),
    show (2 * α + 2 - 2 : ℝ) = 2 * α by ring, show (2 * α + 2 - 1 : ℝ) = 2 * α + 1 by ring]

/-- Leading `ε = 0` value of `wkbXiPotC` away from the logarithmic branch cut. -/
theorem wkbXiPotC_zero {α lam : ℝ} {L : ℕ} (ys : Fin L → ℂ) {yHat : ℂ}
    (hlam : lam ≠ 0) (hre : 0 < yHat.re)
    (hpow : yHat ^ (((α + 1) / lam : ℝ) : ℂ) ∈ Complex.slitPlane) :
    wkbXiPotC α lam ys 0 yHat =
      (L : ℂ) * ((α : ℂ) + 1) / ((lam : ℂ) ^ 2 * yHat ^ 2) := by
  have hy_slit : yHat ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hy_ne : yHat ≠ 0 := Complex.slitPlane_ne_zero hy_slit
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  set m : ℝ := (α + 1) / lam
  have hlog : deriv (deriv (fun u : ℂ ↦ Complex.log (u ^ (m : ℂ) - 0))) yHat =
      -(m : ℂ) / yHat ^ 2 := by
    rw [deriv_deriv_clog_cpow_sub m 0 hy_slit (by simpa using hpow)]
    have hpow_ne : yHat ^ (m : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hpow
    have hpow_rel : yHat ^ ((m - 2 : ℝ) : ℂ) * yHat ^ (m : ℂ) =
        (yHat ^ (m : ℂ)) ^ 2 / yHat ^ 2 := by
      have h1 : yHat ^ ((m - 2 : ℝ) : ℂ) = yHat ^ (m : ℂ) / yHat ^ (2 : ℂ) := by
        rw [← Complex.cpow_sub _ _ hy_ne]; congr 1; push_cast; ring
      rw [h1, Complex.cpow_two]; ring
    calc (m : ℂ) * yHat ^ ((m - 2 : ℝ) : ℂ) * (-yHat ^ (m : ℂ) - ((m - 1 : ℝ) : ℂ) * 0) /
          (yHat ^ (m : ℂ) - 0) ^ 2
        = -(m : ℂ) * (yHat ^ ((m - 2 : ℝ) : ℂ) * yHat ^ (m : ℂ)) / (yHat ^ (m : ℂ)) ^ 2 := by
          ring
      _ = -(m : ℂ) / yHat ^ 2 := by rw [hpow_rel]; field_simp [hpow_ne, hy_ne]
  rw [wkbXiPotC_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero, zero_div,
    Finset.sum_const_zero, mul_zero, add_zero]
  simp only [show (fun u : ℂ ↦ Complex.log (u ^ (m : ℂ) - 0)) =
      fun u : ℂ ↦ Complex.log (u ^ (((α + 1) / lam : ℝ) : ℂ)) from by ext u; simp [m]] at hlog
  simp only [hlog, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, m]
  push_cast
  field_simp [hlam_c, hy_ne]

/-- Leading `ε = 0` value of `wkbXiPotC` on the open sector `|arg \hat{y}| * |(α + 1)/λ| < π`. -/
theorem wkbXiPotC_zero_of_abs_arg_lt {α lam : ℝ} {L : ℕ} (ys : Fin L → ℂ) {yHat : ℂ}
    (hlam : lam ≠ 0) (hre : 0 < yHat.re)
    (harg : |yHat.arg| * |(α + 1) / lam| < Real.pi) :
    wkbXiPotC α lam ys 0 yHat =
      (L : ℂ) * ((α : ℂ) + 1) / ((lam : ℂ) ^ 2 * yHat ^ 2) := by
  set m : ℝ := (α + 1) / lam
  have hy_ne : yHat ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hre))
  have hlog_eq : Complex.log yHat = (Real.log ‖yHat‖ : ℂ) + (yHat.arg : ℂ) * I :=
    Complex.ext (by simp [Complex.log_re]) (by simp [Complex.log_im])
  have hpow_eq : yHat ^ (m : ℂ) =
      ((Real.exp (Real.log ‖yHat‖ * m) * Real.cos (yHat.arg * m) : ℝ) : ℂ) +
        ((Real.exp (Real.log ‖yHat‖ * m) * Real.sin (yHat.arg * m) : ℝ) : ℂ) * I := by
    rw [Complex.cpow_def_of_ne_zero hy_ne, hlog_eq, add_mul, Complex.exp_add,
      show (Real.log ‖yHat‖ : ℂ) * (m : ℂ) = ((Real.log ‖yHat‖ * m : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp,
      show (yHat.arg : ℂ) * I * (m : ℂ) = ((yHat.arg * m : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hpow_slit : yHat ^ (m : ℂ) ∈ Complex.slitPlane := by
    rw [hpow_eq, Complex.mem_slitPlane_iff]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    set r : ℝ := Real.exp (Real.log ‖yHat‖ * m)
    set θ : ℝ := yHat.arg * m
    have hr : 0 < r := Real.exp_pos _
    have habs : |θ| < Real.pi := by simpa only [θ, abs_mul] using harg
    rcases lt_trichotomy θ 0 with hneg | hzero | hpos
    · exact Or.inr (mul_ne_zero hr.ne'
        (Real.sin_neg_of_neg_of_neg_pi_lt hneg (abs_lt.mp habs).1).ne)
    · left; rw [hzero, Real.cos_zero, mul_one]; exact hr
    · exact Or.inr (mul_ne_zero hr.ne'
        (Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp habs).2).ne')
  exact wkbXiPotC_zero ys hlam hre hpow_slit

/-- Leading `ε = 0` value of `wkbXiPotC` for positive real `\hat{y} > 0`. -/
theorem wkbXiPotC_zero_pos {α lam : ℝ} {L : ℕ} (ys : Fin L → ℂ) {yHat : ℝ}
    (hlam : lam ≠ 0) (hy : 0 < yHat) :
    wkbXiPotC α lam ys 0 (yHat : ℂ) =
      (L : ℂ) * ((α : ℂ) + 1) / ((lam : ℂ) ^ 2 * (yHat : ℂ) ^ 2) := by
  refine wkbXiPotC_zero ys hlam (by simpa using hy) ?_
  rw [← Complex.ofReal_cpow hy.le]
  exact Complex.ofReal_mem_slitPlane.mpr (Real.rpow_pos_of_pos hy _)

/-- Compatibility of `monsterPotC` with `monsterPot` on real singularities away from cuts. -/
theorem monsterPotC_ofReal (l α : ℝ) {L : ℕ} (ys : Fin L → ℝ) {y : ℝ}
    (hy : 0 < y) (hpos : ∀ a : Fin L, 0 < y ^ (2 * α + 2) - ys a) :
    monsterPotC l α (fun a ↦ (ys a : ℂ)) (y : ℂ) = (monsterPot l α ys y : ℂ) := by
  have hy_slit : (y : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hy
  have hcp1 : (y : ℂ) ^ ((2 * α + 2 : ℝ) : ℂ) = ((y ^ (2 * α + 2) : ℝ) : ℂ) :=
    (Complex.ofReal_cpow hy.le (2 * α + 2)).symm
  have hcp2 : (y : ℂ) ^ ((2 * α : ℝ) : ℂ) = ((y ^ (2 * α) : ℝ) : ℂ) :=
    (Complex.ofReal_cpow hy.le (2 * α)).symm
  have hcut : ∀ a : Fin L,
      (y : ℂ) ^ ((2 * α + 2 : ℝ) : ℂ) - (ys a : ℂ) ∈ Complex.slitPlane := fun a ↦ by
    rw [hcp1, ← Complex.ofReal_sub]
    exact Complex.ofReal_mem_slitPlane.mpr (hpos a)
  rw [monsterPotC_eq l α _ hy_slit hcut, monsterPot_eq l α ys hy (fun a ↦ (hpos a).ne')]
  simp only [hcp1, hcp2]
  push_cast; rfl

/-- Compatibility of `wkbXiPotC` with `wkbXiPot` on real singularities away from cuts. -/
theorem wkbXiPotC_ofReal (α lam : ℝ) {L : ℕ} (ys : Fin L → ℝ) {eps yHat : ℝ}
    (hy : 0 < yHat) (hpos : ∀ a : Fin L, 0 < yHat ^ ((α + 1) / lam) - eps ^ 2 * ys a) :
    wkbXiPotC α lam (fun a ↦ (ys a : ℂ)) (eps : ℂ) (yHat : ℂ) =
      (wkbXiPot α lam ys eps yHat : ℂ) := by
  have hy_slit : (yHat : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hy
  set m : ℝ := (α + 1) / lam
  have hcp1 : (yHat : ℂ) ^ (m : ℂ) = ((yHat ^ m : ℝ) : ℂ) := (Complex.ofReal_cpow hy.le m).symm
  have hcp2 : (yHat : ℂ) ^ ((m - 2 : ℝ) : ℂ) = ((yHat ^ (m - 2) : ℝ) : ℂ) :=
    (Complex.ofReal_cpow hy.le (m - 2)).symm
  have hterm : ∀ a : Fin L,
      deriv (deriv (fun u : ℂ ↦ Complex.log (u ^ (m : ℂ) - (eps : ℂ) ^ 2 * (ys a : ℂ))))
        (yHat : ℂ) =
      Complex.ofReal (deriv (deriv (fun u : ℝ ↦ Real.log (u ^ m - eps ^ 2 * ys a))) yHat) := by
    intro a
    have hcut : (yHat : ℂ) ^ (m : ℂ) - (eps : ℂ) ^ 2 * (ys a : ℂ) ∈ Complex.slitPlane := by
      rw [hcp1, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact Complex.ofReal_mem_slitPlane.mpr (hpos a)
    rw [deriv_deriv_clog_cpow_sub m ((eps : ℂ) ^ 2 * (ys a : ℂ)) hy_slit hcut,
      deriv_deriv_log_rpow_sub m (eps ^ 2 * ys a) hy (hpos a).ne', hcp1, hcp2]
    push_cast; rfl
  rw [wkbXiPotC_def, wkbXiPot_def]
  change -(1 / (lam : ℂ)) * ∑ a : Fin L,
      deriv (deriv (fun u : ℂ ↦ Complex.log (u ^ (m : ℂ) - (eps : ℂ) ^ 2 * (ys a : ℂ))))
        (yHat : ℂ) +
    (((2 * lam - 1) / lam ^ 3 : ℝ) : ℂ) * ((α + 1 : ℝ) : ℂ) ^ 2 *
      (yHat : ℂ) ^ ((m - 2 : ℝ) : ℂ) *
      ∑ a : Fin L, (eps : ℂ) ^ 2 * (ys a : ℂ) /
        ((yHat : ℂ) ^ (m : ℂ) - (eps : ℂ) ^ 2 * (ys a : ℂ)) ^ 2 = _
  simp_rw [hterm]
  rw [hcp1, hcp2]
  push_cast; rfl

/-- First three derivatives and positivity of `wkbYCoord` for `E > 0`, `l > -1/2`, `yHat > 0`. -/
private lemma wkbYCoord_derivs {α l E yHat : ℝ} (hE : 0 < E) (hl : -1 / 2 < l) (hy : 0 < yHat) :
    let z := wkbYCoord α l E
    let lam := wkbLambda l
    ContDiffAt ℝ 3 z yHat ∧ 0 < z yHat ∧ 0 < deriv z yHat ∧
      deriv z yHat = (E ^ (1 / (2 * α)) / (2 * lam)) * yHat ^ (1 / (2 * lam) - 1) ∧
      deriv (deriv z) yHat =
        (E ^ (1 / (2 * α)) / (2 * lam)) * (1 / (2 * lam) - 1) * yHat ^ (1 / (2 * lam) - 2) ∧
      deriv (deriv (deriv z)) yHat =
        (E ^ (1 / (2 * α)) / (2 * lam)) * (1 / (2 * lam) - 1) * (1 / (2 * lam) - 2) *
          yHat ^ (1 / (2 * lam) - 3) := by
  dsimp only
  set c : ℝ := E ^ (1 / (2 * α))
  set p : ℝ := 1 / (2 * wkbLambda l)
  have hlam : 0 < wkbLambda l := by rw [wkbLambda_def]; linarith
  have hp_eq : 1 / (2 * l + 1) = p := by simp only [p, wkbLambda_def]; ring
  have hz_eq : wkbYCoord α l E = fun u : ℝ ↦ c * u ^ p := by
    ext u; simp only [wkbYCoord_def, c, hp_eq]
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hE _
  have hp_pos : 0 < p := by positivity
  have hcont : ContDiffAt ℝ 3 (wkbYCoord α l E) yHat := by
    rw [hz_eq]; exact contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hy.ne')
  have hz_pos : 0 < wkbYCoord α l E yHat := by
    rw [hz_eq]; exact mul_pos hc_pos (Real.rpow_pos_of_pos hy _)
  have hd1_all : ∀ u : ℝ, 0 < u → deriv (wkbYCoord α l E) u = c * p * u ^ (p - 1) := fun u hu ↦ by
    rw [hz_eq]
    exact (((hasDerivAt_id u).rpow_const (p := p) (Or.inl hu.ne')).const_mul c).deriv.trans
      (by simp; ring)
  have hd2_all : ∀ u : ℝ, 0 < u →
      deriv (deriv (wkbYCoord α l E)) u = c * p * (p - 1) * u ^ (p - 2) := fun u hu ↦ by
    have hev : deriv (wkbYCoord α l E) =ᶠ[𝓝 u] fun t : ℝ ↦ c * p * t ^ (p - 1) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht using hd1_all t ht
    rw [hev.deriv_eq]
    exact (((hasDerivAt_id u).rpow_const (p := p - 1) (Or.inl hu.ne')).const_mul
      (c * p)).deriv.trans (by simp [show p - 1 - 1 = p - 2 by ring]; ring)
  have hd2_ev : deriv (deriv (wkbYCoord α l E)) =ᶠ[𝓝 yHat]
      fun u : ℝ ↦ c * p * (p - 1) * u ^ (p - 2) := by
    filter_upwards [Ioi_mem_nhds hy] with u hu using hd2_all u hu
  have hd3 : deriv (deriv (deriv (wkbYCoord α l E))) yHat =
      c * p * (p - 1) * (p - 2) * yHat ^ (p - 3) := by
    rw [hd2_ev.deriv_eq]
    exact (((hasDerivAt_id yHat).rpow_const (p := p - 2) (Or.inl hy.ne')).const_mul
      (c * p * (p - 1))).deriv.trans (by simp [show p - 2 - 1 = p - 3 by ring]; ring)
  have hd1_pos : 0 < deriv (wkbYCoord α l E) yHat := by
    rw [hd1_all yHat hy]; exact mul_pos (mul_pos hc_pos hp_pos) (Real.rpow_pos_of_pos hy _)
  have hcp : c * p = E ^ (1 / (2 * α)) / (2 * wkbLambda l) := by simp only [c, p]; ring
  exact ⟨hcont, hz_pos, hd1_pos, by rw [hd1_all yHat hy, hcp],
    by rw [hd2_all yHat hy, hcp], by rw [hd3, hcp]⟩

/-- Inversion identity expressing `\psi_{\mathrm{CFT}}(y(\hat{y}))` in terms of `wkbPsiHat`. -/
theorem psiCFT_wkbYCoord_eq_wkbPsiHat {α l E yHat : ℝ} {ψCFT : ℝ → ℝ}
    (hE : 0 < E) (hy : 0 < yHat) :
    ψCFT (wkbYCoord α l E yHat) =
      E ^ (-l / (2 * α)) * yHat ^ (-l / (2 * l + 1)) * wkbPsiHat α l E ψCFT yHat := by
  rw [wkbPsiHat_apply]
  have h1 : E ^ (-l / (2 * α)) * E ^ (l / (2 * α)) = 1 := by
    rw [← Real.rpow_add hE, neg_div, neg_add_cancel, Real.rpow_zero]
  have h2 : yHat ^ (-l / (2 * l + 1)) * yHat ^ (l / (2 * l + 1)) = 1 := by
    rw [← Real.rpow_add hy, neg_div, neg_add_cancel, Real.rpow_zero]
  calc ψCFT (wkbYCoord α l E yHat)
      = (E ^ (-l / (2 * α)) * E ^ (l / (2 * α))) *
          (yHat ^ (-l / (2 * l + 1)) * yHat ^ (l / (2 * l + 1))) *
          ψCFT (wkbYCoord α l E yHat) := by rw [h1, h2, one_mul, one_mul]
    _ = _ := by ring

/-- Exact proportionality between `wkbPsiHat` and `TauCeti.liouvilleTransform` under `wkbYCoord`. -/
theorem wkbPsiHat_eq_const_mul_liouvilleTransform {α l E yHat : ℝ} {ψCFT : ℝ → ℝ}
    (hE : 0 < E) (hl : -1 / 2 < l) (hy : 0 < yHat) :
    wkbPsiHat α l E ψCFT yHat =
      (Real.sqrt (2 * wkbLambda l))⁻¹ * E ^ (l / (2 * α) + 1 / (4 * α)) *
        TauCeti.liouvilleTransform (wkbYCoord α l E) ψCFT yHat := by
  set lam := wkbLambda l
  have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have h2l : 2 * l + 1 = 2 * lam := by simp only [lam, wkbLambda_def]; ring
  obtain ⟨_, _, _, hd1, _, _⟩ := wkbYCoord_derivs (α := α) hE hl hy
  change deriv (wkbYCoord α l E) yHat =
    (E ^ (1 / (2 * α)) / (2 * lam)) * yHat ^ (1 / (2 * lam) - 1) at hd1
  have hsqrt_deriv : Real.sqrt (deriv (wkbYCoord α l E) yHat) =
      E ^ (1 / (4 * α)) / Real.sqrt (2 * lam) * yHat ^ (-l / (2 * l + 1)) := by
    rw [hd1, Real.sqrt_mul (by positivity), Real.sqrt_div (Real.rpow_pos_of_pos hE _).le,
      Real.sqrt_eq_rpow (E ^ (1 / (2 * α))), ← Real.rpow_mul hE.le,
      Real.sqrt_eq_rpow (yHat ^ (1 / (2 * lam) - 1)), ← Real.rpow_mul hy.le]
    have hexpE : 1 / (2 * α) * (1 / 2) = 1 / (4 * α) := by ring
    have hexpy : (1 / (2 * lam) - 1) * (1 / 2) = -l / (2 * l + 1) := by
      rw [h2l]; field_simp [hlam.ne']; simp only [lam, wkbLambda_def]; ring
    rw [hexpE, hexpy]
  rw [TauCeti.liouvilleTransform_apply, hsqrt_deriv, wkbPsiHat_apply]
  have hs_lam : Real.sqrt (2 * lam) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hE_rel : E ^ (l / (2 * α) + 1 / (4 * α)) / E ^ (1 / (4 * α)) = E ^ (l / (2 * α)) := by
    rw [Real.rpow_add hE, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hE _).ne']
  have hy_rel : (yHat ^ (-l / (2 * l + 1)))⁻¹ = yHat ^ (l / (2 * l + 1)) := by
    rw [← Real.rpow_neg hy.le, neg_div, neg_neg]
  calc E ^ (l / (2 * α)) * yHat ^ (l / (2 * l + 1)) * ψCFT (wkbYCoord α l E yHat)
      = ((Real.sqrt (2 * lam))⁻¹ * Real.sqrt (2 * lam)) *
          (E ^ (l / (2 * α) + 1 / (4 * α)) / E ^ (1 / (4 * α))) *
          (yHat ^ (-l / (2 * l + 1)))⁻¹ * ψCFT (wkbYCoord α l E yHat) := by
        rw [inv_mul_cancel₀ hs_lam, one_mul, hE_rel, hy_rel]
    _ = (Real.sqrt (2 * lam))⁻¹ * E ^ (l / (2 * α) + 1 / (4 * α)) *
          (ψCFT (wkbYCoord α l E yHat) /
            (E ^ (1 / (4 * α)) / Real.sqrt (2 * lam) * yHat ^ (-l / (2 * l + 1)))) := by
        field_simp [hs_lam]

private lemma wkb_centrifugal_schwarzian_eq_zero {α l E yHat : ℝ} (hl : -1 / 2 < l)
    (hE : 0 < E) (hy : 0 < yHat) :
    (deriv (wkbYCoord α l E) yHat) ^ 2 * (l * (l + 1) / (wkbYCoord α l E yHat) ^ 2) +
      3 * (deriv (deriv (wkbYCoord α l E)) yHat) ^ 2 / (4 * (deriv (wkbYCoord α l E) yHat) ^ 2) -
      deriv (deriv (deriv (wkbYCoord α l E))) yHat / (2 * deriv (wkbYCoord α l E) yHat) = 0 := by
  set lam := wkbLambda l
  have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  obtain ⟨_, _, _, hd1, hd2, hd3⟩ := wkbYCoord_derivs (α := α) hE hl hy
  rw [show wkbLambda l = lam from rfl] at hd1 hd2 hd3
  have hz_val : wkbYCoord α l E yHat = E ^ (1 / (2 * α)) * yHat ^ (1 / (2 * lam)) := by
    simp only [lam, wkbYCoord_def, wkbLambda_def]; congr 2; ring
  have hE0 : E ^ (1 / (2 * α)) ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'
  have hp1 : yHat ^ (1 / (2 * lam) - 1) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have hr1 : yHat ^ (1 / (2 * lam) - 2) = yHat ^ (1 / (2 * lam) - 1) * yHat⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hy]; congr 1; ring
  have hr2 : yHat ^ (1 / (2 * lam) - 3) = yHat ^ (1 / (2 * lam) - 1) * (yHat ^ 2)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]; congr 1; ring
  have hr0 : (yHat ^ (1 / (2 * lam) - 1)) ^ 2 / (yHat ^ (1 / (2 * lam))) ^ 2 = (yHat ^ 2)⁻¹ := by
    rw [← div_pow, ← Real.rpow_sub hy, show 1 / (2 * lam) - 1 - 1 / (2 * lam) = -1 by ring,
      Real.rpow_neg_one, inv_pow]
  rw [hd1, hd2, hd3, hz_val, hr1, hr2]
  have ht1 : ((E ^ (1 / (2 * α)) / (2 * lam)) * yHat ^ (1 / (2 * lam) - 1)) ^ 2 *
      (l * (l + 1) / (E ^ (1 / (2 * α)) * yHat ^ (1 / (2 * lam))) ^ 2) =
      (l * (l + 1) / (4 * lam ^ 2)) * (yHat ^ 2)⁻¹ := by
    calc _ = (l * (l + 1) / (4 * lam ^ 2)) * ((E ^ (1 / (2 * α))) ^ 2 / (E ^ (1 / (2 * α))) ^ 2) *
          ((yHat ^ (1 / (2 * lam) - 1)) ^ 2 / (yHat ^ (1 / (2 * lam))) ^ 2) := by ring
      _ = _ := by rw [div_self (pow_ne_zero 2 hE0), hr0]; ring
  rw [ht1, show l = lam - 1 / 2 by simp only [lam, wkbLambda_def]; ring]
  field_simp [hE0, hy.ne', hp1, hlam.ne']; ring

private lemma wkb_leading_pot_eq {α l E yHat : ℝ} (hα : 0 < α) (hl : -1 / 2 < l)
    (hE : 0 < E) (hy : 0 < yHat) :
    (deriv (wkbYCoord α l E) yHat) ^ 2 * ((wkbYCoord α l E yHat) ^ (2 * α) - E) =
      wkbPotQ α (wkbLambda l) yHat / (wkbEps α E) ^ 2 := by
  set lam := wkbLambda l
  have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  obtain ⟨_, _, _, hd1, _, _⟩ := wkbYCoord_derivs (α := α) hE hl hy
  have hz_val : wkbYCoord α l E yHat = E ^ (1 / (2 * α)) * yHat ^ (1 / (2 * lam)) := by
    simp only [lam, wkbYCoord_def, wkbLambda_def]; congr 2; ring
  have hz_2α : (E ^ (1 / (2 * α)) * yHat ^ (1 / (2 * lam))) ^ (2 * α) = E * yHat ^ (α / lam) := by
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hE _).le (Real.rpow_pos_of_pos hy _).le,
      ← Real.rpow_mul hE.le, ← Real.rpow_mul hy.le,
      show 1 / (2 * α) * (2 * α) = 1 by field_simp [hα.ne'], Real.rpow_one,
      show 1 / (2 * lam) * (2 * α) = α / lam by field_simp [hlam.ne']]
  have heps_sq : (wkbEps α E) ^ 2 = E ^ (-(α + 1) / α) := by
    simp only [wkbEps_def, ← Real.rpow_two, ← Real.rpow_mul hE.le]; congr 1; field_simp [hα.ne']
  have hE_pow : (E ^ (1 / (2 * α))) ^ 2 * E = (E ^ (-(α + 1) / α))⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hE.le, ← Real.rpow_add_one hE.ne', ← Real.rpow_neg hE.le]
    congr 1; field_simp [hα.ne']; ring
  have hy_pow : (yHat ^ (1 / (2 * lam) - 1)) ^ 2 = yHat ^ (1 / lam - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hy.le]; congr 1; field_simp [hlam.ne']
  rw [hd1, show wkbLambda l = lam from rfl, hz_val, wkbPotQ_def, hz_2α, heps_sq, mul_pow, hy_pow]
  calc ((E ^ (1 / (2 * α)) / (2 * lam)) ^ 2 * yHat ^ (1 / lam - 2)) * (E * yHat ^ (α / lam) - E)
      = (1 / (4 * lam ^ 2)) * yHat ^ (1 / lam - 2) * (yHat ^ (α / lam) - 1) *
          ((E ^ (1 / (2 * α))) ^ 2 * E) := by ring
    _ = _ := by rw [hE_pow, ← div_eq_mul_inv]

private lemma wkb_xi_scales {α l E yHat : ℝ} (hα : 0 < α) (hl : -1 / 2 < l)
    (hE : 0 < E) (hy : 0 < yHat) :
    let lam := wkbLambda l; let z := wkbYCoord α l E yHat
    z ^ (2 * α + 2) = E ^ ((α + 1) / α) * yHat ^ ((α + 1) / lam) ∧
    E ^ ((α + 1) / α) * (wkbEps α E) ^ 2 = 1 ∧
    z ^ (2 * α) = E * yHat ^ ((α + 1) / lam - 1 / lam) ∧
    (E ^ (1 / (2 * α))) ^ 2 * E * E ^ ((α + 1) / α) / (E ^ ((α + 1) / α)) ^ 2 = 1 ∧
    (yHat ^ (1 / (2 * lam) - 1)) ^ 2 * yHat ^ ((α + 1) / lam - 1 / lam) =
      yHat ^ ((α + 1) / lam - 2) := by
  set lam := wkbLambda l
  have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have h1 : wkbYCoord α l E yHat = E ^ (1 / (2 * α)) * yHat ^ (1 / (2 * lam)) := by
    simp only [lam, wkbYCoord_def, wkbLambda_def]; congr 2; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, Real.mul_rpow (Real.rpow_pos_of_pos hE _).le (Real.rpow_pos_of_pos hy _).le,
      ← Real.rpow_mul hE.le, ← Real.rpow_mul hy.le]
    congr 2 <;> field_simp [hα.ne', hlam.ne']
  · simp only [wkbEps_def, ← Real.rpow_two, ← Real.rpow_mul hE.le, ← Real.rpow_add hE]
    rw [show (α + 1) / α + -(α + 1) / (2 * α) * 2 = 0 by field_simp [hα.ne']; ring, Real.rpow_zero]
  · rw [h1, Real.mul_rpow (Real.rpow_pos_of_pos hE _).le (Real.rpow_pos_of_pos hy _).le,
      ← Real.rpow_mul hE.le, ← Real.rpow_mul hy.le]
    congr 2
    · rw [show 1 / (2 * α) * (2 * α) = 1 by field_simp [hα.ne'], Real.rpow_one]
    · field_simp [hlam.ne']; ring
  · rw [← Real.rpow_two, ← Real.rpow_mul hE.le, ← Real.rpow_add_one hE.ne', ← Real.rpow_add hE,
      ← Real.rpow_two, ← Real.rpow_mul hE.le, ← Real.rpow_sub hE,
      show 1 / (2 * α) * 2 + 1 + (α + 1) / α - (α + 1) / α * 2 = 0 by
        field_simp [hα.ne']; ring, Real.rpow_zero]
  · rw [← Real.rpow_two, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]
    congr 1; field_simp [hlam.ne']; ring

private lemma wkb_xi_alg {K : Type*} [Field K] [CharZero K] (α lam E1 EA E yh1 yh2 U C P : K)
    (hlam : lam ≠ 0) (hEA : EA ≠ 0) (hU : U - C ≠ 0)
    (hE1 : E1 ^ 2 * E * EA / EA ^ 2 = 1) (hyh : yh1 ^ 2 * yh2 = P) :
    ((E1 / (2 * lam)) * yh1) ^ 2 * (-2 * ((2 * α + 2) * (E * yh2) *
        (-(EA * U) - (2 * α + 1) * (EA * C)) / (EA * (U - C)) ^ 2)) =
      -(1 / lam) * ((α + 1) / lam * P * (-U - ((α + 1) / lam - 1) * C) / (U - C) ^ 2) +
        ((2 * lam - 1) / lam ^ 3) * (α + 1) ^ 2 * P * (C / (U - C) ^ 2) := by
  have h1 : ((E1 / (2 * lam)) * yh1) ^ 2 * (-2 * ((2 * α + 2) * (E * yh2) *
      (-(EA * U) - (2 * α + 1) * (EA * C)) / (EA * (U - C)) ^ 2)) =
      (-2 * (2 * α + 2) / (4 * lam ^ 2)) * (E1 ^ 2 * E * EA / EA ^ 2) *
        (yh1 ^ 2 * yh2) * (-U - (2 * α + 1) * C) / (U - C) ^ 2 := by
    field_simp [hlam, hEA, hU]; ring
  rw [h1, hE1, hyh]; field_simp [hlam, hU]; ring

/-- Exact Liouville potential of `monsterPot + y^{2α} - E` under `y = wkbYCoord α l E yHat`. -/
theorem liouvillePotential_monsterPot {α l E yHat : ℝ} {L : ℕ} {ys : Fin L → ℝ}
    (hα : 0 < α) (hl : -1 / 2 < l) (hE : 0 < E) (hy : 0 < yHat)
    (hne : ∀ a : Fin L, yHat ^ ((α + 1) / wkbLambda l) ≠ (wkbEps α E) ^ 2 * ys a) :
    TauCeti.liouvillePotential (wkbYCoord α l E)
        (fun y ↦ monsterPot l α ys y + y ^ (2 * α) - E) yHat =
      wkbPotQ α (wkbLambda l) yHat / (wkbEps α E) ^ 2 +
        wkbXiPot α (wkbLambda l) ys (wkbEps α E) yHat := by
  set lam := wkbLambda l; set eps := wkbEps α E; set z := wkbYCoord α l E
  have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  obtain ⟨hz_cont, hz_pos, hdz_pos, hd1, _, _⟩ := wkbYCoord_derivs (α := α) hE hl hy
  obtain ⟨hz_2α2, hE_eps2, hz_2α, hE_cancel, hy_cancel⟩ := wkb_xi_scales (α := α) hα hl hE hy
  have hne_y : ∀ a : Fin L, (z yHat) ^ (2 * α + 2) - ys a ≠ 0 := fun a h0 ↦ hne a <| by
    have hm := congrArg (fun t ↦ eps ^ 2 * t) h0
    rw [mul_sub, mul_zero, hz_2α2, ← mul_assoc, mul_comm (eps ^ 2), hE_eps2, one_mul] at hm
    exact sub_eq_zero.mp hm
  have h_roots : (deriv z yHat) ^ 2 * (-2 * ∑ a : Fin L,
      deriv (deriv (fun u : ℝ ↦ Real.log (u ^ (2 * α + 2) - ys a))) (z yHat)) =
      wkbXiPot α lam ys eps yHat := by
    rw [wkbXiPot_def, hd1]; simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [deriv_deriv_log_rpow_sub (2 * α + 2) (ys a) hz_pos (hne_y a),
      deriv_deriv_log_rpow_sub ((α + 1) / lam) (eps ^ 2 * ys a) hy (sub_ne_zero.mpr (hne a)),
      show 2 * α + 2 - 2 = 2 * α by ring, show 2 * α + 2 - 1 = 2 * α + 1 by ring, hz_2α, hz_2α2]
    set U := yHat ^ ((α + 1) / lam); set C := eps ^ 2 * ys a; set EA := E ^ ((α + 1) / α)
    have hys : ys a = EA * C := by simp only [C, EA, eps]; rw [← mul_assoc, hE_eps2, one_mul]
    rw [hys, ← mul_sub EA U C]
    exact wkb_xi_alg α lam (E ^ (1 / (2 * α))) EA E _ _ U C _
      hlam.ne' (Real.rpow_pos_of_pos hE _).ne' (sub_ne_zero.mpr (hne a)) hE_cancel hy_cancel
  rw [TauCeti.liouvillePotential_eq z _ hz_cont hdz_pos, monsterPot_def]
  linear_combination wkb_centrifugal_schwarzian_eq_zero hl hE hy +
    wkb_leading_pot_eq hα hl hE hy + h_roots

/-- Exact equivalence between the `y`-coordinate monster Schrödinger equation and the
`\hat{y}`-coordinate WKB Schrödinger equation for `wkbPsiHat`. -/
theorem monster_liouville_schrodinger_iff {α l E yHat : ℝ} {L : ℕ} {ys : Fin L → ℝ}
    {ψCFT : ℝ → ℝ} (hα : 0 < α) (hl : -1 / 2 < l) (hE : 0 < E) (hy : 0 < yHat)
    (hψ : ContDiffAt ℝ 2 ψCFT (wkbYCoord α l E yHat))
    (hne : ∀ a : Fin L, yHat ^ ((α + 1) / wkbLambda l) ≠ (wkbEps α E) ^ 2 * ys a) :
    let lam := wkbLambda l; let eps := wkbEps α E
    let y := wkbYCoord α l E yHat; let ψHat := wkbPsiHat α l E ψCFT
    deriv (deriv ψCFT) y = (monsterPot l α ys y + y ^ (2 * α) - E) * ψCFT y ↔
      -eps ^ 2 * deriv (deriv ψHat) yHat +
        (wkbPotQ α lam yHat + eps ^ 2 * wkbXiPot α lam ys eps yHat) * ψHat yHat = 0 := by
  dsimp only; set lam := wkbLambda l; set eps := wkbEps α E; set z := wkbYCoord α l E
  set q := fun u : ℝ ↦ monsterPot l α ys u + u ^ (2 * α) - E
  have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have heps_ne : eps ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'
  obtain ⟨hz_cont, _, hdz_pos, _, _, _⟩ := wkbYCoord_derivs (α := α) hE hl hy
  set c0 : ℝ := (Real.sqrt (2 * lam))⁻¹ * E ^ (l / (2 * α) + 1 / (4 * α))
  have hc0_ne : c0 ≠ 0 := mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
    (Real.rpow_pos_of_pos hE _).ne'
  have hpsi_ev : wkbPsiHat α l E ψCFT =ᶠ[𝓝 yHat]
      fun u : ℝ ↦ c0 * TauCeti.liouvilleTransform z ψCFT u :=
    Eventually.mono (Ioi_mem_nhds hy) fun _ hu ↦ wkbPsiHat_eq_const_mul_liouvilleTransform hE hl hu
  have hpsi_val := wkbPsiHat_eq_const_mul_liouvilleTransform (α := α) (ψCFT := ψCFT) hE hl hy
  rw [show wkbLambda l = lam from rfl] at hpsi_val
  have hW_ne : (deriv (deriv (TauCeti.liouvilleTransform z ψCFT)) yHat =
      TauCeti.liouvillePotential z q yHat * TauCeti.liouvilleTransform z ψCFT yHat) ↔
      (deriv (deriv (fun u ↦ c0 * TauCeti.liouvilleTransform z ψCFT u)) yHat =
        TauCeti.liouvillePotential z q yHat * (c0 * TauCeti.liouvilleTransform z ψCFT yHat)) := by
    rw [deriv_const_mul_field' c0, deriv_const_mul_field c0]
    exact ⟨fun h ↦ by rw [h]; ring, fun h ↦ mul_left_cancel₀ hc0_ne (by linear_combination h)⟩
  have h1 : deriv (deriv ψCFT) (z yHat) = q (z yHat) * ψCFT (z yHat) ↔
      deriv (deriv (TauCeti.liouvilleTransform z ψCFT)) yHat =
        TauCeti.liouvillePotential z q yHat * TauCeti.liouvilleTransform z ψCFT yHat := by
    refine ⟨fun heq ↦ TauCeti.deriv_deriv_liouvilleTransform_of_eq z ψCFT q hz_cont hψ hdz_pos heq,
      fun hW ↦ ?_⟩
    have hdd := TauCeti.deriv_deriv_liouvilleTransform z ψCFT hz_cont hψ hdz_pos
    rw [hW, TauCeti.liouvillePotential_eq z q hz_cont hdz_pos,
      TauCeti.liouvilleTransform_apply] at hdd
    have hs0 : Real.sqrt (deriv z yHat) ≠ 0 := (Real.sqrt_pos.mpr hdz_pos).ne'
    have hq_cancel : (deriv z yHat) ^ 2 * deriv (deriv ψCFT) (z yHat) / Real.sqrt (deriv z yHat) =
        (deriv z yHat) ^ 2 * q (z yHat) * (ψCFT (z yHat) / Real.sqrt (deriv z yHat)) := by
      linear_combination -hdd
    field_simp [hs0] at hq_cancel
    exact mul_left_cancel₀ (pow_ne_zero 2 hdz_pos.ne') (by linear_combination hq_cancel)
  rw [h1, hW_ne, liouvillePotential_monsterPot hα hl hE hy hne, hpsi_ev.deriv.deriv_eq]
  change deriv (deriv (fun u ↦ c0 * TauCeti.liouvilleTransform z ψCFT u)) yHat =
      (wkbPotQ α lam yHat / eps ^ 2 + wkbXiPot α lam ys eps yHat) *
        (c0 * TauCeti.liouvilleTransform z ψCFT yHat) ↔ _
  rw [← hpsi_val]
  refine ⟨fun h ↦ by rw [h]; field_simp [heps_ne]; ring, fun h ↦ ?_⟩
  have hdiv : eps ^ 2 * deriv (deriv (fun u ↦ c0 * TauCeti.liouvilleTransform z ψCFT u)) yHat /
      eps ^ 2 = (wkbPotQ α lam yHat + eps ^ 2 * wkbXiPot α lam ys eps yHat) *
      wkbPsiHat α l E ψCFT yHat / eps ^ 2 :=
    congrArg (· / eps ^ 2) (by linear_combination -h)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 heps_ne)] at hdiv
  rw [hdiv]; field_simp [heps_ne]

/-- Complex-singularity Liouville potential identity linking `monsterPotC` and `wkbXiPotC`
for arbitrary complex cone singularities `ys : Fin L → ℂ` on `yHat > 0` away from branch cuts. -/
theorem monsterPotC_liouville_eq {α l E yHat : ℝ} {L : ℕ} {ys : Fin L → ℂ}
    (hα : 0 < α) (hl : -1 / 2 < l) (hE : 0 < E) (hy : 0 < yHat)
    (hcut : ∀ a : Fin L,
      (yHat : ℂ) ^ (((α + 1) / wkbLambda l : ℝ) : ℂ) - ((wkbEps α E : ℝ) : ℂ) ^ 2 * ys a ∈
        Complex.slitPlane) :
    let z := wkbYCoord α l E; let lam := wkbLambda l; let eps := wkbEps α E
    ((deriv z yHat : ℝ) : ℂ) ^ 2 *
        (monsterPotC l α ys (z yHat : ℂ) + ((z yHat : ℂ) ^ ((2 * α : ℝ) : ℂ) - (E : ℂ))) +
      ((3 * (deriv (deriv z) yHat) ^ 2 / (4 * (deriv z yHat) ^ 2) -
        deriv (deriv (deriv z)) yHat / (2 * deriv z yHat) : ℝ) : ℂ) =
      ((wkbPotQ α lam yHat / eps ^ 2 : ℝ) : ℂ) + wkbXiPotC α lam ys (eps : ℂ) (yHat : ℂ) := by
  dsimp only; set lam := wkbLambda l; set eps := wkbEps α E; set z := wkbYCoord α l E
  have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  obtain ⟨_, hz_pos, _, hd1, _, _⟩ := wkbYCoord_derivs (α := α) hE hl hy
  rw [show wkbLambda l = lam from rfl] at hd1
  obtain ⟨hz_2α2, hE_eps2, hz_2α, hE_cancel, hy_cancel⟩ := wkb_xi_scales (α := α) hα hl hE hy
  rw [show wkbLambda l = lam from rfl] at hz_2α2 hz_2α
  have hy_slit : (yHat : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hy
  have hz_slit : (z yHat : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hz_pos
  have hEA_pos : 0 < E ^ ((α + 1) / α) := Real.rpow_pos_of_pos hE _
  have hcut_y : ∀ a : Fin L, (z yHat : ℂ) ^ ((2 * α + 2 : ℝ) : ℂ) - ys a ∈ Complex.slitPlane := by
    intro a
    have hmul : (z yHat : ℂ) ^ ((2 * α + 2 : ℝ) : ℂ) - ys a = ((E ^ ((α + 1) / α) : ℝ) : ℂ) *
        ((yHat : ℂ) ^ (((α + 1) / lam : ℝ) : ℂ) - (eps : ℂ) ^ 2 * ys a) := by
      rw [← Complex.ofReal_cpow hz_pos.le (2 * α + 2), hz_2α2, Complex.ofReal_mul,
        Complex.ofReal_cpow hy.le ((α + 1) / lam), mul_sub, ← mul_assoc, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, hE_eps2, Complex.ofReal_one, one_mul]
    rw [hmul, Complex.mem_slitPlane_iff]
    rcases Complex.mem_slitPlane_iff.mp (hcut a) with hr | hi
    · left; simpa [Complex.mul_re] using mul_pos hEA_pos hr
    · right; simpa [Complex.mul_im] using mul_ne_zero hEA_pos.ne' hi
  have h_roots : ((deriv z yHat : ℝ) : ℂ) ^ 2 * (-2 * ∑ a : Fin L,
      deriv (deriv (fun u : ℂ ↦ Complex.log (u ^ ((2 * α + 2 : ℝ) : ℂ) - ys a))) (z yHat)) =
      wkbXiPotC α lam ys (eps : ℂ) (yHat : ℂ) := by
    rw [wkbXiPotC_def, hd1]; simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [deriv_deriv_clog_cpow_sub (2 * α + 2) (ys a) hz_slit (hcut_y a),
      deriv_deriv_clog_cpow_sub ((α + 1) / lam) ((eps : ℂ) ^ 2 * ys a) hy_slit (hcut a)]
    set U : ℂ := (yHat : ℂ) ^ (((α + 1) / lam : ℝ) : ℂ); set C : ℂ := (eps : ℂ) ^ 2 * ys a
    set P : ℂ := (yHat : ℂ) ^ (((α + 1) / lam - 2 : ℝ) : ℂ)
    have hcp_z : (z yHat : ℂ) ^ ((2 * α + 2 : ℝ) : ℂ) = ((E ^ ((α + 1) / α) : ℝ) : ℂ) * U := by
      rw [← Complex.ofReal_cpow hz_pos.le (2 * α + 2), hz_2α2, Complex.ofReal_mul,
        Complex.ofReal_cpow hy.le ((α + 1) / lam)]
    have hys : ys a = ((E ^ ((α + 1) / α) : ℝ) : ℂ) * C := by
      simp only [C]; rw [← mul_assoc, (by exact_mod_cast hE_eps2 :
        ((E ^ ((α + 1) / α) : ℝ) : ℂ) * (eps : ℂ) ^ 2 = 1), one_mul]
    rw [show (2 * α + 2 - 2 : ℝ) = 2 * α by ring, ← Complex.ofReal_cpow hz_pos.le (2 * α), hz_2α,
      hcp_z, hys, show (2 * α + 2 - 1 : ℝ) = 2 * α + 1 by ring,
      ← mul_sub ((E ^ ((α + 1) / α) : ℝ) : ℂ) U C]
    push_cast
    exact wkb_xi_alg (α : ℂ) (lam : ℂ) ((E ^ (1 / (2 * α)) : ℝ) : ℂ)
      ((E ^ ((α + 1) / α) : ℝ) : ℂ) (E : ℂ) ((yHat ^ (1 / (2 * lam) - 1) : ℝ) : ℂ)
      ((yHat ^ ((α + 1) / lam - 1 / lam) : ℝ) : ℂ) U C P
      (Complex.ofReal_ne_zero.mpr hlam.ne') (Complex.ofReal_ne_zero.mpr hEA_pos.ne')
      (Complex.slitPlane_ne_zero (hcut a)) (by exact_mod_cast hE_cancel)
      (by dsimp only [P]
          rw [← Complex.ofReal_cpow hy.le ((α + 1) / lam - 2)]
          exact_mod_cast hy_cancel)
  have h1 : ((deriv z yHat : ℝ) : ℂ) ^ 2 * ((l : ℂ) * ((l : ℂ) + 1) / (z yHat : ℂ) ^ 2) +
      3 * ((deriv (deriv z) yHat : ℝ) : ℂ) ^ 2 / (4 * ((deriv z yHat : ℝ) : ℂ) ^ 2) -
      ((deriv (deriv (deriv z)) yHat : ℝ) : ℂ) / (2 * ((deriv z yHat : ℝ) : ℂ)) = 0 := by
    exact_mod_cast wkb_centrifugal_schwarzian_eq_zero (α := α) hl hE hy
  have h2 : ((deriv z yHat : ℝ) : ℂ) ^ 2 * ((((z yHat) ^ (2 * α) : ℝ) : ℂ) - (E : ℂ)) =
      ((wkbPotQ α lam yHat / eps ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast wkb_leading_pot_eq hα hl hE hy
  rw [(Complex.ofReal_cpow hz_pos.le (2 * α)).symm, monsterPotC_def]
  push_cast at h1 h2 h_roots ⊢; linear_combination h1 + h2 + h_roots

/-- Exact equivalence between the `y`-coordinate complex-singularity monster Schrödinger
equation and the `\hat{y}`-coordinate WKB Schrödinger equation for complex wavefunctions
`\psi_{\mathrm{CFT}} : ℝ → ℂ`. -/
theorem monsterPotC_liouville_schrodinger_iff {α l E yHat : ℝ} {L : ℕ} {ys : Fin L → ℂ}
    {ψCFT : ℝ → ℂ} (hα : 0 < α) (hl : -1 / 2 < l) (hE : 0 < E) (hy : 0 < yHat)
    (hψ : ContDiffAt ℝ 2 ψCFT (wkbYCoord α l E yHat))
    (hcut : ∀ a : Fin L,
      (yHat : ℂ) ^ (((α + 1) / wkbLambda l : ℝ) : ℂ) - ((wkbEps α E : ℝ) : ℂ) ^ 2 * ys a ∈
        Complex.slitPlane) :
    let lam := wkbLambda l; let eps := wkbEps α E; let y := wkbYCoord α l E yHat
    let ψHatC : ℝ → ℂ := fun u ↦
      ((E ^ (l / (2 * α)) * u ^ (l / (2 * l + 1)) : ℝ) : ℂ) * ψCFT (wkbYCoord α l E u)
    deriv (deriv ψCFT) y -
        (monsterPotC l α ys (y : ℂ) + (y : ℂ) ^ ((2 * α : ℝ) : ℂ) - (E : ℂ)) * ψCFT y = 0 ↔
      -(eps : ℂ) ^ 2 * deriv (deriv ψHatC) yHat +
        ((wkbPotQ α lam yHat : ℂ) + (eps : ℂ) ^ 2 * wkbXiPotC α lam ys (eps : ℂ) (yHat : ℂ)) *
          ψHatC yHat = 0 := by
  dsimp only; set lam := wkbLambda l; set eps := wkbEps α E; set z := wkbYCoord α l E
  set c0 : ℝ := E ^ (l / (2 * α)); set p : ℝ := l / (2 * l + 1)
  have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have heps_ne : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hE _).ne'
  obtain ⟨hz_cont, _, hdz_pos, hd1, hd2, hd3⟩ := wkbYCoord_derivs (α := α) hE hl hy
  rw [show wkbLambda l = lam from rfl] at hd1 hd2 hd3
  let g : ℝ → ℂ := fun u ↦ ((c0 * u ^ p : ℝ) : ℂ); let h : ℝ → ℂ := fun u ↦ ψCFT (z u)
  have hg_ne : g yHat ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos (Real.rpow_pos_of_pos hE _) (Real.rpow_pos_of_pos hy _)).ne'
  have hg_d1 : ∀ {u : ℝ}, 0 < u → HasDerivAt g ((c0 * p * u ^ (p - 1) : ℝ) : ℂ) u := fun {u} hu ↦
    ((((hasDerivAt_id u).rpow_const (Or.inl hu.ne')).const_mul c0).congr_deriv
      (by simp; ring)).ofReal_comp
  have hg_d2 : HasDerivAt (deriv g) ((c0 * p * (p - 1) * yHat ^ (p - 2) : ℝ) : ℂ) yHat :=
    (((((hasDerivAt_id yHat).rpow_const (Or.inl hy.ne')).const_mul (c0 * p)).congr_deriv
      (by simp; ring)).ofReal_comp).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hy) fun _ hu ↦ (hg_d1 hu).deriv)
  have hh_diff :
      ∀ᶠ u in 𝓝 yHat, HasDerivAt h (Complex.ofReal (deriv z u) * deriv ψCFT (z u)) u := by
    filter_upwards [(hz_cont.continuousAt.tendsto.eventually ((hψ.eventually (by norm_num)).mono
      fun _ hv ↦ hv.differentiableAt (by norm_num))),
        hz_cont.eventually (by norm_num)] with u hψu hzu
    simpa only [h, Function.comp_def, Complex.real_smul] using
      (hψu.hasDerivAt).scomp u (hzu.differentiableAt (by norm_num)).hasDerivAt
  have hh_d2 : HasDerivAt (deriv h) (((deriv (deriv z) yHat : ℝ) : ℂ) * deriv ψCFT (z yHat) +
      ((deriv z yHat : ℝ) : ℂ) ^ 2 * deriv (deriv ψCFT) (z yHat)) yHat := by
    have hdz_diff : DifferentiableAt ℝ (deriv z) yHat := by
      have hfd := ((hz_cont.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by norm_num)
      rwa [show (fun x ↦ fderiv ℝ z x 1) = deriv z from
        funext fun _ ↦ fderiv_apply_one_eq_deriv] at hfd
    have hdz_d :
        HasDerivAt (fun u ↦ Complex.ofReal (deriv z u)) (Complex.ofReal (deriv (deriv z) yHat))
          yHat :=
      hdz_diff.hasDerivAt.ofReal_comp
    have hψ'_diff : DifferentiableAt ℝ (deriv ψCFT) (z yHat) := by
      have hfd := ((hψ.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by norm_num)
      rwa [show (fun x ↦ fderiv ℝ ψCFT x 1) = deriv ψCFT from
        funext fun _ ↦ fderiv_apply_one_eq_deriv] at hfd
    have hψ'_d :=
      hψ'_diff.hasDerivAt.scomp yHat (hz_cont.differentiableAt (by norm_num)).hasDerivAt
    exact ((hdz_d.mul (by simpa only [Function.comp_def,
      Complex.real_smul] using hψ'_d)).congr_of_eventuallyEq
      (hh_diff.mono fun _ hu ↦ hu.deriv)).congr_deriv (by ring)
  have hψHat_ev : deriv (fun u ↦ g u * h u) =ᶠ[𝓝 yHat] fun u ↦ deriv g u * h u + g u * deriv h u :=
    Eventually.mono (Eventually.and (Ioi_mem_nhds hy) hh_diff) fun u ⟨hu, hhu⟩ ↦ by
      have hm : HasDerivAt (fun x ↦ g x * h x)
          (((c0 * p * u ^ (p - 1) : ℝ) : ℂ) * h u +
            g u * (Complex.ofReal (deriv z u) * deriv ψCFT (z u))) u :=
        (hg_d1 hu).mul hhu
      rw [hm.deriv, ← (hg_d1 hu).deriv, ← hhu.deriv]
  have hdd_hat : deriv (deriv (fun u ↦ g u * h u)) yHat = deriv (deriv g) yHat * ψCFT (z yHat) +
      (2 * deriv g yHat * ((deriv z yHat : ℝ) : ℂ) + g yHat * ((deriv (deriv z) yHat : ℝ) : ℂ)) *
        deriv ψCFT (z yHat) +
          g yHat * ((deriv z yHat : ℝ) : ℂ) ^ 2 * deriv (deriv ψCFT) (z yHat) := by
    have hmul : HasDerivAt (fun u ↦ deriv g u * h u + g u * deriv h u)
        (((c0 * p * (p - 1) * yHat ^ (p - 2) : ℝ) : ℂ) * h yHat +
          deriv g yHat * (Complex.ofReal (deriv z yHat) * deriv ψCFT (z yHat)) +
          (((c0 * p * yHat ^ (p - 1) : ℝ) : ℂ) * deriv h yHat +
            g yHat * (((deriv (deriv z) yHat : ℝ) : ℂ) * deriv ψCFT (z yHat) +
              ((deriv z yHat : ℝ) : ℂ) ^ 2 * deriv (deriv ψCFT) (z yHat)))) yHat :=
      (hg_d2.mul hh_diff.self_of_nhds).add ((hg_d1 hy).mul hh_d2)
    rw [(hmul.congr_of_eventuallyEq hψHat_ev).deriv, ← hg_d2.deriv, ← (hg_d1 hy).deriv,
      hh_diff.self_of_nhds.deriv]
    simp only [h]; ring
  have hcross : 2 * deriv g yHat * ((deriv z yHat : ℝ) : ℂ) +
      g yHat * ((deriv (deriv z) yHat : ℝ) : ℂ) = 0 := by
    rw [(hg_d1 hy).deriv, hd1, hd2]
    have hp_eq : 2 * p + (1 / (2 * lam) - 1) = 0 := by
      have hlam_eq : 1 / (2 * lam) = 1 / (2 * l + 1) := by
        simp only [lam, wkbLambda_def]; ring
      rw [hlam_eq]
      have hne : 2 * l + 1 ≠ 0 := by linarith
      dsimp only [p]
      field_simp [hne]; ring
    have hpow : (yHat ^ (p - 1) : ℝ) * yHat ^ (1 / (2 * lam) - 1) =
        yHat ^ p * yHat ^ (1 / (2 * lam) - 2) := by
      rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
    dsimp only [g]
    exact_mod_cast show 2 * (c0 * p * yHat ^ (p - 1)) * (E ^ (1 / (2 * α)) / (2 * lam) *
        yHat ^ (1 / (2 * lam) - 1)) + c0 * yHat ^ p * (E ^ (1 / (2 * α)) / (2 * lam) *
        (1 / (2 * lam) - 1) * yHat ^ (1 / (2 * lam) - 2)) = 0 by
      linear_combination c0 * (E ^ (1 / (2 * α)) / (2 * lam)) *
        (2 * p * hpow + (yHat ^ p * yHat ^ (1 / (2 * lam) - 2)) * hp_eq)
  set S_coeff : ℝ := 3 * (deriv (deriv z) yHat) ^ 2 / (4 * (deriv z yHat) ^ 2) -
      deriv (deriv (deriv z)) yHat / (2 * deriv z yHat)
  have hg_schwarz : deriv (deriv g) yHat = (S_coeff : ℂ) * g yHat := by
    rw [hg_d2.deriv]
    have h1 : yHat ^ (1 / (2 * lam) - 2) = yHat ^ (1 / (2 * lam) - 1) * yHat⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hy]; congr 1; ring
    have h2 : yHat ^ (1 / (2 * lam) - 3) = yHat ^ (1 / (2 * lam) - 1) * (yHat ^ 2)⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]; congr 1; ring
    have hp : yHat ^ (p - 2) = yHat ^ p * (yHat ^ 2)⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]; congr 1
    have hp_rel : p * (p - 1) = 3 * (1 / (2 * lam) - 1) ^ 2 / 4 -
        (1 / (2 * lam) - 1) * (1 / (2 * lam) - 2) / 2 := by
      have hlam_eq : 1 / (2 * lam) = 1 / (2 * l + 1) := by
        simp only [lam, wkbLambda_def]; ring
      rw [hlam_eq]
      set d : ℝ := 2 * l + 1
      have hd : d ≠ 0 := by dsimp [d]; linarith
      change (l / d) * (l / d - 1) = 3 * (1 / d - 1) ^ 2 / 4 - (1 / d - 1) * (1 / d - 2) / 2
      field_simp [hd]; ring
    have hS_raw : S_coeff = (3 * (1 / (2 * lam) - 1) ^ 2 / 4 -
        (1 / (2 * lam) - 1) * (1 / (2 * lam) - 2) / 2) / yHat ^ 2 := by
      dsimp only [S_coeff, z]; rw [hd1, hd2, hd3, h1, h2]
      have hEA_ne : E ^ (1 / (2 * α)) ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'
      have hy_pow_ne : yHat ^ (1 / (2 * lam) - 1) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
      have hlam_ne : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam.ne'
      field_simp [hEA_ne, hy_pow_ne, hlam.ne', hlam_ne, hy.ne']
    have hS_eq : S_coeff = p * (p - 1) / yHat ^ 2 := by rw [hS_raw, ← hp_rel]
    dsimp only [g]
    exact_mod_cast show c0 * p * (p - 1) * yHat ^ (p - 2) = S_coeff * (c0 * yHat ^ p) by
      rw [hp, hS_eq]; ring
  have hpot' : (wkbPotQ α lam yHat : ℂ) +
      (eps : ℂ) ^ 2 * wkbXiPotC α lam ys (eps : ℂ) (yHat : ℂ) =
      (eps : ℂ) ^ 2 * (((deriv z yHat : ℝ) : ℂ) ^ 2 * (monsterPotC l α ys (z yHat : ℂ) +
        (z yHat : ℂ) ^ ((2 * α : ℝ) : ℂ) - (E : ℂ)) + (S_coeff : ℂ)) := by
    have h1 := congrArg ((eps : ℂ) ^ 2 * ·) (monsterPotC_liouville_eq (ys := ys) hα hl hE hy hcut)
    rw [show wkbLambda l = lam from rfl, show wkbEps α E = eps from rfl,
      show wkbYCoord α l E = z from rfl] at h1
    conv_rhs at h1 =>
      rw [Complex.ofReal_div, Complex.ofReal_pow, mul_add,
        mul_div_cancel₀ _ (pow_ne_zero 2 heps_ne)]
    rw [← add_sub_assoc] at h1
    dsimp only [S_coeff]
    exact h1.symm
  change deriv (deriv ψCFT) (z yHat) - (monsterPotC l α ys (z yHat : ℂ) +
      (z yHat : ℂ) ^ ((2 * α : ℝ) : ℂ) - (E : ℂ)) * ψCFT (z yHat) = 0 ↔
    -(eps : ℂ) ^ 2 * deriv (deriv (fun u ↦ g u * h u)) yHat +
      ((wkbPotQ α lam yHat : ℂ) + (eps : ℂ) ^ 2 * wkbXiPotC α lam ys (eps : ℂ) (yHat : ℂ)) *
        (g yHat * h yHat) = 0
  rw [hdd_hat, hcross, zero_mul, add_zero, hg_schwarz, hpot']
  have hfac : -(eps : ℂ) ^ 2 * ((S_coeff : ℂ) * g yHat * ψCFT (z yHat) +
        g yHat * ((deriv z yHat : ℝ) : ℂ) ^ 2 * deriv (deriv ψCFT) (z yHat)) +
      (eps : ℂ) ^ 2 * (((deriv z yHat : ℝ) : ℂ) ^ 2 * (monsterPotC l α ys (z yHat : ℂ) +
        (z yHat : ℂ) ^ ((2 * α : ℝ) : ℂ) - (E : ℂ)) + (S_coeff : ℂ)) * (g yHat * h yHat) =
      -((eps : ℂ) ^ 2 * g yHat * ((deriv z yHat : ℝ) : ℂ) ^ 2) * (deriv (deriv ψCFT) (z yHat) -
        (monsterPotC l α ys (z yHat : ℂ) + (z yHat : ℂ) ^ ((2 * α : ℝ) : ℂ) - (E : ℂ)) *
          ψCFT (z yHat)) := by simp only [h]; ring
  rw [hfac, mul_eq_zero]
  have hnz : -((eps : ℂ) ^ 2 * g yHat * ((deriv z yHat : ℝ) : ℂ) ^ 2) ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 heps_ne) hg_ne)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hdz_pos.ne')))
  exact ⟨fun h0 ↦ Or.inr h0, fun h0 ↦ h0.resolve_left hnz⟩

/-- Counterexample witnessing both printed discrepancies in `monsterPotPrinted`: the centrifugal
exponent `1/y` vs `1/y^2` (`L = 0, l = 1/2`) and the `+2` vs `-2` log-sum sign (`L = 1, l = 0`)
on genuine standing-domain parameters (`α = 2, E = 1, yHat = 2, y₁ = 1/2`). -/
theorem erratum_eqA4_monsterPot_counterexample :
    TauCeti.liouvillePotential (wkbYCoord 2 (1 / 2) 1)
        (fun y ↦ monsterPotPrinted (1 / 2) 2 (Fin.elim0) y + y ^ (2 * (2 : ℝ)) - 1) 2 ≠
      wkbPotQ 2 (wkbLambda (1 / 2)) 2 / (wkbEps 2 1) ^ 2 +
        wkbXiPot 2 (wkbLambda (1 / 2)) (Fin.elim0) (wkbEps 2 1) 2 ∧
    TauCeti.liouvillePotential (wkbYCoord 2 0 1)
        (fun y ↦ monsterPotPrinted 0 2 ![1 / 2] y + y ^ (2 * (2 : ℝ)) - 1) 2 ≠
      wkbPotQ 2 (wkbLambda 0) 2 / (wkbEps 2 1) ^ 2 +
        wkbXiPot 2 (wkbLambda 0) ![1 / 2] (wkbEps 2 1) 2 := by
  refine ⟨fun h2 ↦ ?_, fun h2 ↦ ?_⟩
  · have h1 := liouvillePotential_monsterPot (α := 2) (l := 1 / 2) (E := 1) (yHat := 2)
      (ys := Fin.elim0) (by norm_num) (by norm_num) zero_lt_one (by norm_num) fun a ↦ Fin.elim0 a
    have hdiff : TauCeti.liouvillePotential (wkbYCoord 2 (1 / 2) 1)
        (fun y ↦ monsterPotPrinted (1 / 2) 2 (Fin.elim0) y + y ^ (2 * (2 : ℝ)) - 1) 2 -
        TauCeti.liouvillePotential (wkbYCoord 2 (1 / 2) 1)
        (fun y ↦ monsterPot (1 / 2) 2 (Fin.elim0) y + y ^ (2 * (2 : ℝ)) - 1) 2 = 0 := by
      rw [h1, h2, sub_self]
    simp only [TauCeti.liouvillePotential_apply, monsterPotPrinted_def, monsterPot_def,
      Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, sub_zero] at hdiff
    obtain ⟨_, hz_pos, hdz_pos, _, _, _⟩ :=
      wkbYCoord_derivs (α := 2) (l := 1 / 2) (E := 1) (yHat :=
        2) zero_lt_one (by norm_num) (by norm_num)
    have hne : wkbYCoord 2 (1 / 2) 1 2 ≠ 1 := fun hs ↦ by
      have hsq := congrArg (· ^ 2) hs
      simp only [wkbYCoord_def, Real.one_rpow, one_mul, one_pow] at hsq
      rw [show (1 : ℝ) / (2 * (1 / 2 : ℝ) + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
    have hzero : (deriv (wkbYCoord 2 (1 / 2) 1) 2) ^ 2 * ((1 / 2 : ℝ) * (1 / 2 + 1) *
        ((wkbYCoord 2 (1 / 2) 1 2)⁻¹ - ((wkbYCoord 2 (1 / 2) 1 2) ^ 2)⁻¹)) = 0 := by
      linear_combination hdiff
    rcases mul_eq_zero.mp hzero with h | h
    · exact pow_ne_zero 2 hdz_pos.ne' h
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · rcases mul_eq_zero.mp (show wkbYCoord 2 (1 / 2) 1 2 * (wkbYCoord 2 (1 / 2) 1 2 - 1) = 0 by
          linear_combination -inv_inj.mp (sub_eq_zero.mp h)) with h0 | h1'
        · exact hz_pos.ne' h0
        · exact hne (sub_eq_zero.mp h1')
  · have hne : ∀ a : Fin 1,
        (2 : ℝ) ^ ((2 + 1) / wkbLambda 0) ≠ (wkbEps 2 1) ^ 2 * (![1 / 2] : Fin 1 → ℝ) a :=
          fun a ↦ by
      fin_cases a; simp only [wkbLambda_def, wkbEps_def]; norm_num
    have h1 := liouvillePotential_monsterPot (α := 2) (l := 0) (E := 1) (yHat := 2)
      (ys := ![1 / 2]) (by norm_num) (by norm_num) zero_lt_one (by norm_num) hne
    have hdiff : TauCeti.liouvillePotential (wkbYCoord 2 0 1)
        (fun y ↦ monsterPotPrinted 0 2 ![1 / 2] y + y ^ (2 * (2 : ℝ)) - 1) 2 -
        TauCeti.liouvillePotential (wkbYCoord 2 0 1)
        (fun y ↦ monsterPot 0 2 ![1 / 2] y + y ^ (2 * (2 : ℝ)) - 1) 2 = 0 := by
      rw [h1, h2, sub_self]
    obtain ⟨_, _, hdz_pos, _, _, _⟩ :=
      wkbYCoord_derivs (α := 2) (l := 0) (E := 1) (yHat :=
        2) zero_lt_one (by norm_num) (by norm_num)
    simp only [TauCeti.liouvillePotential_apply, monsterPotPrinted_def, monsterPot_def,
      zero_mul, zero_div, zero_add, zero_sub, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
      show wkbYCoord 2 0 1 2 = 2 by simp only [wkbYCoord_def]; norm_num] at hdiff
    have hzero : (deriv (wkbYCoord 2 0 1) 2) ^ 2 *
        (4 * deriv (deriv (fun u : ℝ ↦ Real.log (u ^ (2 * (2 : ℝ) + 2) - 1 / 2))) 2) = 0 := by
      linear_combination hdiff
    rw [deriv_deriv_log_rpow_sub (u := (2 : ℝ)) (2 * (2 : ℝ) + 2) (1 / 2 : ℝ)
      (by norm_num) (by norm_num)] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · exact pow_ne_zero 2 hdz_pos.ne' h
    · norm_num at h

/-- Counterexample witnessing that literal `wkbPotQPrinted` (`\hat{y}^{1/λ}`) disagrees with
the Liouville potential (`α = 2, l = 0, L = 0, E = 1, yHat = 2`). -/
theorem erratum_eqA8_wkbPotQ_counterexample :
    TauCeti.liouvillePotential (wkbYCoord 2 0 1)
        (fun y ↦ monsterPot 0 2 (Fin.elim0) y + y ^ (2 * (2 : ℝ)) - 1) 2 ≠
      wkbPotQPrinted 2 (wkbLambda 0) 2 / (wkbEps 2 1) ^ 2 +
        wkbXiPot 2 (wkbLambda 0) (Fin.elim0) (wkbEps 2 1) 2 := by
  have h1 := liouvillePotential_monsterPot (α := 2) (l := 0) (E := 1) (yHat := 2)
    (ys := Fin.elim0) (by norm_num) (by norm_num) zero_lt_one (by norm_num) fun a ↦ Fin.elim0 a
  intro h2; rw [h1] at h2
  simp only [wkbPotQ_def, wkbPotQPrinted_def, wkbLambda_def, wkbEps_def, zero_add,
    Real.one_rpow, one_pow, div_one, add_left_inj] at h2
  norm_num at h2

end MonsterLiouville

end Papers.arxiv_2212_13957
