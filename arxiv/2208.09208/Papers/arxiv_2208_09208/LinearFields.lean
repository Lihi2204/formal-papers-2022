/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Nedjalkov, Mauro Ballicchia, Robert
   Kosik, Josef Weinbub, "Gauge-Invariant Semi-Discrete Wigner Theory", arXiv:2208.09208 (v3),
   https://arxiv.org/abs/2208.09208, DOI: https://doi.org/10.1103/PhysRevA.106.052213. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2208_09208.LinearFieldIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Linear Electromagnetic Fields: Appendix B Bounds, Discrete Linear EM Equation, and Erratum 2

This module builds on `LinearFieldIntegrals` to formalize Appendix B, Section III.A
(Section III, Eq. (23)), and Appendix C of *Gauge-Invariant Semi-Discrete Wigner
Theory* (`arXiv:2208.09208v3`, Phys. Rev.
A 106, 052213 (2022)) on canonical `Mathlib`, `PaperLib.Analysis.Fourier.BoxFourier`, and
`Papers.arxiv_2208_09208.Defs` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_09208.magneticSuppressionFactor`,
  `Papers.arxiv_2208_09208.kineticCoeff`, `Papers.arxiv_2208_09208.firstMagCoeff`,
  `Papers.arxiv_2208_09208.secondMagCoeff`, `Papers.arxiv_2208_09208.quadMagCoeff`,
  `Papers.arxiv_2208_09208.firstMagTerm_bound_of_kineticTerm`,
  `Papers.arxiv_2208_09208.secondMagTerm_bound_of_firstMagTerm`,
  `Papers.arxiv_2208_09208.quadMagTerm_bound_of_secondMagTerm`,
  `Papers.arxiv_2208_09208.appendixB_nanoscale_hierarchy`: Appendix B nanoscale scale analysis
  and concrete SI electron hierarchy.
* `Papers.arxiv_2208_09208.linearEMTauOp`,
  `Papers.arxiv_2208_09208.discreteLinearEMOp`,
  `Papers.arxiv_2208_09208.linearEMTauOp_eq_discreteLinearEMOp`,
  `Papers.arxiv_2208_09208.discreteLinearEMRHS`,
  `Papers.arxiv_2208_09208.discreteLinearEMOp_eq_discreteLinearEMRHS`,
  `Papers.arxiv_2208_09208.printedEqDiscreteRHS`,
  `Papers.arxiv_2208_09208.printedAppendixCRHS`,
  `Papers.arxiv_2208_09208.erratum2_eqdiscrete_counterexample`,
  `Papers.arxiv_2208_09208.erratum2_appendixC_counterexample`,
  `Papers.arxiv_2208_09208.exists_nontrivial_discreteLinearEM_witness`: exact finite-coherence
  linear EM equation, Erratum 2 counterexamples for Eq. (23) and Appendix C, and
  smooth compactly supported non-vacuity witness.

## Source correspondence

In `main.tex` (`arXiv:2208.09208v3`):
* Appendix B: `magneticSuppressionFactor`, `firstMagTerm_bound_of_kineticTerm`,
  `secondMagTerm_bound_of_firstMagTerm`, `quadMagTerm_bound_of_secondMagTerm`,
  `appendixB_nanoscale_hierarchy`.
* Section III.A, Eq. (23): `linearEMTauOp`, `discreteLinearEMOp`,
  `discreteLinearEMRHS`, `discreteLinearEMOp_eq_discreteLinearEMRHS`, `printedEqDiscreteRHS`.
* Appendix C: `printedAppendixCRHS`, `erratum2_appendixC_counterexample`.

## Formalization Notes

* **Erratum 2 (Eq. (23) lines 742–762 and Appendix C lines 1198, 1208–1236)**: the
  second magnetic `B₁` terms swap `∂_x` and `∂_y` on all three terms, duplicate the `1 / 6`
  `m_y ≠ 0` term (once inside `2 / 12` over `m ≠ 0` and again in `1 / 6` over `m_y ≠ 0`), omit
  the `m_x = 0` Kronecker restriction on the `m_y ≠ 0` term, and Appendix C line 1198 prints
  `(M_y - m_y) ΔP_x` instead of `(M_y - m_y) ΔP_y`.
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter Topology
open scoped BigOperators ContDiff ENNReal Interval Matrix

namespace Papers.arxiv_2208_09208

/-! ### Section 3: Appendix B Nanoscale Magnitude Bounds -/

section AppendixBNanoscaleBounds

/-- Dimensionless magnetic suppression factor `I = |e B s Δx| / ℏ` from Appendix B
(Appendix B, `main.tex:1161`). -/
def magneticSuppressionFactor (e B s Δx ℏ : ℝ) : ℝ :=
  |e * B * s * Δx| / ℏ

/-- Defining formula for `magneticSuppressionFactor`. -/
theorem magneticSuppressionFactor_def (e B s Δx ℏ : ℝ) :
    magneticSuppressionFactor e B s Δx ℏ = |e * B * s * Δx| / ℏ := by
  rw [magneticSuppressionFactor]

/-- Magnitude scale `|P| / (m Δx)` of the kinetic advection term `(P / m) · ∂_x` in
Eq. (22). -/
def kineticCoeff (P m Δx : ℝ) : ℝ :=
  |P| / (m * Δx)

/-- Defining formula for `kineticCoeff`. -/
theorem kineticCoeff_def (P m Δx : ℝ) :
    kineticCoeff P m Δx = |P| / (m * Δx) := by
  rw [kineticCoeff]

/-- Magnitude scale `|e B P s| / (m ℏ)` of the first magnetic term in Eq. (22). -/
def firstMagCoeff (e B P s m ℏ : ℝ) : ℝ :=
  |e * B * P * s| / (m * ℏ)

/-- Defining formula for `firstMagCoeff`. -/
theorem firstMagCoeff_def (e B P s m ℏ : ℝ) :
    firstMagCoeff e B P s m ℏ = |e * B * P * s| / (m * ℏ) := by
  rw [firstMagCoeff]

/-- Magnitude scale `|B₁ e s²| / (12 m Δx)` of the second (linear-gradient) magnetic term in
Eq. (22). -/
def secondMagCoeff (B₁ e s m Δx : ℝ) : ℝ :=
  |B₁ * e * s ^ 2| / (12 * m * Δx)

/-- Defining formula for `secondMagCoeff`. -/
theorem secondMagCoeff_def (B₁ e s m Δx : ℝ) :
    secondMagCoeff B₁ e s m Δx = |B₁ * e * s ^ 2| / (12 * m * Δx) := by
  rw [secondMagCoeff]

/-- Magnitude scale `|e² B₁ B s³| / (12 m ℏ)` of the neglected quadratic magnetic term in
Eq. (22). -/
def quadMagCoeff (e B₁ B s m ℏ : ℝ) : ℝ :=
  |e ^ 2 * B₁ * B * s ^ 3| / (12 * m * ℏ)

/-- Defining formula for `quadMagCoeff`. -/
theorem quadMagCoeff_def (e B₁ B s m ℏ : ℝ) :
    quadMagCoeff e B₁ B s m ℏ = |e ^ 2 * B₁ * B * s ^ 3| / (12 * m * ℏ) := by
  rw [quadMagCoeff]

/-- Exact ratio between the first magnetic coefficient and the kinetic advection coefficient:
`firstMagCoeff = magneticSuppressionFactor * kineticCoeff`. -/
theorem firstMagTerm_bound_of_kineticTerm (e B P s m ℏ : ℝ) {Δx : ℝ} (hΔx : 0 < Δx) :
    firstMagCoeff e B P s m ℏ =
      magneticSuppressionFactor e B s Δx ℏ * kineticCoeff P m Δx := by
  rw [firstMagCoeff_def, magneticSuppressionFactor_def, kineticCoeff_def]
  have hnum : |e * B * P * s| = |e * B * s * Δx| * |P| / Δx := by
    rw [← abs_mul, show (e * B * s * Δx) * P = (e * B * P * s) * Δx by ring,
      abs_mul (e * B * P * s) Δx, abs_of_pos hΔx, mul_div_cancel_right₀ _ hΔx.ne']
  rw [hnum]
  by_cases hhm : m * ℏ = 0
  · rcases mul_eq_zero.1 hhm with hm | hℏ
    · simp [hm]
    · simp [hℏ]
  · have hm : m ≠ 0 := left_ne_zero_of_mul hhm
    have hℏ : ℏ ≠ 0 := right_ne_zero_of_mul hhm
    field_simp [hm, hℏ, hΔx.ne']

/-- Upper bound on the second (linear-gradient) magnetic term relative to the first magnetic term
when `|B₁| L_c ≤ |B|` and `P = M (2π ℏ / L_c)`. -/
theorem secondMagTerm_bound_of_firstMagTerm {B B₁ e s m ℏ Δx Lc M P : ℝ}
    (hB : B ≠ 0) (hm : 0 < m) (hℏ : 0 < ℏ) (hΔx : 0 < Δx) (hLc : 0 < Lc) (hM : 0 < M)
    (hB₁ : |B₁| * Lc ≤ |B|) (hP : P = M * (2 * Real.pi * ℏ / Lc)) :
    secondMagCoeff B₁ e s m Δx ≤
      (|s| / (24 * Real.pi * M * Δx)) * firstMagCoeff e B P s m ℏ := by
  rw [secondMagCoeff_def, firstMagCoeff_def]
  have hPpos : 0 < P := by rw [hP]; positivity
  have hPne : P ≠ 0 := hPpos.ne'
  have h1 : |B₁ * e * s ^ 2| / (12 * m * Δx) =
      (|B₁| / |B|) * (|s| * ℏ / (12 * |P| * Δx)) * (|e * B * P * s| / (m * ℏ)) := by
    have hnum : |B₁ * e * s ^ 2| = |B₁| * |e| * |s| ^ 2 := by simp only [abs_mul, abs_pow]
    have hden : |e * B * P * s| = |e| * |B| * |P| * |s| := by simp only [abs_mul]
    rw [hnum, hden]
    have hPabs : |P| ≠ 0 := abs_ne_zero.2 hPne
    have hBabs : |B| ≠ 0 := abs_ne_zero.2 hB
    field_simp [hm.ne', hℏ.ne', hΔx.ne', hPabs, hBabs]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hB_le : |B₁| / |B| ≤ 1 / Lc := by
    rw [div_le_div_iff₀ (abs_pos.2 hB) hLc, one_mul]
    exact hB₁
  have hP_eq : |s| * ℏ / (12 * |P| * Δx) = Lc * (|s| / (24 * Real.pi * M * Δx)) := by
    rw [abs_of_pos hPpos, hP]
    field_simp [hLc.ne', hM.ne', hΔx.ne', Real.pi_ne_zero, hℏ.ne']
    ring
  rw [hP_eq]
  calc (|B₁| / |B|) * (Lc * (|s| / (24 * Real.pi * M * Δx)))
      ≤ (1 / Lc) * (Lc * (|s| / (24 * Real.pi * M * Δx))) := by gcongr
    _ = |s| / (24 * Real.pi * M * Δx) := by field_simp [hLc.ne']

/-- Exact ratio between the quadratic magnetic coefficient and the second magnetic coefficient:
`quadMagCoeff = magneticSuppressionFactor * secondMagCoeff`. -/
theorem quadMagTerm_bound_of_secondMagTerm (e B₁ B s m ℏ : ℝ) {Δx : ℝ} (hΔx : 0 < Δx) :
    quadMagCoeff e B₁ B s m ℏ =
      magneticSuppressionFactor e B s Δx ℏ * secondMagCoeff B₁ e s m Δx := by
  rw [quadMagCoeff_def, magneticSuppressionFactor_def, secondMagCoeff_def]
  have hnum : |e ^ 2 * B₁ * B * s ^ 3| = |e * B * s * Δx| * |B₁ * e * s ^ 2| / Δx := by
    rw [← abs_mul, show (e * B * s * Δx) * (B₁ * e * s ^ 2) = (e ^ 2 * B₁ * B * s ^ 3) * Δx by
      ring, abs_mul (e ^ 2 * B₁ * B * s ^ 3) Δx, abs_of_pos hΔx, mul_div_cancel_right₀ _ hΔx.ne']
  rw [hnum]
  by_cases hhm : m * ℏ = 0
  · rcases mul_eq_zero.1 hhm with hm | hℏ
    · simp [hm]
    · simp [hℏ]
  · have hm : m ≠ 0 := left_ne_zero_of_mul hhm
    have hℏ : ℏ ≠ 0 := right_ne_zero_of_mul hhm
    field_simp [hm, hℏ, hΔx.ne']

/-- Concrete Appendix B (Appendix B, `main.tex:1143-1165`) nanoscale instantiation using
standard SI electron parameters (`s = 20 nm`, `Δx = 1 nm`, `L_c = 100 nm`, `M = 25`, `B₀ = 1 T`,
`B₁ = 1 / L_c`): `I < 1 / 10` and `10¹⁴ < kineticCoeff < 10¹⁵`,
`10¹¹ < firstMagCoeff < kineticCoeff`, `10¹⁰ < secondMagCoeff < firstMagCoeff`, and
`10⁹ < quadMagCoeff < 10¹⁰ < secondMagCoeff`. -/
theorem appendixB_nanoscale_hierarchy :
    let e : ℝ := 1.602176634e-19
    let ℏ : ℝ := 1.054571817e-34
    let m : ℝ := 9.1093837015e-31
    let s : ℝ := 20e-9
    let Δx : ℝ := 1e-9
    let Lc : ℝ := 100e-9
    let B₀ : ℝ := 1
    let B₁ : ℝ := 1 / Lc
    let P : ℝ := 25 * (2 * Real.pi * ℏ / Lc)
    magneticSuppressionFactor e B₀ s Δx ℏ < 1 / 10 ∧
      (10 ^ 14 < kineticCoeff P m Δx ∧ kineticCoeff P m Δx < 10 ^ 15) ∧
      (10 ^ 11 < firstMagCoeff e B₀ P s m ℏ ∧ firstMagCoeff e B₀ P s m ℏ < kineticCoeff P m Δx) ∧
      (10 ^ 10 < secondMagCoeff B₁ e s m Δx ∧
        secondMagCoeff B₁ e s m Δx < firstMagCoeff e B₀ P s m ℏ) ∧
      (10 ^ 9 < quadMagCoeff e B₁ B₀ s m ℏ ∧ quadMagCoeff e B₁ B₀ s m ℏ < 10 ^ 10 ∧
        quadMagCoeff e B₁ B₀ s m ℏ < secondMagCoeff B₁ e s m Δx) := by
  intro e ℏ m s Δx Lc B₀ B₁ P
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hP_pos : 0 < P := by dsimp [P, ℏ, Lc]; positivity
  have hI : magneticSuppressionFactor e B₀ s Δx ℏ < 1 / 10 := by
    rw [magneticSuppressionFactor_def]; norm_num [e, B₀, s, Δx, ℏ]
  have hkin : 10 ^ 14 < kineticCoeff P m Δx ∧ kineticCoeff P m Δx < 10 ^ 15 := by
    rw [kineticCoeff_def, abs_of_pos hP_pos]
    have hkeq : P / (m * Δx) = 50 * Real.pi * ℏ / (Lc * m * Δx) := by dsimp [P]; ring
    rw [hkeq, lt_div_iff₀ (by dsimp [Lc, m, Δx]; positivity),
      div_lt_iff₀ (by dsimp [Lc, m, Δx]; positivity)]
    dsimp [Lc, m, Δx, ℏ]
    exact ⟨by linarith [hpi3], by linarith [hpi4]⟩
  have hfirst_eq := firstMagTerm_bound_of_kineticTerm e B₀ P s m ℏ (Δx := Δx) (by norm_num [Δx])
  have hfirst : 10 ^ 11 < firstMagCoeff e B₀ P s m ℏ ∧
      firstMagCoeff e B₀ P s m ℏ < kineticCoeff P m Δx := by
    constructor
    · rw [firstMagCoeff_def, abs_of_pos (by dsimp [e, B₀, s]; positivity)]
      have hℏ0 : ℏ ≠ 0 := by norm_num [ℏ]
      have hfeq : e * B₀ * P * s / (m * ℏ) = 50 * e * B₀ * s * Real.pi / (Lc * m) := by
        dsimp [P]; field_simp [hℏ0]; ring
      rw [hfeq, lt_div_iff₀ (by dsimp [Lc, m]; positivity)]
      dsimp [e, B₀, s, Lc, m]; linarith [hpi3]
    · rw [hfirst_eq]
      exact mul_lt_of_lt_one_left (by linarith [hkin.1]) (hI.trans (by norm_num))
  have hsecond : 10 ^ 10 < secondMagCoeff B₁ e s m Δx ∧
      secondMagCoeff B₁ e s m Δx < firstMagCoeff e B₀ P s m ℏ := by
    constructor
    · rw [secondMagCoeff_def]; norm_num [B₁, Lc, e, s, m, Δx]
    · have hbd := secondMagTerm_bound_of_firstMagTerm (B := B₀) (B₁ := B₁) (e := e) (s := s)
        (m := m) (ℏ := ℏ) (Δx := Δx) (Lc := Lc) (M := 25) (P := P) (by norm_num [B₀])
        (by norm_num [m]) (by norm_num [ℏ]) (by norm_num [Δx]) (by norm_num [Lc]) (by norm_num)
        (by norm_num [B₁, B₀, Lc]) rfl
      have hfac : |s| / (24 * Real.pi * 25 * Δx) < 1 / 10 := by
        rw [abs_of_pos (by norm_num [s])]; dsimp [s, Δx]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [hpi3]
      exact hbd.trans_lt (mul_lt_of_lt_one_left (by linarith [hfirst.1]) (by linarith [hfac]))
  have hquad_eq := quadMagTerm_bound_of_secondMagTerm e B₁ B₀ s m ℏ (Δx := Δx) (by norm_num [Δx])
  have hquad : 10 ^ 9 < quadMagCoeff e B₁ B₀ s m ℏ ∧ quadMagCoeff e B₁ B₀ s m ℏ < 10 ^ 10 ∧
      quadMagCoeff e B₁ B₀ s m ℏ < secondMagCoeff B₁ e s m Δx := by
    have hq_lo : 10 ^ 9 < quadMagCoeff e B₁ B₀ s m ℏ := by
      rw [quadMagCoeff_def]; norm_num [e, B₁, B₀, Lc, s, m, ℏ]
    have hq_lt_sec : quadMagCoeff e B₁ B₀ s m ℏ < secondMagCoeff B₁ e s m Δx := by
      rw [hquad_eq]; exact mul_lt_of_lt_one_left (by linarith [hsecond.1]) (hI.trans (by norm_num))
    have hq_hi : quadMagCoeff e B₁ B₀ s m ℏ < 10 ^ 10 := by
      rw [quadMagCoeff_def]; norm_num [e, B₁, B₀, Lc, s, m, ℏ]
    exact ⟨hq_lo, hq_hi, hq_lt_sec⟩
  exact ⟨hI, hkin, hfirst, hsecond, hquad⟩

end AppendixBNanoscaleBounds

/-! ### Section 4: Finite-Coherence Linear EM Equation, Erratum 2, and Witness -/

section DiscreteLinearEMAndErratum2

/-- Pre-`τ`-integration 2D finite-coherence linear EM right-hand side operator combining the
electric Eq. (15)/Eq. (16) term and the first and second magnetic terms of Eq. (9)
(before dropping the quadratic `B₁ B(y)` term). -/
def linearEMTauOp (ℏ e mass Ex Ey B₀ B₁ : ℝ) (L P x : Vec2)
    (fw dx_fw dy_fw : Mode2 → Vec2 → ℂ) (M : Mode2) : ℂ :=
  ((L 0 * L 1 : ℝ) : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
    ∑' k : Mode2, Complex.exp (-Complex.I * ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
      (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
      (((-((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ((∫ τ in (-1 : ℝ)..1,
          (![s 0, s 1, 0] ⬝ᵥ
            linearElectricField3D Ex Ey ![x 0 + s 0 * τ / 2, x 1 + s 1 * τ / 2, 0]) : ℝ) : ℂ) +
        ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ((∫ τ in (-1 : ℝ)..1,
          (![s 0, s 1, 0] ⨯₃
            linearMagneticField3D B₀ B₁ ![x 0 + s 0 * τ / 2, x 1 + s 1 * τ / 2, 0]) ⬝ᵥ
            ![P 0 / mass, P 1 / mass, 0] : ℝ) : ℂ)) * fw (M - k) x) +
        ((-(e / (2 * mass)) * ∫ τ in (-1 : ℝ)..1, (τ / 2) * ((![s 0, s 1, 0] ⨯₃
          linearMagneticField3D B₀ B₁ ![x 0 + s 0 * τ / 2, x 1 + s 1 * τ / 2, 0]) ⬝ᵥ
          ![1, 0, 0]) : ℝ) : ℂ) * dx_fw (M - k) x +
        ((-(e / (2 * mass)) * ∫ τ in (-1 : ℝ)..1, (τ / 2) * ((![s 0, s 1, 0] ⨯₃
          linearMagneticField3D B₀ B₁ ![x 0 + s 0 * τ / 2, x 1 + s 1 * τ / 2, 0]) ⬝ᵥ
          ![0, 1, 0]) : ℝ) : ℂ) * dy_fw (M - k) x)

/-- Defining formula for `linearEMTauOp`. -/
theorem linearEMTauOp_def (ℏ e mass Ex Ey B₀ B₁ : ℝ) (L P x : Vec2)
    (fw dx_fw dy_fw : Mode2 → Vec2 → ℂ) (M : Mode2) :
    linearEMTauOp ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw M =
      ((L 0 * L 1 : ℝ) : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        ∑' k : Mode2, Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          (((-((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ((∫ τ in (-1 : ℝ)..1,
              (![s 0, s 1, 0] ⬝ᵥ linearElectricField3D Ex Ey
                ![x 0 + s 0 * τ / 2, x 1 + s 1 * τ / 2, 0]) : ℝ) : ℂ) +
            ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ((∫ τ in (-1 : ℝ)..1,
              (![s 0, s 1, 0] ⨯₃ linearMagneticField3D B₀ B₁
                ![x 0 + s 0 * τ / 2, x 1 + s 1 * τ / 2, 0]) ⬝ᵥ
                ![P 0 / mass, P 1 / mass, 0] : ℝ) : ℂ)) * fw (M - k) x) +
            ((-(e / (2 * mass)) * ∫ τ in (-1 : ℝ)..1, (τ / 2) * ((![s 0, s 1, 0] ⨯₃
              linearMagneticField3D B₀ B₁ ![x 0 + s 0 * τ / 2, x 1 + s 1 * τ / 2, 0]) ⬝ᵥ
              ![1, 0, 0]) : ℝ) : ℂ) * dx_fw (M - k) x +
            ((-(e / (2 * mass)) * ∫ τ in (-1 : ℝ)..1, (τ / 2) * ((![s 0, s 1, 0] ⨯₃
              linearMagneticField3D B₀ B₁ ![x 0 + s 0 * τ / 2, x 1 + s 1 * τ / 2, 0]) ⬝ᵥ
              ![0, 1, 0]) : ℝ) : ℂ) * dy_fw (M - k) x) := by
  rw [linearEMTauOp]

/-- `τ`-integrated 2D finite-coherence linear EM right-hand side operator obtained from
Eq. (22) (without the neglected quadratic magnetic term) and Eq. (21) (with the
repaired `+` sign in `{\cal T}`). -/
def discreteLinearEMOp (ℏ e mass Ex Ey B₀ B₁ : ℝ) (L P x : Vec2)
    (fw dx_fw dy_fw : Mode2 → Vec2 → ℂ) (M : Mode2) : ℂ :=
  ((L 0 * L 1 : ℝ) : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
    ∑' k : Mode2, Complex.exp (-Complex.I * ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
      (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
      (((-((e : ℂ) / (Complex.I * (ℏ : ℂ))) *
          (((Ex * x 0 + linearMagneticScalar B₀ B₁ (x 1) * P 1 / mass) : ℝ) : ℂ) * (s 0 : ℂ) -
        ((e : ℂ) / (Complex.I * (ℏ : ℂ))) *
          (((Ey * x 1 - linearMagneticScalar B₀ B₁ (x 1) * P 0 / mass) : ℝ) : ℂ) * (s 1 : ℂ)) *
          fw (M - k) x) -
        ((B₁ * e / (12 * mass) : ℝ) : ℂ) *
          ((s 1 : ℂ) ^ 2 * dx_fw (M - k) x - (s 1 : ℂ) * (s 0 : ℂ) * dy_fw (M - k) x))

/-- Defining formula for `discreteLinearEMOp`. -/
theorem discreteLinearEMOp_def (ℏ e mass Ex Ey B₀ B₁ : ℝ) (L P x : Vec2)
    (fw dx_fw dy_fw : Mode2 → Vec2 → ℂ) (M : Mode2) :
    discreteLinearEMOp ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw M =
      ((L 0 * L 1 : ℝ) : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        ∑' k : Mode2, Complex.exp (-Complex.I * ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          (((-((e : ℂ) / (Complex.I * (ℏ : ℂ))) *
              (((Ex * x 0 + linearMagneticScalar B₀ B₁ (x 1) * P 1 / mass) : ℝ) : ℂ) *
                (s 0 : ℂ) -
            ((e : ℂ) / (Complex.I * (ℏ : ℂ))) *
              (((Ey * x 1 - linearMagneticScalar B₀ B₁ (x 1) * P 0 / mass) : ℝ) : ℂ) *
                (s 1 : ℂ)) * fw (M - k) x) -
            ((B₁ * e / (12 * mass) : ℝ) : ℂ) *
              ((s 1 : ℂ) ^ 2 * dx_fw (M - k) x -
                (s 1 : ℂ) * (s 0 : ℂ) * dy_fw (M - k) x)) := by
  rw [discreteLinearEMOp]

/-- Exact identification `linearEMTauOp = discreteLinearEMOp` by evaluating the three `τ`
integrals over `[-1, 1]`. -/
theorem linearEMTauOp_eq_discreteLinearEMOp (ℏ e mass Ex Ey B₀ B₁ : ℝ) (L P x : Vec2)
    (fw dx_fw dy_fw : Mode2 → Vec2 → ℂ) (M : Mode2) :
    linearEMTauOp ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw M =
      discreteLinearEMOp ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw M := by
  rw [linearEMTauOp_def, discreteLinearEMOp_def]
  refine congrArg ((((L 0 * L 1 : ℝ) : ℂ)⁻¹) * ·)
    (setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ ?_)
  refine tsum_congr fun k ↦ ?_
  congr 1
  have hs0 : (![s 0, s 1, 0] : Vec3) 0 = s 0 := rfl
  have hs1 : (![s 0, s 1, 0] : Vec3) 1 = s 1 := rfl
  have h1 := tauIntegral_linearElectricField3D_eq Ex Ey x s
  have h2 := tauIntegral_linearMagnetic_first_eq B₀ B₁ mass x P ![s 0, s 1, 0]
  have h3 := tauIntegral_linearMagnetic_second_eq B₀ B₁ e mass 1 0 x ![s 0, s 1, 0]
  have h4 := tauIntegral_linearMagnetic_second_eq B₀ B₁ e mass 0 1 x ![s 0, s 1, 0]
  rw [hs0, hs1] at h2 h3 h4
  rw [h1, h2, h3, h4]
  push_cast
  ring

/-- Repaired exact finite-coherence linear EM right-hand side (Eq. (23) / Appendix C
with exact `s`-Fourier moments and unswapped spatial derivatives). -/
def discreteLinearEMRHS (ℏ e mass Ex Ey B₀ B₁ : ℝ) (L P x : Vec2)
    (fw dx_fw dy_fw : Mode2 → Vec2 → ℂ) (M : Mode2) : ℂ :=
  let ΔP0 := discreteMomentumStep2D ℏ L 0;
  let ΔP1 := discreteMomentumStep2D ℏ L 1;
  let By := linearMagneticScalar B₀ B₁ (x 1);
  -((e * (Ex * x 0 + By * P 1 / mass) : ℝ) : ℂ) * ∑' mx : ℤ,
      (if mx = 0 then (0 : ℂ) else (-1 : ℂ) ^ mx / ((mx : ℂ) * (ΔP0 : ℂ))) *
        fw (M - ![mx, 0]) x -
    ((e * (Ey * x 1 - By * P 0 / mass) : ℝ) : ℂ) * ∑' my : ℤ,
      (if my = 0 then (0 : ℂ) else (-1 : ℂ) ^ my / ((my : ℂ) * (ΔP1 : ℂ))) *
        fw (M - ![0, my]) x -
    ((B₁ * e * L 1 ^ 2 / (144 * mass) : ℝ) : ℂ) * dx_fw M x -
    ((B₁ * ℏ ^ 2 * e / (6 * mass) : ℝ) : ℂ) * ∑' my : ℤ,
      (if my = 0 then (0 : ℂ) else (-1 : ℂ) ^ my / ((my : ℂ) * (ΔP1 : ℂ)) ^ 2) *
        dx_fw (M - ![0, my]) x -
    ((B₁ * ℏ ^ 2 * e / (12 * mass) : ℝ) : ℂ) * ∑' k : Mode2,
      (if k 0 = 0 ∨ k 1 = 0 then (0 : ℂ)
       else ((-1 : ℂ) ^ (k 0) / ((k 0 : ℂ) * (ΔP0 : ℂ))) *
         ((-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (ΔP1 : ℂ)))) * dy_fw (M - k) x

/-- Defining formula for `discreteLinearEMRHS`. -/
theorem discreteLinearEMRHS_def (ℏ e mass Ex Ey B₀ B₁ : ℝ) (L P x : Vec2)
    (fw dx_fw dy_fw : Mode2 → Vec2 → ℂ) (M : Mode2) :
    discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw M =
      -((e * (Ex * x 0 + linearMagneticScalar B₀ B₁ (x 1) * P 1 / mass) : ℝ) : ℂ) * ∑' mx : ℤ,
          (if mx = 0 then (0 : ℂ) else (-1 : ℂ) ^ mx /
            ((mx : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) * fw (M - ![mx, 0]) x -
        ((e * (Ey * x 1 - linearMagneticScalar B₀ B₁ (x 1) * P 0 / mass) : ℝ) : ℂ) * ∑' my : ℤ,
          (if my = 0 then (0 : ℂ) else (-1 : ℂ) ^ my /
            ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) * fw (M - ![0, my]) x -
        ((B₁ * e * L 1 ^ 2 / (144 * mass) : ℝ) : ℂ) * dx_fw M x -
        ((B₁ * ℏ ^ 2 * e / (6 * mass) : ℝ) : ℂ) * ∑' my : ℤ,
          (if my = 0 then (0 : ℂ) else (-1 : ℂ) ^ my /
            ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)) ^ 2) * dx_fw (M - ![0, my]) x -
        ((B₁ * ℏ ^ 2 * e / (12 * mass) : ℝ) : ℂ) * ∑' k : Mode2,
          (if k 0 = 0 ∨ k 1 = 0 then (0 : ℂ)
           else ((-1 : ℂ) ^ (k 0) / ((k 0 : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
             ((-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)))) *
            dy_fw (M - k) x := by
  rw [discreteLinearEMRHS]

/-- Exact evaluation of `discreteLinearEMOp` to `discreteLinearEMRHS` using
`Fourier.boxFourierCoeff_coord_apply`, `Fourier.boxFourierCoeff_coord_mul_apply`, and
`Fourier.boxMoment_{zero,one,two}` for any `ℓ¹`-summable momentum slices at `x`. -/
theorem discreteLinearEMOp_eq_discreteLinearEMRHS {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ)
    {mass : ℝ} (hm : mass ≠ 0) (Ex Ey B₀ B₁ : ℝ) {L : Vec2} (hL : ∀ i, 0 < L i) (P x : Vec2)
    {fw dx_fw dy_fw : Mode2 → Vec2 → ℂ} (M : Mode2)
    (hfw : Summable fun K : Mode2 ↦ fw K x)
    (hdx : Summable fun K : Mode2 ↦ dx_fw K x)
    (hdy : Summable fun K : Mode2 ↦ dy_fw K x) :
    discreteLinearEMOp ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw M =
      discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw M := by
  have hsum_fw : Summable fun k : Mode2 ↦ fw (M - k) x := summable_shifted_mode2 hfw
  have hsum_dx : Summable fun k : Mode2 ↦ dx_fw (M - k) x := summable_shifted_mode2 hdx
  have hsum_dy : Summable fun k : Mode2 ↦ dy_fw (M - k) x := summable_shifted_mode2 hdy
  have hnorm_fw : Summable fun k : Mode2 ↦ ‖fw (M - k) x‖ := summable_norm_iff.mpr hsum_fw
  have hnorm_dx : Summable fun k : Mode2 ↦ ‖dx_fw (M - k) x‖ := summable_norm_iff.mpr hsum_dx
  have hnorm_dy : Summable fun k : Mode2 ↦ ‖dy_fw (M - k) x‖ := summable_norm_iff.mpr hsum_dy
  let By := linearMagneticScalar B₀ B₁ (x 1)
  let cx : ℂ := -((e : ℂ) / (Complex.I * (ℏ : ℂ))) * (((Ex * x 0 + By * P 1 / mass) : ℝ) : ℂ)
  let cy : ℂ := -((e : ℂ) / (Complex.I * (ℏ : ℂ))) * (((Ey * x 1 - By * P 0 / mass) : ℝ) : ℂ)
  let cm : ℂ := ((B₁ * e / (12 * mass) : ℝ) : ℂ)
  have hsplit (s : Vec2) :
      (∑' k : Mode2, Complex.exp (-Complex.I * ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (((-((e : ℂ) / (Complex.I * (ℏ : ℂ))) *
            (((Ex * x 0 + linearMagneticScalar B₀ B₁ (x 1) * P 1 / mass) : ℝ) : ℂ) * (s 0 : ℂ) -
          ((e : ℂ) / (Complex.I * (ℏ : ℂ))) *
            (((Ey * x 1 - linearMagneticScalar B₀ B₁ (x 1) * P 0 / mass) : ℝ) : ℂ) *
              (s 1 : ℂ)) * fw (M - k) x) -
          ((B₁ * e / (12 * mass) : ℝ) : ℂ) *
            ((s 1 : ℂ) ^ 2 * dx_fw (M - k) x - (s 1 : ℂ) * (s 0 : ℂ) * dy_fw (M - k) x))) =
        cx * (∑' k : Mode2, Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          (s 0 : ℂ) * fw (M - k) x) +
        cy * (∑' k : Mode2, Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          (s 1 : ℂ) * fw (M - k) x) +
        (-cm) * (∑' k : Mode2, Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          (s 1 : ℂ) ^ 2 * dx_fw (M - k) x) +
        cm * (∑' k : Mode2, Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          ((s 0 : ℂ) * (s 1 : ℂ)) * dy_fw (M - k) x) := by
    have hnorm_exp (k : Mode2) :
        ‖Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ))‖ = 1 := by
      rw [show (-Complex.I *
            ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
              (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) =
          ((-(((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
              (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hs0 : Summable fun k : Mode2 ↦ Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (s 0 : ℂ) * fw (M - k) x := by
      refine Summable.of_norm_bounded (hnorm_fw.mul_left ‖(s 0 : ℂ)‖) fun k ↦ ?_
      rw [norm_mul, norm_mul, hnorm_exp k, one_mul]
    have hs1 : Summable fun k : Mode2 ↦ Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (s 1 : ℂ) * fw (M - k) x := by
      refine Summable.of_norm_bounded (hnorm_fw.mul_left ‖(s 1 : ℂ)‖) fun k ↦ ?_
      rw [norm_mul, norm_mul, hnorm_exp k, one_mul]
    have hs2 : Summable fun k : Mode2 ↦ Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (s 1 : ℂ) ^ 2 * dx_fw (M - k) x := by
      refine Summable.of_norm_bounded (hnorm_dx.mul_left ‖(s 1 : ℂ) ^ 2‖) fun k ↦ ?_
      rw [norm_mul, norm_mul, hnorm_exp k, one_mul]
    have hs3 : Summable fun k : Mode2 ↦ Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        ((s 0 : ℂ) * (s 1 : ℂ)) * dy_fw (M - k) x := by
      refine Summable.of_norm_bounded (hnorm_dy.mul_left ‖(s 0 : ℂ) * (s 1 : ℂ)‖) fun k ↦ ?_
      rw [norm_mul, norm_mul, hnorm_exp k, one_mul]
    have hrew : ∀ k : Mode2,
        Complex.exp (-Complex.I * ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          (((-((e : ℂ) / (Complex.I * (ℏ : ℂ))) *
              (((Ex * x 0 + linearMagneticScalar B₀ B₁ (x 1) * P 1 / mass) : ℝ) : ℂ) * (s 0 : ℂ) -
            ((e : ℂ) / (Complex.I * (ℏ : ℂ))) *
              (((Ey * x 1 - linearMagneticScalar B₀ B₁ (x 1) * P 0 / mass) : ℝ) : ℂ) *
                (s 1 : ℂ)) * fw (M - k) x) -
            ((B₁ * e / (12 * mass) : ℝ) : ℂ) *
              ((s 1 : ℂ) ^ 2 * dx_fw (M - k) x - (s 1 : ℂ) * (s 0 : ℂ) * dy_fw (M - k) x)) =
        cx * (Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          (s 0 : ℂ) * fw (M - k) x) +
        cy * (Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          (s 1 : ℂ) * fw (M - k) x) +
        (-cm) * (Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          (s 1 : ℂ) ^ 2 * dx_fw (M - k) x) +
        cm * (Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          ((s 0 : ℂ) * (s 1 : ℂ)) * dy_fw (M - k) x) := fun k ↦ by
      dsimp only [cx, cy, cm, By]; ring
    simp_rw [hrew]
    rw [Summable.tsum_add (((hs0.mul_left _).add (hs1.mul_left _)).add (hs2.mul_left _))
        (hs3.mul_left _),
      Summable.tsum_add ((hs0.mul_left _).add (hs1.mul_left _)) (hs2.mul_left _),
      Summable.tsum_add (hs0.mul_left _) (hs1.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hint0 := integrableOn_centeredBox2D_tsum_mul_of_summable ℏ (L := L)
    (g := fun s : Vec2 ↦ (s 0 : ℂ)) (continuous_ofReal.comp (continuous_apply 0)) hsum_fw cx
  have hint1 := integrableOn_centeredBox2D_tsum_mul_of_summable ℏ (L := L)
    (g := fun s : Vec2 ↦ (s 1 : ℂ)) (continuous_ofReal.comp (continuous_apply 1)) hsum_fw cy
  have hint2 := integrableOn_centeredBox2D_tsum_mul_of_summable ℏ (L := L)
    (g := fun s : Vec2 ↦ (s 1 : ℂ) ^ 2) ((continuous_ofReal.comp (continuous_apply 1)).pow 2)
    hsum_dx (-cm)
  have hint3 := integrableOn_centeredBox2D_tsum_mul_of_summable ℏ (L := L)
    (g := fun s : Vec2 ↦ (s 0 : ℂ) * (s 1 : ℂ))
    ((continuous_ofReal.comp (continuous_apply 0)).mul
      (continuous_ofReal.comp (continuous_apply 1))) hsum_dy cm
  rw [discreteLinearEMOp_def,
    setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ hsplit s,
    MeasureTheory.integral_add ((hint0.fun_add hint1).fun_add hint2) hint3,
    MeasureTheory.integral_add (hint0.fun_add hint1) hint2,
    MeasureTheory.integral_add hint0 hint1,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hI0 := boxIntegral2D_tsum_coord0_eq_tsum_of_summable hℏ hL hsum_fw
  have hI1 := boxIntegral2D_tsum_coord1_eq_tsum_of_summable hℏ hL hsum_fw
  have hI2 : ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      (∫ s in Fourier.centeredBox L, ∑' k : Mode2, Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (s 1 : ℂ) ^ 2 * dx_fw (M - k) x) =
      ((L 1 : ℂ) ^ 2 / 12) * dx_fw M x + (2 * (ℏ : ℂ) ^ 2) * ∑' my : ℤ, (if my = 0 then (0 : ℂ)
        else (-1 : ℂ) ^ my / ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)) ^ 2) *
          dx_fw (M - ![0, my]) x := by
    rw [boxIntegral2D_tsum_eq_tsum_boxFourierCoeff hℏ (g := fun s : Vec2 ↦ (s 1 : ℂ) ^ 2)
      ((continuous_ofReal.comp (continuous_apply 1)).pow 2) hsum_dx]
    simp_rw [boxFourierCoeff2D_coord1_sq hℏ hL]
    let f₀ : Mode2 → ℂ := fun k ↦ if k = 0 then ((L 1 : ℂ) ^ 2 / 12) * dx_fw M x else 0
    let f₁ : Mode2 → ℂ := fun k ↦
      if k 0 = 0 then (2 * (ℏ : ℂ) ^ 2) * ((if k 1 = 0 then (0 : ℂ) else
        (-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)) ^ 2) *
        dx_fw (M - ![0, k 1]) x) else 0
    have hsplit_term : ∀ k : Mode2,
        (if k 0 = 0 then (if k 1 = 0 then (L 1 : ℂ) ^ 2 / 12 else
          2 * (ℏ : ℂ) ^ 2 * (-1 : ℂ) ^ (k 1) /
            ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)) ^ 2) else 0) * dx_fw (M - k) x =
          f₀ k + f₁ k := fun k ↦ by
      dsimp only [f₀, f₁]
      by_cases hk0 : k 0 = 0
      · by_cases hk1 : k 1 = 0
        · have hkeq : k = 0 := by ext i; fin_cases i <;> [exact hk0; exact hk1]
          simp [hkeq, sub_zero]
        · have hkne : k ≠ 0 := fun h ↦ hk1 (by simp [h])
          have hkeq : k = ![0, k 1] := by ext i; fin_cases i <;> [exact hk0; rfl]
          simp only [hk0, hk1, hkne, ↓reduceIte, zero_add]; rw [← hkeq]; ring
      · have hkne : k ≠ 0 := fun h ↦ hk0 (by simp [h]); simp [hk0, hkne]
    have hf₀_sum : Summable f₀ :=
      (hasSum_ite_eq (0 : Mode2) (((L 1 : ℂ) ^ 2 / 12) * dx_fw M x)).summable
    have hf₁_sum : Summable f₁ := by
      let C₁ : ℝ := 2 * ‖(ℏ : ℂ)‖ ^ 2 / ‖(discreteMomentumStep2D ℏ L 1 : ℂ)‖ ^ 2
      refine Summable.of_norm_bounded (hnorm_dx.mul_left C₁) fun k ↦ ?_
      dsimp only [f₁]
      by_cases hk0 : k 0 = 0
      · by_cases hk1 : k 1 = 0
        · simp only [hk0, hk1, ↓reduceIte, zero_mul, mul_zero, norm_zero]
          positivity
        · have hk1_ge : (1 : ℝ) ≤ ‖(k 1 : ℂ)‖ := by
            rw [Complex.norm_intCast]
            exact_mod_cast Int.one_le_abs hk1
          have hpow_ge : (1 : ℝ) ≤ ‖(k 1 : ℂ)‖ ^ 2 := by nlinarith
          have hkeq : ![0, k 1] = k := by ext i; fin_cases i <;> [exact hk0.symm; rfl]
          simp only [hk0, hk1, ↓reduceIte]
          rw [hkeq, norm_mul, norm_mul, norm_mul, norm_div, norm_zpow, norm_neg, norm_one, one_zpow]
          simp only [Complex.norm_ofNat, norm_pow, norm_mul, mul_pow]
          have hΔP_pos : 0 < ‖(discreteMomentumStep2D ℏ L 1 : ℂ)‖ ^ 2 := by
            have hΔP_ne : (discreteMomentumStep2D ℏ L 1 : ℂ) ≠ 0 := by
              rw [discreteMomentumStep2D_def]
              exact Complex.ofReal_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
                Real.pi_ne_zero) hℏ) (hL 1).ne')
            positivity
          calc 2 * ‖(ℏ : ℂ)‖ ^ 2 *
                (1 / (‖(k 1 : ℂ)‖ ^ 2 * ‖(discreteMomentumStep2D ℏ L 1 : ℂ)‖ ^ 2) *
                  ‖dx_fw (M - k) x‖)
              ≤ 2 * ‖(ℏ : ℂ)‖ ^ 2 *
                  (1 / (1 * ‖(discreteMomentumStep2D ℏ L 1 : ℂ)‖ ^ 2) * ‖dx_fw (M - k) x‖) := by
                gcongr
            _ = C₁ * ‖dx_fw (M - k) x‖ := by simp only [C₁, one_mul]; ring
      · simp only [hk0, ↓reduceIte, norm_zero]
        positivity
    simp_rw [hsplit_term]
    rw [Summable.tsum_add hf₀_sum hf₁_sum]
    have h0 : ∑' k : Mode2, f₀ k = ((L 1 : ℂ) ^ 2 / 12) * dx_fw M x := tsum_ite_eq 0 _
    have h1 : ∑' k : Mode2, f₁ k = (2 * (ℏ : ℂ) ^ 2) * ∑' my : ℤ,
        (if my = 0 then (0 : ℂ) else (-1 : ℂ) ^ my /
          ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)) ^ 2) * dx_fw (M - ![0, my]) x := by
      dsimp only [f₁]
      rw [tsum_mode2_axis1_eq_tsum (F := fun my ↦ (2 * (ℏ : ℂ) ^ 2) *
        ((if my = 0 then (0 : ℂ) else (-1 : ℂ) ^ my /
          ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)) ^ 2) * dx_fw (M - ![0, my]) x)),
        tsum_mul_left]
    rw [h0, h1]
  have hI3 : ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      (∫ s in Fourier.centeredBox L, ∑' k : Mode2, Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        ((s 0 : ℂ) * (s 1 : ℂ)) * dy_fw (M - k) x) =
      -((ℏ : ℂ) ^ 2) * ∑' k : Mode2, (if k 0 = 0 ∨ k 1 = 0 then (0 : ℂ)
        else ((-1 : ℂ) ^ (k 0) / ((k 0 : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
          ((-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)))) *
          dy_fw (M - k) x := by
    rw [boxIntegral2D_tsum_eq_tsum_boxFourierCoeff hℏ
      (g := fun s : Vec2 ↦ (s 0 : ℂ) * (s 1 : ℂ))
      ((continuous_ofReal.comp (continuous_apply 0)).mul
        (continuous_ofReal.comp (continuous_apply 1))) hsum_dy]
    simp_rw [boxFourierCoeff2D_coord0_mul_coord1 hℏ hL]
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    split_ifs <;> ring
  rw [mul_add, mul_add, mul_add,
    mul_left_comm ((L 0 * L 1 : ℝ) : ℂ)⁻¹ cx, mul_left_comm ((L 0 * L 1 : ℝ) : ℂ)⁻¹ cy,
    mul_left_comm ((L 0 * L 1 : ℝ) : ℂ)⁻¹ (-cm), mul_left_comm ((L 0 * L 1 : ℝ) : ℂ)⁻¹ cm,
    hI0, hI1, hI2, hI3, discreteLinearEMRHS_def]
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  have hmC : (mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
  have hcx : cx * (Complex.I * (ℏ : ℂ)) = -((e * (Ex * x 0 + By * P 1 / mass) : ℝ) : ℂ) := by
    dsimp only [cx]; push_cast; field_simp [hℏC, Complex.I_ne_zero]
  have hcy : cy * (Complex.I * (ℏ : ℂ)) = -((e * (Ey * x 1 - By * P 0 / mass) : ℝ) : ℂ) := by
    dsimp only [cy]; push_cast; field_simp [hℏC, Complex.I_ne_zero]
  have hcm0 : (-cm) * ((L 1 : ℂ) ^ 2 / 12) = -((B₁ * e * L 1 ^ 2 / (144 * mass) : ℝ) : ℂ) := by
    dsimp only [cm]; push_cast; field_simp [hmC]; ring
  have hcm1 : (-cm) * (2 * (ℏ : ℂ) ^ 2) = -((B₁ * ℏ ^ 2 * e / (6 * mass) : ℝ) : ℂ) := by
    dsimp only [cm]; push_cast; field_simp [hmC]; ring
  have hcm2 : cm * (-((ℏ : ℂ) ^ 2)) = -((B₁ * ℏ ^ 2 * e / (12 * mass) : ℝ) : ℂ) := by
    dsimp only [cm]; push_cast; field_simp [hmC]
  rw [mul_add, ← mul_assoc cx, ← mul_assoc cy, ← mul_assoc (-cm), ← mul_assoc (-cm),
    ← mul_assoc cm, hcx, hcy, hcm0, hcm1, hcm2]
  dsimp only [By]; ring

/-- Printed Eq. (23) right-hand side (`main.tex` lines 725–766), reproducing:
1) the swapped `∂_x`/`∂_y` on all three `B₁` terms,
2) the duplicated `1 / 6` `m_y ≠ 0` term (`2 / 12` inside `(1 - δ_{m, 0})` plus `1 / 6` outside),
3) the missing `δ_{m_x, 0}` restriction on both `m_y ≠ 0` terms, and
4) Lean-totalized `0 / 0 = 0` at `m_x = 0` / `m_y = 0`. -/
def printedEqDiscreteRHS (ℏ e mass Ex Ey B₀ B₁ : ℝ) (L P x : Vec2)
    (fw dx_fw dy_fw : Mode2 → Vec2 → ℂ) (M : Mode2) : ℂ :=
  let ΔP0 := discreteMomentumStep2D ℏ L 0;
  let ΔP1 := discreteMomentumStep2D ℏ L 1;
  let By := linearMagneticScalar B₀ B₁ (x 1);
  ∑' k : Mode2,
    (-((e * (Ex * x 0 + By * P 1 / mass) : ℝ) : ℂ) *
        (if k 1 = 0 then (-1 : ℂ) ^ (k 0) / ((k 0 : ℂ) * (ΔP0 : ℂ)) else 0) * fw (M - k) x -
      ((e * (Ey * x 1 - By * P 0 / mass) : ℝ) : ℂ) *
        (if k 0 = 0 then (-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (ΔP1 : ℂ)) else 0) * fw (M - k) x -
      (if k = 0 then (0 : ℂ) else 1) * ((B₁ * ℏ ^ 2 * e / (12 * mass) : ℝ) : ℂ) *
        (((-1 : ℂ) ^ (k 0) / ((k 0 : ℂ) * (ΔP0 : ℂ))) *
            ((-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (ΔP1 : ℂ))) * dx_fw (M - k) x +
          (2 * (-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (ΔP1 : ℂ)) ^ 2) * dy_fw (M - k) x) -
      (if k 1 = 0 then (0 : ℂ) else 1) * ((B₁ * ℏ ^ 2 * e / (6 * mass) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (ΔP1 : ℂ)) ^ 2) * dy_fw (M - k) x -
      (if k = 0 then (1 : ℂ) else 0) * ((B₁ * e * L 1 ^ 2 / (144 * mass) : ℝ) : ℂ) *
        dy_fw (M - k) x)

/-- Defining formula for `printedEqDiscreteRHS`. -/
theorem printedEqDiscreteRHS_def (ℏ e mass Ex Ey B₀ B₁ : ℝ) (L P x : Vec2)
    (fw dx_fw dy_fw : Mode2 → Vec2 → ℂ) (M : Mode2) :
    printedEqDiscreteRHS ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw M =
      ∑' k : Mode2,
        (-((e * (Ex * x 0 + linearMagneticScalar B₀ B₁ (x 1) * P 1 / mass) : ℝ) : ℂ) *
            (if k 1 = 0 then (-1 : ℂ) ^ (k 0) /
              ((k 0 : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ)) else 0) * fw (M - k) x -
          ((e * (Ey * x 1 - linearMagneticScalar B₀ B₁ (x 1) * P 0 / mass) : ℝ) : ℂ) *
            (if k 0 = 0 then (-1 : ℂ) ^ (k 1) /
              ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)) else 0) * fw (M - k) x -
          (if k = 0 then (0 : ℂ) else 1) * ((B₁ * ℏ ^ 2 * e / (12 * mass) : ℝ) : ℂ) *
            (((-1 : ℂ) ^ (k 0) / ((k 0 : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
                ((-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) *
                dx_fw (M - k) x +
              (2 * (-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)) ^ 2) *
                dy_fw (M - k) x) -
          (if k 1 = 0 then (0 : ℂ) else 1) * ((B₁ * ℏ ^ 2 * e / (6 * mass) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)) ^ 2) *
            dy_fw (M - k) x -
          (if k = 0 then (1 : ℂ) else 0) * ((B₁ * e * L 1 ^ 2 / (144 * mass) : ℝ) : ℂ) *
            dy_fw (M - k) x) := by
  rw [printedEqDiscreteRHS]

/-- Printed Appendix C right-hand side (`main.tex` lines 1179–1236), reproducing
the swapped `∂_x`/`∂_y` on all three `B₁` terms, the duplicated `2 / 12` `m_y ≠ 0` term summed over
`m_x, m_y ≠ 0`, and the `1 / 6` and `L_y² / 144` terms acting on `∂_y f_w`. -/
def printedAppendixCRHS (ℏ e mass Ex Ey B₀ B₁ : ℝ) (L P x : Vec2)
    (fw dx_fw dy_fw : Mode2 → Vec2 → ℂ) (M : Mode2) : ℂ :=
  let ΔP0 := discreteMomentumStep2D ℏ L 0;
  let ΔP1 := discreteMomentumStep2D ℏ L 1;
  let By := linearMagneticScalar B₀ B₁ (x 1);
  -((e * (Ex * x 0 + By * P 1 / mass) : ℝ) : ℂ) * ∑' mx : ℤ,
      (if mx = 0 then (0 : ℂ) else (-1 : ℂ) ^ mx / ((mx : ℂ) * (ΔP0 : ℂ))) *
        fw (M - ![mx, 0]) x -
    ((e * (Ey * x 1 - By * P 0 / mass) : ℝ) : ℂ) * ∑' my : ℤ,
      (if my = 0 then (0 : ℂ) else (-1 : ℂ) ^ my / ((my : ℂ) * (ΔP1 : ℂ))) *
        fw (M - ![0, my]) x -
    ((B₁ * ℏ ^ 2 * e / (12 * mass) : ℝ) : ℂ) * ∑' k : Mode2,
      (if k 0 = 0 ∨ k 1 = 0 then (0 : ℂ) else
        (((-1 : ℂ) ^ (k 0) / ((k 0 : ℂ) * (ΔP0 : ℂ))) *
            ((-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (ΔP1 : ℂ))) * dx_fw (M - k) x +
          (2 * (-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (ΔP1 : ℂ)) ^ 2) * dy_fw (M - k) x)) -
    ((B₁ * ℏ ^ 2 * e / (6 * mass) : ℝ) : ℂ) * ∑' my : ℤ,
      (if my = 0 then (0 : ℂ) else (-1 : ℂ) ^ my / ((my : ℂ) * (ΔP1 : ℂ)) ^ 2) *
        dy_fw (M - ![0, my]) x -
    ((B₁ * e * L 1 ^ 2 / (144 * mass) : ℝ) : ℂ) * dy_fw M x

/-- Defining formula for `printedAppendixCRHS`. -/
theorem printedAppendixCRHS_def (ℏ e mass Ex Ey B₀ B₁ : ℝ) (L P x : Vec2)
    (fw dx_fw dy_fw : Mode2 → Vec2 → ℂ) (M : Mode2) :
    printedAppendixCRHS ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw M =
      -((e * (Ex * x 0 + linearMagneticScalar B₀ B₁ (x 1) * P 1 / mass) : ℝ) : ℂ) * ∑' mx : ℤ,
          (if mx = 0 then (0 : ℂ) else (-1 : ℂ) ^ mx /
            ((mx : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) * fw (M - ![mx, 0]) x -
        ((e * (Ey * x 1 - linearMagneticScalar B₀ B₁ (x 1) * P 0 / mass) : ℝ) : ℂ) * ∑' my : ℤ,
          (if my = 0 then (0 : ℂ) else (-1 : ℂ) ^ my /
            ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) * fw (M - ![0, my]) x -
        ((B₁ * ℏ ^ 2 * e / (12 * mass) : ℝ) : ℂ) * ∑' k : Mode2,
          (if k 0 = 0 ∨ k 1 = 0 then (0 : ℂ) else
            (((-1 : ℂ) ^ (k 0) / ((k 0 : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
                ((-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) *
                dx_fw (M - k) x +
              (2 * (-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)) ^ 2) *
                dy_fw (M - k) x)) -
        ((B₁ * ℏ ^ 2 * e / (6 * mass) : ℝ) : ℂ) * ∑' my : ℤ,
          (if my = 0 then (0 : ℂ) else (-1 : ℂ) ^ my /
            ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)) ^ 2) * dy_fw (M - ![0, my]) x -
        ((B₁ * e * L 1 ^ 2 / (144 * mass) : ℝ) : ℂ) * dy_fw M x := by
  rw [printedAppendixCRHS]

private lemma finite_singleton_mode_support (f : Mode2 → ℂ) (hf : ∀ K ≠ 0, f K = 0) :
    (Function.support f).Finite :=
  (Set.finite_singleton 0).subset fun K hK ↦ by_contra fun hne ↦ hK (hf K hne)

private lemma bump2D_eq_one_near {x : Vec2} (hx0 : |x 0| ≤ 1 / 2) (hx1 : |x 1| ≤ 1 / 2) :
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    (fun z : Vec2 ↦ b (z 0) * b (z 1)) =ᶠ[𝓝 x] 1 := by
  intro b
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2))
    fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hb (i : Fin 2) (hi : |x i| ≤ 1 / 2) : b (z i) = 1 := by
    refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    have hzi : |z i - x i| < 1 / 2 := (norm_le_pi_norm (z - x) i).trans_lt hz
    have htri : |z i| ≤ |z i - x i| + |x i| := by
      simpa [sub_zero] using abs_sub_le (z i) (x i) 0
    change |z i| ≤ 1; linarith
  simp [hb 0 hx0, hb 1 hx1]

private lemma tsum_axis0_delta (g : ℤ → ℂ) {f : Mode2 → ℂ} {v : ℂ}
    (hf : ∀ K, f K = if K = 0 then v else 0) (M : Mode2) :
    (∑' mx : ℤ, g mx * f (M - ![mx, 0])) = if M 1 = 0 then g (M 0) * v else 0 := by
  by_cases hM1 : M 1 = 0
  · simp only [hM1, ↓reduceIte]
    have hterm (mx : ℤ) : g mx * f (M - ![mx, 0]) = if mx = M 0 then g (M 0) * v else 0 := by
      rw [hf]
      by_cases hmx : mx = M 0
      · subst hmx
        have h0 : M - ![M 0, 0] = 0 := by ext i; fin_cases i <;> simp [hM1]
        simp [h0]
      · have hne : M - ![mx, 0] ≠ 0 := fun h ↦ hmx (sub_eq_zero.1 (congrFun h 0)).symm
        simp only [hmx, hne, ↓reduceIte, mul_zero]
    simp_rw [hterm, tsum_ite_eq]
  · simp only [hM1, ↓reduceIte]
    have hzero (mx : ℤ) : g mx * f (M - ![mx, 0]) = 0 := by
      rw [hf]
      have hne : M - ![mx, 0] ≠ 0 := fun h ↦ hM1 (by simpa using congrFun h 1)
      simp only [hne, ↓reduceIte, mul_zero]
    simp_rw [hzero, tsum_zero]

private lemma tsum_axis1_delta (g : ℤ → ℂ) {f : Mode2 → ℂ} {v : ℂ}
    (hf : ∀ K, f K = if K = 0 then v else 0) (M : Mode2) :
    (∑' my : ℤ, g my * f (M - ![0, my])) = if M 0 = 0 then g (M 1) * v else 0 := by
  by_cases hM0 : M 0 = 0
  · simp only [hM0, ↓reduceIte]
    have hterm (my : ℤ) : g my * f (M - ![0, my]) = if my = M 1 then g (M 1) * v else 0 := by
      rw [hf]
      by_cases hmy : my = M 1
      · subst hmy
        have h0 : M - ![0, M 1] = 0 := by ext i; fin_cases i <;> simp [hM0]
        simp [h0]
      · have hne : M - ![0, my] ≠ 0 := fun h ↦ hmy (sub_eq_zero.1 (congrFun h 1)).symm
        simp only [hmy, hne, ↓reduceIte, mul_zero]
    simp_rw [hterm, tsum_ite_eq]
  · simp only [hM0, ↓reduceIte]
    have hzero (my : ℤ) : g my * f (M - ![0, my]) = 0 := by
      rw [hf]
      have hne : M - ![0, my] ≠ 0 := fun h ↦ hM0 (by simpa using congrFun h 0)
      simp only [hne, ↓reduceIte, mul_zero]
    simp_rw [hzero, tsum_zero]

private lemma tsum_mode2_delta (g : Mode2 → ℂ) {f : Mode2 → ℂ} {v : ℂ}
    (hf : ∀ K, f K = if K = 0 then v else 0) (M : Mode2) :
    (∑' k : Mode2, g k * f (M - k)) = g M * v := by
  have hterm (k : Mode2) : g k * f (M - k) = if k = M then g M * v else 0 := by
    rw [hf]
    by_cases hk : k = M
    · subst hk; simp [sub_self]
    · have hne : M - k ≠ 0 := fun h ↦ hk (sub_eq_zero.1 h).symm
      simp only [hk, hne, ↓reduceIte, mul_zero]
  simp_rw [hterm, tsum_ite_eq]

private lemma erratum2_repaired_eval {L : Vec2} (hL : ∀ i, 0 < L i)
    {e mass B₁ : ℝ} (he : e ≠ 0) (hm : mass ≠ 0) (hB₁ : B₁ ≠ 0) (ℏ Ex Ey B₀ : ℝ) (P : Vec2)
    {b : ContDiffBump (0 : ℝ)}
    (hb_near : (fun y : Vec2 ↦ b (y 0) * b (y 1)) =ᶠ[𝓝 (0 : Vec2)] 1) :
    let fw : Mode2 → Vec2 → ℂ := fun K y ↦
      if K = 0 then ((y 0 * b (y 0) * b (y 1) : ℝ) : ℂ) else 0
    let dx_fw : Mode2 → Vec2 → ℂ := fun K y ↦ fderiv ℝ (fun z ↦ fw K z) y (Pi.single 0 1)
    let dy_fw : Mode2 → Vec2 → ℂ := fun K y ↦ fderiv ℝ (fun z ↦ fw K z) y (Pi.single 1 1)
    (∀ K, fw K 0 = 0) ∧ (∀ K, dx_fw K 0 = if K = 0 then 1 else 0) ∧ (∀ K, dy_fw K 0 = 0) ∧
      discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P 0 fw dx_fw dy_fw 0 ≠ 0 := by
  intro fw dx_fw dy_fw
  have hnear : (fun y : Vec2 ↦ ((y 0 * b (y 0) * b (y 1) : ℝ) : ℂ)) =ᶠ[𝓝 (0 : Vec2)]
      fun y : Vec2 ↦ (y 0 : ℂ) := by
    filter_upwards [hb_near] with y hy
    have hy' : b (y 0) * b (y 1) = 1 := hy
    rw [mul_assoc, hy', mul_one]
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  have hfd : HasFDerivAt (fun y : Vec2 ↦ (y 0 : ℂ)) (Complex.ofRealCLM.comp p0) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp 0 p0.hasFDerivAt
  have hfw_at (K : Mode2) : fw K 0 = 0 := by dsimp [fw]; split_ifs <;> simp
  have hdx_at (K : Mode2) : dx_fw K 0 = if K = 0 then 1 else 0 := by
    dsimp [dx_fw, fw]; split_ifs with hK
    · rw [hnear.fderiv_eq, hfd.fderiv]; simp [p0]
    · simp
  have hdy_at (K : Mode2) : dy_fw K 0 = 0 := by
    dsimp [dy_fw, fw]; split_ifs with hK
    · rw [hnear.fderiv_eq, hfd.fderiv]; simp [p0]
    · simp
  have hrep : discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P 0 fw dx_fw dy_fw 0 =
      -((B₁ * e * L 1 ^ 2 / (144 * mass) : ℝ) : ℂ) := by
    rw [discreteLinearEMRHS_def, tsum_axis1_delta _ hdx_at 0]
    simp [hfw_at, hdy_at, hdx_at]
  refine ⟨hfw_at, hdx_at, hdy_at, ?_⟩
  rw [hrep, neg_ne_zero, Complex.ofReal_ne_zero]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hB₁ he) (pow_ne_zero 2 (hL 1).ne'))
    (mul_ne_zero (by norm_num) hm)

/-- Erratum 2 counterexample for Eq. (23) (lines 742–762 of `main.tex`): for any
nonzero `ℏ, L, e, mass, B₁` and any `Ex, Ey, B₀, P`, there exists a smooth compactly supported (in
`x`) and finitely supported (in `M`) phase-space profile `fw` with genuine partial derivatives
`dx_fw, dy_fw` separating `discreteLinearEMRHS` from `printedEqDiscreteRHS`. -/
theorem erratum2_eqdiscrete_counterexample {ℏ : ℝ} (_hℏ : 0 < ℏ) {L : Vec2} (hL : ∀ i, 0 < L i)
    {e mass B₁ : ℝ} (he : e ≠ 0) (hm : mass ≠ 0) (hB₁ : B₁ ≠ 0) (Ex Ey B₀ : ℝ) (P : Vec2) :
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    let fw : Mode2 → Vec2 → ℂ := fun K y ↦
      if K = 0 then ((y 0 * b (y 0) * b (y 1) : ℝ) : ℂ) else 0
    let dx_fw : Mode2 → Vec2 → ℂ := fun K y ↦ fderiv ℝ (fun z ↦ fw K z) y (Pi.single 0 1)
    let dy_fw : Mode2 → Vec2 → ℂ := fun K y ↦ fderiv ℝ (fun z ↦ fw K z) y (Pi.single 1 1)
    discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P 0 fw dx_fw dy_fw 0 ≠
      printedEqDiscreteRHS ℏ e mass Ex Ey B₀ B₁ L P 0 fw dx_fw dy_fw 0 := by
  intro b fw dx_fw dy_fw
  obtain ⟨hfw', hdx', hdy', hrep⟩ := erratum2_repaired_eval hL he hm hB₁ ℏ Ex Ey B₀ P
    (bump2D_eq_one_near (x := (0 : Vec2)) (by norm_num) (by norm_num))
  have hfw_at : ∀ K, fw K 0 = 0 := hfw'
  have hdx_at : ∀ K, dx_fw K 0 = if K = 0 then 1 else 0 := hdx'
  have hdy_at : ∀ K, dy_fw K 0 = 0 := hdy'
  have hprinted : printedEqDiscreteRHS ℏ e mass Ex Ey B₀ B₁ L P 0 fw dx_fw dy_fw 0 = 0 := by
    rw [printedEqDiscreteRHS_def, tsum_congr (g := fun _ : Mode2 ↦ (0 : ℂ)) fun k ↦ ?_, tsum_zero]
    rw [zero_sub, hfw_at, hdy_at, hdx_at]
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hkneg : -k ≠ 0 := neg_ne_zero.2 hk0
      simp [hk0, hkneg]
  rw [hprinted]; exact hrep

/-- Erratum 2 counterexample for Appendix C (`main.tex` lines 1179–1236): on the
same smooth compactly supported profile `fw`, `discreteLinearEMRHS` differs strictly from
`printedAppendixCRHS`. -/
theorem erratum2_appendixC_counterexample {ℏ : ℝ} (_hℏ : 0 < ℏ) {L : Vec2} (hL : ∀ i, 0 < L i)
    {e mass B₁ : ℝ} (he : e ≠ 0) (hm : mass ≠ 0) (hB₁ : B₁ ≠ 0) (Ex Ey B₀ : ℝ) (P : Vec2) :
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    let fw : Mode2 → Vec2 → ℂ := fun K y ↦
      if K = 0 then ((y 0 * b (y 0) * b (y 1) : ℝ) : ℂ) else 0
    let dx_fw : Mode2 → Vec2 → ℂ := fun K y ↦ fderiv ℝ (fun z ↦ fw K z) y (Pi.single 0 1)
    let dy_fw : Mode2 → Vec2 → ℂ := fun K y ↦ fderiv ℝ (fun z ↦ fw K z) y (Pi.single 1 1)
    discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P 0 fw dx_fw dy_fw 0 ≠
      printedAppendixCRHS ℏ e mass Ex Ey B₀ B₁ L P 0 fw dx_fw dy_fw 0 := by
  intro b fw dx_fw dy_fw
  obtain ⟨hfw', hdx', hdy', hrep⟩ := erratum2_repaired_eval hL he hm hB₁ ℏ Ex Ey B₀ P
    (bump2D_eq_one_near (x := (0 : Vec2)) (by norm_num) (by norm_num))
  have hfw_at : ∀ K, fw K 0 = 0 := hfw'
  have hdx_at : ∀ K, dx_fw K 0 = if K = 0 then 1 else 0 := hdx'
  have hdy_at : ∀ K, dy_fw K 0 = 0 := hdy'
  have hprinted : printedAppendixCRHS ℏ e mass Ex Ey B₀ B₁ L P 0 fw dx_fw dy_fw 0 = 0 := by
    rw [printedAppendixCRHS_def]
    simp only [zero_sub, hfw_at, hdy_at, mul_zero, tsum_zero, sub_zero]
    rw [tsum_congr (g := fun _ : Mode2 ↦ (0 : ℂ)) fun k ↦ ?_, tsum_zero, mul_zero, neg_zero]
    rw [hdx_at]
    by_cases hk : k 0 = 0 ∨ k 1 = 0
    · simp [hk]
    · have hk0 : k 0 ≠ 0 := fun h ↦ hk (Or.inl h)
      have hkne : -k ≠ 0 := fun h ↦ hk0 (by simpa using congrFun h 0)
      simp [hk, hkne]
  rw [hprinted]; exact hrep

private lemma witness_profile_eval {y₁ : ℝ} (hy₁ : |y₁| ≤ 1 / 2) :
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    let fw : Mode2 → Vec2 → ℂ := fun K y ↦
      if K = 0 then (((1 + y 0 + 2 * y 1) * b (y 0) * b (y 1) : ℝ) : ℂ) else 0
    let dx_fw : Mode2 → Vec2 → ℂ := fun K y ↦ fderiv ℝ (fun z ↦ fw K z) y (Pi.single 0 1)
    let dy_fw : Mode2 → Vec2 → ℂ := fun K y ↦ fderiv ℝ (fun z ↦ fw K z) y (Pi.single 1 1)
    let x : Vec2 := ![0, y₁];
    (∀ K, fw K x = if K = 0 then ((1 + 2 * y₁ : ℝ) : ℂ) else 0) ∧
      (∀ K, dx_fw K x = if K = 0 then 1 else 0) ∧
      (∀ K, dy_fw K x = if K = 0 then 2 else 0) := by
  intro b fw dx_fw dy_fw x
  have hnear : (fun z : Vec2 ↦ (((1 + z 0 + 2 * z 1) * b (z 0) * b (z 1) : ℝ) : ℂ)) =ᶠ[𝓝 x]
      fun z : Vec2 ↦ ((1 + z 0 + 2 * z 1 : ℝ) : ℂ) := by
    filter_upwards [bump2D_eq_one_near (x := x) (by simp [x]) hy₁] with z hz
    have hz' : b (z 0) * b (z 1) = 1 := hz
    rw [mul_assoc, hz', mul_one]
  have hx_val : (((1 + x 0 + 2 * x 1) * b (x 0) * b (x 1) : ℝ) : ℂ) = ((1 + 2 * y₁ : ℝ) : ℂ) := by
    have hb0 : b (x 0) = 1 := b.one_of_mem_closedBall (by simp [x, b.rIn_pos.le])
    have hb1 : b (x 1) = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      change |y₁| ≤ 1; exact hy₁.trans (by norm_num))
    rw [hb0, hb1, show x 0 = 0 from rfl, show x 1 = y₁ from rfl]; push_cast; ring
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hfd_lin : HasFDerivAt (fun z : Vec2 ↦ ((1 + z 0 + 2 * z 1 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (p0 + (2 : ℝ) • p1)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (((p0.hasFDerivAt.const_add (1 : ℝ)).fun_add
        (p1.hasFDerivAt.const_smul (2 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp [p0, p1, smul_eq_mul]; rfl))
  refine ⟨fun K ↦ by dsimp [fw]; split_ifs <;> [exact hx_val; rfl],
    fun K ↦ by
      dsimp [dx_fw, fw]; split_ifs
      · rw [hnear.fderiv_eq, hfd_lin.fderiv]; simp [p0, p1]
      · simp,
    fun K ↦ by
      dsimp [dy_fw, fw]; split_ifs
      · rw [hnear.fderiv_eq, hfd_lin.fderiv]; simp [p0, p1]
      · simp⟩

/-- Intended-domain non-vacuity witness for the finite-coherence linear EM equation: on a smooth
compactly supported 2D phase-space profile `fw` built from `ContDiffBump`, `discreteLinearEMOp`
equals `discreteLinearEMRHS` everywhere and produces genuinely nonzero Lorentz-force (`M = ![1, 0]`)
and quantum-magnetic (`M = ![0, 0]`, `M = ![1, 1]`) contributions. -/
theorem exists_nontrivial_discreteLinearEM_witness {ℏ : ℝ} (hℏ : 0 < ℏ) {L : Vec2}
    (hL : ∀ i, 0 < L i) {e mass B₁ : ℝ} (he : e ≠ 0) (hm : mass ≠ 0) (hB₁ : B₁ ≠ 0)
    (Ex Ey B₀ : ℝ) :
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    let fw : Mode2 → Vec2 → ℂ := fun K y ↦
      if K = 0 then (((1 + y 0 + 2 * y 1) * b (y 0) * b (y 1) : ℝ) : ℂ) else 0
    let dx_fw : Mode2 → Vec2 → ℂ := fun K y ↦ fderiv ℝ (fun z ↦ fw K z) y (Pi.single 0 1)
    let dy_fw : Mode2 → Vec2 → ℂ := fun K y ↦ fderiv ℝ (fun z ↦ fw K z) y (Pi.single 1 1)
    ∃ P x : Vec2,
      (∀ M : Mode2,
        discreteLinearEMOp ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw M =
          discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw M) ∧
      discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw ![1, 0] ≠ 0 ∧
      discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw ![0, 0] ≠ 0 ∧
      discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw ![1, 1] ≠ 0 := by
  intro b fw dx_fw dy_fw
  let y₁ : ℝ := if B₀ = 0 then 1 / 4 else 0
  let P : Vec2 := ![0, 1]
  let x : Vec2 := ![0, y₁]
  have hy₁_abs : |y₁| ≤ 1 / 2 := by dsimp [y₁]; split_ifs <;> norm_num
  obtain ⟨hfw', hdx', hdy'⟩ := witness_profile_eval hy₁_abs
  have hfw_at : ∀ K, fw K x = if K = 0 then ((1 + 2 * y₁ : ℝ) : ℂ) else 0 := hfw'
  have hdx_at : ∀ K, dx_fw K x = if K = 0 then 1 else 0 := hdx'
  have hdy_at : ∀ K, dy_fw K x = if K = 0 then 2 else 0 := hdy'
  have hsupp_fw : (Function.support fun K : Mode2 ↦ fw K x).Finite :=
    finite_singleton_mode_support _ fun K hK ↦ by simp [fw, hK]
  have hsupp_dx : (Function.support fun K : Mode2 ↦ dx_fw K x).Finite :=
    finite_singleton_mode_support _ fun K hK ↦ by simp [dx_fw, fw, hK]
  have hsupp_dy : (Function.support fun K : Mode2 ↦ dy_fw K x).Finite :=
    finite_singleton_mode_support _ fun K hK ↦ by simp [dy_fw, fw, hK]
  have hΔP (i : Fin 2) : (discreteMomentumStep2D ℏ L i : ℂ) ≠ 0 := by
    rw [discreteMomentumStep2D_def]
    exact Complex.ofReal_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      Real.pi_ne_zero) hℏ.ne') (hL i).ne')
  have hBy_ne : linearMagneticScalar B₀ B₁ y₁ ≠ 0 := by
    rw [linearMagneticScalar_def]; dsimp [y₁]
    split_ifs with hB₀
    · subst hB₀; simpa using mul_ne_zero hB₁ (by norm_num : (1 / 4 : ℝ) ≠ 0)
    · simpa using hB₀
  have h1y_ne : (1 + 2 * y₁ : ℝ) ≠ 0 := by dsimp [y₁]; split_ifs <;> norm_num
  have hsum_fw : Summable fun K : Mode2 ↦ fw K x :=
    summable_of_ne_finset_zero (s := hsupp_fw.toFinset) fun K hK ↦ by
      by_contra hne; exact hK (hsupp_fw.mem_toFinset.mpr hne)
  have hsum_dx : Summable fun K : Mode2 ↦ dx_fw K x :=
    summable_of_ne_finset_zero (s := hsupp_dx.toFinset) fun K hK ↦ by
      by_contra hne; exact hK (hsupp_dx.mem_toFinset.mpr hne)
  have hsum_dy : Summable fun K : Mode2 ↦ dy_fw K x :=
    summable_of_ne_finset_zero (s := hsupp_dy.toFinset) fun K hK ↦ by
      by_contra hne; exact hK (hsupp_dy.mem_toFinset.mpr hne)
  refine ⟨P, x, fun M ↦ discreteLinearEMOp_eq_discreteLinearEMRHS hℏ.ne' e hm Ex Ey B₀ B₁ hL
    P x M hsum_fw hsum_dx hsum_dy, ?_, ?_, ?_⟩
  · have hM10 : discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw ![1, 0] =
        -((e * (linearMagneticScalar B₀ B₁ y₁ / mass) : ℝ) : ℂ) *
          (-(1 : ℂ) / (discreteMomentumStep2D ℏ L 0 : ℂ)) * ((1 + 2 * y₁ : ℝ) : ℂ) := by
      rw [discreteLinearEMRHS_def, tsum_axis0_delta _ hfw_at, tsum_axis1_delta _ hfw_at,
        tsum_axis1_delta _ hdx_at, tsum_mode2_delta _ hdy_at, hdx_at]
      simp [P, x]; ring
    rw [hM10]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2
      (mul_ne_zero he (div_ne_zero hBy_ne hm))))
      (div_ne_zero (neg_ne_zero.2 one_ne_zero) (hΔP 0))) (Complex.ofReal_ne_zero.2 h1y_ne)
  · have hM00 : discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw ![0, 0] =
        -((B₁ * e * L 1 ^ 2 / (144 * mass) : ℝ) : ℂ) := by
      rw [discreteLinearEMRHS_def, tsum_axis0_delta _ hfw_at, tsum_axis1_delta _ hfw_at,
        tsum_axis1_delta _ hdx_at, tsum_mode2_delta _ hdy_at, hdx_at]
      simp [P, x]
    rw [hM00, neg_ne_zero, Complex.ofReal_ne_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hB₁ he) (pow_ne_zero 2 (hL 1).ne'))
      (mul_ne_zero (by norm_num) hm)
  · have hM11 : discreteLinearEMRHS ℏ e mass Ex Ey B₀ B₁ L P x fw dx_fw dy_fw ![1, 1] =
        -((B₁ * ℏ ^ 2 * e / (12 * mass) : ℝ) : ℂ) * (2 * ((-(1 : ℂ) /
          (discreteMomentumStep2D ℏ L 0 : ℂ)) *
          (-(1 : ℂ) / (discreteMomentumStep2D ℏ L 1 : ℂ)))) := by
      rw [discreteLinearEMRHS_def, tsum_axis0_delta _ hfw_at, tsum_axis1_delta _ hfw_at,
        tsum_axis1_delta _ hdx_at, tsum_mode2_delta _ hdy_at, hdx_at]
      simp only [Fin.isValue, Matrix.cons_val_zero, mul_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one, zero_add, one_ne_zero, ↓reduceIte, zero_div, sub_zero,
        sub_self, Matrix.cons_eq_zero_iff, Matrix.zero_empty, and_true, and_self, or_self,
        zpow_ofNat, pow_one, Int.cast_one, one_mul, zero_sub, x, P]
      ring
    rw [hM11]
    exact mul_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (div_ne_zero (mul_ne_zero
      (mul_ne_zero hB₁ (pow_ne_zero 2 hℏ.ne')) he) (mul_ne_zero (by norm_num) hm))))
      (mul_ne_zero two_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.2 one_ne_zero) (hΔP 0))
        (div_ne_zero (neg_ne_zero.2 one_ne_zero) (hΔP 1))))

end DiscreteLinearEMAndErratum2

end Papers.arxiv_2208_09208
