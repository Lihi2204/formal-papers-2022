module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, Rune Mittet,
   "Controlled-source electromagnetic modelling using high order finite-difference time-domain
   method on a nonuniform grid", arXiv:2212.00356, https://arxiv.org/abs/2212.00356, DOI:
   https://doi.org/10.1190/geo2022-0134.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2212_00356.LeapfrogStability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Positivity

/-!
# 3D Double-Curl Identity, Nonuniform CFL Stability, and Refinement Cost (`arXiv:2212.00356`)

Formalizes the 3D plane-wave curl symbol matrix, the discrete double-curl vector identity,
staggered 1D finite-difference operators and their plane-wave symbols, directional maximum
derivative bounds `D_x^{\max}`, the generic Courant-Friedrichs-Lewy (CFL) stability theorem
for uniform and nonuniform staggered grids, classical second-order Yee CFL specialization, and
the 16x space-time refinement cost scaling.

## Main declarations

* `Papers.arxiv_2212_00356.curlSymbolMatrix`: `3 × 3` skew-symmetric matrix representing the
  plane-wave curl symbol.
* `Papers.arxiv_2212_00356.curlSymbolMatrix_mul_mulVec`: Discrete 3D double-curl vector identity.
* `Papers.arxiv_2212_00356.staggeredDiffOp` and
  `Papers.arxiv_2212_00356.staggeredPlaneWaveSymbol`: Staggered nonuniform 1D finite-difference
  operator and its plane-wave symbol.
* `Papers.arxiv_2212_00356.dirDerivMax`: Maximum directional derivative bound for staggered
  operators.
* `Papers.arxiv_2212_00356.fdtd_nonuniform_cfl_stability`: Nonuniform-grid CFL stability theorem
  for skew-adjoint directional symbols on discretely divergence-free magnetic modes.
* `Papers.arxiv_2212_00356.yee_order2_cfl_iff`: Equivalence of the general CFL bound with the
  classical second-order Yee CFL condition.
* `Papers.arxiv_2212_00356.refinement_cost_factor_sixteen`: Factor-of-16 computational cost
  increase under simultaneous halving of all three spatial grid spacings.

## Source correspondence

* Discrete 3D double-curl identity, plane-wave derivative symbols, `D_x^{\max}`, and nonuniform
  CFL stability condition: Section 2.1, `\label{eq:gandalf}` (lines 332–335), `\label{eq:simplyalf}`
  (lines 343–346), and Section 2.2, equations (19)–(22) of `HFD_CSEM_NUgrid.tex`
  (`arXiv:2212.00356`, lines 635–677).
* Space-time refinement cost scaling: Section 4 (*Discussion*), lines 968–974.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_00356

open Matrix
open scoped BigOperators

section CurlAndStaggeredOperators

/-- The `3 × 3` skew-symmetric matrix representing the plane-wave curl symbol `d × ·` for a
directional derivative symbol vector `d : Fin 3 → ℂ`. -/
def curlSymbolMatrix (d : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, -d 2, d 1], ![d 2, 0, -d 0], ![-d 1, d 0, 0]]

theorem curlSymbolMatrix_def (d : Fin 3 → ℂ) :
    curlSymbolMatrix d =
      Matrix.of ![![0, -d 2, d 1], ![d 2, 0, -d 0], ![-d 1, d 0, 0]] :=
  rfl

@[simp, grind =]
theorem curlSymbolMatrix_mulVec_apply_zero (d v : Fin 3 → ℂ) :
    (curlSymbolMatrix d *ᵥ v) 0 = -d 2 * v 1 + d 1 * v 2 := by
  simp [curlSymbolMatrix, mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem curlSymbolMatrix_mulVec_apply_one (d v : Fin 3 → ℂ) :
    (curlSymbolMatrix d *ᵥ v) 1 = d 2 * v 0 - d 0 * v 2 := by
  simp [curlSymbolMatrix, mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

@[simp, grind =]
theorem curlSymbolMatrix_mulVec_apply_two (d v : Fin 3 → ℂ) :
    (curlSymbolMatrix d *ᵥ v) 2 = -d 1 * v 0 + d 0 * v 1 := by
  simp [curlSymbolMatrix, mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact discrete 3D double-curl identity `d^+ × (d^- × v) = (d^+ · v) d^- - (d^+ · d^-) v`. -/
theorem curlSymbolMatrix_mul_mulVec (dFwd dBwd v : Fin 3 → ℂ) :
    (curlSymbolMatrix dFwd * curlSymbolMatrix dBwd) *ᵥ v =
      (∑ j : Fin 3, dFwd j * v j) • dBwd - (∑ j : Fin 3, dFwd j * dBwd j) • v := by
  rw [← mulVec_mulVec]
  funext i
  fin_cases i <;>
    simp [Fin.sum_univ_three] <;>
    ring

/-- On a forward discretely divergence-free vector (`∑ j, dFwd j * v j = 0`), the discrete
double-curl operator acts as scalar multiplication by `-(∑ j, dFwd j * dBwd j)`. -/
theorem curlSymbolMatrix_mul_mulVec_of_divFree {dFwd dBwd v : Fin 3 → ℂ}
    (hdiv : ∑ j : Fin 3, dFwd j * v j = 0) :
    (curlSymbolMatrix dFwd * curlSymbolMatrix dBwd) *ᵥ v =
      (-(∑ j : Fin 3, dFwd j * dBwd j)) • v := by
  rw [curlSymbolMatrix_mul_mulVec, hdiv, zero_smul, zero_sub, neg_smul]

/-- Staggered 1D finite-difference operator evaluating a complex field `u` at arbitrary (possibly
nonuniform) nodes `nodes` with real weights `α`. -/
def staggeredDiffOp {m : ℕ} (α nodes : Fin m → ℝ) (u : ℝ → ℂ) : ℂ :=
  ∑ l : Fin m, (α l : ℂ) * u (nodes l)

theorem staggeredDiffOp_def {m : ℕ} (α nodes : Fin m → ℝ) (u : ℝ → ℂ) :
    staggeredDiffOp α nodes u = ∑ l : Fin m, (α l : ℂ) * u (nodes l) :=
  rfl

/-- Plane-wave symbol of a staggered 1D finite-difference operator with weights `α` and relative
node offsets `offsets` at wavenumber `k`. -/
noncomputable def staggeredPlaneWaveSymbol {m : ℕ} (α offsets : Fin m → ℝ) (k : ℝ) : ℂ :=
  ∑ l : Fin m, (α l : ℂ) * Complex.exp (Complex.I * k * offsets l)

theorem staggeredPlaneWaveSymbol_def {m : ℕ} (α offsets : Fin m → ℝ) (k : ℝ) :
    staggeredPlaneWaveSymbol α offsets k =
      ∑ l : Fin m, (α l : ℂ) * Complex.exp (Complex.I * k * offsets l) :=
  rfl

/-- Applying `staggeredDiffOp` at shifted nodes `x₀ + offsets l` to the plane wave `exp(i k x)`
factors out `staggeredPlaneWaveSymbol α offsets k`. -/
theorem staggeredDiffOp_planeWave {m : ℕ} (α offsets : Fin m → ℝ) (x₀ k : ℝ) :
    staggeredDiffOp α (fun l ↦ x₀ + offsets l) (fun x ↦ Complex.exp (Complex.I * k * x)) =
      staggeredPlaneWaveSymbol α offsets k * Complex.exp (Complex.I * k * x₀) := by
  rw [staggeredDiffOp_def, staggeredPlaneWaveSymbol_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hexp :
      Complex.I * (k : ℂ) * ((x₀ + offsets l : ℝ) : ℂ) =
        Complex.I * (k : ℂ) * (offsets l : ℂ) + Complex.I * (k : ℂ) * (x₀ : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, ← mul_assoc]

/-- Triangle-inequality upper bound on the modulus of a staggered plane-wave derivative symbol. -/
theorem norm_staggeredPlaneWaveSymbol_le {m : ℕ} (α offsets : Fin m → ℝ) (k : ℝ) :
    ‖staggeredPlaneWaveSymbol α offsets k‖ ≤ ∑ l : Fin m, |α l| := by
  rw [staggeredPlaneWaveSymbol_def]
  calc
    ‖∑ l : Fin m, (α l : ℂ) * Complex.exp (Complex.I * k * offsets l)‖
      ≤ ∑ l : Fin m, ‖(α l : ℂ) * Complex.exp (Complex.I * k * offsets l)‖ :=
        norm_sum_le _ _
    _ = ∑ l : Fin m, |α l| := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have harg :
            Complex.I * (k : ℂ) * (offsets l : ℂ) = ((k * offsets l : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]

/-- Maximum directional first-derivative bound `max (∑ |αFwd l|) (∑ |αBwd l|)` for a pair of
forward and backward staggered finite-difference stencils. -/
def dirDerivMax {m : ℕ} (αFwd αBwd : Fin m → ℝ) : ℝ :=
  max (∑ l : Fin m, |αFwd l|) (∑ l : Fin m, |αBwd l|)

theorem dirDerivMax_def {m : ℕ} (αFwd αBwd : Fin m → ℝ) :
    dirDerivMax αFwd αBwd = max (∑ l : Fin m, |αFwd l|) (∑ l : Fin m, |αBwd l|) :=
  rfl

/-- The modulus of the forward staggered plane-wave symbol is bounded by `dirDerivMax`. -/
theorem norm_staggeredPlaneWaveSymbol_le_dirDerivMax_left {m : ℕ}
    (αFwd αBwd offsets : Fin m → ℝ) (k : ℝ) :
    ‖staggeredPlaneWaveSymbol αFwd offsets k‖ ≤ dirDerivMax αFwd αBwd :=
  (norm_staggeredPlaneWaveSymbol_le αFwd offsets k).trans (le_max_left _ _)

/-- The modulus of the backward staggered plane-wave symbol is bounded by `dirDerivMax`. -/
theorem norm_staggeredPlaneWaveSymbol_le_dirDerivMax_right {m : ℕ}
    (αFwd αBwd offsets : Fin m → ℝ) (k : ℝ) :
    ‖staggeredPlaneWaveSymbol αBwd offsets k‖ ≤ dirDerivMax αFwd αBwd :=
  (norm_staggeredPlaneWaveSymbol_le αBwd offsets k).trans (le_max_right _ _)

/-- An antisymmetric staggered stencil (`α (rev l) = -α l`, `offsets (rev l) = -offsets l`) has a
purely imaginary plane-wave symbol (`re = 0`). -/
theorem staggeredPlaneWaveSymbol_symm_re_eq_zero {m : ℕ} {α offsets : Fin m → ℝ}
    (hα : ∀ l, α (Fin.rev l) = -α l) (hoff : ∀ l, offsets (Fin.rev l) = -offsets l) (k : ℝ) :
    (staggeredPlaneWaveSymbol α offsets k).re = 0 := by
  have hre :
      (staggeredPlaneWaveSymbol α offsets k).re =
        ∑ l : Fin m, α l * Real.cos (k * offsets l) := by
    rw [staggeredPlaneWaveSymbol_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have harg :
        Complex.I * (k : ℂ) * (offsets l : ℂ) = ((k * offsets l : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring
  have hneg :
      (∑ l : Fin m, α l * Real.cos (k * offsets l)) =
        -(∑ l : Fin m, α l * Real.cos (k * offsets l)) := by
    calc
      ∑ l : Fin m, α l * Real.cos (k * offsets l)
        = ∑ l : Fin m, α (Fin.rev l) * Real.cos (k * offsets (Fin.rev l)) := by
            symm
            exact Equiv.sum_comp Fin.revPerm (fun l ↦ α l * Real.cos (k * offsets l))
      _ = ∑ l : Fin m, -(α l * Real.cos (k * offsets l)) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hα l, hoff l, mul_neg, Real.cos_neg, neg_mul]
      _ = -(∑ l : Fin m, α l * Real.cos (k * offsets l)) := by
            rw [Finset.sum_neg_distrib]
  linarith

/-- Any antisymmetric staggered stencil yields a skew-self-adjoint plane-wave symbol
`d = -star d`. -/
theorem staggeredPlaneWaveSymbol_symm_eq_neg_star {m : ℕ} {α offsets : Fin m → ℝ}
    (hα : ∀ l, α (Fin.rev l) = -α l) (hoff : ∀ l, offsets (Fin.rev l) = -offsets l) (k : ℝ) :
    staggeredPlaneWaveSymbol α offsets k = -star (staggeredPlaneWaveSymbol α offsets k) := by
  have hre := staggeredPlaneWaveSymbol_symm_re_eq_zero hα hoff k
  apply Complex.ext
  · simp [hre]
  · simp

/-- For the classical second-order staggered Yee stencil (`L = 1`, weights `[-Δx⁻¹, Δx⁻¹]` with
`0 < Δx`), the directional maximum derivative bound equals `2 / Δx`. -/
@[simp, grind =]
theorem dirDerivMax_yee_order2 {Δx : ℝ} (hΔx : 0 < Δx) :
    dirDerivMax ![-(Δx⁻¹), Δx⁻¹] ![-(Δx⁻¹), Δx⁻¹] = 2 / Δx := by
  have hinv : 0 < Δx⁻¹ := inv_pos.mpr hΔx
  rw [dirDerivMax_def, max_self, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_neg,
    abs_of_pos hinv]
  ring

end CurlAndStaggeredOperators

section CFLStability

/-- Generic nonuniform-grid CFL stability theorem: for skew-adjoint directional symbols
`dBwd j = -star (dFwd j)` bounded by `‖dFwd j‖ ≤ Dmax j`, the CFL condition
`dt * c * √(Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2) ≤ 2` (with `c = (√(μ * ε))⁻¹`) implies
`0 ≤ (dt ^ 2 / (ε * μ)) * ∑ j, ‖dFwd j‖ ^ 2 ≤ 4` and forces every amplification eigenvalue
associated to a nonzero forward discretely divergence-free magnetic mode
(`∑ j, dFwd j * vH j = 0`) to lie on the unit circle (`‖lam‖ = 1`). -/
theorem fdtd_nonuniform_cfl_stability {dt ε μ : ℝ} (hdt : 0 ≤ dt) (hε : 0 < ε) (hμ : 0 < μ)
    {dFwd dBwd : Fin 3 → ℂ} (hskew : ∀ j, dBwd j = -star (dFwd j))
    {Dmax : Fin 3 → ℝ} (hbound : ∀ j, ‖dFwd j‖ ≤ Dmax j)
    (hcfl : dt * (Real.sqrt (μ * ε))⁻¹ *
      Real.sqrt (Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2) ≤ 2) :
    (0 ≤ dt ^ 2 / (ε * μ) * (∑ j : Fin 3, ‖dFwd j‖ ^ 2) ∧
      dt ^ 2 / (ε * μ) * (∑ j : Fin 3, ‖dFwd j‖ ^ 2) ≤ 4) ∧
    ∀ {vE vH : Fin 3 → ℂ} {lam : ℂ},
      fdtdAmplificationMatrix dt ε μ (curlSymbolMatrix dFwd) (curlSymbolMatrix dBwd) *ᵥ
          Sum.elim vE vH = lam • Sum.elim vE vH →
        (∑ j : Fin 3, dFwd j * vH j = 0) → vH ≠ 0 → ‖lam‖ = 1 := by
  have hμε : 0 < μ * ε := mul_pos hμ hε
  have hεμ : 0 < ε * μ := mul_pos hε hμ
  have hS_nonneg : 0 ≤ ∑ j : Fin 3, ‖dFwd j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hα_nonneg : 0 ≤ dt ^ 2 / (ε * μ) * (∑ j : Fin 3, ‖dFwd j‖ ^ 2) := by positivity
  have hsum_le :
      ∑ j : Fin 3, ‖dFwd j‖ ^ 2 ≤ Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2 := by
    rw [Fin.sum_univ_three]
    have h0 : ‖dFwd 0‖ ^ 2 ≤ Dmax 0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbound 0) 2
    have h1 : ‖dFwd 1‖ ^ 2 ≤ Dmax 1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbound 1) 2
    have h2 : ‖dFwd 2‖ ^ 2 ≤ Dmax 2 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbound 2) 2
    linarith
  have hD_nonneg : 0 ≤ Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2 := by positivity
  have hcfl_sq :
      (dt * (Real.sqrt (μ * ε))⁻¹ *
        Real.sqrt (Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2)) ^ 2 ≤ 4 := by
    have hnonneg :
        0 ≤ dt * (Real.sqrt (μ * ε))⁻¹ *
          Real.sqrt (Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2) := by positivity
    nlinarith
  have hD_bound :
      dt ^ 2 / (ε * μ) * (Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2) ≤ 4 := by
    have hrewrite :
        (dt * (Real.sqrt (μ * ε))⁻¹ *
          Real.sqrt (Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2)) ^ 2 =
          dt ^ 2 / (ε * μ) * (Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2) := by
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hμε.le, Real.sq_sqrt hD_nonneg]
      field_simp
    linarith
  have hα_le : dt ^ 2 / (ε * μ) * (∑ j : Fin 3, ‖dFwd j‖ ^ 2) ≤ 4 := by
    have hcoeff_nonneg : 0 ≤ dt ^ 2 / (ε * μ) := by positivity
    calc
      dt ^ 2 / (ε * μ) * (∑ j : Fin 3, ‖dFwd j‖ ^ 2)
        ≤ dt ^ 2 / (ε * μ) * (Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le hcoeff_nonneg
      _ ≤ 4 := hD_bound
  refine ⟨⟨hα_nonneg, hα_le⟩, ?_⟩
  intro vE vH lam heig hdiv hvH
  have hκ_eq :
      -(∑ j : Fin 3, dFwd j * dBwd j) = ((∑ j : Fin 3, ‖dFwd j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_neg_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hskew j, mul_neg, neg_neg, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hdouble :
      (curlSymbolMatrix dFwd * curlSymbolMatrix dBwd) *ᵥ vH =
        ((∑ j : Fin 3, ‖dFwd j‖ ^ 2 : ℝ) : ℂ) • vH := by
    rw [curlSymbolMatrix_mul_mulVec_of_divFree hdiv, hκ_eq]
  have hquad := fdtdAmplificationMatrix_eigen_quadratic heig hdouble hvH
  have hquad' :
      lam ^ 2 - (2 - ((dt ^ 2 / (ε * μ) * (∑ j : Fin 3, ‖dFwd j‖ ^ 2) : ℝ) : ℂ)) * lam + 1 = 0 := by
    simpa [Complex.ofReal_mul] using hquad
  exact fdtdQuadratic_roots_norm_eq_one hα_nonneg hα_le hquad'

/-- Specialization of `fdtd_nonuniform_cfl_stability` to purely imaginary (symmetric) directional
symbols `dBwd = dFwd = i * s` (`∀ j, (d j).re = 0`), where `dBwd j = -star (dFwd j)` holds
automatically and `∑ j, d j * vH j = 0` expresses the discrete divergence-free condition. -/
theorem fdtd_nonuniform_cfl_stability_imag {dt ε μ : ℝ} (hdt : 0 ≤ dt) (hε : 0 < ε) (hμ : 0 < μ)
    {d : Fin 3 → ℂ} (hre : ∀ j, (d j).re = 0)
    {Dmax : Fin 3 → ℝ} (hbound : ∀ j, ‖d j‖ ≤ Dmax j)
    (hcfl : dt * (Real.sqrt (μ * ε))⁻¹ *
      Real.sqrt (Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2) ≤ 2) :
    ∀ {vE vH : Fin 3 → ℂ} {lam : ℂ},
      fdtdAmplificationMatrix dt ε μ (curlSymbolMatrix d) (curlSymbolMatrix d) *ᵥ
          Sum.elim vE vH = lam • Sum.elim vE vH →
        (∑ j : Fin 3, d j * vH j = 0) → vH ≠ 0 → ‖lam‖ = 1 := by
  intro vE vH lam heig hdiv hvH
  have hskew : ∀ j, d j = -star (d j) := fun j ↦ Complex.ext (by simp [hre j]) (by simp)
  exact (fdtd_nonuniform_cfl_stability hdt hε hμ hskew hbound hcfl).2 heig hdiv hvH

/-- For the classical second-order Yee stencil (`Dmax = 2 / Δ`), the general nonuniform CFL bound
reduces equivalently to `dt * c * √(Δx⁻¹ ^ 2 + Δy⁻¹ ^ 2 + Δz⁻¹ ^ 2) ≤ 1`. -/
theorem yee_order2_cfl_iff (Δx Δy Δz dt c : ℝ) :
    dt * c * Real.sqrt ((2 / Δx) ^ 2 + (2 / Δy) ^ 2 + (2 / Δz) ^ 2) ≤ 2 ↔
      dt * c * Real.sqrt (Δx⁻¹ ^ 2 + Δy⁻¹ ^ 2 + Δz⁻¹ ^ 2) ≤ 1 := by
  have hfactor :
      (2 / Δx) ^ 2 + (2 / Δy) ^ 2 + (2 / Δz) ^ 2 =
        4 * (Δx⁻¹ ^ 2 + Δy⁻¹ ^ 2 + Δz⁻¹ ^ 2) := by
    have hx : 2 / Δx = 2 * Δx⁻¹ := div_eq_mul_inv 2 Δx
    have hy : 2 / Δy = 2 * Δy⁻¹ := div_eq_mul_inv 2 Δy
    have hz : 2 / Δz = 2 * Δz⁻¹ := div_eq_mul_inv 2 Δz
    rw [hx, hy, hz]
    ring
  have hsqrt :
      Real.sqrt ((2 / Δx) ^ 2 + (2 / Δy) ^ 2 + (2 / Δz) ^ 2) =
        2 * Real.sqrt (Δx⁻¹ ^ 2 + Δy⁻¹ ^ 2 + Δz⁻¹ ^ 2) := by
    rw [hfactor, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  rw [hsqrt]
  constructor <;> intro h <;> linarith

/-- Specialization of the general `dirDerivMax` CFL inequality to the second-order staggered Yee
stencil with positive grid spacings `Δx`, `Δy`, `Δz`. -/
theorem yee_order2_dirDerivMax_cfl_iff {Δx Δy Δz : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    (hΔz : 0 < Δz) (dt c : ℝ) :
    dt * c * Real.sqrt (dirDerivMax ![-(Δx⁻¹), Δx⁻¹] ![-(Δx⁻¹), Δx⁻¹] ^ 2 +
        dirDerivMax ![-(Δy⁻¹), Δy⁻¹] ![-(Δy⁻¹), Δy⁻¹] ^ 2 +
        dirDerivMax ![-(Δz⁻¹), Δz⁻¹] ![-(Δz⁻¹), Δz⁻¹] ^ 2) ≤ 2 ↔
      dt * c * Real.sqrt (Δx⁻¹ ^ 2 + Δy⁻¹ ^ 2 + Δz⁻¹ ^ 2) ≤ 1 := by
  rw [dirDerivMax_yee_order2 hΔx, dirDerivMax_yee_order2 hΔy, dirDerivMax_yee_order2 hΔz]
  exact yee_order2_cfl_iff Δx Δy Δz dt c

/-- Doubling the directional maximum derivative bounds (as occurs when halving all three spatial
grid spacings) preserves the CFL inequality precisely when the time step `dt` is halved. -/
theorem cfl_halved_grid_halved_dt (Dx Dy Dz dt c : ℝ) :
    (dt / 2) * c * Real.sqrt ((2 * Dx) ^ 2 + (2 * Dy) ^ 2 + (2 * Dz) ^ 2) ≤ 2 ↔
      dt * c * Real.sqrt (Dx ^ 2 + Dy ^ 2 + Dz ^ 2) ≤ 2 := by
  have hfactor : (2 * Dx) ^ 2 + (2 * Dy) ^ 2 + (2 * Dz) ^ 2 = 4 * (Dx ^ 2 + Dy ^ 2 + Dz ^ 2) := by
    ring
  have hsqrt :
      Real.sqrt ((2 * Dx) ^ 2 + (2 * Dy) ^ 2 + (2 * Dz) ^ 2) =
        2 * Real.sqrt (Dx ^ 2 + Dy ^ 2 + Dz ^ 2) := by
    rw [hfactor, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  rw [hsqrt]
  have heq :
      (dt / 2) * c * (2 * Real.sqrt (Dx ^ 2 + Dy ^ 2 + Dz ^ 2)) =
        dt * c * Real.sqrt (Dx ^ 2 + Dy ^ 2 + Dz ^ 2) := by
    ring
  rw [heq]

/-- Simultaneously halving the grid spacings in all three spatial dimensions multiplies the 3D node
count by `8` and doubles the number of CFL time steps `T / (dt / 2)`, multiplying total space-time
computational cost by `16`. -/
theorem refinement_cost_factor_sixteen (Nx Ny Nz T dt : ℝ) :
    ((2 * Nx) * (2 * Ny) * (2 * Nz)) * (T / (dt / 2)) =
      16 * ((Nx * Ny * Nz) * (T / dt)) := by
  rw [div_div_eq_mul_div]
  ring

end CFLStability

section Witnesses

/-- Intended-domain non-vacuity witness on a 3D Yee grid (`Δx = Δy = 150`, `Δz = 50`, `ε = μ = 1`,
`dt = 20`) and a nonzero divergence-free plane wave `d = (i/150, 0, i/50)`, `vH = (0, 1, 0)`:
the CFL condition is satisfied, an explicit eigenpair `(lam, (vE, vH))` of the block amplification
matrix exists, and every amplification eigenvalue for this mode has unit modulus. -/
theorem witness_yee_3d_cfl_stable :
    let d : Fin 3 → ℂ := ![Complex.I / 150, 0, Complex.I / 50]
    let Dmax : Fin 3 → ℝ := ![2 / 150, 2 / 150, 2 / 50]
    let vH : Fin 3 → ℂ := ![0, 1, 0]
    (∀ j, d j = -star (d j)) ∧
      (∀ j, ‖d j‖ ≤ Dmax j) ∧
      (20 : ℝ) * (Real.sqrt (1 * 1))⁻¹ *
        Real.sqrt (Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2) ≤ 2 ∧
      (∑ j : Fin 3, d j * vH j = 0) ∧
      vH ≠ 0 ∧
      (∃ (vE : Fin 3 → ℂ) (lam : ℂ),
        fdtdAmplificationMatrix 20 1 1 (curlSymbolMatrix d) (curlSymbolMatrix d) *ᵥ
            Sum.elim vE vH = lam • Sum.elim vE vH ∧ ‖lam‖ = 1) ∧
      ∀ {vE : Fin 3 → ℂ} {lam : ℂ},
        fdtdAmplificationMatrix 20 1 1 (curlSymbolMatrix d) (curlSymbolMatrix d) *ᵥ
            Sum.elim vE vH = lam • Sum.elim vE vH → ‖lam‖ = 1 := by
  intro d Dmax vH
  have hskew : ∀ j, d j = -star (d j) := by
    intro j
    fin_cases j <;> simp [d, div_eq_mul_inv]
  have hbound : ∀ j, ‖d j‖ ≤ Dmax j := by
    intro j
    fin_cases j
    · simp only [d, Dmax, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, norm_div, Complex.norm_I,
        Complex.norm_ofNat]
      norm_num
    · simp only [d, Dmax, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        norm_zero]
      norm_num
    · simp only [d, Dmax, Fin.reduceFinMk, Matrix.cons_val, norm_div, Complex.norm_I,
        Complex.norm_ofNat]
      norm_num
  have hcfl :
      (20 : ℝ) * (Real.sqrt (1 * 1))⁻¹ *
        Real.sqrt (Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2) ≤ 2 := by
    have hrad : Dmax 0 ^ 2 + Dmax 1 ^ 2 + Dmax 2 ^ 2 = (11 : ℝ) / 5625 := by
      simp only [Dmax, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    rw [mul_one, Real.sqrt_one, inv_one, mul_one, hrad]
    have hsqrt_le : Real.sqrt ((11 : ℝ) / 5625) ≤ 1 / 10 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have hdiv : ∑ j : Fin 3, d j * vH j = 0 := by
    simp [d, vH, Fin.sum_univ_three]
  have hvH : vH ≠ 0 := by
    intro h
    have h1 := congr_fun h 1
    simp [vH] at h1
  obtain ⟨_, hstab⟩ := fdtd_nonuniform_cfl_stability (by norm_num) (by norm_num) (by norm_num)
    hskew hbound hcfl
  have hexists :
      ∃ (vE : Fin 3 → ℂ) (lam : ℂ),
        fdtdAmplificationMatrix 20 1 1 (curlSymbolMatrix d) (curlSymbolMatrix d) *ᵥ
            Sum.elim vE vH = lam • Sum.elim vE vH ∧ ‖lam‖ = 1 := by
    let α : ℝ := 20 ^ 2 / (1 * 1) * (∑ j : Fin 3, ‖d j‖ ^ 2)
    have hα_val : α = (8 : ℝ) / 45 := by
      simp only [α, d, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, norm_div, Complex.norm_I, Complex.norm_ofNat, norm_zero]
      norm_num
    have hα0 : 0 ≤ α := by rw [hα_val]; norm_num
    have hα4 : α ≤ 4 := by rw [hα_val]; norm_num
    let lam : ℂ := fdtdQuadraticRootPos α
    have hroot : lam ^ 2 - (2 - (α : ℂ)) * lam + 1 = 0 := fdtdQuadraticRootPos_isRoot hα0 hα4
    have hlam_ne : lam - 1 ≠ 0 := by
      intro h0
      have hlam1 : lam = 1 := sub_eq_zero.mp h0
      rw [hlam1] at hroot
      have hαzero : (α : ℂ) = 0 := by linear_combination hroot
      have : α = 0 := Complex.ofReal_eq_zero.mp hαzero
      linarith [hα_val]
    let vE : Fin 3 → ℂ := (20 / (lam - 1)) • (curlSymbolMatrix d *ᵥ vH)
    have heig :
        fdtdAmplificationMatrix 20 1 1 (curlSymbolMatrix d) (curlSymbolMatrix d) *ᵥ
            Sum.elim vE vH = lam • Sum.elim vE vH := by
      have hdouble :
          (curlSymbolMatrix d * curlSymbolMatrix d) *ᵥ vH =
            ((∑ j : Fin 3, ‖d j‖ ^ 2 : ℝ) : ℂ) • vH := by
        rw [curlSymbolMatrix_mul_mulVec_of_divFree hdiv]
        congr 1
        rw [← Finset.sum_neg_distrib, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : -(d j * d j) = d j * star (d j) := by
          nth_rw 2 [hskew j]
          ring
        rw [hj, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [fdtdAmplificationMatrix_def, fromBlocks_mulVec]
      funext x
      rcases x with i | i
      · simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, smul_mulVec,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, vE]
        push_cast
        field_simp [hlam_ne]
        ring
      · have hαc : (α : ℂ) = (20 : ℂ) ^ 2 * ((∑ j : Fin 3, ‖d j‖ ^ 2 : ℝ) : ℂ) := by
          simp only [α]
          push_cast
          ring
        have hstep :
            (curlSymbolMatrix d *ᵥ vE) i =
              (20 / (lam - 1)) * (((∑ j : Fin 3, ‖d j‖ ^ 2 : ℝ) : ℂ) * vH i) := by
          simp only [vE, mulVec_smul, mulVec_mulVec, hdouble, Pi.smul_apply, smul_eq_mul]
        simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, sub_mulVec, one_mulVec, smul_mulVec, hdouble, Pi.sub_apply, hstep]
        push_cast
        field_simp [hlam_ne]
        have hsum_cast :
            (∑ x : Fin 3, (‖d x‖ : ℂ) ^ 2) = ((∑ j : Fin 3, ‖d j‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [hsum_cast]
        linear_combination -(vH i) * (hroot - lam * hαc)
    exact ⟨vE, lam, heig, hstab heig hdiv hvH⟩
  refine ⟨hskew, hbound, hcfl, hdiv, hvH, hexists, ?_⟩
  intro vE lam heig
  exact hstab heig hdiv hvH

/-- Sharpness witness at `α = 5`: the quadratic `z ^ 2 - (2 - 5) * z + 1 = 0` has an explicit real
root `(-3 - √5) / 2` with modulus strictly greater than `1`. -/
theorem witness_quadratic_unstable_alpha_five :
    let lam : ℂ := (((-3 - Real.sqrt 5) / 2 : ℝ) : ℂ)
    lam ^ 2 - (2 - (5 : ℂ)) * lam + 1 = 0 ∧ 1 < ‖lam‖ := by
  dsimp only
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · have hreal : ((-3 - Real.sqrt 5) / 2) ^ 2 - (2 - 5) * ((-3 - Real.sqrt 5) / 2) + 1 = 0 := by
      nlinarith
    exact_mod_cast hreal
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith

end Witnesses

end Papers.arxiv_2212_00356
