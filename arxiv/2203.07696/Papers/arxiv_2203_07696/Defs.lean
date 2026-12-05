/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Filonov, Michael Levitin, Iosif
   Polterovich, David A. Sher, "Pólya’s conjecture for Euclidean balls", arXiv:2203.07696 (v4),
   https://arxiv.org/abs/2203.07696, DOI: https://doi.org/10.1007/s00222-023-01198-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.SpecialFunctions.BesselPhaseBounds.NeumannBounds
public import PaperLib.Analysis.SpecialFunctions.FourierBessel.Orthogonality
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Asymptotics
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Domains, Weyl Constants, Bessel Conventions, and Weighted Lattice Counts (`arXiv:2203.07696v4`)

Core definitions and exact algebraic bridges for Sections 1–4 of N. Filonov, M. Levitin,
I. Polterovich, and D. A. Sher, *Pólya's conjecture for Euclidean balls* (`arXiv:2203.07696v4`):

1. **Euclidean ball domains and Weyl constants**: `unitBallOpen`, `ballOpen`, `unitDiskOpen`,
   `weylConst` (`C_d`), `weylBoundaryConst` (`C_{b, d}`), `unitBallWeylCoeff` (`w_d`),
   `unitBallWeylTerm` (`W_d(λ)`), and the planar Neumann threshold constants `Lambda0` (`2√3`) and
   `Lambda1` (`6π / (3π - 8)`), together with volume factorization and low-dimensional evaluations.
2. **One-indexed Bessel zero conventions and spherical harmonic multiplicities**:
   `paperBesselZero` (`j_{ν, k}`), `paperBesselDerivZero` (`j'_{ν, k}`, anchored with
   `j'_{0, 1} = 0` at order `0`), its exact index shift bridge to `Real.diniBesselOrderRoot`, and
   `sphericalMultiplicity` (`κ_{d, m}`) with its identification as
   `Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ m)`.
3. **Turning-point phase profiles and weighted shifted lattice counts**:
   `unitPhaseH` (`h`), `unitPhaseRegion` (`ℙ`), `latticePhase` (`G_λ`), `scaledPhaseRegion` (`ℙ_λ`),
   their exact dilation and `Real.realBesselPhase` bridges, the shifted lattice index and point sets
   `shiftedDirichletIndexSet` / `shiftedDirichletPoints` (`Q^D_d(λ)`) and
   `shiftedNeumannIndexSet2D` / `shiftedNeumannPoints2D` (`Q^N_2(λ)`), finiteness, the weighted
   lattice point counting functions `dirichletLatticeCount` (`P^D_d(λ)`) and
   `neumannLatticeCount2D` (`P^N_2(λ)`), the phase comparison functions `phaseBoundFunc` /
   `dirichletPhaseBound` / `neumannPhaseBound` (`A^ℵ_ν(λ)`), and exact floor-sum representations.

## Main declarations

* `Papers.arxiv_2203_07696.unitBallOpen`, `Papers.arxiv_2203_07696.ballOpen`,
  `Papers.arxiv_2203_07696.unitDiskOpen`.
* `Papers.arxiv_2203_07696.weylConst`, `Papers.arxiv_2203_07696.weylConst_eq`,
  `Papers.arxiv_2203_07696.weylConst_two`,
  `Papers.arxiv_2203_07696.weylBoundaryConst`, `Papers.arxiv_2203_07696.weylBoundaryConst_two`.
* `Papers.arxiv_2203_07696.unitBallWeylCoeff`, `Papers.arxiv_2203_07696.unitBallWeylTerm`,
  `Papers.arxiv_2203_07696.unitBallWeylTerm_eq_weylConst_mul_volume`,
  `Papers.arxiv_2203_07696.unitBallWeylTerm_two`,
  `Papers.arxiv_2203_07696.unitBallWeylTerm_three`,
  `Papers.arxiv_2203_07696.Lambda0`, `Papers.arxiv_2203_07696.Lambda1`.
* `Papers.arxiv_2203_07696.paperBesselZero`, `Papers.arxiv_2203_07696.paperBesselDerivZero`,
  `Papers.arxiv_2203_07696.paperBesselDerivZero_succ_eq_diniBesselOrderRoot`.
* `Papers.arxiv_2203_07696.sphericalMultiplicity`,
  `Papers.arxiv_2203_07696.sphericalMultiplicity_zero`,
  `Papers.arxiv_2203_07696.sphericalMultiplicity_one`,
  `Papers.arxiv_2203_07696.sphericalMultiplicity_two_pos`,
  `Papers.arxiv_2203_07696.sphericalMultiplicity_eq_finrank_harmonicSubmodule`,
  `Papers.arxiv_2203_07696.sphericalMultiplicity_eq_finrank_sphericalHarmonicSubmodule`.
* `Papers.arxiv_2203_07696.unitPhaseH`, `Papers.arxiv_2203_07696.unitPhaseRegion`,
  `Papers.arxiv_2203_07696.latticePhase`,
  `Papers.arxiv_2203_07696.latticePhase_eq_mul_unitPhaseH`,
  `Papers.arxiv_2203_07696.latticePhase_eq_realBesselPhase_div_pi`,
  `Papers.arxiv_2203_07696.scaledPhaseRegion`.
* `Papers.arxiv_2203_07696.shiftedDirichletIndexSet`,
  `Papers.arxiv_2203_07696.shiftedDirichletPoints`,
  `Papers.arxiv_2203_07696.shiftedNeumannIndexSet2D`,
  `Papers.arxiv_2203_07696.shiftedNeumannPoints2D`,
  `Papers.arxiv_2203_07696.finite_shiftedDirichletIndexSet`,
  `Papers.arxiv_2203_07696.finite_shiftedNeumannIndexSet2D`.
* `Papers.arxiv_2203_07696.dirichletShift`, `Papers.arxiv_2203_07696.neumannShift`,
  `Papers.arxiv_2203_07696.dirichletLatticeCount`,
  `Papers.arxiv_2203_07696.neumannLatticeCount2D`,
  `Papers.arxiv_2203_07696.dirichletLatticeCount_eq_sum_floor`,
  `Papers.arxiv_2203_07696.neumannLatticeCount2D_eq_sum_floor`,
  `Papers.arxiv_2203_07696.neumannLatticeCount2D_eq_floor_add_two_mul_sum`.
* `Papers.arxiv_2203_07696.phaseBoundFunc`, `Papers.arxiv_2203_07696.dirichletPhaseBound`,
  `Papers.arxiv_2203_07696.neumannPhaseBound`,
  `Papers.arxiv_2203_07696.phaseBoundFunc_eq_realBesselPhase_div_pi_add`,
  `Papers.arxiv_2203_07696.dirichletPhaseBound_eq`,
  `Papers.arxiv_2203_07696.neumannPhaseBound_eq`,
  `Papers.arxiv_2203_07696.dirichletLatticeCount_eq_sum_phaseBound`,
  `Papers.arxiv_2203_07696.neumannLatticeCount2D_eq_sum_phaseBound`.

## Source correspondence

Corresponds to `polya_balls_journal_arXiv_v4.tex`:
* `\label{sec:WL}`, `\label{eq:Weylaw}`, `\label{eq:twoterm}`, `\label{eq:Wd}`,
  `\label{lem:Lambda0}`, `\label{eq:Lambda1}`: `unitBallOpen`, `ballOpen`, `unitDiskOpen`,
  `weylConst`, `weylBoundaryConst`, `unitBallWeylCoeff`, `unitBallWeylTerm`, `Lambda0`, `Lambda1`.
* `\label{sec:evdisk}` (lines 420–442): `paperBesselZero`, `paperBesselDerivZero`,
  `sphericalMultiplicity`, `sphericalMultiplicity_eq_finrank_harmonicSubmodule`.
* `\label{eq:Glambda}`, `\label{eq:Phlambda}`, `\label{eq:PtD}`, `\label{eq:PtN}`,
  `\label{eq:PtDN}`, `\label{eq:saleph}`, `\label{eq:Ams}`, `\label{eq:PtA}`:
  `unitPhaseH`, `unitPhaseRegion`, `latticePhase`, `scaledPhaseRegion`,
  `shiftedDirichletIndexSet`, `shiftedDirichletPoints`, `shiftedNeumannIndexSet2D`,
  `shiftedNeumannPoints2D`, `dirichletShift`, `neumannShift`, `dirichletLatticeCount`,
  `neumannLatticeCount2D`, `phaseBoundFunc`, `dirichletPhaseBound`, `neumannPhaseBound`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_07696

open MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Nat

/-! ### 1. Domains and Weyl Constants -/

section DomainsAndWeyl

/-- The open unit ball $\mathbb{B}^d = B(0, 1)$ in $\mathbb{R}^d$. -/
def unitBallOpen (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Unfolding formula for `unitBallOpen`. -/
theorem unitBallOpen_def (d : ℕ) :
    unitBallOpen d = ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ :=
  rfl

@[simp, grind =]
theorem coe_unitBallOpen (d : ℕ) :
    (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball 0 1 :=
  rfl

@[simp, grind =]
theorem mem_unitBallOpen_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitBallOpen d ↔ ‖x‖ < 1 := by
  change x ∈ Metric.ball 0 1 ↔ ‖x‖ < 1
  simp

/-- The open Euclidean ball $B(x_0, R)$ in $\mathbb{R}^d$. -/
def ballOpen {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩

/-- Unfolding formula for `ballOpen`. -/
theorem ballOpen_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ballOpen x₀ R = ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ :=
  rfl

@[simp, grind =]
theorem coe_ballOpen {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    (ballOpen x₀ R : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball x₀ R :=
  rfl

@[simp, grind =]
theorem mem_ballOpen_iff {d : ℕ} {x₀ x : EuclideanSpace ℝ (Fin d)} {R : ℝ} :
    x ∈ ballOpen x₀ R ↔ dist x x₀ < R :=
  Iff.rfl

@[simp, grind =]
theorem ballOpen_zero_one (d : ℕ) :
    ballOpen (0 : EuclideanSpace ℝ (Fin d)) 1 = unitBallOpen d :=
  rfl

/-- The open unit disk $\mathbb{D} = \mathbb{B}^2$ in $\mathbb{R}^2$. -/
abbrev unitDiskOpen : Opens (EuclideanSpace ℝ (Fin 2)) := unitBallOpen 2

/-- Non-vacuity witness: the origin belongs to `unitDiskOpen` whereas `(1, 0)` does not. -/
theorem zero_mem_and_single_notMem_unitDiskOpen :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitDiskOpen ∧
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∉ unitDiskOpen := by
  simp

/-- The Weyl constant $C_d = ((4\pi)^{d/2} \Gamma(d/2 + 1))^{-1}$, defined as the order-$0$
semiclassical constant `TauCeti.PDE.semiclassicalConst 0 d`. -/
def weylConst (d : ℕ) : ℝ :=
  TauCeti.PDE.semiclassicalConst 0 d

/-- Unfolding formula for `weylConst`. -/
theorem weylConst_def (d : ℕ) : weylConst d = TauCeti.PDE.semiclassicalConst 0 d :=
  rfl

/-- Explicit Gamma formula $C_d = ((4\pi)^{d/2}\Gamma(d/2 + 1))^{-1}$. -/
theorem weylConst_eq (d : ℕ) :
    weylConst d = 1 / ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)) := by
  rw [weylConst_def, TauCeti.PDE.semiclassicalConst_def]
  simp [Real.Gamma_one, add_comm]

/-- Strict positivity $0 < C_d$ in every dimension $d$. -/
theorem weylConst_pos (d : ℕ) : 0 < weylConst d := by
  rw [weylConst_def]
  exact TauCeti.PDE.semiclassicalConst_pos le_rfl d

/-- Planar Weyl constant evaluation $C_2 = 1 / (4\pi)$. -/
@[simp, grind =]
theorem weylConst_two : weylConst 2 = 1 / (4 * Real.pi) := by
  rw [weylConst_def, TauCeti.PDE.semiclassicalConst_zero_two]

/-- The second-term Weyl boundary constant
$C_{b, d} = (2^{d + 1} \pi^{(d - 1)/2} \Gamma((d + 1)/2))^{-1}$. -/
def weylBoundaryConst (d : ℕ) : ℝ :=
  1 / (2 ^ (d + 1) * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2))

/-- Unfolding formula for `weylBoundaryConst`. -/
theorem weylBoundaryConst_def (d : ℕ) :
    weylBoundaryConst d =
      1 / (2 ^ (d + 1) * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) :=
  rfl

/-- Strict positivity $0 < C_{b, d}$ in every dimension $d$. -/
theorem weylBoundaryConst_pos (d : ℕ) : 0 < weylBoundaryConst d := by
  rw [weylBoundaryConst_def]
  have hpi : 0 < Real.pi ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hG : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Planar Weyl boundary constant evaluation $C_{b, 2} = 1 / (4\pi)$. -/
@[simp, grind =]
theorem weylBoundaryConst_two : weylBoundaryConst 2 = 1 / (4 * Real.pi) := by
  rw [weylBoundaryConst_def]
  have he1 : (((2 : ℕ) : ℝ) - 1) / 2 = (1 : ℝ) / 2 := by norm_num
  have he2 : (((2 : ℕ) : ℝ) + 1) / 2 = (1 : ℝ) / 2 + 1 := by norm_num
  rw [he1, he2, ← Real.sqrt_eq_rpow, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  rw [hsq]
  norm_num

/-- The unit-ball Weyl leading coefficient $w_d = (2^d (\Gamma(d/2 + 1))^2)^{-1}$. -/
def unitBallWeylCoeff (d : ℕ) : ℝ :=
  1 / (2 ^ d * (Real.Gamma ((d : ℝ) / 2 + 1)) ^ 2)

/-- Unfolding formula for `unitBallWeylCoeff`. -/
theorem unitBallWeylCoeff_def (d : ℕ) :
    unitBallWeylCoeff d = 1 / (2 ^ d * (Real.Gamma ((d : ℝ) / 2 + 1)) ^ 2) :=
  rfl

/-- Strict positivity $0 < w_d$ in every dimension $d$. -/
theorem unitBallWeylCoeff_pos (d : ℕ) : 0 < unitBallWeylCoeff d := by
  rw [unitBallWeylCoeff_def]
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Planar unit-disk Weyl coefficient $w_2 = 1 / 4$. -/
@[simp, grind =]
theorem unitBallWeylCoeff_two : unitBallWeylCoeff 2 = 1 / 4 := by
  rw [unitBallWeylCoeff_def]
  have he : ((2 : ℕ) : ℝ) / 2 + 1 = (1 : ℝ) + 1 := by norm_num
  rw [he, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  norm_num

/-- Three-dimensional unit-ball Weyl coefficient $w_3 = 2 / (9\pi)$. -/
@[simp, grind =]
theorem unitBallWeylCoeff_three : unitBallWeylCoeff 3 = 2 / (9 * Real.pi) := by
  rw [unitBallWeylCoeff_def]
  have he : ((3 : ℕ) : ℝ) / 2 + 1 = ((1 : ℝ) / 2 + 1) + 1 := by norm_num
  rw [he, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0),
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  rw [hsq]
  ring

/-- The leading Weyl term $W_d(\lambda) = w_d \lambda^d$ for the $d$-dimensional unit ball. -/
def unitBallWeylTerm (d : ℕ) (lam : ℝ) : ℝ :=
  unitBallWeylCoeff d * lam ^ d

/-- Unfolding formula for `unitBallWeylTerm`. -/
theorem unitBallWeylTerm_def (d : ℕ) (lam : ℝ) :
    unitBallWeylTerm d lam = unitBallWeylCoeff d * lam ^ d :=
  rfl

/-- Volume factorization $W_d(\lambda) = C_d |\mathbb{B}^d|_d \lambda^d$ for $d \ge 1$. -/
theorem unitBallWeylTerm_eq_weylConst_mul_volume {d : ℕ} (hd : 1 ≤ d) (lam : ℝ) :
    unitBallWeylTerm d lam =
      weylConst d *
        MeasureTheory.volume.real (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))) * lam ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [unitBallWeylTerm_def, unitBallWeylCoeff_def, weylConst_eq, coe_unitBallOpen,
    Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]
  have h4pi : (4 * Real.pi) ^ ((d : ℝ) / 2) = 2 ^ d * Real.sqrt Real.pi ^ d := by
    rw [show (4 * Real.pi : ℝ) = (2 * Real.sqrt Real.pi) ^ 2 by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring,
      Real.rpow_natCast, mul_pow]
  rw [h4pi]
  have hG : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsqrt : Real.sqrt Real.pi ^ d ≠ 0 :=
    pow_ne_zero d (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  field_simp

/-- Planar unit-disk Weyl term $W_2(\lambda) = \lambda^2 / 4$. -/
@[simp, grind =]
theorem unitBallWeylTerm_two (lam : ℝ) : unitBallWeylTerm 2 lam = lam ^ 2 / 4 := by
  rw [unitBallWeylTerm_def, unitBallWeylCoeff_two]
  ring

/-- Three-dimensional unit-ball Weyl term $W_3(\lambda) = 2\lambda^3 / (9\pi)$. -/
@[simp, grind =]
theorem unitBallWeylTerm_three (lam : ℝ) :
    unitBallWeylTerm 3 lam = 2 * lam ^ 3 / (9 * Real.pi) := by
  rw [unitBallWeylTerm_def, unitBallWeylCoeff_three]
  ring

/-- The low-frequency threshold $\Lambda_0 = 2\sqrt{3}$ for the planar Neumann Pólya bound. -/
def Lambda0 : ℝ :=
  2 * Real.sqrt 3

/-- Unfolding formula for `Lambda0`. -/
theorem Lambda0_def : Lambda0 = 2 * Real.sqrt 3 :=
  rfl

/-- Enclosure $3 < \Lambda_0 < 4$. -/
theorem three_lt_Lambda0_and_Lambda0_lt_four : 3 < Lambda0 ∧ Lambda0 < 4 := by
  rw [Lambda0_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith

/-- The high-frequency analytic threshold $\Lambda_1 = 6\pi / (3\pi - 8)$ for the planar Neumann
Pólya bound. -/
def Lambda1 : ℝ :=
  6 * Real.pi / (3 * Real.pi - 8)

/-- Unfolding formula for `Lambda1`. -/
theorem Lambda1_def : Lambda1 = 6 * Real.pi / (3 * Real.pi - 8) :=
  rfl

/-- Enclosure $\Lambda_0 < \Lambda_1 < 14$. -/
theorem Lambda0_lt_Lambda1_and_Lambda1_lt_fourteen : Lambda0 < Lambda1 ∧ Lambda1 < 14 := by
  rw [Lambda1_def]
  have hden : 0 < 3 * Real.pi - 8 := by linarith [Real.pi_gt_d2]
  have hlt14 : 6 * Real.pi / (3 * Real.pi - 8) < 14 := by
    rw [div_lt_iff₀ hden]
    linarith [Real.pi_gt_d2]
  have hgt4 : 4 < 6 * Real.pi / (3 * Real.pi - 8) := by
    rw [lt_div_iff₀ hden]
    linarith [Real.pi_lt_d2]
  exact ⟨three_lt_Lambda0_and_Lambda0_lt_four.2.trans hgt4, hlt14⟩

end DomainsAndWeyl

/-! ### 2. Bessel Zero Conventions and Spherical Harmonic Multiplicities -/

section BesselAndMultiplicity

/-- One-indexed positive zeros $j_{\nu, k}$ ($k \ge 1$) of the Bessel function $J_\nu$, anchored at
`0` for $k = 0$, matching `Real.besselJOrderZero`. -/
def paperBesselZero (nu : ℝ) (k : ℕ) : ℝ :=
  Real.besselJOrderZero nu k

/-- Unfolding formula for `paperBesselZero`. -/
theorem paperBesselZero_def (nu : ℝ) (k : ℕ) :
    paperBesselZero nu k = Real.besselJOrderZero nu k :=
  rfl

@[simp, grind =]
theorem paperBesselZero_zero (nu : ℝ) : paperBesselZero nu 0 = 0 :=
  Real.besselJOrderZero_zero nu

/-- Strict turning-point lower bound $\nu < j_{\nu, k}$ for $\nu \ge 0$ and $k \ge 1$. -/
theorem lt_paperBesselZero {nu : ℝ} (hnu : 0 ≤ nu) {k : ℕ} (hk : 1 ≤ k) :
    nu < paperBesselZero nu k := by
  rw [paperBesselZero_def]
  exact Real.lt_besselJOrderZero hnu hk

/-- Strict positivity $0 < j_{\nu, k}$ for $\nu \ge 0$ and $k \ge 1$. -/
theorem paperBesselZero_pos {nu : ℝ} (hnu : 0 ≤ nu) {k : ℕ} (hk : 1 ≤ k) :
    0 < paperBesselZero nu k :=
  hnu.trans_lt (lt_paperBesselZero hnu hk)

/-- Strict monotonicity of $k \mapsto j_{\nu, k}$ on $\mathbb{N}$ for $\nu \ge 0$. -/
theorem strictMono_paperBesselZero {nu : ℝ} (hnu : 0 ≤ nu) :
    StrictMono (paperBesselZero nu) := by
  rw [show paperBesselZero nu = Real.besselJOrderZero nu from funext (paperBesselZero_def nu)]
  exact Real.strictMono_besselJOrderZero (by linarith)

@[simp, grind =]
theorem besselJ_paperBesselZero {nu : ℝ} (hnu : 0 ≤ nu) {k : ℕ} (hk : 1 ≤ k) :
    Real.besselJ nu (paperBesselZero nu k) = 0 := by
  rw [paperBesselZero_def]
  exact Real.besselJ_besselJOrderZero (by linarith) hk

/-- One-indexed zeros $j'_{\nu, k}$ ($k \ge 1$) of $J'_\nu$: for $\nu \ne 0$ and $k \ge 1$,
$j'_{\nu, k}$ is the $k$-th positive zero `Real.besselJDerivPosZero nu (k - 1)` of $J'_\nu$,
whereas at order $\nu = 0$, $j'_{0, 1} = 0$ and $j'_{0, k}$ for $k \ge 2$ is the $(k - 1)$-st
positive zero `Real.besselJDerivPosZero 0 (k - 2)` of $J'_0$ (anchored at `0` when $k = 0$). -/
def paperBesselDerivZero (nu : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if nu = 0 then
    if k = 1 then 0 else Real.besselJDerivPosZero 0 (k - 2)
  else Real.besselJDerivPosZero nu (k - 1)

/-- Unfolding formula for `paperBesselDerivZero`. -/
theorem paperBesselDerivZero_def (nu : ℝ) (k : ℕ) :
    paperBesselDerivZero nu k =
      if k = 0 then 0
      else if nu = 0 then
        if k = 1 then 0 else Real.besselJDerivPosZero 0 (k - 2)
      else Real.besselJDerivPosZero nu (k - 1) :=
  rfl

@[simp, grind =]
theorem paperBesselDerivZero_zero (nu : ℝ) : paperBesselDerivZero nu 0 = 0 := by
  simp [paperBesselDerivZero_def]

@[simp, grind =]
theorem paperBesselDerivZero_zero_one : paperBesselDerivZero 0 1 = 0 := by
  simp [paperBesselDerivZero_def]

@[simp, grind =]
theorem paperBesselDerivZero_zero_add_two (j : ℕ) :
    paperBesselDerivZero 0 (j + 2) = Real.besselJDerivPosZero 0 j := by
  simp [paperBesselDerivZero_def]

/-- For $\nu \ne 0$ and $k \ge 1$, `paperBesselDerivZero nu k` equals
`Real.besselJDerivPosZero nu (k - 1)`. -/
theorem paperBesselDerivZero_of_ne_zero {nu : ℝ} (hnu : nu ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    paperBesselDerivZero nu k = Real.besselJDerivPosZero nu (k - 1) := by
  have hk0 : k ≠ 0 := by omega
  simp [paperBesselDerivZero_def, hk0, hnu]

/-- For $\nu > 0$ and $k \ge 1$, `paperBesselDerivZero nu k` equals
`Real.besselJDerivPosZero nu (k - 1)`. -/
theorem paperBesselDerivZero_of_pos {nu : ℝ} (hnu : 0 < nu) {k : ℕ} (hk : 1 ≤ k) :
    paperBesselDerivZero nu k = Real.besselJDerivPosZero nu (k - 1) :=
  paperBesselDerivZero_of_ne_zero hnu.ne' hk

/-- Exact index-shift bridge between the 1-indexed `paperBesselDerivZero` convention and the
0-indexed pure-Neumann Dini–Bessel root `Real.diniBesselOrderRoot`. -/
theorem paperBesselDerivZero_succ_eq_diniBesselOrderRoot (nu : ℝ) (k : ℕ) :
    paperBesselDerivZero nu (k + 1) = Real.diniBesselOrderRoot nu k := by
  by_cases hnu : nu = 0
  · subst hnu
    cases k with
    | zero => simp
    | succ j => rw [Real.diniBesselOrderRoot_zero_succ, paperBesselDerivZero_zero_add_two]
  · rw [paperBesselDerivZero_of_ne_zero hnu (Nat.le_add_left 1 k), Nat.add_sub_cancel,
      Real.diniBesselOrderRoot_of_ne_zero hnu]

/-- Turning-point lower bound $\nu \le j'_{\nu, k}$ for $\nu \ge 0$ and $k \ge 1$. -/
theorem le_paperBesselDerivZero {nu : ℝ} (hnu : 0 ≤ nu) {k : ℕ} (hk : 1 ≤ k) :
    nu ≤ paperBesselDerivZero nu k := by
  rcases hnu.eq_or_lt with rfl | hnu_pos
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 1 j, paperBesselDerivZero_succ_eq_diniBesselOrderRoot]
    exact Real.diniBesselOrderRoot_nonneg le_rfl j
  · rw [paperBesselDerivZero_of_pos hnu_pos hk]
    exact (Real.lt_besselJDerivPosZero hnu_pos.le (k - 1)).le

/-- Strict turning-point lower bound $\nu < j'_{\nu, k}$ for $\nu > 0$ and $k \ge 1$. -/
theorem lt_paperBesselDerivZero_of_pos {nu : ℝ} (hnu : 0 < nu) {k : ℕ} (hk : 1 ≤ k) :
    nu < paperBesselDerivZero nu k := by
  rw [paperBesselDerivZero_of_pos hnu hk]
  exact Real.lt_besselJDerivPosZero hnu.le (k - 1)

/-- Spherical harmonic multiplicity
$\kappa_{d, m} = \binom{m + d - 1}{d - 1} - \mathbf{1}_{m \ge 2} \binom{m + d - 3}{d - 1}$ of the
$m$-th angular shell on $\mathbb{S}^{d - 1}$. -/
def sphericalMultiplicity (d m : ℕ) : ℕ :=
  Nat.choose (m + d - 1) (d - 1) - if 2 ≤ m then Nat.choose (m + d - 3) (d - 1) else 0

/-- Unfolding formula for `sphericalMultiplicity`. -/
theorem sphericalMultiplicity_def (d m : ℕ) :
    sphericalMultiplicity d m =
      Nat.choose (m + d - 1) (d - 1) - if 2 ≤ m then Nat.choose (m + d - 3) (d - 1) else 0 :=
  rfl

/-- Degree-$0$ spherical multiplicity $\kappa_{d, 0} = 1$. -/
@[simp, grind =]
theorem sphericalMultiplicity_zero (d : ℕ) : sphericalMultiplicity d 0 = 1 := by
  simp [sphericalMultiplicity_def]

/-- Degree-$1$ spherical multiplicity $\kappa_{d, 1} = d$ for $d \ge 1$. -/
theorem sphericalMultiplicity_one {d : ℕ} (hd : 1 ≤ d) : sphericalMultiplicity d 1 = d := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  simp [sphericalMultiplicity_def]

/-- Planar spherical multiplicity $\kappa_{2, m} = 2$ for every $m \ge 1$. -/
theorem sphericalMultiplicity_two_pos {m : ℕ} (hm : 1 ≤ m) : sphericalMultiplicity 2 m = 2 := by
  rw [sphericalMultiplicity_def]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have h2 : 2 ≤ m := hm2
    simp only [h2, ↓reduceIte, show 2 - 1 = 1 by omega, Nat.choose_one_right]
    omega

/-- Strict positivity $0 < \kappa_{d, m}$ for all $d \ge 2$ and $m \in \mathbb{N}$. -/
theorem sphericalMultiplicity_pos {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    0 < sphericalMultiplicity d m := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
  rcases m with _ | _ | e
  · simp
  · rw [sphericalMultiplicity_one (by omega)]
    omega
  · rw [sphericalMultiplicity_def]
    simp only [show 2 ≤ e + 2 by omega, ↓reduceIte,
      show e + 2 + (c + 2) - 1 = (e + c + 2) + 1 by omega,
      show e + 2 + (c + 2) - 3 = e + c + 1 by omega,
      show c + 2 - 1 = c + 1 by omega]
    rw [Nat.choose_succ_succ, show e + c + 2 = (e + c + 1) + 1 by omega,
      Nat.choose_succ_succ (e + c + 1) c, Nat.succ_eq_add_one]
    have hpos : 0 < (e + c + 1 + 1).choose c := Nat.choose_pos (by omega)
    omega

/-- Exact identification of $\kappa_{d, m}$ ($d \ge 2$) with the dimension of the space of
degree-$m$ homogeneous harmonic polynomials in $d$ real variables. -/
theorem sphericalMultiplicity_eq_finrank_harmonicSubmodule {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    sphericalMultiplicity d m =
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ m) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hmc : ∀ k : ℕ, d.multichoose k = (k + d - 1).choose (d - 1) := fun k ↦ by
    rw [Nat.multichoose_eq, show d + k - 1 = k + d - 1 by omega,
      ← Nat.choose_symm (show k ≤ k + d - 1 by omega),
      show k + d - 1 - k = d - 1 by omega]
  rcases m with _ | _ | e
  · rw [sphericalMultiplicity_zero,
      MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin]
    simp
  · rw [sphericalMultiplicity_one (by omega),
      MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin,
      Nat.multichoose_one_right]
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two e, Fintype.card_fin, hmc (e + 2), hmc e,
      sphericalMultiplicity_def]
    simp [show 2 ≤ e + 2 by omega, show e + 2 + d - 3 = e + d - 1 by omega]

/-- Exact identification of $\kappa_{d, m}$ ($d \ge 2$) with the dimension of the space of
degree-$m$ spherical harmonics on $\mathbb{S}^{d - 1}$. -/
theorem sphericalMultiplicity_eq_finrank_sphericalHarmonicSubmodule {d : ℕ} (hd : 2 ≤ d)
    (m : ℕ) :
    sphericalMultiplicity d m =
      Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin d) m) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [MvPolynomial.finrank_sphericalHarmonicSubmodule,
    sphericalMultiplicity_eq_finrank_harmonicSubmodule hd m]

end BesselAndMultiplicity

/-! ### 3. Phase Functions and Weighted Shifted Lattice Point Counts -/

section PhaseAndLattice

/-- Normalized turning-point phase profile $h(x) = (\sqrt{1 - x^2} - x \arccos x) / \pi$. -/
def unitPhaseH (x : ℝ) : ℝ :=
  (Real.sqrt (1 - x ^ 2) - x * Real.arccos x) / Real.pi

/-- Unfolding formula for `unitPhaseH`. -/
theorem unitPhaseH_def (x : ℝ) :
    unitPhaseH x = (Real.sqrt (1 - x ^ 2) - x * Real.arccos x) / Real.pi :=
  rfl

@[simp, grind =]
theorem unitPhaseH_zero : unitPhaseH 0 = 1 / Real.pi := by
  simp [unitPhaseH_def]

@[simp, grind =]
theorem unitPhaseH_one : unitPhaseH 1 = 0 := by
  simp [unitPhaseH_def]

/-- Planar region $\mathbb{P} = \{(x, y) \in \mathbb{R}^2 : x \in [0, 1],\; y \in [0, h(x)]\}$
under the graph of `unitPhaseH`. -/
def unitPhaseRegion : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 (unitPhaseH p.1)}

/-- Unfolding formula for `unitPhaseRegion`. -/
theorem unitPhaseRegion_def :
    unitPhaseRegion = {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 (unitPhaseH p.1)} :=
  rfl

@[simp, grind =]
theorem mem_unitPhaseRegion_iff {p : ℝ × ℝ} :
    p ∈ unitPhaseRegion ↔ p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 (unitPhaseH p.1) :=
  Iff.rfl

/-- Non-vacuity witness: `(0, 0) ∈ unitPhaseRegion` and `(2, 0) ∉ unitPhaseRegion`. -/
theorem zero_mem_and_two_zero_notMem_unitPhaseRegion :
    ((0 : ℝ), (0 : ℝ)) ∈ unitPhaseRegion ∧ ((2 : ℝ), (0 : ℝ)) ∉ unitPhaseRegion := by
  refine ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, ?_⟩⟩, fun h ↦ by linarith [h.1.2]⟩
  rw [unitPhaseH_zero]
  positivity

/-- Scaled lattice phase function
$G_\lambda(z) = (\sqrt{\lambda^2 - z^2} - z \arccos(z / \lambda)) / \pi$ for
$0 \le z \le \lambda$ and $\lambda > 0$, extended by `0` outside $[0, \lambda]$. -/
def latticePhase (lam z : ℝ) : ℝ :=
  if 0 ≤ z ∧ z ≤ lam ∧ 0 < lam then
    (Real.sqrt (lam ^ 2 - z ^ 2) - z * Real.arccos (z / lam)) / Real.pi
  else 0

/-- Unfolding formula for `latticePhase`. -/
theorem latticePhase_def (lam z : ℝ) :
    latticePhase lam z =
      if 0 ≤ z ∧ z ≤ lam ∧ 0 < lam then
        (Real.sqrt (lam ^ 2 - z ^ 2) - z * Real.arccos (z / lam)) / Real.pi
      else 0 :=
  rfl

/-- Explicit closed form of `latticePhase lam z` on $z \in [0, \lambda]$ for $\lambda > 0$. -/
theorem latticePhase_of_mem_Icc {lam z : ℝ} (hlam : 0 < lam) (hz : z ∈ Set.Icc 0 lam) :
    latticePhase lam z =
      (Real.sqrt (lam ^ 2 - z ^ 2) - z * Real.arccos (z / lam)) / Real.pi := by
  simp [latticePhase_def, hz.1, hz.2, hlam]

/-- Vanishing of `latticePhase lam z` for negative arguments $z < 0$. -/
@[simp, grind =]
theorem latticePhase_of_lt_zero {z : ℝ} (hz : z < 0) (lam : ℝ) : latticePhase lam z = 0 := by
  rw [latticePhase_def, ite_eq_right_iff]
  exact fun h ↦ absurd h.1 hz.not_ge

/-- Vanishing of `latticePhase lam z` above $\lambda$ ($z > \lambda$). -/
@[simp, grind =]
theorem latticePhase_of_gt {lam z : ℝ} (hz : lam < z) : latticePhase lam z = 0 := by
  rw [latticePhase_def, ite_eq_right_iff]
  exact fun h ↦ absurd h.2.1 hz.not_ge

/-- Vanishing of `latticePhase lam z` for nonpositive spectral parameter $\lambda \le 0$. -/
@[simp, grind =]
theorem latticePhase_of_nonpos_left {lam : ℝ} (hlam : lam ≤ 0) (z : ℝ) :
    latticePhase lam z = 0 := by
  rw [latticePhase_def, ite_eq_right_iff]
  exact fun h ↦ absurd h.2.2 hlam.not_gt

/-- Scaling relation $G_\lambda(z) = \lambda h(z / \lambda)$ for $\lambda > 0$ and
$z \in [0, \lambda]$. -/
theorem latticePhase_eq_mul_unitPhaseH {lam z : ℝ} (hlam : 0 < lam) (hz : z ∈ Set.Icc 0 lam) :
    latticePhase lam z = lam * unitPhaseH (z / lam) := by
  rw [latticePhase_of_mem_Icc hlam hz, unitPhaseH_def]
  have hsub : 0 ≤ lam ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have h1 : 1 - (z / lam) ^ 2 = (lam ^ 2 - z ^ 2) / lam ^ 2 := by field_simp [hlam.ne']
  rw [h1, Real.sqrt_div hsub, Real.sqrt_sq hlam.le]
  field_simp [hlam.ne', Real.pi_pos.ne']

/-- Exact bridge $G_\lambda(z) = \mathrm{realBesselPhase}(z, \lambda) / \pi$ across all
$\lambda, z \in \mathbb{R}$. -/
theorem latticePhase_eq_realBesselPhase_div_pi (lam z : ℝ) :
    latticePhase lam z = Real.realBesselPhase z lam / Real.pi := by
  rw [latticePhase_def]
  split_ifs with h
  · rw [Real.realBesselPhase_of_ge h.1 h.2.1]
  · push Not at h
    by_cases hz : 0 ≤ z
    · by_cases hzlam : z ≤ lam
      · have hlam : lam ≤ 0 := h hz hzlam
        have heq : lam = z := le_antisymm (hlam.trans hz) hzlam
        subst heq
        rw [Real.realBesselPhase_self, zero_div]
      · rw [Real.realBesselPhase_of_le (not_le.mp hzlam).le, zero_div]
    · rw [Real.realBesselPhase_of_lt_zero (not_le.mp hz), zero_div]

/-- Global nonnegativity $0 \le G_\lambda(z)$ for all $\lambda, z \in \mathbb{R}$. -/
theorem latticePhase_nonneg (lam z : ℝ) : 0 ≤ latticePhase lam z := by
  rw [latticePhase_eq_realBesselPhase_div_pi]
  exact div_nonneg (Real.realBesselPhase_nonneg z lam) Real.pi_pos.le

/-- Left-endpoint value $G_\lambda(0) = \lambda / \pi$ for $\lambda \ge 0$. -/
theorem latticePhase_zero {lam : ℝ} (hlam : 0 ≤ lam) :
    latticePhase lam 0 = lam / Real.pi := by
  rw [latticePhase_eq_realBesselPhase_div_pi, Real.realBesselPhase_zero_of_nonneg hlam]

/-- Right-endpoint vanishing $G_\lambda(\lambda) = 0$ for all $\lambda \in \mathbb{R}$. -/
@[simp, grind =]
theorem latticePhase_self (lam : ℝ) : latticePhase lam lam = 0 := by
  rw [latticePhase_eq_realBesselPhase_div_pi, Real.realBesselPhase_self, zero_div]

/-- Upper bound $G_\lambda(z) \le \lambda / \pi$ for $\lambda \ge 0$ and all $z \in \mathbb{R}$. -/
theorem latticePhase_le_div_pi {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ) :
    latticePhase lam z ≤ lam / Real.pi := by
  by_cases h : 0 ≤ z ∧ z ≤ lam ∧ 0 < lam
  · rw [latticePhase_of_mem_Icc h.2.2 ⟨h.1, h.2.1⟩]
    refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
    have h1 : Real.sqrt (lam ^ 2 - z ^ 2) ≤ lam := by
      calc Real.sqrt (lam ^ 2 - z ^ 2) ≤ Real.sqrt (lam ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [h.1])
        _ = lam := Real.sqrt_sq hlam
    have h2 : 0 ≤ z * Real.arccos (z / lam) :=
      mul_nonneg h.1 (Real.arccos_nonneg _)
    linarith
  · rw [latticePhase_def, ite_eq_right_iff.mpr fun hh ↦ absurd hh h]
    exact div_nonneg hlam Real.pi_pos.le

/-- Scaled planar phase region
$\mathbb{P}_\lambda =
  \{(z, y) \in \mathbb{R}^2 : 0 \le z \le \lambda,\; 0 \le y \le G_\lambda(z)\}$. -/
def scaledPhaseRegion (lam : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 lam ∧ p.2 ∈ Set.Icc 0 (latticePhase lam p.1)}

/-- Unfolding formula for `scaledPhaseRegion`. -/
theorem scaledPhaseRegion_def (lam : ℝ) :
    scaledPhaseRegion lam =
      {p | p.1 ∈ Set.Icc 0 lam ∧ p.2 ∈ Set.Icc 0 (latticePhase lam p.1)} :=
  rfl

@[simp, grind =]
theorem mem_scaledPhaseRegion_iff {lam : ℝ} {p : ℝ × ℝ} :
    p ∈ scaledPhaseRegion lam ↔
      p.1 ∈ Set.Icc 0 lam ∧ p.2 ∈ Set.Icc 0 (latticePhase lam p.1) :=
  Iff.rfl

/-- Dilation equivalence
$(z, y) \in \mathbb{P}_\lambda \iff (z / \lambda, y / \lambda) \in \mathbb{P}$ for $\lambda > 0$. -/
theorem mem_scaledPhaseRegion_iff_div_mem_unitPhaseRegion {lam : ℝ} (hlam : 0 < lam)
    {p : ℝ × ℝ} :
    p ∈ scaledPhaseRegion lam ↔ (p.1 / lam, p.2 / lam) ∈ unitPhaseRegion := by
  rw [mem_scaledPhaseRegion_iff, mem_unitPhaseRegion_iff]
  refine ⟨fun ⟨hz, hy⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
  · have hx1 : 0 ≤ p.1 / lam := div_nonneg hz.1 hlam.le
    have hx2 : p.1 / lam ≤ 1 := (div_le_one hlam).mpr hz.2
    rw [latticePhase_eq_mul_unitPhaseH hlam hz] at hy
    exact ⟨⟨hx1, hx2⟩,
      ⟨div_nonneg hy.1 hlam.le, (div_le_iff₀ hlam).mpr (by linarith [hy.2])⟩⟩
  · have hp1_nn : 0 ≤ p.1 := by
      have hmul := mul_nonneg hx.1 hlam.le
      rwa [div_mul_cancel₀ _ hlam.ne'] at hmul
    have hp2_nn : 0 ≤ p.2 := by
      have hmul := mul_nonneg hy.1 hlam.le
      rwa [div_mul_cancel₀ _ hlam.ne'] at hmul
    have hz : p.1 ∈ Set.Icc 0 lam := ⟨hp1_nn, (div_le_one hlam).mp hx.2⟩
    rw [latticePhase_eq_mul_unitPhaseH hlam hz]
    exact ⟨hz, ⟨hp2_nn, by linarith [(div_le_iff₀ hlam).mp hy.2]⟩⟩

/-- Shifted Dirichlet lattice index set
$\{(m, k) \in \mathbb{N}_0 \times \mathbb{N} :
  (m + d / 2 - 1, k - 1 / 4) \in \mathbb{P}_\lambda\}$. -/
def shiftedDirichletIndexSet (d : ℕ) (lam : ℝ) : Set (ℕ × ℕ) :=
  {p | 1 ≤ p.2 ∧ ((p.1 : ℝ) + (d : ℝ) / 2 - 1, (p.2 : ℝ) - 1 / 4) ∈ scaledPhaseRegion lam}

/-- Unfolding formula for `shiftedDirichletIndexSet`. -/
theorem shiftedDirichletIndexSet_def (d : ℕ) (lam : ℝ) :
    shiftedDirichletIndexSet d lam =
      {p | 1 ≤ p.2 ∧
        ((p.1 : ℝ) + (d : ℝ) / 2 - 1, (p.2 : ℝ) - 1 / 4) ∈ scaledPhaseRegion lam} :=
  rfl

@[simp, grind =]
theorem mem_shiftedDirichletIndexSet_iff {d : ℕ} {lam : ℝ} {p : ℕ × ℕ} :
    p ∈ shiftedDirichletIndexSet d lam ↔
      1 ≤ p.2 ∧ ((p.1 : ℝ) + (d : ℝ) / 2 - 1, (p.2 : ℝ) - 1 / 4) ∈ scaledPhaseRegion lam :=
  Iff.rfl

/-- Geometric set of shifted Dirichlet lattice points
$Q^{\mathrm{D}}_d(\lambda) \subseteq \mathbb{P}_\lambda$. -/
def shiftedDirichletPoints (d : ℕ) (lam : ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + (d : ℝ) / 2 - 1, (p.2 : ℝ) - 1 / 4)) ''
    shiftedDirichletIndexSet d lam

/-- Unfolding formula for `shiftedDirichletPoints`. -/
theorem shiftedDirichletPoints_def (d : ℕ) (lam : ℝ) :
    shiftedDirichletPoints d lam =
      (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + (d : ℝ) / 2 - 1, (p.2 : ℝ) - 1 / 4)) ''
        shiftedDirichletIndexSet d lam :=
  rfl

@[simp, grind =]
theorem mem_shiftedDirichletPoints_iff {d : ℕ} {lam : ℝ} {q : ℝ × ℝ} :
    q ∈ shiftedDirichletPoints d lam ↔
      q ∈ scaledPhaseRegion lam ∧
        ∃ m k : ℕ, 1 ≤ k ∧ q = ((m : ℝ) + (d : ℝ) / 2 - 1, (k : ℝ) - 1 / 4) := by
  rw [shiftedDirichletPoints_def, Set.mem_image]
  refine ⟨fun ⟨⟨m, k⟩, hp, hq⟩ ↦ ?_,
    fun ⟨hqP, m, k, hk, hq⟩ ↦ ⟨(m, k), ⟨hk, hq ▸ hqP⟩, hq.symm⟩⟩
  rw [mem_shiftedDirichletIndexSet_iff] at hp
  exact ⟨hq ▸ hp.2, m, k, hp.1, hq.symm⟩

/-- Shifted planar Neumann lattice index set
$\{(m, k) \in \mathbb{N}_0 \times \mathbb{N} : (m, k - 3 / 4) \in \mathbb{P}_\lambda\}$. -/
def shiftedNeumannIndexSet2D (lam : ℝ) : Set (ℕ × ℕ) :=
  {p | 1 ≤ p.2 ∧ ((p.1 : ℝ), (p.2 : ℝ) - 3 / 4) ∈ scaledPhaseRegion lam}

/-- Unfolding formula for `shiftedNeumannIndexSet2D`. -/
theorem shiftedNeumannIndexSet2D_def (lam : ℝ) :
    shiftedNeumannIndexSet2D lam =
      {p | 1 ≤ p.2 ∧ ((p.1 : ℝ), (p.2 : ℝ) - 3 / 4) ∈ scaledPhaseRegion lam} :=
  rfl

@[simp, grind =]
theorem mem_shiftedNeumannIndexSet2D_iff {lam : ℝ} {p : ℕ × ℕ} :
    p ∈ shiftedNeumannIndexSet2D lam ↔
      1 ≤ p.2 ∧ ((p.1 : ℝ), (p.2 : ℝ) - 3 / 4) ∈ scaledPhaseRegion lam :=
  Iff.rfl

/-- Geometric set of shifted planar Neumann lattice points
$Q^{\mathrm{N}}_2(\lambda) \subseteq \mathbb{P}_\lambda$. -/
def shiftedNeumannPoints2D (lam : ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℕ × ℕ ↦ ((p.1 : ℝ), (p.2 : ℝ) - 3 / 4)) '' shiftedNeumannIndexSet2D lam

/-- Unfolding formula for `shiftedNeumannPoints2D`. -/
theorem shiftedNeumannPoints2D_def (lam : ℝ) :
    shiftedNeumannPoints2D lam =
      (fun p : ℕ × ℕ ↦ ((p.1 : ℝ), (p.2 : ℝ) - 3 / 4)) '' shiftedNeumannIndexSet2D lam :=
  rfl

@[simp, grind =]
theorem mem_shiftedNeumannPoints2D_iff {lam : ℝ} {q : ℝ × ℝ} :
    q ∈ shiftedNeumannPoints2D lam ↔
      q ∈ scaledPhaseRegion lam ∧ ∃ m k : ℕ, 1 ≤ k ∧ q = ((m : ℝ), (k : ℝ) - 3 / 4) := by
  rw [shiftedNeumannPoints2D_def, Set.mem_image]
  refine ⟨fun ⟨⟨m, k⟩, hp, hq⟩ ↦ ?_,
    fun ⟨hqP, m, k, hk, hq⟩ ↦ ⟨(m, k), ⟨hk, hq ▸ hqP⟩, hq.symm⟩⟩
  rw [mem_shiftedNeumannIndexSet2D_iff] at hp
  exact ⟨hq ▸ hp.2, m, k, hp.1, hq.symm⟩

/-- Non-vacuity witness for `shiftedNeumannIndexSet2D 1`: `(0, 1)` belongs to the set whereas
`(0, 0)` does not. -/
theorem zero_one_mem_and_zero_zero_notMem_shiftedNeumannIndexSet2D :
    (0, 1) ∈ shiftedNeumannIndexSet2D 1 ∧ (0, 0) ∉ shiftedNeumannIndexSet2D 1 := by
  refine ⟨⟨le_rfl, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, ?_⟩⟩⟩, fun h ↦ by simp at h⟩
  rw [Nat.cast_zero, latticePhase_zero zero_le_one, Nat.cast_one, le_div_iff₀ Real.pi_pos]
  linarith [Real.pi_lt_four]

/-- Dirichlet vertical phase shift $s^{\mathrm{D}} = 1 / 4$. -/
def dirichletShift : ℝ :=
  1 / 4

/-- Unfolding formula for `dirichletShift`. -/
theorem dirichletShift_def : dirichletShift = 1 / 4 :=
  rfl

/-- Neumann vertical phase shift $s^{\mathrm{N}} = 3 / 4$. -/
def neumannShift : ℝ :=
  3 / 4

/-- Unfolding formula for `neumannShift`. -/
theorem neumannShift_def : neumannShift = 3 / 4 :=
  rfl

/-- Finiteness of `shiftedDirichletIndexSet d lam` for every dimension $d$ and spectral parameter
$\lambda \in \mathbb{R}$. -/
theorem finite_shiftedDirichletIndexSet (d : ℕ) (lam : ℝ) :
    (shiftedDirichletIndexSet d lam).Finite := by
  by_cases hlam : 0 ≤ lam
  · set M : ℕ := ⌊max 0 (lam + 1)⌋₊ + 1
    refine ((Finset.range M ×ˢ Finset.range M).finite_toSet).subset fun ⟨m, k⟩ hp ↦ ?_
    rw [mem_shiftedDirichletIndexSet_iff, mem_scaledPhaseRegion_iff] at hp
    obtain ⟨_, ⟨_, hm_le⟩, ⟨_, hk_le⟩⟩ := hp
    have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    have hm_bound : (m : ℝ) ≤ max 0 (lam + 1) :=
      le_trans (by linarith) (le_max_right 0 (lam + 1))
    have hm_lt : m < M := Nat.lt_succ_of_le (Nat.le_floor hm_bound)
    have hG : latticePhase lam ((m : ℝ) + (d : ℝ) / 2 - 1) ≤ lam / Real.pi :=
      latticePhase_le_div_pi hlam _
    have hlam_div : lam / Real.pi ≤ lam :=
      div_le_self hlam (by linarith [Real.pi_gt_three])
    have hk_bound : (k : ℝ) ≤ max 0 (lam + 1) :=
      le_trans (by linarith) (le_max_right 0 (lam + 1))
    have hk_lt : k < M := Nat.lt_succ_of_le (Nat.le_floor hk_bound)
    simp [hm_lt, hk_lt]
  · refine Set.Finite.subset Set.finite_empty fun ⟨m, k⟩ hp ↦ ?_
    rw [mem_shiftedDirichletIndexSet_iff, mem_scaledPhaseRegion_iff] at hp
    linarith [hp.2.1.1, hp.2.1.2]

/-- Finiteness of `shiftedDirichletPoints d lam`. -/
theorem finite_shiftedDirichletPoints (d : ℕ) (lam : ℝ) :
    (shiftedDirichletPoints d lam).Finite :=
  (finite_shiftedDirichletIndexSet d lam).image _

/-- Finiteness of `shiftedNeumannIndexSet2D lam` for every $\lambda \in \mathbb{R}$. -/
theorem finite_shiftedNeumannIndexSet2D (lam : ℝ) :
    (shiftedNeumannIndexSet2D lam).Finite := by
  by_cases hlam : 0 ≤ lam
  · set M : ℕ := ⌊max 0 (lam + 1)⌋₊ + 1
    refine ((Finset.range M ×ˢ Finset.range M).finite_toSet).subset fun ⟨m, k⟩ hp ↦ ?_
    rw [mem_shiftedNeumannIndexSet2D_iff, mem_scaledPhaseRegion_iff] at hp
    obtain ⟨_, ⟨_, hm_le⟩, ⟨_, hk_le⟩⟩ := hp
    have hm_bound : (m : ℝ) ≤ max 0 (lam + 1) :=
      le_trans (by linarith) (le_max_right 0 (lam + 1))
    have hm_lt : m < M := Nat.lt_succ_of_le (Nat.le_floor hm_bound)
    have hG : latticePhase lam (m : ℝ) ≤ lam / Real.pi := latticePhase_le_div_pi hlam _
    have hlam_div : lam / Real.pi ≤ lam :=
      div_le_self hlam (by linarith [Real.pi_gt_three])
    have hk_bound : (k : ℝ) ≤ max 0 (lam + 1) :=
      le_trans (by linarith) (le_max_right 0 (lam + 1))
    have hk_lt : k < M := Nat.lt_succ_of_le (Nat.le_floor hk_bound)
    simp [hm_lt, hk_lt]
  · refine Set.Finite.subset Set.finite_empty fun ⟨m, k⟩ hp ↦ ?_
    rw [mem_shiftedNeumannIndexSet2D_iff, mem_scaledPhaseRegion_iff] at hp
    linarith [hp.2.1.1, hp.2.1.2]

/-- Finiteness of `shiftedNeumannPoints2D lam`. -/
theorem finite_shiftedNeumannPoints2D (lam : ℝ) :
    (shiftedNeumannPoints2D lam).Finite :=
  (finite_shiftedNeumannIndexSet2D lam).image _

/-- Weighted Dirichlet lattice point counting function
$P^{\mathrm{D}}_d(\lambda) =
  \sum_{(m + d / 2 - 1, k - 1 / 4) \in Q^{\mathrm{D}}_d(\lambda)} \kappa_{d, m}$. -/
def dirichletLatticeCount (d : ℕ) (lam : ℝ) : ℕ :=
  ∑ᶠ p ∈ shiftedDirichletIndexSet d lam, sphericalMultiplicity d p.1

/-- Unfolding formula for `dirichletLatticeCount`. -/
theorem dirichletLatticeCount_def (d : ℕ) (lam : ℝ) :
    dirichletLatticeCount d lam =
      ∑ᶠ p ∈ shiftedDirichletIndexSet d lam, sphericalMultiplicity d p.1 :=
  rfl

/-- Weighted planar Neumann lattice point counting function
$P^{\mathrm{N}}_2(\lambda) =
  \sum_{(m, k - 3 / 4) \in Q^{\mathrm{N}}_2(\lambda)} \kappa_{2, m}$. -/
def neumannLatticeCount2D (lam : ℝ) : ℕ :=
  ∑ᶠ p ∈ shiftedNeumannIndexSet2D lam, sphericalMultiplicity 2 p.1

/-- Unfolding formula for `neumannLatticeCount2D`. -/
theorem neumannLatticeCount2D_def (lam : ℝ) :
    neumannLatticeCount2D lam =
      ∑ᶠ p ∈ shiftedNeumannIndexSet2D lam, sphericalMultiplicity 2 p.1 :=
  rfl

/-- Exact floor-sum representation of $P^{\mathrm{D}}_d(\lambda)$ for $d \ge 2$ and all
$\lambda \in \mathbb{R}$:
$$P^{\mathrm{D}}_d(\lambda) = \sum_{m = 0}^{\lfloor \lambda - d / 2 + 1 \rfloor}
  \kappa_{d, m} \lfloor G_\lambda(m + d / 2 - 1) + s^{\mathrm{D}} \rfloor$$
(vanishing when $\lambda < d / 2 - 1$). -/
theorem dirichletLatticeCount_eq_sum_floor {d : ℕ} (hd : 2 ≤ d) (lam : ℝ) :
    dirichletLatticeCount d lam =
      if lam < (d : ℝ) / 2 - 1 then 0
      else ∑ m ∈ Finset.Icc 0 ⌊lam - (d : ℝ) / 2 + 1⌋₊,
        sphericalMultiplicity d m *
          ⌊latticePhase lam ((m : ℝ) + (d : ℝ) / 2 - 1) + dirichletShift⌋₊ := by
  rw [dirichletLatticeCount_def]
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) / 2 - 1 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  split_ifs with hlt
  · have hemp : shiftedDirichletIndexSet d lam = ∅ := by
      ext ⟨m, k⟩
      simp only [mem_shiftedDirichletIndexSet_iff, mem_scaledPhaseRegion_iff, mem_empty_iff_false,
        iff_false, not_and]
      intro _ h1
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [h1.2]
    rw [hemp]
    simp
  · have htop_nn : 0 ≤ lam - (d : ℝ) / 2 + 1 := by linarith
    let K : ℕ → ℕ := fun m ↦
      ⌊latticePhase lam ((m : ℝ) + (d : ℝ) / 2 - 1) + dirichletShift⌋₊
    let emb : (m : ℕ) × ℕ ↪ ℕ × ℕ :=
      ⟨fun x ↦ (x.1, x.2), fun a b h ↦ by
        injection h with h1 h2
        cases a; cases b; simp only at h1 h2; subst h1 h2; rfl⟩
    let S : Finset (ℕ × ℕ) :=
      ((Finset.Icc 0 ⌊lam - (d : ℝ) / 2 + 1⌋₊).sigma fun m ↦ Finset.Icc 1 (K m)).map emb
    have hmem_S : ∀ m k : ℕ, (m, k) ∈ S ↔
        m ≤ ⌊lam - (d : ℝ) / 2 + 1⌋₊ ∧ 1 ≤ k ∧ k ≤ K m := by
      intro m k
      simp only [S, emb, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc, zero_le, true_and]
      refine ⟨fun ⟨⟨a, b⟩, hab, heq⟩ ↦ ?_, fun ⟨hm, hk1, hk2⟩ ↦ ⟨⟨m, k⟩, ⟨hm, hk1, hk2⟩, rfl⟩⟩
      change (a, b) = (m, k) at heq
      injection heq with ha hb
      subst ha hb
      exact hab
    have hset : shiftedDirichletIndexSet d lam = (S : Set (ℕ × ℕ)) := by
      ext ⟨m, k⟩
      rw [Finset.mem_coe, hmem_S, mem_shiftedDirichletIndexSet_iff, mem_scaledPhaseRegion_iff]
      refine ⟨fun ⟨hk1, ⟨_, hm_le⟩, ⟨_, hk_le⟩⟩ ↦ ⟨?_, hk1, ?_⟩,
        fun ⟨hm_le, hk1, hk_le⟩ ↦ ⟨hk1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
      · exact Nat.le_floor (by linarith)
      · exact Nat.le_floor (by rw [dirichletShift_def]; linarith)
      · have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      · have hm_real : (m : ℝ) ≤ lam - (d : ℝ) / 2 + 1 :=
          (Nat.le_floor_iff htop_nn).mp hm_le
        linarith
      · have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      · have hK_nn : 0 ≤ latticePhase lam ((m : ℝ) + (d : ℝ) / 2 - 1) + dirichletShift := by
          rw [dirichletShift_def]
          linarith [latticePhase_nonneg lam ((m : ℝ) + (d : ℝ) / 2 - 1)]
        have hk_real :
            (k : ℝ) ≤ latticePhase lam ((m : ℝ) + (d : ℝ) / 2 - 1) + dirichletShift :=
          (Nat.le_floor_iff hK_nn).mp hk_le
        rw [dirichletShift_def] at hk_real
        linarith
    rw [hset, finsum_mem_coe_finset, Finset.sum_map, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change ∑ _ ∈ Finset.Icc 1 (K m), sphericalMultiplicity d m = _
    simp [K, Nat.card_Icc, mul_comm]

/-- Exact floor-sum representation of $P^{\mathrm{N}}_2(\lambda)$ for $\lambda \ge 0$:
$$P^{\mathrm{N}}_2(\lambda) = \sum_{m = 0}^{\lfloor \lambda \rfloor}
  \kappa_{2, m} \lfloor G_\lambda(m) + s^{\mathrm{N}} \rfloor.$$ -/
theorem neumannLatticeCount2D_eq_sum_floor {lam : ℝ} (hlam : 0 ≤ lam) :
    neumannLatticeCount2D lam =
      ∑ m ∈ Finset.Icc 0 ⌊lam⌋₊,
        sphericalMultiplicity 2 m * ⌊latticePhase lam (m : ℝ) + neumannShift⌋₊ := by
  rw [neumannLatticeCount2D_def]
  let K : ℕ → ℕ := fun m ↦ ⌊latticePhase lam (m : ℝ) + neumannShift⌋₊
  let emb : (m : ℕ) × ℕ ↪ ℕ × ℕ :=
    ⟨fun x ↦ (x.1, x.2), fun a b h ↦ by
      injection h with h1 h2
      cases a; cases b; simp only at h1 h2; subst h1 h2; rfl⟩
  let S : Finset (ℕ × ℕ) :=
    ((Finset.Icc 0 ⌊lam⌋₊).sigma fun m ↦ Finset.Icc 1 (K m)).map emb
  have hmem_S : ∀ m k : ℕ, (m, k) ∈ S ↔ m ≤ ⌊lam⌋₊ ∧ 1 ≤ k ∧ k ≤ K m := by
    intro m k
    simp only [S, emb, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc, zero_le, true_and]
    refine ⟨fun ⟨⟨a, b⟩, hab, heq⟩ ↦ ?_, fun ⟨hm, hk1, hk2⟩ ↦ ⟨⟨m, k⟩, ⟨hm, hk1, hk2⟩, rfl⟩⟩
    change (a, b) = (m, k) at heq
    injection heq with ha hb
    subst ha hb
    exact hab
  have hset : shiftedNeumannIndexSet2D lam = (S : Set (ℕ × ℕ)) := by
    ext ⟨m, k⟩
    rw [Finset.mem_coe, hmem_S, mem_shiftedNeumannIndexSet2D_iff, mem_scaledPhaseRegion_iff]
    refine ⟨fun ⟨hk1, ⟨_, hm_le⟩, ⟨_, hk_le⟩⟩ ↦ ⟨Nat.le_floor hm_le, hk1, ?_⟩,
      fun ⟨hm_le, hk1, hk_le⟩ ↦ ⟨hk1, ⟨Nat.cast_nonneg m, (Nat.le_floor_iff hlam).mp hm_le⟩,
        ⟨?_, ?_⟩⟩⟩
    · exact Nat.le_floor (by rw [neumannShift_def]; linarith)
    · have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    · have hK_nn : 0 ≤ latticePhase lam (m : ℝ) + neumannShift := by
        rw [neumannShift_def]
        linarith [latticePhase_nonneg lam (m : ℝ)]
      have hk_real : (k : ℝ) ≤ latticePhase lam (m : ℝ) + neumannShift :=
        (Nat.le_floor_iff hK_nn).mp hk_le
      rw [neumannShift_def] at hk_real
      linarith
  rw [hset, finsum_mem_coe_finset, Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change ∑ _ ∈ Finset.Icc 1 (K m), sphericalMultiplicity 2 m = _
  simp [K, Nat.card_Icc, mul_comm]

/-- Expanded planar Neumann floor-sum formula separating $m = 0$ and $m \ge 1$ for
$\lambda \ge 0$:
$$P^{\mathrm{N}}_2(\lambda) = \lfloor \lambda / \pi + 3 / 4 \rfloor +
  2 \sum_{m = 1}^{\lfloor \lambda \rfloor} \lfloor G_\lambda(m) + 3 / 4 \rfloor.$$ -/
theorem neumannLatticeCount2D_eq_floor_add_two_mul_sum {lam : ℝ} (hlam : 0 ≤ lam) :
    neumannLatticeCount2D lam =
      ⌊lam / Real.pi + 3 / 4⌋₊ +
        2 * ∑ m ∈ Finset.Icc 1 ⌊lam⌋₊, ⌊latticePhase lam (m : ℝ) + 3 / 4⌋₊ := by
  rw [neumannLatticeCount2D_eq_sum_floor hlam]
  have hsplit : Finset.Icc 0 ⌊lam⌋₊ = insert 0 (Finset.Icc 1 ⌊lam⌋₊) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), sphericalMultiplicity_zero, one_mul, Nat.cast_zero,
    latticePhase_zero hlam, neumannShift_def]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [sphericalMultiplicity_two_pos (Finset.mem_Icc.mp hm).1]

/-- Shifted phase comparison function
$A_{\nu, s}(\lambda) = G_\lambda(\nu) + s$ for $\nu \le \lambda$ and $s$ otherwise. -/
def phaseBoundFunc (s nu lam : ℝ) : ℝ :=
  if nu ≤ lam then latticePhase lam nu + s else s

/-- Unfolding formula for `phaseBoundFunc`. -/
theorem phaseBoundFunc_def (s nu lam : ℝ) :
    phaseBoundFunc s nu lam = if nu ≤ lam then latticePhase lam nu + s else s :=
  rfl

/-- Dirichlet phase comparison function $A^{\mathrm{D}}_\nu(\lambda) = A_{\nu, 1 / 4}(\lambda)$. -/
abbrev dirichletPhaseBound (nu lam : ℝ) : ℝ :=
  phaseBoundFunc dirichletShift nu lam

/-- Neumann phase comparison function $A^{\mathrm{N}}_\nu(\lambda) = A_{\nu, 3 / 4}(\lambda)$. -/
abbrev neumannPhaseBound (nu lam : ℝ) : ℝ :=
  phaseBoundFunc neumannShift nu lam

/-- Exact bridge $A_{\nu, s}(\lambda) = \mathrm{realBesselPhase}(\nu, \lambda) / \pi + s$ across
all $s, \nu, \lambda \in \mathbb{R}$. -/
theorem phaseBoundFunc_eq_realBesselPhase_div_pi_add (s nu lam : ℝ) :
    phaseBoundFunc s nu lam = Real.realBesselPhase nu lam / Real.pi + s := by
  rw [phaseBoundFunc_def]
  split_ifs with h
  · rw [latticePhase_eq_realBesselPhase_div_pi]
  · rw [Real.realBesselPhase_of_le (not_le.mp h).le, zero_div, zero_add]

/-- Explicit `Real.realBesselPhase` formula for `dirichletPhaseBound`. -/
theorem dirichletPhaseBound_eq (nu lam : ℝ) :
    dirichletPhaseBound nu lam = Real.realBesselPhase nu lam / Real.pi + 1 / 4 := by
  rw [dirichletPhaseBound, phaseBoundFunc_eq_realBesselPhase_div_pi_add, dirichletShift_def]

/-- Explicit `Real.realBesselPhase` formula for `neumannPhaseBound`. -/
theorem neumannPhaseBound_eq (nu lam : ℝ) :
    neumannPhaseBound nu lam = Real.realBesselPhase nu lam / Real.pi + 3 / 4 := by
  rw [neumannPhaseBound, phaseBoundFunc_eq_realBesselPhase_div_pi_add, neumannShift_def]

/-- Representation of $P^{\mathrm{D}}_d(\lambda)$ in terms of `dirichletPhaseBound` for $d \ge 2$
and all $\lambda \in \mathbb{R}$. -/
theorem dirichletLatticeCount_eq_sum_phaseBound {d : ℕ} (hd : 2 ≤ d) (lam : ℝ) :
    dirichletLatticeCount d lam =
      if lam < (d : ℝ) / 2 - 1 then 0
      else ∑ m ∈ Finset.Icc 0 ⌊lam - (d : ℝ) / 2 + 1⌋₊,
        sphericalMultiplicity d m *
          ⌊dirichletPhaseBound ((m : ℝ) + (d : ℝ) / 2 - 1) lam⌋₊ := by
  rw [dirichletLatticeCount_eq_sum_floor hd lam]
  split_ifs with hlt
  · rfl
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have htop_nn : 0 ≤ lam - (d : ℝ) / 2 + 1 := by linarith
    have hm_le : (m : ℝ) ≤ lam - (d : ℝ) / 2 + 1 :=
      (Nat.le_floor_iff htop_nn).mp (Finset.mem_Icc.mp hm).2
    have hnu_le : (m : ℝ) + (d : ℝ) / 2 - 1 ≤ lam := by linarith
    rw [dirichletPhaseBound, phaseBoundFunc_def, ite_eq_left_iff.mpr fun h ↦ absurd hnu_le h]

/-- Representation of $P^{\mathrm{N}}_2(\lambda)$ in terms of `neumannPhaseBound` for
$\lambda \ge 0$. -/
theorem neumannLatticeCount2D_eq_sum_phaseBound {lam : ℝ} (hlam : 0 ≤ lam) :
    neumannLatticeCount2D lam =
      ∑ m ∈ Finset.Icc 0 ⌊lam⌋₊,
        sphericalMultiplicity 2 m * ⌊neumannPhaseBound (m : ℝ) lam⌋₊ := by
  rw [neumannLatticeCount2D_eq_sum_floor hlam]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : (m : ℝ) ≤ lam := (Nat.le_floor_iff hlam).mp (Finset.mem_Icc.mp hm).2
  rw [neumannPhaseBound, phaseBoundFunc_def, ite_eq_left_iff.mpr fun h ↦ absurd hm_le h]

end PhaseAndLattice

end Papers.arxiv_2203_07696

end
