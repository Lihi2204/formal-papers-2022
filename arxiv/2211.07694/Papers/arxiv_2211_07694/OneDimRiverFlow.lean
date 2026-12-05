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

public import Papers.arxiv_2211_07694.OneDimRisk
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Maximal River Flow Sensitivity Analysis (Subsection 4.1)

This module formalizes Subsection 4.1 (`\label{subsect: river example}`, `main.tex` L712–730) of
Ennaji–Mérigot–Nenna–Pass (`arXiv:2211.07694v1`) under standard Lean axioms, verifying signed
compatibility and strict coordinate monotonicity of the 8-variable maximal river overflow
functional `riverOverflow`, optimality and explicit quantile-integral evaluation of the
`riverPosSet`-comonotone coupling, active-tail-box and global uniqueness for diffuse spectral
weights and absolutely continuous marginals, monotonicity directions of the optimal quantile
branches, and a concrete intended-domain non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2211.07694».riverPosSet`, `Papers.«arxiv-2211.07694».riverOverflow`: positive
  index partition `{0, 1, 2}` (`{Q, L, Z_ν}`) and the 8-variable maximal annual river overflow
  functional `S`.
* `Papers.«arxiv-2211.07694».isCompatibleWrt_riverOverflow` and
  `Papers.«arxiv-2211.07694».isCoordStrictMonoWrt_riverOverflow`: $C^2$ regularity,
  `riverPosSet`-compatibility, and strict coordinatewise monotonicity/antitonicity on physical
  boxes (`Q, L, B, K_s > 0`, `Z_m > Z_ν`).
* `Papers.«arxiv-2211.07694».isOptimalRiskCoupling_riverOverflow`,
  `Papers.«arxiv-2211.07694».maxSpectralRisk_riverOverflow_eq_integral`,
  `Papers.«arxiv-2211.07694».restrict_activeTailBox_riverOverflow_eq`, and
  `Papers.«arxiv-2211.07694».eq_sComonotoneCoupling_riverOverflow_of_isOptimalRiskCoupling`:
  optimality, value formula, active-tail-box uniqueness, and global uniqueness.
* `Papers.«arxiv-2211.07694».monotoneOn_comonotoneCoord_riverPos`,
  `Papers.«arxiv-2211.07694».antitoneOn_comonotoneCoord_riverNeg`, and
  `Papers.«arxiv-2211.07694».exists_riverOverflow_witness`: increasing/decreasing quantile branches
  and explicit intended-domain non-vacuity witness.

## Source correspondence

* Section 4, Subsection 4.1 (`\label{subsect: river example}`, `main.tex` L712–730):
  `riverPosSet`, `riverOverflow`, `isCompatibleWrt_riverOverflow`,
  `isCoordStrictMonoWrt_riverOverflow`, `isOptimalRiskCoupling_riverOverflow`,
  `maxSpectralRisk_riverOverflow_eq_integral`, `restrict_activeTailBox_riverOverflow_eq`,
  `eq_sComonotoneCoupling_riverOverflow_of_isOptimalRiskCoupling`,
  `monotoneOn_comonotoneCoord_riverPos`, `antitoneOn_comonotoneCoord_riverNeg`,
  `exists_riverOverflow_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace Papers.arxiv_2211_07694

/-! ### 1. River overflow surplus and positive index partition -/

/-- The positive index set `{0, 1, 2}` corresponding to `(Q, L, Z_ν)` in the 8-variable maximal
river overflow model of Subsection 4.1 (`main.tex` line 717), ordered as:
* `0`: `Q` (flow rate, increasing)
* `1`: `L` (river length, increasing)
* `2`: `Z_ν` (downstream riverbed level, increasing)
* `3`: `B` (river width, decreasing)
* `4`: `K_s` (Strickler friction coefficient, decreasing)
* `5`: `Z_m` (upstream riverbed level, decreasing)
* `6`: `H_d` (dyke height, decreasing)
* `7`: `C_b` (bank level, decreasing). -/
def riverPosSet : Set (Fin 8) := {0, 1, 2}

/-- Definitional equality for `riverPosSet`. -/
theorem riverPosSet_def : riverPosSet = ({0, 1, 2} : Set (Fin 8)) := by rfl

/-- Membership characterization for `riverPosSet`. -/
@[simp, grind =]
theorem mem_riverPosSet_iff (i : Fin 8) :
    i ∈ riverPosSet ↔ i = 0 ∨ i = 1 ∨ i = 2 := by
  rfl

/-- The maximal annual river overflow functional
`S = Z_ν + (Q / (B * K_s * √((Z_m - Z_ν) / L))) ^ (3/5) - H_d - C_b`
from Subsection 4.1 (`main.tex` line 717). -/
def riverOverflow (x : Fin 8 → ℝ) : ℝ :=
  x 2 + (x 0 / (x 3 * x 4 * Real.sqrt ((x 5 - x 2) / x 1))) ^ (3 / 5 : ℝ) - x 6 - x 7

/-- Definitional equality for `riverOverflow`. -/
theorem riverOverflow_def (x : Fin 8 → ℝ) :
    riverOverflow x =
      x 2 + (x 0 / (x 3 * x 4 * Real.sqrt ((x 5 - x 2) / x 1))) ^ (3 / 5 : ℝ) - x 6 - x 7 := by
  rfl

/-- Pointwise evaluation of `riverOverflow`. -/
@[simp, grind =]
theorem riverOverflow_apply (x : Fin 8 → ℝ) :
    riverOverflow x =
      x 2 + (x 0 / (x 3 * x 4 * Real.sqrt ((x 5 - x 2) / x 1))) ^ (3 / 5 : ℝ) - x 6 - x 7 := by
  rfl

/-! ### 2. Smoothness, first-order partials, and mixed-partial compatibility -/

private def riverFactor (x : Fin 8 → ℝ) : ℝ :=
  x 0 ^ (3 / 5 : ℝ) * x 1 ^ (3 / 10 : ℝ) * x 3 ^ (-(3 / 5 : ℝ)) *
    x 4 ^ (-(3 / 5 : ℝ)) * (x 5 - x 2) ^ (-(3 / 10 : ℝ))

private def riverExponent (k : Fin 8) : ℝ :=
  match k with
  | 0 => 3 / 5
  | 1 => 3 / 10
  | 2 => 3 / 10
  | 3 => -(3 / 5)
  | 4 => -(3 / 5)
  | 5 => -(3 / 10)
  | 6 => 0
  | 7 => 0

private def riverGap (x : Fin 8 → ℝ) (k : Fin 8) : ℝ :=
  match k with
  | 0 => x 0
  | 1 => x 1
  | 2 => x 5 - x 2
  | 3 => x 3
  | 4 => x 4
  | 5 => x 5 - x 2
  | 6 => 1
  | 7 => 1

private def riverConstDeriv (k : Fin 8) : ℝ :=
  match k with
  | 2 => 1
  | 6 => -1
  | 7 => -1
  | _ => 0

private lemma riverOverflow_eq_rpow_prod {x : Fin 8 → ℝ}
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx3 : 0 < x 3) (hx4 : 0 < x 4) (hdz : 0 < x 5 - x 2) :
    riverOverflow x = x 2 + riverFactor x - x 6 - x 7 := by
  rw [riverOverflow_apply]
  congr 2
  have hsqrt : Real.sqrt ((x 5 - x 2) / x 1) =
      (x 5 - x 2) ^ (1 / 2 : ℝ) * x 1 ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hdz.le hx1.le, div_eq_mul_inv, Real.rpow_neg hx1.le]
  have hbase : x 0 / (x 3 * x 4 * Real.sqrt ((x 5 - x 2) / x 1)) =
      x 0 * x 1 ^ (1 / 2 : ℝ) * (x 3)⁻¹ * (x 4)⁻¹ * (x 5 - x 2) ^ (-(1 / 2 : ℝ)) := by
    rw [hsqrt]
    have h1 : x 1 ^ (-(1 / 2 : ℝ)) = (x 1 ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hx1.le _
    have h2 : (x 5 - x 2) ^ (-(1 / 2 : ℝ)) = ((x 5 - x 2) ^ (1 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg hdz.le _
    rw [h1, h2]
    field_simp
  rw [hbase]
  have hp1 : 0 ≤ x 0 * x 1 ^ (1 / 2 : ℝ) * (x 3)⁻¹ * (x 4)⁻¹ := by positivity
  have hp2 : 0 ≤ x 0 * x 1 ^ (1 / 2 : ℝ) * (x 3)⁻¹ := by positivity
  have hp3 : 0 ≤ x 0 * x 1 ^ (1 / 2 : ℝ) := by positivity
  rw [Real.mul_rpow hp1 (Real.rpow_nonneg hdz.le _),
    Real.mul_rpow hp2 (inv_nonneg.mpr hx4.le),
    Real.mul_rpow hp3 (inv_nonneg.mpr hx3.le),
    Real.mul_rpow hx0.le (Real.rpow_nonneg hx1.le _),
    ← Real.rpow_mul hx1.le, Real.inv_rpow hx3.le, ← Real.rpow_neg hx3.le,
    Real.inv_rpow hx4.le, ← Real.rpow_neg hx4.le, ← Real.rpow_mul hdz.le]
  dsimp [riverFactor]
  norm_num

private lemma contDiffAt_riverFactor {x : Fin 8 → ℝ}
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx3 : 0 < x 3) (hx4 : 0 < x 4) (hdz : 0 < x 5 - x 2) :
    ContDiffAt ℝ 2 riverFactor x := by
  have hc0 : ContDiffAt ℝ 2 (fun y : Fin 8 → ℝ ↦ y 0 ^ (3 / 5 : ℝ)) x :=
    (Real.contDiffAt_rpow_const_of_ne hx0.ne').comp x
      (contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) 0).contDiffAt
  have hc1 : ContDiffAt ℝ 2 (fun y : Fin 8 → ℝ ↦ y 1 ^ (3 / 10 : ℝ)) x :=
    (Real.contDiffAt_rpow_const_of_ne hx1.ne').comp x
      (contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) 1).contDiffAt
  have hc3 : ContDiffAt ℝ 2 (fun y : Fin 8 → ℝ ↦ y 3 ^ (-(3 / 5 : ℝ))) x :=
    (Real.contDiffAt_rpow_const_of_ne hx3.ne').comp x
      (contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) 3).contDiffAt
  have hc4 : ContDiffAt ℝ 2 (fun y : Fin 8 → ℝ ↦ y 4 ^ (-(3 / 5 : ℝ))) x :=
    (Real.contDiffAt_rpow_const_of_ne hx4.ne').comp x
      (contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) 4).contDiffAt
  have hc52 : ContDiffAt ℝ 2 (fun y : Fin 8 → ℝ ↦ (y 5 - y 2) ^ (-(3 / 10 : ℝ))) x :=
    (Real.contDiffAt_rpow_const_of_ne hdz.ne').comp x
      ((contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) 5).sub
        (contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) 2)).contDiffAt
  exact (((hc0.mul hc1).mul hc3).mul hc4).mul hc52

private lemma riverOverflow_eventuallyEq {x : Fin 8 → ℝ}
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx3 : 0 < x 3) (hx4 : 0 < x 4) (hdz : 0 < x 5 - x 2) :
    riverOverflow =ᶠ[𝓝 x] fun y : Fin 8 → ℝ ↦ y 2 + riverFactor y - y 6 - y 7 := by
  let U : Set (Fin 8 → ℝ) :=
    {y | 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 3 ∧ 0 < y 4 ∧ 0 < y 5 - y 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        ((isOpen_lt continuous_const (continuous_apply 3)).inter
          ((isOpen_lt continuous_const (continuous_apply 4)).inter
            (isOpen_lt continuous_const ((continuous_apply 5).sub (continuous_apply 2))))))
  filter_upwards [hU_open.mem_nhds ⟨hx0, hx1, hx3, hx4, hdz⟩] with y hy
  exact riverOverflow_eq_rpow_prod hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2

private lemma riverFactor_pos {x : Fin 8 → ℝ}
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx3 : 0 < x 3) (hx4 : 0 < x 4) (hdz : 0 < x 5 - x 2) :
    0 < riverFactor x := by
  dsimp [riverFactor]
  exact mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hx0 _)
    (Real.rpow_pos_of_pos hx1 _)) (Real.rpow_pos_of_pos hx3 _)) (Real.rpow_pos_of_pos hx4 _))
    (Real.rpow_pos_of_pos hdz _)

private lemma riverGap_pos {x : Fin 8 → ℝ} (k : Fin 8)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx3 : 0 < x 3) (hx4 : 0 < x 4) (hdz : 0 < x 5 - x 2) :
    0 < riverGap x k := by
  fin_cases k <;> simp only [riverGap] <;> linarith

private lemma partialDeriv_riverFactor {x : Fin 8 → ℝ} (k : Fin 8)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx3 : 0 < x 3) (hx4 : 0 < x 4) (hdz : 0 < x 5 - x 2) :
    partialDeriv k riverFactor x = riverExponent k * riverFactor x / riverGap x k := by
  let p := fun r : Fin 8 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 8) (φ := fun _ ↦ ℝ) r
  have h0 : HasFDerivAt (fun y : Fin 8 → ℝ ↦ y 0 ^ (3 / 5 : ℝ))
      (((3 / 5 : ℝ) * x 0 ^ ((3 / 5 : ℝ) - 1)) • p 0) x := by
    change HasFDerivAt ((fun t : ℝ ↦ t ^ (3 / 5 : ℝ)) ∘ ⇑(p 0)) _ x
    exact (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).comp_hasFDerivAt x (p 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Fin 8 → ℝ ↦ y 1 ^ (3 / 10 : ℝ))
      (((3 / 10 : ℝ) * x 1 ^ ((3 / 10 : ℝ) - 1)) • p 1) x := by
    change HasFDerivAt ((fun t : ℝ ↦ t ^ (3 / 10 : ℝ)) ∘ ⇑(p 1)) _ x
    exact (Real.hasDerivAt_rpow_const (Or.inl hx1.ne')).comp_hasFDerivAt x (p 1).hasFDerivAt
  have h3 : HasFDerivAt (fun y : Fin 8 → ℝ ↦ y 3 ^ (-(3 / 5 : ℝ)))
      ((-(3 / 5 : ℝ) * x 3 ^ (-(3 / 5 : ℝ) - 1)) • p 3) x := by
    change HasFDerivAt ((fun t : ℝ ↦ t ^ (-(3 / 5 : ℝ))) ∘ ⇑(p 3)) _ x
    exact (Real.hasDerivAt_rpow_const (Or.inl hx3.ne')).comp_hasFDerivAt x (p 3).hasFDerivAt
  have h4 : HasFDerivAt (fun y : Fin 8 → ℝ ↦ y 4 ^ (-(3 / 5 : ℝ)))
      ((-(3 / 5 : ℝ) * x 4 ^ (-(3 / 5 : ℝ) - 1)) • p 4) x := by
    change HasFDerivAt ((fun t : ℝ ↦ t ^ (-(3 / 5 : ℝ))) ∘ ⇑(p 4)) _ x
    exact (Real.hasDerivAt_rpow_const (Or.inl hx4.ne')).comp_hasFDerivAt x (p 4).hasFDerivAt
  have h52 : HasFDerivAt (fun y : Fin 8 → ℝ ↦ (y 5 - y 2) ^ (-(3 / 10 : ℝ)))
      ((-(3 / 10 : ℝ) * (x 5 - x 2) ^ (-(3 / 10 : ℝ) - 1)) • (p 5 - p 2)) x := by
    change HasFDerivAt ((fun t : ℝ ↦ t ^ (-(3 / 10 : ℝ))) ∘ ⇑(p 5 - p 2)) _ x
    exact (Real.hasDerivAt_rpow_const (Or.inl hdz.ne')).comp_hasFDerivAt x
      ((p 5).hasFDerivAt.sub (p 2).hasFDerivAt)
  have hfd := (((h0.mul h1).mul h3).mul h4).mul h52
  have hfd_eq : fderiv ℝ riverFactor x = _ := hfd.fderiv
  rw [partialDeriv_apply, hfd_eq]
  have hr0 : x 0 ^ (-(2 / 5 : ℝ)) = x 0 ^ (3 / 5 : ℝ) / x 0 := by
    rw [show (-(2 / 5 : ℝ)) = (3 / 5 : ℝ) - 1 by norm_num, Real.rpow_sub hx0, Real.rpow_one]
  have hr1 : x 1 ^ (-(7 / 10 : ℝ)) = x 1 ^ (3 / 10 : ℝ) / x 1 := by
    rw [show (-(7 / 10 : ℝ)) = (3 / 10 : ℝ) - 1 by norm_num, Real.rpow_sub hx1, Real.rpow_one]
  have hr3 : x 3 ^ (-(8 / 5 : ℝ)) = x 3 ^ (-(3 / 5 : ℝ)) / x 3 := by
    rw [show (-(8 / 5 : ℝ)) = -(3 / 5 : ℝ) - 1 by norm_num, Real.rpow_sub hx3, Real.rpow_one]
  have hr4 : x 4 ^ (-(8 / 5 : ℝ)) = x 4 ^ (-(3 / 5 : ℝ)) / x 4 := by
    rw [show (-(8 / 5 : ℝ)) = -(3 / 5 : ℝ) - 1 by norm_num, Real.rpow_sub hx4, Real.rpow_one]
  have hr52 : (x 5 - x 2) ^ (-(13 / 10 : ℝ)) =
      (x 5 - x 2) ^ (-(3 / 10 : ℝ)) / (x 5 - x 2) := by
    rw [show (-(13 / 10 : ℝ)) = -(3 / 10 : ℝ) - 1 by norm_num, Real.rpow_sub hdz, Real.rpow_one]
  fin_cases k <;>
    ( simp only [add_apply, smul_apply, sub_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul,
        riverExponent, riverGap, riverFactor, p]
      norm_num )
  all_goals
    simp only [hr0, hr1, hr3, hr4, hr52]
    ring

private lemma partialDeriv_riverOverflow {x : Fin 8 → ℝ} (k : Fin 8)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx3 : 0 < x 3) (hx4 : 0 < x 4) (hdz : 0 < x 5 - x 2) :
    partialDeriv k riverOverflow x =
      riverConstDeriv k + riverExponent k * riverFactor x / riverGap x k := by
  let p := fun r : Fin 8 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 8) (φ := fun _ ↦ ℝ) r
  have hlin : HasFDerivAt (fun y : Fin 8 → ℝ ↦ y 2 - y 6 - y 7) (p 2 - p 6 - p 7) x :=
    ((p 2).hasFDerivAt.sub (p 6).hasFDerivAt).sub (p 7).hasFDerivAt
  have hev := riverOverflow_eventuallyEq hx0 hx1 hx3 hx4 hdz
  have hsum : HasFDerivAt (fun y : Fin 8 → ℝ ↦ (y 2 - y 6 - y 7) + riverFactor y)
      ((p 2 - p 6 - p 7) + fderiv ℝ riverFactor x) x :=
    hlin.add
      ((contDiffAt_riverFactor hx0 hx1 hx3 hx4 hdz).differentiableAt (by norm_num)).hasFDerivAt
  have hev' : riverOverflow =ᶠ[𝓝 x] fun y : Fin 8 → ℝ ↦ (y 2 - y 6 - y 7) + riverFactor y :=
    hev.mono fun y hy ↦ by rw [hy]; ring
  rw [partialDeriv_apply, hev'.fderiv_eq, hsum.fderiv, add_apply, ← partialDeriv_apply,
    partialDeriv_riverFactor k hx0 hx1 hx3 hx4 hdz]
  fin_cases k <;> simp [p, riverConstDeriv]

private lemma riverExponent_nonneg_of_mem {k : Fin 8} (hk : k ∈ riverPosSet) :
    0 ≤ riverExponent k := by
  fin_cases k <;> simp_all [riverPosSet, riverExponent] <;> norm_num

private lemma riverExponent_nonpos_of_notMem {k : Fin 8} (hk : k ∉ riverPosSet) :
    riverExponent k ≤ 0 := by
  fin_cases k <;> simp_all [riverPosSet, riverExponent] <;> norm_num

private lemma partialDeriv_riverOverflow_sign {x : Fin 8 → ℝ} (k : Fin 8)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx3 : 0 < x 3) (hx4 : 0 < x 4) (hdz : 0 < x 5 - x 2) :
    (k ∈ riverPosSet → 0 < partialDeriv k riverOverflow x) ∧
      (k ∉ riverPosSet → partialDeriv k riverOverflow x < 0) := by
  rw [partialDeriv_riverOverflow k hx0 hx1 hx3 hx4 hdz]
  have hF := riverFactor_pos hx0 hx1 hx3 hx4 hdz
  have hG := riverGap_pos k hx0 hx1 hx3 hx4 hdz
  fin_cases k <;> simp only [riverConstDeriv, riverExponent, mem_riverPosSet_iff]
  · exact ⟨fun _ ↦ by positivity, fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ by positivity, fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (mul_nonneg (by norm_num) hF.le) hG.le), fun h ↦ by simp at h⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by
      rw [zero_add, neg_mul, neg_div, neg_lt_zero]; positivity⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by
      rw [zero_add, neg_mul, neg_div, neg_lt_zero]; positivity⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by
      rw [zero_add, neg_mul, neg_div, neg_lt_zero]; positivity⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by norm_num⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ by norm_num⟩

private lemma mixedPartial_riverOverflow_sign {x : Fin 8 → ℝ} {i j : Fin 8} (hij : i ≠ j)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx3 : 0 < x 3) (hx4 : 0 < x 4) (hdz : 0 < x 5 - x 2) :
    ((i ∈ riverPosSet ↔ j ∈ riverPosSet) → 0 ≤ mixedPartial i j riverOverflow x) ∧
      ((i ∈ riverPosSet ↔ j ∉ riverPosSet) → mixedPartial i j riverOverflow x ≤ 0) := by
  let U : Set (Fin 8 → ℝ) :=
    {y | 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 3 ∧ 0 < y 4 ∧ 0 < y 5 - y 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        ((isOpen_lt continuous_const (continuous_apply 3)).inter
          ((isOpen_lt continuous_const (continuous_apply 4)).inter
            (isOpen_lt continuous_const ((continuous_apply 5).sub (continuous_apply 2))))))
  have hev_pd : partialDeriv j riverOverflow =ᶠ[𝓝 x]
      fun y ↦ riverConstDeriv j + (riverExponent j * riverFactor y) * (riverGap y j)⁻¹ := by
    filter_upwards [hU_open.mem_nhds ⟨hx0, hx1, hx3, hx4, hdz⟩] with y hy
    rw [partialDeriv_riverOverflow j hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2, div_eq_mul_inv]
  let p := fun r : Fin 8 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 8) (φ := fun _ ↦ ℝ) r
  let gapLin (k : Fin 8) : (Fin 8 → ℝ) →L[ℝ] ℝ :=
    match k with
    | 0 => p 0
    | 1 => p 1
    | 2 => p 5 - p 2
    | 3 => p 3
    | 4 => p 4
    | 5 => p 5 - p 2
    | 6 => 0
    | 7 => 0
  have hF_diff : HasFDerivAt riverFactor (fderiv ℝ riverFactor x) x :=
    ((contDiffAt_riverFactor hx0 hx1 hx3 hx4 hdz).differentiableAt (by norm_num)).hasFDerivAt
  have hG_diff : HasFDerivAt (fun y : Fin 8 → ℝ ↦ riverGap y j) (gapLin j) x := by
    fin_cases j <;> dsimp only [riverGap, gapLin]
    · exact (p 0).hasFDerivAt
    · exact (p 1).hasFDerivAt
    · exact (p 5).hasFDerivAt.sub (p 2).hasFDerivAt
    · exact (p 3).hasFDerivAt
    · exact (p 4).hasFDerivAt
    · exact (p 5).hasFDerivAt.sub (p 2).hasFDerivAt
    · exact hasFDerivAt_const (1 : ℝ) x
    · exact hasFDerivAt_const (1 : ℝ) x
  have hG_pos := riverGap_pos j hx0 hx1 hx3 hx4 hdz
  have hG_inv := (hasDerivAt_inv hG_pos.ne').comp_hasFDerivAt x hG_diff
  have hprod := (hF_diff.const_mul (riverExponent j)).mul hG_inv
  have hsum := hprod.const_add (riverConstDeriv j)
  have hsum_eq : fderiv ℝ
      (fun y ↦ riverConstDeriv j + (riverExponent j * riverFactor y) * (riverGap y j)⁻¹) x =
      _ := hsum.fderiv
  have hF_pos := riverFactor_pos hx0 hx1 hx3 hx4 hdz
  have hGi_pos := riverGap_pos i hx0 hx1 hx3 hx4 hdz
  have hmp_eq : mixedPartial i j riverOverflow x =
      riverFactor x *
        (riverExponent j * (riverExponent i * riverGap x j -
          riverGap x i * gapLin j (Pi.single i 1))) /
        (riverGap x i * riverGap x j ^ 2) := by
    rw [mixedPartial_apply, hev_pd.fderiv_eq, hsum_eq]
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply,
      ← partialDeriv_apply, partialDeriv_riverFactor i hx0 hx1 hx3 hx4 hdz]
    field_simp [hGi_pos.ne', hG_pos.ne']
    ring
  have hg_eq : gapLin j (Pi.single i (1 : ℝ)) =
      if i = 2 ∧ j = 5 then -1 else if i = 5 ∧ j = 2 then 1 else 0 := by
    fin_cases j <;> simp only [gapLin, sub_apply, zero_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, p]
    · have hne : (0 : Fin 8) ≠ i := hij.symm; simp [hne]
    · have hne : (1 : Fin 8) ≠ i := hij.symm; simp [hne]
    · fin_cases i <;> first | exact absurd rfl hij | simp
    · have hne : (3 : Fin 8) ≠ i := hij.symm; simp [hne]
    · have hne : (4 : Fin 8) ≠ i := hij.symm; simp [hne]
    · fin_cases i <;> first | exact absurd rfl hij | simp
    · simp
    · simp
  rw [hmp_eq, hg_eq]
  have hden : 0 < riverGap x i * riverGap x j ^ 2 := by positivity
  by_cases h25 : i = 2 ∧ j = 5
  · rcases h25 with ⟨rfl, rfl⟩
    refine ⟨fun h ↦ absurd h (by simp [riverPosSet]), fun _ ↦ ?_⟩
    simp only [and_self, ↓reduceIte]
    have hnum : riverExponent 5 * (riverExponent 2 * riverGap x 5 - riverGap x 2 * (-1)) ≤ 0 := by
      simp only [riverExponent, riverGap]; linarith
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hF_pos.le hnum) hden.le
  · by_cases h52 : i = 5 ∧ j = 2
    · rcases h52 with ⟨rfl, rfl⟩
      refine ⟨fun h ↦ absurd h (by simp [riverPosSet]), fun _ ↦ ?_⟩
      simp only [h25, ↓reduceIte, and_self]
      have hnum : riverExponent 2 * (riverExponent 5 * riverGap x 2 - riverGap x 5 * 1) ≤ 0 := by
        simp only [riverExponent, riverGap]; linarith
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hF_pos.le hnum) hden.le
    · simp only [h25, ↓reduceIte, h52]
      have hfac : riverExponent j * (riverExponent i * riverGap x j - riverGap x i * 0) =
          (riverExponent i * riverExponent j) * riverGap x j := by ring
      rw [hfac]
      refine ⟨fun hsame ↦ ?_, fun hopp ↦ ?_⟩
      · have hexp : 0 ≤ riverExponent i * riverExponent j := by
          by_cases hi : i ∈ riverPosSet
          · exact mul_nonneg (riverExponent_nonneg_of_mem hi)
              (riverExponent_nonneg_of_mem (hsame.mp hi))
          · exact mul_nonneg_of_nonpos_of_nonpos (riverExponent_nonpos_of_notMem hi)
              (riverExponent_nonpos_of_notMem fun hj ↦ hi (hsame.mpr hj))
        exact div_nonneg (mul_nonneg hF_pos.le (mul_nonneg hexp hG_pos.le)) hden.le
      · have hexp : riverExponent i * riverExponent j ≤ 0 := by
          by_cases hi : i ∈ riverPosSet
          · exact mul_nonpos_of_nonneg_of_nonpos (riverExponent_nonneg_of_mem hi)
              (riverExponent_nonpos_of_notMem (hopp.mp hi))
          · have hj : j ∈ riverPosSet := by_contra fun hnj ↦ hi (hopp.mpr hnj)
            exact mul_nonpos_of_nonpos_of_nonneg (riverExponent_nonpos_of_notMem hi)
              (riverExponent_nonneg_of_mem hj)
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hF_pos.le (mul_nonpos_of_nonpos_of_nonneg hexp hG_pos.le))
          hden.le

private lemma river_box_pos {a b : Fin 8 → ℝ}
    (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha3 : 0 < a 3) (ha4 : 0 < a 4) (hdz : b 2 < a 5)
    {x : Fin 8 → ℝ} (hx : x ∈ box a b) :
    0 < x 0 ∧ 0 < x 1 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 - x 2 := by
  rw [mem_box_iff] at hx
  exact ⟨ha0.trans_le (hx 0).1, ha1.trans_le (hx 1).1, ha3.trans_le (hx 3).1,
    ha4.trans_le (hx 4).1, by linarith [(hx 2).2, (hx 5).1]⟩

/-- **Subsection 4.1 (compatibility of `riverOverflow`)**: on any box `box a b` satisfying the
physical positivity assumptions `0 < a 0`, `0 < a 1`, `0 < a 3`, `0 < a 4`, and `b 2 < a 5` (i.e.,
`Q, L, B, K_s > 0` and `Z_m > Z_ν`), `riverOverflow` is `C^2` and compatible with respect to
`riverPosSet = {0, 1, 2}` (`{Q, L, Z_ν}`). -/
theorem isCompatibleWrt_riverOverflow {a b : Fin 8 → ℝ}
    (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha3 : 0 < a 3) (ha4 : 0 < a 4) (hdz : b 2 < a 5) :
    IsCompatibleWrt a b riverPosSet riverOverflow := by
  rw [isCompatibleWrt_iff, isC2OnBox_iff]
  refine ⟨fun x hx ↦ ?_, fun i j hij x hx ↦ ?_⟩
  · obtain ⟨hx0, hx1, hx3, hx4, hx52⟩ := river_box_pos ha0 ha1 ha3 ha4 hdz hx
    have hc_fac := contDiffAt_riverFactor hx0 hx1 hx3 hx4 hx52
    have hc_sum : ContDiffAt ℝ 2 (fun y : Fin 8 → ℝ ↦ y 2 + riverFactor y - y 6 - y 7) x :=
      (((contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) 2).contDiffAt.add hc_fac).sub
        (contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) 6).contDiffAt).sub
        (contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) 7).contDiffAt
    exact hc_sum.congr_of_eventuallyEq (riverOverflow_eventuallyEq hx0 hx1 hx3 hx4 hx52)
  · obtain ⟨hx0, hx1, hx3, hx4, hx52⟩ := river_box_pos ha0 ha1 ha3 ha4 hdz hx
    exact mixedPartial_riverOverflow_sign hij hx0 hx1 hx3 hx4 hx52

/-- **Subsection 4.1 (strict coordinate monotonicity of `riverOverflow`)**: on any box `box a b`
satisfying `0 < a 0`, `0 < a 1`, `0 < a 3`, `0 < a 4`, and `b 2 < a 5`, `riverOverflow` is
strictly increasing in `(Q, L, Z_ν)` (`riverPosSet`) and strictly decreasing in `(B, K_s, Z_m,
H_d, C_b)`. -/
theorem isCoordStrictMonoWrt_riverOverflow {a b : Fin 8 → ℝ}
    (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha3 : 0 < a 3) (ha4 : 0 < a 4) (hdz : b 2 < a 5) :
    IsCoordStrictMonoWrt a b riverPosSet riverOverflow := by
  rw [isCoordStrictMonoWrt_iff]
  intro j
  have hslice_deriv : ∀ {x : Fin 8 → ℝ}, x ∈ box a b →
      ∀ t ∈ Set.Icc (a j) (b j),
        HasDerivAt (fun s : ℝ ↦ riverOverflow (Function.update x j s))
          (partialDeriv j riverOverflow (Function.update x j t)) t := by
    intro x hx t ht
    let z : Fin 8 → ℝ := Function.update x j t
    have hz_box : z ∈ box a b := by
      rw [mem_box_iff] at hx ⊢
      intro k; by_cases hk : k = j
      · subst hk; simpa [z] using ht
      · simp [z, Function.update_of_ne hk, hx k]
    obtain ⟨hz0, hz1, hz3, hz4, hz52⟩ := river_box_pos ha0 ha1 ha3 ha4 hdz hz_box
    have hdiff_z : DifferentiableAt ℝ riverOverflow z := by
      have hc_sum : ContDiffAt ℝ 2 (fun y : Fin 8 → ℝ ↦ y 2 + riverFactor y - y 6 - y 7) z :=
        (((contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) 2).contDiffAt.add
          (contDiffAt_riverFactor hz0 hz1 hz3 hz4 hz52)).sub
          (contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) 6).contDiffAt).sub
          (contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) 7).contDiffAt
      exact (hc_sum.congr_of_eventuallyEq
        (riverOverflow_eventuallyEq hz0 hz1 hz3 hz4 hz52)).differentiableAt (by norm_num)
    have hupd_eq : (fun s : ℝ ↦ Function.update x j s) =
        fun s r ↦ if r = j then s else x r := by
      ext s r; simp [Function.update_apply]
    have hupd_deriv : HasDerivAt (fun s : ℝ ↦ Function.update x j s) (Pi.single j (1 : ℝ)) t := by
      rw [hupd_eq, hasDerivAt_pi]
      intro r; by_cases hr : r = j
      · subst hr; simp only [↓reduceIte, Pi.single_eq_same]; exact hasDerivAt_id t
      · simp only [hr, ↓reduceIte, Pi.single_eq_of_ne hr]; exact hasDerivAt_const t (x r)
    rw [partialDeriv_apply]
    exact hdiff_z.hasFDerivAt.comp_hasDerivAt t hupd_deriv
  refine ⟨fun hj x hx y hy hother hlt ↦ ?_, fun hnj x hx y hy hother hlt ↦ ?_⟩
  · have hy_eq : y = Function.update x j (y j) := funext fun r ↦ by
      by_cases hr : r = j
      · subst hr; simp
      · simp [Function.update_of_ne hr, hother r hr]
    have hx_eq : x = Function.update x j (x j) := (Function.update_eq_self j x).symm
    have hcont : ContinuousOn (fun s ↦ riverOverflow (Function.update x j s))
        (Set.Icc (a j) (b j)) := fun t ht ↦
      (hslice_deriv hx t ht).continuousAt.continuousWithinAt
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc (a j) (b j)) hcont fun t ht ↦ by
      have ht_icc : t ∈ Set.Icc (a j) (b j) := interior_subset ht
      rw [(hslice_deriv hx t ht_icc).deriv]
      have hz_box : Function.update x j t ∈ box a b := by
        rw [mem_box_iff] at hx ⊢
        intro k; by_cases hk : k = j
        · subst hk; simpa using ht_icc
        · simp [Function.update_of_ne hk, hx k]
      obtain ⟨hz0, hz1, hz3, hz4, hz52⟩ := river_box_pos ha0 ha1 ha3 ha4 hdz hz_box
      exact (partialDeriv_riverOverflow_sign j hz0 hz1 hz3 hz4 hz52).1 hj
    rw [hx_eq, hy_eq]
    exact hmono (mem_box_iff.mp hx j) (mem_box_iff.mp hy j) hlt
  · have hy_eq : y = Function.update x j (y j) := funext fun r ↦ by
      by_cases hr : r = j
      · subst hr; simp
      · simp [Function.update_of_ne hr, hother r hr]
    have hx_eq : x = Function.update x j (x j) := (Function.update_eq_self j x).symm
    have hcont : ContinuousOn (fun s ↦ riverOverflow (Function.update x j s))
        (Set.Icc (a j) (b j)) := fun t ht ↦
      (hslice_deriv hx t ht).continuousAt.continuousWithinAt
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc (a j) (b j)) hcont fun t ht ↦ by
      have ht_icc : t ∈ Set.Icc (a j) (b j) := interior_subset ht
      rw [(hslice_deriv hx t ht_icc).deriv]
      have hz_box : Function.update x j t ∈ box a b := by
        rw [mem_box_iff] at hx ⊢
        intro k; by_cases hk : k = j
        · subst hk; simpa using ht_icc
        · simp [Function.update_of_ne hk, hx k]
      obtain ⟨hz0, hz1, hz3, hz4, hz52⟩ := river_box_pos ha0 ha1 ha3 ha4 hdz hz_box
      exact (partialDeriv_riverOverflow_sign j hz0 hz1 hz3 hz4 hz52).2 hnj
    rw [hx_eq, hy_eq]
    exact hanti (mem_box_iff.mp hx j) (mem_box_iff.mp hy j) hlt

private lemma isCoordMonotoneWrt_riverOverflow {a b : Fin 8 → ℝ}
    (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha3 : 0 < a 3) (ha4 : 0 < a 4) (hdz : b 2 < a 5) :
    IsCoordMonotoneWrt a b riverPosSet riverOverflow := by
  have hs := isCoordStrictMonoWrt_riverOverflow ha0 ha1 ha3 ha4 hdz
  rw [isCoordMonotoneWrt_iff]
  intro j
  refine ⟨fun hj x hx y hy hother hle ↦ ?_, fun hnj x hx y hy hother hle ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with heq | hlt
    · rw [show x = y from funext fun k ↦ if hk : k = j then hk ▸ heq else hother k hk]
    · exact ((isCoordStrictMonoWrt_iff.mp hs j).1 hj x hx y hy hother hlt).le
  · rcases eq_or_lt_of_le hle with heq | hlt
    · rw [show x = y from funext fun k ↦ if hk : k = j then hk ▸ heq else hother k hk]
    · exact ((isCoordStrictMonoWrt_iff.mp hs j).2 hnj x hx y hy hother hlt).le

private lemma measurable_riverOverflow : Measurable riverOverflow := by
  have heq : riverOverflow = fun x : Fin 8 → ℝ ↦
      x 2 + (x 0 / (x 3 * x 4 * Real.sqrt ((x 5 - x 2) / x 1))) ^ (3 / 5 : ℝ) - x 6 - x 7 :=
    funext riverOverflow_apply
  rw [heq]
  have hsqrt : Measurable (fun x : Fin 8 → ℝ ↦ Real.sqrt ((x 5 - x 2) / x 1)) :=
    (((measurable_pi_apply 5).sub (measurable_pi_apply 2)).div (measurable_pi_apply 1)).sqrt
  have hpow : Measurable (fun x : Fin 8 → ℝ ↦
      (x 0 / (x 3 * x 4 * Real.sqrt ((x 5 - x 2) / x 1))) ^ (3 / 5 : ℝ)) :=
    ((measurable_pi_apply 0).div
      (((measurable_pi_apply 3).mul (measurable_pi_apply 4)).mul hsqrt)).pow_const (3 / 5 : ℝ)
  exact (((measurable_pi_apply 2).add hpow).sub (measurable_pi_apply 6)).sub
    (measurable_pi_apply 7)

/-! ### 3. Optimality, uniqueness, quantile directions, and intended-domain witness -/

/-- **Subsection 4.1 (optimality for maximal river overflow)**: under the physical positivity
conditions on `box a b` and bounded spectral function `α`, `sComonotoneCoupling riverPosSet μ`
maximizes `maxSpectralRisk α riverOverflow μ`. -/
theorem isOptimalRiskCoupling_riverOverflow {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {a b : Fin 8 → ℝ} (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha3 : 0 < a 3) (ha4 : 0 < a 4)
    (hdz : b 2 < a 5) {μ : Fin 8 → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    IsOptimalRiskCoupling α riverOverflow μ (sComonotoneCoupling riverPosSet μ) :=
  isOptimalRiskCoupling_sComonotoneCoupling hα
    (isCompatibleWrt_riverOverflow ha0 ha1 ha3 ha4 hdz)
    (isCoordMonotoneWrt_riverOverflow ha0 ha1 ha3 ha4 hdz)
    measurable_riverOverflow hsupp

/-- **Subsection 4.1 (explicit maximal risk formula for `riverOverflow`)**: under the hypotheses
of `isOptimalRiskCoupling_riverOverflow`, `maxSpectralRisk α riverOverflow μ` equals the quantile
integral `∫ m in Set.Ioo 0 1, α m * riverOverflow (fun j ↦ comonotoneCoord riverPosSet μ j m)`.
-/
theorem maxSpectralRisk_riverOverflow_eq_integral {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {a b : Fin 8 → ℝ} (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha3 : 0 < a 3) (ha4 : 0 < a 4)
    (hdz : b 2 < a 5) {μ : Fin 8 → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    maxSpectralRisk α riverOverflow μ =
      ∫ m in Set.Ioo (0 : ℝ) 1,
        α m * riverOverflow (fun j ↦ comonotoneCoord riverPosSet μ j m) :=
  maxSpectralRisk_eq_integral_comonotone hα
    (isCompatibleWrt_riverOverflow ha0 ha1 ha3 ha4 hdz)
    (isCoordMonotoneWrt_riverOverflow ha0 ha1 ha3 ha4 hdz)
    measurable_riverOverflow hsupp

/-- **Subsection 4.1 (active-tail uniqueness for absolutely continuous marginals)**: when
`spectralMeasure α` has no positive atoms and each marginal `μ j` is absolutely continuous with
respect to Lebesgue measure, every optimal coupling of `riverOverflow` agrees with
`sComonotoneCoupling riverPosSet μ` on `activeTailBox riverPosSet μ a b q₀`. -/
theorem restrict_activeTailBox_riverOverflow_eq {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    (hno_atom : ∀ c > 0, spectralMeasure α {c} = 0)
    {a b : Fin 8 → ℝ} (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha3 : 0 < a 3) (ha4 : 0 < a 4)
    (hdz : b 2 < a 5) {μ : Fin 8 → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hμ_ac : ∀ j, μ j ≪ volume) (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1)
    {γ : Measure (Fin 8 → ℝ)} (hopt : IsOptimalRiskCoupling α riverOverflow μ γ) :
    γ.restrict (activeTailBox riverPosSet μ a b (spectralMeasure α {0}).toReal) =
      (sComonotoneCoupling riverPosSet μ).restrict
        (activeTailBox riverPosSet μ a b (spectralMeasure α {0}).toReal) :=
  restrict_activeTailBox_eq_of_isOptimalRiskCoupling hα hno_atom
    (isCompatibleWrt_riverOverflow ha0 ha1 ha3 ha4 hdz)
    (isCoordStrictMonoWrt_riverOverflow ha0 ha1 ha3 ha4 hdz)
    measurable_riverOverflow hsupp
    (fun j _ _ ↦ hμ_ac j (measure_singleton _)) hopt

/-- **Subsection 4.1 (global uniqueness when `spectralMeasure α {0} = 0`)**: when `spectralMeasure
α` is atomless (so `α > 0` Lebesgue-a.e. and `spectralMeasure α` has no positive atoms),
`sComonotoneCoupling riverPosSet μ` is the unique optimal risk coupling for `riverOverflow`. -/
theorem eq_sComonotoneCoupling_riverOverflow_of_isOptimalRiskCoupling {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) (hno_atom : ∀ c > 0, spectralMeasure α {c} = 0)
    (hzero_atom : spectralMeasure α {0} = 0)
    {a b : Fin 8 → ℝ} (ha0 : 0 < a 0) (ha1 : 0 < a 1) (ha3 : 0 < a 3) (ha4 : 0 < a 4)
    (hdz : b 2 < a 5) {μ : Fin 8 → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) {γ : Measure (Fin 8 → ℝ)}
    (hopt : IsOptimalRiskCoupling α riverOverflow μ γ) :
    γ = sComonotoneCoupling riverPosSet μ :=
  eq_sComonotoneCoupling_of_isOptimalRiskCoupling hα hno_atom hzero_atom
    (isCompatibleWrt_riverOverflow ha0 ha1 ha3 ha4 hdz)
    (isCoordStrictMonoWrt_riverOverflow ha0 ha1 ha3 ha4 hdz)
    measurable_riverOverflow hsupp hopt

/-- **Subsection 4.1 (monotone increasing quantile branches)**: the coordinates `0, 1, 2`
(`Q, L, Z_ν`) in `comonotoneCoord riverPosSet μ` are monotone nondecreasing on `(0, 1)`. -/
theorem monotoneOn_comonotoneCoord_riverPos (μ : Fin 8 → Measure ℝ) {i : Fin 8}
    (hi : i ∈ riverPosSet) :
    MonotoneOn (comonotoneCoord riverPosSet μ i) (Set.Ioo (0 : ℝ) 1) := by
  intro m₁ hm₁ m₂ hm₂ hle
  rw [comonotoneCoord_of_mem hi, comonotoneCoord_of_mem hi]
  exact (μ i).monotoneOn_quantile hm₁ hm₂ hle

/-- **Subsection 4.1 (monotone decreasing quantile branches)**: the coordinates `3, 4, 5, 6, 7`
(`B, K_s, Z_m, H_d, C_b`) in `comonotoneCoord riverPosSet μ` are antitone (nonincreasing) on
`(0, 1)`. -/
theorem antitoneOn_comonotoneCoord_riverNeg (μ : Fin 8 → Measure ℝ) {i : Fin 8}
    (hi : i ∉ riverPosSet) :
    AntitoneOn (comonotoneCoord riverPosSet μ i) (Set.Ioo (0 : ℝ) 1) := by
  intro m₁ hm₁ m₂ hm₂ hle
  rw [comonotoneCoord_of_notMem hi, comonotoneCoord_of_notMem hi]
  exact (μ i).monotoneOn_quantile ⟨sub_pos.mpr hm₂.2, sub_lt_self 1 hm₂.1⟩
    ⟨sub_pos.mpr hm₁.2, sub_lt_self 1 hm₁.1⟩ (by linarith)

/-- **Explicit intended-domain witness for Subsection 4.1**: with positive physical intervals
`Q, L, B, K_s ∈ [1, 2]`, `Z_ν ∈ [0, 1]`, `Z_m ∈ [2, 3]`, `H_d, C_b ∈ [0, 1]`, uniform
marginals, and linear spectrum `α m = 1 / 2 + m`, all hypotheses of the river-overflow optimality,
uniqueness, and signed monotonicity theorems hold jointly. -/
theorem exists_riverOverflow_witness :
    let a : Fin 8 → ℝ := ![1, 1, 0, 1, 1, 2, 0, 0]
    let b : Fin 8 → ℝ := ![2, 2, 1, 2, 2, 3, 1, 1]
    let μ : Fin 8 → Measure ℝ := fun j ↦ volume.restrict (Set.Icc (a j) (b j))
    let α : ℝ → ℝ := fun m ↦ 1 / 2 + m
    IsNormalizedBoundedSpectrum α ∧
      (∀ j, IsProbabilityMeasure (μ j)) ∧ (∀ j, μ j ≪ volume) ∧
      (∀ j, μ j (Set.Icc (a j) (b j)) = 1) ∧
      IsCompatibleWrt a b riverPosSet riverOverflow ∧
      IsCoordStrictMonoWrt a b riverPosSet riverOverflow ∧
      (∃! γ, IsOptimalRiskCoupling α riverOverflow μ γ) ∧
      (∀ i ∈ riverPosSet, MonotoneOn (comonotoneCoord riverPosSet μ i) (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ i ∉ riverPosSet, AntitoneOn (comonotoneCoord riverPosSet μ i) (Set.Ioo (0 : ℝ) 1)) := by
  intro a b μ α
  have hα_norm : IsNormalizedBoundedSpectrum α := by
    refine isNormalizedBoundedSpectrum_iff.mpr ⟨isBoundedSpectralFunction_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro m hm; dsimp [α]; linarith [hm.1]
    · intro m₁ _ m₂ _ hle; dsimp [α]; linarith
    · have heq : ∫ m in Set.Ioo (0 : ℝ) 1, α m =
          ∫ m in (0 : ℝ)..1, (fun _ : ℝ ↦ (1 / 2 : ℝ)) m + id m := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]; rfl
      rw [heq, intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_id : Continuous (fun m : ℝ ↦ m)).intervalIntegrable 0 1)]
      simp [integral_id]; norm_num
  have hα_bdd := (isNormalizedBoundedSpectrum_iff.mp hα_norm).1
  have hα_m : Measurable α := (continuous_const.add continuous_id).measurable
  have hno_atom : ∀ c : ℝ, spectralMeasure α {c} = 0 := fun c ↦ by
    rw [spectralMeasure_def, Measure.map_apply hα_m (measurableSet_singleton c)]
    have hpre : α ⁻¹' {c} ∩ Set.Ioo (0 : ℝ) 1 ⊆ {c - 1 / 2} := fun m ⟨hm1, _⟩ ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hm1
      rw [Set.mem_singleton_iff]; dsimp [α] at hm1; linarith
    rw [Measure.restrict_apply ((measurableSet_singleton c).preimage hα_m)]
    exact measure_mono_null hpre (measure_singleton _)
  have hvol_j : ∀ j : Fin 8, (volume : Measure ℝ) (Set.Icc (a j) (b j)) = 1 := fun j ↦ by
    fin_cases j <;> simp [a, b, Real.volume_Icc] <;> norm_num
  have hprob_μ : ∀ j : Fin 8, IsProbabilityMeasure (μ j) := fun j ↦
    ⟨by dsimp [μ]; rw [Measure.restrict_apply_univ, hvol_j j]⟩
  have hμ_ac : ∀ j : Fin 8, μ j ≪ volume := fun _ ↦ Measure.restrict_le_self.absolutelyContinuous
  have hsupp : ∀ j : Fin 8, μ j (Set.Icc (a j) (b j)) = 1 := fun j ↦ by
    dsimp [μ]; rw [Measure.restrict_apply_self, hvol_j j]
  have ha0 : 0 < a 0 := by norm_num [a]
  have ha1 : 0 < a 1 := by norm_num [a]
  have ha3 : 0 < a 3 := by norm_num [a]
  have ha4 : 0 < a 4 := by norm_num [a]
  have hdz : b 2 < a 5 := by norm_num [a, b]
  have hopt := isOptimalRiskCoupling_riverOverflow hα_bdd ha0 ha1 ha3 ha4 hdz hsupp
  refine ⟨hα_norm, hprob_μ, hμ_ac, hsupp,
    isCompatibleWrt_riverOverflow ha0 ha1 ha3 ha4 hdz,
    isCoordStrictMonoWrt_riverOverflow ha0 ha1 ha3 ha4 hdz,
    ⟨sComonotoneCoupling riverPosSet μ, hopt, fun γ hγ ↦
      eq_sComonotoneCoupling_riverOverflow_of_isOptimalRiskCoupling hα_bdd
        (fun c _ ↦ hno_atom c) (hno_atom 0) ha0 ha1 ha3 ha4 hdz hsupp hγ⟩,
    fun i hi ↦ monotoneOn_comonotoneCoord_riverPos μ hi,
    fun i hi ↦ antitoneOn_comonotoneCoord_riverNeg μ hi⟩

end Papers.arxiv_2211_07694
