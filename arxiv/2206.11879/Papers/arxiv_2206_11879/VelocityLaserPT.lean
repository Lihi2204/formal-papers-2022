/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikashkali Midya, "Topological directed
   amplification", arXiv:2206.11879 (v2), https://arxiv.org/abs/2206.11879, DOI:
   https://doi.org/10.1103/PhysRevA.106.053513. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Papers.arxiv_2206_11879.Defs

import PaperLib.Analysis.Matrix.NumericalRange
import PaperLib.Analysis.Matrix.TransientGrowth.Basic
import PaperLib.Analysis.Toeplitz.Tridiagonal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Group Velocity, Nonlinear Laser Array, and Passive PT Lattice (`arXiv:2206.11879v2`)

Formalization of Sections V, VI, and VII of Bikashkali Midya, *Topological directed amplification*
(`arXiv:2206.11879v2`, Physical Review A 106, 053513, 2022), verified entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section V (Group velocity & transient time)**: complex derivative of `pbcCurve`, identity
   `(deriv (pbcCurve g γ) k).re = groupVelocity k g`, sign intervals for `γ = 0` and
   `0 < γ < 2 * Real.sinh g`, sharp speed bound `|v(k, g)| ≤ |v(π/2, g)| = 2 * cosh |g|`, and
   positivity, monotonicity in `|g|`, and vanishing limit of `transientTime N g`.
2. **Section VI (Saturable nonlinear laser array)**: smoothness of `laserRhs`, gauge-weighted
   energy `gaugeWeightedEnergy` and its exact derivative along trajectories via the Hermitian
   reciprocal hopping cancellation, global forward existence, uniqueness, and uniform trapping
   bound for `γ > 0`, zero-gain linear propagator reduction (`Γ = 0`), gauge transformation to the
   reciprocal `g = 0` ODE with rescaled saturation, and exact nonlinear right-edge-pumped gauge
   correspondence with exponential left-edge and total-power enhancement.
3. **Section VII (Passive PT-symmetric reciprocal lattice)**: explicit commutator `(0, 1)` entry
   `4 * i * κ * γ`, nonnormality for `2 ≤ N`, `κ ≠ 0`, `γ ≠ 0`, exact Hermitian part of
   `-i • ptLattice`, vanishing numerical ordinate `ω(H_{PT}) = 0`, two-sided power envelope
   `e^{t α(H_{PT})} ≤ ‖exp(-i t H_{PT})‖ ≤ 1`, and the parity dichotomy between strict stability
   `α(H_{PT}) < 0` for even `N ≥ 2` and a persistent zero mode `0 ∈ σ(H_{PT})` (`α(H_{PT}) = 0`)
   for every odd `N = 2 * m + 1`.

## Main declarations

- `Papers.arxiv_2206_11879.hasDerivAt_pbcCurve`, `re_deriv_pbcCurve`,
  `pbcCurve_im_pos_iff_of_lt_two_sinh`, `abs_groupVelocity_pi_div_two`, `abs_groupVelocity_le`,
  `transientTime_pos`, `transientTime_anti_abs_g`, `tendsto_transientTime_atTop`.
- `Papers.arxiv_2206_11879.contDiff_laserRhs`, `gaugeWeightedEnergy`,
  `hasDerivWithinAt_gaugeWeightedEnergy`, `hasDerivAt_gaugeWeightedEnergy`,
  `existsUnique_globalForward_laserRhs`, `eqOn_propagator_of_laserRhs_zero_gain`,
  `hasDerivWithinAt_laserRhs_iff_rescaled`, `nonlinear_rightEdge_eigen_iff`,
  `norm_sq_apply_zero_eq_exp_mul_rightEdgeGauge`.
- `Papers.arxiv_2206_11879.ptLattice_commutator_conjTranspose_apply_zero_one`,
  `not_isStarNormal_ptLattice`, `numericalOrdinate_ptLattice`,
  `exp_smul_spectralOrdinate_le_maxPower_ptLattice_le_one`,
  `spectralOrdinate_ptLattice_lt_zero_of_even`, `zero_mem_spectrum_ptLattice_of_odd`,
  `erratum_spectralOrdinate_ptLattice_odd`.

## Source correspondence

- `manuscript.tex` (`arXiv:2206.11879v2`):
  - Sec. V, Eq.: `hasDerivAt_pbcCurve` through `tendsto_transientTime_atTop`.
  - Sec. VI, Eq. (`228`): `contDiff_laserRhs` through `norm_sq_rightEdgeGauge_bounds`.
  - Sec. VII: `ptLattice_commutator_conjTranspose_apply_zero_one` through
    `erratum_spectralOrdinate_ptLattice_odd`.

## Formalization Notes

- Sec. VII claims unconditionally that `α(H_{PT}) < 0` for the passive PT lattice `H_{PT}`:
  `zero_mem_spectrum_ptLattice_of_odd` and `erratum_spectralOrdinate_ptLattice_odd` exhibit an
  explicit zero-eigenvalue eigenvector on every odd-length lattice `N = 2 * m + 1`, giving
  `α(H_{PT}) = 0` for all `κ ∈ ℝ` and `γ ≥ 0`. Strict inequality `α(H_{PT}) < 0` holds under
  `Even N`, `2 ≤ N`, `κ ≠ 0`, and `0 < γ` (`spectralOrdinate_ptLattice_lt_zero_of_even`).
-/

public section

noncomputable section

open Filter Matrix NormedSpace Set
open scoped ContDiff InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2206_11879

/-! ### Section V: Group Velocity and Transient Time -/

private lemma sin_neg_of_mem_Ioo_pi_two_pi {k : ℝ} (hk : k ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    Real.sin k < 0 := by
  have hsub : k - Real.pi ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr hk.1, by linarith [hk.2]⟩
  have hpos : 0 < Real.sin (k - Real.pi) := Real.sin_pos_of_pos_of_lt_pi hsub.1 hsub.2
  rw [show k = (k - Real.pi) + Real.pi by ring, Real.sin_add_pi]
  linarith

private lemma sin_nonpos_of_mem_Icc_pi_two_pi {k : ℝ} (hk : k ∈ Set.Icc Real.pi (2 * Real.pi)) :
    Real.sin k ≤ 0 := by
  have hsub : k - Real.pi ∈ Set.Icc 0 Real.pi := ⟨sub_nonneg.mpr hk.1, by linarith [hk.2]⟩
  have hnn : 0 ≤ Real.sin (k - Real.pi) := Real.sin_nonneg_of_nonneg_of_le_pi hsub.1 hsub.2
  rw [show k = (k - Real.pi) + Real.pi by ring, Real.sin_add_pi]
  linarith

private lemma sinh_pos_of_pos {g : ℝ} (hg : 0 < g) : 0 < Real.sinh g := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (by linarith : -g < g)]

private lemma sinh_nonneg_of_nonneg {g : ℝ} (hg : 0 ≤ g) : 0 ≤ Real.sinh g := by
  rw [Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr (by linarith : -g ≤ g)]

private lemma cosh_le_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : 0 ≤ Real.exp b - Real.exp a := sub_nonneg.mpr (Real.exp_le_exp.mpr hab)
  have h2 : 0 ≤ 1 - Real.exp (-a - b) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hid : Real.exp b + Real.exp (-b) - (Real.exp a + Real.exp (-a)) =
      (Real.exp b - Real.exp a) * (1 - Real.exp (-a - b)) := by
    rw [mul_sub, mul_one, sub_mul, ← Real.exp_add, ← Real.exp_add,
      show b + (-a - b) = -a by ring, show a + (-a - b) = -b by ring]
    ring
  linarith [mul_nonneg h1 h2]

/-- Complex derivative of the PBC Bloch dispersion `pbcCurve g γ` with respect to `k : ℝ`. -/
theorem hasDerivAt_pbcCurve (g γ k : ℝ) :
    HasDerivAt (pbcCurve g γ) (-2 * Complex.sin ((k : ℂ) - Complex.I * (g : ℂ))) k := by
  have hfn : pbcCurve g γ =
      fun x : ℝ ↦ 2 * Complex.cos ((x : ℂ) - Complex.I * (g : ℂ)) - Complex.I * (γ : ℂ) :=
    funext fun x ↦ pbcCurve_def g γ x
  rw [hfn]
  have hofReal : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) k := by
    simpa [RCLike.ofRealCLM_apply] using (RCLike.ofRealCLM (K := ℂ)).hasDerivAt (x := k)
  have harg : HasDerivAt (fun x : ℝ ↦ (x : ℂ) - Complex.I * (g : ℂ)) (1 : ℂ) k :=
    hofReal.sub_const (Complex.I * (g : ℂ))
  have hcos := (Complex.hasDerivAt_cos ((k : ℂ) - Complex.I * (g : ℂ))).comp k harg
  exact ((hcos.const_mul (2 : ℂ)).sub_const (Complex.I * (γ : ℂ))).congr_deriv (by ring)

/-- The real part of `d σ^{PBC} / dk` equals `groupVelocity k g = -2 * cosh g * sin k`. -/
theorem re_deriv_pbcCurve (k g γ : ℝ) :
    (deriv (pbcCurve g γ) k).re = groupVelocity k g := by
  have hpbc := hasDerivAt_pbcCurve g γ k
  have hre_left : HasDerivAt (fun x : ℝ ↦ (pbcCurve g γ x).re)
      (deriv (pbcCurve g γ) k).re k := by
    rw [hpbc.deriv]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt k hpbc).congr_deriv rfl
  have hfn_re : (fun x : ℝ ↦ (pbcCurve g γ x).re) = fun x : ℝ ↦ 2 * Real.cosh g * Real.cos x :=
    funext fun x ↦ pbcCurve_re g γ x
  have hre_right : HasDerivAt (fun x : ℝ ↦ 2 * Real.cosh g * Real.cos x)
      (groupVelocity k g) k := by
    rw [groupVelocity_def]
    exact ((Real.hasDerivAt_cos k).const_mul (2 * Real.cosh g)).congr_deriv (by ring)
  rw [hfn_re] at hre_left
  exact hre_left.unique hre_right

/-- Modes with `0 < k < π` have strictly negative (leftward) group velocity. -/
theorem groupVelocity_neg_of_mem_Ioo {k g : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) :
    groupVelocity k g < 0 := by
  rw [groupVelocity_def]
  have hsin : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2
  nlinarith [Real.cosh_pos g]

/-- Modes with `π < k < 2π` have strictly positive (rightward) group velocity. -/
theorem groupVelocity_pos_of_mem_Ioo {k g : ℝ} (hk : k ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    0 < groupVelocity k g := by
  rw [groupVelocity_def]
  have hsin : Real.sin k < 0 := sin_neg_of_mem_Ioo_pi_two_pi hk
  nlinarith [Real.cosh_pos g]

/-- Lossless (`γ = 0`) amplifying regime for `g > 0`: waves with `0 < k < π` are amplifying
(`Im σ^{PBC} > 0`) and propagate leftward (`v(k, g) < 0`). -/
theorem pbcCurve_im_pos_and_groupVelocity_neg {k g : ℝ} (hg : 0 < g)
    (hk : k ∈ Set.Ioo 0 Real.pi) :
    0 < (pbcCurve g 0 k).im ∧ groupVelocity k g < 0 := by
  refine ⟨?_, groupVelocity_neg_of_mem_Ioo hk⟩
  rw [pbcCurve_im, sub_zero]
  have hsinh : 0 < Real.sinh g := sinh_pos_of_pos hg
  have hsin : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2
  positivity

/-- Lossless (`γ = 0`) attenuating regime for `g > 0`: waves with `π < k < 2π` are attenuating
(`Im σ^{PBC} < 0`) and propagate rightward (`v(k, g) > 0`). -/
theorem pbcCurve_im_neg_and_groupVelocity_pos {k g : ℝ} (hg : 0 < g)
    (hk : k ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    (pbcCurve g 0 k).im < 0 ∧ 0 < groupVelocity k g := by
  refine ⟨?_, groupVelocity_pos_of_mem_Ioo hk⟩
  rw [pbcCurve_im, sub_zero]
  have hsinh : 0 < Real.sinh g := sinh_pos_of_pos hg
  have hsin : Real.sin k < 0 := sin_neg_of_mem_Ioo_pi_two_pi hk
  nlinarith

/-- Under moderate loss `0 < γ < 2 sinh g`, the amplifying modes in `(0, 2π)` are precisely the
narrower open subinterval `(arcsin(γ / (2 sinh g)), π - arcsin(γ / (2 sinh g)))` centered at
`π / 2`. -/
theorem pbcCurve_im_pos_iff_of_lt_two_sinh {k g γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_lt : γ < 2 * Real.sinh g) (hk : k ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < (pbcCurve g γ k).im ↔
      k ∈ Set.Ioo (Real.arcsin (γ / (2 * Real.sinh g)))
        (Real.pi - Real.arcsin (γ / (2 * Real.sinh g))) := by
  set r : ℝ := γ / (2 * Real.sinh g)
  set k₀ : ℝ := Real.arcsin r
  have hsinh_pos : 0 < Real.sinh g := by linarith
  have hr_pos : 0 < r := div_pos hγ_pos (by positivity)
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr hγ_lt
  have hk₀_pos : 0 < k₀ := Real.arcsin_pos.mpr hr_pos
  have hk₀_lt : k₀ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hr_lt
  have hsin_k₀ : Real.sin k₀ = r := Real.sin_arcsin (by linarith) hr_lt.le
  rw [pbcCurve_im]
  have him_iff : 0 < 2 * Real.sinh g * Real.sin k - γ ↔ r < Real.sin k := by
    rw [show r = γ / (2 * Real.sinh g) from rfl, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [him_iff]
  rcases le_or_gt Real.pi k with hpi | hpi
  · have hsin_nonpos : Real.sin k ≤ 0 := sin_nonpos_of_mem_Icc_pi_two_pi ⟨hpi, hk.2.le⟩
    refine ⟨fun hlt ↦ by linarith, fun hk_mem ↦ by linarith [hk_mem.2]⟩
  · rcases le_or_gt k (Real.pi / 2) with hk_half | hk_half
    · have hk₀_mem : k₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith, hk₀_lt.le⟩
      have hk_mem : k ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hk.1], hk_half⟩
      have hmono := Real.strictMonoOn_sin.lt_iff_lt hk₀_mem hk_mem
      rw [hsin_k₀] at hmono
      refine ⟨fun hlt ↦ ⟨hmono.mp hlt, by linarith⟩, fun hk_Ioo ↦ hmono.mpr hk_Ioo.1⟩
    · have hk'_mem : Real.pi - k ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith, by linarith⟩
      have hk₀_mem : k₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith, hk₀_lt.le⟩
      have hmono := Real.strictMonoOn_sin.lt_iff_lt hk₀_mem hk'_mem
      rw [hsin_k₀, Real.sin_pi_sub] at hmono
      refine ⟨fun hlt ↦ ⟨by linarith, by linarith [hmono.mp hlt]⟩,
        fun hk_Ioo ↦ hmono.mpr (by linarith [hk_Ioo.2])⟩

/-- Under `0 < γ < 2 sinh g`, the amplifying interval lies strictly inside `(0, π)` and always
contains the band-center mode `k = π / 2`. -/
theorem pbcCurve_im_pos_center_and_leftward {g γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_lt : γ < 2 * Real.sinh g) :
    Real.arcsin (γ / (2 * Real.sinh g)) ∈ Set.Ioo 0 (Real.pi / 2) ∧
      Set.Ioo (Real.arcsin (γ / (2 * Real.sinh g)))
        (Real.pi - Real.arcsin (γ / (2 * Real.sinh g))) ⊂ Set.Ioo 0 Real.pi ∧
      0 < (pbcCurve g γ (Real.pi / 2)).im := by
  set r : ℝ := γ / (2 * Real.sinh g)
  have hsinh_pos : 0 < Real.sinh g := by linarith
  have hk₀_pos : 0 < Real.arcsin r := Real.arcsin_pos.mpr (div_pos hγ_pos (by positivity))
  have hk₀_lt : Real.arcsin r < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one (by positivity)).mpr hγ_lt)
  refine ⟨⟨hk₀_pos, hk₀_lt⟩, ?_, ?_⟩
  · refine ⟨fun x hx ↦ ⟨hk₀_pos.trans hx.1, hx.2.trans (by linarith)⟩, fun hsub ↦ ?_⟩
    have hbad := (hsub (show Real.arcsin r / 2 ∈ Set.Ioo 0 Real.pi from
      ⟨by linarith, by linarith [Real.pi_pos]⟩)).1
    linarith
  · rw [pbcCurve_im, Real.sin_pi_div_two, mul_one]; linarith

/-- Under `0 < γ < 2 sinh g`, every amplifying mode in `(0, 2π)` has `k ∈ (0, π)` and propagates
leftward (`v(k, g) < 0`). -/
theorem groupVelocity_neg_of_pbcCurve_im_pos {k g γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_lt : γ < 2 * Real.sinh g) (hk : k ∈ Set.Ioo 0 (2 * Real.pi))
    (hamp : 0 < (pbcCurve g γ k).im) :
    k ∈ Set.Ioo 0 Real.pi ∧ groupVelocity k g < 0 := by
  have hk_Ioo := (pbcCurve_im_pos_iff_of_lt_two_sinh hγ_pos hγ_lt hk).mp hamp
  have hk₀_pos : 0 < Real.arcsin (γ / (2 * Real.sinh g)) :=
    (pbcCurve_im_pos_center_and_leftward hγ_pos hγ_lt).1.1
  have hk_pi : k ∈ Set.Ioo 0 Real.pi := ⟨hk₀_pos.trans hk_Ioo.1, by linarith [hk_Ioo.2]⟩
  exact ⟨hk_pi, groupVelocity_neg_of_mem_Ioo hk_pi⟩

/-- In the lossy regime (`g ≥ 0`, `γ > 0`), all rightward-propagating waves `π < k < 2π` are
strictly attenuated (`Im σ^{PBC} < 0`). -/
theorem pbcCurve_im_neg_and_groupVelocity_pos_of_mem_Ioo {k g γ : ℝ} (hg : 0 ≤ g) (hγ : 0 < γ)
    (hk : k ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    (pbcCurve g γ k).im < 0 ∧ 0 < groupVelocity k g := by
  refine ⟨?_, groupVelocity_pos_of_mem_Ioo hk⟩
  rw [pbcCurve_im]
  nlinarith [sinh_nonneg_of_nonneg hg, sin_neg_of_mem_Ioo_pi_two_pi hk]

/-- With positive loss `0 < γ < 2 sinh g`, leftward-propagating modes in
`(0, arcsin(γ / (2 sinh g))]` are also attenuated (`Im σ^{PBC} ≤ 0`). -/
theorem pbcCurve_im_nonpos_and_groupVelocity_neg_of_mem_Ioc {k g γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_lt : γ < 2 * Real.sinh g)
    (hk : k ∈ Set.Ioc 0 (Real.arcsin (γ / (2 * Real.sinh g)))) :
    (pbcCurve g γ k).im ≤ 0 ∧ groupVelocity k g < 0 := by
  have hcenter := pbcCurve_im_pos_center_and_leftward hγ_pos hγ_lt
  have hk_pi : k ∈ Set.Ioo 0 Real.pi :=
    ⟨hk.1, lt_of_le_of_lt hk.2 (by linarith [hcenter.1.2, Real.pi_pos])⟩
  refine ⟨?_, groupVelocity_neg_of_mem_Ioo hk_pi⟩
  by_contra hpos
  have hk_mem := (pbcCurve_im_pos_iff_of_lt_two_sinh hγ_pos hγ_lt
    ⟨hk.1, hk_pi.2.trans (by linarith [Real.pi_pos])⟩).mp (not_le.mp hpos)
  exact absurd hk_mem.1 (not_lt.mpr hk.2)

/-- The group-velocity magnitude at the upper band center `k = π / 2` equals `2 * cosh |g|`. -/
theorem abs_groupVelocity_pi_div_two (g : ℝ) :
    |groupVelocity (Real.pi / 2) g| = 2 * Real.cosh |g| := by
  rw [groupVelocity_def, Real.sin_pi_div_two, mul_one, abs_mul, abs_neg, abs_of_pos two_pos,
    abs_of_pos (Real.cosh_pos g), Real.cosh_abs]

/-- The group-velocity magnitude at the lower band center `k = 3π / 2` also equals
`2 * cosh |g|`. -/
theorem abs_groupVelocity_three_pi_div_two (g : ℝ) :
    |groupVelocity (3 * Real.pi / 2) g| = 2 * Real.cosh |g| := by
  rw [groupVelocity_def, show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two, show -2 * Real.cosh g * -1 = 2 * Real.cosh g by ring,
    abs_of_pos (by linarith [Real.cosh_pos g]), Real.cosh_abs]

/-- Universal group-velocity bound `|v(k, g)| ≤ 2 * cosh |g|` for all wave numbers `k`. -/
theorem abs_groupVelocity_le (k g : ℝ) :
    |groupVelocity k g| ≤ 2 * Real.cosh |g| := by
  rw [groupVelocity_def, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
    abs_of_pos (Real.cosh_pos g), Real.cosh_abs]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one k) (by positivity)).trans_eq (mul_one _)

/-- For `g ≥ 0`, the mode `k = 3π / 2` suffers the most negative imaginary part among all Bloch
modes (`Im σ^{PBC}(3π / 2) ≤ Im σ^{PBC}(k)`). -/
theorem pbcCurve_im_three_pi_div_two_le {g : ℝ} (hg : 0 ≤ g) (γ k : ℝ) :
    (pbcCurve g γ (3 * Real.pi / 2)).im ≤ (pbcCurve g γ k).im := by
  rw [pbcCurve_im, pbcCurve_im, show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]
  nlinarith [sinh_nonneg_of_nonneg hg, Real.neg_one_le_sin k]

/-- Transient amplification time `τ(N, g) = (N - 1) / (2 cosh |g|)` is strictly positive for
`N ≥ 2`. -/
theorem transientTime_pos {N : ℕ} (hN : 2 ≤ N) (g : ℝ) :
    0 < transientTime N g := by
  rw [transientTime_def]
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_pos (by linarith) (by linarith [Real.cosh_pos |g|])

/-- Increasing the nonreciprocity magnitude `|g|` decreases the transient time `τ(N, g)`. -/
theorem transientTime_anti_abs_g {N : ℕ} (hN : 1 ≤ N) {g₁ g₂ : ℝ} (hg : |g₁| ≤ |g₂|) :
    transientTime N g₂ ≤ transientTime N g₁ := by
  rw [transientTime_def, transientTime_def]
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_le_div_of_nonneg_left (by linarith) (by linarith [Real.cosh_pos |g₁|])
    (by linarith [cosh_le_cosh_of_nonneg (abs_nonneg g₁) hg])

/-- Transient time vanishes in the large-nonreciprocity limit `g → ∞`. -/
theorem tendsto_transientTime_atTop (N : ℕ) :
    Tendsto (transientTime N) atTop (𝓝 0) := by
  rw [show transientTime N = fun g : ℝ ↦ ((N : ℝ) - 1) / (2 * Real.cosh |g|) from
    funext fun g ↦ transientTime_def N g]
  refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun g ↦ ?_) Real.tendsto_exp_atTop)
  rw [Real.cosh_abs, Real.cosh_eq]
  linarith [Real.exp_pos (-g)]

/-! ### Section VI: Saturable Nonlinear Laser Array -/

private lemma laserRhs_ofLp_apply (N : ℕ) (g γ : ℝ) (Γ : Fin N → ℝ)
    (ψ : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (laserRhs N g γ Γ ψ).ofLp i =
      -Complex.I * (hatanoNelson N g γ *ᵥ ψ.ofLp) i +
        ((Γ i / (1 + ‖ψ.ofLp i‖ ^ 2) : ℝ) : ℂ) * ψ.ofLp i := by
  rw [laserRhs_def]
  change -Complex.I * ((hatanoNelson N g γ + laserGainMatrix N Γ ψ) *ᵥ ψ.ofLp) i = _
  rw [Matrix.add_mulVec, Pi.add_apply, laserGainMatrix_def, Matrix.mulVec_diagonal]
  calc -Complex.I * ((hatanoNelson N g γ *ᵥ ψ.ofLp) i +
          (Complex.I * (Γ i : ℂ) / ((1 + ‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ)) * ψ.ofLp i)
    _ = -Complex.I * (hatanoNelson N g γ *ᵥ ψ.ofLp) i +
          (-(Complex.I * Complex.I) * (Γ i : ℂ) /
            ((1 + ‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ)) * ψ.ofLp i := by ring
    _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul, ← Complex.ofReal_div]

private lemma laserRhs_eq_add_sum (N : ℕ) (g γ : ℝ) (Γ : Fin N → ℝ)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    laserRhs N g γ Γ ψ =
      (-Complex.I • Matrix.toEuclideanCLM (𝕜 := ℂ) (hatanoNelson N g γ)) ψ +
        ∑ i : Fin N, (Γ i / (1 + ‖ψ.ofLp i‖ ^ 2)) •
          ((EuclideanSpace.proj (𝕜 := ℂ) i ψ) • EuclideanSpace.single i (1 : ℂ)) := by
  apply WithLp.ofLp_injective 2
  ext i
  rw [laserRhs_ofLp_apply, WithLp.ofLp_add, smul_apply, WithLp.ofLp_smul,
    Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  congr 1
  symm
  trans ∑ j : Fin N,
      if j = i then ((Γ j / (1 + ‖ψ.ofLp j‖ ^ 2) : ℝ) : ℂ) * ψ.ofLp j else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    simp [EuclideanSpace.single, eq_comm]
  · simp

private lemma contDiff_norm_sq_coord (N : ℕ) (i : Fin N) :
    ContDiff ℝ 1 (fun ψ : EuclideanSpace ℂ (Fin N) ↦ ‖ψ.ofLp i‖ ^ 2) := by
  have heq : (fun ψ : EuclideanSpace ℂ (Fin N) ↦ ‖ψ.ofLp i‖ ^ 2) =
      fun ψ ↦ (Complex.reCLM (EuclideanSpace.proj (𝕜 := ℂ) i ψ)) ^ 2 +
        (Complex.imCLM (EuclideanSpace.proj (𝕜 := ℂ) i ψ)) ^ 2 := by
    ext ψ; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [heq]
  have hre : ContDiff ℝ 1
      (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ)) :=
    ContinuousLinearMap.contDiff _
  have him : ContDiff ℝ 1
      (Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ)) :=
    ContinuousLinearMap.contDiff _
  exact (hre.pow 2).add (him.pow 2)

/-- Smoothness (`C^1`) of the saturable nonlinear laser array vector field `laserRhs`. -/
theorem contDiff_laserRhs (N : ℕ) (g γ : ℝ) (Γ : Fin N → ℝ) :
    ContDiff ℝ 1 (laserRhs N g γ Γ) := by
  have hfn : laserRhs N g γ Γ = fun ψ : EuclideanSpace ℂ (Fin N) ↦
      (-Complex.I • Matrix.toEuclideanCLM (𝕜 := ℂ) (hatanoNelson N g γ)).restrictScalars ℝ ψ +
        ∑ i : Fin N, (Γ i / (1 + ‖ψ.ofLp i‖ ^ 2)) •
          ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ ψ •
            EuclideanSpace.single i (1 : ℂ)) :=
    funext fun ψ ↦ laserRhs_eq_add_sum N g γ Γ ψ
  rw [hfn]
  refine (ContinuousLinearMap.contDiff _).add (ContDiff.sum fun i _ ↦ ?_)
  have hproj : ContDiff ℝ 1 ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ) :=
    ContinuousLinearMap.contDiff _
  have hgain : ContDiff ℝ 1 (fun ψ : EuclideanSpace ℂ (Fin N) ↦ Γ i / (1 + ‖ψ.ofLp i‖ ^ 2)) :=
    contDiff_const.div (contDiff_const.add (contDiff_norm_sq_coord N i)) fun ψ ↦ by positivity
  exact hgain.smul (hproj.smul contDiff_const)

/-- Gauge-weighted energy `E_g(ψ) = ∑_i exp(2 g (i + 1)) |ψ_i|^2` of the nonlinear laser
array. -/
def gaugeWeightedEnergy (N : ℕ) (g : ℝ) (ψ : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) * ‖ψ.ofLp i‖ ^ 2

theorem gaugeWeightedEnergy_def (N : ℕ) (g : ℝ) (ψ : EuclideanSpace ℂ (Fin N)) :
    gaugeWeightedEnergy N g ψ =
      ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) * ‖ψ.ofLp i‖ ^ 2 := by
  rfl

theorem gaugeWeightedEnergy_nonneg (N : ℕ) (g : ℝ) (ψ : EuclideanSpace ℂ (Fin N)) :
    0 ≤ gaugeWeightedEnergy N g ψ := by
  rw [gaugeWeightedEnergy_def]
  exact Finset.sum_nonneg fun i _ ↦ by positivity

private lemma continuous_gaugeWeightedEnergy (N : ℕ) (g : ℝ) :
    Continuous (gaugeWeightedEnergy N g) := by
  have hcd : ContDiff ℝ 1 (gaugeWeightedEnergy N g) := by
    have hfn : gaugeWeightedEnergy N g =
        fun ψ ↦ ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) * ‖ψ.ofLp i‖ ^ 2 :=
      funext fun ψ ↦ gaugeWeightedEnergy_def N g ψ
    rw [hfn]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_norm_sq_coord N i)
  exact hcd.continuous

private lemma hatanoNelson_zero_zero_isHermitian (N : ℕ) :
    (hatanoNelson N 0 0).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  rw [Matrix.conjTranspose_apply]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · by_cases h1 : i.1 + 1 = j.1
    · rw [hatanoNelson_apply_lower 0 0 h1, hatanoNelson_apply_upper 0 0 h1]
      simp
    · rw [hatanoNelson_apply_of_dist_gt 0 0 (Or.inr (by omega)),
        hatanoNelson_apply_of_dist_gt 0 0 (Or.inl (by omega)), star_zero]
  · have hij : i = j := Fin.ext heq
    subst hij
    simp [hatanoNelson_apply_self]
  · by_cases h1 : j.1 + 1 = i.1
    · rw [hatanoNelson_apply_upper 0 0 h1, hatanoNelson_apply_lower 0 0 h1]
      simp
    · rw [hatanoNelson_apply_of_dist_gt 0 0 (Or.inl (by omega)),
        hatanoNelson_apply_of_dist_gt 0 0 (Or.inr (by omega)), star_zero]

private lemma re_inner_neg_I_hermitian_eq_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (φ : EuclideanSpace ℂ (Fin N)) :
    (⟪φ, -Complex.I • A.toEuclideanLin φ⟫_ℂ).re = 0 := by
  have hadj : ⟪φ, A.toEuclideanLin φ⟫_ℂ = ⟪A.toEuclideanLin φ, φ⟫_ℂ := by
    have h := LinearMap.adjoint_inner_right A.toEuclideanLin φ φ
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq] at h
    exact h
  have him : (⟪φ, A.toEuclideanLin φ⟫_ℂ).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [← inner_conj_symm (A.toEuclideanLin φ) φ] at hadj
    exact hadj.symm
  rw [inner_smul_right]
  simp [him]

private lemma gaugeMatrix_mul_neg (N : ℕ) (g : ℝ) :
    gaugeMatrix N g * gaugeMatrix N (-g) = 1 := by
  ext i j
  rw [gaugeMatrix_def, gaugeMatrix_def, Matrix.diagonal_mul_diagonal]
  rcases eq_or_ne i j with rfl | hne
  · rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul, ← Real.exp_add,
      show -g * ((i.1 : ℝ) + 1) + - -g * ((i.1 : ℝ) + 1) = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  · simp [Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hne]

private lemma gaugeMatrix_inv_mul_hatanoNelson_mul_gaugeMatrix (N : ℕ) (g γ : ℝ) :
    gaugeMatrix N (-g) * hatanoNelson N g γ * gaugeMatrix N g = hatanoNelson N 0 γ := by
  ext i j
  rw [Matrix.mul_assoc, gaugeMatrix_def, gaugeMatrix_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal, neg_neg]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · by_cases h1 : i.1 + 1 = j.1
    · rw [hatanoNelson_apply_upper g γ h1, hatanoNelson_apply_upper 0 γ h1, Real.exp_zero]
      have hexp : Real.exp (g * ((i.1 : ℝ) + 1)) * Real.exp g *
          Real.exp (-g * ((j.1 : ℝ) + 1)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have hj : (j.1 : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast h1.symm
        rw [hj]
        convert Real.exp_zero using 2
        ring
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, hexp, Complex.ofReal_one]
    · rw [hatanoNelson_apply_of_dist_gt g γ (Or.inl (by omega)),
        hatanoNelson_apply_of_dist_gt 0 γ (Or.inl (by omega))]
      simp
  · have hij : i = j := Fin.ext heq
    subst hij
    rw [hatanoNelson_apply_self, hatanoNelson_apply_self]
    have hexp : Real.exp (g * ((i.1 : ℝ) + 1)) * Real.exp (-g * ((i.1 : ℝ) + 1)) = 1 := by
      rw [← Real.exp_add, show g * ((i.1 : ℝ) + 1) + -g * ((i.1 : ℝ) + 1) = 0 by ring,
        Real.exp_zero]
    calc (Real.exp (g * ((i.1 : ℝ) + 1)) : ℂ) *
          ((-Complex.I * (γ : ℂ)) * (Real.exp (-g * ((i.1 : ℝ) + 1)) : ℂ))
      _ = ((Real.exp (g * ((i.1 : ℝ) + 1)) * Real.exp (-g * ((i.1 : ℝ) + 1)) : ℝ) : ℂ) *
            (-Complex.I * (γ : ℂ)) := by push_cast; ring
      _ = -Complex.I * (γ : ℂ) := by rw [hexp, Complex.ofReal_one, one_mul]
  · by_cases h1 : j.1 + 1 = i.1
    · rw [hatanoNelson_apply_lower g γ h1, hatanoNelson_apply_lower 0 γ h1, neg_zero, Real.exp_zero]
      have hexp : Real.exp (g * ((i.1 : ℝ) + 1)) *
          (Real.exp (-g) * Real.exp (-g * ((j.1 : ℝ) + 1))) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have hi : (i.1 : ℝ) = (j.1 : ℝ) + 1 := by exact_mod_cast h1.symm
        rw [hi]
        convert Real.exp_zero using 2
        ring
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hexp, Complex.ofReal_one]
    · rw [hatanoNelson_apply_of_dist_gt g γ (Or.inr (by omega)),
        hatanoNelson_apply_of_dist_gt 0 γ (Or.inr (by omega))]
      simp

private lemma hatanoNelson_zero_eq_add_diag (N : ℕ) (γ : ℝ) :
    hatanoNelson N 0 γ = hatanoNelson N 0 0 + (-Complex.I * (γ : ℂ)) • 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | hne
  · simp [hatanoNelson_apply_self]
  · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero, add_zero]
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · by_cases h1 : i.1 + 1 = j.1
      · rw [hatanoNelson_apply_upper 0 γ h1, hatanoNelson_apply_upper 0 0 h1]
      · rw [hatanoNelson_apply_of_dist_gt 0 γ (Or.inl (by omega)),
          hatanoNelson_apply_of_dist_gt 0 0 (Or.inl (by omega))]
    · exact False.elim (hne (Fin.ext heq))
    · by_cases h1 : j.1 + 1 = i.1
      · rw [hatanoNelson_apply_lower 0 γ h1, hatanoNelson_apply_lower 0 0 h1]
      · rw [hatanoNelson_apply_of_dist_gt 0 γ (Or.inr (by omega)),
          hatanoNelson_apply_of_dist_gt 0 0 (Or.inr (by omega))]

private lemma sum_re_gaugeWeighted_laserRhs {N : ℕ} (g γ : ℝ) (Γ : Fin N → ℝ)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    (∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
      (star (ψ.ofLp i) * (laserRhs N g γ Γ ψ).ofLp i).re) =
    ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
      (-γ + Γ i / (1 + ‖ψ.ofLp i‖ ^ 2)) * ‖ψ.ofLp i‖ ^ 2 := by
  let φ : EuclideanSpace ℂ (Fin N) := (gaugeMatrix N (-g)).toEuclideanLin ψ
  have hφ_apply : ∀ i : Fin N, φ.ofLp i = (Real.exp (g * ((i.1 : ℝ) + 1)) : ℂ) * ψ.ofLp i :=
    fun i ↦ by
      simp [φ, Matrix.toLpLin_apply, gaugeMatrix_def, Matrix.mulVec_diagonal]
  have hSψ : gaugeMatrix N g *ᵥ φ.ofLp = ψ.ofLp := by
    rw [show φ.ofLp = gaugeMatrix N (-g) *ᵥ ψ.ofLp from rfl, Matrix.mulVec_mulVec,
      gaugeMatrix_mul_neg, Matrix.one_mulVec]
  have hgauge_hop : (gaugeMatrix N (-g) *ᵥ (hatanoNelson N g γ *ᵥ ψ.ofLp)) =
      (hatanoNelson N 0 γ *ᵥ φ.ofLp) := by
    have hmul : (gaugeMatrix N (-g) * hatanoNelson N g γ * gaugeMatrix N g) *ᵥ φ.ofLp =
        hatanoNelson N 0 γ *ᵥ φ.ofLp := by
      rw [gaugeMatrix_inv_mul_hatanoNelson_mul_gaugeMatrix]
    rw [← hmul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSψ]
  have hhop_re : (∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
      (star (ψ.ofLp i) * (-Complex.I * (hatanoNelson N g γ *ᵥ ψ.ofLp) i)).re) =
      -γ * ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) * ‖ψ.ofLp i‖ ^ 2 := by
    have hsplit : (∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
        (star (ψ.ofLp i) * (-Complex.I * (hatanoNelson N g γ *ᵥ ψ.ofLp) i)).re) =
        (⟪φ, -Complex.I • (hatanoNelson N 0 γ).toEuclideanLin φ⟫_ℂ).re := by
      rw [PiLp.inner_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : (hatanoNelson N 0 γ *ᵥ φ.ofLp) i =
          (Real.exp (g * ((i.1 : ℝ) + 1)) : ℂ) * (hatanoNelson N g γ *ᵥ ψ.ofLp) i := by
        have h := congrFun hgauge_hop i
        rw [gaugeMatrix_def, Matrix.mulVec_diagonal, neg_neg] at h
        exact h.symm
      have hexp2 : Real.exp (2 * g * ((i.1 : ℝ) + 1)) =
          Real.exp (g * ((i.1 : ℝ) + 1)) * Real.exp (g * ((i.1 : ℝ) + 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      change Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
          (star (ψ.ofLp i) * (-Complex.I * (hatanoNelson N g γ *ᵥ ψ.ofLp) i)).re =
        ((-Complex.I * (hatanoNelson N 0 γ *ᵥ φ.ofLp) i) * star (φ.ofLp i)).re
      rw [hcoord, hφ_apply i, star_mul, Complex.star_def, Complex.conj_ofReal]
      have halg : (-Complex.I * ((Real.exp (g * ((i.1 : ℝ) + 1)) : ℂ) *
            (hatanoNelson N g γ *ᵥ ψ.ofLp) i) *
            ((starRingEnd ℂ) (ψ.ofLp i) * (Real.exp (g * ((i.1 : ℝ) + 1)) : ℂ))) =
          ((Real.exp (2 * g * ((i.1 : ℝ) + 1)) : ℝ) : ℂ) *
            ((starRingEnd ℂ) (ψ.ofLp i) * (-Complex.I * (hatanoNelson N g γ *ᵥ ψ.ofLp) i)) := by
        rw [hexp2]; push_cast; ring
      rw [halg, Complex.re_ofReal_mul]
    rw [hsplit, hatanoNelson_zero_eq_add_diag, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_add, inner_add_right, Complex.add_re]
    have h0 := re_inner_neg_I_hermitian_eq_zero (hatanoNelson_zero_zero_isHermitian N) φ
    have h1 : (-Complex.I • ((-Complex.I * (γ : ℂ)) •
        (1 : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin φ)) = (-γ : ℂ) • φ := by
      have hone : (1 : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin φ = φ := by
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      rw [hone, smul_smul, show -Complex.I * (-Complex.I * (γ : ℂ)) = (-γ : ℂ) by
        calc -Complex.I * (-Complex.I * (γ : ℂ)) = (Complex.I * Complex.I) * (γ : ℂ) := by ring
          _ = (-γ : ℂ) := by rw [Complex.I_mul_I]; ring]
    rw [h0, zero_add, h1, inner_smul_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Complex.ofReal_re, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hφ_apply i, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * (g * ((i.1 : ℝ) + 1)) = 2 * g * ((i.1 : ℝ) + 1) by push_cast; ring]
  calc (∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
        (star (ψ.ofLp i) * (laserRhs N g γ Γ ψ).ofLp i).re)
    _ = (∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
          (star (ψ.ofLp i) * (-Complex.I * (hatanoNelson N g γ *ᵥ ψ.ofLp) i)).re) +
        (∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
          (Γ i / (1 + ‖ψ.ofLp i‖ ^ 2)) * ‖ψ.ofLp i‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [laserRhs_ofLp_apply, mul_add (star (ψ.ofLp i)), Complex.add_re, mul_add]
        congr 1
        have hself : star (ψ.ofLp i) * (((Γ i / (1 + ‖ψ.ofLp i‖ ^ 2) : ℝ) : ℂ) * ψ.ofLp i) =
            (((Γ i / (1 + ‖ψ.ofLp i‖ ^ 2)) * ‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            ← Complex.ofReal_mul]
        rw [hself, Complex.ofReal_re]
        ring
    _ = (-γ * ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) * ‖ψ.ofLp i‖ ^ 2) +
        (∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
          (Γ i / (1 + ‖ψ.ofLp i‖ ^ 2)) * ‖ψ.ofLp i‖ ^ 2) := by rw [hhop_re]
    _ = ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
          (-γ + Γ i / (1 + ‖ψ.ofLp i‖ ^ 2)) * ‖ψ.ofLp i‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Derivative identity for the gauge-weighted energy along any trajectory satisfying
`HasDerivWithinAt ψ (laserRhs N g γ Γ (ψ t)) s t`: the Hermitian reciprocal hopping terms cancel
identically, leaving only onsite loss `-γ` and saturable gain `Γ_i / (1 + |ψ_i|^2)`. -/
theorem hasDerivWithinAt_gaugeWeightedEnergy {N : ℕ} (g γ : ℝ) (Γ : Fin N → ℝ)
    {ψ : ℝ → EuclideanSpace ℂ (Fin N)} {s : Set ℝ} {t : ℝ}
    (hψ : HasDerivWithinAt ψ (laserRhs N g γ Γ (ψ t)) s t) :
    HasDerivWithinAt (fun r ↦ gaugeWeightedEnergy N g (ψ r))
      (2 * ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
        (-γ + Γ i / (1 + ‖(ψ t).ofLp i‖ ^ 2)) * ‖(ψ t).ofLp i‖ ^ 2) s t := by
  have hfn : (fun r ↦ gaugeWeightedEnergy N g (ψ r)) =
      fun r ↦ ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) * ‖(ψ r).ofLp i‖ ^ 2 :=
    funext fun r ↦ gaugeWeightedEnergy_def N g (ψ r)
  rw [hfn]
  have hterm : ∀ i : Fin N,
      HasDerivWithinAt (fun r ↦ Real.exp (2 * g * ((i.1 : ℝ) + 1)) * ‖(ψ r).ofLp i‖ ^ 2)
        (2 * (Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
          (star ((ψ t).ofLp i) * (laserRhs N g γ Γ (ψ t)).ofLp i).re)) s t := fun i ↦ by
    have hcoord : HasDerivWithinAt (fun r ↦ (ψ r).ofLp i) ((laserRhs N g γ Γ (ψ t)).ofLp i) s t :=
      ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hψ
    have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hcoord).pow 2
    have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hcoord).pow 2
    have hfun : (fun r ↦ Real.exp (2 * g * ((i.1 : ℝ) + 1)) * ‖(ψ r).ofLp i‖ ^ 2) =
        fun r ↦ Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
          (((ψ r).ofLp i).re ^ 2 + ((ψ r).ofLp i).im ^ 2) :=
      funext fun r ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hfun]
    have hsum_i := (hre.add him).const_mul (Real.exp (2 * g * ((i.1 : ℝ) + 1)))
    refine hsum_i.congr_deriv ?_
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Nat.cast_ofNat,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    ring
  exact (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).congr_deriv
    (by rw [← Finset.mul_sum, sum_re_gaugeWeighted_laserRhs])

/-- Derivative identity for the gauge-weighted energy at a full-derivative point `t`. -/
theorem hasDerivAt_gaugeWeightedEnergy {N : ℕ} (g γ : ℝ) (Γ : Fin N → ℝ)
    {ψ : ℝ → EuclideanSpace ℂ (Fin N)} {t : ℝ}
    (hψ : HasDerivAt ψ (laserRhs N g γ Γ (ψ t)) t) :
    HasDerivAt (fun r ↦ gaugeWeightedEnergy N g (ψ r))
      (2 * ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
        (-γ + Γ i / (1 + ‖(ψ t).ofLp i‖ ^ 2)) * ‖(ψ t).ofLp i‖ ^ 2) t := by
  rw [← hasDerivWithinAt_univ] at hψ ⊢
  exact hasDerivWithinAt_gaugeWeightedEnergy g γ Γ hψ

private lemma gaugeWeightedEnergy_deriv_le {N : ℕ} (g γ : ℝ) (Γ : Fin N → ℝ)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    2 * ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
      (-γ + Γ i / (1 + ‖ψ.ofLp i‖ ^ 2)) * ‖ψ.ofLp i‖ ^ 2 ≤
    2 * (-γ * gaugeWeightedEnergy N g ψ +
      ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) * max (Γ i) 0) := by
  have hsplit :
      (∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
        (-γ + Γ i / (1 + ‖ψ.ofLp i‖ ^ 2)) * ‖ψ.ofLp i‖ ^ 2) =
      -γ * gaugeWeightedEnergy N g ψ +
        ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
          (Γ i / (1 + ‖ψ.ofLp i‖ ^ 2) * ‖ψ.ofLp i‖ ^ 2) := by
    rw [gaugeWeightedEnergy_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit]
  gcongr with i _
  have hden : 0 < 1 + ‖ψ.ofLp i‖ ^ 2 := by positivity
  have hle_one : ‖ψ.ofLp i‖ ^ 2 / (1 + ‖ψ.ofLp i‖ ^ 2) ≤ 1 := by
    rw [div_le_one hden]; linarith
  calc Γ i / (1 + ‖ψ.ofLp i‖ ^ 2) * ‖ψ.ofLp i‖ ^ 2
    _ = Γ i * (‖ψ.ofLp i‖ ^ 2 / (1 + ‖ψ.ofLp i‖ ^ 2)) := by ring
    _ ≤ max (Γ i) 0 * (‖ψ.ofLp i‖ ^ 2 / (1 + ‖ψ.ofLp i‖ ^ 2)) := by
        gcongr; exact le_max_left _ _
    _ ≤ max (Γ i) 0 * 1 := by gcongr
    _ = max (Γ i) 0 := mul_one _

private lemma isCompact_gaugeWeightedEnergy_sublevel {N : ℕ} (hN : 1 ≤ N) (g B : ℝ) :
    IsCompact {ψ : EuclideanSpace ℂ (Fin N) | gaugeWeightedEnergy N g ψ ≤ B} := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.mp hN
  let m : ℝ := Finset.univ.inf' hne fun i : Fin N ↦ Real.exp (2 * g * ((i.1 : ℝ) + 1))
  have hm_pos : 0 < m := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne
      (fun i : Fin N ↦ Real.exp (2 * g * ((i.1 : ℝ) + 1)))
    dsimp [m]
    rw [hi₀]
    exact Real.exp_pos _
  let R : ℝ := Real.sqrt (max B 0 / m)
  have hclosed : IsClosed {ψ : EuclideanSpace ℂ (Fin N) | gaugeWeightedEnergy N g ψ ≤ B} :=
    isClosed_Iic.preimage (continuous_gaugeWeightedEnergy N g)
  have hsub : {ψ : EuclideanSpace ℂ (Fin N) | gaugeWeightedEnergy N g ψ ≤ B} ⊆
      Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) R := by
    intro ψ hψ
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : m * ‖ψ‖ ^ 2 ≤ B := by
      calc m * ‖ψ‖ ^ 2
        _ = ∑ i : Fin N, m * ‖ψ.ofLp i‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        _ ≤ ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) * ‖ψ.ofLp i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (Finset.inf'_le (fun j : Fin N ↦ Real.exp (2 * g * ((j.1 : ℝ) + 1)))
                (Finset.mem_univ i))
              (sq_nonneg _)
        _ = gaugeWeightedEnergy N g ψ := (gaugeWeightedEnergy_def N g ψ).symm
        _ ≤ B := hψ
    have hsq_le : ‖ψ‖ ^ 2 ≤ max B 0 / m :=
      (le_div_iff₀ hm_pos).mpr (by rw [mul_comm]; exact hnorm_sq.trans (le_max_left B 0))
    exact Real.le_sqrt_of_sq_le hsq_le
  exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) hclosed hsub

/-- **Global forward existence, uniqueness, and uniform energy bound** for the saturable nonlinear
laser array (`1 ≤ N`, `0 < γ`). -/
theorem existsUnique_globalForward_laserRhs {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Γ : Fin N → ℝ) (ψ₀ : EuclideanSpace ℂ (Fin N)) :
    ∃ ψ : ℝ → EuclideanSpace ℂ (Fin N),
      ψ 0 = ψ₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt ψ (laserRhs N g γ Γ (ψ t)) t ∧
        gaugeWeightedEnergy N g (ψ t) ≤
          max (gaugeWeightedEnergy N g ψ₀)
            (γ⁻¹ * ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) * max (Γ i) 0)) ∧
      ∀ φ : ℝ → EuclideanSpace ℂ (Fin N),
        φ 0 = ψ₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ (laserRhs N g γ Γ (φ t)) (Set.Ici 0) t) →
        Set.EqOn φ ψ (Set.Ici 0) := by
  let SΓ : ℝ := ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) * max (Γ i) 0
  let B : ℝ := max (gaugeWeightedEnergy N g ψ₀) (γ⁻¹ * SΓ)
  let K : Set (EuclideanSpace ℂ (Fin N)) := {ψ | gaugeWeightedEnergy N g ψ ≤ B}
  have hK_compact : IsCompact K := isCompact_gaugeWeightedEnergy_sublevel hN g B
  have htrap : ∀ (T : ℝ) (φ : ℝ → EuclideanSpace ℂ (Fin N)), 0 < T → φ 0 = ψ₀ →
      (∀ t ∈ Set.Ico 0 T,
        φ t ∈ (Set.univ : Set (EuclideanSpace ℂ (Fin N))) ∧
          HasDerivWithinAt φ (laserRhs N g γ Γ (φ t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, φ t ∈ K := by
    intro T φ _ hφ0 hφ t ht
    let y : ℝ → ℝ := fun r ↦ gaugeWeightedEnergy N g (φ r)
    let y' : ℝ → ℝ := fun r ↦
      2 * ∑ i : Fin N, Real.exp (2 * g * ((i.1 : ℝ) + 1)) *
        (-γ + Γ i / (1 + ‖(φ r).ofLp i‖ ^ 2)) * ‖(φ r).ofLp i‖ ^ 2
    have hy_cont : ContinuousOn y (Set.Ico 0 T) := fun s hs ↦
      ((continuous_gaugeWeightedEnergy N g).continuousAt.comp_continuousWithinAt
        ((hφ s hs).2.continuousWithinAt)).mono Set.Ico_subset_Ici_self
    have hy_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt y (y' s) (Set.Ici s) s := fun s hs ↦
      hasDerivWithinAt_gaugeWeightedEnergy g γ Γ ((hφ s hs).2.mono (Set.Ici_subset_Ici.mpr hs.1))
    have hy0 : y 0 ≤ B := by
      dsimp only [y, B]; rw [hφ0]; exact le_max_left _ _
    have hdec : ∀ s ∈ Set.Ico 0 T, B < y s → y' s ≤ 0 := fun s _ hgt ↦ by
      have hS_lt : SΓ < γ * y s := by
        have h1 : γ⁻¹ * SΓ < y s := (le_max_right _ _ : γ⁻¹ * SΓ ≤ B).trans_lt hgt
        calc SΓ = γ * (γ⁻¹ * SΓ) := by rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
          _ < γ * y s := mul_lt_mul_of_pos_left h1 hγ
      have hle := gaugeWeightedEnergy_deriv_le g γ Γ (φ s)
      dsimp only [y', y, SΓ] at hle hS_lt ⊢
      linarith
    exact ODE.le_of_hasDerivWithinAt_nonpos_of_gt hy_cont hy_deriv hy0 hdec t ht
  obtain ⟨ψ, hψ0, hψ, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping (U := Set.univ) isOpen_univ
      (contDiff_laserRhs N g γ Γ).contDiffOn (Set.mem_univ ψ₀) hK_compact (fun _ _ ↦ Set.mem_univ _)
      htrap
  exact ⟨ψ, hψ0, fun t ht ↦ ⟨(hψ t ht).2.2, (hψ t ht).2.1⟩, fun φ hφ0 hφ ↦
    huniq φ hφ0 fun t ht ↦ ⟨Set.mem_univ _, hφ t ht⟩⟩

/-- At zero pump (`Γ = 0`), the nonlinear laser vector field reduces to the linear Hatano--Nelson
generator `-i H_g ψ`. -/
theorem laserRhs_zero_gain (N : ℕ) (g γ : ℝ) (ψ : EuclideanSpace ℂ (Fin N)) :
    laserRhs N g γ 0 ψ = -Complex.I • (hatanoNelson N g γ).toEuclideanLin ψ := by
  rw [laserRhs_def]
  have hgain : laserGainMatrix N 0 ψ = 0 := by
    ext i j; simp [laserGainMatrix_apply]
  rw [hgain, add_zero]

/-- The linear Schrödinger trajectory `t ↦ G(t) ψ₀` satisfies `HasDerivAt` for `laserRhs` at
`Γ = 0`. -/
theorem hasDerivAt_propagator_toEuclideanLin (N : ℕ) (g γ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (propagator N g γ s).toEuclideanLin ψ₀)
      (laserRhs N g γ 0 ((propagator N g γ t).toEuclideanLin ψ₀)) t := by
  let A : Matrix (Fin N) (Fin N) ℂ := -Complex.I • hatanoNelson N g γ
  let T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have heq : ∀ s : ℝ, (propagator N g γ s).toEuclideanLin ψ₀ = exp ((s : ℂ) • T) ψ₀ := fun s ↦ by
    rw [propagator_eq_exp_smul_neg_I, ← Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_exp_rclike, map_smul]
  have hd_op : HasDerivAt (fun s : ℝ ↦ exp ((s : ℂ) • T)) (T * exp ((t : ℂ) • T)) t := by
    have hdf := ((hasDerivAt_exp_smul_const' (𝕂 := ℂ) T (t : ℂ)).hasFDerivAt).restrictScalars ℝ
    have hreal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
      simpa [RCLike.ofRealCLM_apply] using (RCLike.ofRealCLM (K := ℂ)).hasDerivAt (x := t)
    exact (hdf.comp_hasDerivAt t hreal).congr_deriv (by
      change ContinuousLinearMap.toSpanSingleton ℂ (T * exp ((t : ℂ) • T)) 1 = _
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul])
  let Φ : (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) →L[ℝ]
      EuclideanSpace ℂ (Fin N) :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin N)) ψ₀).restrictScalars ℝ
  have hd_vec : HasDerivAt (fun s : ℝ ↦ exp ((s : ℂ) • T) ψ₀)
      (T (exp ((t : ℂ) • T) ψ₀)) t :=
    (Φ.hasFDerivAt.comp_hasDerivAt t hd_op).congr_deriv
      (ContinuousLinearMap.comp_apply T (exp ((t : ℂ) • T)) ψ₀)
  have hfun : (fun s : ℝ ↦ (propagator N g γ s).toEuclideanLin ψ₀) =
      fun s : ℝ ↦ exp ((s : ℂ) • T) ψ₀ := funext heq
  rw [hfun, heq t, laserRhs_zero_gain]
  refine hd_vec.congr_deriv ?_
  rw [Matrix.toEuclideanCLM_apply]
  change (-Complex.I • hatanoNelson N g γ).toEuclideanLin _ = _
  rw [map_smul, LinearMap.smul_apply]

/-- Zero-gain reduction: every forward solution of `laserRhs` with `Γ = 0` equals the linear
propagator trajectory `(propagator N g γ t).toEuclideanLin ψ₀` on `[0, ∞)`. -/
theorem eqOn_propagator_of_laserRhs_zero_gain (N : ℕ) (g γ : ℝ)
    {ψ : ℝ → EuclideanSpace ℂ (Fin N)} {ψ₀ : EuclideanSpace ℂ (Fin N)} (hψ0 : ψ 0 = ψ₀)
    (hψ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ψ (laserRhs N g γ 0 (ψ t)) (Set.Ici 0) t) :
    Set.EqOn ψ (fun t ↦ (propagator N g γ t).toEuclideanLin ψ₀) (Set.Ici 0) := by
  have hprop0 : (propagator N g γ 0).toEuclideanLin ψ₀ = ψ₀ := by
    rw [propagator_def, Complex.ofReal_zero, mul_zero, zero_smul, exp_zero, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply]
  exact ODE.eqOn_Ici_of_contDiffOn_open (U := Set.univ) isOpen_univ
    (contDiff_laserRhs N g γ 0).contDiffOn
    (fun t ht ↦ ⟨Set.mem_univ _, hψ t ht⟩)
    (fun t _ ↦ ⟨Set.mem_univ _, (hasDerivAt_propagator_toEuclideanLin N g γ ψ₀ t).hasDerivWithinAt⟩)
    (hψ0.trans hprop0.symm)

/-- Rescaled reciprocal (`g = 0`) nonlinear laser vector field induced by the gauge transformation
`φ = S⁻¹ ψ`. -/
def laserRhsRescaled (N : ℕ) (g γ : ℝ) (Γ : Fin N → ℝ) (φ : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  -Complex.I • ((hatanoNelson N 0 γ +
    Matrix.diagonal (fun i : Fin N ↦
      Complex.I * (Γ i : ℂ) /
        ((1 + Real.exp (-2 * g * ((i.1 : ℝ) + 1)) * ‖φ.ofLp i‖ ^ 2 : ℝ) : ℂ))).toEuclideanLin
      φ)

theorem laserRhsRescaled_def (N : ℕ) (g γ : ℝ) (Γ : Fin N → ℝ)
    (φ : EuclideanSpace ℂ (Fin N)) :
    laserRhsRescaled N g γ Γ φ =
      -Complex.I • ((hatanoNelson N 0 γ +
        Matrix.diagonal (fun i : Fin N ↦
          Complex.I * (Γ i : ℂ) /
            ((1 + Real.exp (-2 * g * ((i.1 : ℝ) + 1)) * ‖φ.ofLp i‖ ^ 2 : ℝ) : ℂ))).toEuclideanLin
          φ) := by
  rfl

/-- Exact intertwining of `laserRhs` with `laserRhsRescaled` under `S⁻¹ = gaugeMatrix N (-g)`. -/
theorem laserRhs_gauge_conj (N : ℕ) (g γ : ℝ) (Γ : Fin N → ℝ)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    (gaugeMatrix N (-g)).toEuclideanLin (laserRhs N g γ Γ ψ) =
      laserRhsRescaled N g γ Γ ((gaugeMatrix N (-g)).toEuclideanLin ψ) := by
  apply WithLp.ofLp_injective 2
  ext i
  let φ : EuclideanSpace ℂ (Fin N) := (gaugeMatrix N (-g)).toEuclideanLin ψ
  have hφ_i : φ.ofLp i = (Real.exp (g * ((i.1 : ℝ) + 1)) : ℂ) * ψ.ofLp i := by
    change (gaugeMatrix N (-g) *ᵥ ψ.ofLp) i = _
    rw [gaugeMatrix_def, Matrix.mulVec_diagonal, neg_neg]
  have hnorm_sq : ‖ψ.ofLp i‖ ^ 2 = Real.exp (-2 * g * ((i.1 : ℝ) + 1)) * ‖φ.ofLp i‖ ^ 2 := by
    rw [hφ_i, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
    rw [show (2 : ℕ) * (g * ((i.1 : ℝ) + 1)) = 2 * g * ((i.1 : ℝ) + 1) by push_cast; ring,
      ← mul_assoc, ← Real.exp_add,
      show -2 * g * ((i.1 : ℝ) + 1) + 2 * g * ((i.1 : ℝ) + 1) = 0 by ring,
      Real.exp_zero, one_mul]
  have hSψ : gaugeMatrix N g *ᵥ φ.ofLp = ψ.ofLp := by
    rw [show φ.ofLp = gaugeMatrix N (-g) *ᵥ ψ.ofLp from rfl, Matrix.mulVec_mulVec,
      gaugeMatrix_mul_neg, Matrix.one_mulVec]
  have hhop : (gaugeMatrix N (-g) *ᵥ (hatanoNelson N g γ *ᵥ ψ.ofLp)) i =
      (hatanoNelson N 0 γ *ᵥ φ.ofLp) i := by
    have h := congrFun (congrArg (· *ᵥ φ.ofLp)
      (gaugeMatrix_inv_mul_hatanoNelson_mul_gaugeMatrix N g γ)) i
    rwa [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSψ] at h
  have hlhs : ((gaugeMatrix N (-g)).toEuclideanLin (laserRhs N g γ Γ ψ)).ofLp i =
      (Real.exp (g * ((i.1 : ℝ) + 1)) : ℂ) * (laserRhs N g γ Γ ψ).ofLp i := by
    change (gaugeMatrix N (-g) *ᵥ (laserRhs N g γ Γ ψ).ofLp) i = _
    rw [gaugeMatrix_def, Matrix.mulVec_diagonal, neg_neg]
  have hrhs : (laserRhsRescaled N g γ Γ φ).ofLp i =
      -Complex.I * ((hatanoNelson N 0 γ *ᵥ φ.ofLp) i +
        (Complex.I * (Γ i : ℂ) /
          ((1 + Real.exp (-2 * g * ((i.1 : ℝ) + 1)) * ‖φ.ofLp i‖ ^ 2 : ℝ) : ℂ)) * φ.ofLp i) := by
    rw [laserRhsRescaled_def]
    change -Complex.I * ((hatanoNelson N 0 γ + _) *ᵥ φ.ofLp) i = _
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  have hS_hop : (Real.exp (g * ((i.1 : ℝ) + 1)) : ℂ) * (hatanoNelson N g γ *ᵥ ψ.ofLp) i =
      (hatanoNelson N 0 γ *ᵥ φ.ofLp) i := by
    rw [gaugeMatrix_def, Matrix.mulVec_diagonal, neg_neg] at hhop
    exact hhop
  rw [hlhs, laserRhs_ofLp_apply, hrhs, mul_add]
  have h1 : (Real.exp (g * ((i.1 : ℝ) + 1)) : ℂ) *
      (-Complex.I * (hatanoNelson N g γ *ᵥ ψ.ofLp) i) =
      -Complex.I * (hatanoNelson N 0 γ *ᵥ φ.ofLp) i := by
    rw [mul_left_comm, hS_hop]
  have h2 : (Real.exp (g * ((i.1 : ℝ) + 1)) : ℂ) *
      (((Γ i / (1 + ‖ψ.ofLp i‖ ^ 2) : ℝ) : ℂ) * ψ.ofLp i) =
      -Complex.I * ((Complex.I * (Γ i : ℂ) /
        ((1 + Real.exp (-2 * g * ((i.1 : ℝ) + 1)) * ‖φ.ofLp i‖ ^ 2 : ℝ) : ℂ)) * φ.ofLp i) := by
    rw [mul_left_comm, ← hφ_i, ← hnorm_sq, Complex.ofReal_div]
    calc ((Γ i : ℂ) / ((1 + ‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ)) * φ.ofLp i
      _ = (-(Complex.I * Complex.I) * (Γ i : ℂ) /
            ((1 + ‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ)) * φ.ofLp i := by
          rw [Complex.I_mul_I, neg_neg, one_mul]
      _ = -Complex.I * ((Complex.I * (Γ i : ℂ) /
            ((1 + ‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ)) * φ.ofLp i) := by ring
  rw [h1, h2, ← mul_add]

/-- Gauge equivalence of the nonlinear laser ODE: `ψ` solves `laserRhs N g γ Γ` iff
`φ = S⁻¹ ψ` solves the reciprocal (`g = 0`) ODE `laserRhsRescaled N g γ Γ`. -/
theorem hasDerivWithinAt_laserRhs_iff_rescaled (N : ℕ) (g γ : ℝ) (Γ : Fin N → ℝ)
    (ψ : ℝ → EuclideanSpace ℂ (Fin N)) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt ψ (laserRhs N g γ Γ (ψ t)) s t ↔
      HasDerivWithinAt (fun r ↦ (gaugeMatrix N (-g)).toEuclideanLin (ψ r))
        (laserRhsRescaled N g γ Γ ((gaugeMatrix N (-g)).toEuclideanLin (ψ t))) s t := by
  let Sinv : EuclideanSpace ℂ (Fin N) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (gaugeMatrix N (-g))).restrictScalars ℝ
  let S : EuclideanSpace ℂ (Fin N) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (gaugeMatrix N g)).restrictScalars ℝ
  have hSSinv : ∀ x : EuclideanSpace ℂ (Fin N), S (Sinv x) = x := fun x ↦
    WithLp.ofLp_injective 2 (by
      change gaugeMatrix N g *ᵥ (gaugeMatrix N (-g) *ᵥ x.ofLp) = x.ofLp
      rw [Matrix.mulVec_mulVec, gaugeMatrix_mul_neg, Matrix.one_mulVec])
  rw [← laserRhs_gauge_conj]
  constructor
  · intro h
    exact Sinv.hasFDerivAt.comp_hasDerivWithinAt t h
  · intro h
    have hcomp := (S.hasFDerivAt.comp_hasDerivWithinAt t h).congr
      (fun r _ ↦ (hSSinv (ψ r)).symm) (hSSinv (ψ t)).symm
    change HasDerivWithinAt ψ (S (Sinv (laserRhs N g γ Γ (ψ t)))) s t at hcomp
    rwa [hSSinv] at hcomp

/-- Exact right-edge-anchored gauge transformation `φ_i = exp(g (i + 1 - N)) ψ_i`. -/
def rightEdgeGauge (N : ℕ) (g : ℝ) (ψ : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ (Real.exp (g * ((i.1 : ℝ) + 1 - (N : ℝ))) : ℂ) * ψ.ofLp i)

theorem rightEdgeGauge_def (N : ℕ) (g : ℝ) (ψ : EuclideanSpace ℂ (Fin N)) :
    rightEdgeGauge N g ψ =
      WithLp.toLp 2
        (fun i : Fin N ↦ (Real.exp (g * ((i.1 : ℝ) + 1 - (N : ℝ))) : ℂ) * ψ.ofLp i) := by
  rfl

@[simp, grind =]
theorem rightEdgeGauge_apply (N : ℕ) (g : ℝ) (ψ : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (rightEdgeGauge N g ψ).ofLp i =
      (Real.exp (g * ((i.1 : ℝ) + 1 - (N : ℝ))) : ℂ) * ψ.ofLp i := by
  rfl

/-- Under single-site right-edge pumping (`Γ_i = 0` for `i + 1 ≠ N`), the nonlinear saturable
gain matrix is strictly invariant under `rightEdgeGauge N g`. -/
theorem laserGainMatrix_rightEdgeGauge_eq {N : ℕ} (g : ℝ) {Γ : Fin N → ℝ}
    (hΓ : ∀ i : Fin N, i.1 + 1 ≠ N → Γ i = 0) (ψ : EuclideanSpace ℂ (Fin N)) :
    laserGainMatrix N Γ (rightEdgeGauge N g ψ) = laserGainMatrix N Γ ψ := by
  ext i j
  rw [laserGainMatrix_apply, laserGainMatrix_apply]
  split_ifs with hij
  · subst hij
    by_cases hN : i.1 + 1 = N
    · have hexp : (i.1 : ℝ) + 1 - (N : ℝ) = 0 := by
        have : (i.1 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [rightEdgeGauge_apply, hexp, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
    · rw [hΓ i hN, Complex.ofReal_zero, mul_zero, zero_div, zero_div]
  · rfl

/-- Exact nonlinear eigenstate / steady-state gauge correspondence for right-edge pumping:
`ψ` satisfies `(H_g + H_{NL}(ψ)) ψ = E ψ` if and only if `φ = rightEdgeGauge N g ψ` satisfies
the reciprocal equation `(H_0 + H_{NL}(φ)) φ = E φ` with identical gain matrix and eigenvalue
`E`. -/
theorem nonlinear_rightEdge_eigen_iff {N : ℕ} (g γ : ℝ) {Γ : Fin N → ℝ}
    (hΓ : ∀ i : Fin N, i.1 + 1 ≠ N → Γ i = 0) (ψ : EuclideanSpace ℂ (Fin N)) (E : ℂ) :
    (hatanoNelson N g γ + laserGainMatrix N Γ ψ) *ᵥ ψ.ofLp = E • ψ.ofLp ↔
      (hatanoNelson N 0 γ + laserGainMatrix N Γ (rightEdgeGauge N g ψ)) *ᵥ
          (rightEdgeGauge N g ψ).ofLp = E • (rightEdgeGauge N g ψ).ofLp := by
  rw [laserGainMatrix_rightEdgeGauge_eq g hΓ ψ]
  let D : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal (fun i : Fin N ↦ (Real.exp (g * ((i.1 : ℝ) + 1 - (N : ℝ))) : ℂ))
  let Dinv : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal (fun i : Fin N ↦ (Real.exp (-g * ((i.1 : ℝ) + 1 - (N : ℝ))) : ℂ))
  have hDψ : D *ᵥ ψ.ofLp = (rightEdgeGauge N g ψ).ofLp := by
    ext i; simp [D, Matrix.mulVec_diagonal, rightEdgeGauge_apply]
  have hfac : D = (Real.exp (-g * (N : ℝ)) : ℂ) • gaugeMatrix N (-g) := by
    ext i j
    dsimp only [D]
    rw [Matrix.smul_apply, gaugeMatrix_apply]
    split_ifs with hij
    · subst hij
      simp only [Matrix.diagonal_apply_eq, smul_eq_mul, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hfac_inv : Dinv = (Real.exp (g * (N : ℝ)) : ℂ) • gaugeMatrix N g := by
    ext i j
    dsimp only [Dinv]
    rw [Matrix.smul_apply, gaugeMatrix_apply]
    split_ifs with hij
    · subst hij
      simp only [Matrix.diagonal_apply_eq, smul_eq_mul, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hscale : (Real.exp (g * (N : ℝ)) : ℂ) * (Real.exp (-g * (N : ℝ)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show g * (N : ℝ) + -g * (N : ℝ) = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  have hDinv_mul : Dinv * D = 1 := by
    rw [hfac, hfac_inv, smul_mul_smul_comm, hscale, one_smul, gaugeMatrix_mul_neg]
  have hDDinv : D * hatanoNelson N g γ * Dinv = hatanoNelson N 0 γ := by
    rw [hfac, hfac_inv, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, hscale,
      one_smul]
    exact gaugeMatrix_inv_mul_hatanoNelson_mul_gaugeMatrix N g γ
  have hconj : D * (hatanoNelson N g γ + laserGainMatrix N Γ ψ) * Dinv =
      hatanoNelson N 0 γ + laserGainMatrix N Γ ψ := by
    rw [Matrix.mul_add, Matrix.add_mul, hDDinv]
    congr 1
    have hDL : D * laserGainMatrix N Γ ψ = laserGainMatrix N Γ ψ * D := by
      dsimp only [D]
      rw [laserGainMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact mul_comm _ _
    have hDD : D * Dinv = 1 := by
      rw [hfac, hfac_inv, smul_mul_smul_comm, mul_comm (Real.exp (-g * (N : ℝ)) : ℂ),
        hscale, one_smul]
      simpa using gaugeMatrix_mul_neg N (-g)
    rw [hDL, Matrix.mul_assoc, hDD, Matrix.mul_one]
  have hDinv_phi : Dinv *ᵥ (rightEdgeGauge N g ψ).ofLp = ψ.ofLp := by
    rw [← hDψ, Matrix.mulVec_mulVec, hDinv_mul, Matrix.one_mulVec]
  constructor
  · intro h
    calc (hatanoNelson N 0 γ + laserGainMatrix N Γ ψ) *ᵥ (rightEdgeGauge N g ψ).ofLp
      _ = (D * (hatanoNelson N g γ + laserGainMatrix N Γ ψ) * Dinv) *ᵥ
            (rightEdgeGauge N g ψ).ofLp := by rw [hconj]
      _ = D *ᵥ ((hatanoNelson N g γ + laserGainMatrix N Γ ψ) *ᵥ ψ.ofLp) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDinv_phi]
      _ = D *ᵥ (E • ψ.ofLp) := by rw [h]
      _ = E • (rightEdgeGauge N g ψ).ofLp := by rw [Matrix.mulVec_smul, hDψ]
  · intro h
    have hmul : Dinv *ᵥ ((hatanoNelson N 0 γ + laserGainMatrix N Γ ψ) *ᵥ
        (rightEdgeGauge N g ψ).ofLp) = Dinv *ᵥ (E • (rightEdgeGauge N g ψ).ofLp) := by rw [h]
    have hleft : Dinv *ᵥ ((hatanoNelson N 0 γ + laserGainMatrix N Γ ψ) *ᵥ
        (rightEdgeGauge N g ψ).ofLp) =
        (hatanoNelson N g γ + laserGainMatrix N Γ ψ) *ᵥ ψ.ofLp := by
      rw [← hconj, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDinv_phi,
        Matrix.mulVec_mulVec, hDinv_mul, Matrix.one_mulVec]
    rw [hleft, Matrix.mulVec_smul, hDinv_phi] at hmul
    exact hmul

/-- Exact site-wise intensity scaling between `ψ` and its right-edge-anchored reciprocal gauge
image `rightEdgeGauge N g ψ`. -/
theorem norm_sq_apply_eq_exp_mul_rightEdgeGauge (N : ℕ) (g : ℝ)
    (ψ : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    ‖ψ.ofLp i‖ ^ 2 =
      Real.exp (2 * g * ((N : ℝ) - 1 - (i.1 : ℝ))) * ‖(rightEdgeGauge N g ψ).ofLp i‖ ^ 2 := by
  rw [rightEdgeGauge_apply, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
  have h0 : 2 * g * ((N : ℝ) - 1 - (i.1 : ℝ)) + (2 : ℕ) * (g * ((i.1 : ℝ) + 1 - (N : ℝ))) = 0 := by
    push_cast; ring
  rw [h0, Real.exp_zero, one_mul]

/-- Exact left-edge (`i = 0`) amplification factor `e^{2 g (N - 1)}` relative to the reciprocal
gauge image `rightEdgeGauge N g ψ`. -/
theorem norm_sq_apply_zero_eq_exp_mul_rightEdgeGauge {N : ℕ} (hN : 1 ≤ N) (g : ℝ)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    ‖ψ.ofLp ⟨0, hN⟩‖ ^ 2 =
      Real.exp (2 * g * ((N : ℝ) - 1)) * ‖(rightEdgeGauge N g ψ).ofLp ⟨0, hN⟩‖ ^ 2 := by
  simpa using norm_sq_apply_eq_exp_mul_rightEdgeGauge N g ψ ⟨0, hN⟩

/-- Total optical power comparison for `1 ≤ N` and `0 ≤ g` between `ψ` and `rightEdgeGauge N g ψ`:
`‖φ‖² ≤ ‖ψ‖²`, `e^{2 g (N - 1)} |φ_0|² ≤ ‖ψ‖²`, and `‖ψ‖² ≤ e^{2 g (N - 1)} ‖φ‖²`. -/
theorem norm_sq_rightEdgeGauge_bounds {N : ℕ} (hN : 1 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    ‖rightEdgeGauge N g ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 ∧
      Real.exp (2 * g * ((N : ℝ) - 1)) * ‖(rightEdgeGauge N g ψ).ofLp ⟨0, hN⟩‖ ^ 2 ≤ ‖ψ‖ ^ 2 ∧
      ‖ψ‖ ^ 2 ≤ Real.exp (2 * g * ((N : ℝ) - 1)) * ‖rightEdgeGauge N g ψ‖ ^ 2 := by
  have hsum : ‖ψ‖ ^ 2 = ∑ i : Fin N,
      Real.exp (2 * g * ((N : ℝ) - 1 - (i.1 : ℝ))) * ‖(rightEdgeGauge N g ψ).ofLp i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ norm_sq_apply_eq_exp_mul_rightEdgeGauge N g ψ i
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_le : (i.1 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (i.2 : i.1 + 1 ≤ N)
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by nlinarith))
  · rw [← norm_sq_apply_zero_eq_exp_mul_rightEdgeGauge hN g ψ, EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖ψ.ofLp i‖)
      (Finset.mem_univ (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩ : Fin N))
  · rw [hsum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hexp : Real.exp (2 * g * ((N : ℝ) - 1 - (i.1 : ℝ))) ≤
        Real.exp (2 * g * ((N : ℝ) - 1)) := by
      rw [Real.exp_le_exp]; nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
    exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)

/-! ### Section VII: Passive PT-Symmetric Reciprocal Lattice -/

/-- Conjugate transpose of the passive PT-symmetric lattice `ptLattice N κ γ`. -/
theorem ptLattice_conjTranspose (N : ℕ) (κ γ : ℝ) :
    (ptLattice N κ γ)ᴴ =
      Matrix.tridiagToeplitz N (κ : ℂ) 0 (κ : ℂ) -
        Matrix.diagonal (fun i : Fin N ↦ -Complex.I * (γ : ℂ) * (1 + (-1 : ℂ) ^ (i.1 + 1))) := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.sub_apply]
  rcases eq_or_ne i j with rfl | hne
  · rw [ptLattice_apply_self, Matrix.tridiagToeplitz_apply_self, Matrix.diagonal_apply_eq,
      zero_sub]
    have hpow : star ((-1 : ℂ) ^ (i.1 + 1)) = (-1 : ℂ) ^ (i.1 + 1) := by simp
    simp [hpow]
  · rw [Matrix.diagonal_apply_ne _ hne, sub_zero]
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · by_cases h1 : i.1 + 1 = j.1
      · rw [ptLattice_apply_lower κ γ h1, Matrix.tridiagToeplitz_apply_upper _ _ _ h1,
          RCLike.star_def, Complex.conj_ofReal]
      · rw [ptLattice_apply_of_dist_gt κ γ (Or.inr (by omega)),
          Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inl (by omega)), star_zero]
    · exact False.elim (hne (Fin.ext heq))
    · by_cases h1 : j.1 + 1 = i.1
      · rw [ptLattice_apply_upper κ γ h1, Matrix.tridiagToeplitz_apply_lower _ _ _ h1,
          RCLike.star_def, Complex.conj_ofReal]
      · rw [ptLattice_apply_of_dist_gt κ γ (Or.inl (by omega)),
          Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inr (by omega)), star_zero]

/-- Explicit `(0, 1)` entry of the nonnormality commutator `[H_{PT}, H_{PT}†]`. -/
theorem ptLattice_commutator_conjTranspose_apply_zero_one {N : ℕ} (hN : 2 ≤ N) (κ γ : ℝ) :
    (ptLattice N κ γ * (ptLattice N κ γ)ᴴ - (ptLattice N κ γ)ᴴ * ptLattice N κ γ)
      ⟨0, by omega⟩ ⟨1, by omega⟩ = 4 * Complex.I * (κ : ℂ) * (γ : ℂ) := by
  let T : Matrix (Fin N) (Fin N) ℂ := Matrix.tridiagToeplitz N (κ : ℂ) 0 (κ : ℂ)
  let d : Fin N → ℂ := fun i ↦ -Complex.I * (γ : ℂ) * (1 + (-1 : ℂ) ^ (i.1 + 1))
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal d
  have hcomm : ptLattice N κ γ * (ptLattice N κ γ)ᴴ - (ptLattice N κ γ)ᴴ * ptLattice N κ γ =
      (2 : ℂ) • (D * T - T * D) := by
    rw [ptLattice_conjTranspose, ptLattice_def]
    change (T + D) * (T - D) - (T - D) * (T + D) = (2 : ℂ) • (D * T - T * D)
    rw [show (2 : ℂ) = (1 + 1 : ℂ) by norm_num, add_smul, one_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hcomm, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    smul_eq_mul]
  have hT01 : T ⟨0, by omega⟩ ⟨1, by omega⟩ = (κ : ℂ) :=
    Matrix.tridiagToeplitz_apply_upper (κ : ℂ) 0 (κ : ℂ) rfl
  have hd0 : d ⟨0, by omega⟩ = 0 := by simp [d]
  have hd1 : d ⟨1, by omega⟩ = -2 * Complex.I * (γ : ℂ) := by
    simp only [d, Nat.reduceAdd]; norm_num; ring
  rw [hT01, hd0, hd1]
  ring

/-- The passive PT-symmetric lattice `ptLattice N κ γ` is nonnormal whenever `N ≥ 2`, `κ ≠ 0`,
and `γ ≠ 0`. -/
theorem not_isStarNormal_ptLattice {N : ℕ} (hN : 2 ≤ N) {κ γ : ℝ} (hκ : κ ≠ 0) (hγ : γ ≠ 0) :
    ¬ IsStarNormal (ptLattice N κ γ) := by
  intro hnorm
  have h01 := ptLattice_commutator_conjTranspose_apply_zero_one hN κ γ
  have hcomm : ptLattice N κ γ * (ptLattice N κ γ)ᴴ - (ptLattice N κ γ)ᴴ * ptLattice N κ γ = 0 :=
    sub_eq_zero.mpr hnorm.star_comm_self.eq.symm
  rw [hcomm, Matrix.zero_apply] at h01
  have hne : (4 * Complex.I * (κ : ℂ) * (γ : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hκ)) (Complex.ofReal_ne_zero.mpr hγ)
  exact hne h01.symm

/-- Exact Hermitian part of `-i • H_{PT}`: the symmetric hopping cancels, leaving the diagonal
passive loss matrix `diag(-γ (1 + (-1)^{i+1}))`. -/
theorem hermitianPart_neg_I_smul_ptLattice (N : ℕ) (κ γ : ℝ) :
    (-Complex.I • ptLattice N κ γ).hermitianPart =
      Matrix.diagonal (fun i : Fin N ↦ ((-γ * (1 + (-1 : ℝ) ^ (i.1 + 1)) : ℝ) : ℂ)) := by
  rw [Matrix.hermitianPart_def, Matrix.conjTranspose_smul, ptLattice_conjTranspose, ptLattice_def,
    star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    have hpow : ((-1 : ℂ) ^ (i.1 + 1)) = (((-1 : ℝ) ^ (i.1 + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hpow]
    set s : ℂ := (((-1 : ℝ) ^ (i.1 + 1) : ℝ) : ℂ)
    calc (1 / 2 : ℂ) * (-Complex.I * (tridiagToeplitz N (κ : ℂ) 0 (κ : ℂ) i i +
            -Complex.I * (γ : ℂ) * (1 + s)) +
          Complex.I * (tridiagToeplitz N (κ : ℂ) 0 (κ : ℂ) i i -
            -Complex.I * (γ : ℂ) * (1 + s)))
      _ = (Complex.I * Complex.I) * (γ : ℂ) * (1 + s) := by ring
      _ = ((-γ * (1 + (-1 : ℝ) ^ (i.1 + 1)) : ℝ) : ℂ) := by
          rw [Complex.I_mul_I]; dsimp [s]; push_cast; ring
  · ring

private lemma re_inner_neg_I_smul_ptLattice (N : ℕ) (κ γ : ℝ)
    (x : EuclideanSpace ℂ (Fin N)) :
    (⟪x, (-Complex.I • ptLattice N κ γ).toEuclideanLin x⟫_ℂ).re =
      ∑ i : Fin N, (-γ * (1 + (-1 : ℝ) ^ (i.1 + 1))) * ‖x.ofLp i‖ ^ 2 := by
  have h1 : (⟪x, (-Complex.I • ptLattice N κ γ).toEuclideanLin x⟫_ℂ).re =
      (⟪x, (-Complex.I • ptLattice N κ γ).hermitianPart.toEuclideanLin x⟫_ℂ).re := by
    rw [Matrix.hermitianPart_def]
    exact (-Complex.I • ptLattice N κ γ).re_inner_hermitianPart x
  rw [h1, hermitianPart_neg_I_smul_ptLattice, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec_diagonal, mul_assoc, Complex.re_ofReal_mul, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- For every passive PT lattice (`1 ≤ N`, `0 ≤ γ`), the numerical ordinate vanishes:
`ω(H_{PT}) = sup {0, -2γ} = 0`. -/
theorem numericalOrdinate_ptLattice {N : ℕ} (hN : 1 ≤ N) (κ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    numericalOrdinate (ptLattice N κ γ) = 0 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [numericalOrdinate_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨x, _, hxeq⟩ :=
      Matrix.exists_norm_one_re_inner_eq_reactivity (-Complex.I • ptLattice N κ γ)
    rw [← hxeq]
    change (⟪x, (-Complex.I • ptLattice N κ γ).toEuclideanLin x⟫_ℂ).re ≤ 0
    rw [re_inner_neg_I_smul_ptLattice]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hpow : -1 ≤ (-1 : ℝ) ^ (i.1 + 1) := by
      rcases neg_one_pow_eq_or ℝ (i.1 + 1) with h | h <;> linarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  · let e₀ : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hle := Matrix.re_inner_le_reactivity (-Complex.I • ptLattice N κ γ) e₀
    rw [he₀_norm, one_pow, mul_one] at hle
    have hre0 : RCLike.re ⟪e₀, (-Complex.I • ptLattice N κ γ).toEuclideanLin e₀⟫_ℂ = 0 := by
      change (⟪e₀, (-Complex.I • ptLattice N κ γ).toEuclideanLin e₀⟫_ℂ).re = 0
      rw [re_inner_neg_I_smul_ptLattice]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases eq_or_ne i ⟨0, hN⟩ with rfl | hne
      · simp
      · have h0 : e₀.ofLp i = 0 := by simp [e₀, EuclideanSpace.single, hne]
        simp [h0]
    linarith

/-- Two-sided power envelope for the passive PT lattice (`1 ≤ N`, `0 ≤ γ`, `0 ≤ t`):
`exp(t * α(H_{PT})) ≤ ‖exp(-i t H_{PT})‖ ≤ exp(t * ω(H_{PT})) = 1`. -/
theorem exp_smul_spectralOrdinate_le_maxPower_ptLattice_le_one {N : ℕ} (hN : 1 ≤ N) (κ : ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * spectralOrdinate (ptLattice N κ γ)) ≤
        ‖exp ((-Complex.I * (t : ℂ)) • ptLattice N κ γ)‖ ∧
      ‖exp ((-Complex.I * (t : ℂ)) • ptLattice N κ γ)‖ ≤ 1 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hbr := Matrix.exp_smul_spectralAbscissa_le_exp_smul_reactivity
    (-Complex.I • ptLattice N κ γ) ht
  simp only [Complex.coe_algebraMap] at hbr
  have hsmul : (t : ℂ) • (-Complex.I • ptLattice N κ γ) =
      (-Complex.I * (t : ℂ)) • ptLattice N κ γ := by
    rw [smul_smul, mul_comm]
  have hω : (-Complex.I • ptLattice N κ γ).reactivity = 0 := by
    simpa only [numericalOrdinate_def] using numericalOrdinate_ptLattice hN κ hγ
  rw [hsmul] at hbr
  exact ⟨by simpa only [spectralOrdinate_def] using hbr.1,
    by simpa only [hω, mul_zero, Real.exp_zero] using hbr.2⟩

private lemma ptLattice_mulVec_even_row {N : ℕ} (κ γ : ℝ) {v : Fin N → ℂ}
    (hv : ∀ j : Fin N, j.1 % 2 = 1 → v j = 0) {i : Fin N} (hi : i.1 % 2 = 0) :
    (ptLattice N κ γ *ᵥ v) i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · by_cases h1 : i.1 + 1 = j.1
    · rw [hv j (by omega), mul_zero]
    · rw [ptLattice_apply_of_dist_gt κ γ (Or.inl (by omega)), zero_mul]
  · obtain rfl : i = j := Fin.ext heq
    rw [ptLattice_apply_self]
    have hodd : Odd (i.1 + 1) := by
      obtain ⟨q, hq⟩ := Nat.even_iff.mpr hi; exact ⟨q, by omega⟩
    rw [hodd.neg_one_pow]; simp
  · by_cases h1 : j.1 + 1 = i.1
    · rw [hv j (by omega), mul_zero]
    · rw [ptLattice_apply_of_dist_gt κ γ (Or.inr (by omega)), zero_mul]

private lemma ptLattice_mulVec_odd_row {N : ℕ} (κ γ : ℝ) {v : Fin N → ℂ}
    (hv : ∀ j : Fin N, j.1 % 2 = 1 → v j = 0) {i : Fin N} (hi : i.1 % 2 = 1) :
    (ptLattice N κ γ *ᵥ v) i =
      (κ : ℂ) * v ⟨i.1 - 1, by omega⟩ +
        if h : i.1 + 1 < N then (κ : ℂ) * v ⟨i.1 + 1, h⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  let j₁ : Fin N := ⟨i.1 - 1, by omega⟩
  have hj₁_eq : j₁.1 = i.1 - 1 := rfl
  have hother : ∀ j : Fin N, j ≠ j₁ → j.1 ≠ i.1 + 1 → ptLattice N κ γ i j * v j = 0 := by
    intro j hj₁ hj₂
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · rw [ptLattice_apply_of_dist_gt κ γ (Or.inl (by omega)), zero_mul]
    · obtain rfl : i = j := Fin.ext heq; rw [hv i hi, mul_zero]
    · by_cases h1 : j.1 + 1 = i.1
      · exact False.elim (hj₁ (Fin.ext (by omega)))
      · rw [ptLattice_apply_of_dist_gt κ γ (Or.inr (by omega)), zero_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), ptLattice_apply_lower κ γ (by omega)]
  congr 1
  by_cases hltN : i.1 + 1 < N
  · rw [dite_eq_left hltN]
    let j₂ : Fin N := ⟨i.1 + 1, hltN⟩
    have hj₁₂ : j₁ ≠ j₂ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
    rw [Finset.sum_eq_single j₂
      (fun j hj hj₂ ↦ hother j (Finset.mem_erase.mp hj).1 fun h ↦ hj₂ (Fin.ext h))
      (fun h ↦ False.elim (h (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ _⟩))),
      ptLattice_apply_upper κ γ rfl]
  · rw [dite_eq_right hltN]
    exact Finset.sum_eq_zero fun j hj ↦ hother j (Finset.mem_erase.mp hj).1 (by omega)

/-- **Parity dichotomy (even lattice)**: for any even `N ≥ 2` with `κ ≠ 0` and `γ > 0`, every
eigenvalue of `H_{PT}` has strictly negative imaginary part, so `α(H_{PT}) < 0`. -/
theorem spectralOrdinate_ptLattice_lt_zero_of_even {N : ℕ} (hN : 2 ≤ N) (hEven : Even N)
    {κ : ℝ} (hκ : κ ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    spectralOrdinate (ptLattice N κ γ) < 0 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  rw [spectralOrdinate_def, Matrix.spectralAbscissa_lt_iff_forall_re_lt]
  intro z hz
  have hz_eig := hz
  rw [Matrix.toComplex_complex, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hz_eig
  obtain ⟨v, hv_ne, hv_eq⟩ := hz_eig
  have hEig : (-Complex.I • ptLattice N κ γ) *ᵥ v = z • v := by
    ext i
    have h0 := congrFun hv_eq i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.zero_apply,
      sub_eq_zero] at h0
    exact h0.symm
  have hRe_nonpos : z.re ≤ 0 := by
    have hle := Matrix.re_le_spectralAbscissa (A := -Complex.I • ptLattice N κ γ) (z := z)
      (by simpa only [Matrix.toComplex_complex] using hz)
    have hω : (-Complex.I • ptLattice N κ γ).reactivity = 0 := by
      simpa only [numericalOrdinate_def] using numericalOrdinate_ptLattice (by omega) κ hγ.le
    exact hle.trans ((Matrix.spectralAbscissa_le_reactivity _).trans hω.le)
  rcases hRe_nonpos.lt_or_eq with hlt | hz_re
  · exact hlt
  · exfalso
    let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
    have hinner_left :
        (⟪x, (-Complex.I • ptLattice N κ γ).toEuclideanLin x⟫_ℂ).re = 0 := by
      have hAx : (-Complex.I • ptLattice N κ γ).toEuclideanLin x = z • x :=
        WithLp.ofLp_injective 2 (by change (-Complex.I • ptLattice N κ γ) *ᵥ v = z • v; exact hEig)
      rw [hAx, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, hz_re, zero_mul]
    rw [re_inner_neg_I_smul_ptLattice] at hinner_left
    have hterm_nonpos : ∀ i : Fin N,
        (-γ * (1 + (-1 : ℝ) ^ (i.1 + 1))) * ‖x.ofLp i‖ ^ 2 ≤ 0 := fun i ↦ by
      have hpow : -1 ≤ (-1 : ℝ) ^ (i.1 + 1) := by
        rcases neg_one_pow_eq_or ℝ (i.1 + 1) with h | h <;> linarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith)) (sq_nonneg _)
    have hterm_zero : ∀ i : Fin N,
        (-γ * (1 + (-1 : ℝ) ^ (i.1 + 1))) * ‖x.ofLp i‖ ^ 2 = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonpos (fun j _ ↦ hterm_nonpos j)).mp hinner_left i
        (Finset.mem_univ i)
    have hv_odd : ∀ i : Fin N, i.1 % 2 = 1 → v i = 0 := fun i hi ↦ by
      have hpow : (-1 : ℝ) ^ (i.1 + 1) = 1 :=
        Even.neg_one_pow ⟨i.1 / 2 + 1, by omega⟩
      have hi0 := hterm_zero i
      rw [hpow] at hi0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith : ‖x.ofLp i‖ ^ 2 = 0))
    let μ : ℂ := Complex.I * z
    have hH_eig : ptLattice N κ γ *ᵥ v = μ • v := by
      ext i
      have h0 := congrArg (Complex.I * ·) (congrFun hEig i)
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at h0
      simp only [μ, Pi.smul_apply, smul_eq_mul]
      calc (ptLattice N κ γ *ᵥ v) i
        _ = (Complex.I * (-Complex.I)) * (ptLattice N κ γ *ᵥ v) i := by
            rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul]
        _ = Complex.I * (-Complex.I * (ptLattice N κ γ *ᵥ v) i) := by ring
        _ = (Complex.I * z) * v i := by rw [h0, Pi.smul_apply, smul_eq_mul]; ring
    have hv_zero : ∀ i : Fin N, v i = 0 := by
      by_cases hμ : μ = 0
      · rw [hμ, zero_smul] at hH_eig
        obtain ⟨m, hm⟩ := hEven
        have hv_even_down : ∀ k : ℕ, k < m → v ⟨2 * (m - 1 - k), by omega⟩ = 0 := by
          intro k
          induction k with
          | zero =>
            intro hk
            let i : Fin N := ⟨2 * m - 1, by omega⟩
            have hi_odd : i.1 % 2 = 1 := by dsimp [i]; omega
            have hrow := congrFun hH_eig i
            rw [ptLattice_mulVec_odd_row κ γ hv_odd hi_odd,
              dite_eq_right (by dsimp [i]; omega), add_zero, Pi.zero_apply] at hrow
            have hidx : (⟨i.1 - 1, by omega⟩ : Fin N) = ⟨2 * (m - 1 - 0), by omega⟩ :=
              Fin.ext (by dsimp [i]; omega)
            rw [hidx] at hrow
            exact (mul_eq_zero.mp hrow).resolve_left (Complex.ofReal_ne_zero.mpr hκ)
          | succ k ih =>
            intro hk
            have hprev := ih (by omega)
            let i : Fin N := ⟨2 * (m - 1 - (k + 1)) + 1, by omega⟩
            have hi_odd : i.1 % 2 = 1 := by dsimp [i]; omega
            have hltN : i.1 + 1 < N := by dsimp [i]; omega
            have hrow := congrFun hH_eig i
            rw [ptLattice_mulVec_odd_row κ γ hv_odd hi_odd, dite_eq_left hltN,
              Pi.zero_apply] at hrow
            have hidx₁ : (⟨i.1 - 1, by omega⟩ : Fin N) = ⟨2 * (m - 1 - (k + 1)), by omega⟩ :=
              Fin.ext (Nat.add_sub_cancel _ 1)
            have hidx₂ : (⟨i.1 + 1, hltN⟩ : Fin N) = ⟨2 * (m - 1 - k), by omega⟩ :=
              Fin.ext (by dsimp [i]; omega)
            rw [hidx₁, hidx₂, hprev, mul_zero, add_zero] at hrow
            exact (mul_eq_zero.mp hrow).resolve_left (Complex.ofReal_ne_zero.mpr hκ)
        intro i
        rcases Nat.even_or_odd i.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hi_eq : i = ⟨2 * (m - 1 - (m - 1 - q)), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq]; exact hv_even_down (m - 1 - q) (by omega)
        · exact hv_odd i (by omega)
      · intro i
        rcases Nat.mod_two_eq_zero_or_one i.1 with hi_even | hi_odd
        · have hrow := congrFun hH_eig i
          rw [ptLattice_mulVec_even_row κ γ hv_odd hi_even, Pi.smul_apply, smul_eq_mul] at hrow
          exact (mul_eq_zero.mp hrow.symm).resolve_left hμ
        · exact hv_odd i hi_odd
    exact hv_ne (funext hv_zero)

/-- **Odd-length zero mode**: on any odd-length passive PT lattice `N = 2 * m + 1`, the staggered
sublattice vector `v_{2k} = (-1)^k`, `v_{2k+1} = 0` lies in `ker(H_{PT})`, so
`0 ∈ spectrum ℂ (ptLattice (2 * m + 1) κ γ)`. -/
theorem zero_mem_spectrum_ptLattice_of_odd (m : ℕ) (κ γ : ℝ) :
    (0 : ℂ) ∈ spectrum ℂ (ptLattice (2 * m + 1) κ γ) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  let v : Fin (2 * m + 1) → ℂ := fun i ↦ if i.1 % 2 = 0 then (-1 : ℂ) ^ (i.1 / 2) else 0
  have hv_odd : ∀ j : Fin (2 * m + 1), j.1 % 2 = 1 → v j = 0 := fun j hj ↦ by simp [v, hj]
  refine ⟨v, fun h0 ↦ ?_, ?_⟩
  · have h00 := congrFun h0 ⟨0, by omega⟩
    simp [v] at h00
  · ext i
    rw [Pi.zero_apply]
    rcases Nat.mod_two_eq_zero_or_one i.1 with hi_even | hi_odd
    · exact ptLattice_mulVec_even_row κ γ hv_odd hi_even
    · have hlt : i.1 + 1 < 2 * m + 1 := by omega
      rw [ptLattice_mulVec_odd_row κ γ hv_odd hi_odd, dite_eq_left hlt]
      have hj₁ : (i.1 - 1) % 2 = 0 := by omega
      have hj₂ : (i.1 + 1) % 2 = 0 := by omega
      have hdiv : (i.1 + 1) / 2 = (i.1 - 1) / 2 + 1 := by omega
      simp only [v, hj₁, hj₂, hdiv, ↓reduceIte, pow_succ]
      ring

/-- **Compiled-source erratum (Section VII)**: on every odd-length passive PT lattice
`N = 2 * m + 1`, the spectral ordinate equals `0` for all `κ ∈ ℝ` and `γ ≥ 0`, refuting the
paper's unqualified claim `α(H_{PT}) < 0`. -/
theorem erratum_spectralOrdinate_ptLattice_odd (m : ℕ) (κ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    spectralOrdinate (ptLattice (2 * m + 1) κ γ) = 0 := by
  have : Nonempty (Fin (2 * m + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  refine le_antisymm ?_ ?_
  · have hω : (-Complex.I • ptLattice (2 * m + 1) κ γ).reactivity = 0 := by
      simpa only [numericalOrdinate_def] using
        numericalOrdinate_ptLattice (Nat.succ_le_succ (Nat.zero_le _)) κ hγ
    rw [spectralOrdinate_def]
    exact (Matrix.spectralAbscissa_le_reactivity _).trans hω.le
  · have h0 : (0 : ℂ) ∈ spectrum ℂ (-Complex.I • ptLattice (2 * m + 1) κ γ) := by
      have hz := zero_mem_spectrum_ptLattice_of_odd m κ γ
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff]
        at hz ⊢
      intro hprod
      apply hz
      rw [Matrix.isUnit_iff_isUnit_det] at hprod ⊢
      rw [Matrix.det_smul] at hprod
      have hpow : (-Complex.I) ^ Fintype.card (Fin (2 * m + 1)) ≠ 0 :=
        pow_ne_zero _ (by simp [Complex.I_ne_zero])
      exact (IsUnit.mul_iff.mp hprod).2
    have hre := Matrix.re_le_spectralAbscissa (A := -Complex.I • ptLattice (2 * m + 1) κ γ)
      (z := 0) (by simpa only [Matrix.toComplex_complex] using h0)
    simpa only [Complex.zero_re, spectralOrdinate_def] using hre

end Papers.arxiv_2206_11879
