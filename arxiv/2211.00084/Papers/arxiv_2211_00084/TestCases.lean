module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando V. Ravelo, Pedro S. Peixoto,
   Martin Schreiber, "An explicit exponential time integrator based on Faber polynomials and its
   application to seismic wave modelling", arXiv:2211.00084, https://arxiv.org/abs/2211.00084.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Appendix A.3 Numerical Benchmarks (Test Cases #1–#7)

Formalization of the seven seismic wave benchmark experiments (Test Cases #1–#7) from Section 3.3,
Section 4.2, Section 5, and Appendix A.3 of Ravelo, Peixoto, and Schreiber (`arXiv:2211.00084`),
verified under standard Lean axioms.

## Main declarations

* **Shared benchmark constants and building blocks**:
  `tcPMLDelta`, `tcPMLBeta0`, `tcRickerFreq`, `tcDomain1D`, `tcDomain2D`,
  `expBump1D`, `expBump2D`, `rickerWavelet`, and `rickerWaveletMissingPiSq`.
* **Smoothness and compact-support theorems**:
  `contDiff_expBump1D`, `tsupport_expBump1D_subset`, `hasCompactSupport_expBump1D`,
  `contDiff_expBump2D`, `tsupport_expBump2D_subset`, `hasCompactSupport_expBump2D`,
  `contDiff_rickerWavelet`, `rickerWavelet_at_center`.
* **Test Cases #1–#7 profiles, initial conditions, and source terms**:
  `tc1Velocity`, `tc1Initial`, `tc1Source`, `contDiff_tc1Initial`,
  `tc2Velocity`, `tc2Initial`, `tc2Source`, `contDiff_tc2Initial`, `hasCompactSupport_tc2Initial`,
  `tc3Velocity`, `tc3Initial`, `tc3Source`, `contDiff_tc3Source`,
  `hasCompactSupport_tc3Source_space`,
  `tc4Velocity`, `tc4Initial`, `tc4Source`, `contDiff_tc4Initial`, `hasCompactSupport_tc4Initial`,
  `IsTc5VelocityLiteralBranch`, `isTc5VelocityLiteralBranch_iff`, `tc5VelocityRepaired`,
  `tc5VelocityDepth`, `tc5Initial`, `tc5Source`, `contDiff_tc5Initial`,
  `hasCompactSupport_tc5Initial`,
  `tc6Velocity`, `tc6Initial`, `tc6Source`, `contDiff_tc6Source`,
  `hasCompactSupport_tc6Source_space`,
  `tc7Density`, `IsTc7MuLiteralBranch`, `isTc7MuLiteralBranch_iff`,
  `IsTc7LambdaLiteralBranch`, `isTc7LambdaLiteralBranch_iff`,
  `tc7MuRepaired`, `tc7LambdaRepaired`, `tc7MuDepth`, `tc7LambdaDepth`,
  `tc7Initial`, `tc7Source`, `contDiff_tc7Source`, `hasCompactSupport_tc7Source_space`.
* **Maximum velocity and elastic wave-speed relations (Section 4.2 & Section 5)**:
  `tc1Velocity_max`, `tc2Velocity_max`, `tc3Velocity_max`, `tc3Velocity_max_eq_two_mul_tc1`,
  `tc4Velocity_max`, `tc5VelocityRepaired_max`, `tc5VelocityDepth_values`,
  `tc5VelocityDepth_max`, `tc6Velocity_max`, `tc7Density_pos`,
  `tc7MuRepaired_pos`, `tc7LambdaRepaired_pos`, `tc7PWaveSpeedSq`, `tc7SWaveSpeedSq`,
  `tc7PWaveSpeedSq_pos`, `tc7PWaveSpeedSq_max`, `tc7SWaveSpeedSq_pos_and_max`,
  `tc7MuDepth_pos`, `tc7LambdaDepth_pos`, `tc7PWaveSpeedSqDepth`, `tc7SWaveSpeedSqDepth`,
  `tc7PWaveSpeedSqDepth_max`, `tc7SWaveSpeedSqDepth_pos_and_max`.
* **Source-errata counterexamples (Appendix A.3)**:
  `not_exists_tc5_middle_branch`, `isTc5VelocityLiteralBranch_multivalued`,
  `isTc7MuLiteralBranch_multivalued`, `isTc7LambdaLiteralBranch_multivalued`,
  `rickerWaveletMissingPiSq_ne_rickerWavelet`.

## Source correspondence

* `manuscript_Faber_polynomials.tex`:
  - Section 3.3:
    Test Cases #1–#7 overview, shared PML parameters `tcPMLDelta`, `tcPMLBeta0`, `tcRickerFreq`,
    and spatial domains `tcDomain1D`, `tcDomain2D`.
  - Section 4.2 (line 692) & Section 5:
    maximum medium velocities (`tc1Velocity_max`–`tc6Velocity_max`,
    `tc3Velocity_max_eq_two_mul_tc1`) and elastic P- and S-wave speed bounds (`tc7PWaveSpeedSq`,
    `tc7SWaveSpeedSq`, `tc7PWaveSpeedSq_pos`, `tc7PWaveSpeedSq_max`,
    `tc7SWaveSpeedSq_pos_and_max`, and the Depth-coordinate companions `tc7PWaveSpeedSqDepth`,
    `tc7SWaveSpeedSqDepth`).
  - Section 5.3 ("The corner model", `figures/vel_map.pdf`) &
    Appendix A.3:
    Test Case #1 (`tc1Velocity`, `tc1Initial`, `tc1Source`),
    Test Case #2 (`tc2Velocity`, `tc2Initial`, `tc2Source`),
    Test Case #3 (`tc3Velocity`, `tc3Initial`, `tc3Source`),
    Test Case #4 (`tc4Velocity`, `tc4Initial`, `tc4Source`),
    Test Case #5 (`IsTc5VelocityLiteralBranch`, `tc5VelocityRepaired`, `tc5VelocityDepth`,
    `tc5Initial`, `tc5Source`),
    Test Case #6 (`tc6Velocity`, `tc6Initial`, `tc6Source`),
    Test Case #7 (`tc7Density`, `IsTc7MuLiteralBranch`, `IsTc7LambdaLiteralBranch`,
    `tc7MuRepaired`, `tc7LambdaRepaired`, `tc7MuDepth`, `tc7LambdaDepth`,
    `tc7Initial`, `tc7Source`).

## Formalization Notes

* In Appendix A.3 (Test Case #1, line 1396), `u_0(x)` has an extra unmatched opening
  parenthesis `((1 - 10(x - 5.25)^2) e^{-10(x - 5.25)^2}`; `tc1Initial` formalizes the intended
  expression `(1 - 10 * (x - 5.25) ^ 2) * Real.exp (-10 * (x - 5.25) ^ 2)`.
* In Appendix A.3 (Test Case #3, line 1418), `5.25 ≤` omits the right-hand variable `x`;
  `tc3Velocity` formalizes `5.25 ≤ x`.
* In Appendix A.3 (Test Cases #5 and #7, lines 1439–1443 and 1466–1475), the piecewise
  definitions contain an empty branch `16/3 < y < 4` (since `4 < 16/3`), overlap on
  `[6, 8] × [4, 16/3]` (assigned both `y ≥ 4` and `6 ≤ x ∧ y ≤ 16/3`), and overlap on
  `{6} × [0, 4)` (assigned both `x ≤ 6` and `6 ≤ x`). Moreover, Figure 9(a)–(e)
  (`figures/vel_map.pdf`, `figures/wave_propagation_example{0..3}.pdf`) uses downward depth
  coordinates `Depth ∈ [0, 8]` from `0` (top) to `8` (bottom), placing the initial source
  `(4, 2)` inside the upper `c = 3` (`Depth ≤ 4`) layer, `c = 6` on
  `(4 < Depth ∧ x < 6) ∨ (4 < Depth < 16/3 ∧ 6 ≤ x)`, and the `c = 1` corner block on
  `6 ≤ x ∧ 16/3 ≤ Depth`, indicating that the first and third vertical inequalities in Appendix
  A.3 were inverted relative to downward depth. We record the literal branch relations as
  `IsTc5VelocityLiteralBranch`, `IsTc7MuLiteralBranch`, and `IsTc7LambdaLiteralBranch`, prove
  multi-valuedness in `isTc5VelocityLiteralBranch_multivalued`,
  `isTc7MuLiteralBranch_multivalued`, and `isTc7LambdaLiteralBranch_multivalued`, formalize the
  upward-`y` disjoint corner partition (`y ≥ 4`, `y < 4 ∧ x < 6`, `y < 4 ∧ 6 ≤ x`) as
  `tc5VelocityRepaired`, `tc7MuRepaired`, and `tc7LambdaRepaired`, and formalize the Figure 9(a)
  downward-depth partition (`Depth ≤ 4`, `4 < Depth ∧ (x < 6 ∨ Depth < 16/3)`,
  `6 ≤ x ∧ 16/3 ≤ Depth`) as `tc5VelocityDepth`, `tc7MuDepth`, and `tc7LambdaDepth`.
* In Appendix A.3 (Test Cases #6 and #7, lines 1459 and 1478), the Ricker factor reads
  `(1 - f₀² π (t - t₀)²)` with `π` instead of `π²` (contrasting with Test Case #3, line 1422);
  `rickerWavelet` and `tc6Source`/`tc7Source` use the standard `π²` Ricker factor, while
  `rickerWaveletMissingPiSq` records the literal TC#6/TC#7 formula and
  `rickerWaveletMissingPiSq_ne_rickerWavelet` proves their discrepancy whenever `f₀ ≠ 0` and
  `t ≠ t₀`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_00084

/-! ### Shared benchmark parameters and domains -/

section Parameters

/-- Benchmark PML absorbing-layer thickness `δ = 0.8`. -/
def tcPMLDelta : ℝ := 0.8

/-- Benchmark PML absorption amplitude `β₀ = 30`. -/
def tcPMLBeta0 : ℝ := 30

/-- Benchmark Ricker wavelet peak frequency `f₀ = 25`. -/
def tcRickerFreq : ℝ := 25

/-- Benchmark 1D spatial interval `[0, 10.5]`. -/
def tcDomain1D : Set ℝ := Set.Icc 0 10.5

/-- Benchmark 2D spatial square `[0, 8] × [0, 8]`. -/
def tcDomain2D : Set (ℝ × ℝ) := Set.Icc 0 8 ×ˢ Set.Icc 0 8

/-- Definitional expansion of `tcPMLDelta`. -/
theorem tcPMLDelta_def : tcPMLDelta = 0.8 := rfl

/-- Definitional expansion of `tcPMLBeta0`. -/
theorem tcPMLBeta0_def : tcPMLBeta0 = 30 := rfl

/-- Definitional expansion of `tcRickerFreq`. -/
theorem tcRickerFreq_def : tcRickerFreq = 25 := rfl

/-- Definitional expansion of `tcDomain1D`. -/
theorem tcDomain1D_def : tcDomain1D = Set.Icc 0 10.5 := rfl

/-- Definitional expansion of `tcDomain2D`. -/
theorem tcDomain2D_def : tcDomain2D = Set.Icc 0 8 ×ˢ Set.Icc 0 8 := rfl

end Parameters

/-! ### Smooth compactly supported radial bumps and Ricker wavelets -/

section BumpAndWavelet

/-- 1D smooth compactly supported radial exponential bump centered at `x₀` with radius `R`:
`exp ((x - x₀)² / ((x - x₀)² - R²))` for `|x - x₀| < R` and `0` otherwise. -/
def expBump1D (x₀ R x : ℝ) : ℝ :=
  if |x - x₀| < R then Real.exp ((x - x₀) ^ 2 / ((x - x₀) ^ 2 - R ^ 2)) else 0

/-- 2D smooth compactly supported radial exponential bump centered at `(x₀, y₀)` with radius `R`:
`exp (((x - x₀)² + (y - y₀)²) / (((x - x₀)² + (y - y₀)²) - R²))` when
`(x - x₀)² + (y - y₀)² < R²` and `0 < R`, and `0` otherwise. -/
def expBump2D (x₀ y₀ R : ℝ) (p : ℝ × ℝ) : ℝ :=
  if (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 < R ^ 2 ∧ 0 < R then
    Real.exp (((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) /
      (((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) - R ^ 2))
  else 0

/-- Definitional expansion of `expBump1D`. -/
theorem expBump1D_def (x₀ R x : ℝ) :
    expBump1D x₀ R x =
      if |x - x₀| < R then Real.exp ((x - x₀) ^ 2 / ((x - x₀) ^ 2 - R ^ 2)) else 0 := rfl

/-- Definitional expansion of `expBump2D`. -/
theorem expBump2D_def (x₀ y₀ R : ℝ) (p : ℝ × ℝ) :
    expBump2D x₀ y₀ R p =
      if (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 < R ^ 2 ∧ 0 < R then
        Real.exp (((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) /
          (((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) - R ^ 2))
      else 0 := rfl

private theorem expBump_eq_expNegInvGlue {r2 R : ℝ} (hR : 0 < R) :
    (if r2 < R ^ 2 then Real.exp (r2 / (r2 - R ^ 2)) else 0) =
      Real.exp 1 * expNegInvGlue ((R ^ 2 - r2) / R ^ 2) := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  by_cases hlt : r2 < R ^ 2
  · have ht : 0 < (R ^ 2 - r2) / R ^ 2 := div_pos (sub_pos.mpr hlt) hR2
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hlt).elim), expNegInvGlue,
      ite_eq_right_iff.mpr (fun hle ↦ (not_le_of_gt ht hle).elim), ← Real.exp_add]
    congr 1
    have hne1 : r2 - R ^ 2 ≠ 0 := sub_ne_zero.mpr hlt.ne
    have hne2 : R ^ 2 - r2 ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp
    ring
  · have ht : (R ^ 2 - r2) / R ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hlt)) hR2.le
    rw [ite_eq_right_iff.mpr (fun hy ↦ (hlt hy).elim), expNegInvGlue.zero_of_nonpos ht, mul_zero]

/-- `expBump1D x₀ R` is `C^∞` smooth on `ℝ` whenever `0 < R`. -/
theorem contDiff_expBump1D (x₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (expBump1D x₀ R) := by
  have hfn : expBump1D x₀ R =
      fun x ↦ Real.exp 1 * expNegInvGlue ((R ^ 2 - (x - x₀) ^ 2) / R ^ 2) := by
    ext x
    rw [expBump1D_def]
    have hiff : |x - x₀| < R ↔ (x - x₀) ^ 2 < R ^ 2 := by
      rw [← abs_of_pos hR, sq_lt_sq]
      simp [abs_abs]
    simp only [hiff]
    exact expBump_eq_expNegInvGlue hR
  rw [hfn]
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (R ^ 2 - (x - x₀) ^ 2) / R ^ 2) :=
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const (R ^ 2)
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp hpoly)

/-- `expBump1D x₀ R` vanishes outside the open interval `(|x - x₀| < R)`. -/
theorem expBump1D_eq_zero_of_le {x₀ R x : ℝ} (hx : R ≤ |x - x₀|) :
    expBump1D x₀ R x = 0 := by
  simp [expBump1D_def, not_lt.mpr hx]

/-- The topological support of `expBump1D x₀ R` is contained in `Metric.closedBall x₀ R`. -/
theorem tsupport_expBump1D_subset (x₀ R : ℝ) :
    tsupport (expBump1D x₀ R) ⊆ Metric.closedBall x₀ R := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  by_contra hmem
  rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hmem
  exact hx (expBump1D_eq_zero_of_le hmem.le)

/-- `expBump1D x₀ R` has compact support for every `x₀ R : ℝ`. -/
theorem hasCompactSupport_expBump1D (x₀ R : ℝ) :
    HasCompactSupport (expBump1D x₀ R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R)
    (subset_closure.trans (tsupport_expBump1D_subset x₀ R))

/-- `expBump2D x₀ y₀ R` is `C^∞` smooth on `ℝ × ℝ` whenever `0 < R`. -/
theorem contDiff_expBump2D (x₀ y₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (expBump2D x₀ y₀ R) := by
  have hfn : expBump2D x₀ y₀ R =
      fun p : ℝ × ℝ ↦
        Real.exp 1 * expNegInvGlue ((R ^ 2 - ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2)) / R ^ 2) := by
    ext p
    rw [expBump2D_def]
    simp only [hR, and_true]
    exact expBump_eq_expNegInvGlue hR
  rw [hfn]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) :=
    ((contDiff_fst.sub contDiff_const).pow 2).add ((contDiff_snd.sub contDiff_const).pow 2)
  have hpoly :
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (R ^ 2 - ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2)) / R ^ 2) :=
    (contDiff_const.sub h1).div_const (R ^ 2)
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp hpoly)

/-- `expBump2D x₀ y₀ R` vanishes whenever `0 ≤ R` and `R ≤ dist p (x₀, y₀)`. -/
theorem expBump2D_eq_zero_of_le {x₀ y₀ R : ℝ} (hR : 0 ≤ R) {p : ℝ × ℝ}
    (hp : R ≤ dist p (x₀, y₀)) :
    expBump2D x₀ y₀ R p = 0 := by
  rw [expBump2D_def]
  have hsq : R ^ 2 ≤ (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 := by
    rcases le_max_iff.mp (hp.trans (by rw [Prod.dist_eq])) with hx | hy
    · have hdx : R ^ 2 ≤ (p.1 - x₀) ^ 2 := by
        rw [Real.dist_eq] at hx
        have hsq' := pow_le_pow_left₀ hR hx 2
        simpa [sq_abs] using hsq'
      linarith [sq_nonneg (p.2 - y₀)]
    · have hdy : R ^ 2 ≤ (p.2 - y₀) ^ 2 := by
        rw [Real.dist_eq] at hy
        have hsq' := pow_le_pow_left₀ hR hy 2
        simpa [sq_abs] using hsq'
      linarith [sq_nonneg (p.1 - x₀)]
  exact ite_eq_right_iff.mpr fun ⟨hlt, _⟩ ↦ (not_le_of_gt hlt hsq).elim

/-- The topological support of `expBump2D x₀ y₀ R` is contained in `Metric.closedBall (x₀, y₀) R`
when `0 ≤ R`. -/
theorem tsupport_expBump2D_subset (x₀ y₀ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    tsupport (expBump2D x₀ y₀ R) ⊆ Metric.closedBall (x₀, y₀) R := by
  refine closure_minimal (fun p hp ↦ ?_) Metric.isClosed_closedBall
  by_contra hmem
  rw [Metric.mem_closedBall, not_le] at hmem
  exact hp (expBump2D_eq_zero_of_le hR hmem.le)

/-- `expBump2D x₀ y₀ R` has compact support whenever `0 ≤ R`. -/
theorem hasCompactSupport_expBump2D (x₀ y₀ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    HasCompactSupport (expBump2D x₀ y₀ R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (x₀, y₀) R)
    (subset_closure.trans (tsupport_expBump2D_subset x₀ y₀ hR))

/-- Ricker wavelet with peak frequency `f₀` and center time `t₀`:
`(1 - f₀² π² (t - t₀)²) * exp (-f₀² π² (t - t₀)²)`. -/
def rickerWavelet (f₀ t₀ t : ℝ) : ℝ :=
  (1 - f₀ ^ 2 * Real.pi ^ 2 * (t - t₀) ^ 2) *
    Real.exp (-f₀ ^ 2 * Real.pi ^ 2 * (t - t₀) ^ 2)

/-- Variant Ricker wavelet expression `(1 - f₀² π (t - t₀)²) * exp (-f₀² π² (t - t₀)²)` with a
single factor of `π` in place of `π²` in the polynomial prefactor. -/
def rickerWaveletMissingPiSq (f₀ t₀ t : ℝ) : ℝ :=
  (1 - f₀ ^ 2 * Real.pi * (t - t₀) ^ 2) *
    Real.exp (-f₀ ^ 2 * Real.pi ^ 2 * (t - t₀) ^ 2)

/-- Definitional expansion of `rickerWavelet`. -/
theorem rickerWavelet_def (f₀ t₀ t : ℝ) :
    rickerWavelet f₀ t₀ t =
      (1 - f₀ ^ 2 * Real.pi ^ 2 * (t - t₀) ^ 2) *
        Real.exp (-f₀ ^ 2 * Real.pi ^ 2 * (t - t₀) ^ 2) := rfl

/-- Definitional expansion of `rickerWaveletMissingPiSq`. -/
theorem rickerWaveletMissingPiSq_def (f₀ t₀ t : ℝ) :
    rickerWaveletMissingPiSq f₀ t₀ t =
      (1 - f₀ ^ 2 * Real.pi * (t - t₀) ^ 2) *
        Real.exp (-f₀ ^ 2 * Real.pi ^ 2 * (t - t₀) ^ 2) := rfl

/-- `rickerWavelet f₀ t₀` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_rickerWavelet (f₀ t₀ : ℝ) :
    ContDiff ℝ ⊤ (rickerWavelet f₀ t₀) := by
  have hfn : rickerWavelet f₀ t₀ =
      fun t ↦ (1 - f₀ ^ 2 * Real.pi ^ 2 * (t - t₀) ^ 2) *
        Real.exp (-f₀ ^ 2 * Real.pi ^ 2 * (t - t₀) ^ 2) := rfl
  rw [hfn]
  have hp1 : ContDiff ℝ ⊤ (fun t : ℝ ↦ 1 - f₀ ^ 2 * Real.pi ^ 2 * (t - t₀) ^ 2) :=
    contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  have hp2 : ContDiff ℝ ⊤ (fun t : ℝ ↦ -f₀ ^ 2 * Real.pi ^ 2 * (t - t₀) ^ 2) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  exact hp1.mul hp2.exp

/-- At peak time `t = t₀`, `rickerWavelet f₀ t₀ t₀ = 1`. -/
@[simp, grind =]
theorem rickerWavelet_at_center (f₀ t₀ : ℝ) : rickerWavelet f₀ t₀ t₀ = 1 := by
  simp [rickerWavelet]

end BumpAndWavelet

/-! ### Benchmark medium profiles, initial data, wave speeds, and sources -/

section TestCases

/-- Homogeneous 1D medium velocity profile `c ≡ 1.524`. -/
def tc1Velocity (_x : ℝ) : ℝ := 1.524

/-- Definitional expansion of `tc1Velocity`. -/
theorem tc1Velocity_def (x : ℝ) : tc1Velocity x = 1.524 := rfl

/-- Smooth 1D Gaussian-modulated initial displacement
`u₀(x) = (1 - 10 (x - 5.25)²) exp (-10 (x - 5.25)²)`. -/
def tc1Initial (x : ℝ) : ℝ :=
  (1 - 10 * (x - 5.25) ^ 2) * Real.exp (-10 * (x - 5.25) ^ 2)

/-- Zero 1D space-time source term `f ≡ 0`. -/
def tc1Source (_q : ℝ × ℝ) : ℝ := 0

/-- `tc1Initial` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_tc1Initial : ContDiff ℝ ⊤ tc1Initial := by
  have hfn : tc1Initial =
      fun x ↦ (1 - 10 * (x - 5.25) ^ 2) * Real.exp (-10 * (x - 5.25) ^ 2) := rfl
  rw [hfn]
  have hp : ContDiff ℝ ⊤ (fun x : ℝ ↦ (x - 5.25) ^ 2) :=
    (contDiff_id.sub contDiff_const).pow 2
  exact (contDiff_const.sub (contDiff_const.mul hp)).mul ((contDiff_const.mul hp).exp)

/-- Global upper bound and attainment of `tc1Velocity` at `1.524` on `tcDomain1D`. -/
theorem tc1Velocity_max :
    (∀ x, tc1Velocity x ≤ 1.524) ∧ ∃ x ∈ tcDomain1D, tc1Velocity x = 1.524 :=
  ⟨fun _ ↦ le_rfl, 0, ⟨le_rfl, by norm_num⟩, rfl⟩

/-- Three-layer 1D piecewise velocity profile (`1.524` for `x < 5.25`, `3.048` for
`5.25 ≤ x < 7`, and `0.1524` for `7 ≤ x`). -/
def tc2Velocity (x : ℝ) : ℝ :=
  if x < 5.25 then 1.524 else if x < 7 then 3.048 else 0.1524

/-- Definitional expansion of `tc2Velocity`. -/
theorem tc2Velocity_def (x : ℝ) :
    tc2Velocity x = if x < 5.25 then 1.524 else if x < 7 then 3.048 else 0.1524 := rfl

/-- Compactly supported 1D initial displacement `expBump1D 2.6 0.01`. -/
def tc2Initial (x : ℝ) : ℝ := expBump1D 2.6 0.01 x

/-- Zero 1D space-time source term `tc2Source ≡ 0`. -/
def tc2Source (_q : ℝ × ℝ) : ℝ := 0

/-- `tc2Initial` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_tc2Initial : ContDiff ℝ (⊤ : ℕ∞) tc2Initial :=
  contDiff_expBump1D 2.6 (by norm_num)

/-- `tc2Initial` has compact support contained in `Metric.closedBall 2.6 0.01`. -/
theorem hasCompactSupport_tc2Initial :
    HasCompactSupport tc2Initial ∧ tsupport tc2Initial ⊆ Metric.closedBall 2.6 0.01 :=
  ⟨hasCompactSupport_expBump1D 2.6 0.01, tsupport_expBump1D_subset 2.6 0.01⟩

/-- Global upper bound and attainment of `tc2Velocity` at `3.048` on `tcDomain1D`. -/
theorem tc2Velocity_max :
    (∀ x, tc2Velocity x ≤ 3.048) ∧ ∃ x ∈ tcDomain1D, tc2Velocity x = 3.048 := by
  refine ⟨fun x ↦ ?_, 6, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [tc2Velocity_def]
    split_ifs <;> norm_num
  · rw [tc2Velocity_def]
    norm_num

/-- Two-layer 1D piecewise velocity profile (`1.524` for `x < 5.25` and `3.048` for
`5.25 ≤ x`). -/
def tc3Velocity (x : ℝ) : ℝ :=
  if x < 5.25 then 1.524 else 3.048

/-- Definitional expansion of `tc3Velocity`. -/
theorem tc3Velocity_def (x : ℝ) :
    tc3Velocity x = if x < 5.25 then 1.524 else 3.048 := rfl

/-- Zero 1D initial displacement `tc3Initial ≡ 0`. -/
def tc3Initial (_x : ℝ) : ℝ := 0

/-- 1D Ricker-modulated bump source term `expBump1D 2.6 0.01 x * rickerWavelet 25 t₀ t`. -/
def tc3Source (t₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  expBump1D 2.6 0.01 q.1 * rickerWavelet tcRickerFreq t₀ q.2

/-- `tc3Source t₀` is `C^∞` smooth on space-time `ℝ × ℝ`. -/
theorem contDiff_tc3Source (t₀ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (tc3Source t₀) := by
  have hfn : tc3Source t₀ =
      fun q : ℝ × ℝ ↦ expBump1D 2.6 0.01 q.1 * rickerWavelet tcRickerFreq t₀ q.2 := rfl
  rw [hfn]
  exact ((contDiff_expBump1D 2.6 (by norm_num)).comp contDiff_fst).mul
    (((contDiff_rickerWavelet tcRickerFreq t₀).of_le le_top).comp contDiff_snd)

/-- For every fixed `t`, `x ↦ tc3Source t₀ (x, t)` has compact support contained in
`Metric.closedBall 2.6 0.01`. -/
theorem hasCompactSupport_tc3Source_space (t₀ t : ℝ) :
    HasCompactSupport (fun x ↦ tc3Source t₀ (x, t)) ∧
      tsupport (fun x ↦ tc3Source t₀ (x, t)) ⊆ Metric.closedBall 2.6 0.01 := by
  have hsub : tsupport (fun x ↦ tc3Source t₀ (x, t)) ⊆ Metric.closedBall 2.6 0.01 := by
    refine (closure_mono (Function.support_mul_subset_left _ _)).trans ?_
    exact tsupport_expBump1D_subset 2.6 0.01
  exact ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 2.6 0.01)
    (subset_closure.trans hsub), hsub⟩

/-- Global upper bound and attainment of `tc3Velocity` at `3.048` on `tcDomain1D`. -/
theorem tc3Velocity_max :
    (∀ x, tc3Velocity x ≤ 3.048) ∧ ∃ x ∈ tcDomain1D, tc3Velocity x = 3.048 := by
  refine ⟨fun x ↦ ?_, 6, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [tc3Velocity_def]
    split_ifs <;> norm_num
  · rw [tc3Velocity_def]
    norm_num

/-- Exact ratio `3.048 = 2 * 1.524` between the heterogeneous and homogeneous 1D maximum wave
speeds. -/
theorem tc3Velocity_max_eq_two_mul_tc1 :
    (3.048 : ℝ) = 2 * 1.524 := by norm_num

/-- Homogeneous 2D medium velocity profile `c ≡ 3`. -/
def tc4Velocity (_p : ℝ × ℝ) : ℝ := 3

/-- Compactly supported 2D initial displacement `expBump2D 4 2 0.01`. -/
def tc4Initial (p : ℝ × ℝ) : ℝ := expBump2D 4 2 0.01 p

/-- Zero 2D space-time source term `tc4Source ≡ 0`. -/
def tc4Source (_q : ℝ × ℝ × ℝ) : ℝ := 0

/-- `tc4Initial` is `C^∞` smooth on `ℝ × ℝ`. -/
theorem contDiff_tc4Initial : ContDiff ℝ (⊤ : ℕ∞) tc4Initial :=
  contDiff_expBump2D 4 2 (by norm_num)

/-- `tc4Initial` has compact support contained in `Metric.closedBall (4, 2) 0.01`. -/
theorem hasCompactSupport_tc4Initial :
    HasCompactSupport tc4Initial ∧ tsupport tc4Initial ⊆ Metric.closedBall (4, 2) 0.01 :=
  ⟨hasCompactSupport_expBump2D 4 2 (by norm_num),
    tsupport_expBump2D_subset 4 2 (by norm_num)⟩

/-- Global upper bound and attainment of `tc4Velocity` at `3` on `tcDomain2D`. -/
theorem tc4Velocity_max :
    (∀ p, tc4Velocity p ≤ 3) ∧ ∃ p ∈ tcDomain2D, tc4Velocity p = 3 :=
  ⟨fun _ ↦ le_rfl, (0, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, rfl⟩

/-- Unrepaired three-branch relation for the 2D acoustic corner-model velocity `v` at
`p = (x, y)`, containing the empty clause `16 / 3 < y < 4` and overlapping branch conditions on
`[6, 8] × [4, 16 / 3]` and `{6} × [0, 4)`. -/
def IsTc5VelocityLiteralBranch (p : ℝ × ℝ) (v : ℝ) : Prop :=
  (4 ≤ p.2 ∧ v = 3) ∨
  (((p.2 < 4 ∧ p.1 ≤ 6) ∨ (16 / 3 < p.2 ∧ p.2 < 4 ∧ 6 < p.1)) ∧ v = 6) ∨
  (6 ≤ p.1 ∧ p.2 ≤ 16 / 3 ∧ v = 1)

/-- Definitional unfolding of `IsTc5VelocityLiteralBranch`. -/
theorem isTc5VelocityLiteralBranch_def (p : ℝ × ℝ) (v : ℝ) :
    IsTc5VelocityLiteralBranch p v =
      ((4 ≤ p.2 ∧ v = 3) ∨
        (((p.2 < 4 ∧ p.1 ≤ 6) ∨ (16 / 3 < p.2 ∧ p.2 < 4 ∧ 6 < p.1)) ∧ v = 6) ∨
        (6 ≤ p.1 ∧ p.2 ≤ 16 / 3 ∧ v = 1)) := rfl

/-- Characterization of `IsTc5VelocityLiteralBranch`. -/
@[simp, grind =]
theorem isTc5VelocityLiteralBranch_iff (p : ℝ × ℝ) (v : ℝ) :
    IsTc5VelocityLiteralBranch p v ↔
      (4 ≤ p.2 ∧ v = 3) ∨
      (((p.2 < 4 ∧ p.1 ≤ 6) ∨ (16 / 3 < p.2 ∧ p.2 < 4 ∧ 6 < p.1)) ∧ v = 6) ∨
      (6 ≤ p.1 ∧ p.2 ≤ 16 / 3 ∧ v = 1) := Iff.rfl

/-- Repaired upward-`y` 2D acoustic corner-model velocity profile: `3` for `y ≥ 4`, `6` for
`y < 4 ∧ x < 6`, and `1` for `y < 4 ∧ 6 ≤ x`. -/
def tc5VelocityRepaired (p : ℝ × ℝ) : ℝ :=
  if 4 ≤ p.2 then 3 else if p.1 < 6 then 6 else 1

/-- Definitional expansion of `tc5VelocityRepaired`. -/
theorem tc5VelocityRepaired_def (p : ℝ × ℝ) :
    tc5VelocityRepaired p = if 4 ≤ p.2 then 3 else if p.1 < 6 then 6 else 1 := rfl

/-- Downward-depth 2D acoustic corner-model velocity profile matching Figure 9(a) (`vel_map.pdf`),
where `p.2` is `Depth [km]` running from `0` (top) to `8` (bottom): `3` for `Depth ≤ 4`
(containing `(4, 2)`), `6` for `4 < Depth ∧ (x < 6 ∨ Depth < 16 / 3)`, and `1` for
`6 ≤ x ∧ 16 / 3 ≤ Depth`. -/
def tc5VelocityDepth (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ 4 then 3 else if p.1 < 6 ∨ p.2 < 16 / 3 then 6 else 1

/-- Definitional expansion of `tc5VelocityDepth`. -/
theorem tc5VelocityDepth_def (p : ℝ × ℝ) :
    tc5VelocityDepth p = if p.2 ≤ 4 then 3 else if p.1 < 6 ∨ p.2 < 16 / 3 then 6 else 1 := rfl

/-- Compactly supported 2D corner-model initial displacement `expBump2D 4 2 0.01`. -/
def tc5Initial (p : ℝ × ℝ) : ℝ := expBump2D 4 2 0.01 p

/-- Zero 2D corner-model source term `tc5Source ≡ 0`. -/
def tc5Source (_q : ℝ × ℝ × ℝ) : ℝ := 0

/-- `tc5Initial` is `C^∞` smooth on `ℝ × ℝ`. -/
theorem contDiff_tc5Initial : ContDiff ℝ (⊤ : ℕ∞) tc5Initial :=
  contDiff_expBump2D 4 2 (by norm_num)

/-- `tc5Initial` has compact support contained in `Metric.closedBall (4, 2) 0.01`. -/
theorem hasCompactSupport_tc5Initial :
    HasCompactSupport tc5Initial ∧ tsupport tc5Initial ⊆ Metric.closedBall (4, 2) 0.01 :=
  ⟨hasCompactSupport_expBump2D 4 2 (by norm_num),
    tsupport_expBump2D_subset 4 2 (by norm_num)⟩

/-- Global upper bound and attainment of `tc5VelocityRepaired` at `6` on `tcDomain2D`. -/
theorem tc5VelocityRepaired_max :
    (∀ p, tc5VelocityRepaired p ≤ 6) ∧ ∃ p ∈ tcDomain2D, tc5VelocityRepaired p = 6 := by
  refine ⟨fun p ↦ ?_, (4, 2), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
  · rw [tc5VelocityRepaired_def]
    split_ifs <;> norm_num
  · rw [tc5VelocityRepaired_def]
    norm_num

/-- Concrete zone evaluations for `tc5VelocityDepth` matching Figure 9(a) (`vel_map.pdf`):
source `(4, 2)` lies in the upper `3` layer, `(4, 5)` and `(7, 4.5)` lie in the `6` region, and
`(7, 6)` lies in the lower-right `1` corner. -/
theorem tc5VelocityDepth_values :
    ((4, 2) ∈ tcDomain2D ∧ tc5VelocityDepth (4, 2) = 3) ∧
    ((4, 5) ∈ tcDomain2D ∧ tc5VelocityDepth (4, 5) = 6) ∧
    ((7, 4.5) ∈ tcDomain2D ∧ tc5VelocityDepth (7, 4.5) = 6) ∧
    ((7, 6) ∈ tcDomain2D ∧ tc5VelocityDepth (7, 6) = 1) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, ⟨⟨by norm_num, by norm_num⟩, ?_⟩,
    ⟨⟨by norm_num, by norm_num⟩, ?_⟩, ⟨⟨by norm_num, by norm_num⟩, ?_⟩⟩
  all_goals rw [tc5VelocityDepth_def]; norm_num

/-- Global upper bound and attainment of `tc5VelocityDepth` at `6` on `tcDomain2D`. -/
theorem tc5VelocityDepth_max :
    (∀ p, tc5VelocityDepth p ≤ 6) ∧ ∃ p ∈ tcDomain2D, tc5VelocityDepth p = 6 := by
  refine ⟨fun p ↦ ?_, (4, 5), tc5VelocityDepth_values.2.1.1, tc5VelocityDepth_values.2.1.2⟩
  rw [tc5VelocityDepth_def]
  split_ifs <;> norm_num

/-- Two-layer 2D velocity profile: `3` for `y ≥ 4` and `6` for `y < 4`. -/
def tc6Velocity (p : ℝ × ℝ) : ℝ :=
  if 4 ≤ p.2 then 3 else 6

/-- Definitional expansion of `tc6Velocity`. -/
theorem tc6Velocity_def (p : ℝ × ℝ) :
    tc6Velocity p = if 4 ≤ p.2 then 3 else 6 := rfl

/-- Zero 2D initial displacement `tc6Initial ≡ 0`. -/
def tc6Initial (_p : ℝ × ℝ) : ℝ := 0

/-- 2D Ricker-modulated bump source term `expBump2D 4 2 0.01 (x, y) * rickerWavelet 25 t₀ t`. -/
def tc6Source (t₀ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  expBump2D 4 2 0.01 (q.1, q.2.1) * rickerWavelet tcRickerFreq t₀ q.2.2

/-- `tc6Source t₀` is `C^∞` smooth on `ℝ × ℝ × ℝ`. -/
theorem contDiff_tc6Source (t₀ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (tc6Source t₀) := by
  have hfn : tc6Source t₀ =
      fun q : ℝ × ℝ × ℝ ↦
        expBump2D 4 2 0.01 (q.1, q.2.1) * rickerWavelet tcRickerFreq t₀ q.2.2 := rfl
  rw [hfn]
  have hxy : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  exact ((contDiff_expBump2D 4 2 (by norm_num)).comp hxy).mul
    (((contDiff_rickerWavelet tcRickerFreq t₀).of_le le_top).comp
      (contDiff_snd.comp contDiff_snd))

/-- For every fixed `t`, `(x, y) ↦ tc6Source t₀ (x, y, t)` has compact support contained in
`Metric.closedBall (4, 2) 0.01`. -/
theorem hasCompactSupport_tc6Source_space (t₀ t : ℝ) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ tc6Source t₀ (p.1, p.2, t)) ∧
      tsupport (fun p : ℝ × ℝ ↦ tc6Source t₀ (p.1, p.2, t)) ⊆ Metric.closedBall (4, 2) 0.01 := by
  have hsub :
      tsupport (fun p : ℝ × ℝ ↦ tc6Source t₀ (p.1, p.2, t)) ⊆ Metric.closedBall (4, 2) 0.01 := by
    refine (closure_mono (Function.support_mul_subset_left _ _)).trans ?_
    exact tsupport_expBump2D_subset 4 2 (by norm_num)
  exact ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (4, 2) 0.01)
    (subset_closure.trans hsub), hsub⟩

/-- Global upper bound and attainment of `tc6Velocity` at `6` on `tcDomain2D`. -/
theorem tc6Velocity_max :
    (∀ p, tc6Velocity p ≤ 6) ∧ ∃ p ∈ tcDomain2D, tc6Velocity p = 6 := by
  refine ⟨fun p ↦ ?_, (4, 2), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
  · rw [tc6Velocity_def]
    split_ifs <;> norm_num
  · rw [tc6Velocity_def]
    norm_num

/-- Constant 2D elastic mass density `ρ ≡ 0.25`. -/
def tc7Density (_p : ℝ × ℝ) : ℝ := 0.25

/-- Definitional expansion of `tc7Density`. -/
theorem tc7Density_def (p : ℝ × ℝ) : tc7Density p = 0.25 := rfl

/-- Unrepaired three-branch relation for the 2D elastic corner-model shear modulus `μ` taking
value `v` at `p = (x, y)`. -/
def IsTc7MuLiteralBranch (p : ℝ × ℝ) (v : ℝ) : Prop :=
  (4 ≤ p.2 ∧ v = 1) ∨
  (((p.2 < 4 ∧ p.1 ≤ 6) ∨ (16 / 3 < p.2 ∧ p.2 < 4 ∧ 6 < p.1)) ∧ v = 1.5) ∨
  (6 ≤ p.1 ∧ p.2 ≤ 16 / 3 ∧ v = 2.25)

/-- Definitional unfolding of `IsTc7MuLiteralBranch`. -/
theorem isTc7MuLiteralBranch_def (p : ℝ × ℝ) (v : ℝ) :
    IsTc7MuLiteralBranch p v =
      ((4 ≤ p.2 ∧ v = 1) ∨
        (((p.2 < 4 ∧ p.1 ≤ 6) ∨ (16 / 3 < p.2 ∧ p.2 < 4 ∧ 6 < p.1)) ∧ v = 1.5) ∨
        (6 ≤ p.1 ∧ p.2 ≤ 16 / 3 ∧ v = 2.25)) := rfl

/-- Characterization of `IsTc7MuLiteralBranch`. -/
@[simp, grind =]
theorem isTc7MuLiteralBranch_iff (p : ℝ × ℝ) (v : ℝ) :
    IsTc7MuLiteralBranch p v ↔
      (4 ≤ p.2 ∧ v = 1) ∨
      (((p.2 < 4 ∧ p.1 ≤ 6) ∨ (16 / 3 < p.2 ∧ p.2 < 4 ∧ 6 < p.1)) ∧ v = 1.5) ∨
      (6 ≤ p.1 ∧ p.2 ≤ 16 / 3 ∧ v = 2.25) := Iff.rfl

/-- Unrepaired three-branch relation for the 2D elastic corner-model first Lamé parameter `λ`
taking value `v` at `p = (x, y)`. -/
def IsTc7LambdaLiteralBranch (p : ℝ × ℝ) (v : ℝ) : Prop :=
  (4 ≤ p.2 ∧ v = 8) ∨
  (((p.2 < 4 ∧ p.1 ≤ 6) ∨ (16 / 3 < p.2 ∧ p.2 < 4 ∧ 6 < p.1)) ∧ v = 12) ∨
  (6 ≤ p.1 ∧ p.2 ≤ 16 / 3 ∧ v = 18)

/-- Definitional unfolding of `IsTc7LambdaLiteralBranch`. -/
theorem isTc7LambdaLiteralBranch_def (p : ℝ × ℝ) (v : ℝ) :
    IsTc7LambdaLiteralBranch p v =
      ((4 ≤ p.2 ∧ v = 8) ∨
        (((p.2 < 4 ∧ p.1 ≤ 6) ∨ (16 / 3 < p.2 ∧ p.2 < 4 ∧ 6 < p.1)) ∧ v = 12) ∨
        (6 ≤ p.1 ∧ p.2 ≤ 16 / 3 ∧ v = 18)) := rfl

/-- Characterization of `IsTc7LambdaLiteralBranch`. -/
@[simp, grind =]
theorem isTc7LambdaLiteralBranch_iff (p : ℝ × ℝ) (v : ℝ) :
    IsTc7LambdaLiteralBranch p v ↔
      (4 ≤ p.2 ∧ v = 8) ∨
      (((p.2 < 4 ∧ p.1 ≤ 6) ∨ (16 / 3 < p.2 ∧ p.2 < 4 ∧ 6 < p.1)) ∧ v = 12) ∨
      (6 ≤ p.1 ∧ p.2 ≤ 16 / 3 ∧ v = 18) := Iff.rfl

/-- Repaired upward-`y` 2D elastic corner-model shear modulus `μ`: `1` for `y ≥ 4`, `1.5` for
`y < 4 ∧ x < 6`, and `2.25` for `y < 4 ∧ 6 ≤ x`. -/
def tc7MuRepaired (p : ℝ × ℝ) : ℝ :=
  if 4 ≤ p.2 then 1 else if p.1 < 6 then 1.5 else 2.25

/-- Definitional expansion of `tc7MuRepaired`. -/
theorem tc7MuRepaired_def (p : ℝ × ℝ) :
    tc7MuRepaired p = if 4 ≤ p.2 then 1 else if p.1 < 6 then 1.5 else 2.25 := rfl

/-- Repaired upward-`y` 2D elastic corner-model first Lamé parameter `λ`: `8` for `y ≥ 4`, `12`
for `y < 4 ∧ x < 6`, and `18` for `y < 4 ∧ 6 ≤ x`. -/
def tc7LambdaRepaired (p : ℝ × ℝ) : ℝ :=
  if 4 ≤ p.2 then 8 else if p.1 < 6 then 12 else 18

/-- Definitional expansion of `tc7LambdaRepaired`. -/
theorem tc7LambdaRepaired_def (p : ℝ × ℝ) :
    tc7LambdaRepaired p = if 4 ≤ p.2 then 8 else if p.1 < 6 then 12 else 18 := rfl

/-- Downward-depth 2D elastic corner-model shear modulus `μ` matching the Figure 9(a) corner
geometry: `1` for `Depth ≤ 4`, `1.5` for `4 < Depth ∧ (x < 6 ∨ Depth < 16 / 3)`, and `2.25` for
`6 ≤ x ∧ 16 / 3 ≤ Depth`. -/
def tc7MuDepth (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ 4 then 1 else if p.1 < 6 ∨ p.2 < 16 / 3 then 1.5 else 2.25

/-- Definitional expansion of `tc7MuDepth`. -/
theorem tc7MuDepth_def (p : ℝ × ℝ) :
    tc7MuDepth p = if p.2 ≤ 4 then 1 else if p.1 < 6 ∨ p.2 < 16 / 3 then 1.5 else 2.25 := rfl

/-- Downward-depth 2D elastic corner-model first Lamé parameter `λ` matching the Figure 9(a)
corner geometry: `8` for `Depth ≤ 4`, `12` for `4 < Depth ∧ (x < 6 ∨ Depth < 16 / 3)`, and `18`
for `6 ≤ x ∧ 16 / 3 ≤ Depth`. -/
def tc7LambdaDepth (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ 4 then 8 else if p.1 < 6 ∨ p.2 < 16 / 3 then 12 else 18

/-- Definitional expansion of `tc7LambdaDepth`. -/
theorem tc7LambdaDepth_def (p : ℝ × ℝ) :
    tc7LambdaDepth p = if p.2 ≤ 4 then 8 else if p.1 < 6 ∨ p.2 < 16 / 3 then 12 else 18 := rfl

/-- Zero 2D elastic initial displacement `tc7Initial ≡ 0`. -/
def tc7Initial (_p : ℝ × ℝ) : ℝ := 0

/-- 2D elastic Ricker-modulated bump source term agreeing with `tc6Source`. -/
def tc7Source (t₀ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ := tc6Source t₀ q

/-- `tc7Source t₀` is `C^∞` smooth on `ℝ × ℝ × ℝ`. -/
theorem contDiff_tc7Source (t₀ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (tc7Source t₀) :=
  contDiff_tc6Source t₀

/-- For every fixed `t`, `(x, y) ↦ tc7Source t₀ (x, y, t)` has compact support contained in
`Metric.closedBall (4, 2) 0.01`. -/
theorem hasCompactSupport_tc7Source_space (t₀ t : ℝ) :
    HasCompactSupport (fun p : ℝ × ℝ ↦ tc7Source t₀ (p.1, p.2, t)) ∧
      tsupport (fun p : ℝ × ℝ ↦ tc7Source t₀ (p.1, p.2, t)) ⊆ Metric.closedBall (4, 2) 0.01 :=
  hasCompactSupport_tc6Source_space t₀ t

/-- `tc7Density` is strictly positive everywhere (`ρ = 0.25 > 0`). -/
theorem tc7Density_pos (p : ℝ × ℝ) : 0 < tc7Density p := by
  rw [tc7Density_def]
  norm_num

/-- `tc7MuRepaired` is strictly positive everywhere (`1 ≤ μ ≤ 2.25`). -/
theorem tc7MuRepaired_pos (p : ℝ × ℝ) : 0 < tc7MuRepaired p := by
  rw [tc7MuRepaired_def]
  split_ifs <;> norm_num

/-- `tc7LambdaRepaired` is strictly positive everywhere (`8 ≤ λ ≤ 18`). -/
theorem tc7LambdaRepaired_pos (p : ℝ × ℝ) : 0 < tc7LambdaRepaired p := by
  rw [tc7LambdaRepaired_def]
  split_ifs <;> norm_num

/-- `tc7MuDepth` is strictly positive everywhere (`1 ≤ μ ≤ 2.25`). -/
theorem tc7MuDepth_pos (p : ℝ × ℝ) : 0 < tc7MuDepth p := by
  rw [tc7MuDepth_def]
  split_ifs <;> norm_num

/-- `tc7LambdaDepth` is strictly positive everywhere (`8 ≤ λ ≤ 18`). -/
theorem tc7LambdaDepth_pos (p : ℝ × ℝ) : 0 < tc7LambdaDepth p := by
  rw [tc7LambdaDepth_def]
  split_ifs <;> norm_num

/-- Squared compressional (P-wave) speed `(2 * μ + λ) / ρ` for the repaired 2D elastic corner
model. -/
def tc7PWaveSpeedSq (p : ℝ × ℝ) : ℝ :=
  (2 * tc7MuRepaired p + tc7LambdaRepaired p) / tc7Density p

/-- Definitional expansion of `tc7PWaveSpeedSq`. -/
theorem tc7PWaveSpeedSq_def (p : ℝ × ℝ) :
    tc7PWaveSpeedSq p = (2 * tc7MuRepaired p + tc7LambdaRepaired p) / tc7Density p := rfl

/-- Pointwise evaluation of `tc7PWaveSpeedSq`. -/
@[simp, grind =]
theorem tc7PWaveSpeedSq_apply (p : ℝ × ℝ) :
    tc7PWaveSpeedSq p = (2 * tc7MuRepaired p + tc7LambdaRepaired p) / tc7Density p := rfl

/-- Squared shear (S-wave) speed `μ / ρ` for the repaired 2D elastic corner model. -/
def tc7SWaveSpeedSq (p : ℝ × ℝ) : ℝ :=
  tc7MuRepaired p / tc7Density p

/-- Definitional expansion of `tc7SWaveSpeedSq`. -/
theorem tc7SWaveSpeedSq_def (p : ℝ × ℝ) :
    tc7SWaveSpeedSq p = tc7MuRepaired p / tc7Density p := rfl

/-- Pointwise evaluation of `tc7SWaveSpeedSq`. -/
@[simp, grind =]
theorem tc7SWaveSpeedSq_apply (p : ℝ × ℝ) :
    tc7SWaveSpeedSq p = tc7MuRepaired p / tc7Density p := rfl

/-- The squared P-wave speed `(2 * tc7MuRepaired p + tc7LambdaRepaired p) / tc7Density p` is
strictly positive everywhere. -/
theorem tc7PWaveSpeedSq_pos (p : ℝ × ℝ) :
    0 < (2 * tc7MuRepaired p + tc7LambdaRepaired p) / tc7Density p :=
  div_pos (by linarith [tc7MuRepaired_pos p, tc7LambdaRepaired_pos p]) (tc7Density_pos p)

/-- Global upper bound and attainment on `tcDomain2D` of the squared P-wave speed
`tc7PWaveSpeedSq`, with exact maximum `(2 * 2.25 + 18) / 0.25 = 90`. -/
theorem tc7PWaveSpeedSq_max :
    (∀ p, tc7PWaveSpeedSq p ≤ 90) ∧
    (∃ p ∈ tcDomain2D, tc7PWaveSpeedSq p = (2 * 2.25 + 18) / 0.25) ∧
    ((2 * 2.25 + 18 : ℝ) / 0.25 = 90) := by
  refine ⟨fun p ↦ ?_, ⟨(6, 2), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩,
    by norm_num⟩
  · rw [tc7PWaveSpeedSq_def, tc7MuRepaired_def, tc7LambdaRepaired_def, tc7Density_def]
    split_ifs <;> norm_num
  · rw [tc7PWaveSpeedSq_def, tc7MuRepaired_def, tc7LambdaRepaired_def, tc7Density_def]
    norm_num

/-- Positivity, global maximum `2.25 / 0.25 = 9` on `tcDomain2D`, and strict dominance
`tc7SWaveSpeedSq p < tc7PWaveSpeedSq p` for the squared S-wave speed. -/
theorem tc7SWaveSpeedSq_pos_and_max :
    (∀ p, 0 < tc7SWaveSpeedSq p) ∧
    (∀ p, tc7SWaveSpeedSq p ≤ 9) ∧
    (∃ p ∈ tcDomain2D, tc7SWaveSpeedSq p = 2.25 / 0.25 ∧ (2.25 : ℝ) / 0.25 = 9) ∧
    (∀ p, tc7SWaveSpeedSq p < tc7PWaveSpeedSq p) := by
  refine ⟨fun p ↦ div_pos (tc7MuRepaired_pos p) (tc7Density_pos p), fun p ↦ ?_,
    ⟨(6, 2), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_, by norm_num⟩,
    fun p ↦ ?_⟩
  · rw [tc7SWaveSpeedSq_def, tc7MuRepaired_def, tc7Density_def]
    split_ifs <;> norm_num
  · rw [tc7SWaveSpeedSq_def, tc7MuRepaired_def, tc7Density_def]
    norm_num
  · rw [tc7SWaveSpeedSq_def, tc7PWaveSpeedSq_def]
    exact div_lt_div_of_pos_right (by linarith [tc7MuRepaired_pos p, tc7LambdaRepaired_pos p])
      (tc7Density_pos p)

/-- Squared compressional (P-wave) speed `(2 * μ + λ) / ρ` for the Depth-coordinate 2D elastic
corner model. -/
def tc7PWaveSpeedSqDepth (p : ℝ × ℝ) : ℝ :=
  (2 * tc7MuDepth p + tc7LambdaDepth p) / tc7Density p

/-- Definitional expansion of `tc7PWaveSpeedSqDepth`. -/
theorem tc7PWaveSpeedSqDepth_def (p : ℝ × ℝ) :
    tc7PWaveSpeedSqDepth p = (2 * tc7MuDepth p + tc7LambdaDepth p) / tc7Density p := rfl

/-- Squared shear (S-wave) speed `μ / ρ` for the Depth-coordinate 2D elastic corner model. -/
def tc7SWaveSpeedSqDepth (p : ℝ × ℝ) : ℝ :=
  tc7MuDepth p / tc7Density p

/-- Definitional expansion of `tc7SWaveSpeedSqDepth`. -/
theorem tc7SWaveSpeedSqDepth_def (p : ℝ × ℝ) :
    tc7SWaveSpeedSqDepth p = tc7MuDepth p / tc7Density p := rfl

/-- Global upper bound and attainment on `tcDomain2D` at `(7, 6)` of the Depth-coordinate
squared P-wave speed `tc7PWaveSpeedSqDepth`, with exact maximum `90`. -/
theorem tc7PWaveSpeedSqDepth_max :
    (∀ p, 0 < tc7PWaveSpeedSqDepth p) ∧
    (∀ p, tc7PWaveSpeedSqDepth p ≤ 90) ∧
    (∃ p ∈ tcDomain2D, tc7PWaveSpeedSqDepth p = (2 * 2.25 + 18) / 0.25 ∧
      (2 * 2.25 + 18 : ℝ) / 0.25 = 90) := by
  refine ⟨fun p ↦ div_pos (by linarith [tc7MuDepth_pos p, tc7LambdaDepth_pos p])
      (tc7Density_pos p), fun p ↦ ?_,
    ⟨(7, 6), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_, by norm_num⟩⟩
  · rw [tc7PWaveSpeedSqDepth_def, tc7MuDepth_def, tc7LambdaDepth_def, tc7Density_def]
    split_ifs <;> norm_num
  · rw [tc7PWaveSpeedSqDepth_def, tc7MuDepth_def, tc7LambdaDepth_def, tc7Density_def]
    norm_num

/-- Positivity, global maximum `9` on `tcDomain2D` at `(7, 6)`, and strict dominance
`tc7SWaveSpeedSqDepth p < tc7PWaveSpeedSqDepth p` for the Depth-coordinate S-wave speed. -/
theorem tc7SWaveSpeedSqDepth_pos_and_max :
    (∀ p, 0 < tc7SWaveSpeedSqDepth p) ∧
    (∀ p, tc7SWaveSpeedSqDepth p ≤ 9) ∧
    (∃ p ∈ tcDomain2D, tc7SWaveSpeedSqDepth p = 2.25 / 0.25 ∧ (2.25 : ℝ) / 0.25 = 9) ∧
    (∀ p, tc7SWaveSpeedSqDepth p < tc7PWaveSpeedSqDepth p) := by
  refine ⟨fun p ↦ div_pos (tc7MuDepth_pos p) (tc7Density_pos p), fun p ↦ ?_,
    ⟨(7, 6), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_, by norm_num⟩,
    fun p ↦ ?_⟩
  · rw [tc7SWaveSpeedSqDepth_def, tc7MuDepth_def, tc7Density_def]
    split_ifs <;> norm_num
  · rw [tc7SWaveSpeedSqDepth_def, tc7MuDepth_def, tc7Density_def]
    norm_num
  · rw [tc7SWaveSpeedSqDepth_def, tc7PWaveSpeedSqDepth_def]
    exact div_lt_div_of_pos_right (by linarith [tc7MuDepth_pos p, tc7LambdaDepth_pos p])
      (tc7Density_pos p)

/-! ### Source-errata counterexamples (Appendix A.3) -/

/-- No real coordinate `y` satisfies the simultaneous strict inequalities `16 / 3 < y ∧ y < 4`. -/
theorem not_exists_tc5_middle_branch : ¬ ∃ y : ℝ, (16 / 3 : ℝ) < y ∧ y < 4 := by
  rintro ⟨y, h1, h2⟩
  linarith

/-- On `tcDomain2D`, `IsTc5VelocityLiteralBranch` is multi-valued both at `(7, 5)` (assigning `3`
and `1`) and at `(6, 2)` (assigning `6` and `1`). -/
theorem isTc5VelocityLiteralBranch_multivalued :
    ((7, 5) ∈ tcDomain2D ∧ IsTc5VelocityLiteralBranch (7, 5) 3 ∧
      IsTc5VelocityLiteralBranch (7, 5) 1 ∧ (3 : ℝ) ≠ 1) ∧
    ((6, 2) ∈ tcDomain2D ∧ IsTc5VelocityLiteralBranch (6, 2) 6 ∧
      IsTc5VelocityLiteralBranch (6, 2) 1 ∧ (6 : ℝ) ≠ 1) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, rfl⟩,
    Or.inr (Or.inr ⟨by norm_num, by norm_num, rfl⟩), by norm_num⟩,
    ⟨⟨by norm_num, by norm_num⟩, Or.inr (Or.inl ⟨Or.inl ⟨by norm_num, by norm_num⟩, rfl⟩),
      Or.inr (Or.inr ⟨by norm_num, by norm_num, rfl⟩), by norm_num⟩⟩

/-- On `tcDomain2D`, `IsTc7MuLiteralBranch` is multi-valued at `(7, 5)` (assigning `1` and `2.25`)
and at `(6, 2)` (assigning `1.5` and `2.25`). -/
theorem isTc7MuLiteralBranch_multivalued :
    ((7, 5) ∈ tcDomain2D ∧ IsTc7MuLiteralBranch (7, 5) 1 ∧
      IsTc7MuLiteralBranch (7, 5) 2.25 ∧ (1 : ℝ) ≠ 2.25) ∧
    ((6, 2) ∈ tcDomain2D ∧ IsTc7MuLiteralBranch (6, 2) 1.5 ∧
      IsTc7MuLiteralBranch (6, 2) 2.25 ∧ (1.5 : ℝ) ≠ 2.25) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, rfl⟩,
    Or.inr (Or.inr ⟨by norm_num, by norm_num, rfl⟩), by norm_num⟩,
    ⟨⟨by norm_num, by norm_num⟩, Or.inr (Or.inl ⟨Or.inl ⟨by norm_num, by norm_num⟩, rfl⟩),
      Or.inr (Or.inr ⟨by norm_num, by norm_num, rfl⟩), by norm_num⟩⟩

/-- On `tcDomain2D`, `IsTc7LambdaLiteralBranch` is multi-valued at `(7, 5)` (assigning `8` and
`18`) and at `(6, 2)` (assigning `12` and `18`). -/
theorem isTc7LambdaLiteralBranch_multivalued :
    ((7, 5) ∈ tcDomain2D ∧ IsTc7LambdaLiteralBranch (7, 5) 8 ∧
      IsTc7LambdaLiteralBranch (7, 5) 18 ∧ (8 : ℝ) ≠ 18) ∧
    ((6, 2) ∈ tcDomain2D ∧ IsTc7LambdaLiteralBranch (6, 2) 12 ∧
      IsTc7LambdaLiteralBranch (6, 2) 18 ∧ (12 : ℝ) ≠ 18) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, rfl⟩,
    Or.inr (Or.inr ⟨by norm_num, by norm_num, rfl⟩), by norm_num⟩,
    ⟨⟨by norm_num, by norm_num⟩, Or.inr (Or.inl ⟨Or.inl ⟨by norm_num, by norm_num⟩, rfl⟩),
      Or.inr (Or.inr ⟨by norm_num, by norm_num, rfl⟩), by norm_num⟩⟩

/-- Whenever `f₀ ≠ 0` and `t ≠ t₀`, `rickerWaveletMissingPiSq f₀ t₀ t` (with `π` in place of `π²`)
differs strictly from `rickerWavelet f₀ t₀ t`. -/
theorem rickerWaveletMissingPiSq_ne_rickerWavelet {f₀ t₀ t : ℝ} (hf : f₀ ≠ 0) (ht : t ≠ t₀) :
    rickerWaveletMissingPiSq f₀ t₀ t ≠ rickerWavelet f₀ t₀ t := by
  rw [rickerWaveletMissingPiSq_def, rickerWavelet_def]
  intro heq
  have hexp : Real.exp (-f₀ ^ 2 * Real.pi ^ 2 * (t - t₀) ^ 2) ≠ 0 := Real.exp_ne_zero _
  have hfac := mul_right_cancel₀ hexp heq
  have hprod : (Real.pi - Real.pi ^ 2) * (f₀ ^ 2 * (t - t₀) ^ 2) = 0 := by linarith
  have h1 : f₀ ^ 2 * (t - t₀) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hf) (pow_ne_zero 2 (sub_ne_zero.mpr ht))
  have hpi : Real.pi = Real.pi ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right h1)
  have hpi1 : Real.pi = 0 ∨ Real.pi = 1 := by
    have h0 : Real.pi * (Real.pi - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hp | hp <;> [left; right] <;> linarith
  have h2pi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  rcases hpi1 with h0 | h1 <;> linarith

end TestCases

end Papers.arxiv_2211_00084
