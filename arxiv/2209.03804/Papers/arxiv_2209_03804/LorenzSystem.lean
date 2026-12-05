module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Powell, Jia Guo, Sai Tej Parachuri,
   John Burns, Boone Estes, Andrew Kurdila, "Kernel Methods for Regression in Continuous Time
   over Subsets and Manifolds", arXiv:2209.03804, https://arxiv.org/abs/2209.03804. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The Lorenz System: Lyapunov Function, Absorbing Ellipsoid, and Omega-Limit Set

Formalization of the Lorenz dynamical system on `EuclideanSpace ℝ (Fin 3)` together with its
quadratic Lyapunov function, compact trapping ellipsoid, dilated positively invariant absorbing
sets, global forward existence and uniqueness, precompactness of forward orbits, and convergence
to the compact nonempty positive limit set.

## Main declarations

* `Papers.arxiv_2209_03804.lorenzField`, `Papers.arxiv_2209_03804.lorenzFieldPrinted`,
  `Papers.arxiv_2209_03804.contDiff_lorenzField`,
  `Papers.arxiv_2209_03804.locallyLipschitz_lorenzField`: standard Lorenz vector field (and its
  as-printed variant), smoothness, and local Lipschitz continuity.
* `Papers.arxiv_2209_03804.lorenzLyapunov`, `Papers.arxiv_2209_03804.lorenzLyapunovDeriv`,
  `Papers.arxiv_2209_03804.lorenzLyapunovGrad`,
  `Papers.arxiv_2209_03804.hasFDerivAt_lorenzLyapunov`,
  `Papers.arxiv_2209_03804.lorenzLyapunovGrad_apply_lorenzField`,
  `Papers.arxiv_2209_03804.hasDerivWithinAt_lorenzLyapunov_comp`,
  `Papers.arxiv_2209_03804.lorenzLyapunovGrad_apply_lorenzFieldPrinted`: Lyapunov function,
  Fréchet derivative, and orbital derivative along trajectories.
* `Papers.arxiv_2209_03804.lorenzOmega`,
  `Papers.arxiv_2209_03804.mem_lorenzOmega_iff_ellipsoid`,
  `Papers.arxiv_2209_03804.isCompact_lorenzOmega`, `Papers.arxiv_2209_03804.lorenzVBar`,
  `Papers.arxiv_2209_03804.lorenzVBar_achieved`, `Papers.arxiv_2209_03804.lorenzOmegaDilated`,
  `Papers.arxiv_2209_03804.isCompact_lorenzLyapunov_sublevel`,
  `Papers.arxiv_2209_03804.isCompact_lorenzOmegaDilated`,
  `Papers.arxiv_2209_03804.exists_neg_drift_outside_lorenzOmegaDilated`: trapping ellipsoid,
  achieved maximum, dilated sublevel sets, and uniform negative drift outside `Ω_ε`.
* `Papers.arxiv_2209_03804.lorenzLyapunov_le_max_along_localSol`,
  `Papers.arxiv_2209_03804.existsUnique_lorenz_globalForwardODESol`,
  `Papers.arxiv_2209_03804.isPositivelyInvariant_lorenzOmegaDilated`,
  `Papers.arxiv_2209_03804.exists_entry_time_lorenzOmegaDilated`,
  `Papers.arxiv_2209_03804.isCompact_closure_lorenzOrbit`: global forward existence and
  uniqueness, positive invariance, finite-time absorption, and orbit precompactness.
* `Papers.arxiv_2209_03804.lorenzOmegaLimit`,
  `Papers.arxiv_2209_03804.mem_lorenzOmegaLimit_iff_exists_seq`,
  `Papers.arxiv_2209_03804.nonempty_lorenzOmegaLimit`,
  `Papers.arxiv_2209_03804.isCompact_lorenzOmegaLimit`,
  `Papers.arxiv_2209_03804.lorenzOmegaLimit_subset_closure_orbit`,
  `Papers.arxiv_2209_03804.lorenzOmegaLimit_subset_lorenzOmegaDilated`,
  `Papers.arxiv_2209_03804.tendsto_infDist_lorenzOmegaLimit`: positive omega-limit set
  characterization, compactness, containment, and distance convergence.

## Source correspondence

- `continuousRegression.tex` (`arXiv:2209.03804v1`), Section 4
  (, lines 764–812):
  - Lines 764–768: Lorenz ODE (`lorenzField`, `lorenzFieldPrinted`).
  - Lines 788–795: Lyapunov function `V` (`lorenzLyapunov`) and orbital derivative `V̇`
    (`lorenzLyapunovDeriv`, `hasDerivWithinAt_lorenzLyapunov_comp`).
  - Lines 796–804: compact ellipsoid `Ω` (`lorenzOmega`, `mem_lorenzOmega_iff_ellipsoid`,
    `isCompact_lorenzOmega`), achieved maximum `V̄` (`lorenzVBar`, `lorenzVBar_achieved`), and
    dilated positively invariant absorbing set `Ω_ε` (`lorenzOmegaDilated`,
    `isPositivelyInvariant_lorenzOmegaDilated`, `exists_entry_time_lorenzOmegaDilated`).
  - Lines 804–812: orbit precompactness (`isCompact_closure_lorenzOrbit`) and positive limit set
    `ω⁺(φ₀)` (`lorenzOmegaLimit`, `mem_lorenzOmegaLimit_iff_exists_seq`,
    `isCompact_lorenzOmegaLimit`, `tendsto_infDist_lorenzOmegaLimit`).

## Formalization Notes

- In `continuousRegression.tex` (`arXiv:2209.03804v1`, Section 4,
  lines 765–767), the displayed Lorenz equations print `ẋ = σ (y - z)` and
  `ẏ = r (x - y - x z)` instead of the standard Lorenz equations `ẋ = σ (y - x)` and
  `ẏ = r x - y - x z` required to obtain the orbital derivative `V̇` on line 794. We formalize the
  dynamics on the standard Lorenz vector field `lorenzField` matching line 794, and also expose the
  as-printed field `lorenzFieldPrinted` together with its orbital derivative
  `lorenzLyapunovGrad_apply_lorenzFieldPrinted` to document the discrepancy.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2209_03804

/-! ## 1. Standard and As-Printed Lorenz Vector Fields -/

section VectorFields

/-- The standard Lorenz vector field on `EuclideanSpace ℝ (Fin 3)` with parameters `(σ, r, b)`,
sending `(x, y, z)` to `(σ (y - x), r x - y - x z, x y - b z)`. -/
def lorenzField (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * (p 1 - p 0), r * p 0 - p 1 - p 0 * p 2, p 0 * p 1 - b * p 2]

/-- Defining equality for `lorenzField`. -/
theorem lorenzField_def (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ r b p =
      WithLp.toLp 2 ![σ * (p 1 - p 0), r * p 0 - p 1 - p 0 * p 2, p 0 * p 1 - b * p 2] := by
  rfl

@[simp]
theorem lorenzField_apply_zero (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ r b p 0 = σ * (p 1 - p 0) := by rfl

@[simp]
theorem lorenzField_apply_one (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ r b p 1 = r * p 0 - p 1 - p 0 * p 2 := by rfl

@[simp]
theorem lorenzField_apply_two (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ r b p 2 = p 0 * p 1 - b * p 2 := by rfl

/-- The as-printed Lorenz vector field variant on `EuclideanSpace ℝ (Fin 3)`, sending `(x, y, z)`
to `(σ (y - z), r (x - y - x z), x y - b z)`. -/
def lorenzFieldPrinted (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * (p 1 - p 2), r * (p 0 - p 1 - p 0 * p 2), p 0 * p 1 - b * p 2]

/-- Defining equality for `lorenzFieldPrinted`. -/
theorem lorenzFieldPrinted_def (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzFieldPrinted σ r b p =
      WithLp.toLp 2 ![σ * (p 1 - p 2), r * (p 0 - p 1 - p 0 * p 2), p 0 * p 1 - b * p 2] := by
  rfl

@[simp]
theorem lorenzFieldPrinted_apply_zero (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzFieldPrinted σ r b p 0 = σ * (p 1 - p 2) := by rfl

@[simp]
theorem lorenzFieldPrinted_apply_one (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzFieldPrinted σ r b p 1 = r * (p 0 - p 1 - p 0 * p 2) := by rfl

@[simp]
theorem lorenzFieldPrinted_apply_two (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzFieldPrinted σ r b p 2 = p 0 * p 1 - b * p 2 := by rfl

/-- The standard Lorenz vector field is smooth (`C^ω`) on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_lorenzField (σ r b : ℝ) : ContDiff ℝ ⊤ (lorenzField σ r b) := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hpi : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦
      ![σ * (p 1 - p 0), r * p 0 - p 1 - p 0 * p 2, p 0 * p 1 - b * p 2]) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_const.mul ((hcoord 1).sub (hcoord 0))
    · exact ((contDiff_const.mul (hcoord 0)).sub (hcoord 1)).sub ((hcoord 0).mul (hcoord 2))
    · exact ((hcoord 0).mul (hcoord 1)).sub (contDiff_const.mul (hcoord 2))
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

/-- The standard Lorenz vector field is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitz_lorenzField (σ r b : ℝ) :
    LocallyLipschitzOn Set.univ (lorenzField σ r b) :=
  ((contDiff_lorenzField σ r b).of_le le_top).locallyLipschitz.locallyLipschitzOn

end VectorFields

/-! ## 2. Quadratic Lyapunov Function and Orbital Derivative -/

section Lyapunov

/-- Quadratic Lyapunov function `V(x, y, z) = r x^2 + σ y^2 + σ (z - 2 r)^2` for the Lorenz
system on `EuclideanSpace ℝ (Fin 3)`. -/
def lorenzLyapunov (σ r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  r * (p 0) ^ 2 + σ * (p 1) ^ 2 + σ * (p 2 - 2 * r) ^ 2

/-- Defining equality for `lorenzLyapunov`. -/
theorem lorenzLyapunov_def (σ r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzLyapunov σ r p = r * (p 0) ^ 2 + σ * (p 1) ^ 2 + σ * (p 2 - 2 * r) ^ 2 := by rfl

/-- Nonnegativity of `lorenzLyapunov σ r` when `0 < σ` and `0 < r`. -/
theorem lorenzLyapunov_nonneg {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ lorenzLyapunov σ r p := by
  rw [lorenzLyapunov_def]; positivity

/-- Continuity of `lorenzLyapunov σ r` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_lorenzLyapunov (σ r : ℝ) : Continuous (lorenzLyapunov σ r) := by
  have hc : ∀ i : Fin 3, Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine ((continuous_const.mul ((hc 0).pow 2)).add
    (continuous_const.mul ((hc 1).pow 2))).add
    (continuous_const.mul (((hc 2).sub continuous_const).pow 2))

/-- Orbital derivative `V̇(x, y, z) = -2 σ (r x^2 + y^2 + b z^2 - 2 b r z)` of `lorenzLyapunov`
along the standard Lorenz vector field `lorenzField`. -/
def lorenzLyapunovDeriv (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -2 * σ * (r * (p 0) ^ 2 + (p 1) ^ 2 + b * (p 2) ^ 2 - 2 * b * r * p 2)

/-- Defining equality for `lorenzLyapunovDeriv`. -/
theorem lorenzLyapunovDeriv_def (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzLyapunovDeriv σ r b p =
      -2 * σ * (r * (p 0) ^ 2 + (p 1) ^ 2 + b * (p 2) ^ 2 - 2 * b * r * p 2) := by rfl

/-- Continuity of `lorenzLyapunovDeriv σ r b` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_lorenzLyapunovDeriv (σ r b : ℝ) : Continuous (lorenzLyapunovDeriv σ r b) := by
  have hc : ∀ i : Fin 3, Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact continuous_const.mul
    ((((continuous_const.mul ((hc 0).pow 2)).add ((hc 1).pow 2)).add
      (continuous_const.mul ((hc 2).pow 2))).sub (continuous_const.mul (hc 2)))

/-- Explicit Fréchet derivative linear functional of `lorenzLyapunov σ r` at `p`. -/
noncomputable def lorenzLyapunovGrad (σ r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (2 * r * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
  (2 * σ * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
  (2 * σ * (p 2 - 2 * r)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)

/-- Defining equality for `lorenzLyapunovGrad`. -/
theorem lorenzLyapunovGrad_def (σ r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzLyapunovGrad σ r p =
      (2 * r * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
      (2 * σ * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
      (2 * σ * (p 2 - 2 * r)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) := by rfl

@[simp]
theorem lorenzLyapunovGrad_apply (σ r : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    lorenzLyapunovGrad σ r p v =
      2 * r * p 0 * v 0 + 2 * σ * p 1 * v 1 + 2 * σ * (p 2 - 2 * r) * v 2 := by
  rw [lorenzLyapunovGrad_def]
  rfl

/-- `lorenzLyapunov σ r` has explicit Fréchet derivative `lorenzLyapunovGrad σ r p` at every `p`. -/
theorem hasFDerivAt_lorenzLyapunov (σ r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (lorenzLyapunov σ r) (lorenzLyapunovGrad σ r p) p := by
  have hd : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) p :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ r * (q 0) ^ 2)
      ((2 * r * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p := by
    convert ((hd 0).pow 2).const_mul r using 1
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ σ * (q 1) ^ 2)
      ((2 * σ * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
    convert ((hd 1).pow 2).const_mul σ using 1
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ σ * (q 2 - 2 * r) ^ 2)
      ((2 * σ * (p 2 - 2 * r)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
    convert (((hd 2).sub_const (2 * r)).pow 2).const_mul σ using 1
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hsum : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 3) ↦
        r * (q 0) ^ 2 + σ * (q 1) ^ 2 + σ * (q 2 - 2 * r) ^ 2)
      (lorenzLyapunovGrad σ r p) p := by
    rw [lorenzLyapunovGrad_def]
    exact (h0.fun_add h1).fun_add h2
  exact hsum

/-- Contracting `lorenzLyapunovGrad` with the standard Lorenz vector field `lorenzField` yields
`lorenzLyapunovDeriv`. -/
theorem lorenzLyapunovGrad_apply_lorenzField (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzLyapunovGrad σ r p (lorenzField σ r b p) = lorenzLyapunovDeriv σ r b p := by
  simp only [lorenzLyapunovGrad_apply, lorenzField_apply_zero, lorenzField_apply_one,
    lorenzField_apply_two, lorenzLyapunovDeriv_def]
  ring

/-- Along any global forward ODE solution `φ` of the standard Lorenz system, the composite
`t ↦ lorenzLyapunov σ r (φ t)` has derivative `lorenzLyapunovDeriv σ r b (φ t)` within `[0, ∞)`. -/
theorem hasDerivWithinAt_lorenzLyapunov_comp {σ r b : ℝ} {φ₀ : EuclideanSpace ℝ (Fin 3)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : ODE.IsGlobalForwardODESol (lorenzField σ r b) Set.univ φ₀ φ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ lorenzLyapunov σ r (φ s))
      (lorenzLyapunovDeriv σ r b (φ t)) (Set.Ici 0) t := by
  rw [← lorenzLyapunovGrad_apply_lorenzField σ r b (φ t)]
  exact (hasFDerivAt_lorenzLyapunov σ r (φ t)).comp_hasDerivWithinAt t (hφ.hasDerivWithinAt ht)

/-- Contracting `lorenzLyapunovGrad` with the as-printed vector field `lorenzFieldPrinted` yields
an explicit polynomial expression differing from `lorenzLyapunovDeriv`. -/
theorem lorenzLyapunovGrad_apply_lorenzFieldPrinted (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzLyapunovGrad σ r p (lorenzFieldPrinted σ r b p) =
      2 * σ * (-r * p 0 * p 2 - r * (p 1) ^ 2 + (1 - r) * p 0 * p 1 * p 2 -
        b * (p 2) ^ 2 + 2 * b * r * p 2) := by
  simp only [lorenzLyapunovGrad_apply, lorenzFieldPrinted_apply_zero,
    lorenzFieldPrinted_apply_one, lorenzFieldPrinted_apply_two]
  ring

end Lyapunov

/-! ## 3. Trapping Ellipsoid, Achieved Maximum, Dilated Sublevels, and Negative Drift -/

section EllipsoidAndDrift

/-- The region `Ω = {p | 0 ≤ V̇(p)}` where the orbital derivative of the Lorenz Lyapunov function
is nonnegative. -/
def lorenzOmega (σ r b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 0 ≤ lorenzLyapunovDeriv σ r b p}

/-- Defining equality for `lorenzOmega`. -/
theorem lorenzOmega_def (σ r b : ℝ) :
    lorenzOmega σ r b = {p | 0 ≤ lorenzLyapunovDeriv σ r b p} := by rfl

@[simp]
theorem mem_lorenzOmega_iff (σ r b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ lorenzOmega σ r b ↔ 0 ≤ lorenzLyapunovDeriv σ r b p := by rfl

/-- For positive parameters `σ, r, b > 0`, `lorenzOmega σ r b` is the closed solid ellipsoid
`x^2 / (√(b r))^2 + y^2 / (√b · r)^2 + (z - r)^2 / r^2 ≤ 1`. -/
theorem mem_lorenzOmega_iff_ellipsoid {σ r b : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b)
    (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ lorenzOmega σ r b ↔
      (p 0) ^ 2 / (Real.sqrt (b * r)) ^ 2 + (p 1) ^ 2 / (Real.sqrt b * r) ^ 2 +
        (p 2 - r) ^ 2 / r ^ 2 ≤ 1 := by
  have hbr : (Real.sqrt (b * r)) ^ 2 = b * r := Real.sq_sqrt (mul_pos hb hr).le
  have hbr2 : (Real.sqrt b * r) ^ 2 = b * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb.le]
  rw [mem_lorenzOmega_iff, lorenzLyapunovDeriv_def, hbr, hbr2]
  have hbr_ne : b * r ≠ 0 := (mul_pos hb hr).ne'
  have hbr2_pos : 0 < b * r ^ 2 := mul_pos hb (sq_pos_of_pos hr)
  have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
  have hfrac : (p 0) ^ 2 / (b * r) + (p 1) ^ 2 / (b * r ^ 2) + (p 2 - r) ^ 2 / r ^ 2 =
      (r * (p 0) ^ 2 + (p 1) ^ 2 + b * (p 2 - r) ^ 2) / (b * r ^ 2) := by
    field_simp [hbr_ne, hbr2_pos.ne', hr2_ne]
  rw [hfrac, div_le_one hbr2_pos]
  constructor
  · intro h
    have hnonpos : r * (p 0) ^ 2 + (p 1) ^ 2 + b * (p 2) ^ 2 - 2 * b * r * p 2 ≤ 0 := by
      nlinarith
    nlinarith
  · intro h
    have hnonpos : r * (p 0) ^ 2 + (p 1) ^ 2 + b * (p 2) ^ 2 - 2 * b * r * p 2 ≤ 0 := by
      nlinarith
    nlinarith

/-- For positive parameters `σ, r, b > 0`, `lorenzOmega σ r b` is nonempty (it contains the
ellipsoid center `(0, 0, r)`). -/
theorem nonempty_lorenzOmega {σ r b : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) :
    (lorenzOmega σ r b).Nonempty := by
  refine ⟨WithLp.toLp 2 ![0, 0, r], ?_⟩
  rw [mem_lorenzOmega_iff_ellipsoid hσ hr hb]
  simp

/-- For positive parameters `σ, r, b > 0`, `lorenzOmega σ r b` is compact in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_lorenzOmega {σ r b : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) :
    IsCompact (lorenzOmega σ r b) := by
  have hclosed : IsClosed (lorenzOmega σ r b) :=
    isClosed_Ici.preimage (continuous_lorenzLyapunovDeriv σ r b)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    (Real.sqrt (b * r + b * r ^ 2 + 4 * r ^ 2))).of_isClosed_subset hclosed fun p hp ↦ ?_
  rw [mem_closedBall_zero_iff]
  rw [mem_lorenzOmega_iff, lorenzLyapunovDeriv_def] at hp
  have hquad : r * (p 0) ^ 2 + (p 1) ^ 2 + b * (p 2 - r) ^ 2 ≤ b * r ^ 2 := by nlinarith
  have hp0 : (p 0) ^ 2 ≤ b * r := by
    have : r * (p 0) ^ 2 ≤ r * (b * r) := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2 - r)]
    exact le_of_mul_le_mul_left this hr
  have hp1 : (p 1) ^ 2 ≤ b * r ^ 2 := by
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 2 - r)]
  have hp2_shift : (p 2 - r) ^ 2 ≤ r ^ 2 := by
    have : b * (p 2 - r) ^ 2 ≤ b * r ^ 2 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    exact le_of_mul_le_mul_left this hb
  have hp2 : (p 2) ^ 2 ≤ 4 * r ^ 2 := by nlinarith [sq_nonneg (p 2 - 2 * r)]
  have hnorm_sq : ‖p‖ ^ 2 ≤ b * r + b * r ^ 2 + 4 * r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  exact le_of_sq_le_sq (hnorm_sq.trans_eq (Real.sq_sqrt (by positivity)).symm)
    (Real.sqrt_nonneg _)

/-- Maximum value `V̄ = sup_{p ∈ Ω} V(p)` of the Lorenz Lyapunov function on the ellipsoid `Ω`. -/
noncomputable def lorenzVBar (σ r b : ℝ) : ℝ :=
  sSup (lorenzLyapunov σ r '' lorenzOmega σ r b)

/-- Defining equality for `lorenzVBar`. -/
theorem lorenzVBar_def (σ r b : ℝ) :
    lorenzVBar σ r b = sSup (lorenzLyapunov σ r '' lorenzOmega σ r b) := by rfl

/-- The supremum `lorenzVBar σ r b` is attained on `lorenzOmega σ r b` and bounds
`lorenzLyapunov σ r` everywhere on `lorenzOmega σ r b`. -/
theorem lorenzVBar_achieved {σ r b : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) :
    (∃ p ∈ lorenzOmega σ r b, lorenzLyapunov σ r p = lorenzVBar σ r b) ∧
      ∀ p ∈ lorenzOmega σ r b, lorenzLyapunov σ r p ≤ lorenzVBar σ r b := by
  obtain ⟨p, hpΩ, hpmax⟩ := (isCompact_lorenzOmega hσ hr hb).exists_isMaxOn
    (nonempty_lorenzOmega hσ hr hb) (continuous_lorenzLyapunov σ r).continuousOn
  have hgreat : IsGreatest (lorenzLyapunov σ r '' lorenzOmega σ r b) (lorenzLyapunov σ r p) :=
    ⟨⟨p, hpΩ, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hpmax hq⟩
  have heq : lorenzVBar σ r b = lorenzLyapunov σ r p := hgreat.csSup_eq
  exact ⟨⟨p, hpΩ, heq.symm⟩, fun q hq ↦ heq.symm ▸ hpmax hq⟩

/-- Every point of `lorenzOmega σ r b` satisfies `lorenzLyapunov σ r p ≤ lorenzVBar σ r b`. -/
theorem lorenzLyapunov_le_lorenzVBar {σ r b : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ lorenzOmega σ r b) :
    lorenzLyapunov σ r p ≤ lorenzVBar σ r b :=
  (lorenzVBar_achieved hσ hr hb).2 p hp

/-- Nonnegativity of `lorenzVBar σ r b` for positive parameters `σ, r, b > 0`. -/
theorem lorenzVBar_nonneg {σ r b : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) :
    0 ≤ lorenzVBar σ r b := by
  obtain ⟨p, _, hp⟩ := (lorenzVBar_achieved hσ hr hb).1
  exact hp ▸ lorenzLyapunov_nonneg hσ hr p

/-- Dilated sublevel set `Ω_ε = {p | V(p) ≤ V̄ + ε}` of the Lorenz Lyapunov function. -/
def lorenzOmegaDilated (σ r b ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | lorenzLyapunov σ r p ≤ lorenzVBar σ r b + ε}

/-- Defining equality for `lorenzOmegaDilated`. -/
theorem lorenzOmegaDilated_def (σ r b ε : ℝ) :
    lorenzOmegaDilated σ r b ε = {p | lorenzLyapunov σ r p ≤ lorenzVBar σ r b + ε} := by rfl

@[simp]
theorem mem_lorenzOmegaDilated_iff (σ r b ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ lorenzOmegaDilated σ r b ε ↔ lorenzLyapunov σ r p ≤ lorenzVBar σ r b + ε := by rfl

/-- Every sublevel set `{p | lorenzLyapunov σ r p ≤ M}` is compact for `0 < σ` and `0 < r`. -/
theorem isCompact_lorenzLyapunov_sublevel {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (M : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin 3) | lorenzLyapunov σ r p ≤ M} := by
  have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin 3) | lorenzLyapunov σ r p ≤ M} :=
    isClosed_Iic.preimage (continuous_lorenzLyapunov σ r)
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    (Real.sqrt (M' / r + 3 * (M' / σ) + 8 * r ^ 2))).of_isClosed_subset hclosed fun p hp ↦ ?_
  rw [mem_closedBall_zero_iff]
  have hpM' : r * (p 0) ^ 2 + σ * (p 1) ^ 2 + σ * (p 2 - 2 * r) ^ 2 ≤ M' :=
    (show lorenzLyapunov σ r p ≤ M from hp).trans (le_max_left M 0)
  have hp0 : (p 0) ^ 2 ≤ M' / r := (le_div_iff₀ hr).mpr (by
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2 - 2 * r)])
  have hp1 : (p 1) ^ 2 ≤ M' / σ := (le_div_iff₀ hσ).mpr (by
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 2 - 2 * r)])
  have hp2_shift : (p 2 - 2 * r) ^ 2 ≤ M' / σ := (le_div_iff₀ hσ).mpr (by
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)])
  have hp2 : (p 2) ^ 2 ≤ 2 * (p 2 - 2 * r) ^ 2 + 8 * r ^ 2 := by
    nlinarith [sq_nonneg (p 2 - 4 * r)]
  have hnorm_sq : ‖p‖ ^ 2 ≤ M' / r + 3 * (M' / σ) + 8 * r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  exact le_of_sq_le_sq (hnorm_sq.trans_eq (Real.sq_sqrt (by positivity)).symm)
    (Real.sqrt_nonneg _)

/-- Every dilated sublevel set `lorenzOmegaDilated σ r b ε` is compact for `0 < σ` and `0 < r`. -/
theorem isCompact_lorenzOmegaDilated {σ r b : ℝ} (hσ : 0 < σ) (hr : 0 < r) (ε : ℝ) :
    IsCompact (lorenzOmegaDilated σ r b ε) :=
  isCompact_lorenzLyapunov_sublevel hσ hr (lorenzVBar σ r b + ε)

/-- For `0 ≤ ε` and positive parameters `σ, r, b > 0`, `lorenzOmega` is contained in
`lorenzOmegaDilated`. -/
theorem lorenzOmega_subset_lorenzOmegaDilated {σ r b ε : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) (hε : 0 ≤ ε) :
    lorenzOmega σ r b ⊆ lorenzOmegaDilated σ r b ε := fun p hp ↦ by
  rw [mem_lorenzOmegaDilated_iff]
  linarith [lorenzLyapunov_le_lorenzVBar hσ hr hb hp]

private lemma lorenzLyapunovDeriv_lt_zero_of_gt_lorenzVBar {σ r b : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : lorenzVBar σ r b < lorenzLyapunov σ r p) :
    lorenzLyapunovDeriv σ r b p < 0 := by
  by_contra hnot
  have hmem : p ∈ lorenzOmega σ r b := not_lt.mp hnot
  linarith [lorenzLyapunov_le_lorenzVBar hσ hr hb hmem]

/-- Outside any dilated absorbing set `Ω_ε` (`ε > 0`), the orbital derivative `lorenzLyapunovDeriv`
is bounded above by a uniform strictly negative constant `-c < 0`. -/
theorem exists_neg_drift_outside_lorenzOmegaDilated {σ r b ε : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) (hε : 0 < ε) :
    ∃ c > 0, ∀ p : EuclideanSpace ℝ (Fin 3),
      lorenzVBar σ r b + ε ≤ lorenzLyapunov σ r p → lorenzLyapunovDeriv σ r b p ≤ -c := by
  let C : ℝ := max 1 (max σ (2 * σ / b))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCσ : σ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2σb : 2 * σ / b ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  let R : ℝ := max (lorenzVBar σ r b + ε + 1) (2 * σ * r ^ 2 + C * (b * r ^ 2 + 1 / (2 * σ)))
  have hfar : ∀ p : EuclideanSpace ℝ (Fin 3),
      R ≤ lorenzLyapunov σ r p → lorenzLyapunovDeriv σ r b p ≤ -1 := fun p hp ↦ by
    have hR2 : 2 * σ * r ^ 2 + C * (b * r ^ 2 + 1 / (2 * σ)) ≤ lorenzLyapunov σ r p :=
      (le_max_right _ _).trans hp
    have hV_le : lorenzLyapunov σ r p ≤
        2 * σ * r ^ 2 + C * (r * (p 0) ^ 2 + (p 1) ^ 2 + b * (p 2 - r) ^ 2) := by
      rw [lorenzLyapunov_def]
      have hz : (p 2 - 2 * r) ^ 2 ≤ 2 * (p 2 - r) ^ 2 + 2 * r ^ 2 := by
        nlinarith [sq_nonneg (p 2)]
      have h0 : r * (p 0) ^ 2 ≤ C * (r * (p 0) ^ 2) :=
        le_mul_of_one_le_left (mul_nonneg hr.le (sq_nonneg (p 0))) hC1
      have h1 : σ * (p 1) ^ 2 ≤ C * (p 1) ^ 2 := mul_le_mul_of_nonneg_right hCσ (sq_nonneg _)
      have h2 : 2 * σ * (p 2 - r) ^ 2 ≤ C * (b * (p 2 - r) ^ 2) := by
        have hCb : 2 * σ ≤ C * b := (div_le_iff₀ hb).mp hC2σb
        nlinarith [sq_nonneg (p 2 - r)]
      nlinarith
    have hquad : b * r ^ 2 + 1 / (2 * σ) ≤ r * (p 0) ^ 2 + (p 1) ^ 2 + b * (p 2 - r) ^ 2 := by
      nlinarith
    rw [lorenzLyapunovDeriv_def]
    have hmul : 2 * σ * (1 / (2 * σ)) = 1 := by field_simp [hσ.ne']
    nlinarith
  let A : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | lorenzVBar σ r b + ε ≤ lorenzLyapunov σ r p ∧ lorenzLyapunov σ r p ≤ R}
  rcases A.eq_empty_or_nonempty with hA_empty | hA_ne
  · refine ⟨1, zero_lt_one, fun p hp ↦ hfar p ?_⟩
    by_contra hlt
    have hmem : p ∈ A := ⟨hp, (not_le.mp hlt).le⟩
    rw [hA_empty] at hmem
    exact hmem
  · have hA_comp : IsCompact A :=
      (isCompact_lorenzLyapunov_sublevel hσ hr R).of_isClosed_subset
        ((isClosed_Ici.preimage (continuous_lorenzLyapunov σ r)).inter
          (isClosed_Iic.preimage (continuous_lorenzLyapunov σ r)))
        (fun _ hp ↦ hp.2)
    obtain ⟨p₀, hp₀A, hp₀max⟩ := hA_comp.exists_isMaxOn hA_ne
      (continuous_lorenzLyapunovDeriv σ r b).continuousOn
    have hp₀_neg : lorenzLyapunovDeriv σ r b p₀ < 0 :=
      lorenzLyapunovDeriv_lt_zero_of_gt_lorenzVBar hσ hr hb (by linarith [hp₀A.1])
    refine ⟨min 1 (-lorenzLyapunovDeriv σ r b p₀), lt_min zero_lt_one (neg_pos.mpr hp₀_neg),
      fun p hp ↦ ?_⟩
    by_cases hpR : lorenzLyapunov σ r p ≤ R
    · have hle : lorenzLyapunovDeriv σ r b p ≤ lorenzLyapunovDeriv σ r b p₀ :=
        hp₀max ⟨hp, hpR⟩
      linarith [min_le_right (1 : ℝ) (-lorenzLyapunovDeriv σ r b p₀)]
    · have hle : lorenzLyapunovDeriv σ r b p ≤ -1 := hfar p (not_le.mp hpR).le
      linarith [min_le_left (1 : ℝ) (-lorenzLyapunovDeriv σ r b p₀)]

end EllipsoidAndDrift

/-! ## 4. Global Forward Existence, Positive Invariance, Absorption, and Omega-Limit Set -/

section DynamicsAndOmegaLimit

/-- Along any local forward ODE solution `φ` of the Lorenz system on `[0, T]`, `lorenzLyapunov`
remains bounded by any `M ≥ max (V (φ 0)) (V̄ + ε)` (with `ε > 0`). -/
theorem lorenzLyapunov_le_max_along_localSol {σ r b ε T M : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) (hε : 0 < ε)
    {φ₀ : EuclideanSpace ℝ (Fin 3)} {φ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : ODE.IsLocalForwardODESol (lorenzField σ r b) Set.univ φ₀ T φ)
    (hM : max (lorenzLyapunov σ r (φ 0)) (lorenzVBar σ r b + ε) ≤ M) :
    ∀ t ∈ Set.Icc 0 T, lorenzLyapunov σ r (φ t) ≤ M := by
  intro t₁ ht₁
  by_contra hnot
  have ht₁_gt : M < lorenzLyapunov σ r (φ t₁) := not_le.mp hnot
  let g : ℝ → ℝ := fun s ↦ lorenzLyapunov σ r (φ s)
  have hg_cont : ContinuousOn g (Set.Icc 0 t₁) :=
    (continuous_lorenzLyapunov σ r).comp_continuousOn
      (hφ.continuousOn.mono (Set.Icc_subset_Icc_right ht₁.2))
  let S : Set ℝ := {s ∈ Set.Icc 0 t₁ | g s ≤ M}
  have hS_closed : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₁.1⟩, (le_max_left _ _).trans hM⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀S : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀S.1.2 (fun h ↦ by linarith [h ▸ ht₀S.2])
  have hgt_right : ∀ s ∈ Set.Ioc t₀ t₁, M < g s := fun s hs ↦ by
    by_contra hle
    have hsS : s ∈ S := ⟨⟨ht₀S.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩
    exact (not_le_of_gt hs.1) (le_csSup hS_bdd hsS)
  have hgt₀_ge : M ≤ g t₀ := by
    have hcont : ContinuousWithinAt g (Set.Ioc t₀ t₁) t₀ :=
      (hg_cont t₀ ht₀S.1).mono (fun s hs ↦ ⟨ht₀S.1.1.trans hs.1.le, hs.2⟩)
    have hne : (𝓝[Set.Ioc t₀ t₁] t₀).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_right s hs).le)
  have hge_Ico : ∀ s ∈ Set.Ico t₀ t₁, M ≤ g s := fun s hs ↦
    hs.1.eq_or_lt.elim (fun h ↦ h ▸ hgt₀_ge) (fun hlt ↦ (hgt_right s ⟨hlt, hs.2.le⟩).le)
  have hderiv : ∀ s ∈ Set.Ico t₀ t₁,
      HasDerivWithinAt g (lorenzLyapunovDeriv σ r b (φ s)) (Set.Ici s) s := fun s hs ↦ by
    have hs' : s ∈ Set.Ico 0 T := ⟨ht₀S.1.1.trans hs.1, hs.2.trans_le ht₁.2⟩
    rw [← lorenzLyapunovGrad_apply_lorenzField σ r b (φ s)]
    exact (hasFDerivAt_lorenzLyapunov σ r (φ s)).comp_hasDerivWithinAt s
      (hφ.hasDerivWithinAt_Ici hs')
  have hle_end := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hg_cont.mono (Set.Icc_subset_Icc_left ht₀S.1.1)) hderiv
    (fun s hs ↦ by
      have hV_gt : lorenzVBar σ r b < g s :=
        lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (hM.trans (hge_Ico s hs)))
      simpa using (lorenzLyapunovDeriv_lt_zero_of_gt_lorenzVBar hσ hr hb hV_gt).le)
    ⟨ht₀_lt.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle_end
  linarith [ht₀S.2]

/-- **Global forward existence and uniqueness for the Lorenz system**: for positive parameters
`σ, r, b > 0` and any initial condition `φ₀ : EuclideanSpace ℝ (Fin 3)`, there exists a global
forward ODE solution on `[0, ∞)` that is unique on `Set.Ici 0`. -/
theorem existsUnique_lorenz_globalForwardODESol {σ r b : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) (φ₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (lorenzField σ r b) Set.univ φ₀ φ ∧
      ∀ ψ : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsGlobalForwardODESol (lorenzField σ r b) Set.univ φ₀ ψ →
        Set.EqOn ψ φ (Set.Ici 0) := by
  let M : ℝ := max (lorenzLyapunov σ r φ₀) (lorenzVBar σ r b + 1)
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {p | lorenzLyapunov σ r p ≤ M}
  obtain ⟨φ, hφ, _, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitz_lorenzField σ r b) (isCompact_lorenzLyapunov_sublevel hσ hr M)
    (Set.subset_univ K) (Set.mem_ofPred.mpr (le_max_left _ _))
    (fun _ _ _ hloc t ht ↦ lorenzLyapunov_le_max_along_localSol hσ hr hb zero_lt_one hloc
      (by rw [hloc.apply_zero]) t ht)
  exact ⟨φ, hφ, huniq⟩

/-- Every dilated sublevel set `lorenzOmegaDilated σ r b ε` (`ε > 0`) is positively invariant for
the Lorenz vector field `lorenzField σ r b`. -/
theorem isPositivelyInvariant_lorenzOmegaDilated {σ r b ε : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) (hε : 0 < ε) :
    ODE.IsPositivelyInvariant (lorenzField σ r b) (lorenzOmegaDilated σ r b ε) :=
  fun _ hφ hφ0 t ht ↦
    lorenzLyapunov_le_max_along_localSol hσ hr hb hε (hφ.restrict_Icc ht) (max_le hφ0 le_rfl)
      t ⟨ht, le_rfl⟩

/-- **Finite-time absorption into `Ω_ε`**: every global forward ODE solution of the Lorenz system
enters `lorenzOmegaDilated σ r b ε` (`ε > 0`) in finite time and remains there thereafter. -/
theorem exists_entry_time_lorenzOmegaDilated {σ r b ε : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) (hε : 0 < ε)
    {φ₀ : EuclideanSpace ℝ (Fin 3)} {φ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : ODE.IsGlobalForwardODESol (lorenzField σ r b) Set.univ φ₀ φ) :
    ∃ T ≥ 0, ∀ t ≥ T, φ t ∈ lorenzOmegaDilated σ r b ε := by
  obtain ⟨c, hc, hdrift⟩ := exists_neg_drift_outside_lorenzOmegaDilated hσ hr hb hε
  have hex : ∃ T ≥ 0, φ T ∈ lorenzOmegaDilated σ r b ε := by
    by_contra hnot
    push Not at hnot
    let T₁ : ℝ := (lorenzLyapunov σ r (φ 0) + 1) / c
    have hV0_nn : 0 ≤ lorenzLyapunov σ r (φ 0) := lorenzLyapunov_nonneg hσ hr (φ 0)
    have hT₁_nn : 0 ≤ T₁ := div_nonneg (by linarith) hc.le
    let h : ℝ → ℝ := fun s ↦ lorenzLyapunov σ r (φ s) + c * s
    have hh_cont : ContinuousOn h (Set.Icc 0 T₁) :=
      ((continuous_lorenzLyapunov σ r).comp_continuousOn
        (hφ.continuousOn.mono Set.Icc_subset_Ici_self)).add
        (continuousOn_const.mul continuousOn_id)
    have hh_deriv : ∀ s ∈ Set.Ico 0 T₁,
        HasDerivWithinAt h (lorenzLyapunovDeriv σ r b (φ s) + c) (Set.Ici s) s := fun s hs ↦ by
      have hV := (hasDerivWithinAt_lorenzLyapunov_comp hφ hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)
      have hl : HasDerivWithinAt (fun u : ℝ ↦ c * u) c (Set.Ici s) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul c).hasDerivWithinAt
      exact hV.fun_add hl
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hh_cont hh_deriv
      (fun s hs ↦ by
        have hout : lorenzVBar σ r b + ε < lorenzLyapunov σ r (φ s) := by
          simpa [mem_lorenzOmegaDilated_iff] using hnot s hs.1
        simpa using add_le_of_le_sub_right (by linarith [hdrift (φ s) hout.le]))
      ⟨hT₁_nn, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, h, mul_zero, add_zero] at hle
    have hcT₁ : c * T₁ = lorenzLyapunov σ r (φ 0) + 1 := by
      dsimp [T₁]; field_simp [hc.ne']
    linarith [lorenzLyapunov_nonneg hσ hr (φ T₁)]
  obtain ⟨T, hT, hφT⟩ := hex
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  have hshift : ODE.IsGlobalForwardODESol (lorenzField σ r b) Set.univ
      ((fun s ↦ φ (s + T)) 0) (fun s ↦ φ (s + T)) := by
    simpa only [zero_add] using hφ.shift hT
  have hstay := isPositivelyInvariant_lorenzOmegaDilated hσ hr hb hε
    (fun s ↦ φ (s + T)) hshift (by simpa only [zero_add] using hφT) (t - T) (sub_nonneg.mpr ht)
  simpa only [sub_add_cancel] using hstay

/-- **Orbit precompactness**: the closure of the forward orbit `φ '' Set.Ici 0` of any global
forward ODE solution of the Lorenz system is compact. -/
theorem isCompact_closure_lorenzOrbit {σ r b : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b)
    {φ₀ : EuclideanSpace ℝ (Fin 3)} {φ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : ODE.IsGlobalForwardODESol (lorenzField σ r b) Set.univ φ₀ φ) :
    IsCompact (closure (φ '' Set.Ici 0)) := by
  let M : ℝ := max (lorenzLyapunov σ r (φ 0)) (lorenzVBar σ r b + 1)
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {p | lorenzLyapunov σ r p ≤ M}
  have hK : IsCompact K := isCompact_lorenzLyapunov_sublevel hσ hr M
  have hsub : φ '' Set.Ici 0 ⊆ K := by
    rintro _ ⟨t, ht, rfl⟩
    exact lorenzLyapunov_le_max_along_localSol hσ hr hb zero_lt_one (hφ.restrict_Icc ht) le_rfl
      t ⟨ht, le_rfl⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

/-- Positive omega-limit set `ω⁺(φ)` of a trajectory `φ : ℝ → EuclideanSpace ℝ (Fin 3)`,
instantiated directly via Mathlib's canonical `omegaLimit`. -/
def lorenzOmegaLimit (φ : ℝ → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  omegaLimit Filter.atTop (fun t (_ : Unit) ↦ φ t) {()}

/-- Defining equality for `lorenzOmegaLimit`. -/
theorem lorenzOmegaLimit_def (φ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    lorenzOmegaLimit φ = omegaLimit Filter.atTop (fun t (_ : Unit) ↦ φ t) {()} := by rfl

/-- Sequential characterization of the positive omega-limit set: `y ∈ lorenzOmegaLimit φ` if and
only if there exists a sequence `t : ℕ → ℝ` tending to `+∞` with `φ (t k) → y`. -/
theorem mem_lorenzOmegaLimit_iff_exists_seq (φ : ℝ → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ lorenzOmegaLimit φ ↔
      ∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
        Filter.Tendsto (φ ∘ t) Filter.atTop (nhds y) := by
  rw [lorenzOmegaLimit_def, mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently]
  constructor
  · intro hy
    have hstep : ∀ n : ℕ, ∃ s ≥ (n : ℝ), φ s ∈ Metric.ball y (1 / ((n : ℝ) + 1)) := fun n ↦
      Filter.frequently_atTop.mp
        (hy (Metric.ball y (1 / ((n : ℝ) + 1))) (Metric.ball_mem_nhds y (by positivity))) (n : ℝ)
    choose t ht_ge ht_ball using hstep
    refine ⟨t, tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop,
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    exact (Metric.mem_ball.mp (ht_ball n)).trans_le (hle.trans hN.le)
  · rintro ⟨t, ht, hφt⟩ U hU
    rw [Filter.frequently_atTop]
    intro M
    have hboth := (ht.eventually_ge_atTop M).and (hφt.eventually hU)
    obtain ⟨n, hnM, hnU⟩ := hboth.exists
    exact ⟨t n, hnM, hnU⟩

/-- The positive omega-limit set of any trajectory is contained in the closure of its forward
orbit `φ '' Set.Ici 0`. -/
theorem lorenzOmegaLimit_subset_closure_orbit (φ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    lorenzOmegaLimit φ ⊆ closure (φ '' Set.Ici 0) := by
  have h := omegaLimit_subset_closure_image2 Filter.atTop (fun t (_ : Unit) ↦ φ t) {()}
    (Filter.Ici_mem_atTop (0 : ℝ))
  simpa only [lorenzOmegaLimit_def, Set.image2_singleton_right] using h

/-- For any global forward ODE solution `φ` of the Lorenz system, `lorenzOmegaLimit φ` is
nonempty. -/
theorem nonempty_lorenzOmegaLimit {σ r b : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b)
    {φ₀ : EuclideanSpace ℝ (Fin 3)} {φ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : ODE.IsGlobalForwardODESol (lorenzField σ r b) Set.univ φ₀ φ) :
    (lorenzOmegaLimit φ).Nonempty := by
  refine nonempty_omegaLimit_of_isCompact_absorbing Filter.atTop (fun t (_ : Unit) ↦ φ t) {()}
    (isCompact_closure_lorenzOrbit hσ hr hb hφ) ⟨Set.Ici 0, Filter.Ici_mem_atTop 0, ?_⟩
    (Set.singleton_nonempty ())
  rw [Set.image2_singleton_right]

/-- For any global forward ODE solution `φ` of the Lorenz system, `lorenzOmegaLimit φ` is
compact. -/
theorem isCompact_lorenzOmegaLimit {σ r b : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b)
    {φ₀ : EuclideanSpace ℝ (Fin 3)} {φ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : ODE.IsGlobalForwardODESol (lorenzField σ r b) Set.univ φ₀ φ) :
    IsCompact (lorenzOmegaLimit φ) :=
  (isCompact_closure_lorenzOrbit hσ hr hb hφ).of_isClosed_subset
    (isClosed_omegaLimit _ _ _) (lorenzOmegaLimit_subset_closure_orbit φ)

/-- For any global forward ODE solution `φ` of the Lorenz system and any `ε > 0`,
`lorenzOmegaLimit φ` is contained in the dilated absorbing set `lorenzOmegaDilated σ r b ε`. -/
theorem lorenzOmegaLimit_subset_lorenzOmegaDilated {σ r b ε : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) (hε : 0 < ε)
    {φ₀ : EuclideanSpace ℝ (Fin 3)} {φ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : ODE.IsGlobalForwardODESol (lorenzField σ r b) Set.univ φ₀ φ) :
    lorenzOmegaLimit φ ⊆ lorenzOmegaDilated σ r b ε := by
  obtain ⟨T, _, hT⟩ := exists_entry_time_lorenzOmegaDilated hσ hr hb hε hφ
  have h1 : lorenzOmegaLimit φ ⊆ closure (φ '' Set.Ici T) := by
    have h := omegaLimit_subset_closure_image2 Filter.atTop (fun t (_ : Unit) ↦ φ t) {()}
      (Filter.Ici_mem_atTop T)
    simpa only [lorenzOmegaLimit_def, Set.image2_singleton_right] using h
  refine h1.trans (closure_minimal ?_ (isCompact_lorenzOmegaDilated hσ hr ε).isClosed)
  rintro _ ⟨t, ht, rfl⟩
  exact hT t ht

/-- **Attraction to the omega-limit set**: along any global forward ODE solution `φ` of the Lorenz
system, the distance from `φ t` to `lorenzOmegaLimit φ` converges to `0` as `t → +∞`. -/
theorem tendsto_infDist_lorenzOmegaLimit {σ r b : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b)
    {φ₀ : EuclideanSpace ℝ (Fin 3)} {φ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : ODE.IsGlobalForwardODESol (lorenzField σ r b) Set.univ φ₀ φ) :
    Filter.Tendsto (fun t ↦ Metric.infDist (φ t) (lorenzOmegaLimit φ))
      Filter.atTop (nhds 0) := by
  have hne : (lorenzOmegaLimit φ).Nonempty := nonempty_lorenzOmegaLimit hσ hr hb hφ
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have habs : ∀ᶠ t in Filter.atTop,
      Set.MapsTo (fun _ : Unit ↦ φ t) {()} (closure (φ '' Set.Ici 0)) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht _ _
    exact subset_closure ⟨t, ht, rfl⟩
  have hev := eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    Filter.atTop (fun t (_ : Unit) ↦ φ t) {()}
    (isCompact_closure_lorenzOrbit hσ hr hb hφ) habs
    Metric.isOpen_thickening (Metric.self_subset_thickening hε _)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (Metric.mem_thickening_iff_infDist_lt hne).mp (hT t ht (Set.mem_singleton ()))

end DynamicsAndOmegaLimit

end Papers.arxiv_2209_03804
