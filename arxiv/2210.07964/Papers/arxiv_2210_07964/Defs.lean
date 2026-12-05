module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area of a frustum of hemiellipsoid,
   through hypergeometric function approach", arXiv:2210.07964 (v1),
   https://arxiv.org/abs/2210.07964. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Appell
public import PaperLib.Analysis.SpecialFunctions.Srivastava
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Core Geometric and Hypergeometric Definitions for `arXiv:2210.07964v1`

This module defines the Euclidean geometric carriers, normalized radial parameters, Hausdorff
surface area functional, polar integrand, boundary difference operator, and specialized Appell
$F_2$ / Srivastava $F^{(3)}$ boundary expressions for a frustum of a triaxial hemiellipsoid,
together with their immediate algebraic, topological, and measurability API under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2210_07964.hemiellipsoidHeight`, `frustumBeta`, `frustumGamma`,
  `ellipsoidSurfaceSet`, `hemiellipsoidFrustum`, `ellipticalAnnulus`, `circularAnnulus`,
  `frustumCurvedSurfaceArea`, `frustumIntegrand`.
* `Papers.arxiv_2210_07964.frustumDiff`, `frustumSrivastavaF3`, `frustumAreaTerm`,
  `poleRegularized4F3Term`, `poleRegularized4F3`.

## Source correspondence

Formalizes definitions from `Frustum.tex` (`arXiv:2210.07964v1`):

* Section `\label{IP}`:
  - Theorem 1.1 (`\label{A13.50}`, L80–102): `poleRegularized4F3Term`, `poleRegularized4F3`.
  - Eq. (`a12.9`, L231): `frustumCurvedSurfaceArea`.
* Section `\label{T20.3}`:
  - Eq. (3.1) (L357): `frustumDiff`.
  - Theorem 3.1 (`\label{TH4}`, L360–373) and Eqs. (`p12.1`–`13x.120`, L386–441):
    `hemiellipsoidHeight`, `frustumBeta`, `frustumGamma`, `ellipsoidSurfaceSet`,
    `hemiellipsoidFrustum`, `ellipticalAnnulus`, `circularAnnulus`, `frustumIntegrand`,
    `frustumSrivastavaF3`, `frustumAreaTerm`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_07964

open MeasureTheory Measure Polynomial Set
open scoped ENNReal Nat Real Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Hemiellipsoid Height and Normalized Radial Parameters -/

/-- Upper hemiellipsoid height function `c * √(1 - p₀² / a² - p₁² / b²)`. -/
def hemiellipsoidHeight (a b c : ℝ) (p : ℝ²) : ℝ :=
  c * Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2)

/-- Unfolding identity for `hemiellipsoidHeight`. -/
theorem hemiellipsoidHeight_def (a b c : ℝ) :
    hemiellipsoidHeight a b c = fun p ↦
      c * Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) := by rfl

/-- Pointwise evaluation formula for `hemiellipsoidHeight`. -/
@[simp]
theorem hemiellipsoidHeight_apply (a b c : ℝ) (p : ℝ²) :
    hemiellipsoidHeight a b c p =
      c * Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) := by rfl

/-- Inner normalized radial parameter `β = √(1 - H² / c²)` for the upper plane `z = H`. -/
def frustumBeta (c H : ℝ) : ℝ :=
  Real.sqrt (1 - H ^ 2 / c ^ 2)

/-- Unfolding identity for `frustumBeta`. -/
theorem frustumBeta_def (c H : ℝ) :
    frustumBeta c H = Real.sqrt (1 - H ^ 2 / c ^ 2) := by rfl

/-- Pointwise evaluation formula for `frustumBeta`. -/
@[simp]
theorem frustumBeta_apply (c H : ℝ) :
    frustumBeta c H = Real.sqrt (1 - H ^ 2 / c ^ 2) := by rfl

/-- Nonnegativity of `frustumBeta`. -/
theorem frustumBeta_nonneg (c H : ℝ) : 0 ≤ frustumBeta c H :=
  Real.sqrt_nonneg _

/-- Squaring `frustumBeta c H` when `c ≠ 0` and `H² ≤ c²`. -/
theorem frustumBeta_sq {c H : ℝ} (hc : c ≠ 0) (hHc : H ^ 2 ≤ c ^ 2) :
    frustumBeta c H ^ 2 = 1 - H ^ 2 / c ^ 2 := by
  rw [frustumBeta_apply, Real.sq_sqrt]
  rw [sub_nonneg, div_le_one (sq_pos_of_ne_zero hc)]
  exact hHc

/-- Strict positivity of `frustumBeta c H` when `0 ≤ H < c`. -/
theorem frustumBeta_pos {c H : ℝ} (hH0 : 0 ≤ H) (hHc : H < c) :
    0 < frustumBeta c H := by
  have hc : 0 < c := hH0.trans_lt hHc
  rw [frustumBeta_apply, Real.sqrt_pos, sub_pos, div_lt_one (sq_pos_of_pos hc)]
  exact sq_lt_sq' (by linarith) hHc

/-- Upper bound `frustumBeta c H < 1` when `c ≠ 0` and `H ≠ 0`. -/
theorem frustumBeta_lt_one {c H : ℝ} (hc : c ≠ 0) (hH : H ≠ 0) :
    frustumBeta c H < 1 := by
  rw [frustumBeta_apply, Real.sqrt_lt' one_pos, one_pow]
  have hpos : 0 < H ^ 2 / c ^ 2 := div_pos (sq_pos_of_ne_zero hH) (sq_pos_of_ne_zero hc)
  linarith

/-- Outer normalized radial parameter `γ = √(1 - h² / c²)` for the lower plane `z = h`. -/
def frustumGamma (c h : ℝ) : ℝ :=
  Real.sqrt (1 - h ^ 2 / c ^ 2)

/-- Unfolding identity for `frustumGamma`. -/
theorem frustumGamma_def (c h : ℝ) :
    frustumGamma c h = Real.sqrt (1 - h ^ 2 / c ^ 2) := by rfl

/-- Pointwise evaluation formula for `frustumGamma`. -/
@[simp]
theorem frustumGamma_apply (c h : ℝ) :
    frustumGamma c h = Real.sqrt (1 - h ^ 2 / c ^ 2) := by rfl

/-- Nonnegativity of `frustumGamma`. -/
theorem frustumGamma_nonneg (c h : ℝ) : 0 ≤ frustumGamma c h :=
  Real.sqrt_nonneg _

/-- Squaring `frustumGamma c h` when `c ≠ 0` and `h² ≤ c²`. -/
theorem frustumGamma_sq {c h : ℝ} (hc : c ≠ 0) (hhc : h ^ 2 ≤ c ^ 2) :
    frustumGamma c h ^ 2 = 1 - h ^ 2 / c ^ 2 := by
  rw [frustumGamma_apply, Real.sq_sqrt]
  rw [sub_nonneg, div_le_one (sq_pos_of_ne_zero hc)]
  exact hhc

/-- Strict positivity of `frustumGamma c h` when `0 ≤ h < c`. -/
theorem frustumGamma_pos {c h : ℝ} (hh0 : 0 ≤ h) (hhc : h < c) :
    0 < frustumGamma c h := by
  have hc : 0 < c := hh0.trans_lt hhc
  rw [frustumGamma_apply, Real.sqrt_pos, sub_pos, div_lt_one (sq_pos_of_pos hc)]
  exact sq_lt_sq' (by linarith) hhc

/-- Upper bound `frustumGamma c h < 1` when `c ≠ 0` and `h ≠ 0`. -/
theorem frustumGamma_lt_one {c h : ℝ} (hc : c ≠ 0) (hh : h ≠ 0) :
    frustumGamma c h < 1 := by
  rw [frustumGamma_apply, Real.sqrt_lt' one_pos, one_pow]
  have hpos : 0 < h ^ 2 / c ^ 2 := div_pos (sq_pos_of_ne_zero hh) (sq_pos_of_ne_zero hc)
  linarith

/-- Ordering `frustumBeta c H < frustumGamma c h` when `0 ≤ h < H ≤ c`. -/
theorem frustumBeta_lt_frustumGamma {c h H : ℝ}
    (hh0 : 0 ≤ h) (hhH : h < H) (hHc : H ≤ c) :
    frustumBeta c H < frustumGamma c h := by
  have hc : 0 < c := (hh0.trans_lt hhH).trans_le hHc
  have hsq : h ^ 2 < H ^ 2 := sq_lt_sq' (by linarith) hhH
  have hlt : 1 - H ^ 2 / c ^ 2 < 1 - h ^ 2 / c ^ 2 := by
    have : h ^ 2 / c ^ 2 < H ^ 2 / c ^ 2 := div_lt_div_of_pos_right hsq (sq_pos_of_pos hc)
    linarith
  have hnonneg : 0 ≤ 1 - H ^ 2 / c ^ 2 := by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hc)]
    exact sq_le_sq' (by linarith) hHc
  rw [frustumBeta_apply, frustumGamma_apply]
  exact Real.sqrt_lt_sqrt hnonneg hlt

/-! ### 2. Spatial Frustum, Planar Annuli, Surface Area, and Polar Integrand -/

/-- Full ellipsoid surface `{q ∈ ℝ³ | q₀² / a² + q₁² / b² + q₂² / c² = 1}`. -/
def ellipsoidSurfaceSet (a b c : ℝ) : Set ℝ³ :=
  {q : ℝ³ | q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2 + q 2 ^ 2 / c ^ 2 = 1}

/-- Unfolding identity for `ellipsoidSurfaceSet`. -/
theorem ellipsoidSurfaceSet_def (a b c : ℝ) :
    ellipsoidSurfaceSet a b c =
      {q : ℝ³ | q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2 + q 2 ^ 2 / c ^ 2 = 1} := by rfl

/-- Membership characterization for `ellipsoidSurfaceSet`. -/
@[simp]
theorem mem_ellipsoidSurfaceSet_iff {a b c : ℝ} {q : ℝ³} :
    q ∈ ellipsoidSurfaceSet a b c ↔
      q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2 + q 2 ^ 2 / c ^ 2 = 1 := by rfl

/-- Curved frustum of the hemiellipsoid bounded between `z = h` and `z = H`. -/
def hemiellipsoidFrustum (a b c h H : ℝ) : Set ℝ³ :=
  {q : ℝ³ | q ∈ ellipsoidSurfaceSet a b c ∧ h ≤ q 2 ∧ q 2 ≤ H}

/-- Unfolding identity for `hemiellipsoidFrustum`. -/
theorem hemiellipsoidFrustum_def (a b c h H : ℝ) :
    hemiellipsoidFrustum a b c h H =
      {q : ℝ³ | q ∈ ellipsoidSurfaceSet a b c ∧ h ≤ q 2 ∧ q 2 ≤ H} := by rfl

/-- Membership characterization for `hemiellipsoidFrustum`. -/
@[simp]
theorem mem_hemiellipsoidFrustum_iff {a b c h H : ℝ} {q : ℝ³} :
    q ∈ hemiellipsoidFrustum a b c h H ↔
      q ∈ ellipsoidSurfaceSet a b c ∧ h ≤ q 2 ∧ q 2 ≤ H := by rfl

/-- Planar elliptical annulus `{p ∈ ℝ² | β² ≤ p₀² / a² + p₁² / b² ≤ γ²}`. -/
def ellipticalAnnulus (a b β γ : ℝ) : Set ℝ² :=
  {p : ℝ² | β ^ 2 ≤ p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 ∧
    p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 ≤ γ ^ 2}

/-- Unfolding identity for `ellipticalAnnulus`. -/
theorem ellipticalAnnulus_def (a b β γ : ℝ) :
    ellipticalAnnulus a b β γ =
      {p : ℝ² | β ^ 2 ≤ p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 ∧
        p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 ≤ γ ^ 2} := by rfl

/-- Membership characterization for `ellipticalAnnulus`. -/
@[simp]
theorem mem_ellipticalAnnulus_iff {a b β γ : ℝ} {p : ℝ²} :
    p ∈ ellipticalAnnulus a b β γ ↔
      β ^ 2 ≤ p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 ∧
        p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 ≤ γ ^ 2 := by rfl

/-- `ellipticalAnnulus` is closed in `ℝ²`. -/
theorem isClosed_ellipticalAnnulus (a b β γ : ℝ) :
    IsClosed (ellipticalAnnulus a b β γ) := by
  let f : ℝ² → ℝ := fun p ↦ p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2
  have hf : Continuous f := by
    refine Continuous.add ?_ ?_
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).div_const _
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.pow 2).div_const _
  exact isClosed_Icc.preimage hf

/-- `ellipticalAnnulus` is measurable in `ℝ²`. -/
theorem measurableSet_ellipticalAnnulus (a b β γ : ℝ) :
    MeasurableSet (ellipticalAnnulus a b β γ) :=
  (isClosed_ellipticalAnnulus a b β γ).measurableSet

/-- Planar circular annulus `{q ∈ ℝ² | β² ≤ q₀² + q₁² ≤ γ²}`. -/
def circularAnnulus (β γ : ℝ) : Set ℝ² :=
  {q : ℝ² | β ^ 2 ≤ q 0 ^ 2 + q 1 ^ 2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ γ ^ 2}

/-- Unfolding identity for `circularAnnulus`. -/
theorem circularAnnulus_def (β γ : ℝ) :
    circularAnnulus β γ =
      {q : ℝ² | β ^ 2 ≤ q 0 ^ 2 + q 1 ^ 2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ γ ^ 2} := by rfl

/-- Membership characterization for `circularAnnulus`. -/
@[simp]
theorem mem_circularAnnulus_iff {β γ : ℝ} {q : ℝ²} :
    q ∈ circularAnnulus β γ ↔
      β ^ 2 ≤ q 0 ^ 2 + q 1 ^ 2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ γ ^ 2 := by rfl

/-- `circularAnnulus` is closed in `ℝ²`. -/
theorem isClosed_circularAnnulus (β γ : ℝ) :
    IsClosed (circularAnnulus β γ) := by
  let f : ℝ² → ℝ := fun q ↦ q 0 ^ 2 + q 1 ^ 2
  have hf : Continuous f := by
    refine Continuous.add ?_ ?_
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.pow 2
  exact isClosed_Icc.preimage hf

/-- `circularAnnulus` is measurable in `ℝ²`. -/
theorem measurableSet_circularAnnulus (β γ : ℝ) :
    MeasurableSet (circularAnnulus β γ) :=
  (isClosed_circularAnnulus β γ).measurableSet

/-- Curved surface area of the hemiellipsoid frustum via 2-dimensional Hausdorff measure. -/
def frustumCurvedSurfaceArea (a b c h H : ℝ) : ℝ :=
  (μHE[2] (hemiellipsoidFrustum a b c h H)).toReal

/-- Unfolding identity for `frustumCurvedSurfaceArea`. -/
theorem frustumCurvedSurfaceArea_def (a b c h H : ℝ) :
    frustumCurvedSurfaceArea a b c h H =
      (μHE[2] (hemiellipsoidFrustum a b c h H)).toReal := by rfl

/-- Nonnegativity of `frustumCurvedSurfaceArea`. -/
theorem frustumCurvedSurfaceArea_nonneg (a b c h H : ℝ) :
    0 ≤ frustumCurvedSurfaceArea a b c h H := by
  rw [frustumCurvedSurfaceArea_def]
  exact ENNReal.toReal_nonneg

/-- Polar integrand `√(1 + c² r² / (1 - r²) * (cos² θ / a² + sin² θ / b²)) * r`. -/
def frustumIntegrand (a b c r θ : ℝ) : ℝ :=
  Real.sqrt (1 + c ^ 2 * r ^ 2 / (1 - r ^ 2) *
    (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)) * r

/-- Unfolding identity for `frustumIntegrand`. -/
theorem frustumIntegrand_def (a b c : ℝ) :
    frustumIntegrand a b c = fun r θ ↦
      Real.sqrt (1 + c ^ 2 * r ^ 2 / (1 - r ^ 2) *
        (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)) * r := by rfl

/-- Pointwise evaluation formula for `frustumIntegrand`. -/
@[simp]
theorem frustumIntegrand_apply (a b c r θ : ℝ) :
    frustumIntegrand a b c r θ =
      Real.sqrt (1 + c ^ 2 * r ^ 2 / (1 - r ^ 2) *
        (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)) * r := by rfl

/-- Continuity of `frustumIntegrand a b c` on `Icc β γ ×ˢ univ` whenever `-1 < β` and `γ < 1`. -/
theorem continuousOn_frustumIntegrand (a b c : ℝ) {β γ : ℝ} (hβ : -1 < β) (hγ : γ < 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ frustumIntegrand a b c p.1 p.2)
      (Set.Icc β γ ×ˢ Set.univ) := by
  have hr : ContinuousOn (fun p : ℝ × ℝ ↦ c ^ 2 * p.1 ^ 2 / (1 - p.1 ^ 2))
      (Set.Icc β γ ×ˢ Set.univ) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
    have hp1 : p.1 ∈ Set.Icc β γ := hp.1
    have hlt1 : p.1 < 1 := hp1.2.trans_lt hγ
    have hgt1 : -1 < p.1 := hβ.trans_le hp1.1
    nlinarith
  have htrig : Continuous (fun p : ℝ × ℝ ↦
      Real.cos p.2 ^ 2 / a ^ 2 + Real.sin p.2 ^ 2 / b ^ 2) := by
    fun_prop
  have hrad : ContinuousOn (fun p : ℝ × ℝ ↦
      1 + c ^ 2 * p.1 ^ 2 / (1 - p.1 ^ 2) *
        (Real.cos p.2 ^ 2 / a ^ 2 + Real.sin p.2 ^ 2 / b ^ 2))
      (Set.Icc β γ ×ˢ Set.univ) :=
    continuousOn_const.add (hr.mul htrig.continuousOn)
  simp_rw [frustumIntegrand_apply]
  have hmul : ContinuousOn ((fun p : ℝ × ℝ ↦
      Real.sqrt (1 + c ^ 2 * p.1 ^ 2 / (1 - p.1 ^ 2) *
        (Real.cos p.2 ^ 2 / a ^ 2 + Real.sin p.2 ^ 2 / b ^ 2))) * Prod.fst)
      (Set.Icc β γ ×ˢ Set.univ) :=
    (hrad.sqrt).mul continuousOn_fst
  rw [Pi.mul_def] at hmul
  exact hmul

/-! ### 3. Hypergeometric Boundary Operators and Partially Regularized `₄F₃` Series -/

/-- Radial boundary difference operator `Φ(γ) - Φ(β)` between frustum levels. -/
def frustumDiff (Φ : ℝ → ℝ) (β γ : ℝ) : ℝ := Φ γ - Φ β

/-- Definitional expansion of `frustumDiff`. -/
theorem frustumDiff_def (Φ : ℝ → ℝ) (β γ : ℝ) : frustumDiff Φ β γ = Φ γ - Φ β := by rfl

/-- Pointwise evaluation formula for `frustumDiff`. -/
@[simp]
theorem frustumDiff_apply (Φ : ℝ → ℝ) (β γ : ℝ) : frustumDiff Φ β γ = Φ γ - Φ β := by rfl

/-- Specialized Srivastava triple hypergeometric series $F^{(3)}(x, y, z)$ appearing in the
closed-form curved surface area of a hemiellipsoid frustum. -/
def frustumSrivastavaF3 (x y z : ℝ) : ℝ :=
  Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
    ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z

/-- Definitional expansion of `frustumSrivastavaF3`. -/
theorem frustumSrivastavaF3_def (x y z : ℝ) :
    frustumSrivastavaF3 x y z =
      Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z := by rfl

/-- Pointwise evaluation formula for `frustumSrivastavaF3`. -/
@[simp]
theorem frustumSrivastavaF3_apply (x y z : ℝ) :
    frustumSrivastavaF3 x y z =
      Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z := by rfl

/-- Closed-form boundary evaluation term `Φ(r)` comprising the Appell $F_2$ and Srivastava
$F^{(3)}$ contributions at normalized radial parameter `r`. -/
def frustumAreaTerm (a b c r : ℝ) : ℝ :=
  b ^ 2 * r ^ 2 * Real.pi *
      Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
        (1 - b ^ 2 / a ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2) +
    b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) *
      frustumSrivastavaF3 (1 - b ^ 2 / a ^ 2) (r ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2)

/-- Unapplied definitional identity for `frustumAreaTerm`. -/
theorem frustumAreaTerm_def (a b c : ℝ) :
    frustumAreaTerm a b c = fun r ↦
      b ^ 2 * r ^ 2 * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
            (1 - b ^ 2 / a ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2) +
        b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) *
          frustumSrivastavaF3 (1 - b ^ 2 / a ^ 2) (r ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2) := by rfl

/-- Pointwise evaluation formula for `frustumAreaTerm`. -/
@[simp]
theorem frustumAreaTerm_apply (a b c r : ℝ) :
    frustumAreaTerm a b c r =
      b ^ 2 * r ^ 2 * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
            (1 - b ^ 2 / a ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2) +
        b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) *
          frustumSrivastavaF3 (1 - b ^ 2 / a ^ 2) (r ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2) := by rfl

/-- General `r`-th term `(A)_r (B)_r (C)_r (D)_r z^r / ((E)_r (G)_r Γ(-p + r) r!)` of the
partially regularized `${}_4F_3` series with negative-integer lower parameter `-p`. -/
def poleRegularized4F3Term (A B C D E G : ℂ) (p : ℕ) (z : ℂ) (r : ℕ) : ℂ :=
  ((ascPochhammer ℂ r).eval A * (ascPochhammer ℂ r).eval B *
      (ascPochhammer ℂ r).eval C * (ascPochhammer ℂ r).eval D * z ^ r) /
    ((ascPochhammer ℂ r).eval E * (ascPochhammer ℂ r).eval G *
      Complex.Gamma (-(p : ℂ) + (r : ℂ)) * (r ! : ℂ))

/-- Definitional expansion of `poleRegularized4F3Term`. -/
theorem poleRegularized4F3Term_def (A B C D E G : ℂ) (p : ℕ) (z : ℂ) (r : ℕ) :
    poleRegularized4F3Term A B C D E G p z r =
      ((ascPochhammer ℂ r).eval A * (ascPochhammer ℂ r).eval B *
          (ascPochhammer ℂ r).eval C * (ascPochhammer ℂ r).eval D * z ^ r) /
        ((ascPochhammer ℂ r).eval E * (ascPochhammer ℂ r).eval G *
          Complex.Gamma (-(p : ℂ) + (r : ℂ)) * (r ! : ℂ)) := by rfl

/-- Partially regularized `${}_4F_3` series
`∑' r : ℕ, (A)_r (B)_r (C)_r (D)_r z^r / ((E)_r (G)_r Γ(-p + r) r!)` representing the formal
quotient `Γ(-p)⁻¹ {}_4F_3(A, B, C, D; E, G, -p; z)`. -/
def poleRegularized4F3 (A B C D E G : ℂ) (p : ℕ) (z : ℂ) : ℂ :=
  ∑' r : ℕ, poleRegularized4F3Term A B C D E G p z r

/-- Definitional expansion of `poleRegularized4F3`. -/
theorem poleRegularized4F3_def (A B C D E G : ℂ) (p : ℕ) (z : ℂ) :
    poleRegularized4F3 A B C D E G p z =
      ∑' r : ℕ, poleRegularized4F3Term A B C D E G p z r := by rfl

end Papers.arxiv_2210_07964

end
