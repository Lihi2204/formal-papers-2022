module

public import PaperLib.Dynamics.QuadraticStochastic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Two-Locus Gamete Evolution Operator, QSO Form, and Continuum Non-Hyperbolic Equilibria

This module formalizes the foundational definitions, quadratic stochastic operator (QSO)
representation, continuum fixed-point manifold, and non-hyperbolicity analysis of A. M. Diyorov
and U. A. Rozikov, *"Evolutionary behavior in a two-locus system"* (`arXiv:2210.00247v1`),
covering the Abstract, Section 1 (Equations `(1.1)`–`(1.2)` and Remark 1), and the opening
fixed-point analysis of Section 2 (Remark 2 and the characterization of $\mathrm{Fix}(W)$).

For two diallelic loci $A$ ($A_1, A_2$) and $B$ ($B_1, B_2$), population states are probability
distributions $t = (x, y, u, v)$ on the four gametes $(A_1 B_1, A_1 B_2, A_2 B_1, A_2 B_2)$,
modeled on the standard 3-simplex `Convexity.StdSimplex ℝ (Fin 4)`. With parameters
$a, b \in [0, 1]$ and linkage disequilibrium $D(x, y, u, v) = y u - x v$, the next-generation
operator $W$ updates gamete frequencies by
$$
  x' = x + a(y u - x v), \quad
  y' = y - a(y u - x v), \quad
  u' = u - b(y u - x v), \quad
  v' = v + b(y u - x v).
$$

## Main declarations

- `Papers.arxiv_2210_00247.mkSimplexFour`, `Papers.arxiv_2210_00247.sum_weights_fin_four`:
  4-coordinate constructor and total-mass identity on `Convexity.StdSimplex ℝ (Fin 4)`.
- `Papers.arxiv_2210_00247.linkageDisequilibrium`, `Papers.arxiv_2210_00247.twoLocusVec`,
  `Papers.arxiv_2210_00247.twoLocusOp`, `Papers.arxiv_2210_00247.weights_iterate_twoLocusOp`:
  linkage disequilibrium $y u - x v$, the ambient evolution map on `Fin 4 → ℝ`, its induced
  simplex operator $W : S^3 \to S^3$ for $a, b \in [0, 1]$, and trajectory iteration.
- `Papers.arxiv_2210_00247.twoLocusQSOForm`,
  `Papers.arxiv_2210_00247.twoLocusVec_eq_twoLocusQSOForm`,
  `Papers.arxiv_2210_00247.twoLocusCubic`,
  `Papers.arxiv_2210_00247.isSymmetricCubic_twoLocusCubic`,
  `Papers.arxiv_2210_00247.isCubicStochastic_twoLocusCubic`,
  `Papers.arxiv_2210_00247.quadraticSimplexOp_twoLocusCubic`,
  `Papers.arxiv_2210_00247.isQuadraticStochasticOp_twoLocusOp`,
  `Papers.arxiv_2210_00247.not_isVolterraCubic_twoLocusCubic`:
  homogeneous quadratic form `(1.2)` (Remark 1) and explicit symmetric non-Volterra cubic
  stochastic heredity tensor realizing $W$.
- `Papers.arxiv_2210_00247.twoLocusOp_zero_zero`,
  `Papers.arxiv_2210_00247.mem_fixedPoints_twoLocusOp_iff`,
  `Papers.arxiv_2210_00247.fixedPoints_twoLocusOp_eq`,
  `Papers.arxiv_2210_00247.segreEquivFixedPoints`,
  `Papers.arxiv_2210_00247.mk_fixedPoints_twoLocusOp`:
  triviality at $a = b = 0$ (Remark 2), linkage-equilibrium characterization
  $\mathrm{Fix}(W) = \{t \in S^3 : y u - x v = 0\}$ when $a + b \ne 0$, Segre parameterization
  $[0, 1] \times [0, 1] \simeq \mathrm{Fix}(W)$, and `#Fix(W) = Cardinal.continuum`.
- `Papers.arxiv_2210_00247.simplexTangentSubspace`,
  `Papers.arxiv_2210_00247.hasFDerivAt_twoLocusVec`,
  `Papers.arxiv_2210_00247.fderiv_twoLocusVec_apply`,
  `Papers.arxiv_2210_00247.fderiv_twoLocusVec_mem_simplexTangentSubspace`,
  `Papers.arxiv_2210_00247.exists_tangent_fixed_fderiv_twoLocusVec`,
  `Papers.arxiv_2210_00247.nonhyperbolic_of_mem_fixedPoints_twoLocusOp`,
  `Papers.arxiv_2210_00247.two_le_finrank_ker_fderiv_twoLocusVec_inf_tangent`:
  Fréchet derivative of $W$, tangent-space invariance on $T S^3 = \{h : \sum_i h_i = 0\}$, and
  non-hyperbolicity of every fixed point via a 2-dimensional unit-eigenvalue tangent subspace.

## Source correspondence

- Eq. `(1.1)` (`main.tex`, lines 188–206):
  `Papers.arxiv_2210_00247.linkageDisequilibrium`, `Papers.arxiv_2210_00247.twoLocusVec`,
  `Papers.arxiv_2210_00247.twoLocusVec_one_eq`, `Papers.arxiv_2210_00247.twoLocusVec_nonneg`,
  `Papers.arxiv_2210_00247.twoLocusOp`, `Papers.arxiv_2210_00247.weights_iterate_twoLocusOp`
- Remark 1 & Eq. `(1.2)` (`main.tex`, lines 214–229):
  `Papers.arxiv_2210_00247.twoLocusQSOForm`,
  `Papers.arxiv_2210_00247.twoLocusVec_eq_twoLocusQSOForm`,
  `Papers.arxiv_2210_00247.weights_twoLocusOp_eq_twoLocusQSOForm`,
  `Papers.arxiv_2210_00247.twoLocusCubic`,
  `Papers.arxiv_2210_00247.isCubicStochastic_twoLocusCubic`,
  `Papers.arxiv_2210_00247.quadraticSimplexOp_twoLocusCubic`,
  `Papers.arxiv_2210_00247.isQuadraticStochasticOp_twoLocusOp`,
  `Papers.arxiv_2210_00247.not_isVolterraCubic_twoLocusCubic`
- Remark 2 & Fixed-point locus (`main.tex`, lines 172, 232–240):
  `Papers.arxiv_2210_00247.twoLocusOp_zero_zero`,
  `Papers.arxiv_2210_00247.mem_fixedPoints_twoLocusOp_iff`,
  `Papers.arxiv_2210_00247.fixedPoints_twoLocusOp_eq`,
  `Papers.arxiv_2210_00247.segreEquivFixedPoints`,
  `Papers.arxiv_2210_00247.mk_fixedPoints_twoLocusOp`,
  `Papers.arxiv_2210_00247.exists_tangent_fixed_fderiv_twoLocusVec`,
  `Papers.arxiv_2210_00247.nonhyperbolic_of_mem_fixedPoints_twoLocusOp`,
  `Papers.arxiv_2210_00247.two_le_finrank_ker_fderiv_twoLocusVec_inf_tangent`
-/

@[expose] public section

namespace Papers.arxiv_2210_00247

open Convexity Function Set

/-! ### Four-Gamete Standard Simplex Constructors and Coordinate Identities -/

/-- The four gamete frequencies `(x, y, u, v)` of any state `t : StdSimplex ℝ (Fin 4)` sum to
`1`. -/
theorem sum_weights_fin_four (t : StdSimplex ℝ (Fin 4)) :
    t.weights 0 + t.weights 1 + t.weights 2 + t.weights 3 = 1 := by
  have h := t.total_of_fintype
  rwa [Fin.sum_univ_four] at h

/-- Explicit constructor for a four-gamete state `(x, y, u, v)` in the 3-dimensional standard
simplex `StdSimplex ℝ (Fin 4)`. -/
noncomputable def mkSimplexFour (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hsum : x + y + u + v = 1) : StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm ![x, y, u, v]
  nonneg i := by
    fin_cases i <;> simpa
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa [Fin.sum_univ_four, add_assoc] using hsum

/-- First gamete coordinate of `mkSimplexFour`. -/
@[simp, grind =]
theorem weights_mkSimplexFour_zero (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hsum : x + y + u + v = 1) :
    (mkSimplexFour x y u v hx hy hu hv hsum).weights 0 = x := by
  simp [mkSimplexFour]

/-- Second gamete coordinate of `mkSimplexFour`. -/
@[simp, grind =]
theorem weights_mkSimplexFour_one (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hsum : x + y + u + v = 1) :
    (mkSimplexFour x y u v hx hy hu hv hsum).weights 1 = y := by
  simp [mkSimplexFour]

/-- Third gamete coordinate of `mkSimplexFour`. -/
@[simp, grind =]
theorem weights_mkSimplexFour_two (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hsum : x + y + u + v = 1) :
    (mkSimplexFour x y u v hx hy hu hv hsum).weights 2 = u := by
  simp [mkSimplexFour]

/-- Fourth gamete coordinate of `mkSimplexFour`. -/
@[simp, grind =]
theorem weights_mkSimplexFour_three (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hsum : x + y + u + v = 1) :
    (mkSimplexFour x y u v hx hy hu hv hsum).weights 3 = v := by
  simp [mkSimplexFour]

/-- Reconstructing a point `t : StdSimplex ℝ (Fin 4)` from its four coordinates recovers `t`. -/
@[simp]
theorem mkSimplexFour_weights (t : StdSimplex ℝ (Fin 4)) :
    mkSimplexFour (t.weights 0) (t.weights 1) (t.weights 2) (t.weights 3)
      (t.weights_nonneg 0) (t.weights_nonneg 1) (t.weights_nonneg 2) (t.weights_nonneg 3)
      (sum_weights_fin_four t) = t := by
  ext i
  fin_cases i <;> dsimp <;> simp

/-! ### Linkage Disequilibrium and the Two-Locus Evolution Operator -/

/-- Two-locus linkage disequilibrium `D(x, y, u, v) = y u - x v` for a 4-vector `x : Fin 4 → ℝ`
with coordinates `(x 0, x 1, x 2, x 3) = (x, y, u, v)`. -/
def linkageDisequilibrium (x : Fin 4 → ℝ) : ℝ :=
  x 1 * x 2 - x 0 * x 3

/-- Definitional unfolding of `linkageDisequilibrium`. -/
theorem linkageDisequilibrium_def (x : Fin 4 → ℝ) :
    linkageDisequilibrium x = x 1 * x 2 - x 0 * x 3 := rfl

/-- The ambient two-parametric evolution map on `Fin 4 → ℝ` defined by
`(x + a(yu - xv), y - a(yu - xv), u - b(yu - xv), v + b(yu - xv))`. -/
def twoLocusVec (a b : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 + a * linkageDisequilibrium x,
    x 1 - a * linkageDisequilibrium x,
    x 2 - b * linkageDisequilibrium x,
    x 3 + b * linkageDisequilibrium x]

/-- Definitional unfolding of `twoLocusVec`. -/
theorem twoLocusVec_def (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusVec a b x =
      ![x 0 + a * linkageDisequilibrium x,
        x 1 - a * linkageDisequilibrium x,
        x 2 - b * linkageDisequilibrium x,
        x 3 + b * linkageDisequilibrium x] := rfl

/-- First coordinate of `twoLocusVec`. -/
@[simp, grind =]
theorem twoLocusVec_zero (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusVec a b x 0 = x 0 + a * linkageDisequilibrium x := rfl

/-- Second coordinate of `twoLocusVec`. -/
@[simp, grind =]
theorem twoLocusVec_one (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusVec a b x 1 = x 1 - a * linkageDisequilibrium x := rfl

/-- Third coordinate of `twoLocusVec`. -/
@[simp, grind =]
theorem twoLocusVec_two (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusVec a b x 2 = x 2 - b * linkageDisequilibrium x := rfl

/-- Fourth coordinate of `twoLocusVec`. -/
@[simp, grind =]
theorem twoLocusVec_three (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusVec a b x 3 = x 3 + b * linkageDisequilibrium x := rfl

/-- Vector decomposition `twoLocusVec a b x = x + linkageDisequilibrium x • ![a, -a, -b, b]`. -/
theorem twoLocusVec_eq_add_smul (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusVec a b x = x + linkageDisequilibrium x • ![a, -a, -b, b] := by
  ext i
  fin_cases i <;> dsimp <;> simp <;> ring

/-- `twoLocusVec a b` preserves the sum of all four coordinates on `Fin 4 → ℝ`. -/
@[simp, grind =]
theorem sum_twoLocusVec (a b : ℝ) (x : Fin 4 → ℝ) :
    ∑ i, twoLocusVec a b x i = ∑ i, x i := by
  simp only [Fin.sum_univ_four, twoLocusVec_zero, twoLocusVec_one, twoLocusVec_two,
    twoLocusVec_three]
  ring

/-- `twoLocusVec a b` preserves the locus-$A_1$ allele frequency `x + y`. -/
@[grind =]
theorem twoLocusVec_zero_add_one (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusVec a b x 0 + twoLocusVec a b x 1 = x 0 + x 1 := by
  simp only [twoLocusVec_zero, twoLocusVec_one]
  ring

/-- `twoLocusVec a b` preserves the locus-$A_2$ allele frequency `u + v`. -/
@[grind =]
theorem twoLocusVec_two_add_three (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusVec a b x 2 + twoLocusVec a b x 3 = x 2 + x 3 := by
  simp only [twoLocusVec_two, twoLocusVec_three]
  ring

/-- Manifestly nonnegative rewriting `y' = y (1 - a u) + a x v` of the second coordinate of
`twoLocusVec`. -/
theorem twoLocusVec_one_eq (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusVec a b x 1 = x 1 * (1 - a * x 2) + a * x 0 * x 3 := by
  simp only [twoLocusVec_one, linkageDisequilibrium_def]
  ring

/-- When `a, b ∈ [0, 1]` and `x : Fin 4 → ℝ` has nonnegative coordinates summing to `1`, every
coordinate of `twoLocusVec a b x` is nonnegative. -/
theorem twoLocusVec_nonneg {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) (i : Fin 4) :
    0 ≤ twoLocusVec a b x i := by
  have hsum4 : x 0 + x 1 + x 2 + x 3 = 1 := by
    rwa [Fin.sum_univ_four] at hsum
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  have hx2 : 0 ≤ x 2 := hx 2
  have hx3 : 0 ≤ x 3 := hx 3
  have hle0 : x 0 ≤ 1 := by linarith
  have hle1 : x 1 ≤ 1 := by linarith
  have hle2 : x 2 ≤ 1 := by linarith
  have hle3 : x 3 ≤ 1 := by linarith
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl]
    have hrew : twoLocusVec a b x 0 = x 0 * (1 - a * x 3) + a * (x 1 * x 2) := by
      simp only [twoLocusVec_zero, linkageDisequilibrium_def]; ring
    have hax3 : a * x 3 ≤ 1 := by nlinarith [ha.1, ha.2]
    rw [hrew]
    exact add_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hax3))
      (mul_nonneg ha.1 (mul_nonneg hx1 hx2))
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, twoLocusVec_one_eq]
    have hax2 : a * x 2 ≤ 1 := by nlinarith [ha.1, ha.2]
    exact add_nonneg (mul_nonneg hx1 (sub_nonneg.mpr hax2))
      (mul_nonneg (mul_nonneg ha.1 hx0) hx3)
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl]
    have hrew : twoLocusVec a b x 2 = x 2 * (1 - b * x 1) + b * (x 0 * x 3) := by
      simp only [twoLocusVec_two, linkageDisequilibrium_def]; ring
    have hbx1 : b * x 1 ≤ 1 := by nlinarith [hb.1, hb.2]
    rw [hrew]
    exact add_nonneg (mul_nonneg hx2 (sub_nonneg.mpr hbx1))
      (mul_nonneg hb.1 (mul_nonneg hx0 hx3))
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl]
    have hrew : twoLocusVec a b x 3 = x 3 * (1 - b * x 0) + b * (x 1 * x 2) := by
      simp only [twoLocusVec_three, linkageDisequilibrium_def]; ring
    have hbx0 : b * x 0 ≤ 1 := by nlinarith [hb.1, hb.2]
    rw [hrew]
    exact add_nonneg (mul_nonneg hx3 (sub_nonneg.mpr hbx0))
      (mul_nonneg hb.1 (mul_nonneg hx1 hx2))

/-- The two-locus gamete evolution operator `W : StdSimplex ℝ (Fin 4) → StdSimplex ℝ (Fin 4)`
for selection/recombination parameters `a, b ∈ [0, 1]`. -/
noncomputable def twoLocusOp {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (t : StdSimplex ℝ (Fin 4)) : StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm (twoLocusVec a b t.weights)
  nonneg i := by
    simpa using twoLocusVec_nonneg ha hb t.weights_nonneg t.total_of_fintype i
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [sum_twoLocusVec]

/-- Coordinatewise evaluation of `twoLocusOp` via `twoLocusVec`. -/
@[simp, grind =]
theorem weights_twoLocusOp_apply {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (t : StdSimplex ℝ (Fin 4)) (i : Fin 4) :
    (twoLocusOp ha hb t).weights i = twoLocusVec a b t.weights i := by
  simp [twoLocusOp]

/-- Function coercion of the weights of `twoLocusOp ha hb t`. -/
@[simp]
theorem coe_weights_twoLocusOp {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (t : StdSimplex ℝ (Fin 4)) :
    ⇑(twoLocusOp ha hb t).weights = twoLocusVec a b t.weights := by
  ext i
  exact weights_twoLocusOp_apply ha hb t i

/-- Weight coordinates of the $n$-step simplex trajectory `(twoLocusOp ha hb)^[n] t₀` coincide
with the $n$-fold iterate `(twoLocusVec a b)^[n] t₀.weights` on `Fin 4 → ℝ`. -/
theorem weights_iterate_twoLocusOp {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (n : ℕ) (t₀ : StdSimplex ℝ (Fin 4)) :
    ⇑((twoLocusOp ha hb)^[n] t₀).weights = (twoLocusVec a b)^[n] t₀.weights := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_weights_twoLocusOp, ih]

/-! ### Homogeneous Quadratic Form and QSO Representation -/

/-- Homogeneous degree-two polynomial form of the two-locus operator obtained from `twoLocusVec`
by multiplying the linear terms by `x + y + u + v`. -/
def twoLocusQSOForm (a b : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 ^ 2 + x 0 * x 1 + x 0 * x 2 + (1 - a) * x 0 * x 3 + a * x 1 * x 2,
    x 0 * x 1 + x 1 ^ 2 + (1 - a) * x 1 * x 2 + a * x 0 * x 3 + x 1 * x 3,
    x 0 * x 2 + (1 - b) * x 1 * x 2 + x 2 ^ 2 + b * x 0 * x 3 + x 2 * x 3,
    (1 - b) * x 0 * x 3 + x 1 * x 3 + b * x 1 * x 2 + x 2 * x 3 + x 3 ^ 2]

/-- Definitional unfolding of `twoLocusQSOForm`. -/
theorem twoLocusQSOForm_def (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusQSOForm a b x =
      ![x 0 ^ 2 + x 0 * x 1 + x 0 * x 2 + (1 - a) * x 0 * x 3 + a * x 1 * x 2,
        x 0 * x 1 + x 1 ^ 2 + (1 - a) * x 1 * x 2 + a * x 0 * x 3 + x 1 * x 3,
        x 0 * x 2 + (1 - b) * x 1 * x 2 + x 2 ^ 2 + b * x 0 * x 3 + x 2 * x 3,
        (1 - b) * x 0 * x 3 + x 1 * x 3 + b * x 1 * x 2 + x 2 * x 3 + x 3 ^ 2] := rfl

/-- First coordinate of `twoLocusQSOForm`. -/
@[simp, grind =]
theorem twoLocusQSOForm_zero (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusQSOForm a b x 0 =
      x 0 ^ 2 + x 0 * x 1 + x 0 * x 2 + (1 - a) * x 0 * x 3 + a * x 1 * x 2 := rfl

/-- Second coordinate of `twoLocusQSOForm`. -/
@[simp, grind =]
theorem twoLocusQSOForm_one (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusQSOForm a b x 1 =
      x 0 * x 1 + x 1 ^ 2 + (1 - a) * x 1 * x 2 + a * x 0 * x 3 + x 1 * x 3 := rfl

/-- Third coordinate of `twoLocusQSOForm`. -/
@[simp, grind =]
theorem twoLocusQSOForm_two (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusQSOForm a b x 2 =
      x 0 * x 2 + (1 - b) * x 1 * x 2 + x 2 ^ 2 + b * x 0 * x 3 + x 2 * x 3 := rfl

/-- Fourth coordinate of `twoLocusQSOForm`. -/
@[simp, grind =]
theorem twoLocusQSOForm_three (a b : ℝ) (x : Fin 4 → ℝ) :
    twoLocusQSOForm a b x 3 =
      (1 - b) * x 0 * x 3 + x 1 * x 3 + b * x 1 * x 2 + x 2 * x 3 + x 3 ^ 2 := rfl

/-- On the affine hyperplane `∑ i, x i = 1`, `twoLocusVec a b x` agrees with the homogeneous
quadratic map `twoLocusQSOForm a b x`. -/
theorem twoLocusVec_eq_twoLocusQSOForm (a b : ℝ) {x : Fin 4 → ℝ} (hsum : ∑ i, x i = 1) :
    twoLocusVec a b x = twoLocusQSOForm a b x := by
  have hsum4 : x 0 + x 1 + x 2 + x 3 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using hsum
  ext i
  fin_cases i <;> dsimp
  · calc
      twoLocusVec a b x 0 = x 0 * 1 + a * (x 1 * x 2 - x 0 * x 3) := by
        simp [linkageDisequilibrium_def]
      _ = x 0 * (x 0 + x 1 + x 2 + x 3) + a * (x 1 * x 2 - x 0 * x 3) := by rw [hsum4]
      _ = twoLocusQSOForm a b x 0 := by simp; ring
  · calc
      twoLocusVec a b x 1 = x 1 * 1 - a * (x 1 * x 2 - x 0 * x 3) := by
        simp [linkageDisequilibrium_def]
      _ = x 1 * (x 0 + x 1 + x 2 + x 3) - a * (x 1 * x 2 - x 0 * x 3) := by rw [hsum4]
      _ = twoLocusQSOForm a b x 1 := by simp; ring
  · calc
      twoLocusVec a b x 2 = x 2 * 1 - b * (x 1 * x 2 - x 0 * x 3) := by
        simp [linkageDisequilibrium_def]
      _ = x 2 * (x 0 + x 1 + x 2 + x 3) - b * (x 1 * x 2 - x 0 * x 3) := by rw [hsum4]
      _ = twoLocusQSOForm a b x 2 := by simp; ring
  · calc
      twoLocusVec a b x 3 = x 3 * 1 + b * (x 1 * x 2 - x 0 * x 3) := by
        simp [linkageDisequilibrium_def]
      _ = x 3 * (x 0 + x 1 + x 2 + x 3) + b * (x 1 * x 2 - x 0 * x 3) := by rw [hsum4]
      _ = twoLocusQSOForm a b x 3 := by simp; ring

/-- On `StdSimplex ℝ (Fin 4)`, `twoLocusOp` evaluates to `twoLocusQSOForm`. -/
theorem weights_twoLocusOp_eq_twoLocusQSOForm {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (t : StdSimplex ℝ (Fin 4)) :
    ⇑(twoLocusOp ha hb t).weights = twoLocusQSOForm a b t.weights := by
  rw [coe_weights_twoLocusOp, twoLocusVec_eq_twoLocusQSOForm a b t.total_of_fintype]

/-- Symmetric parent-pair coupling sign on `Fin 4`: `+1` on complementary heterozygotes
`{1, 2}`, `-1` on `{0, 3}`, and `0` on all other gamete pairs. -/
def heterozygoteSign (i j : Fin 4) : ℝ :=
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -1
  else 0

/-- Explicit symmetric cubic heredity tensor `P = (P_{ij,k})_{i,j,k ∈ Fin 4}` generating the
two-locus quadratic stochastic operator. -/
noncomputable def twoLocusCubic (a b : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun i j k ↦
    ((if i = k then (1 : ℝ) else 0) + (if j = k then 1 else 0) +
      heterozygoteSign i j * (![a, -a, -b, b] k)) / 2

/-- Definitional unfolding of `twoLocusCubic`. -/
theorem twoLocusCubic_def (a b : ℝ) :
    twoLocusCubic a b =
      fun i j k ↦
        ((if i = k then (1 : ℝ) else 0) + (if j = k then 1 else 0) +
          heterozygoteSign i j * (![a, -a, -b, b] k)) / 2 := rfl

/-- `twoLocusCubic a b` is symmetric in its parent indices `(i, j)`. -/
theorem isSymmetricCubic_twoLocusCubic (a b : ℝ) :
    Dynamics.IsSymmetricCubic (twoLocusCubic a b) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> simp [twoLocusCubic, heterozygoteSign, add_comm]

/-- For `a, b ∈ [0, 1]`, `twoLocusCubic a b` is a cubic stochastic heredity tensor on `Fin 4`. -/
theorem isCubicStochastic_twoLocusCubic {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    Dynamics.IsCubicStochastic (twoLocusCubic a b) := by
  refine ⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      dsimp [twoLocusCubic, heterozygoteSign] <;>
      linarith [ha.1, ha.2, hb.1, hb.2]
  · fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_four, twoLocusCubic, heterozygoteSign, Fin.isValue] <;>
      norm_num <;> ring

/-- The homogeneous quadratic map induced by `twoLocusCubic a b` coincides identically with
`twoLocusQSOForm a b` on all of `Fin 4 → ℝ`. -/
@[simp, grind =]
theorem quadraticMap_twoLocusCubic (a b : ℝ) (x : Fin 4 → ℝ) :
    Dynamics.quadraticMap (twoLocusCubic a b) x = twoLocusQSOForm a b x := by
  ext k
  fin_cases k <;>
    · rw [Dynamics.quadraticMap_apply]
      norm_num [Fin.sum_univ_four, twoLocusCubic, heterozygoteSign, twoLocusQSOForm]
      ring

/-- The simplex operator induced by `twoLocusCubic a b` equals `twoLocusOp ha hb`. -/
theorem quadraticSimplexOp_twoLocusCubic {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    (isCubicStochastic_twoLocusCubic ha hb).quadraticSimplexOp = twoLocusOp ha hb := by
  ext t k
  rw [Dynamics.weights_quadraticSimplexOp_apply, quadraticMap_twoLocusCubic,
    ← weights_twoLocusOp_eq_twoLocusQSOForm ha hb t]

/-- `twoLocusOp ha hb` is a genuine quadratic stochastic operator on `StdSimplex ℝ (Fin 4)`. -/
theorem isQuadraticStochasticOp_twoLocusOp {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    Dynamics.IsQuadraticStochasticOp (twoLocusOp ha hb) :=
  ⟨twoLocusCubic a b, isCubicStochastic_twoLocusCubic ha hb,
    (quadraticSimplexOp_twoLocusCubic ha hb).symm⟩

/-- `twoLocusOp ha hb` is continuous on `StdSimplex ℝ (Fin 4)`. -/
@[fun_prop]
theorem continuous_twoLocusOp {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    Continuous (twoLocusOp ha hb) :=
  (isQuadraticStochasticOp_twoLocusOp ha hb).continuous

/-- Locus-$A$ allele projection `![0, 0, 1, 1] : Fin 4 → Fin 2` is preserved by `twoLocusOp` as an
instance of Mendelian state-lumping conservation. -/
theorem map_locusAProj_twoLocusOp {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (t : StdSimplex ℝ (Fin 4)) :
    (twoLocusOp ha hb t).map (![0, 0, 1, 1] : Fin 4 → Fin 2) =
      t.map (![0, 0, 1, 1] : Fin 4 → Fin 2) := by
  rw [← quadraticSimplexOp_twoLocusCubic ha hb]
  refine (isCubicStochastic_twoLocusCubic ha hb).map_quadraticSimplexOp_eq
    (![0, 0, 1, 1] : Fin 4 → Fin 2) (fun i j c ↦ ?_) t
  rw [Finset.sum_filter, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> fin_cases c <;>
    norm_num [twoLocusCubic, heterozygoteSign]

/-- Whenever `a + b ≠ 0`, `twoLocusCubic a b` is not a Volterra cubic tensor (recombination
between gametes `1` and `2` produces recombinant gametes `0` or `3` with nonzero weight). -/
theorem not_isVolterraCubic_twoLocusCubic {a b : ℝ} (hab : a + b ≠ 0) :
    ¬ Dynamics.IsVolterraCubic (twoLocusCubic a b) := by
  intro hV
  have h120 : twoLocusCubic a b 1 2 0 = 0 := hV.eq_zero (by decide) (by decide)
  have h123 : twoLocusCubic a b 1 2 3 = 0 := hV.eq_zero (by decide) (by decide)
  dsimp [twoLocusCubic, heterozygoteSign] at h120 h123
  exact hab (by linarith)

/-! ### Trivial Parameter Case and Continuum Linkage-Equilibrium Fixed-Point Manifold -/

/-- At `a = 0` and `b = 0`, `twoLocusVec 0 0` is the identity on `Fin 4 → ℝ`. -/
@[simp, grind =]
theorem twoLocusVec_zero_zero (x : Fin 4 → ℝ) : twoLocusVec 0 0 x = x := by
  ext i
  fin_cases i <;> dsimp <;> simp

/-- At `a = 0` and `b = 0`, `twoLocusOp` is the identity operator on `StdSimplex ℝ (Fin 4)`. -/
@[simp]
theorem twoLocusOp_zero_zero :
    twoLocusOp (left_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) = id := by
  ext t i
  simp

/-- At `a = 0` and `b = 0`, every point of `StdSimplex ℝ (Fin 4)` is a fixed point. -/
theorem fixedPoints_twoLocusOp_zero_zero :
    fixedPoints (twoLocusOp (left_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)) =
      univ := by
  simp [twoLocusOp_zero_zero]

/-- For `a, b ∈ [0, 1]` with `a + b ≠ 0`, a simplex state `t = (x, y, u, v)` is a fixed point of
`twoLocusOp ha hb` if and only if it lies in linkage equilibrium `y u - x v = 0`. -/
theorem mem_fixedPoints_twoLocusOp_iff {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) (t : StdSimplex ℝ (Fin 4)) :
    t ∈ fixedPoints (twoLocusOp ha hb) ↔
      t.weights 1 * t.weights 2 - t.weights 0 * t.weights 3 = 0 := by
  constructor
  · intro ht
    have h0 : (twoLocusOp ha hb t).weights 0 = t.weights 0 := congrArg (fun s ↦ s.weights 0) ht
    have h3 : (twoLocusOp ha hb t).weights 3 = t.weights 3 := congrArg (fun s ↦ s.weights 3) ht
    rw [weights_twoLocusOp_apply, twoLocusVec_zero] at h0
    rw [weights_twoLocusOp_apply, twoLocusVec_three] at h3
    have habD : (a + b) * linkageDisequilibrium t.weights = 0 := by linarith
    rcases mul_eq_zero.mp habD with hzero | hD
    · exact (hab hzero).elim
    · simpa [linkageDisequilibrium_def] using hD
  · intro hD
    change twoLocusOp ha hb t = t
    have hLD : linkageDisequilibrium t.weights = 0 := by
      simpa [linkageDisequilibrium_def] using hD
    ext i
    rw [weights_twoLocusOp_apply]
    fin_cases i <;> dsimp <;> simp [hLD]

/-- Set equality describing `Fix(W)` as the linkage-equilibrium quadric
`{t ∈ S^3 : y u - x v = 0}` whenever `a + b ≠ 0`. -/
theorem fixedPoints_twoLocusOp_eq {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) :
    fixedPoints (twoLocusOp ha hb) =
      {t : StdSimplex ℝ (Fin 4) |
        t.weights 1 * t.weights 2 - t.weights 0 * t.weights 3 = 0} := by
  ext t
  exact mem_fixedPoints_twoLocusOp_iff ha hb hab t

/-- Segre product bijection between the unit square `[0, 1] × [0, 1]` of single-locus allele
frequencies `(p, q)` and the fixed-point set `Fix(W)` for `a + b ≠ 0`, sending `(p, q)` to
`(p q, p(1 - q), (1 - p)q, (1 - p)(1 - q))` with inverse `t ↦ (x + y, x + u)`. -/
noncomputable def segreEquivFixedPoints {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) :
    (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ≃ fixedPoints (twoLocusOp ha hb) where
  toFun pq :=
    ⟨mkSimplexFour ((pq.1 : ℝ) * pq.2) ((pq.1 : ℝ) * (1 - pq.2))
        ((1 - (pq.1 : ℝ)) * pq.2) ((1 - (pq.1 : ℝ)) * (1 - pq.2))
        (mul_nonneg pq.1.2.1 pq.2.2.1)
        (mul_nonneg pq.1.2.1 (sub_nonneg.mpr pq.2.2.2))
        (mul_nonneg (sub_nonneg.mpr pq.1.2.2) pq.2.2.1)
        (mul_nonneg (sub_nonneg.mpr pq.1.2.2) (sub_nonneg.mpr pq.2.2.2))
        (by ring),
      (mem_fixedPoints_twoLocusOp_iff ha hb hab _).mpr (by simp; ring)⟩
  invFun t :=
    (⟨t.1.weights 0 + t.1.weights 1,
        add_nonneg (t.1.weights_nonneg 0) (t.1.weights_nonneg 1),
        by linarith [sum_weights_fin_four t.1, t.1.weights_nonneg 2, t.1.weights_nonneg 3]⟩,
     ⟨t.1.weights 0 + t.1.weights 2,
        add_nonneg (t.1.weights_nonneg 0) (t.1.weights_nonneg 2),
        by linarith [sum_weights_fin_four t.1, t.1.weights_nonneg 1, t.1.weights_nonneg 3]⟩)
  left_inv pq := by
    ext <;> dsimp <;> simp <;> ring
  right_inv t := by
    have hD : t.1.weights 1 * t.1.weights 2 - t.1.weights 0 * t.1.weights 3 = 0 :=
      (mem_fixedPoints_twoLocusOp_iff ha hb hab t.1).mp t.2
    have hsum : t.1.weights 0 + t.1.weights 1 + t.1.weights 2 + t.1.weights 3 = 1 :=
      sum_weights_fin_four t.1
    apply Subtype.ext
    ext i
    fin_cases i <;> dsimp
    · rw [weights_mkSimplexFour_zero]
      calc
        (t.1.weights 0 + t.1.weights 1) * (t.1.weights 0 + t.1.weights 2)
          = t.1.weights 0 *
              (t.1.weights 0 + t.1.weights 1 + t.1.weights 2 + t.1.weights 3) +
              (t.1.weights 1 * t.1.weights 2 - t.1.weights 0 * t.1.weights 3) := by ring
        _ = t.1.weights 0 := by rw [hsum, hD]; ring
    · rw [weights_mkSimplexFour_one]
      calc
        (t.1.weights 0 + t.1.weights 1) * (1 - (t.1.weights 0 + t.1.weights 2))
          = (t.1.weights 0 + t.1.weights 1) *
              (t.1.weights 0 + t.1.weights 1 + t.1.weights 2 + t.1.weights 3 -
                (t.1.weights 0 + t.1.weights 2)) := by rw [hsum]
        _ = t.1.weights 1 *
              (t.1.weights 0 + t.1.weights 1 + t.1.weights 2 + t.1.weights 3) -
              (t.1.weights 1 * t.1.weights 2 - t.1.weights 0 * t.1.weights 3) := by ring
        _ = t.1.weights 1 := by rw [hsum, hD]; ring
    · rw [weights_mkSimplexFour_two]
      calc
        (1 - (t.1.weights 0 + t.1.weights 1)) * (t.1.weights 0 + t.1.weights 2)
          = (t.1.weights 0 + t.1.weights 1 + t.1.weights 2 + t.1.weights 3 -
              (t.1.weights 0 + t.1.weights 1)) * (t.1.weights 0 + t.1.weights 2) := by rw [hsum]
        _ = t.1.weights 2 *
              (t.1.weights 0 + t.1.weights 1 + t.1.weights 2 + t.1.weights 3) -
              (t.1.weights 1 * t.1.weights 2 - t.1.weights 0 * t.1.weights 3) := by ring
        _ = t.1.weights 2 := by rw [hsum, hD]; ring
    · rw [weights_mkSimplexFour_three]
      calc
        (1 - (t.1.weights 0 + t.1.weights 1)) * (1 - (t.1.weights 0 + t.1.weights 2))
          = (t.1.weights 0 + t.1.weights 1 + t.1.weights 2 + t.1.weights 3 -
              (t.1.weights 0 + t.1.weights 1)) *
            (t.1.weights 0 + t.1.weights 1 + t.1.weights 2 + t.1.weights 3 -
              (t.1.weights 0 + t.1.weights 2)) := by rw [hsum]
        _ = t.1.weights 3 *
              (t.1.weights 0 + t.1.weights 1 + t.1.weights 2 + t.1.weights 3) +
              (t.1.weights 1 * t.1.weights 2 - t.1.weights 0 * t.1.weights 3) := by ring
        _ = t.1.weights 3 := by rw [hsum, hD]; ring

/-- For `a, b ∈ [0, 1]` with `a + b ≠ 0`, the fixed-point set `Fix(W)` has continuum cardinality
`Cardinal.continuum`. -/
theorem mk_fixedPoints_twoLocusOp {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b ≠ 0) :
    Cardinal.mk (fixedPoints (twoLocusOp ha hb)) = Cardinal.continuum := by
  rw [Cardinal.mk_congr (segreEquivFixedPoints ha hb hab).symm, Cardinal.mk_prod,
    Cardinal.lift_id, Cardinal.mk_Icc_real zero_lt_one,
    Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]

/-! ### Simplex Tangent Space, Fréchet Derivative, and Non-Hyperbolicity of Fixed Points -/

/-- The 3-dimensional tangent hyperplane `T S^3 = {h : Fin 4 → ℝ | ∑ i, h i = 0}` to the
standard 3-simplex in `ℝ^4`. -/
def simplexTangentSubspace : Submodule ℝ (Fin 4 → ℝ) :=
  LinearMap.ker (∑ i : Fin 4, LinearMap.proj i)

/-- Membership in `simplexTangentSubspace` holds if and only if the four coordinates sum to `0`. -/
@[simp, grind =]
theorem mem_simplexTangentSubspace_iff {h : Fin 4 → ℝ} :
    h ∈ simplexTangentSubspace ↔ ∑ i, h i = 0 := by
  simp [simplexTangentSubspace]

/-- Linearized linkage-disequilibrium functional at `x : Fin 4 → ℝ`, sending a perturbation
`h : Fin 4 → ℝ` to `h 1 * x 2 + x 1 * h 2 - (h 0 * x 3 + x 0 * h 3)`. -/
def dLinkageCLM (x : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  x 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 +
    x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2 -
    (x 3 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
      x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3)

/-- Explicit evaluation of `dLinkageCLM x` on a vector `h : Fin 4 → ℝ`. -/
@[simp, grind =]
theorem dLinkageCLM_apply (x h : Fin 4 → ℝ) :
    dLinkageCLM x h = h 1 * x 2 + x 1 * h 2 - (h 0 * x 3 + x 0 * h 3) := by
  simp only [dLinkageCLM, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- `linkageDisequilibrium` has Fréchet derivative `dLinkageCLM x` at every `x : Fin 4 → ℝ`. -/
theorem hasFDerivAt_linkageDisequilibrium (x : Fin 4 → ℝ) :
    HasFDerivAt linkageDisequilibrium (dLinkageCLM x) x := by
  have hp0 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 0) (ContinuousLinearMap.proj 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 1) (ContinuousLinearMap.proj 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 2) (ContinuousLinearMap.proj 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).hasFDerivAt
  have hp3 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 3) (ContinuousLinearMap.proj 3) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).hasFDerivAt
  have hraw := (hp1.mul hp2).sub (hp0.mul hp3)
  have hclm :
      x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2 +
          x 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 -
          (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3 +
            x 3 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) =
        dLinkageCLM x := by
    ext h
    rw [dLinkageCLM_apply]
    simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  rwa [hclm] at hraw

/-- Explicit continuous linear map `I + dLinkageCLM x ⊗ (a, -a, -b, b)` representing the Fréchet
derivative of `twoLocusVec a b` at `x : Fin 4 → ℝ`. -/
def twoLocusFDerivCLM (a b : ℝ) (x : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.id ℝ (Fin 4 → ℝ) + (dLinkageCLM x).smulRight ![a, -a, -b, b]

/-- Action of `twoLocusFDerivCLM a b x` on a perturbation vector `h : Fin 4 → ℝ`. -/
@[simp, grind =]
theorem twoLocusFDerivCLM_apply (a b : ℝ) (x h : Fin 4 → ℝ) :
    twoLocusFDerivCLM a b x h = h + dLinkageCLM x h • ![a, -a, -b, b] := rfl

/-- `twoLocusVec a b` has Fréchet derivative `twoLocusFDerivCLM a b x` at every `x : Fin 4 → ℝ`. -/
theorem hasFDerivAt_twoLocusVec (a b : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (twoLocusVec a b) (twoLocusFDerivCLM a b x) x := by
  have heq : twoLocusVec a b = fun z ↦ z + linkageDisequilibrium z • ![a, -a, -b, b] :=
    funext (twoLocusVec_eq_add_smul a b)
  rw [heq]
  exact (hasFDerivAt_id x).add ((hasFDerivAt_linkageDisequilibrium x).smul_const ![a, -a, -b, b])

/-- Evaluation of `fderiv ℝ (twoLocusVec a b) x` as `twoLocusFDerivCLM a b x`. -/
theorem fderiv_twoLocusVec (a b : ℝ) (x : Fin 4 → ℝ) :
    fderiv ℝ (twoLocusVec a b) x = twoLocusFDerivCLM a b x :=
  (hasFDerivAt_twoLocusVec a b x).fderiv

/-- Explicit action of `fderiv ℝ (twoLocusVec a b) x` on a tangent/ambient vector
`h : Fin 4 → ℝ`. -/
@[simp, grind =]
theorem fderiv_twoLocusVec_apply (a b : ℝ) (x h : Fin 4 → ℝ) :
    fderiv ℝ (twoLocusVec a b) x h = h + dLinkageCLM x h • ![a, -a, -b, b] := by
  rw [fderiv_twoLocusVec, twoLocusFDerivCLM_apply]

/-- The differential `fderiv ℝ (twoLocusVec a b) x` maps the simplex tangent hyperplane
`simplexTangentSubspace` into itself. -/
theorem fderiv_twoLocusVec_mem_simplexTangentSubspace (a b : ℝ) (x : Fin 4 → ℝ)
    {h : Fin 4 → ℝ} (hh : h ∈ simplexTangentSubspace) :
    fderiv ℝ (twoLocusVec a b) x h ∈ simplexTangentSubspace := by
  rw [mem_simplexTangentSubspace_iff] at hh ⊢
  rw [fderiv_twoLocusVec_apply]
  have hsum4 : h 0 + h 1 + h 2 + h 3 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hh
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

/-- First canonical Segre tangent direction `(q, 1 - q, -q, -(1 - q))` with `q = x 0 + x 2` at a
simplex point `t`. -/
def segreTangentFirst (t : StdSimplex ℝ (Fin 4)) : Fin 4 → ℝ :=
  let q := t.weights 0 + t.weights 2
  ![q, 1 - q, -q, -(1 - q)]

/-- Second canonical Segre tangent direction `(p, -p, 1 - p, -(1 - p))` with `p = x 0 + x 1` at a
simplex point `t`. -/
def segreTangentSecond (t : StdSimplex ℝ (Fin 4)) : Fin 4 → ℝ :=
  let p := t.weights 0 + t.weights 1
  ![p, -p, 1 - p, -(1 - p)]

private lemma segreTangentFirst_mem_tangent (t : StdSimplex ℝ (Fin 4)) :
    segreTangentFirst t ∈ simplexTangentSubspace := by
  rw [mem_simplexTangentSubspace_iff]
  simp only [Fin.sum_univ_four, segreTangentFirst, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma segreTangentSecond_mem_tangent (t : StdSimplex ℝ (Fin 4)) :
    segreTangentSecond t ∈ simplexTangentSubspace := by
  rw [mem_simplexTangentSubspace_iff]
  simp only [Fin.sum_univ_four, segreTangentSecond, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma dLinkageCLM_segreTangentFirst (t : StdSimplex ℝ (Fin 4)) :
    dLinkageCLM t.weights (segreTangentFirst t) = 0 := by
  have hsum : t.weights 0 + t.weights 1 + t.weights 2 + t.weights 3 = 1 :=
    sum_weights_fin_four t
  rw [dLinkageCLM_apply]
  simp only [segreTangentFirst, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hrew : 1 - (t.weights 0 + t.weights 2) = t.weights 1 + t.weights 3 := by linarith
  rw [hrew]
  ring

private lemma dLinkageCLM_segreTangentSecond (t : StdSimplex ℝ (Fin 4)) :
    dLinkageCLM t.weights (segreTangentSecond t) = 0 := by
  have hsum : t.weights 0 + t.weights 1 + t.weights 2 + t.weights 3 = 1 :=
    sum_weights_fin_four t
  rw [dLinkageCLM_apply]
  simp only [segreTangentSecond, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hrew : 1 - (t.weights 0 + t.weights 1) = t.weights 2 + t.weights 3 := by linarith
  rw [hrew]
  ring

/-- **Two-dimensional unit-eigenvalue tangent subspace.** At every point `t` of the 3-simplex (and
in particular at every fixed point `t ∈ Fix(W)`), the intersection of `simplexTangentSubspace`
with the unit eigenspace `ker (D_t W - I)` has dimension at least `2`. -/
theorem two_le_finrank_ker_fderiv_twoLocusVec_inf_tangent (a b : ℝ) (t : StdSimplex ℝ (Fin 4)) :
    2 ≤ Module.finrank ℝ
      ↥(LinearMap.ker ((fderiv ℝ (twoLocusVec a b) t.weights).toLinearMap - LinearMap.id) ⊓
        simplexTangentSubspace) := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    (fderiv ℝ (twoLocusVec a b) t.weights).toLinearMap - LinearMap.id
  let U : Submodule ℝ (Fin 4 → ℝ) := LinearMap.ker L ⊓ simplexTangentSubspace
  have hu0 : segreTangentFirst t ∈ U := by
    refine ⟨LinearMap.mem_ker.mpr ?_, segreTangentFirst_mem_tangent t⟩
    simp only [L, LinearMap.sub_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply,
      fderiv_twoLocusVec_apply, dLinkageCLM_segreTangentFirst t, zero_smul, add_zero, sub_self]
  have hu1 : segreTangentSecond t ∈ U := by
    refine ⟨LinearMap.mem_ker.mpr ?_, segreTangentSecond_mem_tangent t⟩
    simp only [L, LinearMap.sub_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply,
      fderiv_twoLocusVec_apply, dLinkageCLM_segreTangentSecond t, zero_smul, add_zero, sub_self]
  let w : Fin 2 → U := ![(⟨segreTangentFirst t, hu0⟩ : U), ⟨segreTangentSecond t, hu1⟩]
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval : c 0 • segreTangentFirst t + c 1 • segreTangentSecond t = 0 := by
      simpa [w, Fin.sum_univ_two] using congrArg Subtype.val hc
    have h0 := congrFun hval 0
    have h1 := congrFun hval 1
    have h2 := congrFun hval 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, segreTangentFirst,
      segreTangentSecond, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    fin_cases i <;> dsimp
    · linarith
    · linarith
  simpa [U] using hli.fintype_card_le_finrank

/-- At every simplex state `t : StdSimplex ℝ (Fin 4)`, there exists a nonzero tangent vector
`v ∈ simplexTangentSubspace` fixed by `fderiv ℝ (twoLocusVec a b) t.weights`. -/
theorem exists_tangent_fixed_fderiv_twoLocusVec (a b : ℝ) (t : StdSimplex ℝ (Fin 4)) :
    ∃ v ∈ simplexTangentSubspace, v ≠ 0 ∧ fderiv ℝ (twoLocusVec a b) t.weights v = v := by
  refine ⟨segreTangentFirst t, segreTangentFirst_mem_tangent t, ?_, ?_⟩
  · intro hzero
    have h0 := congrFun hzero 0
    have h1 := congrFun hzero 1
    simp only [Pi.zero_apply, segreTangentFirst, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    linarith
  · rw [fderiv_twoLocusVec_apply, dLinkageCLM_segreTangentFirst t, zero_smul, add_zero]

/-- **Non-hyperbolicity of every fixed point.** Every `t ∈ Fix(W)` is an ambient fixed point of
`twoLocusVec a b` whose differential on `simplexTangentSubspace` admits a nonzero fixed tangent
vector (eigenvalue `1` of unit modulus). -/
theorem nonhyperbolic_of_mem_fixedPoints_twoLocusOp {a b : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) {t : StdSimplex ℝ (Fin 4)} (ht : t ∈ fixedPoints (twoLocusOp ha hb)) :
    IsFixedPt (twoLocusVec a b) t.weights ∧
      ∃ v ∈ simplexTangentSubspace, v ≠ 0 ∧ fderiv ℝ (twoLocusVec a b) t.weights v = v := by
  refine ⟨?_, exists_tangent_fixed_fderiv_twoLocusVec a b t⟩
  have hw := congrArg (fun s : StdSimplex ℝ (Fin 4) ↦ ⇑s.weights) ht
  rwa [coe_weights_twoLocusOp] at hw

end Papers.arxiv_2210_00247
