module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gora Adj, Jesús-Javier Chi-Domínguez,
   Víctor Mateu, Francisco Rodríguez-Henríquez, "Faulty isogenies: a new kind of leakage",
   arXiv:2202.04896v1, https://arxiv.org/abs/2202.04896. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Papers.arxiv_2202_04896.ProjectiveInvariant
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Double
import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.DiffAdd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Ring

/-!
# Montgomery 3-Isogenies and the Base-Field Criterion

This module formalizes the explicit Montgomery $3$-isogeny formulas (`xisog3` and `xeval3`)
used in Section 2.2 and Section 3.2 of the paper, proves their algebraic correctness and
codomain ellipticity on `TauCeti.Montgomery.model`, establishes the exact base-field criterion
for $3$-isogenies out of $\mathbb{F}_p$-curves (both the unconditional equivalence on the SIDH
starting curve $E : y^2 = x^3 + 6x^2 + x$ and the general algebraic obstruction
$(A^2 - 8)(A^4 - 456A^2 + 784) = 0$ with an explicit counterexample over $\mathbb{F}_{23}$),
and proves that on $E : y^2 = x^3 + 6x^2 + x$ over $\mathbb{F}_{p^2}$ for every prime
$p \equiv 11 \pmod{12}$ (including every SIDH prime $p = 2^{e_2} 3^{e_3} - 1$) the four
$3$-torsion $x$-coordinates split into exactly two in $\mathbb{F}_p$ and two in
$\mathbb{F}_{p^2} \setminus \mathbb{F}_p$. Table 1 and the geometric trit-recovery bridge
reside in `Papers.arxiv_2202_04896.Table1Recovery`.

## Main declarations

* `threeTorsionEval`: the $3$-torsion polynomial $3x^4 + 4Ax^3 + 6x^2 - 1$ for
  the Montgomery curve $y^2 = x^3 + Ax^2 + x$.
* `threeTorsionEval_eq_zero_of_add_self_eq_neg`,
  `threeTorsionEval_eq_zero_of_three_nsmul_eq_zero`: any affine point of exact order $3$
  on `TauCeti.Montgomery.model A 1` satisfies `threeTorsionEval A x = 0` and $x \neq 0$.
* `xisog3Coeff`: the codomain Montgomery coefficient $A' = (A x_K - 6 x_K^2 + 6) x_K$.
* `xeval3`: the Montgomery $3$-isogeny $x$-coordinate map
  $x \cdot ((x x_K - 1)/(x - x_K))^2$.
* `xisog3_curve_equation`, `xisog3_affine_equation`, `xisog3_isElliptic`:
  the Montgomery $3$-isogeny maps affine points onto the elliptic codomain Montgomery curve
  $y'^2 = x'^3 + A' x'^2 + x'$.
* `isBaseField_xisog3Coeff_obstruction`: if $A \in K$ with $A^2 \neq 4$ and
  $\mathrm{char}(K) \neq 2, 3$, and a non-$K$ $3$-torsion root $x_K \notin K$
  yields `xisog3Coeff A x_K ∈ K`, then $(A^2 - 8)(A^4 - 456A^2 + 784) = 0$.
* `isBaseField_xisog3Coeff_iff_of_A_eq_six`: on the SIDH starting curve $A = 6$,
  assuming $\mathrm{char}(K) \notin \{2, 3, 7\}$, a $3$-isogeny codomain has
  $A' \in K$ if and only if $x_K \in K$.
* `threeTorsion_six_two_in_base_two_out`, `threeTorsion_six_two_in_base_two_out_zmod`,
  `sidh_prime_mod_twelve`, `threeTorsion_six_two_in_base_two_out_sidh_prime`:
  for every prime $p \equiv 11 \pmod{12}$ (including every SIDH prime
  $p = 2^{e_2} 3^{e_3} - 1$ with $e_2 \ge 2, e_3 \ge 1$), the $3$-torsion polynomial of
  $E : y^2 = x^3 + 6x^2 + x$ has four distinct roots in $\mathbb{F}_{p^2}$, exactly two in
  $\mathbb{F}_p$ and two in $\mathbb{F}_{p^2} \setminus \mathbb{F}_p$.
* `xisog3Coeff_baseField_counterexample_mod23`: explicit supersingular
  counterexample over $\mathbb{F}_{23}$ ($23 = 2^3 \cdot 3 - 1$, $A = 10$,
  $j = 19 \equiv 287496 \pmod{23}$) showing that for general $\mathbb{F}_p$-curves, a
  non-$\mathbb{F}_p$ kernel can map to an $\mathbb{F}_p$-curve.

## Source correspondence

* `preliminaries.tex` (`subsec:montgomery-x-only-point-arithmetic`): `xisog3Coeff`,
  `xeval3`, `xisog3_curve_equation`, `xisog3_affine_equation`, `xisog3_isElliptic`.
* `analysis.tex` (`subsec:faulty3`): `isBaseField_xisog3Coeff_iff_of_A_eq_six`,
  `threeTorsion_six_two_in_base_two_out`, `threeTorsion_six_two_in_base_two_out_zmod`,
  `sidh_prime_mod_twelve`, `threeTorsion_six_two_in_base_two_out_sidh_prime`.
-/

public section

namespace Papers.arxiv_2202_04896

open WeierstrassCurve TauCeti.Montgomery QuadraticAlgebra

/-! ### 3-torsion equation and Montgomery 3-isogeny formulas -/

section ThreeIsogenyAlgebra

section CommRingThreeIsogeny

variable {K : Type*} [CommRing K]

/-- The 3-torsion polynomial `3 x⁴ + 4 A x³ + 6 x² - 1` of the Montgomery curve
`y² = x³ + A x² + x` (`model A 1`). Its roots are the `x`-coordinates of the affine points of
exact order `3`. -/
@[nolint defsWithUnderscore]
def threeTorsionEval (A x : K) : K :=
  3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1

/-- Unfolding lemma for `threeTorsionEval`. -/
theorem threeTorsionEval_def (A x : K) :
    threeTorsionEval A x = 3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1 := by
  rfl

/-- **Costello–Hisil / Renes / SIKE Montgomery 3-isogeny codomain coefficient (`xisog3`)**:
given a Montgomery curve `y² = x³ + A x² + x` and the `x`-coordinate `xK` of a generator `K` of a
cyclic subgroup of order `3`, the codomain Montgomery `A`-coefficient is
`A' = (A xK - 6 xK² + 6) xK`. -/
@[nolint defsWithUnderscore]
def xisog3Coeff (A xK : K) : K :=
  (A * xK - 6 * xK ^ 2 + 6) * xK

/-- Unfolding lemma for `xisog3Coeff`. -/
theorem xisog3Coeff_def (A xK : K) :
    xisog3Coeff A xK = (A * xK - 6 * xK ^ 2 + 6) * xK := by
  rfl

/-- Equivalent `A`-free form of `xisog3Coeff` when `xK` is a 3-torsion root
(`3 xK⁴ + 4 A xK³ + 6 xK² - 1 = 0`): `4 xK · A' = 1 + 18 xK² - 27 xK⁴`. -/
theorem four_mul_xisog3Coeff_eq {A xK : K} (h3 : threeTorsionEval A xK = 0) :
    4 * xK * xisog3Coeff A xK = 1 + 18 * xK ^ 2 - 27 * xK ^ 4 := by
  rw [threeTorsionEval_def] at h3
  rw [xisog3Coeff_def]
  linear_combination h3

end CommRingThreeIsogeny

section FieldEval

variable {L : Type*} [Field L]

/-- Any affine point `K = (x, y)` on `model A 1` satisfying `[2] K = -K` (i.e. `[3] K = 0`
with `K ≠ 0`, since `K` is affine) is a root of `3 x⁴ + 4 A x³ + 6 x² - 1 = 0`, and satisfies
`x ≠ 0`. -/
theorem threeTorsionEval_eq_zero_of_add_self_eq_neg [DecidableEq L]
    {A x y : L} (h2 : (2 : L) ≠ 0) (hns : (model A 1).toAffine.Nonsingular x y)
    (h3 : Affine.Point.some x y hns + Affine.Point.some x y hns = -Affine.Point.some x y hns) :
    threeTorsionEval A x = 0 ∧ x ≠ 0 := by
  have h4 : (4 : L) ≠ 0 := by
    have : (4 : L) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have hdbl := double_coordinates (A := A) (B := (1 : L)) (N := A + 2) (D := 4)
    h4 (by ring) (Affine.Point.some x y hns)
  have hcross := hdbl.2
  rw [h3, coordinates_neg, coordinates_some] at hcross
  rw [Pair.cross_def, double_x,
    double_z_of_relation (A := A) (N := A + 2) (D := 4) (by ring)] at hcross
  have hpoly : 4 * (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) = 0 := by
    linear_combination -hcross
  have hzero : threeTorsionEval A x = 0 := by
    rw [threeTorsionEval_def]
    exact (mul_eq_zero.mp hpoly).resolve_left h4
  refine ⟨hzero, ?_⟩
  intro hx
  rw [threeTorsionEval_def, hx] at hzero
  norm_num at hzero

/-- Any nonzero affine point `P = (x, y)` on `model A 1` satisfying `[3] P = 0` is a root of
`3 x⁴ + 4 A x³ + 6 x² - 1 = 0`, and satisfies `x ≠ 0`. -/
theorem threeTorsionEval_eq_zero_of_three_nsmul_eq_zero [DecidableEq L]
    {A : L} (h2 : (2 : L) ≠ 0) {P : (model A 1).toAffine.Point}
    (hP0 : P ≠ 0) (h3 : (3 : ℕ) • P = 0) :
    threeTorsionEval A (Affine.Point.xCoord P) = 0 ∧ Affine.Point.xCoord P ≠ 0 := by
  have hns := Affine.Point.nonsingular_coords hP0
  have hsome : Affine.Point.some (Affine.Point.xCoord P) (Affine.Point.yCoord P) hns = P :=
    Affine.Point.some_coords hP0
  have h2neg : Affine.Point.some (Affine.Point.xCoord P) (Affine.Point.yCoord P) hns +
      Affine.Point.some (Affine.Point.xCoord P) (Affine.Point.yCoord P) hns =
      -Affine.Point.some (Affine.Point.xCoord P) (Affine.Point.yCoord P) hns := by
    rw [hsome]
    apply eq_neg_of_add_eq_zero_left
    have hsum : P + P + P = 0 := by
      calc P + P + P = 1 • P + 1 • P + 1 • P := by simp only [one_nsmul]
        _ = (1 + 1 + 1) • P := by rw [← add_nsmul, ← add_nsmul]
        _ = 3 • P := rfl
        _ = 0 := h3
    exact hsum
  exact threeTorsionEval_eq_zero_of_add_self_eq_neg h2 hns h2neg

/-- **Montgomery 3-isogeny `x`-coordinate evaluation (`xeval3`)**:
`x(φ(Q)) = x · ((x xK - 1) / (x - xK))²`. -/
@[nolint defsWithUnderscore]
def xeval3 (xK x : L) : L :=
  x * ((x * xK - 1) / (x - xK)) ^ 2

/-- Unfolding lemma for `xeval3`. -/
theorem xeval3_def (xK x : L) :
    xeval3 xK x = x * ((x * xK - 1) / (x - xK)) ^ 2 := by
  rfl

/-- The `y`-coordinate rational factor of the Montgomery 3-isogeny (Costello–Hisil / Renes):
`y' = y · xK · (x xK - 1) · (xK x² + (1 - 3 xK²) x + xK) / (x - xK)³`. -/
@[nolint defsWithUnderscore]
def yeval3Factor (xK x : L) : L :=
  xK * (x * xK - 1) * (xK * x ^ 2 + (1 - 3 * xK ^ 2) * x + xK) / (x - xK) ^ 3

/-- Unfolding lemma for `yeval3Factor`. -/
theorem yeval3Factor_def (xK x : L) :
    yeval3Factor xK x =
      xK * (x * xK - 1) * (xK * x ^ 2 + (1 - 3 * xK ^ 2) * x + xK) / (x - xK) ^ 3 := by
  rfl

/-- **Exact curve-equation identity for Montgomery 3-isogenies**:
if `xK` is a 3-torsion root on `y² = x³ + A x² + x` (`threeTorsionEval A xK = 0`), then for any
affine point `(x, y)` on `y² = x³ + A x² + x` with `x ≠ xK`, the image point
`(x', y') = (xeval3 xK x, y * yeval3Factor xK x)` satisfies the codomain Montgomery equation
`y'² = x'³ + A' x'² + x'` with `A' = xisog3Coeff A xK`. -/
theorem xisog3_curve_equation {A xK x y : L}
    (h3 : threeTorsionEval A xK = 0) (hx : x ≠ xK)
    (heq : y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    (y * yeval3Factor xK x) ^ 2 =
      (xeval3 xK x) ^ 3 + xisog3Coeff A xK * (xeval3 xK x) ^ 2 + xeval3 xK x := by
  rw [threeTorsionEval_def] at h3
  rw [yeval3Factor_def, xeval3_def, xisog3Coeff_def]
  have hsub : x - xK ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hsub]
  linear_combination
    xK ^ 2 * (x * xK - 1) ^ 2 * (xK * x ^ 2 + (1 - 3 * xK ^ 2) * x + xK) ^ 2 * heq -
    (xK ^ 2 - 1) * x ^ 3 * (x * xK - 1) ^ 2 * (x ^ 2 - 2 * xK * x + 1) * h3

/-- **Weierstrass affine equation form of `xisog3_curve_equation`**:
for any affine point `(x, y)` on `(model A 1).toAffine` with `x ≠ xK`, the 3-isogeny image
`(xeval3 xK x, y * yeval3Factor xK x)` satisfies `(model (xisog3Coeff A xK) 1).toAffine.Equation`.
-/
theorem xisog3_affine_equation {A xK x y : L}
    (h3 : threeTorsionEval A xK = 0) (hx : x ≠ xK)
    (heq : (model A 1).toAffine.Equation x y) :
    (model (xisog3Coeff A xK) 1).toAffine.Equation (xeval3 xK x) (y * yeval3Factor xK x) := by
  rw [Affine.equation_iff] at heq ⊢
  simp only [model_a₁, model_a₂, model_a₃, model_a₄, model_a₆,
    mul_one, one_mul, one_pow, zero_mul, add_zero] at heq ⊢
  exact xisog3_curve_equation h3 hx heq

/-- **Codomain ellipticity for Montgomery 3-isogenies**:
if `model A 1` is elliptic over `L` and `xK` is a 3-torsion root (`threeTorsionEval A xK = 0`),
then the 3-isogenous codomain curve `model (xisog3Coeff A xK) 1` is also elliptic (`A'² ≠ 4`). -/
theorem xisog3_isElliptic {A xK : L} (hEll : (model A 1).IsElliptic)
    (h3 : threeTorsionEval A xK = 0) :
    (model (xisog3Coeff A xK) 1).IsElliptic := by
  have hEll' := (isElliptic_model_iff_ne_zero (A := A) (B := (1 : L))).mp hEll
  have h2 : (2 : L) ≠ 0 := hEll'.1
  have hA : A ^ 2 ≠ 4 := hEll'.2.2
  rw [isElliptic_model_iff_ne_zero]
  refine ⟨h2, one_ne_zero, ?_⟩
  intro hAp
  have h4x : 4 * xK * xisog3Coeff A xK = 1 + 18 * xK ^ 2 - 27 * xK ^ 4 :=
    four_mul_xisog3Coeff_eq h3
  have hpoly : (xK - 1) * (xK + 1) * (3 * xK - 1) ^ 3 * (3 * xK + 1) ^ 3 = 0 := by
    linear_combination
      -(1 + 18 * xK ^ 2 - 27 * xK ^ 4 + 4 * xK * xisog3Coeff A xK) * h4x +
        16 * xK ^ 2 * hAp
  have hA2_sub : (A - 2) * (A + 2) ≠ 0 := fun h0 ↦
    hA (by linear_combination h0)
  have hAm2 : A - 2 ≠ 0 := fun h0 ↦ hA2_sub (by rw [h0, zero_mul])
  have hAp2 : A + 2 ≠ 0 := fun h0 ↦ hA2_sub (by rw [h0, mul_zero])
  have h4 : (4 : L) ≠ 0 := by
    have : (4 : L) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  rw [threeTorsionEval_def] at h3
  rcases mul_eq_zero.mp hpoly with h123 | h4f
  · rcases mul_eq_zero.mp h123 with h12 | h3f
    · rcases mul_eq_zero.mp h12 with hx1 | hxm1
      · have : 4 * (A + 2) = 0 := by
          linear_combination h3 - (4 * A + 3 * xK ^ 3 + xK ^ 2 * (4 * A + 3) +
            xK * (4 * A + 9) + 9) * hx1
        exact hAp2 ((mul_eq_zero.mp this).resolve_left h4)
      · have : 4 * (A - 2) = 0 := by
          linear_combination -h3 + (4 * A + 3 * xK ^ 3 + xK ^ 2 * (4 * A - 3) +
            xK * (9 - 4 * A) - 9) * hxm1
        exact hAm2 ((mul_eq_zero.mp this).resolve_left h4)
    · have h3x : 3 * xK - 1 = 0 := (pow_eq_zero_iff (by norm_num)).mp h3f
      have : 4 * (A - 2) = 0 := by
        linear_combination 27 * h3 - (4 * A + 27 * xK ^ 3 + xK ^ 2 * (36 * A + 9) +
          xK * (12 * A + 57) + 19) * h3x
      exact hAm2 ((mul_eq_zero.mp this).resolve_left h4)
  · have h3x : 3 * xK + 1 = 0 := (pow_eq_zero_iff (by norm_num)).mp h4f
    have : 4 * (A + 2) = 0 := by
      linear_combination -27 * h3 + (4 * A + 27 * xK ^ 3 + xK ^ 2 * (36 * A - 9) +
        xK * (57 - 12 * A) - 19) * h3x
    exact hAp2 ((mul_eq_zero.mp this).resolve_left h4)

/-- `xeval3` maps the distinguished 2-torsion point `x = 0` to `x' = 0`. -/
@[simp]
theorem xeval3_zero (xK : L) : xeval3 xK 0 = 0 := by
  simp [xeval3_def]

end FieldEval

end ThreeIsogenyAlgebra

/-! ### Base-field criterion for 3-isogenies out of $\mathbb{F}_p$-curves -/

section BaseFieldCriterion

variable {K : Type*} [Field K]

/-- **Forward direction**: if `A ∈ K` and `xK ∈ K`, then the 3-isogeny codomain coefficient
`xisog3Coeff (algebraMap K (QuadExt K) A) xK` lies in `K`. -/
theorem isBaseField_xisog3Coeff_of_isBaseField (A : K) {xK : QuadExt K}
    (hx : isBaseField xK) :
    isBaseField (xisog3Coeff (algebraMap K (QuadExt K) A) xK) := by
  obtain ⟨r, rfl⟩ := (isBaseField_iff_mem_range xK).mp hx
  rw [xisog3Coeff_def]
  have : (algebraMap K (QuadExt K) A * algebraMap K (QuadExt K) r -
      6 * (algebraMap K (QuadExt K) r) ^ 2 + 6) * algebraMap K (QuadExt K) r =
      algebraMap K (QuadExt K) ((A * r - 6 * r ^ 2 + 6) * r) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  rw [this]
  exact isBaseField_algebraMap _

/-- **Algebraic elimination lemma**: if `z, w` are distinct roots of `3x⁴ + 4Ax³ + 6x² - 1 = 0`
in a field `L` with `char(L) ≠ 2, 3` and `A² ≠ 4`, and `xisog3Coeff A z = xisog3Coeff A w`,
then `(A² - 8)(A⁴ - 456 A² + 784) = 0`. -/
theorem xisog3Coeff_eq_obstruction {L : Type*} [Field L]
    (h2 : (2 : L) ≠ 0) (h3 : (3 : L) ≠ 0) {A z w : L}
    (hA : A ^ 2 ≠ 4) (hzw : z ≠ w)
    (hz : threeTorsionEval A z = 0) (hw : threeTorsionEval A w = 0)
    (hAp : xisog3Coeff A z = xisog3Coeff A w) :
    (A ^ 2 - 8) * (A ^ 4 - 456 * A ^ 2 + 784) = 0 := by
  rw [threeTorsionEval_def] at hz hw
  rw [xisog3Coeff_def, xisog3Coeff_def] at hAp
  set s : L := z + w
  set q : L := z * w
  have hsub : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have hH_mul : (z - w) * (6 * (s ^ 2 - q) - A * s - 6) = 0 := by
    linear_combination -hAp
  have hH : 6 * (s ^ 2 - q) - A * s - 6 = 0 :=
    (mul_eq_zero.mp hH_mul).resolve_left hsub
  have hR1_mul : (z - w) * (3 * s * (s ^ 2 - 2 * q) + 4 * A * (s ^ 2 - q) + 6 * s) = 0 := by
    linear_combination hz - hw
  have hR1 : 3 * s * (s ^ 2 - 2 * q) + 4 * A * (s ^ 2 - q) + 6 * s = 0 :=
    (mul_eq_zero.mp hR1_mul).resolve_left hsub
  have hR0_mul : (z - w) * (3 * q * (s ^ 2 - q) + 4 * A * s * q + 6 * q + 1) = 0 := by
    linear_combination w * hz - z * hw
  have hR0 : 3 * q * (s ^ 2 - q) + 4 * A * s * q + 6 * q + 1 = 0 :=
    (mul_eq_zero.mp hR0_mul).resolve_left hsub
  have hE1 : 27 * q * s ^ 2 - (27 * q ^ 2 + 18 * q - 1) = 0 := by
    linear_combination hR0 + 4 * q * hH
  have hAq2 : 4 * A * q ^ 2 + s * (1 + 3 * q ^ 2) = 0 := by
    linear_combination s * hR0 - q * hR1
  have hE2 : s ^ 2 * (1 + 27 * q ^ 2) - 24 * q ^ 2 * (q + 1) = 0 := by
    linear_combination s * hAq2 + 4 * q ^ 2 * hH
  have hq_poly : (3 * q - 1) * (3 * q + 1) * (9 * q ^ 2 - 18 * q + 1) = 0 := by
    linear_combination 27 * q * hE2 - (1 + 27 * q ^ 2) * hE1
  have hA2_q : 432 * A ^ 2 * q ^ 5 - (27 * q ^ 2 + 18 * q - 1) * (1 + 3 * q ^ 2) ^ 2 = 0 := by
    linear_combination
      27 * q * (4 * A * q ^ 2 - s * (1 + 3 * q ^ 2)) * hAq2 + (1 + 3 * q ^ 2) ^ 2 * hE1
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0] at hE1
    norm_num at hE1
  have h16 : (16 : L) ≠ 0 := by
    have : (16 : L) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  rcases mul_eq_zero.mp hq_poly with hq12 | hq3
  · rcases mul_eq_zero.mp hq12 with hq1 | hq2
    · have hA8_mul : 16 * (A ^ 2 - 8) = 0 := by
        linear_combination
          9 * hA2_q + (729 * q ^ 5 + (729 - 1296 * A ^ 2) * q ^ 4 +
            (702 - 432 * A ^ 2) * q ^ 3 + (558 - 144 * A ^ 2) * q ^ 2 +
            (249 - 48 * A ^ 2) * q + (137 - 16 * A ^ 2)) * hq1
      have hA8 : A ^ 2 - 8 = 0 := (mul_eq_zero.mp hA8_mul).resolve_left h16
      rw [hA8, zero_mul]
    · have hA4_mul : 16 * (A ^ 2 - 4) = 0 := by
        linear_combination
          -9 * hA2_q + (-729 * q ^ 5 + (1296 * A ^ 2 - 243) * q ^ 4 +
            (-432 * A ^ 2 - 378) * q ^ 3 + (144 * A ^ 2 - 198) * q ^ 2 +
            (3 - 48 * A ^ 2) * q + (16 * A ^ 2 - 55)) * hq2
      have hA4 : A ^ 2 - 4 = 0 := (mul_eq_zero.mp hA4_mul).resolve_left h16
      exact absurd (sub_eq_zero.mp hA4) hA
  · have hA2_eq_mul : 432 * q ^ 5 * (A ^ 2 - (468 - 240 * q)) = 0 := by
      linear_combination
        hA2_q + (11547 * q ^ 4 + 648 * q ^ 3 + 30 * q ^ 2 - 1) * hq3
    have h432 : (432 : L) ≠ 0 := by
      have : (432 : L) = 2 ^ 4 * 3 ^ 3 := by norm_num
      rw [this]
      exact mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3)
    have hA2_eq : A ^ 2 - (468 - 240 * q) = 0 :=
      (mul_eq_zero.mp hA2_eq_mul).resolve_left (mul_ne_zero h432 (pow_ne_zero 5 hq_ne))
    have hquartic : A ^ 4 - 456 * A ^ 2 + 784 = 0 := by
      linear_combination
        (A ^ 2 + 468 - 240 * q - 456) * hA2_eq + 6400 * hq3
    rw [hquartic, mul_zero]

/-- **Obstruction for non-$K$ 3-torsion kernels in `QuadExt K`**:
if `A ∈ K` with `A² ≠ 4`, `char(K) ≠ 2, 3`, `-1` is not a square in `K`, and `xK ∈ QuadExt K`
is a 3-torsion root NOT in `K` whose 3-isogeny codomain coefficient
`xisog3Coeff (algebraMap K _ A) xK` lies in `K`, then `(A² - 8)(A⁴ - 456 A² + 784) = 0`. -/
theorem isBaseField_xisog3Coeff_obstruction
    (hnsq : ¬ IsSquare (-1 : K))
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {A : K} (hA : A ^ 2 ≠ 4)
    {xK : QuadExt K}
    (hroot : threeTorsionEval (algebraMap K (QuadExt K) A) xK = 0)
    (hnot : ¬ isBaseField xK)
    (hcod : isBaseField (xisog3Coeff (algebraMap K (QuadExt K) A) xK)) :
    (A ^ 2 - 8) * (A ^ 4 - 456 * A ^ 2 + 784) = 0 := by
  let _inst : Fact (¬ IsSquare (-1 : K)) := ⟨hnsq⟩
  let w : QuadExt K := star xK
  have hzw : xK ≠ w := by
    intro h
    have him := congr_arg QuadraticAlgebra.im h
    simp only [w, QuadraticAlgebra.im_star] at him
    have h2im : 2 * xK.im = 0 := by linear_combination him
    exact hnot ((isBaseField_def xK).mpr ((mul_eq_zero.mp h2im).resolve_left h2))
  have hw : threeTorsionEval (algebraMap K (QuadExt K) A) w = 0 := by
    have hstar_eval : star (threeTorsionEval (algebraMap K (QuadExt K) A) xK) =
        threeTorsionEval (algebraMap K (QuadExt K) A) w := by
      simp only [threeTorsionEval_def, w, star_sub, star_add, star_mul, star_pow,
        star_ofNat, star_one]
      have hAstar : star (algebraMap K (QuadExt K) A) = algebraMap K (QuadExt K) A := by
        ext <;> simp
      rw [hAstar]
      ring
    rw [← hstar_eval, hroot, star_zero]
  have hAp : xisog3Coeff (algebraMap K (QuadExt K) A) xK =
      xisog3Coeff (algebraMap K (QuadExt K) A) w := by
    have hstar_cod : star (xisog3Coeff (algebraMap K (QuadExt K) A) xK) =
        xisog3Coeff (algebraMap K (QuadExt K) A) w := by
      simp only [xisog3Coeff_def, w, star_add, star_sub, star_mul, star_pow, star_ofNat]
      have hAstar : star (algebraMap K (QuadExt K) A) = algebraMap K (QuadExt K) A := by
        ext <;> simp
      rw [hAstar]
      ring
    obtain ⟨r, hr⟩ := (isBaseField_iff_mem_range _).mp hcod
    rw [← hstar_cod, ← hr]
    ext <;> simp
  have h2' : (2 : QuadExt K) ≠ 0 := by
    intro h
    exact h2 (by simpa using congr_arg QuadraticAlgebra.re h)
  have h3' : (3 : QuadExt K) ≠ 0 := by
    intro h
    exact h3 (by simpa using congr_arg QuadraticAlgebra.re h)
  have hA' : (algebraMap K (QuadExt K) A) ^ 2 ≠ 4 := by
    intro h
    apply hA
    have := congr_arg QuadraticAlgebra.re h
    simpa [sq] using this
  have hobs := xisog3Coeff_eq_obstruction h2' h3' hA' hzw hroot hw hAp
  have hmap : ((algebraMap K (QuadExt K) A) ^ 2 - 8) *
      ((algebraMap K (QuadExt K) A) ^ 4 - 456 * (algebraMap K (QuadExt K) A) ^ 2 + 784) =
      algebraMap K (QuadExt K) ((A ^ 2 - 8) * (A ^ 4 - 456 * A ^ 2 + 784)) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  rw [hmap] at hobs
  have hre := congr_arg QuadraticAlgebra.re hobs
  simpa only [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_zero] using hre

/-- **Exact base-field criterion on the SIDH starting curve `E : y² = x³ + 6x² + x`**
(`analysis.tex`, lines 174–175): over `QuadExt K` with `-1` non-square and `char(K) ∉ {2, 3, 7}`
(in particular for every SIDH prime `p = 2^{e_2} 3^{e_3} - 1 > 3`, since `p ≡ 11 (mod 12)`
excludes `2, 3, 7`), a 3-isogeny out of `E : y² = x³ + 6x² + x` has codomain coefficient
`A₁ ∈ K` if and only if its kernel generator `xK` lies in `K`. -/
theorem isBaseField_xisog3Coeff_iff_of_A_eq_six
    (hnsq : ¬ IsSquare (-1 : K))
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h7 : (7 : K) ≠ 0)
    {xK : QuadExt K}
    (hroot : threeTorsionEval (algebraMap K (QuadExt K) 6) xK = 0) :
    isBaseField (xisog3Coeff (algebraMap K (QuadExt K) 6) xK) ↔ isBaseField xK := by
  constructor
  · intro hcod
    by_contra hnot
    have hA : (6 : K) ^ 2 ≠ 4 := by
      intro h
      have h32 : (32 : K) = 0 := by linear_combination h
      have : (32 : K) = 2 ^ 5 := by norm_num
      rw [this] at h32
      exact pow_ne_zero 5 h2 h32
    have hobs := isBaseField_xisog3Coeff_obstruction hnsq h2 h3 hA hroot hnot hcod
    have hval : ((6 : K) ^ 2 - 8) * ((6 : K) ^ 4 - 456 * (6 : K) ^ 2 + 784) =
        -(2 ^ 13 * 7 ^ 2) := by norm_num
    rw [hval, neg_eq_zero] at hobs
    exact mul_ne_zero (pow_ne_zero 13 h2) (pow_ne_zero 2 h7) hobs
  · exact isBaseField_xisog3Coeff_of_isBaseField 6

/-- **Structural 3-torsion splitting on `E : y² = x³ + 6x² + x` for every prime `p ≡ 11 (mod 12)`**:
for any field `K` with `2 ≠ 0`, `3 ≠ 0`, `-1` not a square, `3` a square, and every element either
a square or minus a square (all of which hold for `K = ZMod p` whenever `p` is prime with
`p ≡ 11 (mod 12)`, in particular every SIDH prime `p = 2^{e_2} 3^{e_3} - 1` with
`e_2 ≥ 2, e_3 ≥ 1`), the 3-torsion polynomial `3x⁴ + 24x³ + 6x² - 1` factors completely over
`QuadExt K` into four distinct roots: two in `K` and two in `QuadExt K \ K`. -/
theorem threeTorsion_six_two_in_base_two_out
    (hnsq : ¬ IsSquare (-1 : K))
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h3sq : IsSquare (3 : K))
    (hor : ∀ a : K, IsSquare a ∨ IsSquare (-a)) :
    ∃ (r₁ r₂ r₃ r₄ : QuadExt K),
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
      isBaseField r₁ ∧ isBaseField r₂ ∧ ¬ isBaseField r₃ ∧ ¬ isBaseField r₄ ∧
      ∀ x : QuadExt K, threeTorsionEval (algebraMap K (QuadExt K) 6) x = 0 ↔
        x = r₁ ∨ x = r₂ ∨ x = r₃ ∨ x = r₄ := by
  let _inst : Fact (¬ IsSquare (-1 : K)) := ⟨hnsq⟩
  obtain ⟨s, hs⟩ := h3sq
  have hs2 : s ^ 2 = 3 := by rw [sq]; exact hs.symm
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hs2
    exact h3 hs2.symm
  have hprod : ∀ t : K, t ^ 2 = 3 →
      (32 - 56 * t / 3) * (32 + 56 * t / 3) = (-1) * (8 / t) ^ 2 := by
    intro t ht
    have ht_ne : t ≠ 0 := fun h0 ↦ h3 (by rw [h0, zero_pow (by norm_num)] at ht; exact ht.symm)
    field_simp [h3, ht_ne]
    linear_combination (-3136 * t ^ 2 - 192) * ht
  have hchoose : ∃ t : K, t ^ 2 = 3 ∧ IsSquare (32 - 56 * t / 3) ∧
      ¬ IsSquare (32 + 56 * t / 3) := by
    have hprod_s := hprod s hs2
    have hnot_both : ¬ (IsSquare (32 - 56 * s / 3) ∧ IsSquare (32 + 56 * s / 3)) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      apply hnsq
      have hab : (a * b) ^ 2 = (-1) * (8 / s) ^ 2 := by
        calc (a * b) ^ 2 = (a * a) * (b * b) := by ring
          _ = (32 - 56 * s / 3) * (32 + 56 * s / 3) := by rw [← ha, ← hb]
          _ = (-1) * (8 / s) ^ 2 := hprod_s
      have h8s : (8 / s : K) ≠ 0 := div_ne_zero (by
        have : (8 : K) = 2 ^ 3 := by norm_num
        rw [this]; exact pow_ne_zero 3 h2) hs_ne
      refine ⟨(a * b) / (8 / s), ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 h8s)]
      linear_combination -hab
    by_cases h1 : IsSquare (32 - 56 * s / 3)
    · exact ⟨s, hs2, h1, fun h2' ↦ hnot_both ⟨h1, h2'⟩⟩
    · refine ⟨-s, by linear_combination hs2, ?_, ?_⟩
      · have hsq_neg : IsSquare (-(32 - 56 * s / 3)) := (hor _).resolve_left h1
        rcases hor (32 + 56 * s / 3) with h2' | h2neg
        · convert h2' using 1; ring
        · exfalso
          obtain ⟨a, ha⟩ := hsq_neg
          obtain ⟨b, hb⟩ := h2neg
          apply hnsq
          have hab : (a * b) ^ 2 = (-1) * (8 / s) ^ 2 := by
            calc (a * b) ^ 2 = (a * a) * (b * b) := by ring
              _ = (-(32 - 56 * s / 3)) * (-(32 + 56 * s / 3)) := by rw [← ha, ← hb]
              _ = (32 - 56 * s / 3) * (32 + 56 * s / 3) := by ring
              _ = (-1) * (8 / s) ^ 2 := hprod_s
          have h8s : (8 / s : K) ≠ 0 := div_ne_zero (by
            have : (8 : K) = 2 ^ 3 := by norm_num
            rw [this]; exact pow_ne_zero 3 h2) hs_ne
          refine ⟨(a * b) / (8 / s), ?_⟩
          rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 h8s)]
          linear_combination -hab
      · convert h1 using 1; ring_nf
  obtain ⟨t, ht2, ⟨u, hu⟩, hnsq2⟩ := hchoose
  obtain ⟨v, hv⟩ := (hor (32 + 56 * t / 3)).resolve_left hnsq2
  have hu2 : u ^ 2 = 32 - 56 * t / 3 := by rw [sq]; exact hu.symm
  have hv2 : v ^ 2 = -(32 + 56 * t / 3) := by rw [sq]; exact hv.symm
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hzero : 32 - 56 * t / 3 = 0 := by rw [← hu2, hu0]; ring
    have hprod_t := hprod t ht2
    rw [hzero, zero_mul] at hprod_t
    have ht_ne : t ≠ 0 := fun h0 ↦ h3 (by rw [h0, zero_pow (by norm_num)] at ht2; exact ht2.symm)
    have h8t : (8 / t : K) ≠ 0 := div_ne_zero (by
      have : (8 : K) = 2 ^ 3 := by norm_num
      rw [this]; exact pow_ne_zero 3 h2) ht_ne
    exact pow_ne_zero 2 h8t (by linear_combination hprod_t)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hzero : 32 + 56 * t / 3 = 0 := by
      have h0 : (0 : K) = -(32 + 56 * t / 3) := by rw [← hv2, hv0]; ring
      linear_combination h0
    have hprod_t := hprod t ht2
    rw [hzero, mul_zero] at hprod_t
    have ht_ne : t ≠ 0 := fun h0 ↦ h3 (by rw [h0, zero_pow (by norm_num)] at ht2; exact ht2.symm)
    have h8t : (8 / t : K) ≠ 0 := div_ne_zero (by
      have : (8 : K) = 2 ^ 3 := by norm_num
      rw [this]; exact pow_ne_zero 3 h2) ht_ne
    exact pow_ne_zero 2 h8t (by linear_combination hprod_t)
  let r₁ : QuadExt K := algebraMap K (QuadExt K) ((2 * t - 4 + u) / 2)
  let r₂ : QuadExt K := algebraMap K (QuadExt K) ((2 * t - 4 - u) / 2)
  let r₃ : QuadExt K := ⟨(-2 * t - 4) / 2, v / 2⟩
  let r₄ : QuadExt K := ⟨(-2 * t - 4) / 2, -v / 2⟩
  have h12 : r₁ ≠ r₂ := by
    intro h
    have hre := congr_arg QuadraticAlgebra.re h
    simp only [r₁, r₂, QuadraticAlgebra.algebraMap_re] at hre
    have h2u : 2 * u = 0 := by
      have hmul := congr_arg (· * 2) hre
      rw [div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h2] at hmul
      linear_combination hmul
    exact hu_ne ((mul_eq_zero.mp h2u).resolve_left h2)
  have hnr3 : ¬ isBaseField r₃ := by
    rw [isBaseField_def]
    exact div_ne_zero hv_ne h2
  have hnr4 : ¬ isBaseField r₄ := by
    rw [isBaseField_def]
    exact div_ne_zero (neg_ne_zero.mpr hv_ne) h2
  have h34 : r₃ ≠ r₄ := by
    intro h
    have him := congr_arg QuadraticAlgebra.im h
    change v / 2 = -v / 2 at him
    have h2v : 2 * v = 0 := by
      have hmul := congr_arg (· * 2) him
      rw [div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h2] at hmul
      linear_combination hmul
    exact hv_ne ((mul_eq_zero.mp h2v).resolve_left h2)
  have h13 : r₁ ≠ r₃ := fun h ↦ hnr3 (h ▸ isBaseField_algebraMap _)
  have h14 : r₁ ≠ r₄ := fun h ↦ hnr4 (h ▸ isBaseField_algebraMap _)
  have h23 : r₂ ≠ r₃ := fun h ↦ hnr3 (h ▸ isBaseField_algebraMap _)
  have h24 : r₂ ≠ r₄ := fun h ↦ hnr4 (h ▸ isBaseField_algebraMap _)
  refine ⟨r₁, r₂, r₃, r₄, h12, h13, h14, h23, h24, h34,
    isBaseField_algebraMap _, isBaseField_algebraMap _, hnr3, hnr4, ?_⟩
  have h3' : (3 : QuadExt K) ≠ 0 := fun h ↦ h3 (by simpa using congr_arg QuadraticAlgebra.re h)
  have hfact : ∀ x : QuadExt K,
      threeTorsionEval (algebraMap K (QuadExt K) 6) x =
        3 * (x - r₁) * (x - r₂) * (x - r₃) * (x - r₄) := by
    intro x
    have hu2' : 3 * u ^ 2 = 96 - 56 * t := by
      have := congr_arg (3 * ·) hu2
      field_simp [h3] at this
      linear_combination this
    have hv2' : 3 * v ^ 2 = -(96 + 56 * t) := by
      have := congr_arg (3 * ·) hv2
      field_simp [h3] at this
      linear_combination this
    have hq1 : (x - r₁) * (x - r₂) =
        x ^ 2 + algebraMap K (QuadExt K) (4 - 2 * t) * x +
          algebraMap K (QuadExt K) (-1 + 2 * t / 3) := by
      have hsum : r₁ + r₂ = -algebraMap K (QuadExt K) (4 - 2 * t) := by
        rw [← map_neg, ← map_add]
        congr 1
        field_simp [h2]
        ring
      have hmul : r₁ * r₂ = algebraMap K (QuadExt K) (-1 + 2 * t / 3) := by
        rw [← map_mul]
        congr 1
        field_simp [h2, h3]
        linear_combination 12 * ht2 - hu2'
      linear_combination -x * hsum + hmul
    have hq2 : (x - r₃) * (x - r₄) =
        x ^ 2 + algebraMap K (QuadExt K) (4 + 2 * t) * x +
          algebraMap K (QuadExt K) (-1 - 2 * t / 3) := by
      have hsum : r₃ + r₄ = -algebraMap K (QuadExt K) (4 + 2 * t) := by
        ext
        · simp only [r₃, r₄, QuadraticAlgebra.re_add, QuadraticAlgebra.re_neg,
            QuadraticAlgebra.algebraMap_re]
          field_simp [h2]; ring
        · simp only [r₃, r₄, QuadraticAlgebra.im_add, QuadraticAlgebra.im_neg,
            QuadraticAlgebra.algebraMap_im]
          ring
      have hmul : r₃ * r₄ = algebraMap K (QuadExt K) (-1 - 2 * t / 3) := by
        ext
        · simp only [r₃, r₄, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re]
          field_simp [h2, h3]
          linear_combination 12 * ht2 + hv2'
        · simp only [r₃, r₄, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_im]
          ring
      linear_combination -x * hsum + hmul
    have hprod_q : 3 * ((x - r₁) * (x - r₂)) * ((x - r₃) * (x - r₄)) =
        threeTorsionEval (algebraMap K (QuadExt K) 6) x := by
      rw [hq1, hq2, threeTorsionEval_def]
      have ht_map : (algebraMap K (QuadExt K) t) ^ 2 = 3 := by
        rw [← map_pow, ht2, map_ofNat]
      have h4m : algebraMap K (QuadExt K) (4 - 2 * t) =
          4 - 2 * algebraMap K (QuadExt K) t := by
        simp only [map_sub, map_mul, map_ofNat]
      have h4p : algebraMap K (QuadExt K) (4 + 2 * t) =
          4 + 2 * algebraMap K (QuadExt K) t := by
        simp only [map_add, map_mul, map_ofNat]
      have hm1 : algebraMap K (QuadExt K) (-1 + 2 * t / 3) =
          -1 + 2 * algebraMap K (QuadExt K) t / 3 := by
        simp only [map_add, map_neg, map_one, map_div₀, map_mul, map_ofNat]
      have hp1 : algebraMap K (QuadExt K) (-1 - 2 * t / 3) =
          -1 - 2 * algebraMap K (QuadExt K) t / 3 := by
        simp only [map_sub, map_neg, map_one, map_div₀, map_mul, map_ofNat]
      have h6m : algebraMap K (QuadExt K) 6 = 6 := map_ofNat _ 6
      rw [h4m, h4p, hm1, hp1, h6m]
      field_simp [h3']
      linear_combination (-36 * x ^ 2 + 24 * x - 4) * ht_map
    rw [← hprod_q]
    ring
  intro x
  rw [hfact x]
  simp only [mul_eq_zero, h3', false_or, sub_eq_zero]
  tauto

/-- **Prime-field specialization of `threeTorsion_six_two_in_base_two_out`**:
for every prime `p ≡ 11 (mod 12)` (in particular every SIDH prime `p = 2^{e_2} 3^{e_3} - 1`
with `e_2 ≥ 2, e_3 ≥ 1`), all hypotheses of `threeTorsion_six_two_in_base_two_out` hold
for `K = ZMod p`, so `3x⁴ + 24x³ + 6x² - 1 = 0` has four distinct roots in
`QuadExt (ZMod p)`, two in `ZMod p` and two outside `ZMod p`. -/
theorem threeTorsion_six_two_in_base_two_out_zmod {p : ℕ} [Fact p.Prime] (hp : p % 12 = 11) :
    ∃ (r₁ r₂ r₃ r₄ : QuadExt (ZMod p)),
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
      isBaseField r₁ ∧ isBaseField r₂ ∧ ¬ isBaseField r₃ ∧ ¬ isBaseField r₄ ∧
      ∀ x : QuadExt (ZMod p), threeTorsionEval (algebraMap (ZMod p) (QuadExt (ZMod p)) 6) x = 0 ↔
        x = r₁ ∨ x = r₂ ∨ x = r₃ ∨ x = r₄ := by
  have hnsq_neg1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
    omega
  have hp_gt3 : 3 < p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p), Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p), Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hp3 : p % 4 = 3 := by omega
  have hpne3 : p ≠ 3 := by omega
  have h3sq : IsSquare (3 : ZMod p) := by
    rw [← Nat.cast_ofNat (R := ZMod p),
      ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp3 (by decide) hpne3]
    have hp_mod3 : (p : ZMod 3) = 2 := by
      have : p % 3 = 2 := by omega
      rw [← ZMod.natCast_mod p 3, this]
      rfl
    rw [hp_mod3]
    decide
  have hcard_char : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hneg1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hor : ∀ a : ZMod p, IsSquare a ∨ IsSquare (-a) := by
    intro a
    by_cases ha : a = 0
    · left; subst ha; exact ⟨0, by simp⟩
    · by_cases hsq : IsSquare a
      · exact Or.inl hsq
      · right
        have hq_a : quadraticChar (ZMod p) a = -1 := by
          rcases quadraticChar_dichotomy ha with h1 | hm1
          · exact absurd ((quadraticChar_one_iff_isSquare ha).mp h1) hsq
          · exact hm1
        have hq_neg1 : quadraticChar (ZMod p) (-1) = -1 := by
          rcases quadraticChar_dichotomy hneg1_ne with h1 | hm1
          · exact absurd ((quadraticChar_one_iff_isSquare hneg1_ne).mp h1) hnsq_neg1
          · exact hm1
        have hq_neg : quadraticChar (ZMod p) (-a) = 1 := by
          rw [neg_eq_neg_one_mul, map_mul, hq_neg1, hq_a]
          norm_num
        exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr ha)).mp hq_neg
  exact threeTorsion_six_two_in_base_two_out hnsq_neg1 h2 h3 h3sq hor

/-- **SIDH prime congruence**: every SIDH prime of the form `p = 2^{e₂} 3^{e₃} - 1` with
`e₂ ≥ 2` and `e₃ ≥ 1` satisfies `p ≡ 11 (mod 12)`. -/
theorem sidh_prime_mod_twelve {e₂ e₃ : ℕ} (he₂ : 2 ≤ e₂) (he₃ : 1 ≤ e₃) :
    (2 ^ e₂ * 3 ^ e₃ - 1) % 12 = 11 := by
  have h4 : 4 ∣ 2 ^ e₂ := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.pow_dvd_pow 2 he₂
  have h3 : 3 ∣ 3 ^ e₃ := by
    rw [show (3 : ℕ) = 3 ^ 1 by norm_num]
    exact Nat.pow_dvd_pow 3 he₃
  have h12 : 12 ∣ 2 ^ e₂ * 3 ^ e₃ := by
    simpa [show (12 : ℕ) = 4 * 3 by norm_num] using Nat.mul_dvd_mul h4 h3
  have hpos : 12 ≤ 2 ^ e₂ * 3 ^ e₃ :=
    Nat.le_of_dvd (Nat.mul_pos (pow_pos (by norm_num) e₂) (pow_pos (by norm_num) e₃)) h12
  obtain ⟨k, hk⟩ := h12
  rw [hk]
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
  have : 12 * (m + 1) - 1 = 12 * m + 11 := by omega
  rw [this, Nat.mul_add_mod]

/-- **SIDH-prime specialization of `threeTorsion_six_two_in_base_two_out`**:
for every prime `p = 2^{e₂} 3^{e₃} - 1` with `e₂ ≥ 2` and `e₃ ≥ 1`, `3x⁴ + 24x³ + 6x² - 1 = 0`
splits in `QuadExt (ZMod p)` into four distinct roots, two in `ZMod p` and two outside `ZMod p`. -/
theorem threeTorsion_six_two_in_base_two_out_sidh_prime {e₂ e₃ : ℕ}
    (he₂ : 2 ≤ e₂) (he₃ : 1 ≤ e₃) [Fact (Nat.Prime (2 ^ e₂ * 3 ^ e₃ - 1))] :
    ∃ (r₁ r₂ r₃ r₄ : QuadExt (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))),
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
      isBaseField r₁ ∧ isBaseField r₂ ∧ ¬ isBaseField r₃ ∧ ¬ isBaseField r₄ ∧
      ∀ x : QuadExt (ZMod (2 ^ e₂ * 3 ^ e₃ - 1)),
        threeTorsionEval (algebraMap (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))
          (QuadExt (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))) 6) x = 0 ↔
          x = r₁ ∨ x = r₂ ∨ x = r₃ ∨ x = r₄ :=
  threeTorsion_six_two_in_base_two_out_zmod (sidh_prime_mod_twelve he₂ he₃)

/-! ### Explicit supersingular counterexample for general $\mathbb{F}_p$-curves
(`README.md#formalization-notes`) -/

local instance instFactNatPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- `-1` is not a square in `ZMod 23` (an SIDH prime `23 = 2³ · 3 - 1`). -/
local instance instFactNotIsSquareNegOneZMod23 : Fact (¬ IsSquare (-1 : ZMod 23)) :=
  ⟨by decide⟩

/-- **Counterexample for general $\mathbb{F}_p$-Montgomery curves** (`experiments.tex`, lines
116–117): over the SIDH prime `p = 23 = 2³ · 3 - 1`, the Montgomery curve
`E : y² = x³ + 10x² + x` has `A = 10 ∈ 𝔽₂₃`, is elliptic with
`j(E) = 19 = j(y² = x³ + 6x² + x)` in `𝔽₂₃`, yet the exact order-`3` point
`P = (6 + 8i, 2 + 8i)` (`P + P = -P`, `P ≠ 0`, `x(P) = 6 + 8i ∈ 𝔽₂₃² \ 𝔽₂₃`) yields an
elliptic `3`-isogenous codomain curve `model 13 1` with `A' = 13 ∈ 𝔽₂₃`
(i.e. `A' ∈ 𝔽₂₃` even though `x(P) ∉ 𝔽₂₃`). -/
theorem xisog3Coeff_baseField_counterexample_mod23 :
    let A : ZMod 23 := 10
    let A' : ZMod 23 := 13
    let xK : QuadExt (ZMod 23) := ⟨6, 8⟩
    let yK : QuadExt (ZMod 23) := ⟨2, 8⟩
    ∃ (hEll10 : (model A 1).IsElliptic) (hEll6 : (model (6 : ZMod 23) 1).IsElliptic)
      (hns : (model (algebraMap (ZMod 23) (QuadExt (ZMod 23)) A) 1).toAffine.Nonsingular xK yK),
      @WeierstrassCurve.j (ZMod 23) _ (model A 1) hEll10 = 19 ∧
      @WeierstrassCurve.j (ZMod 23) _ (model A 1) hEll10 =
        @WeierstrassCurve.j (ZMod 23) _ (model (6 : ZMod 23) 1) hEll6 ∧
      (model A' 1).IsElliptic ∧
      Affine.Point.some xK yK hns + Affine.Point.some xK yK hns =
        -Affine.Point.some xK yK hns ∧
      threeTorsionEval (algebraMap (ZMod 23) (QuadExt (ZMod 23)) A) xK = 0 ∧
      ¬ isBaseField xK ∧
      xisog3Coeff (algebraMap (ZMod 23) (QuadExt (ZMod 23)) A) xK =
        algebraMap (ZMod 23) (QuadExt (ZMod 23)) A' ∧
      isBaseField (xisog3Coeff (algebraMap (ZMod 23) (QuadExt (ZMod 23)) A) xK) := by
  have hEll10 : (model (10 : ZMod 23) 1).IsElliptic := by
    rw [isElliptic_model_iff_ne_zero]
    decide
  have hEll6 : (model (6 : ZMod 23) 1).IsElliptic := by
    rw [isElliptic_model_iff_ne_zero]
    decide
  have hEll13 : (model (13 : ZMod 23) 1).IsElliptic := by
    rw [isElliptic_model_iff_ne_zero]
    decide
  have hj10 : @WeierstrassCurve.j (ZMod 23) _ (model (10 : ZMod 23) 1) hEll10 = 19 := by
    rw [@model_j_eq (ZMod 23) _ 10 1 hEll10, div_eq_iff (by decide : ((10 : ZMod 23) ^ 2 - 4) ≠ 0)]
    decide
  have hj6 : @WeierstrassCurve.j (ZMod 23) _ (model (6 : ZMod 23) 1) hEll6 = 19 := by
    rw [@model_j_eq (ZMod 23) _ 6 1 hEll6, div_eq_iff (by decide : ((6 : ZMod 23) ^ 2 - 4) ≠ 0)]
    decide
  have hns : (model (algebraMap (ZMod 23) (QuadExt (ZMod 23)) 10) 1).toAffine.Nonsingular
      (⟨6, 8⟩ : QuadExt (ZMod 23)) ⟨2, 8⟩ := by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    simp only [model_a₁, model_a₂, model_a₃, model_a₄, model_a₆,
      mul_one, one_pow, zero_mul, add_zero]
    refine ⟨?_, Or.inr ?_⟩
    · ext <;> decide
    · decide
  have hnot : ¬ isBaseField (⟨6, 8⟩ : QuadExt (ZMod 23)) := by
    rw [isBaseField_def]
    decide
  have hroot : threeTorsionEval (algebraMap (ZMod 23) (QuadExt (ZMod 23)) 10) ⟨6, 8⟩ = 0 := by
    rw [threeTorsionEval_def]
    ext <;> decide
  have hord3 :
      Affine.Point.some (⟨6, 8⟩ : QuadExt (ZMod 23)) ⟨2, 8⟩ hns +
        Affine.Point.some (⟨6, 8⟩ : QuadExt (ZMod 23)) ⟨2, 8⟩ hns =
      -Affine.Point.some (⟨6, 8⟩ : QuadExt (ZMod 23)) ⟨2, 8⟩ hns := by
    have h2 : (2 : QuadExt (ZMod 23)) ≠ 0 := by
      intro h0
      have hre : (2 : ZMod 23) = 0 := by simpa using congr_arg QuadraticAlgebra.re h0
      revert hre
      decide
    have hy0_ne : (⟨2, 8⟩ : QuadExt (ZMod 23)) ≠ 0 := by
      intro hy0
      have him : (8 : ZMod 23) = 0 := by simpa using congr_arg QuadraticAlgebra.im hy0
      revert him
      decide
    have hY_ne : (⟨2, 8⟩ : QuadExt (ZMod 23)) ≠
        (model (algebraMap (ZMod 23) (QuadExt (ZMod 23)) 10) 1).toAffine.negY ⟨6, 8⟩ ⟨2, 8⟩ := by
      simp only [Affine.negY, model_a₁, model_a₃, zero_mul, sub_zero]
      intro hy
      have h2y : 2 * (⟨2, 8⟩ : QuadExt (ZMod 23)) = 0 := by linear_combination hy
      exact hy0_ne ((mul_eq_zero.mp h2y).resolve_left h2)
    have hslope_def :
        (model (algebraMap (ZMod 23) (QuadExt (ZMod 23)) 10) 1).toAffine.slope
          (⟨6, 8⟩ : QuadExt (ZMod 23)) ⟨6, 8⟩ ⟨2, 8⟩ ⟨2, 8⟩ =
        (3 * (⟨6, 8⟩ : QuadExt (ZMod 23)) ^ 2 +
            2 * algebraMap (ZMod 23) (QuadExt (ZMod 23)) 10 * ⟨6, 8⟩ + 1) /
          (2 * (⟨2, 8⟩ : QuadExt (ZMod 23))) := by
      rw [Affine.slope_of_Y_ne rfl hY_ne]
      simp only [Affine.negY, model_a₁, model_a₂, model_a₃, model_a₄,
        mul_one, one_pow, zero_mul, sub_zero, sub_neg_eq_add, ← two_mul]
    have hxeq :
        (model (algebraMap (ZMod 23) (QuadExt (ZMod 23)) 10) 1).toAffine.addX
          ⟨6, 8⟩ ⟨6, 8⟩
          ((model (algebraMap (ZMod 23) (QuadExt (ZMod 23)) 10) 1).toAffine.slope
            ⟨6, 8⟩ ⟨6, 8⟩ ⟨2, 8⟩ ⟨2, 8⟩) =
        (⟨6, 8⟩ : QuadExt (ZMod 23)) := by
      rw [Affine.addX, hslope_def]
      simp only [model_a₁, model_a₂, zero_mul, mul_one, add_zero]
      have hden : 2 * (⟨2, 8⟩ : QuadExt (ZMod 23)) ≠ 0 := mul_ne_zero h2 hy0_ne
      rw [div_pow, sub_sub, sub_sub, sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero 2 hden)]
      ext <;> decide
    have hyeq :
        (model (algebraMap (ZMod 23) (QuadExt (ZMod 23)) 10) 1).toAffine.addY
          ⟨6, 8⟩ ⟨6, 8⟩ ⟨2, 8⟩
          ((model (algebraMap (ZMod 23) (QuadExt (ZMod 23)) 10) 1).toAffine.slope
            ⟨6, 8⟩ ⟨6, 8⟩ ⟨2, 8⟩ ⟨2, 8⟩) =
        (model (algebraMap (ZMod 23) (QuadExt (ZMod 23)) 10) 1).toAffine.negY ⟨6, 8⟩ ⟨2, 8⟩ := by
      rw [Affine.addY, Affine.negAddY, Affine.negY, hxeq]
      simp only [model_a₁, model_a₃, zero_mul, sub_zero, sub_self, mul_zero, zero_add]
      simp only [Affine.negY, model_a₁, model_a₃, zero_mul, sub_zero]
    have hadd_eq := Affine.Point.add_of_Y_ne (h₁ := hns) (h₂ := hns) hY_ne
    rw [hadd_eq, Affine.Point.neg_some]
    congr 1
  have hcod : xisog3Coeff (algebraMap (ZMod 23) (QuadExt (ZMod 23)) 10) ⟨6, 8⟩ =
      algebraMap (ZMod 23) (QuadExt (ZMod 23)) 13 := by
    rw [xisog3Coeff_def]
    ext <;> decide
  refine ⟨hEll10, hEll6, hns, hj10, hj10.trans hj6.symm, hEll13, hord3, hroot, hnot, hcod, ?_⟩
  rw [hcod]
  exact isBaseField_algebraMap 13

end BaseFieldCriterion

end Papers.arxiv_2202_04896
