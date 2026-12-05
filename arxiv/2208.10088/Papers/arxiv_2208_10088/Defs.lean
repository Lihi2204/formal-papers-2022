module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seiji Tomita, Oliver Couto, "Diophantine
   Equation $n(x^4+y^4)=z^4+w^4$", arXiv:2208.10088 (v1), https://arxiv.org/abs/2208.10088.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.EllipticCurve.QuarticModel
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Rat.Lemmas
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz

/-!
# Core Definitions and Arithmetic Bridges for $n(x^4 + y^4) = z^4 + w^4$

This module defines the Diophantine equation $n(x^4 + y^4) = z^4 + w^4$ over $\mathbb{Z}$ and
$\mathbb{Q}$, primitive integer quadruples, projective non-proportionality, clearing-denominator
bridges from infinite families of rational solutions to infinitely many primitive integer
solutions, and Nagell–Lutz infinite-order criteria for rational points on Weierstrass curves.

## Main declarations

- `Papers.arxiv_2208_10088.IsFourthPowerSumEq`,
  `Papers.arxiv_2208_10088.IsRationalFourthPowerSumEq`:
  the Diophantine equation $n(x^4 + y^4) = z^4 + w^4$ over $\mathbb{Z}$ and $\mathbb{Q}$.
- `Papers.arxiv_2208_10088.IsPrimitiveFourthPowerSol`,
  `Papers.arxiv_2208_10088.AreNonProportionalQuadruples`,
  `Papers.arxiv_2208_10088.HasInfinitelyManySolutions`:
  primitive nonzero integer solutions, projective non-proportionality, and infinitude of
  primitive integer solutions.
- `Papers.arxiv_2208_10088.hasInfinitelyManySolutions_of_infinite_rat_x_div_y`,
  `Papers.arxiv_2208_10088.hasInfinitelyManySolutions_of_infinite_rat_z_div_w`:
  bridges producing infinitely many primitive integer solutions from infinite rational families
  with distinct projective coordinate ratios.
- `Papers.arxiv_2208_10088.infinite_point_of_scaled_nsmul_x_not_isInteger`,
  `Papers.arxiv_2208_10088.infinite_point_short_of_nsmul_x_not_isInteger`:
  Nagell–Lutz non-torsion criteria over $\mathbb{Q}$ for general and short Weierstrass models.
- `Papers.arxiv_2208_10088.brahmagupta_identity`,
  `Papers.arxiv_2208_10088.isFourthPowerSumEq_cube_scaling`:
  Brahmagupta's two-square identity and the $n \mapsto n^3$ scaling identity.

## Source correspondence

* Section 2 (`main.tex`, line 47):
  Brahmagupta's identity (`brahmagupta_identity`).
* Section 7 (`main.tex`, lines 422–425):
  Scaling identity $n(x^4 + y^4) = z^4 + w^4 \implies (nx)^4 + (ny)^4 = n^3(z^4 + w^4)$
  (`isFourthPowerSumEq_cube_scaling`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for compiled statement discrepancies
in Sections 2, 3, 5, and 6.
-/

public section

namespace Papers.arxiv_2208_10088

open WeierstrassCurve

/-! ### Diophantine predicates and primitive solutions -/

/-- The integer Diophantine equation $n(x^4 + y^4) = z^4 + w^4$. -/
def IsFourthPowerSumEq (n x y z w : ℤ) : Prop :=
  n * (x ^ 4 + y ^ 4) = z ^ 4 + w ^ 4

/-- Unfolding lemma for `IsFourthPowerSumEq`. -/
theorem isFourthPowerSumEq_def (n x y z w : ℤ) :
    IsFourthPowerSumEq n x y z w ↔ n * (x ^ 4 + y ^ 4) = z ^ 4 + w ^ 4 :=
  Iff.rfl

/-- Simplification characterization of `IsFourthPowerSumEq`. -/
@[simp, grind =] theorem isFourthPowerSumEq_iff (n x y z w : ℤ) :
    IsFourthPowerSumEq n x y z w ↔ n * (x ^ 4 + y ^ 4) = z ^ 4 + w ^ 4 :=
  Iff.rfl

/-- The rational Diophantine equation $n(x^4 + y^4) = z^4 + w^4$. -/
def IsRationalFourthPowerSumEq (n x y z w : ℚ) : Prop :=
  n * (x ^ 4 + y ^ 4) = z ^ 4 + w ^ 4

/-- Unfolding lemma for `IsRationalFourthPowerSumEq`. -/
theorem isRationalFourthPowerSumEq_def (n x y z w : ℚ) :
    IsRationalFourthPowerSumEq n x y z w ↔ n * (x ^ 4 + y ^ 4) = z ^ 4 + w ^ 4 :=
  Iff.rfl

/-- Simplification characterization of `IsRationalFourthPowerSumEq`. -/
@[simp, grind =] theorem isRationalFourthPowerSumEq_iff (n x y z w : ℚ) :
    IsRationalFourthPowerSumEq n x y z w ↔ n * (x ^ 4 + y ^ 4) = z ^ 4 + w ^ 4 :=
  Iff.rfl

/-- A primitive nonzero integer solution $(x, y, z, w)$ of $n(x^4 + y^4) = z^4 + w^4$. -/
def IsPrimitiveFourthPowerSol (n x y z w : ℤ) : Prop :=
  IsFourthPowerSumEq n x y z w ∧
    (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧
    Nat.gcd (Nat.gcd x.natAbs y.natAbs) (Nat.gcd z.natAbs w.natAbs) = 1

/-- Unfolding lemma for `IsPrimitiveFourthPowerSol`. -/
theorem isPrimitiveFourthPowerSol_def (n x y z w : ℤ) :
    IsPrimitiveFourthPowerSol n x y z w ↔
      IsFourthPowerSumEq n x y z w ∧
        (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧
        Nat.gcd (Nat.gcd x.natAbs y.natAbs) (Nat.gcd z.natAbs w.natAbs) = 1 :=
  Iff.rfl

/-- Simplification characterization of `IsPrimitiveFourthPowerSol`. -/
@[simp, grind =] theorem isPrimitiveFourthPowerSol_iff (n x y z w : ℤ) :
    IsPrimitiveFourthPowerSol n x y z w ↔
      IsFourthPowerSumEq n x y z w ∧
        (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧
        Nat.gcd (Nat.gcd x.natAbs y.natAbs) (Nat.gcd z.natAbs w.natAbs) = 1 :=
  Iff.rfl

/-- Two quadruples in $\mathbb{Z}^4$ are projectively non-proportional if no nonzero integer
relation $a p = b q$ holds between them. -/
def AreNonProportionalQuadruples (p q : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ¬ ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
    a * p.1 = b * q.1 ∧ a * p.2.1 = b * q.2.1 ∧
    a * p.2.2.1 = b * q.2.2.1 ∧ a * p.2.2.2 = b * q.2.2.2

/-- Unfolding lemma for `AreNonProportionalQuadruples`. -/
theorem areNonProportionalQuadruples_def (p q : ℤ × ℤ × ℤ × ℤ) :
    AreNonProportionalQuadruples p q ↔
      ¬ ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
        a * p.1 = b * q.1 ∧ a * p.2.1 = b * q.2.1 ∧
        a * p.2.2.1 = b * q.2.2.1 ∧ a * p.2.2.2 = b * q.2.2.2 :=
  Iff.rfl

/-- The equation $n(x^4 + y^4) = z^4 + w^4$ admits infinitely many primitive nonzero integer
solutions. -/
def HasInfinitelyManySolutions (n : ℤ) : Prop :=
  {p : ℤ × ℤ × ℤ × ℤ | IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2}.Infinite

/-- Unfolding lemma for `HasInfinitelyManySolutions`. -/
theorem hasInfinitelyManySolutions_def (n : ℤ) :
    HasInfinitelyManySolutions n ↔
      {p : ℤ × ℤ × ℤ × ℤ | IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2}.Infinite :=
  Iff.rfl

/-- The sup-norm $\max(|x|, |y|, |z|, |w|)$ of an integer quadruple. -/
@[expose] def quadMaxNorm (p : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  max (max p.1.natAbs p.2.1.natAbs) (max p.2.2.1.natAbs p.2.2.2.natAbs)

/-- Unfolding lemma for `quadMaxNorm`. -/
theorem quadMaxNorm_def (p : ℤ × ℤ × ℤ × ℤ) :
    quadMaxNorm p = max (max p.1.natAbs p.2.1.natAbs) (max p.2.2.1.natAbs p.2.2.2.natAbs) :=
  rfl

private lemma nat_mul_max (k a b : ℕ) : k * max a b = max (k * a) (k * b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left k h)]
  · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left k h)]

/-- Two primitive nonzero integer quadruples with strictly different sup-norms cannot be
projectively proportional. -/
theorem areNonProportionalQuadruples_of_primitive_maxNorm_lt
    {n : ℤ} {p q : ℤ × ℤ × ℤ × ℤ}
    (hp : IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hq : IsPrimitiveFourthPowerSol n q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hlt : quadMaxNorm p < quadMaxNorm q) :
    AreNonProportionalQuadruples p q := by
  rintro ⟨a, b, hab, h1, h2, h3, h4⟩
  have h1' : a.natAbs * p.1.natAbs = b.natAbs * q.1.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs h1
  have h2' : a.natAbs * p.2.1.natAbs = b.natAbs * q.2.1.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs h2
  have h3' : a.natAbs * p.2.2.1.natAbs = b.natAbs * q.2.2.1.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs h3
  have h4' : a.natAbs * p.2.2.2.natAbs = b.natAbs * q.2.2.2.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs h4
  have hdvd_a : a.natAbs ∣ b.natAbs := by
    have hd1 : a.natAbs ∣ b.natAbs * q.1.natAbs := ⟨p.1.natAbs, h1'.symm⟩
    have hd2 : a.natAbs ∣ b.natAbs * q.2.1.natAbs := ⟨p.2.1.natAbs, h2'.symm⟩
    have hd3 : a.natAbs ∣ b.natAbs * q.2.2.1.natAbs := ⟨p.2.2.1.natAbs, h3'.symm⟩
    have hd4 : a.natAbs ∣ b.natAbs * q.2.2.2.natAbs := ⟨p.2.2.2.natAbs, h4'.symm⟩
    have hg : a.natAbs ∣ Nat.gcd (Nat.gcd (b.natAbs * q.1.natAbs) (b.natAbs * q.2.1.natAbs))
        (Nat.gcd (b.natAbs * q.2.2.1.natAbs) (b.natAbs * q.2.2.2.natAbs)) :=
      Nat.dvd_gcd (Nat.dvd_gcd hd1 hd2) (Nat.dvd_gcd hd3 hd4)
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left, hq.2.2, mul_one] at hg
    exact hg
  have hdvd_b : b.natAbs ∣ a.natAbs := by
    have hd1 : b.natAbs ∣ a.natAbs * p.1.natAbs := ⟨q.1.natAbs, h1'⟩
    have hd2 : b.natAbs ∣ a.natAbs * p.2.1.natAbs := ⟨q.2.1.natAbs, h2'⟩
    have hd3 : b.natAbs ∣ a.natAbs * p.2.2.1.natAbs := ⟨q.2.2.1.natAbs, h3'⟩
    have hd4 : b.natAbs ∣ a.natAbs * p.2.2.2.natAbs := ⟨q.2.2.2.natAbs, h4'⟩
    have hg : b.natAbs ∣ Nat.gcd (Nat.gcd (a.natAbs * p.1.natAbs) (a.natAbs * p.2.1.natAbs))
        (Nat.gcd (a.natAbs * p.2.2.1.natAbs) (a.natAbs * p.2.2.2.natAbs)) :=
      Nat.dvd_gcd (Nat.dvd_gcd hd1 hd2) (Nat.dvd_gcd hd3 hd4)
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left, hp.2.2, mul_one] at hg
    exact hg
  have hab_eq : a.natAbs = b.natAbs := Nat.dvd_antisymm hdvd_a hdvd_b
  have hb0 : b.natAbs ≠ 0 := by
    intro h0
    have ha0 : a.natAbs = 0 := hab_eq.trans h0
    rcases hab with ha | hb
    · exact ha (Int.natAbs_eq_zero.mp ha0)
    · exact hb (Int.natAbs_eq_zero.mp h0)
  have hmax : a.natAbs * quadMaxNorm p = b.natAbs * quadMaxNorm q := by
    simp only [quadMaxNorm_def, nat_mul_max, h1', h2', h3', h4']
  rw [hab_eq] at hmax
  exact absurd (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb0) hmax) (Nat.ne_of_lt hlt)

/-! ### Clearing denominators from rational solutions -/

/-- Clear denominators and divide by the greatest common divisor to turn any nonzero rational
solution of $n(x^4 + y^4) = z^4 + w^4$ into a primitive integer solution. -/
noncomputable def clearRationalQuad (q : ℚ × ℚ × ℚ × ℚ) : ℤ × ℤ × ℤ × ℤ :=
  let D : ℤ := (Nat.lcm (Nat.lcm q.1.den q.2.1.den) (Nat.lcm q.2.2.1.den q.2.2.2.den) : ℤ)
  let x₀ : ℤ := (q.1 * D).num
  let y₀ : ℤ := (q.2.1 * D).num
  let z₀ : ℤ := (q.2.2.1 * D).num
  let w₀ : ℤ := (q.2.2.2 * D).num
  let g : ℤ := (Nat.gcd (Nat.gcd x₀.natAbs y₀.natAbs) (Nat.gcd z₀.natAbs w₀.natAbs) : ℤ)
  (x₀ / g, y₀ / g, z₀ / g, w₀ / g)

private lemma mul_lcm_den_isInt (r : ℚ) (M : ℕ) (hdvd : r.den ∣ M) :
    ((r * (M : ℚ)).num : ℚ) = r * (M : ℚ) := by
  obtain ⟨k, hk⟩ := hdvd
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hval : r * (M : ℚ) = ((r.num * (k : ℤ) : ℤ) : ℚ) := by
    calc
      r * (M : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * ((r.den : ℚ) * (k : ℚ)) := by
        rw [Rat.num_div_den, hk]; push_cast; ring1
      _ = ((r.num * (k : ℤ) : ℤ) : ℚ) := by
        field_simp; push_cast; ring1
  rw [hval, Rat.num_intCast]

/-- `clearRationalQuad` turns a nonzero rational solution of $n(x^4 + y^4) = z^4 + w^4$ into a
primitive integer solution whose cross-ratios agree with those of the rational input. -/
theorem clearRationalQuad_spec {n : ℤ} {q : ℚ × ℚ × ℚ × ℚ}
    (hsol : IsRationalFourthPowerSumEq (n : ℚ) q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hne : q.1 ≠ 0 ∨ q.2.1 ≠ 0 ∨ q.2.2.1 ≠ 0 ∨ q.2.2.2 ≠ 0) :
    let p := clearRationalQuad q
    IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      (p.1 : ℚ) * q.2.1 = (p.2.1 : ℚ) * q.1 ∧
      (p.2.2.1 : ℚ) * q.2.2.2 = (p.2.2.2 : ℚ) * q.2.2.1 := by
  dsimp only [clearRationalQuad]
  set M : ℕ := Nat.lcm (Nat.lcm q.1.den q.2.1.den) (Nat.lcm q.2.2.1.den q.2.2.2.den)
  have hM_pos : 0 < M := Nat.lcm_pos
    (Nat.lcm_pos (Rat.den_pos _) (Rat.den_pos _))
    (Nat.lcm_pos (Rat.den_pos _) (Rat.den_pos _))
  have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
  set x₀ : ℤ := (q.1 * (M : ℤ)).num
  set y₀ : ℤ := (q.2.1 * (M : ℤ)).num
  set z₀ : ℤ := (q.2.2.1 * (M : ℤ)).num
  set w₀ : ℤ := (q.2.2.2 * (M : ℤ)).num
  have hx₀ : (x₀ : ℚ) = q.1 * (M : ℚ) := by
    simpa [x₀] using mul_lcm_den_isInt q.1 M
      ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
  have hy₀ : (y₀ : ℚ) = q.2.1 * (M : ℚ) := by
    simpa [y₀] using mul_lcm_den_isInt q.2.1 M
      ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))
  have hz₀ : (z₀ : ℚ) = q.2.2.1 * (M : ℚ) := by
    simpa [z₀] using mul_lcm_den_isInt q.2.2.1 M
      ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))
  have hw₀ : (w₀ : ℚ) = q.2.2.2 * (M : ℚ) := by
    simpa [w₀] using mul_lcm_den_isInt q.2.2.2 M
      ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))
  have hne₀ : x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ z₀ ≠ 0 ∨ w₀ ≠ 0 := by
    rcases hne with h | h | h | h
    · left; intro h0; apply mul_ne_zero h hM_ne
      rw [← hx₀, h0, Int.cast_zero]
    · right; left; intro h0; apply mul_ne_zero h hM_ne
      rw [← hy₀, h0, Int.cast_zero]
    · right; right; left; intro h0; apply mul_ne_zero h hM_ne
      rw [← hz₀, h0, Int.cast_zero]
    · right; right; right; intro h0; apply mul_ne_zero h hM_ne
      rw [← hw₀, h0, Int.cast_zero]
  set gN : ℕ := Nat.gcd (Nat.gcd x₀.natAbs y₀.natAbs) (Nat.gcd z₀.natAbs w₀.natAbs)
  have hgN_pos : 0 < gN := by
    refine Nat.pos_of_ne_zero fun hg0 ↦ ?_
    have h12 : Nat.gcd x₀.natAbs y₀.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
    have h34 : Nat.gcd z₀.natAbs w₀.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).2
    rcases hne₀ with h | h | h | h
    · exact h (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h12).1)
    · exact h (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h12).2)
    · exact h (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h34).1)
    · exact h (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h34).2)
  set g : ℤ := (gN : ℤ)
  have hg_ne : g ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hgN_pos)
  have hg_dvd_x : g ∣ x₀ := Int.ofNat_dvd_left.mpr
    ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have hg_dvd_y : g ∣ y₀ := Int.ofNat_dvd_left.mpr
    ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have hg_dvd_z : g ∣ z₀ := Int.ofNat_dvd_left.mpr
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hg_dvd_w : g ∣ w₀ := Int.ofNat_dvd_left.mpr
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have hmul_x : x₀ / g * g = x₀ := Int.ediv_mul_cancel hg_dvd_x
  have hmul_y : y₀ / g * g = y₀ := Int.ediv_mul_cancel hg_dvd_y
  have hmul_z : z₀ / g * g = z₀ := Int.ediv_mul_cancel hg_dvd_z
  have hmul_w : w₀ / g * g = w₀ := Int.ediv_mul_cancel hg_dvd_w
  have heq₀ : IsFourthPowerSumEq n x₀ y₀ z₀ w₀ := by
    rw [isFourthPowerSumEq_iff]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hx₀, hy₀, hz₀, hw₀]
    rw [isRationalFourthPowerSumEq_iff] at hsol
    calc
      (n : ℚ) * ((q.1 * (M : ℚ)) ^ 4 + (q.2.1 * (M : ℚ)) ^ 4)
        = ((n : ℚ) * (q.1 ^ 4 + q.2.1 ^ 4)) * (M : ℚ) ^ 4 := by ring1
      _ = (q.2.2.1 ^ 4 + q.2.2.2 ^ 4) * (M : ℚ) ^ 4 := by rw [hsol]
      _ = (q.2.2.1 * (M : ℚ)) ^ 4 + (q.2.2.2 * (M : ℚ)) ^ 4 := by ring1
  have heq : IsFourthPowerSumEq n (x₀ / g) (y₀ / g) (z₀ / g) (w₀ / g) := by
    rw [isFourthPowerSumEq_iff] at heq₀ ⊢
    apply mul_right_cancel₀ (pow_ne_zero 4 hg_ne)
    calc
      n * ((x₀ / g) ^ 4 + (y₀ / g) ^ 4) * g ^ 4
        = n * ((x₀ / g * g) ^ 4 + (y₀ / g * g) ^ 4) := by ring1
      _ = n * (x₀ ^ 4 + y₀ ^ 4) := by rw [hmul_x, hmul_y]
      _ = z₀ ^ 4 + w₀ ^ 4 := heq₀
      _ = (z₀ / g * g) ^ 4 + (w₀ / g * g) ^ 4 := by rw [hmul_z, hmul_w]
      _ = ((z₀ / g) ^ 4 + (w₀ / g) ^ 4) * g ^ 4 := by ring1
  have hne_red : x₀ / g ≠ 0 ∨ y₀ / g ≠ 0 ∨ z₀ / g ≠ 0 ∨ w₀ / g ≠ 0 := by
    rcases hne₀ with h | h | h | h
    · left; intro h0; exact h (by rw [← hmul_x, h0, zero_mul])
    · right; left; intro h0; exact h (by rw [← hmul_y, h0, zero_mul])
    · right; right; left; intro h0; exact h (by rw [← hmul_z, h0, zero_mul])
    · right; right; right; intro h0; exact h (by rw [← hmul_w, h0, zero_mul])
  have hprim : Nat.gcd (Nat.gcd (x₀ / g).natAbs (y₀ / g).natAbs)
      (Nat.gcd (z₀ / g).natAbs (w₀ / g).natAbs) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hgN_pos
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, mul_one]
    have hg_abs : g.natAbs = gN := Int.natAbs_natCast gN
    have hx_abs : gN * (x₀ / g).natAbs = x₀.natAbs := by
      have h := congrArg Int.natAbs hmul_x
      rwa [Int.natAbs_mul, hg_abs, mul_comm] at h
    have hy_abs : gN * (y₀ / g).natAbs = y₀.natAbs := by
      have h := congrArg Int.natAbs hmul_y
      rwa [Int.natAbs_mul, hg_abs, mul_comm] at h
    have hz_abs : gN * (z₀ / g).natAbs = z₀.natAbs := by
      have h := congrArg Int.natAbs hmul_z
      rwa [Int.natAbs_mul, hg_abs, mul_comm] at h
    have hw_abs : gN * (w₀ / g).natAbs = w₀.natAbs := by
      have h := congrArg Int.natAbs hmul_w
      rwa [Int.natAbs_mul, hg_abs, mul_comm] at h
    rw [hx_abs, hy_abs, hz_abs, hw_abs]
  have hg_q : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hg_ne
  have hcross1 : ((x₀ / g : ℤ) : ℚ) * q.2.1 = ((y₀ / g : ℤ) : ℚ) * q.1 := by
    apply mul_right_cancel₀ (mul_ne_zero hg_q hM_ne)
    have hxq : ((x₀ / g : ℤ) : ℚ) * (g : ℚ) = (x₀ : ℚ) := by exact_mod_cast hmul_x
    have hyq : ((y₀ / g : ℤ) : ℚ) * (g : ℚ) = (y₀ : ℚ) := by exact_mod_cast hmul_y
    calc
      ((x₀ / g : ℤ) : ℚ) * q.2.1 * ((g : ℚ) * (M : ℚ))
        = (((x₀ / g : ℤ) : ℚ) * (g : ℚ)) * (q.2.1 * (M : ℚ)) := by ring1
      _ = (x₀ : ℚ) * (y₀ : ℚ) := by rw [hxq, hy₀]
      _ = (((y₀ / g : ℤ) : ℚ) * (g : ℚ)) * (q.1 * (M : ℚ)) := by rw [hyq, hx₀]; ring1
      _ = ((y₀ / g : ℤ) : ℚ) * q.1 * ((g : ℚ) * (M : ℚ)) := by ring1
  have hcross2 : ((z₀ / g : ℤ) : ℚ) * q.2.2.2 = ((w₀ / g : ℤ) : ℚ) * q.2.2.1 := by
    apply mul_right_cancel₀ (mul_ne_zero hg_q hM_ne)
    have hzq : ((z₀ / g : ℤ) : ℚ) * (g : ℚ) = (z₀ : ℚ) := by exact_mod_cast hmul_z
    have hwq : ((w₀ / g : ℤ) : ℚ) * (g : ℚ) = (w₀ : ℚ) := by exact_mod_cast hmul_w
    calc
      ((z₀ / g : ℤ) : ℚ) * q.2.2.2 * ((g : ℚ) * (M : ℚ))
        = (((z₀ / g : ℤ) : ℚ) * (g : ℚ)) * (q.2.2.2 * (M : ℚ)) := by ring1
      _ = (z₀ : ℚ) * (w₀ : ℚ) := by rw [hzq, hw₀]
      _ = (((w₀ / g : ℤ) : ℚ) * (g : ℚ)) * (q.2.2.1 * (M : ℚ)) := by rw [hwq, hz₀]; ring1
      _ = ((w₀ / g : ℤ) : ℚ) * q.2.2.1 * ((g : ℚ) * (M : ℚ)) := by ring1
  exact ⟨⟨heq, hne_red, hprim⟩, hcross1, hcross2⟩

/-- If an infinite set $S \subseteq \mathbb{Q}^4$ consists of rational solutions of
$n(x^4 + y^4) = z^4 + w^4$ with $y \neq 0$ and the ratio map $q \mapsto q_1 / q_2$ has finite
fibers on $S$, then $n(x^4 + y^4) = z^4 + w^4$ has infinitely many primitive integer solutions. -/
theorem hasInfinitelyManySolutions_of_infinite_rat_x_div_y {n : ℤ} {S : Set (ℚ × ℚ × ℚ × ℚ)}
    (hS : S.Infinite)
    (hsol : ∀ q ∈ S, IsRationalFourthPowerSumEq (n : ℚ) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.2.1 ≠ 0)
    (hfin : ∀ r : ℚ, {q ∈ S | q.1 / q.2.1 = r}.Finite) :
    HasInfinitelyManySolutions n := by
  rw [hasInfinitelyManySolutions_def]
  have hmaps : Set.MapsTo clearRationalQuad S
      {p : ℤ × ℤ × ℤ × ℤ | IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2} := by
    intro q hq
    obtain ⟨heq, hy⟩ := hsol q hq
    exact (clearRationalQuad_spec heq (Or.inr (Or.inl hy))).1
  have himg_inf : (clearRationalQuad '' S).Infinite := by
    intro himg_fin
    apply hS
    refine Set.Finite.of_finite_fibers clearRationalQuad himg_fin ?_
    rintro p ⟨q₀, hq₀S, rfl⟩
    set p₀ := clearRationalQuad q₀
    by_cases hp2 : p₀.2.1 = 0
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro q ⟨hqS, hqp⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hqp
      obtain ⟨heq, hy⟩ := hsol q hqS
      have hcr := (clearRationalQuad_spec heq (Or.inr (Or.inl hy))).2.1
      rw [hqp, hp2, Int.cast_zero, zero_mul] at hcr
      rcases mul_eq_zero.mp hcr with hp1 | hq1
      · have hp1' : p₀.1 = 0 := Int.cast_eq_zero.mp hp1
        have hprim := (clearRationalQuad_spec heq (Or.inr (Or.inl hy))).1
        rw [hqp, hp1', hp2] at hprim
        rcases hprim.2.1 with h1 | h2 | hz | hw
        · exact h1 rfl
        · exact h2 rfl
        · have heq' := hprim.1
          rw [isFourthPowerSumEq_iff] at heq'
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
            mul_zero] at heq'
          have hz4 : 0 ≤ p₀.2.2.1 ^ 4 := by positivity
          have hw4 : 0 ≤ p₀.2.2.2 ^ 4 := by positivity
          exact hz ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith))
        · have heq' := hprim.1
          rw [isFourthPowerSumEq_iff] at heq'
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
            mul_zero] at heq'
          have hz4 : 0 ≤ p₀.2.2.1 ^ 4 := by positivity
          have hw4 : 0 ≤ p₀.2.2.2 ^ 4 := by positivity
          exact hw ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith))
      · exact hy hq1
    · refine (hfin ((p₀.1 : ℚ) / (p₀.2.1 : ℚ))).subset ?_
      rintro q ⟨hqS, hqp⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hqp
      refine ⟨hqS, ?_⟩
      obtain ⟨heq, hy⟩ := hsol q hqS
      have hcr := (clearRationalQuad_spec heq (Or.inr (Or.inl hy))).2.1
      rw [hqp] at hcr
      have hp2q : (p₀.2.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp2
      rw [div_eq_div_iff hy hp2q]
      linear_combination -hcr
  exact himg_inf.mono hmaps.image_subset

/-- Symmetric denominator-clearing bridge using the ratio $q_3 / q_4$ when $q_4 \neq 0$. -/
theorem hasInfinitelyManySolutions_of_infinite_rat_z_div_w {n : ℤ} {S : Set (ℚ × ℚ × ℚ × ℚ)}
    (hS : S.Infinite)
    (hsol : ∀ q ∈ S, IsRationalFourthPowerSumEq (n : ℚ) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.2.2.2 ≠ 0)
    (hfin : ∀ r : ℚ, {q ∈ S | q.2.2.1 / q.2.2.2 = r}.Finite) :
    HasInfinitelyManySolutions n := by
  rw [hasInfinitelyManySolutions_def]
  have hmaps : Set.MapsTo clearRationalQuad S
      {p : ℤ × ℤ × ℤ × ℤ | IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2} := by
    intro q hq
    obtain ⟨heq, hw⟩ := hsol q hq
    exact (clearRationalQuad_spec heq (Or.inr (Or.inr (Or.inr hw)))).1
  have himg_inf : (clearRationalQuad '' S).Infinite := by
    intro himg_fin
    apply hS
    refine Set.Finite.of_finite_fibers clearRationalQuad himg_fin ?_
    rintro p ⟨q₀, hq₀S, rfl⟩
    set p₀ := clearRationalQuad q₀
    by_cases hp4 : p₀.2.2.2 = 0
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro q ⟨hqS, hqp⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hqp
      obtain ⟨heq, hw⟩ := hsol q hqS
      have hcr := (clearRationalQuad_spec heq (Or.inr (Or.inr (Or.inr hw)))).2.2
      rw [hqp, hp4, Int.cast_zero, zero_mul] at hcr
      rcases mul_eq_zero.mp hcr with hp3 | hq4
      · have hp3' : p₀.2.2.1 = 0 := Int.cast_eq_zero.mp hp3
        have hprim := (clearRationalQuad_spec heq (Or.inr (Or.inr (Or.inr hw)))).1
        rw [hqp, hp3', hp4] at hprim
        have heq' := hprim.1
        rw [isFourthPowerSumEq_iff] at heq'
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at heq'
        have hn0 : n ≠ 0 := by
          intro hn0
          rw [hn0] at hsol
          obtain ⟨heq0, hw0⟩ := hsol q hqS
          rw [isRationalFourthPowerSumEq_iff, Int.cast_zero, zero_mul] at heq0
          have hq3 : 0 ≤ q.2.2.1 ^ 4 := by positivity
          have hq4 : 0 ≤ q.2.2.2 ^ 4 := by positivity
          exact hw0 ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith))
        have hxy0 : p₀.1 ^ 4 + p₀.2.1 ^ 4 = 0 :=
          (mul_eq_zero.mp heq').resolve_left hn0
        have hx4 : 0 ≤ p₀.1 ^ 4 := by positivity
        have hy4 : 0 ≤ p₀.2.1 ^ 4 := by positivity
        have hx0 : p₀.1 = 0 := (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith)
        have hy0 : p₀.2.1 = 0 := (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith)
        rcases hprim.2.1 with h | h | h | h
        · exact h hx0
        · exact h hy0
        · exact h rfl
        · exact h rfl
      · exact hw hq4
    · refine (hfin ((p₀.2.2.1 : ℚ) / (p₀.2.2.2 : ℚ))).subset ?_
      rintro q ⟨hqS, hqp⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hqp
      refine ⟨hqS, ?_⟩
      obtain ⟨heq, hw⟩ := hsol q hqS
      have hcr := (clearRationalQuad_spec heq (Or.inr (Or.inr (Or.inr hw)))).2.2
      rw [hqp] at hcr
      have hp4q : (p₀.2.2.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp4
      rw [div_eq_div_iff hw hp4q]
      linear_combination -hcr
  exact himg_inf.mono hmaps.image_subset

/-! ### Nagell–Lutz infinite-order criteria over $\mathbb{Q}$ -/

private lemma infinite_of_not_finAddOrder {G : Type*} [AddCommGroup G] {P : G}
    (hP : ¬ IsOfFinAddOrder P) : Infinite G := by
  have hinj : Function.Injective (fun n : ℕ ↦ n • P) :=
    injective_nsmul_iff_not_isOfFinAddOrder.mpr hP
  exact Infinite.of_injective (fun n : ℕ ↦ n • P) hinj

private lemma isOfFinAddOrder_map_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) {a : A} (ha : IsOfFinAddOrder a) : IsOfFinAddOrder (e a) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at ha ⊢
  obtain ⟨n, hn, hna⟩ := ha
  exact ⟨n, hn, by rw [← map_nsmul, hna, map_zero]⟩

/-- Nagell–Lutz infinite-order criterion on an integral Weierstrass curve $W_0$ over $\mathbb{Z}$:
if a rational point $Q = (x, y)$ has $4x \notin \mathbb{Z}$, then $Q$ is not a torsion point. -/
theorem not_isOfFinAddOrder_int_of_four_mul_x_not_isInteger (W₀ : WeierstrassCurve ℤ)
    {x y : ℚ} (hns : (W₀.baseChange ℚ).toAffine.Nonsingular x y)
    (hx4 : ¬ IsLocalization.IsInteger ℤ (4 * x)) :
    ¬ IsOfFinAddOrder (Affine.Point.some x y hns) := by
  intro htor
  rcases WeierstrassCurve.isInteger_or_order_two_of_torsion_rat hns htor with
    ⟨⟨z, hz⟩, _⟩ | ⟨_, hx4', _⟩
  · apply hx4
    refine ⟨4 * z, ?_⟩
    have hz' : (z : ℚ) = x := by simpa using hz
    simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat, hz']
  · exact hx4 hx4'

/-- Scaled Nagell–Lutz infinite-order criterion: if $W$ over $\mathbb{Q}$ satisfies
`VariableChange.mk v 0 0 0 • (W₀.baseChange ℚ) = W` for an integral Weierstrass curve $W_0$ over
$\mathbb{Z}$ and $v \in \mathbb{Q}^\times$ (so $(x', y') \mapsto (v^2 x', v^3 y')$ maps
$W(\mathbb{Q})$ to $W_0(\mathbb{Q})$), and some multiple $k \cdot P = (x', y')$ satisfies
$4 v^2 x' \notin \mathbb{Z}$, then $P$ has infinite order and $W(\mathbb{Q})$ is infinite. -/
theorem infinite_point_of_scaled_nsmul_x_not_isInteger (W : WeierstrassCurve ℚ)
    (W₀ : WeierstrassCurve ℤ) (v : ℚˣ)
    (hmodel : VariableChange.mk v 0 0 0 • (W₀.baseChange ℚ) = W)
    (P : W.toAffine.Point) (k : ℕ) {x' y' : ℚ}
    (hns' : W.toAffine.Nonsingular x' y')
    (hkP : k • P = Affine.Point.some x' y' hns')
    (hx4 : ¬ IsLocalization.IsInteger ℤ (4 * ((v : ℚ) ^ 2 * x'))) :
    ¬ IsOfFinAddOrder P ∧ Infinite W.toAffine.Point := by
  classical
  cases hmodel
  let C : VariableChange ℚ := VariableChange.mk v 0 0 0
  let φ : (C • W₀.baseChange ℚ).toAffine.Point ≃+ (W₀.baseChange ℚ).toAffine.Point :=
    Affine.Point.addEquivVariableChange (W₀.baseChange ℚ) C
  have hnot_tor_k : ¬ IsOfFinAddOrder (k • P) := by
    intro htor_k
    have htor₀ : IsOfFinAddOrder (φ (k • P)) := isOfFinAddOrder_map_addEquiv φ htor_k
    rw [hkP, Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some]
      at htor₀
    have hx_simp : (C.u : ℚ) ^ 2 * x' + C.r = (v : ℚ) ^ 2 * x' := add_zero _
    exact not_isOfFinAddOrder_int_of_four_mul_x_not_isInteger W₀ _
      (by rwa [hx_simp]) htor₀
  have hnot_tor : ¬ IsOfFinAddOrder P := by
    intro htor
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at htor
    obtain ⟨m, hm, hmP⟩ := htor
    apply hnot_tor_k
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨m, hm, by rw [← mul_nsmul, mul_comm, mul_nsmul, hmP, nsmul_zero]⟩
  exact ⟨hnot_tor, infinite_of_not_finAddOrder hnot_tor⟩

/-- Short-model Nagell–Lutz infinite-order criterion: on an integral short Weierstrass curve
$y^2 = x^3 + A x + B$ ($A, B \in \mathbb{Z}$), if a multiple $k \cdot P$ has a non-integral
$x$-coordinate, then $P$ has infinite order and the rational point group is infinite. -/
theorem infinite_point_short_of_nsmul_x_not_isInteger (A B : ℤ)
    (P : ((shortCurve A B).baseChange ℚ).toAffine.Point) (k : ℕ) {x' y' : ℚ}
    (hns' : ((shortCurve A B).baseChange ℚ).toAffine.Nonsingular x' y')
    (hkP : k • P = Affine.Point.some x' y' hns')
    (hx : ¬ IsLocalization.IsInteger ℤ x') :
    ¬ IsOfFinAddOrder P ∧ Infinite ((shortCurve A B).baseChange ℚ).toAffine.Point := by
  have hnot_tor_k : ¬ IsOfFinAddOrder (k • P) := by
    intro htor_k
    rw [hkP] at htor_k
    obtain ⟨x₀, _, hx₀, _, _⟩ := WeierstrassCurve.lutz_nagell A B hns' htor_k
    exact hx ⟨x₀, by simpa using hx₀⟩
  have hnot_tor : ¬ IsOfFinAddOrder P := by
    intro htor
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at htor
    obtain ⟨m, hm, hmP⟩ := htor
    apply hnot_tor_k
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨m, hm, by rw [← mul_nsmul, mul_comm, mul_nsmul, hmP, nsmul_zero]⟩
  exact ⟨hnot_tor, infinite_of_not_finAddOrder hnot_tor⟩

/-! ### Brahmagupta's identity and scaling remark -/

/-- Brahmagupta's two-square identity
$(A^2 + B^2)(C^2 + D^2) = (AC + BD)^2 + (AD - BC)^2$. -/
theorem brahmagupta_identity {R : Type*} [CommRing R] (A B C D : R) :
    (A ^ 2 + B ^ 2) * (C ^ 2 + D ^ 2) = (A * C + B * D) ^ 2 + (A * D - B * C) ^ 2 := by
  ring1

/-- The $n \mapsto n^3$ scaling identity:
if $n(x^4 + y^4) = z^4 + w^4$, then $n^3(z^4 + w^4) = (nx)^4 + (ny)^4$. -/
theorem isFourthPowerSumEq_cube_scaling {n x y z w : ℤ}
    (h : IsFourthPowerSumEq n x y z w) :
    IsFourthPowerSumEq (n ^ 3) z w (n * x) (n * y) := by
  rw [isFourthPowerSumEq_iff] at h ⊢
  calc
    n ^ 3 * (z ^ 4 + w ^ 4) = n ^ 3 * (n * (x ^ 4 + y ^ 4)) := by rw [h]
    _ = (n * x) ^ 4 + (n * y) ^ 4 := by ring1

end Papers.arxiv_2208_10088
