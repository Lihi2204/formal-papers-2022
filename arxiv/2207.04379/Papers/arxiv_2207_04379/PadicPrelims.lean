module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, I. A. Sattarov, and
   A. M. Tukhtabaev, "Periodic points of a p-adic operator and their p-adic Gibbs measures",
   arXiv:2207.04379 (v1), https://arxiv.org/abs/2207.04379. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import PaperLib.NumberTheory.Padics.LaurentDigits
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# $p$-adic Preliminaries: Ultrametric Relations, Canonical Digits, and Quadratic Equations

This module formalizes §2.1 and §2.2 of `arXiv:2207.04379v1`:

1. **Ultrametric norm and $O[\cdot]$ / $o[\cdot]$ relations on $\mathbb{Q}_p$** (§2.1):
   strong triangle equalities (`norm_add_eq_max_of_ne`, `norm_sub_eq_max_of_ne`), the equal-norm
   bound (`norm_sub_le_of_eq`), the $O[\cdot]$ and $o[\cdot]$ relations (`IsBigO`, `IsLittleO`),
   symmetry (`isBigO_comm`), and the benchmark relations for $x = 1 - p + p^2$.
2. **Canonical unit part and base-$p$ digits on $\mathbb{Q}_p$** (§2.1):
   `unitPartUnits`, `unitPart`, the factorization $x = p^{v_p(x)} u(x)$, base-$p$ digits
   `canonicalDigit`, and the canonical series expansion
   $x = p^{v_p(x)} \sum_{j=0}^{\infty} x_j p^j$.
3. **Solvability and root count of $x^2 = a$ in $\mathbb{Q}_p$** (§2.2):
   Legendre symbol dichotomy (`legendreSym_canonicalDigit_zero_eq_one_or_neg_one`), the uniform
   solvability criterion (`exists_sq_eq_iff`), its odd-prime Legendre symbol form
   (`exists_sq_eq_iff_legendreSym`), its dyadic form (`exists_sq_eq_two_iff`), and the exact
   solution count (`natCard_sq_eq`).

## Main declarations

- `Papers.arxiv_2207_04379.norm_add_eq_max_of_ne`,
  `Papers.arxiv_2207_04379.norm_sub_eq_max_of_ne`,
  `Papers.arxiv_2207_04379.norm_sub_le_of_eq`, `Papers.arxiv_2207_04379.IsBigO`,
  `Papers.arxiv_2207_04379.IsLittleO`, `Papers.arxiv_2207_04379.isBigO_comm`.
- `Papers.arxiv_2207_04379.unitPartUnits`, `Papers.arxiv_2207_04379.unitPart`,
  `Papers.arxiv_2207_04379.eq_zpow_valuation_mul_unitPart`,
  `Papers.arxiv_2207_04379.canonicalDigit`,
  `Papers.arxiv_2207_04379.eq_zpow_valuation_mul_tsum_canonicalDigit`.
- `Papers.arxiv_2207_04379.exists_sq_eq_iff`,
  `Papers.arxiv_2207_04379.exists_sq_eq_iff_legendreSym`,
  `Papers.arxiv_2207_04379.exists_sq_eq_two_iff`, `Papers.arxiv_2207_04379.natCard_sq_eq`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §2.1 (lines 158–184): `norm_add_eq_max_of_ne`, `norm_sub_eq_max_of_ne`,
    `norm_sub_le_of_eq`, `unitPart`, `unitPartUnits`, `canonicalDigit`,
    `eq_zpow_valuation_mul_tsum_canonicalDigit`, `IsBigO`, `IsLittleO`, `isBigO_comm`,
    `isBigO_one_sub_p_add_sq`, `isLittleO_one_sub_p_add_sq_sub_one`,
    `isLittleO_one_sub_p_add_sq_sub_one_add_p`.
  - §2.2, `\label{SL}` and Lemma 1 (`\label{lemmax2=a}`, lines 186–206):
    `legendreSym_canonicalDigit_zero_eq_one_or_neg_one`, `exists_sq_eq_iff`,
    `exists_sq_eq_iff_legendreSym`, `exists_sq_eq_two_iff`, `natCard_sq_eq`.

## Source formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_04379

/-! ### Ultrametric norm and $O[\cdot]$ / $o[\cdot]$ relations -/

section UltrametricNorm

variable {p : ℕ} [hp : Fact p.Prime]

/-- Strong triangle equality for addition on $\mathbb{Q}_p$: when $|x|_p \neq |y|_p$, the $p$-adic
norm of $x + y$ equals $\max(|x|_p, |y|_p)$. -/
theorem norm_add_eq_max_of_ne {x y : ℚ_[p]} (h : ‖x‖ ≠ ‖y‖) :
    ‖x + y‖ = max ‖x‖ ‖y‖ :=
  Padic.add_eq_max_of_ne h

/-- Strong triangle equality for subtraction on $\mathbb{Q}_p$: when $|x|_p \neq |y|_p$, the
$p$-adic norm of $x - y$ equals $\max(|x|_p, |y|_p)$. -/
theorem norm_sub_eq_max_of_ne {x y : ℚ_[p]} (h : ‖x‖ ≠ ‖y‖) :
    ‖x - y‖ = max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by rwa [norm_neg]), norm_neg]

/-- Ultrametric difference bound on $\mathbb{Q}_p$: when $|x|_p = |y|_p$, the $p$-adic norm of
$x - y$ is at most $|x|_p$. -/
theorem norm_sub_le_of_eq {x y : ℚ_[p]} (h : ‖x‖ = ‖y‖) :
    ‖x - y‖ ≤ ‖x‖ := by
  rw [sub_eq_add_neg]
  exact (Padic.nonarchimedean x (-y)).trans (by rw [norm_neg, ← h, max_self])

/-- Equal-$p$-adic-norm relation $y = O[x]$ on $\mathbb{Q}_p$, meaning $|y|_p = |x|_p$. -/
def IsBigO (y x : ℚ_[p]) : Prop :=
  ‖y‖ = ‖x‖

/-- Definitional unfolding of `IsBigO`. -/
theorem isBigO_def (y x : ℚ_[p]) : IsBigO y x ↔ ‖y‖ = ‖x‖ := by rfl

@[simp, grind =]
theorem isBigO_iff {y x : ℚ_[p]} : IsBigO y x ↔ ‖y‖ = ‖x‖ := by rfl

/-- Symmetry of the $p$-adic $O[\cdot]$ relation: $y = O[x]$ if and only if $x = O[y]$. -/
theorem isBigO_comm {y x : ℚ_[p]} : IsBigO y x ↔ IsBigO x y := by
  simp [eq_comm]

/-- Strict-smaller-$p$-adic-norm relation $y = o[x]$ on $\mathbb{Q}_p$, meaning $|y|_p < |x|_p$. -/
def IsLittleO (y x : ℚ_[p]) : Prop :=
  ‖y‖ < ‖x‖

/-- Definitional unfolding of `IsLittleO`. -/
theorem isLittleO_def (y x : ℚ_[p]) : IsLittleO y x ↔ ‖y‖ < ‖x‖ := by rfl

@[simp, grind =]
theorem isLittleO_iff {y x : ℚ_[p]} : IsLittleO y x ↔ ‖y‖ < ‖x‖ := by rfl

/-- Adding a term $y = o[x]$ of strictly smaller $p$-adic norm preserves the norm of $x$, so
$x + y = O[x]$. -/
theorem isBigO_add_of_isLittleO {x y : ℚ_[p]} (h : IsLittleO y x) :
    IsBigO (x + y) x := by
  rw [isBigO_iff, norm_add_eq_max_of_ne h.ne', max_eq_left h.le]

/-- Adding $x$ on the right to a term $y = o[x]$ gives $y + x = O[x]$. -/
theorem isBigO_add_left_of_isLittleO {x y : ℚ_[p]} (h : IsLittleO y x) :
    IsBigO (y + x) x := by
  rw [add_comm]
  exact isBigO_add_of_isLittleO h

/-- Concrete benchmark for $x = 1 - p + p^2 \in \mathbb{Q}_p$: $(1 - p + p^2) - 1 = o[1]$. -/
theorem isLittleO_one_sub_p_add_sq_sub_one :
    IsLittleO ((1 - (p : ℚ_[p]) + (p : ℚ_[p]) ^ 2) - 1) 1 := by
  rw [isLittleO_iff, norm_one, show (1 - (p : ℚ_[p]) + (p : ℚ_[p]) ^ 2) - 1 =
    -(p : ℚ_[p]) + (p : ℚ_[p]) ^ 2 by ring]
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hp2 : ‖(p : ℚ_[p]) ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp1 two_ne_zero
  exact (Padic.nonarchimedean _ _).trans_lt (max_lt (by rwa [norm_neg]) hp2)

/-- Concrete benchmark for $x = 1 - p + p^2 \in \mathbb{Q}_p$: $1 - p + p^2 = O[1]$. -/
theorem isBigO_one_sub_p_add_sq :
    IsBigO (1 - (p : ℚ_[p]) + (p : ℚ_[p]) ^ 2) 1 := by
  have h := isBigO_add_of_isLittleO (isLittleO_one_sub_p_add_sq_sub_one (p := p))
  rwa [add_sub_cancel] at h

/-- Concrete benchmark for $x = 1 - p + p^2 \in \mathbb{Q}_p$: $(1 - p + p^2) - 1 + p = o[p]$. -/
theorem isLittleO_one_sub_p_add_sq_sub_one_add_p :
    IsLittleO ((1 - (p : ℚ_[p]) + (p : ℚ_[p]) ^ 2) - 1 + (p : ℚ_[p])) (p : ℚ_[p]) := by
  rw [isLittleO_iff, show (1 - (p : ℚ_[p]) + (p : ℚ_[p]) ^ 2) - 1 + (p : ℚ_[p]) =
    (p : ℚ_[p]) ^ 2 by ring, sq, norm_mul]
  have hp_pos : 0 < ‖(p : ℚ_[p])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  exact mul_lt_of_lt_one_right hp_pos Padic.norm_p_lt_one

end UltrametricNorm

/-! ### Canonical unit part and base-$p$ digits on $\mathbb{Q}_p$ -/

section UnitPartAndDigits

variable {p : ℕ} [hp : Fact p.Prime]

/-- Multiplying a nonzero $x \in \mathbb{Q}_p$ by $p^{-v_p(x)}$ produces a $p$-adic number of norm
$1$. -/
theorem norm_mul_zpow_neg_valuation {x : ℚ_[p]} (hx : x ≠ 0) :
    ‖x * (p : ℚ_[p]) ^ (-x.valuation)‖ = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hx, neg_neg,
    ← zpow_add₀ hp0, neg_add_cancel, _root_.zpow_zero]

/-- Negation preserves the $p$-adic valuation on $\mathbb{Q}_p$. -/
theorem valuation_neg_eq (x : ℚ_[p]) : (-x).valuation = x.valuation := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hnorm : ‖-x‖ = ‖x‖ := norm_neg x
  rw [Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hx),
    Padic.norm_eq_zpow_neg_valuation hx] at hnorm
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_ne : (p : ℝ) ≠ 1 := by exact_mod_cast hp.out.ne_one
  exact neg_injective ((zpow_right_inj₀ hp_pos hp_ne).mp hnorm)

/-- For nonzero $x, y \in \mathbb{Q}_p$, the $p$-adic valuation of $x / y$ equals
$v_p(x) - v_p(y)$. -/
theorem valuation_div_eq {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x / y).valuation = x.valuation - y.valuation := by
  have hmul : (x / y).valuation + y.valuation = x.valuation := by
    rw [← Padic.valuation_mul (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]
  exact eq_sub_of_add_eq hmul

/-- The canonical unit factor $u(x) = x p^{-v_p(x)} \in \mathbb{Z}_p^\times$ of a nonzero $p$-adic
number $x \in \mathbb{Q}_p$. -/
noncomputable def unitPartUnits {x : ℚ_[p]} (hx : x ≠ 0) : ℤ_[p]ˣ :=
  PadicInt.mkUnits (norm_mul_zpow_neg_valuation hx)

/-- Definitional unfolding of `unitPartUnits`. -/
theorem unitPartUnits_def {x : ℚ_[p]} (hx : x ≠ 0) :
    unitPartUnits hx = PadicInt.mkUnits (norm_mul_zpow_neg_valuation hx) := by rfl

/-- The canonical unit part $u(x) \in \mathbb{Z}_p$ of $x \in \mathbb{Q}_p$, equal to
$x p^{-v_p(x)}$ for $x \neq 0$ and $0$ at $x = 0$. -/
noncomputable abbrev unitPart (x : ℚ_[p]) : ℤ_[p] := x.unitPart

/-- Definitional unfolding of `unitPart`. -/
theorem unitPart_def (x : ℚ_[p]) :
    unitPart x = @dite ℤ_[p] (x = 0) (Classical.propDecidable _) (fun _ ↦ 0)
      (fun hx ↦ (PadicInt.mkUnits (norm_mul_zpow_neg_valuation hx) : ℤ_[p])) := by
  apply PadicInt.ext
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Padic.unitPart_zero]
  · rw [Padic.unitPart_def, ite_eq_right hx, dite_eq_right hx, PadicInt.mkUnits_eq]

@[simp]
theorem coe_unitPartUnits {x : ℚ_[p]} (hx : x ≠ 0) :
    (unitPartUnits hx : ℤ_[p]) = unitPart x := by
  apply PadicInt.ext
  rw [unitPartUnits_def, PadicInt.mkUnits_eq, Padic.unitPart_def, ite_eq_right hx]

@[grind =]
theorem unitPart_zero : unitPart (0 : ℚ_[p]) = 0 :=
  Padic.unitPart_zero

/-- For nonzero $x \in \mathbb{Q}_p$, `unitPart x` coerces to $x p^{-v_p(x)}$ in
$\mathbb{Q}_p$. -/
theorem coe_unitPart_of_ne_zero {x : ℚ_[p]} (hx : x ≠ 0) :
    (unitPart x : ℚ_[p]) = x * (p : ℚ_[p]) ^ (-x.valuation) := by
  rw [Padic.unitPart_def, ite_eq_right hx]

/-- Every $x \in \mathbb{Q}_p$ factors as $x = p^{v_p(x)} \cdot \mathrm{unitPart}(x)$. -/
theorem eq_zpow_valuation_mul_unitPart (x : ℚ_[p]) :
    x = (p : ℚ_[p]) ^ x.valuation * (unitPart x : ℚ_[p]) := by
  rw [mul_comm, Padic.coe_unitPart_mul_zpow]

/-- For nonzero $x \in \mathbb{Q}_p$, `unitPart x` has $p$-adic norm $1$. -/
theorem norm_unitPart_of_ne_zero {x : ℚ_[p]} (hx : x ≠ 0) :
    ‖unitPart x‖ = 1 :=
  PadicInt.isUnit_iff.mp (Padic.isUnit_unitPart hx)

/-- For nonzero $x \in \mathbb{Q}_p$, `unitPart x` is a unit in $\mathbb{Z}_p$. -/
theorem isUnit_unitPart_of_ne_zero {x : ℚ_[p]} (hx : x ≠ 0) :
    IsUnit (unitPart x) :=
  Padic.isUnit_unitPart hx

/-- `unitPart` is completely multiplicative on $\mathbb{Q}_p$. -/
theorem unitPart_mul (x y : ℚ_[p]) :
    unitPart (x * y) = unitPart x * unitPart y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply PadicInt.ext
  rw [PadicInt.coe_mul, coe_unitPart_of_ne_zero (mul_ne_zero hx hy),
    coe_unitPart_of_ne_zero hx, coe_unitPart_of_ne_zero hy, Padic.valuation_mul hx hy,
    neg_add, zpow_add₀ hp0]
  ring

/-- Multiplying a nonzero $x \in \mathbb{Q}_p$ by $p^m$ ($m \in \mathbb{Z}$) leaves its canonical
unit part unchanged. -/
theorem unitPart_zpow_mul {x : ℚ_[p]} (hx : x ≠ 0) (m : ℤ) :
    unitPart ((p : ℚ_[p]) ^ m * x) = unitPart x := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpm0 : (p : ℚ_[p]) ^ m * x ≠ 0 := mul_ne_zero (zpow_ne_zero m hp0) hx
  apply PadicInt.ext
  rw [coe_unitPart_of_ne_zero hpm0, coe_unitPart_of_ne_zero hx,
    Padic.valuation_mul (zpow_ne_zero m hp0) hx, Padic.valuation_zpow, Padic.valuation_p,
    mul_one, neg_add, zpow_add₀ hp0, ← mul_assoc, mul_right_comm ((p : ℚ_[p]) ^ m) x,
    ← zpow_add₀ hp0, add_neg_cancel, _root_.zpow_zero, one_mul]

/-- On a unit $z \in \mathbb{Z}_p^\times$ viewed in $\mathbb{Q}_p$, `unitPart` recovers $z$. -/
theorem unitPart_coe_of_isUnit {z : ℤ_[p]} (hz : IsUnit z) :
    unitPart (z : ℚ_[p]) = z := by
  have hz0 : (z : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hz.ne_zero
  have hval : (z : ℚ_[p]).valuation = 0 := by
    rw [PadicInt.valuation_coe, PadicInt.valuation_eq_zero_of_isUnit hz, Nat.cast_zero]
  apply PadicInt.ext
  rw [coe_unitPart_of_ne_zero hz0, hval, neg_zero, _root_.zpow_zero, mul_one]

/-- `unitPart` commutes with negation on $\mathbb{Q}_p$. -/
theorem unitPart_neg (x : ℚ_[p]) : unitPart (-x) = -unitPart x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  apply PadicInt.ext
  rw [PadicInt.coe_neg, coe_unitPart_of_ne_zero (neg_ne_zero.mpr hx),
    coe_unitPart_of_ne_zero hx, valuation_neg_eq, neg_mul]

/-- The $j$-th canonical base-$p$ digit $x_j \in \{0, \dots, p - 1\}$ in the expansion
$x = p^{v_p(x)}(x_0 + x_1 p + x_2 p^2 + \cdots)$ of $x \in \mathbb{Q}_p$. -/
noncomputable def canonicalDigit (x : ℚ_[p]) (j : ℕ) : ℕ :=
  (unitPart x).digit j

/-- Definitional unfolding of `canonicalDigit`. -/
theorem canonicalDigit_def (x : ℚ_[p]) (j : ℕ) :
    canonicalDigit x j = (unitPart x).digit j := by rfl

@[simp, grind =]
theorem canonicalDigit_zero_left (j : ℕ) : canonicalDigit (0 : ℚ_[p]) j = 0 := by
  simp [canonicalDigit_def]

/-- Every canonical base-$p$ digit of $x \in \mathbb{Q}_p$ lies strictly below $p$. -/
theorem canonicalDigit_lt (x : ℚ_[p]) (j : ℕ) : canonicalDigit x j < p :=
  (unitPart x).digit_lt j

private lemma natCast_digit_zero_eq_toZMod (z : ℤ_[p]) :
    (z.digit 0 : ZMod p) = PadicInt.toZMod z := by
  have hdvd : (p : ℤ_[p]) ∣ z - (z.digit 0 : ℤ_[p]) :=
    ⟨z.digitShift, (PadicInt.mul_digitShift z).symm⟩
  have h0 := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hdvd
  rwa [map_sub, map_natCast, sub_eq_zero, eq_comm] at h0

/-- Casted to $\mathbb{Z}/p\mathbb{Z}$, the leading canonical digit `canonicalDigit x 0` coincides
with the modulo-$p$ reduction of `unitPart x`. -/
theorem natCast_canonicalDigit_zero (x : ℚ_[p]) :
    (canonicalDigit x 0 : ZMod p) = PadicInt.toZMod (unitPart x) :=
  natCast_digit_zero_eq_toZMod (unitPart x)

/-- For nonzero $x \in \mathbb{Q}_p$, the leading canonical base-$p$ digit $x_0$ is nonzero. -/
theorem canonicalDigit_zero_ne_zero {x : ℚ_[p]} (hx : x ≠ 0) :
    canonicalDigit x 0 ≠ 0 := by
  intro h0
  have hmod : PadicInt.toZMod (unitPart x) = 0 := by
    rw [← natCast_canonicalDigit_zero, h0, Nat.cast_zero]
  exact PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp hmod)
    (isUnit_unitPart_of_ne_zero hx)

/-- For nonzero $x \in \mathbb{Q}_p$, the leading canonical base-$p$ digit $x_0$ is strictly
positive. -/
theorem canonicalDigit_zero_pos {x : ℚ_[p]} (hx : x ≠ 0) :
    0 < canonicalDigit x 0 :=
  Nat.pos_of_ne_zero (canonicalDigit_zero_ne_zero hx)

/-- Canonical base-$p$ series representation of a nonzero $p$-adic number:
$x = p^{v_p(x)} \sum_{j=0}^{\infty} x_j p^j$. -/
theorem eq_zpow_valuation_mul_tsum_canonicalDigit {x : ℚ_[p]} (hx : x ≠ 0) :
    x = (p : ℚ_[p]) ^ x.valuation *
      ((∑' j : ℕ, (canonicalDigit x j : ℤ_[p]) * (p : ℤ_[p]) ^ j : ℤ_[p]) : ℚ_[p]) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  simp_rw [canonicalDigit_def, (unitPart x).tsum_digit_mul_pow, coe_unitPart_of_ne_zero hx]
  rw [mul_left_comm, ← zpow_add₀ hp0, add_neg_cancel, _root_.zpow_zero, mul_one]

/-- Multiplying a nonzero $x \in \mathbb{Q}_p$ by $p^m$ ($m \in \mathbb{Z}$) leaves all of its
canonical base-$p$ digits unchanged. -/
theorem canonicalDigit_zpow_mul {x : ℚ_[p]} (hx : x ≠ 0) (m : ℤ) (j : ℕ) :
    canonicalDigit ((p : ℚ_[p]) ^ m * x) j = canonicalDigit x j := by
  rw [canonicalDigit_def, canonicalDigit_def, unitPart_zpow_mul hx]

/-- For a unit $z \in \mathbb{Z}_p^\times$, the canonical digits of $(z : \mathbb{Q}_p)$ agree with
the $\mathbb{Z}_p$-digits of $z$. -/
theorem canonicalDigit_coe_of_isUnit {z : ℤ_[p]} (hz : IsUnit z) (j : ℕ) :
    canonicalDigit (z : ℚ_[p]) j = z.digit j := by
  rw [canonicalDigit_def, unitPart_coe_of_isUnit hz]

/-- The $j$-th canonical digit of $x \in \mathbb{Q}_p$ coincides with the $(v_p(x) + j)$-th
Laurent digit `Padic.digit x (x.valuation + j)`. -/
theorem canonicalDigit_eq_padicDigit (x : ℚ_[p]) (j : ℕ) :
    canonicalDigit x j = x.digit (x.valuation + j) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [canonicalDigit_zero_left, Padic.digit_zero]
  · rw [canonicalDigit_def, Padic.digit_def, ite_eq_right hx,
      ite_eq_right (not_lt.mpr (le_add_of_nonneg_right (Int.natCast_nonneg j))),
      add_sub_cancel_left, Int.toNat_natCast]

end UnitPartAndDigits

/-! ### Solvability and root count of $x^2 = a$ in $\mathbb{Q}_p$ -/

section QuadraticEquation

private lemma exists_sq_eq_of_isUnit_iff_ne_two {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {u : ℤ_[p]} (hu : IsUnit u) :
    (∃ z : ℤ_[p], z ^ 2 = u) ↔ IsSquare (u.digit 0 : ZMod p) := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · rw [natCast_digit_zero_eq_toZMod, ← hz, sq, map_mul]
    exact ⟨PadicInt.toZMod z, rfl⟩
  · have hu_mod : PadicInt.toZMod u ≠ 0 := fun h0 ↦
      PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd u).mp h0) hu
    have hr_ne : r ≠ 0 := by
      rintro rfl
      rw [mul_zero, natCast_digit_zero_eq_toZMod] at hr
      exact hu_mod hr
    have hr_pos : 0 < r.val :=
      Nat.pos_of_ne_zero (fun hv ↦ hr_ne ((ZMod.val_eq_zero r).mp hv))
    have hr_cop : p.Coprime r.val :=
      hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr_pos (ZMod.val_lt r))
    set c : ℤ_[p] := (r.val : ℤ_[p])
    have hc_norm : ‖c‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr hr_cop
    have h2_norm : ‖(2 : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp (PadicInt.isUnit_two hp2)
    set F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C u
    have hF_eval : F.aeval c = c ^ 2 - u := by simp [F]
    have hF_deriv : F.derivative.aeval c = 2 * c := by
      dsimp only [F]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        sub_zero, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, map_mul, Polynomial.aeval_X,
        Polynomial.aeval_C]
      rfl
    have hmod : PadicInt.toZMod (c ^ 2 - u) = 0 := by
      rw [map_sub, sq, map_mul, show PadicInt.toZMod c = r by simp [c],
        ← hr, natCast_digit_zero_eq_toZMod, sub_self]
    have hlt : ‖F.aeval c‖ < ‖F.derivative.aeval c‖ ^ 2 := by
      rw [hF_eval, hF_deriv, norm_mul, h2_norm, hc_norm, mul_one, one_pow]
      exact (PadicInt.norm_lt_one_iff_dvd _).mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp hmod)
    obtain ⟨z, hz, -⟩ := hensels_lemma hlt
    exact ⟨z, sub_eq_zero.mp (by simpa [F] using hz)⟩

private lemma exists_sq_eq_of_isUnit_two_iff {u : ℤ_[2]} (hu : IsUnit u) :
    (∃ z : ℤ_[2], z ^ 2 = u) ↔ u.digit 1 = 0 ∧ u.digit 2 = 0 := by
  have hd0_ne : u.digit 0 ≠ 0 := by
    intro h0
    have hmod : PadicInt.toZMod u = 0 := by
      rw [← natCast_digit_zero_eq_toZMod, h0, Nat.cast_zero]
    exact PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd u).mp hmod) hu
  have hd0_lt : u.digit 0 < 2 := u.digit_lt 0
  have hd1_lt : u.digit 1 < 2 := u.digit_lt 1
  have hd2_lt : u.digit 2 < 2 := u.digit_lt 2
  have happr : u.appr 3 = 1 + u.digit 1 * 2 + u.digit 2 * 4 := by
    rw [PadicInt.appr_eq_sum_digit_mul_pow u 3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    omega
  have : Fact (1 < 2 ^ 3) := ⟨by decide⟩
  have hmod8 : PadicInt.toZModPow 3 u = 1 ↔ u.digit 1 = 0 ∧ u.digit 2 = 0 := by
    rw [← (ZMod.val_injective (2 ^ 3)).eq_iff, PadicInt.val_toZModPow_eq_appr, ZMod.val_one,
      happr]
    omega
  rw [← hmod8]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · have hzu : IsUnit z := isUnit_of_mul_isUnit_left (by rwa [← sq, hz])
    have h8 : (8 : ℤ_[2]) ∣ u - 1 := hz ▸ PadicInt.eight_dvd_sq_sub_one_of_isUnit hzu
    exact (PadicInt.eight_dvd_sub_iff_toZModPow_three_eq.mp h8).symm.trans (map_one _)
  · obtain ⟨s, -, hs⟩ :=
      PadicInt.exists_eq_sq_mul_of_toZModPow_three_eq hu (by rw [map_one, h1])
    exact ⟨s, by rw [hs, mul_one]⟩

/-- Necessary and sufficient criterion for solvability of $x^2 = a$ ($a \neq 0$) in $\mathbb{Q}_p$:
$v_p(a)$ is even, and the leading canonical digit $a_0$ is a square modulo $p$ when $p \neq 2$
while $a_1 = a_2 = 0$ when $p = 2$. -/
theorem exists_sq_eq_iff {p : ℕ} [hp : Fact p.Prime] {a : ℚ_[p]} (ha : a ≠ 0) :
    (∃ x : ℚ_[p], x ^ 2 = a) ↔
      Even a.valuation ∧
        ((p ≠ 2 → IsSquare (canonicalDigit a 0 : ZMod p)) ∧
         (p = 2 → canonicalDigit a 1 = 0 ∧ canonicalDigit a 2 = 0)) := by
  have hred : (∃ x : ℚ_[p], x ^ 2 = a) ↔ Even a.valuation ∧ ∃ z : ℤ_[p], z ^ 2 = unitPart a := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨⟨k, hk⟩, ⟨z, hz⟩⟩ ↦ ?_⟩
    · refine ⟨⟨x.valuation, by rw [← hx, Padic.valuation_pow]; ring⟩,
        ⟨unitPart x, (sq (unitPart x)).trans ((unitPart_mul x x).symm.trans (by rw [← sq, hx]))⟩⟩
    · refine ⟨(p : ℚ_[p]) ^ k * (z : ℚ_[p]), ?_⟩
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      calc ((p : ℚ_[p]) ^ k * (z : ℚ_[p])) ^ 2
          = ((p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ k) * ((z ^ 2 : ℤ_[p]) : ℚ_[p]) := by
              rw [PadicInt.coe_pow]; ring
        _ = (p : ℚ_[p]) ^ a.valuation * (unitPart a : ℚ_[p]) := by
              rw [← zpow_add₀ hp0, ← hk, hz]
        _ = a := (eq_zpow_valuation_mul_unitPart a).symm
  rw [hred]
  refine and_congr_right' ?_
  have hu : IsUnit (unitPart a) := isUnit_unitPart_of_ne_zero ha
  by_cases hp2 : p = 2
  · subst hp2
    simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, forall_const, true_and,
      canonicalDigit_def]
    exact exists_sq_eq_of_isUnit_two_iff hu
  · rw [canonicalDigit_def, canonicalDigit_def, canonicalDigit_def,
      exists_sq_eq_of_isUnit_iff_ne_two hp2 hu]
    exact ⟨fun h ↦ ⟨fun _ ↦ h, fun h2 ↦ absurd h2 hp2⟩, fun h ↦ h.1 hp2⟩

/-- For every nonzero $a \in \mathbb{Q}_p$, the Legendre symbol of its leading canonical digit
$a_0$ modulo $p$ takes values in $\{1, -1\}$. -/
theorem legendreSym_canonicalDigit_zero_eq_one_or_neg_one {p : ℕ} [Fact p.Prime] {a : ℚ_[p]}
    (ha : a ≠ 0) :
    legendreSym p (canonicalDigit a 0 : ℤ) = 1 ∨
      legendreSym p (canonicalDigit a 0 : ℤ) = -1 := by
  refine legendreSym.eq_one_or_neg_one p ?_
  rw [Int.cast_natCast, natCast_canonicalDigit_zero]
  intro h0
  exact PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp h0)
    (isUnit_unitPart_of_ne_zero ha)

/-- Odd-prime Legendre symbol criterion for solvability of $x^2 = a$ ($a \neq 0$) in
$\mathbb{Q}_p$ ($p \neq 2$): a square root exists if and only if $v_p(a)$ is even and
$\left(\frac{a_0}{p}\right) = 1$. -/
theorem exists_sq_eq_iff_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℚ_[p]}
    (ha : a ≠ 0) :
    (∃ x : ℚ_[p], x ^ 2 = a) ↔
      Even a.valuation ∧ legendreSym p (canonicalDigit a 0 : ℤ) = 1 := by
  have ha0 : (canonicalDigit a 0 : ZMod p) ≠ 0 := by
    rw [natCast_canonicalDigit_zero]
    intro h0
    exact PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp h0)
      (isUnit_unitPart_of_ne_zero ha)
  rw [exists_sq_eq_iff ha, legendreSym.eq_one_iff' p ha0]
  simp [hp2]

/-- Dyadic criterion for solvability of $x^2 = a$ ($a \neq 0$) in $\mathbb{Q}_2$: a square root
exists if and only if $v_2(a)$ is even and $a_1 = a_2 = 0$. -/
theorem exists_sq_eq_two_iff {a : ℚ_[2]} (ha : a ≠ 0) :
    (∃ x : ℚ_[2], x ^ 2 = a) ↔
      Even a.valuation ∧ canonicalDigit a 1 = 0 ∧ canonicalDigit a 2 = 0 := by
  simpa using exists_sq_eq_iff ha

/-- When $a \in \mathbb{Q}_p$ is a nonzero square, the equation $x^2 = a$ has exactly $2$ solutions
in $\mathbb{Q}_p$. -/
theorem natCard_sq_eq_of_exists {p : ℕ} [Fact p.Prime] {a : ℚ_[p]} (ha : a ≠ 0)
    (h : ∃ x : ℚ_[p], x ^ 2 = a) :
    Nat.card {x : ℚ_[p] | x ^ 2 = a} = 2 := by
  classical
  obtain ⟨x₀, rfl⟩ := h
  have hx₀ : x₀ ≠ 0 := by
    rintro rfl
    exact ha (by norm_num)
  have hne : x₀ ≠ -x₀ := fun heq ↦ hx₀ <|
    mul_left_cancel₀ (by norm_num : (2 : ℚ_[p]) ≠ 0) (by linear_combination heq)
  have hset : {x : ℚ_[p] | x ^ 2 = x₀ ^ 2} = (({x₀, -x₀} : Finset ℚ_[p]) : Set ℚ_[p]) := by
    ext x
    simp [sq_eq_sq_iff_eq_or_eq_neg]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]

/-- When $x^2 = a$ has no solution in $\mathbb{Q}_p$, its solution set has cardinality $0$. -/
theorem natCard_sq_eq_of_not_exists {p : ℕ} [Fact p.Prime] {a : ℚ_[p]}
    (h : ¬ ∃ x : ℚ_[p], x ^ 2 = a) :
    Nat.card {x : ℚ_[p] | x ^ 2 = a} = 0 := by
  have : IsEmpty {x : ℚ_[p] | x ^ 2 = a} := ⟨fun ⟨x, hx⟩ ↦ h ⟨x, hx⟩⟩
  exact Nat.card_of_isEmpty

/-- For every nonzero $a \in \mathbb{Q}_p$, the number of solutions in $\mathbb{Q}_p$ to $x^2 = a$
equals $2$ if a square root exists and $0$ otherwise. -/
theorem natCard_sq_eq {p : ℕ} [Fact p.Prime] {a : ℚ_[p]} (ha : a ≠ 0) :
    Nat.card {x : ℚ_[p] | x ^ 2 = a} =
      @ite ℕ (∃ x : ℚ_[p], x ^ 2 = a) (Classical.propDecidable _) 2 0 := by
  classical
  split_ifs with h
  · exact natCard_sq_eq_of_exists ha h
  · exact natCard_sq_eq_of_not_exists h

end QuadraticEquation

end Papers.arxiv_2207_04379
