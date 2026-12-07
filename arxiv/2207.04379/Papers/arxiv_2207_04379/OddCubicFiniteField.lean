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

public import Papers.arxiv_2207_04379.PadicPrelims

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Padics.Hensel
import Papers.arxiv_2207_04379.OperatorEquations
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Finite-Field, Hensel, and Discriminant Prerequisites for Odd-Prime Cubics ($p \ge 5$)

This module provides the definitions, field-theoretic root-counting lemmas, Hensel lifting
results, and finite-field cubic/cube classifications over $\mathbb{Z}/p\mathbb{Z}$ ($p \ge 5$)
used in the depressed-cubic analysis (§2.3 and §3.1) of `arXiv:2207.04379v1`.

## Main declarations

- `Papers.arxiv_2207_04379.cubicRecurrenceSeq`,
  `Papers.arxiv_2207_04379.cubicUnitDisc`,
  `Papers.arxiv_2207_04379.cubicUnitDiscMod`.
- `Papers.arxiv_2207_04379.cubicEquivDepressedCubic`,
  `Papers.arxiv_2207_04379.natCard_cubic_eq_depressedCubic`,
  `Papers.arxiv_2207_04379.exists_cubic_iff_depressedCubic`,
  `Papers.arxiv_2207_04379.natCard_cubic_padic_eq_depressedCubic`,
  `Papers.arxiv_2207_04379.exists_cubic_padic_iff_depressedCubic`,
  `Papers.arxiv_2207_04379.depressedCubic_disc_factor`,
  `Papers.arxiv_2207_04379.natCard_depressedCubic_field_of_disc_eq_zero`,
  `Papers.arxiv_2207_04379.natCard_depressedCubic_field_of_disc_ne_zero`.
- `Papers.arxiv_2207_04379.hensels_simple_root_unit`,
  `Papers.arxiv_2207_04379.natCard_unit_cubic_eq_zmod`.
- `Papers.arxiv_2207_04379.zmod_cubic_roots_classification`,
  `Papers.arxiv_2207_04379.natCard_zmod_cube_eq`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §2.3, lines 209–215: `cubicEquivDepressedCubic`, `natCard_cubic_eq_depressedCubic`,
    `exists_cubic_iff_depressedCubic`, `natCard_cubic_padic_eq_depressedCubic`, and
    `exists_cubic_padic_iff_depressedCubic` (Tschirnhaus reduction of a general cubic
    $c_3 y^3 + c_2 y^2 + c_1 y + c_0 = 0$ to depressed form $x^3 + a x = b$).
  - §2.3, lines 221–233: `cubicRecurrenceSeq`, `cubicUnitDisc`, `cubicUnitDiscMod`.
  - §2.3, Theorems 1–2 (eq. (2.3), lines 226–254): finite-field cubic
    classification `zmod_cubic_roots_classification`, cube root count `natCard_zmod_cube_eq`, and
    Hensel/discriminant reduction lemmas.

## Source formalization notes

- In §2.3 (line 224) and §3.1 (line 289), the modulo-$p$ discriminant formula appears as
  $D_0 = -4 a_0^3 - 27 b_0^3$, whereas the classical depressed-cubic discriminant over
  $\mathbb{Z}/p\mathbb{Z}$ is $\bar{D}_0 = -4 a_0^3 - 27 b_0^2 \pmod p$ (`cubicUnitDiscMod`).
-/

public section

namespace Papers.arxiv_2207_04379

open scoped ZeroAtInfty

/-! ### Linear recurrence and unit-normalized cubic discriminants -/

section Definitions

/-- Linear recurrence sequence $(u_n)$ over $\mathbb{Z}/p\mathbb{Z}$ associated with the
depressed cubic $Y^3 + a_0 Y - b_0 = 0$: $u_0 = 0$, $u_1 = 0$, $u_2 = -a_0$, $u_3 = b_0$, and
$u_{n+4} = b_0 u_{n+1} - a_0 u_{n+2}$ for all $n \in \mathbb{N}$. -/
def cubicRecurrenceSeq {p : ℕ} (a₀ b₀ : ZMod p) : ℕ → ZMod p
  | 0 => 0
  | 1 => 0
  | 2 => -a₀
  | 3 => b₀
  | n + 4 => b₀ * cubicRecurrenceSeq a₀ b₀ (n + 1) - a₀ * cubicRecurrenceSeq a₀ b₀ (n + 2)

/-- Definitional unfolding of `cubicRecurrenceSeq`. -/
theorem cubicRecurrenceSeq_def {p : ℕ} (a₀ b₀ : ZMod p) (n : ℕ) :
    cubicRecurrenceSeq a₀ b₀ n =
      match n with
      | 0 => 0
      | 1 => 0
      | 2 => -a₀
      | 3 => b₀
      | m + 4 =>
          b₀ * cubicRecurrenceSeq a₀ b₀ (m + 1) - a₀ * cubicRecurrenceSeq a₀ b₀ (m + 2) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n => rfl

@[simp, grind =]
theorem cubicRecurrenceSeq_zero {p : ℕ} (a₀ b₀ : ZMod p) :
    cubicRecurrenceSeq a₀ b₀ 0 = 0 := by rw [cubicRecurrenceSeq_def]

@[simp, grind =]
theorem cubicRecurrenceSeq_one {p : ℕ} (a₀ b₀ : ZMod p) :
    cubicRecurrenceSeq a₀ b₀ 1 = 0 := by rw [cubicRecurrenceSeq_def]

@[simp, grind =]
theorem cubicRecurrenceSeq_two {p : ℕ} (a₀ b₀ : ZMod p) :
    cubicRecurrenceSeq a₀ b₀ 2 = -a₀ := by rw [cubicRecurrenceSeq_def]

@[simp, grind =]
theorem cubicRecurrenceSeq_three {p : ℕ} (a₀ b₀ : ZMod p) :
    cubicRecurrenceSeq a₀ b₀ 3 = b₀ := by rw [cubicRecurrenceSeq_def]

@[simp, grind =]
theorem cubicRecurrenceSeq_add_four {p : ℕ} (a₀ b₀ : ZMod p) (n : ℕ) :
    cubicRecurrenceSeq a₀ b₀ (n + 4) =
      b₀ * cubicRecurrenceSeq a₀ b₀ (n + 1) - a₀ * cubicRecurrenceSeq a₀ b₀ (n + 2) := by
  rw [cubicRecurrenceSeq_def]

/-- Three-step recurrence $u_{n+3} = b_0 u_n - a_0 u_{n+1}$ for all $n \ge 1$. -/
theorem cubicRecurrenceSeq_add_three {p : ℕ} (a₀ b₀ : ZMod p) {n : ℕ} (hn : 1 ≤ n) :
    cubicRecurrenceSeq a₀ b₀ (n + 3) =
      b₀ * cubicRecurrenceSeq a₀ b₀ n - a₀ * cubicRecurrenceSeq a₀ b₀ (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + m + 3 = m + 4 by omega, show 1 + m + 1 = m + 2 by omega,
    show 1 + m = m + 1 by omega, cubicRecurrenceSeq_add_four]

/-- Unit-normalized discriminant $D = -4(a |a|_p)^3 - 27(b |b|_p)^2 \in \mathbb{Q}_p$ of the
depressed cubic $x^3 + a x = b$ (since $|x|_p = p^{-v_p(x)}$ for $x \neq 0$). -/
noncomputable def cubicUnitDisc {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) : ℚ_[p] :=
  -4 * (a * (p : ℚ_[p]) ^ (-a.valuation)) ^ 3 -
    27 * (b * (p : ℚ_[p]) ^ (-b.valuation)) ^ 2

/-- Definitional unfolding of `cubicUnitDisc`. -/
theorem cubicUnitDisc_def {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) :
    cubicUnitDisc a b =
      -4 * (a * (p : ℚ_[p]) ^ (-a.valuation)) ^ 3 -
        27 * (b * (p : ℚ_[p]) ^ (-b.valuation)) ^ 2 := by rfl

@[simp, grind =]
theorem cubicUnitDisc_zero_left {p : ℕ} [Fact p.Prime] (b : ℚ_[p]) :
    cubicUnitDisc (0 : ℚ_[p]) b = -27 * (b * (p : ℚ_[p]) ^ (-b.valuation)) ^ 2 := by
  rw [cubicUnitDisc_def]; ring

@[simp, grind =]
theorem cubicUnitDisc_zero_right {p : ℕ} [Fact p.Prime] (a : ℚ_[p]) :
    cubicUnitDisc a (0 : ℚ_[p]) = -4 * (a * (p : ℚ_[p]) ^ (-a.valuation)) ^ 3 := by
  rw [cubicUnitDisc_def]; ring

/-- For nonzero $a, b \in \mathbb{Q}_p$, `cubicUnitDisc a b` expresses directly in terms of
`unitPart a` and `unitPart b`. -/
theorem cubicUnitDisc_eq_unitPart {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    cubicUnitDisc a b =
      -4 * (unitPart a : ℚ_[p]) ^ 3 - 27 * (unitPart b : ℚ_[p]) ^ 2 := by
  rw [cubicUnitDisc_def, coe_unitPart_of_ne_zero ha, coe_unitPart_of_ne_zero hb]

/-- Modulo-$p$ discriminant $\bar{D}_0 = -4 a_0^3 - 27 b_0^2 \in \mathbb{Z}/p\mathbb{Z}$ of the
reduced depressed cubic $Y^3 + a_0 Y - b_0 = 0$. -/
noncomputable def cubicUnitDiscMod {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) : ZMod p :=
  -4 * (canonicalDigit a 0 : ZMod p) ^ 3 - 27 * (canonicalDigit b 0 : ZMod p) ^ 2

/-- Definitional unfolding of `cubicUnitDiscMod`. -/
theorem cubicUnitDiscMod_def {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) :
    cubicUnitDiscMod a b =
      -4 * (canonicalDigit a 0 : ZMod p) ^ 3 - 27 * (canonicalDigit b 0 : ZMod p) ^ 2 := by rfl

@[simp, grind =]
theorem cubicUnitDiscMod_zero_left {p : ℕ} [Fact p.Prime] (b : ℚ_[p]) :
    cubicUnitDiscMod (0 : ℚ_[p]) b = -27 * (canonicalDigit b 0 : ZMod p) ^ 2 := by
  rw [cubicUnitDiscMod_def]; simp

@[simp, grind =]
theorem cubicUnitDiscMod_zero_right {p : ℕ} [Fact p.Prime] (a : ℚ_[p]) :
    cubicUnitDiscMod a (0 : ℚ_[p]) = -4 * (canonicalDigit a 0 : ZMod p) ^ 3 := by
  rw [cubicUnitDiscMod_def]; simp

end Definitions

/-! ### Field-theoretic, Hensel, and residue helpers -/

section Helpers

private lemma cubic_tschirnhaus_identity {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    {c₃ : K} (hc₃ : c₃ ≠ 0) (c₂ c₁ c₀ y : K) :
    c₃ * ((y + c₂ / (3 * c₃)) ^ 3 +
        ((3 * c₃ * c₁ - c₂ ^ 2) / (3 * c₃ ^ 2)) * (y + c₂ / (3 * c₃)) -
        (9 * c₃ * c₂ * c₁ - 2 * c₂ ^ 3 - 27 * c₃ ^ 2 * c₀) / (27 * c₃ ^ 3)) =
      c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀ := by
  set s : K := c₂ / (3 * c₃)
  have h27 : (27 : K) ≠ 0 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num]
    exact pow_ne_zero 3 h3
  have hs : 3 * c₃ * s = c₂ := mul_div_cancel₀ _ (mul_ne_zero h3 hc₃)
  have ha : c₃ * ((3 * c₃ * c₁ - c₂ ^ 2) / (3 * c₃ ^ 2)) = c₁ - 3 * c₃ * s ^ 2 := by
    rw [← hs]
    field_simp
  have hb : c₃ * ((9 * c₃ * c₂ * c₁ - 2 * c₂ ^ 3 - 27 * c₃ ^ 2 * c₀) / (27 * c₃ ^ 3)) =
      -(2 * c₃ * s ^ 3 - c₁ * s + c₀) := by
    rw [← hs]
    field_simp
    ring
  rw [mul_sub, mul_add, ← mul_assoc, ha, hb, ← hs]
  ring

/-- Tschirnhaus reduction over any field $K$ with $(3 : K) \neq 0$: the shift
$y \mapsto y + c_2 / (3 c_3)$ maps solutions of the general cubic
$c_3 y^3 + c_2 y^2 + c_1 y + c_0 = 0$ ($c_3 \neq 0$) bijectively onto solutions of the
depressed cubic $x^3 + a x = b$ with
$a = (3 c_3 c_1 - c_2^2)/(3 c_3^2)$ and
$b = (9 c_3 c_2 c_1 - 2 c_2^3 - 27 c_3^2 c_0)/(27 c_3^3)$. -/
noncomputable def cubicEquivDepressedCubic {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    {c₃ : K} (hc₃ : c₃ ≠ 0) (c₂ c₁ c₀ : K) :
    {y : K | c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀ = 0} ≃
      {x : K | x ^ 3 + ((3 * c₃ * c₁ - c₂ ^ 2) / (3 * c₃ ^ 2)) * x =
        (9 * c₃ * c₂ * c₁ - 2 * c₂ ^ 3 - 27 * c₃ ^ 2 * c₀) / (27 * c₃ ^ 3)} where
  toFun y := ⟨y.1 + c₂ / (3 * c₃), by
    have hy : c₃ * y.1 ^ 3 + c₂ * y.1 ^ 2 + c₁ * y.1 + c₀ = 0 := y.2
    have hid := cubic_tschirnhaus_identity h3 hc₃ c₂ c₁ c₀ y.1
    rw [hy] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hc₃)⟩
  invFun x := ⟨x.1 - c₂ / (3 * c₃), by
    have hx : x.1 ^ 3 + ((3 * c₃ * c₁ - c₂ ^ 2) / (3 * c₃ ^ 2)) * x.1 =
        (9 * c₃ * c₂ * c₁ - 2 * c₂ ^ 3 - 27 * c₃ ^ 2 * c₀) / (27 * c₃ ^ 3) := x.2
    have hid := cubic_tschirnhaus_identity h3 hc₃ c₂ c₁ c₀ (x.1 - c₂ / (3 * c₃))
    rw [sub_add_cancel, sub_eq_zero.mpr hx, mul_zero] at hid
    exact hid.symm⟩
  left_inv y := Subtype.ext (add_sub_cancel_right y.1 _)
  right_inv x := Subtype.ext (sub_add_cancel x.1 _)

@[simp]
theorem coe_cubicEquivDepressedCubic_apply {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    {c₃ : K} (hc₃ : c₃ ≠ 0) (c₂ c₁ c₀ : K)
    (y : {y : K | c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀ = 0}) :
    (cubicEquivDepressedCubic h3 hc₃ c₂ c₁ c₀ y : K) = y.1 + c₂ / (3 * c₃) := by rfl

@[simp]
theorem coe_cubicEquivDepressedCubic_symm_apply {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    {c₃ : K} (hc₃ : c₃ ≠ 0) (c₂ c₁ c₀ : K)
    (x : {x : K | x ^ 3 + ((3 * c₃ * c₁ - c₂ ^ 2) / (3 * c₃ ^ 2)) * x =
      (9 * c₃ * c₂ * c₁ - 2 * c₂ ^ 3 - 27 * c₃ ^ 2 * c₀) / (27 * c₃ ^ 3)}) :
    ((cubicEquivDepressedCubic h3 hc₃ c₂ c₁ c₀).symm x : K) = x.1 - c₂ / (3 * c₃) := by rfl

/-- Over any field $K$ with $(3 : K) \neq 0$, the general cubic
$c_3 y^3 + c_2 y^2 + c_1 y + c_0 = 0$ ($c_3 \neq 0$) has the same number of roots as its
depressed Tschirnhaus reduction. -/
theorem natCard_cubic_eq_depressedCubic {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    {c₃ : K} (hc₃ : c₃ ≠ 0) (c₂ c₁ c₀ : K) :
    Nat.card {y : K | c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀ = 0} =
      Nat.card {x : K | x ^ 3 + ((3 * c₃ * c₁ - c₂ ^ 2) / (3 * c₃ ^ 2)) * x =
        (9 * c₃ * c₂ * c₁ - 2 * c₂ ^ 3 - 27 * c₃ ^ 2 * c₀) / (27 * c₃ ^ 3)} :=
  Nat.card_congr (cubicEquivDepressedCubic h3 hc₃ c₂ c₁ c₀)

/-- Over any field $K$ with $(3 : K) \neq 0$, a general cubic
$c_3 y^3 + c_2 y^2 + c_1 y + c_0 = 0$ ($c_3 \neq 0$) has a root in $K$ if and only if its
depressed Tschirnhaus reduction has a root in $K$. -/
theorem exists_cubic_iff_depressedCubic {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    {c₃ : K} (hc₃ : c₃ ≠ 0) (c₂ c₁ c₀ : K) :
    (∃ y : K, c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀ = 0) ↔
      ∃ x : K, x ^ 3 + ((3 * c₃ * c₁ - c₂ ^ 2) / (3 * c₃ ^ 2)) * x =
        (9 * c₃ * c₂ * c₁ - 2 * c₂ ^ 3 - 27 * c₃ ^ 2 * c₀) / (27 * c₃ ^ 3) :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨_, (cubicEquivDepressedCubic h3 hc₃ c₂ c₁ c₀ ⟨y, hy⟩).2⟩,
    fun ⟨x, hx⟩ ↦ ⟨_, ((cubicEquivDepressedCubic h3 hc₃ c₂ c₁ c₀).symm ⟨x, hx⟩).2⟩⟩

/-- Specialization of `natCard_cubic_eq_depressedCubic` to $\mathbb{Q}_p$ (for any prime $p$,
since $\mathrm{char}(\mathbb{Q}_p) = 0$ gives $(3 : \mathbb{Q}_p) \neq 0$). -/
theorem natCard_cubic_padic_eq_depressedCubic {p : ℕ} [Fact p.Prime]
    {c₃ : ℚ_[p]} (hc₃ : c₃ ≠ 0) (c₂ c₁ c₀ : ℚ_[p]) :
    Nat.card {y : ℚ_[p] | c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀ = 0} =
      Nat.card {x : ℚ_[p] | x ^ 3 + ((3 * c₃ * c₁ - c₂ ^ 2) / (3 * c₃ ^ 2)) * x =
        (9 * c₃ * c₂ * c₁ - 2 * c₂ ^ 3 - 27 * c₃ ^ 2 * c₀) / (27 * c₃ ^ 3)} :=
  natCard_cubic_eq_depressedCubic (by norm_num) hc₃ c₂ c₁ c₀

/-- Specialization of `exists_cubic_iff_depressedCubic` to $\mathbb{Q}_p$ (for any prime $p$,
since $\mathrm{char}(\mathbb{Q}_p) = 0$ gives $(3 : \mathbb{Q}_p) \neq 0$). -/
theorem exists_cubic_padic_iff_depressedCubic {p : ℕ} [Fact p.Prime]
    {c₃ : ℚ_[p]} (hc₃ : c₃ ≠ 0) (c₂ c₁ c₀ : ℚ_[p]) :
    (∃ y : ℚ_[p], c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀ = 0) ↔
      ∃ x : ℚ_[p], x ^ 3 + ((3 * c₃ * c₁ - c₂ ^ 2) / (3 * c₃ ^ 2)) * x =
        (9 * c₃ * c₂ * c₁ - 2 * c₂ ^ 3 - 27 * c₃ ^ 2 * c₀) / (27 * c₃ ^ 3) :=
  exists_cubic_iff_depressedCubic (by norm_num) hc₃ c₂ c₁ c₀

/-- Discriminant factorization for a depressed cubic at a root $x$:
$-4 a^3 - 27 (x^3 + a x)^2 = (-3 x^2 - 4 a) (3 x^2 + a)^2$. -/
theorem depressedCubic_disc_factor {K : Type*} [Field K] (a x : K) :
    -4 * a ^ 3 - 27 * (x ^ 3 + a * x) ^ 2 = (-3 * x ^ 2 - 4 * a) * (3 * x ^ 2 + a) ^ 2 := by
  ring

private lemma vandermonde_sq_eq {R : Type*} [CommRing R] {x₁ x₂ x₃ A B : R}
    (hsum : x₁ + x₂ + x₃ = 0) (hsym2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = A)
    (hprod : x₁ * x₂ * x₃ = B) :
    ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) ^ 2 = -4 * A ^ 3 - 27 * B ^ 2 := by
  have hx3 : x₃ = -(x₁ + x₂) := by linear_combination hsum
  rw [← hsym2, ← hprod, hx3]
  ring

/-- Over any field of characteristic $\neq 2, 3$, a depressed cubic $x^3 + a x = b$ ($b \neq 0$)
having a root $x_1$ with $-3 x_1^2 - 4 a = 0$ has exactly $2$ distinct roots. -/
theorem natCard_depressedCubic_field_of_disc_eq_zero {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {a b x₁ : K} (hb : b ≠ 0)
    (hx₁ : x₁ ^ 3 + a * x₁ = b) (hΔ : -3 * x₁ ^ 2 - 4 * a = 0) :
    Nat.card {x : K | x ^ 3 + a * x = b} = 2 := by
  classical
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hx₁0 : x₁ ≠ 0 := by rintro rfl; apply hb; linear_combination -hx₁
  have hne : x₁ ≠ -x₁ / 2 := by
    intro heq
    have h1 : 3 * x₁ = 0 := by
      have h' := congrArg (2 * ·) heq
      rw [mul_div_cancel₀ _ h2] at h'
      linear_combination h'
    exact hx₁0 ((mul_eq_zero.mp h1).resolve_left h3)
  have hset : {x : K | x ^ 3 + a * x = b} = (({x₁, -x₁ / 2} : Finset K) : Set K) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    have hfac : 4 * (x ^ 3 + a * x - b) = (x - x₁) * (2 * x + x₁) ^ 2 := by
      linear_combination 4 * hx₁ - (x - x₁) * hΔ
    rw [← sub_eq_zero, ← mul_eq_zero_iff_left h4, hfac, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
    refine ⟨fun h ↦ h.imp id (fun h2x ↦ ?_), fun h ↦ h.imp id (fun hx ↦ ?_)⟩
    · apply mul_left_cancel₀ h2
      rw [mul_div_cancel₀ _ h2]
      linear_combination h2x
    · rw [hx, mul_div_cancel₀ _ h2]
      ring
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]

/-- Over any field of characteristic $\neq 2$, a depressed cubic $x^3 + a x = b$ with nonzero
discriminant $-4 a^3 - 27 b^2 \neq 0$ and a root $x_1$ has $3$ roots if $-3 x_1^2 - 4 a$ is a
square in $K$, and $1$ root otherwise. -/
theorem natCard_depressedCubic_field_of_disc_ne_zero {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {a b x₁ : K} (hdisc : -4 * a ^ 3 - 27 * b ^ 2 ≠ 0)
    (hx₁ : x₁ ^ 3 + a * x₁ = b) :
    Nat.card {x : K | x ^ 3 + a * x = b} =
      @ite ℕ (∃ w : K, w ^ 2 = -3 * x₁ ^ 2 - 4 * a) (Classical.propDecidable _) 3 1 := by
  classical
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hfac : (-3 * x₁ ^ 2 - 4 * a) * (3 * x₁ ^ 2 + a) ^ 2 ≠ 0 := by
    rw [← depressedCubic_disc_factor, hx₁]; exact hdisc
  have hderiv : 3 * x₁ ^ 2 + a ≠ 0 := fun h0 ↦ hfac (by rw [h0]; ring)
  by_cases hsq : ∃ w : K, w ^ 2 = -3 * x₁ ^ 2 - 4 * a
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsq h]
    obtain ⟨w, hw⟩ := hsq
    have hw0 : w ≠ 0 := fun h0 ↦ hfac (by rw [← hw, h0]; ring)
    set x₂ := (w - x₁) / 2
    set x₃ := (-w - x₁) / 2
    have hne12 : x₁ ≠ x₂ := fun heq ↦ hderiv (mul_left_cancel₀ h4 <| by
      have hw3 : w = 3 * x₁ := by
        have h' := congrArg (2 * ·) heq
        dsimp only [x₂] at h'
        rw [mul_div_cancel₀ _ h2] at h'
        linear_combination -h'
      linear_combination hw - (w + 3 * x₁) * hw3)
    have hne13 : x₁ ≠ x₃ := fun heq ↦ hderiv (mul_left_cancel₀ h4 <| by
      have hw3 : w = -3 * x₁ := by
        have h' := congrArg (2 * ·) heq
        dsimp only [x₃] at h'
        rw [mul_div_cancel₀ _ h2] at h'
        linear_combination h'
      linear_combination hw - (w - 3 * x₁) * hw3)
    have hne23 : x₂ ≠ x₃ := fun heq ↦ hw0 ((mul_eq_zero.mp (by
      have h' := congrArg (2 * ·) heq
      dsimp only [x₂, x₃] at h'
      rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2] at h'
      linear_combination h')).resolve_left h2)
    have hset : {x : K | x ^ 3 + a * x = b} = (({x₁, x₂, x₃} : Finset K) : Set K) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      have hfac' : 4 * (x ^ 3 + a * x - b) = (x - x₁) * ((2 * x + x₁) ^ 2 - w ^ 2) := by
        linear_combination 4 * hx₁ + (x - x₁) * hw
      rw [← sub_eq_zero, ← mul_eq_zero_iff_left h4, hfac', mul_eq_zero, sub_eq_zero, sub_eq_zero,
        sq_eq_sq_iff_eq_or_eq_neg]
      refine ⟨fun h ↦ h.imp id (fun hq ↦ hq.imp (fun hp ↦ ?_) (fun hn ↦ ?_)),
        fun h ↦ h.imp id (fun hq ↦ hq.imp (fun hx ↦ ?_) (fun hx ↦ ?_))⟩
      · apply mul_left_cancel₀ h2; dsimp only [x₂]; rw [mul_div_cancel₀ _ h2]
        linear_combination hp
      · apply mul_left_cancel₀ h2; dsimp only [x₃]; rw [mul_div_cancel₀ _ h2]
        linear_combination hn
      · rw [hx]; dsimp only [x₂]; rw [mul_div_cancel₀ _ h2]; ring
      · rw [hx]; dsimp only [x₃]; rw [mul_div_cancel₀ _ h2]; ring
    have hcard : ({x₁, x₂, x₃} : Finset K).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]; simp [hne12, hne13]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsq]
    have hset : {x : K | x ^ 3 + a * x = b} = {x₁} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      have hfac' : 4 * (x ^ 3 + a * x - b) =
          (x - x₁) * ((2 * x + x₁) ^ 2 - (-3 * x₁ ^ 2 - 4 * a)) := by
        linear_combination 4 * hx₁
      rw [← sub_eq_zero, ← mul_eq_zero_iff_left h4, hfac', mul_eq_zero, sub_eq_zero, sub_eq_zero]
      exact ⟨fun h ↦ h.resolve_right (fun hq ↦ hsq ⟨2 * x + x₁, hq⟩), Or.inl⟩
    rw [hset, Nat.card_unique]

/-- Basic non-degeneracy and $p$-adic unit properties for primes $p \ge 5$. -/
theorem prime_five_le_props {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    p ≠ 2 ∧ p ≠ 3 ∧ (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 ∧
      (2 : ℚ_[p]) ≠ 0 ∧ (3 : ℚ_[p]) ≠ 0 ∧ IsUnit (2 : ℤ_[p]) ∧ IsUnit (3 : ℤ_[p]) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2z : (2 : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    omega
  have h3z : (3 : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 p).mp h)
    omega
  have h2u : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_two hp2
  have h3u : IsUnit (3 : ℤ_[p]) := PadicInt.isUnit_natCast_of_coprime
    (hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd (by decide : 0 < 3) hdvd
      omega)
  exact ⟨hp2, hp3, h2z, h3z, by norm_num, by norm_num, h2u, h3u⟩

/-- The Legendre symbol of the leading canonical digit of $-x$ matches that of $-x_0$. -/
theorem legendreSym_neg_canonicalDigit {p : ℕ} [hp : Fact p.Prime] (x : ℚ_[p]) :
    legendreSym p (canonicalDigit (-x) 0 : ℤ) =
      legendreSym p (-(canonicalDigit x 0 : ℤ)) := by
  have hmod_zmod : ((canonicalDigit (-x) 0 : ℤ) : ZMod p) =
      ((-(canonicalDigit x 0 : ℤ) : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, Int.cast_neg, Int.cast_natCast, natCast_canonicalDigit_zero,
      natCast_canonicalDigit_zero, unitPart_neg, map_neg]
  have heq : (canonicalDigit (-x) 0 : ℤ) % p = (-(canonicalDigit x 0 : ℤ)) % p := by
    have hval := congrArg (fun z : ZMod p ↦ (z.val : ℤ)) hmod_zmod
    rwa [ZMod.val_intCast, ZMod.val_intCast] at hval
  rw [legendreSym.mod, legendreSym.mod p (-(canonicalDigit x 0 : ℤ)), heq]

/-- Hensel's lemma specialized to a simple modulo-$p$ root of $z^3 + f_1 z + f_0 = 0$ in
$\mathbb{Z}_p$. -/
theorem hensels_simple_root_unit {p : ℕ} [Fact p.Prime] (f₁ f₀ : ℤ_[p]) (r : ZMod p)
    (hr : r ^ 3 + PadicInt.toZMod f₁ * r + PadicInt.toZMod f₀ = 0)
    (hr' : 3 * r ^ 2 + PadicInt.toZMod f₁ ≠ 0) :
    ∃! z : ℤ_[p], z ^ 3 + f₁ * z + f₀ = 0 ∧ PadicInt.toZMod z = r := by
  set F : Polynomial ℤ_[p] :=
    Polynomial.X ^ 3 + Polynomial.C f₁ * Polynomial.X + Polynomial.C f₀
  set c : ℤ_[p] := (r.val : ℤ_[p])
  have hcr : PadicInt.toZMod c = r := by simp [c]
  have hF_eval (z : ℤ_[p]) : F.aeval z = z ^ 3 + f₁ * z + f₀ := by simp [F]
  have hF_deriv (z : ℤ_[p]) : F.derivative.aeval z = 3 * z ^ 2 + f₁ := by
    dsimp only [F]
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one, Polynomial.derivative_C, add_zero]
    simp [Nat.cast_ofNat]
  have hderiv_unit : IsUnit (F.derivative.aeval c) := by
    by_contra hnu
    have hmod0 : PadicInt.toZMod (F.derivative.aeval c) = 0 :=
      (PadicInt.toZMod_eq_zero_iff_dvd _).mpr (PadicInt.not_isUnit_iff_dvd.mp hnu)
    rw [hF_deriv, map_add, map_mul, map_ofNat, map_pow, hcr] at hmod0
    exact hr' hmod0
  have hderiv_norm : ‖F.derivative.aeval c‖ = 1 := PadicInt.isUnit_iff.mp hderiv_unit
  have hlt : ‖F.aeval c‖ < ‖F.derivative.aeval c‖ ^ 2 := by
    rw [hderiv_norm, one_pow, PadicInt.norm_lt_one_iff_dvd, ← PadicInt.toZMod_eq_zero_iff_dvd,
      hF_eval, map_add, map_add, map_pow, map_mul, hcr]
    exact hr
  obtain ⟨z, hz, hdist, -, huniq⟩ := hensels_lemma hlt
  refine ⟨z, ⟨by rwa [← hF_eval], ?_⟩, fun z' ⟨hz', hmod'⟩ ↦ ?_⟩
  · have hdvd : (p : ℤ_[p]) ∣ z - c :=
      (PadicInt.norm_lt_one_iff_dvd _).mp (by rwa [hderiv_norm] at hdist)
    have h0 := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hdvd
    rwa [map_sub, hcr, sub_eq_zero] at h0
  · refine huniq z' (by rwa [hF_eval]) ?_
    rw [hderiv_norm, PadicInt.norm_lt_one_iff_dvd, ← PadicInt.toZMod_eq_zero_iff_dvd, map_sub,
      hmod', hcr, sub_self]

/-- When $f_0 \in \mathbb{Z}_p^\times$ and every modulo-$p$ root of
$r^3 + \bar{f}_1 r + \bar{f}_0 = 0$ is simple, the roots in $\mathbb{Q}_p$ of
$y^3 + f_1 y + f_0 = 0$ are in bijection with those in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem natCard_unit_cubic_eq_zmod {p : ℕ} [Fact p.Prime] (f₁ f₀ : ℤ_[p])
    (hf₀ : IsUnit f₀)
    (hsimple : ∀ r : ZMod p, r ^ 3 + PadicInt.toZMod f₁ * r + PadicInt.toZMod f₀ = 0 →
      3 * r ^ 2 + PadicInt.toZMod f₁ ≠ 0) :
    Nat.card {y : ℚ_[p] | y ^ 3 + (f₁ : ℚ_[p]) * y + (f₀ : ℚ_[p]) = 0} =
      Nat.card {r : ZMod p | r ^ 3 + PadicInt.toZMod f₁ * r + PadicInt.toZMod f₀ = 0} := by
  have hf₀_norm : ‖(f₀ : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hf₀
  have hy_norm : ∀ y : ℚ_[p], y ^ 3 + (f₁ : ℚ_[p]) * y + (f₀ : ℚ_[p]) = 0 → ‖y‖ = 1 := by
    intro y hy
    rcases lt_trichotomy ‖y‖ 1 with hlt | heq | hgt
    · have hlt1 : ‖y ^ 3 + (f₁ : ℚ_[p]) * y‖ < 1 := by
        refine (Padic.nonarchimedean _ _).trans_lt (max_lt ?_ ?_)
        · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
        · rw [norm_mul]
          calc ‖(f₁ : ℚ_[p])‖ * ‖y‖ ≤ 1 * ‖y‖ :=
                mul_le_mul_of_nonneg_right (PadicInt.norm_le_one f₁) (norm_nonneg _)
            _ = ‖y‖ := one_mul _
            _ < 1 := hlt
      have h1 : ‖y ^ 3 + (f₁ : ℚ_[p]) * y + (f₀ : ℚ_[p])‖ = 1 := by
        rw [norm_add_eq_max_of_ne (by linarith), max_eq_right (by linarith), hf₀_norm]
      rw [hy, norm_zero] at h1; norm_num at h1
    · exact heq
    · have hy_sq : 1 < ‖y‖ ^ 2 := by nlinarith
      have hy_lt3 : ‖y‖ < ‖y‖ ^ 3 := by nlinarith
      have hlt3 : ‖(f₁ : ℚ_[p]) * y + (f₀ : ℚ_[p])‖ < ‖y ^ 3‖ := by
        rw [norm_pow]
        refine (Padic.nonarchimedean _ _).trans_lt (max_lt ?_ (by linarith))
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one f₁)).trans_lt hy_lt3
      have hgt0 : 0 < ‖y ^ 3 + (f₁ : ℚ_[p]) * y + (f₀ : ℚ_[p])‖ := by
        rw [add_assoc, norm_add_eq_max_of_ne hlt3.ne', max_eq_left hlt3.le, norm_pow]
        positivity
      rw [hy, norm_zero] at hgt0; exact (lt_irrefl 0 hgt0).elim
  let e₁ : {y : ℚ_[p] // y ^ 3 + (f₁ : ℚ_[p]) * y + (f₀ : ℚ_[p]) = 0} ≃
      {z : ℤ_[p] // z ^ 3 + f₁ * z + f₀ = 0} :=
    { toFun := fun y ↦ ⟨(PadicInt.mkUnits (hy_norm y.1 y.2) : ℤ_[p]), by
        apply PadicInt.ext
        simp only [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_zero,
          PadicInt.mkUnits_eq]
        exact y.2⟩
      invFun := fun z ↦ ⟨(z.1 : ℚ_[p]), by
        have h := congrArg (fun w : ℤ_[p] ↦ (w : ℚ_[p])) z.2
        simp only [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_zero] at h
        exact h⟩
      left_inv := fun y ↦ Subtype.ext (by simp)
      right_inv := fun z ↦ Subtype.ext (PadicInt.ext (by simp)) }
  let φ : {z : ℤ_[p] // z ^ 3 + f₁ * z + f₀ = 0} →
      {r : ZMod p // r ^ 3 + PadicInt.toZMod f₁ * r + PadicInt.toZMod f₀ = 0} :=
    fun z ↦ ⟨PadicInt.toZMod z.1, by
      have h := congrArg PadicInt.toZMod z.2
      rw [map_add, map_add, map_pow, map_mul, map_zero] at h
      exact h⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun z₁ z₂ h ↦ Subtype.ext ?_, fun r ↦ ?_⟩
    · set r := φ z₁
      obtain ⟨w, -, hw_uniq⟩ := hensels_simple_root_unit f₁ f₀ r.1 r.2 (hsimple r.1 r.2)
      exact (hw_uniq z₁.1 ⟨z₁.2, rfl⟩).trans
        (hw_uniq z₂.1 ⟨z₂.2, congrArg Subtype.val h.symm⟩).symm
    · obtain ⟨w, ⟨hw1, hw2⟩, -⟩ := hensels_simple_root_unit f₁ f₀ r.1 r.2 (hsimple r.1 r.2)
      exact ⟨⟨w, hw1⟩, Subtype.ext hw2⟩
  exact (Nat.card_congr e₁).trans (Nat.card_congr (Equiv.ofBijective φ hbij))

private noncomputable def unitDiscInt {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) : ℤ_[p] :=
  -4 * unitPart a ^ 3 - 27 * unitPart b ^ 2

private lemma coe_unitDiscInt {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((unitDiscInt a b : ℤ_[p]) : ℚ_[p]) = cubicUnitDisc a b := by
  change PadicInt.Coe.ringHom (unitDiscInt a b) = cubicUnitDisc a b
  rw [unitDiscInt, cubicUnitDisc_eq_unitPart ha hb, map_sub, map_mul, map_mul, map_neg,
    map_ofNat, map_ofNat, map_pow, map_pow]
  rfl

private lemma toZMod_unitDiscInt {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) :
    PadicInt.toZMod (unitDiscInt a b) = cubicUnitDiscMod a b := by
  rw [unitDiscInt, cubicUnitDiscMod_def, map_sub, map_mul, map_mul, map_neg, map_ofNat,
    map_ofNat, map_pow, map_pow, ← natCast_canonicalDigit_zero, ← natCast_canonicalDigit_zero]

/-- For nonzero $a, b \in \mathbb{Q}_p$, the unit-normalized discriminant has norm at most $1$. -/
theorem norm_cubicUnitDisc_le_one {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b ≠ 0) : ‖cubicUnitDisc a b‖ ≤ 1 := by
  rw [← coe_unitDiscInt ha hb]; exact PadicInt.norm_le_one _

/-- For nonzero $a, b \in \mathbb{Q}_p$, `‖cubicUnitDisc a b‖ < 1` if and only if
`cubicUnitDiscMod a b = 0`. -/
theorem norm_cubicUnitDisc_lt_one_iff {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b ≠ 0) : ‖cubicUnitDisc a b‖ < 1 ↔ cubicUnitDiscMod a b = 0 := by
  rw [← coe_unitDiscInt ha hb, show ‖((unitDiscInt a b : ℤ_[p]) : ℚ_[p])‖ =
    ‖unitDiscInt a b‖ from rfl, PadicInt.norm_lt_one_iff_dvd, ← PadicInt.toZMod_eq_zero_iff_dvd,
    toZMod_unitDiscInt]

/-- For nonzero $a, b \in \mathbb{Q}_p$, `‖cubicUnitDisc a b‖ = 1` if and only if
`cubicUnitDiscMod a b ≠ 0`. -/
theorem norm_cubicUnitDisc_eq_one_iff {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b ≠ 0) : ‖cubicUnitDisc a b‖ = 1 ↔ cubicUnitDiscMod a b ≠ 0 := by
  have hle := norm_cubicUnitDisc_le_one ha hb
  rw [ne_eq, ← norm_cubicUnitDisc_lt_one_iff ha hb]
  exact ⟨fun heq hlt ↦ by linarith, fun hnlt ↦ le_antisymm hle (not_lt.mp hnlt)⟩

end Helpers

/-! ### Finite-field cubic classification over $\mathbb{Z}/p\mathbb{Z}$ ($p \ge 5$) -/

section FiniteFieldCubic

private lemma X_pow_mod_cubic {p : ℕ} (a₀ b₀ : ZMod p) (k : ℕ) :
    (Polynomial.X ^ 3 + Polynomial.C a₀ * Polynomial.X - Polynomial.C b₀ : Polynomial (ZMod p)) ∣
      (Polynomial.X ^ (k + 4) -
        (Polynomial.C (b₀ * cubicRecurrenceSeq a₀ b₀ (k + 1)) +
          Polynomial.C (cubicRecurrenceSeq a₀ b₀ (k + 3)) * Polynomial.X +
          Polynomial.C (cubicRecurrenceSeq a₀ b₀ (k + 2)) * Polynomial.X ^ 2)) := by
  set f : Polynomial (ZMod p) :=
    Polynomial.X ^ 3 + Polynomial.C a₀ * Polynomial.X - Polynomial.C b₀
  induction k with
  | zero =>
    refine ⟨Polynomial.X, ?_⟩
    simp only [zero_add, cubicRecurrenceSeq_one, mul_zero, map_zero, cubicRecurrenceSeq_three,
      cubicRecurrenceSeq_two, map_neg, f]
    ring
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨Polynomial.X * q + Polynomial.C (cubicRecurrenceSeq a₀ b₀ (k + 2)), ?_⟩
    have hmul := congrArg (Polynomial.X * ·) hq
    have hrec := cubicRecurrenceSeq_add_four a₀ b₀ k
    calc Polynomial.X ^ (k + 1 + 4) -
          (Polynomial.C (b₀ * cubicRecurrenceSeq a₀ b₀ (k + 1 + 1)) +
            Polynomial.C (cubicRecurrenceSeq a₀ b₀ (k + 1 + 3)) * Polynomial.X +
            Polynomial.C (cubicRecurrenceSeq a₀ b₀ (k + 1 + 2)) * Polynomial.X ^ 2)
        = Polynomial.X * (Polynomial.X ^ (k + 4) -
            (Polynomial.C (b₀ * cubicRecurrenceSeq a₀ b₀ (k + 1)) +
              Polynomial.C (cubicRecurrenceSeq a₀ b₀ (k + 3)) * Polynomial.X +
              Polynomial.C (cubicRecurrenceSeq a₀ b₀ (k + 2)) * Polynomial.X ^ 2)) +
          Polynomial.C (cubicRecurrenceSeq a₀ b₀ (k + 2)) * f := by
            rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ',
              show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega,
              show k + 1 + 2 = k + 3 by omega, hrec]
            simp only [map_sub, map_mul, f]; ring
      _ = f * (Polynomial.X * q + Polynomial.C (cubicRecurrenceSeq a₀ b₀ (k + 2))) := by
            rw [hmul]; ring

private lemma zmod_cubic_one_root_aux {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a₀ b₀ : ZMod p} (hb₀ : b₀ ≠ 0) {L : Type*} [Field L] [CharP L p]
    (ι : ZMod p →+* L) (hinj : Function.Injective ι)
    {c₀ c₁ c₂ x₁ x₂ x₃ : L} (hc₂_def : c₂ = ι (cubicRecurrenceSeq a₀ b₀ (p - 2)))
    (hsum : x₁ + x₂ + x₃ = 0) (hsym2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = ι a₀)
    (hprod : x₁ * x₂ * x₃ = ι b₀)
    (hx1 : x₁ ^ 3 + ι a₀ * x₁ - ι b₀ = 0) (hx2 : x₂ ^ 3 + ι a₀ * x₂ - ι b₀ = 0)
    (hx3 : x₃ ^ 3 + ι a₀ * x₃ - ι b₀ = 0)
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁)
    (hp1 : x₁ ^ p = x₁) (hp2' : x₂ ^ p ≠ x₂) (hp3' : x₃ ^ p ≠ x₃)
    (hfrob_root : ∀ r : L, r ^ 3 + ι a₀ * r - ι b₀ = 0 →
      r ^ p = x₁ ∨ r ^ p = x₂ ∨ r ^ p = x₃)
    (hfrob_poly : ∀ r : L, r ^ 3 + ι a₀ * r - ι b₀ = 0 → r ^ p = c₀ + c₁ * r + c₂ * r ^ 2) :
    cubicRecurrenceSeq a₀ b₀ (p - 2) ≠ 0 ∧
      (-4 * a₀ ^ 3 - 27 * b₀ ^ 2) * (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2 ≠ 9 * a₀ ^ 2 := by
  obtain ⟨hp2, -, h2z, h3z, -⟩ := prime_five_le_props hp5
  have hx2p : x₂ ^ p = x₃ := by
    rcases hfrob_root x₂ hx2 with h | h | h
    · exact absurd ((frobenius_inj L p) (h.trans hp1.symm)) h12.symm
    · exact absurd h hp2'
    · exact h
  have hx3p : x₃ ^ p = x₂ := by
    rcases hfrob_root x₃ hx3 with h | h | h
    · exact absurd ((frobenius_inj L p) (h.trans hp1.symm)) h31
    · exact h
    · exact absurd h hp3'
  have he1 := hfrob_poly x₁ hx1; rw [hp1] at he1
  have he2 := hfrob_poly x₂ hx2; rw [hx2p] at he2
  have he3 := hfrob_poly x₃ hx3; rw [hx3p] at he3
  have hc2_ne : cubicRecurrenceSeq a₀ b₀ (p - 2) ≠ 0 := by
    intro h0
    have hc2_0 : c₂ = 0 := by rw [hc₂_def, h0, map_zero]
    rw [hc2_0, zero_mul, add_zero] at he1 he2 he3
    have hc1 : c₁ = -1 := by
      have hmul : (c₁ + 1) * (x₂ - x₃) = 0 := by linear_combination -(he2 - he3)
      have h0' := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h23)
      linear_combination h0'
    have h3x1 : (3 : L) * x₁ = 0 := by
      linear_combination he1 - he2 + hsum - (x₂ - x₁) * hc1
    have h3L : (3 : L) ≠ 0 := by
      rw [← map_ofNat ι 3]
      exact fun h ↦ h3z (hinj (h.trans (map_zero ι).symm))
    have hx1_0 : x₁ = 0 := (mul_eq_zero.mp h3x1).resolve_left h3L
    apply hb₀; apply hinj
    rw [map_zero, ← hprod, hx1_0, zero_mul, zero_mul]
  refine ⟨hc2_ne, fun hsq_eq ↦ ?_⟩
  set Δ : L := (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)
  have hΔ_sq : Δ ^ 2 = ι (-4 * a₀ ^ 3 - 27 * b₀ ^ 2) := by
    rw [vandermonde_sq_eq hsum hsym2 hprod]
    simp only [map_sub, map_mul, map_neg, map_ofNat, map_pow]
  have hsqL : (Δ * c₂) ^ 2 = (ι (3 * a₀)) ^ 2 := by
    calc (Δ * c₂) ^ 2 = Δ ^ 2 * c₂ ^ 2 := by ring
      _ = ι ((-4 * a₀ ^ 3 - 27 * b₀ ^ 2) * (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2) := by
            rw [hΔ_sq, hc₂_def, ← map_pow, ← map_mul]
      _ = ι (9 * a₀ ^ 2) := congrArg ι hsq_eq
      _ = (ι (3 * a₀)) ^ 2 := by
            simp only [map_mul, map_ofNat, map_pow]
            ring
  have hΔ_pow : Δ ^ p = -Δ := by
    dsimp only [Δ]
    rw [mul_pow, mul_pow, sub_pow_char, sub_pow_char, sub_pow_char, hp1, hx2p, hx3p]; ring
  have hc2_pow : c₂ ^ p = c₂ := by rw [hc₂_def, ← map_pow, ZMod.pow_card]
  have hrhs_pow : (ι (3 * a₀)) ^ p = ι (3 * a₀) := by rw [← map_pow, ZMod.pow_card]
  have h2L : (2 : L) ≠ 0 := by
    rw [← map_ofNat ι 2]
    exact fun h ↦ h2z (hinj (h.trans (map_zero ι).symm))
  have hΔc₂_zero : Δ * c₂ = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqL with hpos | hneg
    · have hp_eq := congrArg (· ^ p) hpos
      rw [mul_pow, hΔ_pow, hc2_pow, hrhs_pow, ← hpos] at hp_eq
      exact (mul_eq_zero.mp (by
        linear_combination -hp_eq : (2 : L) * (Δ * c₂) = 0)).resolve_left h2L
    · have hp_eq := congrArg (· ^ p) hneg
      rw [mul_pow, hΔ_pow, hc2_pow, (hp.out.odd_of_ne_two hp2).neg_pow, hrhs_pow,
        ← hneg] at hp_eq
      exact (mul_eq_zero.mp (by
        linear_combination -hp_eq : (2 : L) * (Δ * c₂) = 0)).resolve_left h2L
  rcases mul_eq_zero.mp hΔc₂_zero with hΔ0 | hc20
  · exact h12 (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hΔ0).resolve_right
      (sub_ne_zero.mpr h31))).resolve_right (sub_ne_zero.mpr h23)))
  · exact hc2_ne (hinj (by simpa [hc₂_def] using hc20))

/-- Classification of the number of roots in $\mathbb{Z}/p\mathbb{Z}$ ($p \ge 5$) of the reduced
depressed cubic $r^3 + a_0 r - b_0 = 0$ ($a_0, b_0 \neq 0$, $-4 a_0^3 - 27 b_0^2 \neq 0$) via
the Frobenius recurrence term $u_{p-2}$. -/
theorem zmod_cubic_roots_classification {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a₀ b₀ : ZMod p} (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (hD₀ : -4 * a₀ ^ 3 - 27 * b₀ ^ 2 ≠ 0) :
    (Nat.card {r : ZMod p | r ^ 3 + a₀ * r - b₀ = 0} = 3 ↔
        cubicRecurrenceSeq a₀ b₀ (p - 2) = 0) ∧
      (Nat.card {r : ZMod p | r ^ 3 + a₀ * r - b₀ = 0} = 1 ↔
        cubicRecurrenceSeq a₀ b₀ (p - 2) ≠ 0 ∧
          (-4 * a₀ ^ 3 - 27 * b₀ ^ 2) * (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2 ≠ 9 * a₀ ^ 2) ∧
      (Nat.card {r : ZMod p | r ^ 3 + a₀ * r - b₀ = 0} = 0 ↔
        (-4 * a₀ ^ 3 - 27 * b₀ ^ 2) * (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2 = 9 * a₀ ^ 2) := by
  classical
  obtain ⟨hp2, -, -, h3z, -⟩ := prime_five_le_props hp5
  set f : Polynomial (ZMod p) :=
    Polynomial.X ^ 3 + Polynomial.C a₀ * Polynomial.X - Polynomial.C b₀
  let L := f.SplittingField
  let ι : ZMod p →+* L := algebraMap (ZMod p) L
  have hinj : Function.Injective ι := ι.injective
  have hcharL : CharP L p := charP_of_injective_algebraMap hinj p
  have hf_deg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg]; simp [f]
  have hf_splits : (f.map ι).Splits := Polynomial.SplittingField.splits f
  have hcard_roots : (f.map ι).roots.card = 3 := by
    rw [← hf_deg, ← Polynomial.natDegree_map ι]
    exact hf_splits.natDegree_eq_card_roots.symm
  obtain ⟨r₁, r₂, r₃, hroots_eq⟩ := Multiset.card_eq_three.mp hcard_roots
  have hf_prod : f.map ι =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) := by
    have h1 := hf_splits.eq_prod_roots_of_monic (hf_monic.map ι)
    rw [hroots_eq] at h1
    simpa [mul_assoc] using h1
  have hexp :
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) =
      Polynomial.X ^ 3 - Polynomial.C (r₁ + r₂ + r₃) * Polynomial.X ^ 2 +
        Polynomial.C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * Polynomial.X -
        Polynomial.C (r₁ * r₂ * r₃) := by
    simp only [map_add, map_mul]
    ring
  have hsum_r : r₁ + r₂ + r₃ = 0 := by
    have hc2 := congrArg (fun P : Polynomial L ↦ P.coeff 2) (hf_prod.trans hexp)
    have hfr : (Polynomial.X ^ 3 - Polynomial.C (r₁ + r₂ + r₃) * Polynomial.X ^ 2 +
        Polynomial.C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * Polynomial.X -
        Polynomial.C (r₁ * r₂ * r₃)).coeff 2 = -(r₁ + r₂ + r₃) := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]
      norm_num
    rw [show (f.map ι).coeff 2 = 0 by simp [f], hfr] at hc2
    linear_combination hc2
  have hsym2_r : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = ι a₀ := by
    have hc1 := congrArg (fun P : Polynomial L ↦ P.coeff 1) (hf_prod.trans hexp)
    have hfr : (Polynomial.X ^ 3 - Polynomial.C (r₁ + r₂ + r₃) * Polynomial.X ^ 2 +
        Polynomial.C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * Polynomial.X -
        Polynomial.C (r₁ * r₂ * r₃)).coeff 1 = r₁ * r₂ + r₂ * r₃ + r₃ * r₁ := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]
      norm_num
    rw [show (f.map ι).coeff 1 = ι a₀ by simp [f], hfr] at hc1
    exact hc1.symm
  have hprod_r : r₁ * r₂ * r₃ = ι b₀ := by
    have hc0 := congrArg (fun P : Polynomial L ↦ P.coeff 0) (hf_prod.trans hexp)
    have hfr : (Polynomial.X ^ 3 - Polynomial.C (r₁ + r₂ + r₃) * Polynomial.X ^ 2 +
        Polynomial.C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * Polynomial.X -
        Polynomial.C (r₁ * r₂ * r₃)).coeff 0 = -(r₁ * r₂ * r₃) := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]
      norm_num
    rw [show (f.map ι).coeff 0 = -ι b₀ by simp [f], hfr] at hc0
    linear_combination hc0
  have hvand_sq :
      ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 = ι (-4 * a₀ ^ 3 - 27 * b₀ ^ 2) := by
    rw [vandermonde_sq_eq hsum_r hsym2_r hprod_r]
    simp only [map_sub, map_mul, map_neg, map_ofNat, map_pow]
  have hvand_ne : (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁) ≠ 0 := fun h0 ↦ hD₀ (hinj <| by
    rw [map_zero, ← hvand_sq, h0, zero_pow two_ne_zero])
  have hne12 : r₁ ≠ r₂ := fun h ↦ hvand_ne (by simp [h])
  have hne23 : r₂ ≠ r₃ := fun h ↦ hvand_ne (by simp [h])
  have hne31 : r₃ ≠ r₁ := fun h ↦ hvand_ne (by simp [h])
  have hroot_mem (r : L) : r ^ 3 + ι a₀ * r - ι b₀ = 0 ↔ r = r₁ ∨ r = r₂ ∨ r = r₃ := by
    have hev : Polynomial.eval r (f.map ι) = r ^ 3 + ι a₀ * r - ι b₀ := by simp [f]
    rw [← hev, hf_prod]; simp [sub_eq_zero, or_assoc]
  have hr1_eq : r₁ ^ 3 + ι a₀ * r₁ - ι b₀ = 0 := (hroot_mem r₁).mpr (Or.inl rfl)
  have hr2_eq : r₂ ^ 3 + ι a₀ * r₂ - ι b₀ = 0 := (hroot_mem r₂).mpr (Or.inr (Or.inl rfl))
  have hr3_eq : r₃ ^ 3 + ι a₀ * r₃ - ι b₀ = 0 := (hroot_mem r₃).mpr (Or.inr (Or.inr rfl))
  have hrange_iff (r : L) : r ∈ Set.range ι ↔ r ^ p = r := by
    refine ⟨?_, ?_⟩
    · rintro ⟨c, rfl⟩; rw [← map_pow, ZMod.pow_card]
    · intro hp_eq
      let P : Polynomial L := Polynomial.X ^ p - Polynomial.X
      have hP_ne : P ≠ 0 := fun h0 ↦ by
        have hc := congrArg (fun Q : Polynomial L ↦ Q.coeff p) h0
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          Polynomial.coeff_zero] at hc
        split_ifs at hc <;> first | omega | exact one_ne_zero (by rwa [sub_zero] at hc)
      let S : Finset L := Finset.univ.image ι
      have hS_le : S.val ≤ P.roots := by
        rw [Multiset.le_iff_subset S.nodup]
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, ← map_pow, ZMod.pow_card, sub_self]
      have hroots_eq_S : S.val = P.roots := Multiset.eq_of_le_of_card_le hS_le (by
        calc P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
          _ ≤ p := by dsimp only [P]; compute_degree!; omega
          _ = S.val.card := by
              rw [← Finset.card_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
                ZMod.card])
      have hr_mem : r ∈ P.roots := by
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, hp_eq, sub_self]
      rw [← hroots_eq_S, Finset.mem_val, Finset.mem_image] at hr_mem
      obtain ⟨c, _, hc⟩ := hr_mem
      exact ⟨c, hc⟩
  have hfrob_root (r : L) (hr : r ^ 3 + ι a₀ * r - ι b₀ = 0) :
      r ^ p = r₁ ∨ r ^ p = r₂ ∨ r ^ p = r₃ := by
    rw [← hroot_mem]
    have hpow := congrArg (· ^ p) hr
    rw [zero_pow hp.out.ne_zero, sub_pow_char, add_pow_char, ← pow_mul, mul_comm 3 p, pow_mul,
      mul_pow, ← map_pow, ZMod.pow_card, ← map_pow, ZMod.pow_card] at hpow
    exact hpow
  set c₀ : L := ι (b₀ * cubicRecurrenceSeq a₀ b₀ (p - 3))
  set c₁ : L := ι (cubicRecurrenceSeq a₀ b₀ (p - 1))
  set c₂ : L := ι (cubicRecurrenceSeq a₀ b₀ (p - 2))
  have hfrob_poly (r : L) (hr : r ^ 3 + ι a₀ * r - ι b₀ = 0) :
      r ^ p = c₀ + c₁ * r + c₂ * r ^ 2 := by
    have hdvd := X_pow_mod_cubic a₀ b₀ (p - 4)
    rw [show p - 4 + 4 = p by omega, show p - 4 + 1 = p - 3 by omega,
      show p - 4 + 3 = p - 1 by omega, show p - 4 + 2 = p - 2 by omega] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hmap := congrArg (Polynomial.eval r ∘ Polynomial.map ι) hq
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C] at hmap
    rw [hr, zero_mul, sub_eq_zero] at hmap
    exact hmap
  have hcard_eq : Nat.card {r : ZMod p | r ^ 3 + a₀ * r - b₀ = 0} =
      Nat.card {r : L | r ^ 3 + ι a₀ * r - ι b₀ = 0 ∧ r ^ p = r} := by
    let ψ : {r : ZMod p // r ^ 3 + a₀ * r - b₀ = 0} →
        {r : L // r ^ 3 + ι a₀ * r - ι b₀ = 0 ∧ r ^ p = r} :=
      fun r ↦ ⟨ι r.1, by simpa using congrArg ι r.2, (hrange_iff (ι r.1)).mp ⟨r.1, rfl⟩⟩
    refine Nat.card_congr (Equiv.ofBijective ψ
      ⟨fun a b h ↦ Subtype.ext (hinj (congrArg Subtype.val h)), fun ⟨y, hy1, hy2⟩ ↦ ?_⟩)
    obtain ⟨c, rfl⟩ := (hrange_iff y).mpr hy2
    exact ⟨⟨c, hinj (by simpa using hy1)⟩, Subtype.ext rfl⟩
  have h2_imp (x₁ x₂ x₃ : L) (hsum : x₁ + x₂ + x₃ = 0) (hp1 : x₁ ^ p = x₁) (hp2' : x₂ ^ p = x₂) :
      x₃ ^ p = x₃ := by
    have hx3 : x₃ = -(x₁ + x₂) := by linear_combination hsum
    rw [hx3, (hp.out.odd_of_ne_two hp2).neg_pow, add_pow_char, hp1, hp2']
  have hno_swap (x₁ x₂ x₃ : L) (hsum : x₁ + x₂ + x₃ = 0)
      (h12 : x₁ ^ p = x₂) (h21 : x₂ ^ p = x₁) : x₃ ^ p = x₃ := by
    have hx3 : x₃ = -(x₁ + x₂) := by linear_combination hsum
    rw [hx3, (hp.out.odd_of_ne_two hp2).neg_pow, add_pow_char, h12, h21, add_comm]
  have hc_cases :
      (Nat.card {r : ZMod p | r ^ 3 + a₀ * r - b₀ = 0} = 3 ∧
          cubicRecurrenceSeq a₀ b₀ (p - 2) = 0) ∨
      (Nat.card {r : ZMod p | r ^ 3 + a₀ * r - b₀ = 0} = 1 ∧
          cubicRecurrenceSeq a₀ b₀ (p - 2) ≠ 0 ∧
          (-4 * a₀ ^ 3 - 27 * b₀ ^ 2) * (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2 ≠ 9 * a₀ ^ 2) ∨
      (Nat.card {r : ZMod p | r ^ 3 + a₀ * r - b₀ = 0} = 0 ∧
          (-4 * a₀ ^ 3 - 27 * b₀ ^ 2) * (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2 = 9 * a₀ ^ 2) := by
    by_cases hp1 : r₁ ^ p = r₁
    · by_cases hp2' : r₂ ^ p = r₂
      · have hp3' := h2_imp r₁ r₂ r₃ hsum_r hp1 hp2'
        have he1 : c₂ * r₁ ^ 2 + (c₁ - 1) * r₁ + c₀ = 0 := by
          have := hfrob_poly r₁ hr1_eq; rw [hp1] at this; linear_combination -this
        have he2 : c₂ * r₂ ^ 2 + (c₁ - 1) * r₂ + c₀ = 0 := by
          have := hfrob_poly r₂ hr2_eq; rw [hp2'] at this; linear_combination -this
        have he3 : c₂ * r₃ ^ 2 + (c₁ - 1) * r₃ + c₀ = 0 := by
          have := hfrob_poly r₃ hr3_eq; rw [hp3'] at this; linear_combination -this
        have hc2_0 : c₂ * ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) = 0 := by
          linear_combination -(r₂ - r₃) * he1 - (r₃ - r₁) * he2 - (r₁ - r₂) * he3
        have hset : {r : L | r ^ 3 + ι a₀ * r - ι b₀ = 0 ∧ r ^ p = r} =
            (({r₁, r₂, r₃} : Finset L) : Set L) := by
          ext r
          simp only [Set.mem_ofPred_eq, hroot_mem, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl | rfl <;> assumption⟩⟩
        have hcard3 : ({r₁, r₂, r₃} : Finset L).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]; simp [hne12, hne31.symm]
        refine Or.inl ⟨?_,
          hinj (by simpa [c₂] using (mul_eq_zero.mp hc2_0).resolve_right hvand_ne)⟩
        rw [hcard_eq, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard3]
      · have hp3' : r₃ ^ p ≠ r₃ :=
          fun h3 ↦ hp2' (h2_imp r₁ r₃ r₂ (by linear_combination hsum_r) hp1 h3)
        have hset : {r : L | r ^ 3 + ι a₀ * r - ι b₀ = 0 ∧ r ^ p = r} = {r₁} := by
          ext r; simp only [Set.mem_ofPred_eq, hroot_mem, Set.mem_singleton_iff]
          exact ⟨fun ⟨hr, hrp⟩ ↦ hr.resolve_right (fun h23' ↦ h23'.elim (fun h ↦ hp2' (h ▸ hrp))
            (fun h ↦ hp3' (h ▸ hrp))), fun h ↦ ⟨Or.inl h, h ▸ hp1⟩⟩
        refine Or.inr (Or.inl ⟨?_,
          zmod_cubic_one_root_aux hp5 hb₀ ι hinj rfl hsum_r hsym2_r hprod_r
            hr1_eq hr2_eq hr3_eq hne12 hne23 hne31 hp1 hp2' hp3' hfrob_root hfrob_poly⟩)
        rw [hcard_eq, hset, Nat.card_unique]
    · by_cases hp2' : r₂ ^ p = r₂
      · have hp3' : r₃ ^ p ≠ r₃ :=
          fun h3 ↦ hp1 (h2_imp r₂ r₃ r₁ (by linear_combination hsum_r) hp2' h3)
        have hset : {r : L | r ^ 3 + ι a₀ * r - ι b₀ = 0 ∧ r ^ p = r} = {r₂} := by
          ext r; simp only [Set.mem_ofPred_eq, hroot_mem, Set.mem_singleton_iff]
          exact ⟨fun ⟨hr, hrp⟩ ↦ (hr.resolve_left fun h ↦ hp1 (h ▸ hrp)).resolve_right
            fun h ↦ hp3' (h ▸ hrp), fun h ↦ ⟨Or.inr (Or.inl h), h ▸ hp2'⟩⟩
        refine Or.inr (Or.inl ⟨?_, zmod_cubic_one_root_aux hp5 hb₀ ι hinj rfl
          (by linear_combination hsum_r) (by linear_combination hsym2_r)
          (by linear_combination hprod_r) hr2_eq hr3_eq hr1_eq hne23 hne31 hne12
          hp2' hp3' hp1
          (fun r hr ↦ by
            rcases hfrob_root r hr with h | h | h
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h))
          hfrob_poly⟩)
        rw [hcard_eq, hset, Nat.card_unique]
      · by_cases hp3' : r₃ ^ p = r₃
        · have hset : {r : L | r ^ 3 + ι a₀ * r - ι b₀ = 0 ∧ r ^ p = r} = {r₃} := by
            ext r; simp only [Set.mem_ofPred_eq, hroot_mem, Set.mem_singleton_iff]
            exact ⟨fun ⟨hr, hrp⟩ ↦ (hr.resolve_left fun h ↦ hp1 (h ▸ hrp)).resolve_left
              fun h ↦ hp2' (h ▸ hrp), fun h ↦ ⟨Or.inr (Or.inr h), h ▸ hp3'⟩⟩
          refine Or.inr (Or.inl ⟨?_, zmod_cubic_one_root_aux hp5 hb₀ ι hinj rfl
            (by linear_combination hsum_r) (by linear_combination hsym2_r)
            (by linear_combination hprod_r) hr3_eq hr1_eq hr2_eq hne31 hne12 hne23
            hp3' hp1 hp2'
            (fun r hr ↦ by
              rcases hfrob_root r hr with h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact Or.inl h)
            hfrob_poly⟩)
          rw [hcard_eq, hset, Nat.card_unique]
        · have hcycle : (r₁ ^ p = r₂ ∧ r₂ ^ p = r₃ ∧ r₃ ^ p = r₁) ∨
              (r₁ ^ p = r₃ ∧ r₃ ^ p = r₂ ∧ r₂ ^ p = r₁) := by
            rcases hfrob_root r₁ hr1_eq with h11 | h12 | h13
            · exact absurd h11 hp1
            · have h23' : r₂ ^ p = r₃ := by
                rcases hfrob_root r₂ hr2_eq with h | h | h
                · exact absurd (hno_swap r₁ r₂ r₃ hsum_r h12 h) hp3'
                · exact absurd h hp2'
                · exact h
              have h31' : r₃ ^ p = r₁ := by
                rcases hfrob_root r₃ hr3_eq with h | h | h
                · exact h
                · exact absurd (hno_swap r₂ r₃ r₁ (by linear_combination hsum_r) h23' h) hp1
                · exact absurd h hp3'
              exact Or.inl ⟨h12, h23', h31'⟩
            · have h32' : r₃ ^ p = r₂ := by
                rcases hfrob_root r₃ hr3_eq with h | h | h
                · exact absurd (hno_swap r₁ r₃ r₂ (by linear_combination hsum_r) h13 h) hp2'
                · exact h
                · exact absurd h hp3'
              have h21' : r₂ ^ p = r₁ := by
                rcases hfrob_root r₂ hr2_eq with h | h | h
                · exact h
                · exact absurd h hp2'
                · exact absurd (hno_swap r₃ r₂ r₁ (by linear_combination hsum_r) h32' h) hp1
              exact Or.inr ⟨h13, h32', h21'⟩
          have he1 := hfrob_poly r₁ hr1_eq
          have he2 := hfrob_poly r₂ hr2_eq
          have he3 := hfrob_poly r₃ hr3_eq
          have heq : (-4 * a₀ ^ 3 - 27 * b₀ ^ 2) *
              (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2 = 9 * a₀ ^ 2 := by
            apply hinj
            have hlhs :
                ι ((-4 * a₀ ^ 3 - 27 * b₀ ^ 2) * (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2) =
                  (c₂ * ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁))) ^ 2 := by
              rw [map_mul, ← hvand_sq, map_pow]
              ring
            rw [hlhs, show ι (9 * a₀ ^ 2) = (3 * ι a₀) ^ 2 by
              simp only [map_mul, map_ofNat, map_pow]; ring]
            rcases hcycle with ⟨h12, h23, h31⟩ | ⟨h13, h32, h21⟩
            · rw [h12] at he1; rw [h23] at he2; rw [h31] at he3
              have hlin : c₂ * ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) = 3 * ι a₀ := by
                linear_combination (r₂ - r₃) * he1 + (r₃ - r₁) * he2 + (r₁ - r₂) * he3 -
                  (r₁ + r₂ + r₃) * hsum_r + 3 * hsym2_r
              rw [hlin]
            · rw [h13] at he1; rw [h32] at he3; rw [h21] at he2
              have hlin : c₂ * ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) = -(3 * ι a₀) := by
                linear_combination (r₂ - r₃) * he1 + (r₃ - r₁) * he2 + (r₁ - r₂) * he3 +
                  (r₁ + r₂ + r₃) * hsum_r - 3 * hsym2_r
              rw [hlin, neg_sq]
          have hempty : IsEmpty {r : L | r ^ 3 + ι a₀ * r - ι b₀ = 0 ∧ r ^ p = r} := by
            refine ⟨fun ⟨r, hr, hrp⟩ ↦ ?_⟩
            rcases (hroot_mem r).mp hr with rfl | rfl | rfl
            · exact hp1 hrp
            · exact hp2' hrp
            · exact hp3' hrp
          refine Or.inr (Or.inr ⟨?_, heq⟩)
          rw [hcard_eq]; exact Nat.card_of_isEmpty
  have h9a0_ne : 9 * a₀ ^ 2 ≠ 0 := by
    rw [show (9 : ZMod p) = 3 ^ 2 by norm_num]
    exact mul_ne_zero (pow_ne_zero 2 h3z) (pow_ne_zero 2 ha₀)
  rcases hc_cases with ⟨hc3, hu0⟩ | ⟨hc1, hu_ne, hneq⟩ | ⟨hc0, heq⟩
  · refine ⟨⟨fun _ ↦ hu0, fun _ ↦ hc3⟩, ⟨fun h ↦ absurd h (by omega), fun ⟨hu_ne, _⟩ ↦
      absurd hu0 hu_ne⟩, ⟨fun h ↦ absurd h (by omega), fun heq ↦ ?_⟩⟩
    rw [hu0, zero_pow two_ne_zero, mul_zero] at heq
    exact absurd heq.symm h9a0_ne
  · refine ⟨⟨fun h ↦ absurd h (by omega), fun hu0 ↦ absurd hu0 hu_ne⟩,
      ⟨fun _ ↦ ⟨hu_ne, hneq⟩, fun _ ↦ hc1⟩,
      ⟨fun h ↦ absurd h (by omega), fun heq ↦ absurd heq hneq⟩⟩
  · refine ⟨⟨fun h ↦ absurd h (by omega), fun hu0 ↦ ?_⟩,
      ⟨fun h ↦ absurd h (by omega), fun ⟨_, hneq⟩ ↦ absurd heq hneq⟩,
      ⟨fun _ ↦ heq, fun _ ↦ hc0⟩⟩
    rw [hu0, zero_pow two_ne_zero, mul_zero] at heq
    exact absurd heq.symm h9a0_ne

/-- Exact cube-root count in $\mathbb{Z}/p\mathbb{Z}$ ($p \ge 5$) for nonzero $b_0$. -/
theorem natCard_zmod_cube_eq {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {b₀ : ZMod p} (hb₀ : b₀ ≠ 0) :
    Nat.card {r : ZMod p | r ^ 3 = b₀} =
      if p % 3 = 1 ∧ b₀ ^ ((p - 1) / 3) = 1 then 3 else if p % 3 = 2 then 1 else 0 := by
  classical
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have hndvd : ¬ 3 ∣ p := fun hdvd ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp hdvd; omega
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hpow_rep : ∀ u : (ZMod p)ˣ, ∃ k < p - 1, g ^ k = u := by
    intro u
    obtain ⟨k_int, hk_int⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hk_mod : ((k_int % (p - 1 : ℕ)).toNat : ℤ) = k_int % (p - 1 : ℕ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    refine ⟨(k_int % (p - 1 : ℕ)).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos k_int (by omega : (0 : ℤ) < (p - 1 : ℕ)); omega
    · rw [← hk_int, ← zpow_natCast, hk_mod]
      conv_rhs => rw [← Int.emod_add_mul_ediv k_int (p - 1 : ℕ)]
      rw [zpow_add, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow, mul_one]
  let ub : (ZMod p)ˣ := Units.mk0 b₀ hb₀
  obtain ⟨m, hm_lt, hm⟩ := hpow_rep ub
  have hcard_cube : Nat.card {r : ZMod p | r ^ 3 = b₀} =
      Nat.card {k : ℕ | k < p - 1 ∧ (3 * k) % (p - 1) = m} := by
    let ψ : {k : ℕ // k < p - 1 ∧ (3 * k) % (p - 1) = m} → {r : ZMod p // r ^ 3 = b₀} :=
      fun k ↦ ⟨((g ^ k.1 : (ZMod p)ˣ) : ZMod p), by
        have hpow : (g ^ k.1) ^ 3 = ub := by
          rw [← pow_mul, mul_comm k.1 3, ← hm]
          exact pow_eq_pow_iff_modEq.mpr (by rw [hord, Nat.ModEq, k.2.2, Nat.mod_eq_of_lt hm_lt])
        exact congrArg Units.val hpow⟩
    refine (Nat.card_congr (Equiv.ofBijective ψ
      ⟨fun k₁ k₂ h ↦ Subtype.ext ?_, fun ⟨r, hr⟩ ↦ ?_⟩)).symm
    · have hmod := pow_eq_pow_iff_modEq.mp (Units.ext (congrArg Subtype.val h))
      rw [hord, Nat.ModEq, Nat.mod_eq_of_lt k₁.2.1, Nat.mod_eq_of_lt k₂.2.1] at hmod
      exact hmod
    · have hr0 : r ≠ 0 := fun h0 ↦ hb₀ (by rw [← hr, h0]; norm_num)
      obtain ⟨k, hk_lt, hk_eq⟩ := hpow_rep (Units.mk0 r hr0)
      have hpow : g ^ (3 * k) = g ^ m := by
        calc g ^ (3 * k) = (g ^ k) ^ 3 := by rw [mul_comm, pow_mul]
          _ = (Units.mk0 r hr0) ^ 3 := by rw [hk_eq]
          _ = ub := Units.ext hr
          _ = g ^ m := hm.symm
      have hmod := pow_eq_pow_iff_modEq.mp hpow
      rw [hord, Nat.ModEq, Nat.mod_eq_of_lt hm_lt] at hmod
      exact ⟨⟨k, hk_lt, hmod⟩, Subtype.ext (congrArg Units.val hk_eq)⟩
  rw [hcard_cube]
  rcases hmod3 with hmod1 | hmod2
  · have hq : p - 1 = 3 * ((p - 1) / 3) := by omega
    set q := (p - 1) / 3
    have hq_pos : 0 < q := by omega
    have hb_pow_iff : b₀ ^ q = 1 ↔ 3 ∣ m := by
      have hu_iff : b₀ ^ q = 1 ↔ ub ^ q = 1 := by
        rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
        rfl
      rw [hu_iff, ← hm, ← pow_mul, pow_eq_one_iff_modEq, hord, hq, Nat.modEq_zero_iff_dvd,
        Nat.mul_dvd_mul_iff_right hq_pos]
    by_cases h3m : 3 ∣ m
    · have hb1 : b₀ ^ q = 1 := hb_pow_iff.mpr h3m
      obtain ⟨r₀, rfl⟩ := h3m
      have hr₀_lt : r₀ < q := by omega
      have hset : {k : ℕ | k < p - 1 ∧ (3 * k) % (p - 1) = 3 * r₀} =
          (({r₀, r₀ + q, r₀ + 2 * q} : Finset ℕ) : Set ℕ) := by
        ext k
        simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [hq, Nat.mul_mod_mul_left 3 k q, Nat.mul_right_inj (by decide : 3 ≠ 0)]
        refine ⟨?_, ?_⟩
        · rintro ⟨hk_lt, hk_mod⟩
          have hkq : k / q < 3 := Nat.div_lt_of_lt_mul (by linarith)
          have hq_div : k / q = 0 ∨ k / q = 1 ∨ k / q = 2 := by
            match k / q, hkq with
            | 0, _ => exact Or.inl rfl
            | 1, _ => exact Or.inr (Or.inl rfl)
            | 2, _ => exact Or.inr (Or.inr rfl)
          rw [← Nat.div_add_mod k q]
          rcases hq_div with h | h | h
          · rw [h, mul_zero, zero_add, hk_mod]; exact Or.inl rfl
          · rw [h, mul_one, hk_mod, add_comm]; exact Or.inr (Or.inl rfl)
          · rw [h, mul_comm q 2, hk_mod, add_comm]; exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨by omega, Nat.mod_eq_of_lt hr₀_lt⟩
          · exact ⟨by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr₀_lt]⟩
          · exact ⟨by omega, by
              rw [show r₀ + 2 * q = r₀ + q * 2 by ring, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt hr₀_lt]⟩
      have hcard3 : ({r₀, r₀ + q, r₀ + 2 * q} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp <;> omega
      rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard3,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmod1, hb1⟩ h]
    · have hb_ne1 : b₀ ^ q ≠ 1 := fun h ↦ h3m (hb_pow_iff.mp h)
      have hempty : IsEmpty {k : ℕ | k < p - 1 ∧ (3 * k) % (p - 1) = m} := by
        refine ⟨fun ⟨k, hk⟩ ↦ h3m ?_⟩
        rw [hq] at hk
        have hdvd3' : 3 ∣ 3 * q := ⟨q, rfl⟩
        have hmod3' := congrArg (· % 3) hk.2
        rw [Nat.mod_mod_of_dvd _ hdvd3', Nat.mul_mod_right] at hmod3'
        exact Nat.dvd_of_mod_eq_zero hmod3'.symm
      rw [Nat.card_of_isEmpty, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hb_ne1,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  · let : NeZero (p - 1) := ⟨by omega⟩
    have hcop : Nat.Coprime 3 (p - 1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have h3u : IsUnit (3 : ZMod (p - 1)) := (ZMod.isUnit_iff_coprime 3 (p - 1)).mpr hcop
    let φ : ({k : ℕ | k < p - 1 ∧ (3 * k) % (p - 1) = m} : Set ℕ) →
        ({r : ZMod (p - 1) | 3 * r = (m : ZMod (p - 1))} : Set (ZMod (p - 1))) :=
      fun k ↦ ⟨(k.1 : ZMod (p - 1)), by
        have hcast : ((3 * k.1 : ℕ) : ZMod (p - 1)) = (m : ZMod (p - 1)) :=
          (ZMod.natCast_eq_natCast_iff' (3 * k.1) m (p - 1)).mpr
            (by rw [k.2.2, Nat.mod_eq_of_lt hm_lt])
        simpa only [Set.mem_ofPred_eq, Nat.cast_mul, Nat.cast_ofNat] using hcast⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun k₁ k₂ h ↦ Subtype.ext ?_, fun r ↦ ?_⟩
      · have hval := congrArg (fun x : ZMod (p - 1) ↦ x.val) (congrArg Subtype.val h)
        simpa [φ, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.2.1, Nat.mod_eq_of_lt k₂.2.1] using hval
      · refine ⟨⟨r.1.val, ZMod.val_lt r.1, ?_⟩, Subtype.ext (ZMod.natCast_zmod_val r.1)⟩
        have hcast : ((3 * r.1.val : ℕ) : ZMod (p - 1)) = (m : ZMod (p - 1)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
          exact r.2
        have hmod := (ZMod.natCast_eq_natCast_iff' (3 * r.1.val) m (p - 1)).mp hcast
        rwa [Nat.mod_eq_of_lt hm_lt] at hmod
    let u3 := h3u.unit
    have hu3 : (u3 : ZMod (p - 1)) = 3 := h3u.unit_spec
    have hset : {r : ZMod (p - 1) | 3 * r = (m : ZMod (p - 1))} =
        {((u3⁻¹ : (ZMod (p - 1))ˣ) : ZMod (p - 1)) * (m : ZMod (p - 1))} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [← hu3] at h
        calc r = ((u3⁻¹ : (ZMod (p - 1))ˣ) : ZMod (p - 1)) * ((u3 : ZMod (p - 1)) * r) := by
              rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          _ = ((u3⁻¹ : (ZMod (p - 1))ˣ) : ZMod (p - 1)) * (m : ZMod (p - 1)) := by rw [h]
      · rw [h, ← mul_assoc, ← hu3, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [Nat.card_congr (Equiv.ofBijective φ hbij), hset, Nat.card_unique,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd hmod2 h]

end FiniteFieldCubic

end Papers.arxiv_2207_04379
