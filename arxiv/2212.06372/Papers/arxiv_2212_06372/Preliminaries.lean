module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kisan Bhoi and Prasanta Kumar Ray,
"On the Diophantine equation $B_{n_{1}}+B_{n_{2}}=2^{a_{1}}+2^{a_{2}}+2^{a_{3}}$",
arXiv:2212.06372 (v1), https://arxiv.org/abs/2212.06372 (DOI: 10.46298/cm.10476).
Original paper copyright (c) 2022-2023 Kisan Bhoi and Prasanta Kumar Ray, arXiv source licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import PaperLib.NumberTheory.Transcendental.ApproximationLattice
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions

import PaperLib.NumberTheory.Height.PolyEval
import PaperLib.NumberTheory.Zsqrtd.PellUnitHeight
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Preliminaries for $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$

This module formalizes the algebraic number theory, height, linear-forms-in-logarithms,
Baker–Davenport continued-fraction reduction, and analytic auxiliary tools from Section 2 and
Section 3 of Kisan Bhoi and Prasanta Kumar Ray,
*On the Diophantine equation $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$*
(`arXiv:2212.06372v1`):

1. **Absolute logarithmic Weil heights and $\mathbb{Q}(\sqrt{2})$**: reduced-rational evaluation,
   sum, product, quotient, and $\mathbb{Z}$-power laws for `NumberField.absLogHeight₁` over
   finite-dimensional subfields of $\mathbb{R}$, the real quadratic subfield
   `Papers.arxiv_2212_06372.sqrtTwoField` ($[\mathbb{Q}(\sqrt{2}) : \mathbb{Q}] = 2$), exact
   heights of $2$, $4\sqrt{2}$, and $3 + \sqrt{8}$, and a unified $\mathbb{Q}(\sqrt{2})$
   Galois-conjugation nonvanishing criterion covering all multiplicative linear forms in
   Section 3.1.
2. **Matveev's lower bound for linear forms in real logarithms**: explicit three- and $l$-term
   lower bounds over finite-dimensional real number fields $L \subseteq \mathbb{R}$, deduced from
   `PaperLib.Real.matveev_linearForm_log` and `PaperLib.Real.satisfiesMatveevBound_of_ne_zero`
   (`PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`).
3. **Dujella–Pethő Baker–Davenport reduction**: nearest-integer distance complements for
   `Real.distInt`, the general integer linear-form elimination lemma, and the continued-fraction
   convergent reduction lemma for irrational slopes.
4. **Gúzman Sánchez–Luca logarithmic-power inequality** and **exponential linearization** bounds.

## Axioms

- `Papers.arxiv_2212_06372.matveev_theorem` and
  `Papers.arxiv_2212_06372.matveev_theorem_of_ne_zero` depend on the registered `PaperLib`
  megatheorem `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`
  (`PaperLib.NumberTheory.DiophantineApproximation.Matveev`, via
  `PaperLib.Real.matveev_linearForm_log` in
  `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`).
- All other declarations in this module use standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) alone.

## Main declarations

- `Papers.arxiv_2212_06372.absLogHeight₁_rat_div`,
  `Papers.arxiv_2212_06372.absLogHeight₁_coe_add_le`,
  `Papers.arxiv_2212_06372.absLogHeight₁_coe_mul_le`,
  `Papers.arxiv_2212_06372.absLogHeight₁_coe_div_le`,
  `Papers.arxiv_2212_06372.absLogHeight₁_coe_zpow`: rational formula and arithmetic inequalities
  for `NumberField.absLogHeight₁`.
- `Papers.arxiv_2212_06372.sqrtTwoField`, `Papers.arxiv_2212_06372.sqrtTwoField_def`,
  `Papers.arxiv_2212_06372.instFiniteDimensionalSqrtTwoField`,
  `Papers.arxiv_2212_06372.finrank_sqrtTwoField`,
  `Papers.arxiv_2212_06372.sqrt_two_mem_sqrtTwoField`,
  `Papers.arxiv_2212_06372.sqrt_eight_eq_two_mul_sqrt_two`,
  `Papers.arxiv_2212_06372.sqrt_eight_mem_sqrtTwoField`,
  `Papers.arxiv_2212_06372.two_mem_sqrtTwoField`,
  `Papers.arxiv_2212_06372.four_mul_sqrt_two_mem_sqrtTwoField`,
  `Papers.arxiv_2212_06372.three_add_sqrt_eight_mem_sqrtTwoField`: the quadratic intermediate
  field $\mathbb{Q}(\sqrt{2}) \subseteq \mathbb{R}$, degree $2$, and generator memberships.
- `Papers.arxiv_2212_06372.absLogHeight₁_two_real`,
  `Papers.arxiv_2212_06372.absLogHeight₁_four_mul_sqrt_two`,
  `Papers.arxiv_2212_06372.absLogHeight₁_three_add_sqrt_eight`: exact logarithmic Weil heights of
  $2$, $4\sqrt{2}$, and $3 + \sqrt{8}$.
- `Papers.arxiv_2212_06372.zpow_linComb_three_add_sqrt_eight_ne_mul_sqrt_two`:
  Galois-conjugation nonvanishing of
  $c_1 (3 + \sqrt{8})^{n_1} + c_2 (3 + \sqrt{8})^{n_2} - c_3 \sqrt{2}$ for $c_1, c_3 > 0$ and
  $c_2 \ge 0$.
- `Papers.arxiv_2212_06372.matveev_theorem`,
  `Papers.arxiv_2212_06372.matveev_theorem_of_ne_zero`: Matveev's lower bound for nonzero
  exponents and its support-reduced extension allowing zero exponents.
- `Papers.arxiv_2212_06372.exists_int_abs_sub_eq_distInt`,
  `Papers.arxiv_2212_06372.le_distInt`,
  `Papers.arxiv_2212_06372.not_abs_linearForm_lt_of_distInt_sub_pos`,
  `Papers.arxiv_2212_06372.baker_davenport_dujella_petho`: nearest-integer distance complements
  and Dujella–Pethő Baker–Davenport reduction.
- `Papers.arxiv_2212_06372.lt_two_rpow_mul_log_rpow`: Gúzman Sánchez–Luca bound
  $L < 2^r H (\log H)^r$.
- `Papers.arxiv_2212_06372.abs_div_lt_of_abs_exp_sub_one_lt`,
  `Papers.arxiv_2212_06372.abs_linearFormInLog_div_lt_of_abs_prod_zpow_sub_one_lt`: rescaled
  exponential linearization bounds complementing `Real.abs_lt_two_mul_of_abs_exp_sub_one_lt`.

## Source correspondence

- `CiM-919-Bhoi_Ray.tex`, Section 2, lines 148–160:
  `Papers.arxiv_2212_06372.absLogHeight₁_rat_div`,
  `Papers.arxiv_2212_06372.absLogHeight₁_coe_add_le`,
  `Papers.arxiv_2212_06372.absLogHeight₁_coe_mul_le`,
  `Papers.arxiv_2212_06372.absLogHeight₁_coe_div_le`,
  `Papers.arxiv_2212_06372.absLogHeight₁_coe_zpow`.
- `CiM-919-Bhoi_Ray.tex`, Section 3.1, lines 268–279:
  `Papers.arxiv_2212_06372.sqrtTwoField`, `Papers.arxiv_2212_06372.finrank_sqrtTwoField`,
  `Papers.arxiv_2212_06372.absLogHeight₁_two_real`,
  `Papers.arxiv_2212_06372.absLogHeight₁_four_mul_sqrt_two`,
  `Papers.arxiv_2212_06372.absLogHeight₁_three_add_sqrt_eight`,
  `Papers.arxiv_2212_06372.zpow_linComb_three_add_sqrt_eight_ne_mul_sqrt_two`.
- `CiM-919-Bhoi_Ray.tex`, Theorem 2.1 (lines 162–172): `Papers.arxiv_2212_06372.matveev_theorem`,
  `Papers.arxiv_2212_06372.matveev_theorem_of_ne_zero`.
- `CiM-919-Bhoi_Ray.tex`, Lemma 2.2 (lines 175–184): `Real.distInt` (re-exported from
  `PaperLib.NumberTheory.Analytic.FareyArcs.Defs`),
  `Papers.arxiv_2212_06372.exists_int_abs_sub_eq_distInt`,
  `Papers.arxiv_2212_06372.le_distInt`,
  `Papers.arxiv_2212_06372.not_abs_linearForm_lt_of_distInt_sub_pos`,
  `Papers.arxiv_2212_06372.baker_davenport_dujella_petho`.
- `CiM-919-Bhoi_Ray.tex`, Lemma 2.3 (lines 186–191):
  `Papers.arxiv_2212_06372.lt_two_rpow_mul_log_rpow`.
- `CiM-919-Bhoi_Ray.tex`, Section 3.2, line 599:
  `Real.abs_lt_two_mul_of_abs_exp_sub_one_lt` (re-exported from
  `PaperLib.NumberTheory.Transcendental.ApproximationLattice`),
  `Papers.arxiv_2212_06372.abs_div_lt_of_abs_exp_sub_one_lt`,
  `Papers.arxiv_2212_06372.abs_linearFormInLog_div_lt_of_abs_prod_zpow_sub_one_lt`.

## Formalization notes

- **Formalization notes on zero exponents, nonnegative Baker–Davenport variables, and exponential
  linearization**:
  1. Theorem 2.1 assumes nonzero integer exponents $b_1, \dots, b_l$, while
     Section 3.1 Steps 4–6 apply it with $b_1 = n_2$ where $n_2 \ge 0$ may vanish; alongside
     `Papers.arxiv_2212_06372.matveev_theorem`,
     `Papers.arxiv_2212_06372.matveev_theorem_of_ne_zero` handles arbitrary integer tuples
     whenever $\prod_i \eta_i^{b_i} - 1 \ne 0$.
  2. Lemma 2.2 restricts to positive integers $u, v, w$, while Section 3.2
     Steps 4–6 invoke the reduction with $u = n_2 \ge 0$ and $v = a_2 \ge 0$; alongside the exact
     statement `Papers.arxiv_2212_06372.baker_davenport_dujella_petho`,
     `Papers.arxiv_2212_06372.not_abs_linearForm_lt_of_distInt_sub_pos` proves the bound for all
     $u, v, w \in \mathbb{Z}$ with $|u| \le M$.
  3. On line 599, passing from $|e^z - 1| < y$ to $|z| < 2 y$ uses the threshold $y \le 1/2$
     verified on line 598, which is stated explicitly in
     `Real.abs_lt_two_mul_of_abs_exp_sub_one_lt` and
     `Papers.arxiv_2212_06372.abs_div_lt_of_abs_exp_sub_one_lt`.
-/

public section

namespace Papers.arxiv_2212_06372

/-! ### Logarithmic Weil height formulas and subfield arithmetic -/

/-- For coprime $a \in \mathbb{Z}$ and $b \in \mathbb{N}$ with $1 < b$, the absolute logarithmic
Weil height of $a / b \in \mathbb{R}$ equals $\log \max(|a|, b)$. -/
theorem absLogHeight₁_rat_div {a : ℤ} {b : ℕ} (hb : 1 < b) (hgcd : Int.gcd a b = 1) :
    NumberField.absLogHeight₁ ((a : ℝ) / (b : ℝ)) = Real.log (max |(a : ℝ)| (b : ℝ)) := by
  have hb0 : (0 : ℤ) < (b : ℤ) := Int.lt_trans Int.zero_lt_one (Int.ofNat_lt.mpr hb)
  have hcop : Nat.Coprime a.natAbs (b : ℤ).natAbs :=
    Nat.coprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hgcd)
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hcast : ((a : ℝ) / (b : ℝ)) = (q : ℝ) := by simp [q]
  have hnum : q.num = a := by simpa [q] using Rat.num_div_eq_of_coprime hb0 hcop
  have hden : q.den = b := by simpa [q] using Rat.den_div_eq_of_coprime hb0 hcop
  rw [hcast, NumberField.absLogHeight₁_ratCast, Rat.logHeight₁_eq_log_max, hnum, hden,
    Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]

section IntermediateFieldArithmetic

variable {E : IntermediateField ℚ ℝ} [FiniteDimensional ℚ E]

private lemma isAlgebraic_coe (η : E) : IsAlgebraic ℚ (η : ℝ) := by
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.of_finite ℚ E
  exact IsAlgebraic.algHom E.val (Algebra.IsAlgebraic.isAlgebraic η)

/-- Logarithmic Weil height triangle inequality $h(\eta + \gamma) \le h(\eta) + h(\gamma) + \log 2$
for elements $\eta, \gamma$ of a finite-dimensional intermediate field $E \subseteq \mathbb{R}$
over $\mathbb{Q}$. -/
theorem absLogHeight₁_coe_add_le (η γ : E) :
    NumberField.absLogHeight₁ ((η + γ : E) : ℝ) ≤
      NumberField.absLogHeight₁ (η : ℝ) + NumberField.absLogHeight₁ (γ : ℝ) + Real.log 2 := by
  have h := NumberField.absLogHeight₁_add_le (isAlgebraic_coe η) (isAlgebraic_coe γ)
  rw [IntermediateField.coe_add]
  linarith

/-- Logarithmic Weil height subadditivity $h(\eta \gamma) \le h(\eta) + h(\gamma)$ for elements
$\eta, \gamma$ of a finite-dimensional intermediate field $E \subseteq \mathbb{R}$ over
$\mathbb{Q}$. -/
theorem absLogHeight₁_coe_mul_le (η γ : E) :
    NumberField.absLogHeight₁ ((η * γ : E) : ℝ) ≤
      NumberField.absLogHeight₁ (η : ℝ) + NumberField.absLogHeight₁ (γ : ℝ) := by
  rw [IntermediateField.coe_mul]
  exact NumberField.absLogHeight₁_mul_le (isAlgebraic_coe η) (isAlgebraic_coe γ)

/-- Logarithmic Weil height quotient bound $h(\eta / \gamma) \le h(\eta) + h(\gamma)$ for elements
$\eta, \gamma$ of a finite-dimensional intermediate field $E \subseteq \mathbb{R}$ over
$\mathbb{Q}$. -/
theorem absLogHeight₁_coe_div_le (η γ : E) :
    NumberField.absLogHeight₁ ((η / γ : E) : ℝ) ≤
      NumberField.absLogHeight₁ (η : ℝ) + NumberField.absLogHeight₁ (γ : ℝ) := by
  rw [div_eq_mul_inv, IntermediateField.coe_mul, IntermediateField.coe_inv]
  calc NumberField.absLogHeight₁ ((η : ℝ) * (γ : ℝ)⁻¹)
      ≤ NumberField.absLogHeight₁ (η : ℝ) + NumberField.absLogHeight₁ (γ : ℝ)⁻¹ :=
        NumberField.absLogHeight₁_mul_le (isAlgebraic_coe η) (isAlgebraic_coe γ).inv
    _ = NumberField.absLogHeight₁ (η : ℝ) + NumberField.absLogHeight₁ (γ : ℝ) := by
        rw [NumberField.absLogHeight₁_inv]

/-- Exact $\mathbb{Z}$-power scaling $h(\eta^k) = |k| h(\eta)$ for any element $\eta$ of a
finite-dimensional intermediate field $E \subseteq \mathbb{R}$ over $\mathbb{Q}$. -/
theorem absLogHeight₁_coe_zpow (η : E) :
    ∀ k : ℤ,
      NumberField.absLogHeight₁ (((η ^ k : E) : ℝ)) =
        |(k : ℝ)| * NumberField.absLogHeight₁ (η : ℝ) := by
  intro k
  have : NumberField E := {}
  have hmap₁ : NumberField.absLogHeight₁ (((η ^ k : E) : ℝ)) =
      NumberField.absLogHeight₁ (η ^ k : E) :=
    NumberField.absLogHeight₁_map E.val.toRingHom (η ^ k)
  have hmap₂ : NumberField.absLogHeight₁ (η : ℝ) = NumberField.absLogHeight₁ η :=
    NumberField.absLogHeight₁_map E.val.toRingHom η
  rw [hmap₁, hmap₂, NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    Height.logHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs, mul_div_assoc]

end IntermediateFieldArithmetic

/-- The absolute logarithmic Weil height of $2 \in \mathbb{R}$ equals $\log 2$. -/
theorem absLogHeight₁_two_real : NumberField.absLogHeight₁ (2 : ℝ) = Real.log 2 := by
  simpa using NumberField.absLogHeight₁_natCast (F := ℝ) 2

/-- The absolute logarithmic Weil height of $4\sqrt{2} \in \mathbb{R}$ equals $\log(4\sqrt{2})$. -/
theorem absLogHeight₁_four_mul_sqrt_two :
    NumberField.absLogHeight₁ (4 * Real.sqrt 2) = Real.log (4 * Real.sqrt 2) := by
  have hsq : (4 * Real.sqrt 2) ^ 2 = ((32 : ℕ) : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hht := NumberField.absLogHeight₁_pow (4 * Real.sqrt 2) 2
  rw [hsq, NumberField.absLogHeight₁_natCast] at hht
  have hlog : Real.log ((32 : ℕ) : ℝ) = 2 * Real.log (4 * Real.sqrt 2) := by
    rw [← hsq, Real.log_pow]
    norm_num
  norm_num at hht hlog
  linarith

/-- The absolute logarithmic Weil height of the quadratic unit $3 + \sqrt{8}$ equals
$\frac{1}{2} \log(3 + \sqrt{8})$. -/
theorem absLogHeight₁_three_add_sqrt_eight :
    NumberField.absLogHeight₁ (3 + Real.sqrt 8) = Real.log (3 + Real.sqrt 8) / 2 := by
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hgt1 : 1 < 3 + Real.sqrt 8 := by
    have h0 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
    linarith
  have hpoly : (3 + Real.sqrt 8) ^ 2 - ((6 : ℤ) : ℝ) * (3 + Real.sqrt 8) + ((1 : ℤ) : ℝ) = 0 := by
    have hsq : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    push_cast
    nlinarith
  have hirr : Irrational (3 + Real.sqrt 8) := by
    rw [h8, show (3 : ℝ) + 2 * Real.sqrt 2 = ((3 : ℚ) : ℝ) + ((2 : ℚ) : ℝ) * Real.sqrt 2 by
      norm_num]
    exact (irrational_sqrt_two.ratCast_mul (by norm_num)).ratCast_add 3
  exact Pell.absLogHeight₁_of_quadratic_unit hgt1 (Or.inl rfl) hpoly hirr

/-! ### The real quadratic field $\mathbb{Q}(\sqrt{2})$ and Galois-conjugation nonvanishing -/

/-- The real quadratic intermediate field $\mathbb{Q}(\sqrt{2}) \subseteq \mathbb{R}$. -/
noncomputable def sqrtTwoField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {Real.sqrt 2}

/-- Defining equation for `Papers.arxiv_2212_06372.sqrtTwoField`. -/
theorem sqrtTwoField_def : sqrtTwoField = IntermediateField.adjoin ℚ {Real.sqrt 2} := by
  rfl

private lemma sqrt_two_poly_zero :
    (Real.sqrt 2) ^ 2 - ((0 : ℤ) : ℝ) * Real.sqrt 2 + ((-2 : ℤ) : ℝ) = 0 := by
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Finite-dimensionality of $\mathbb{Q}(\sqrt{2})$ over $\mathbb{Q}$. -/
scoped instance instFiniteDimensionalSqrtTwoField : FiniteDimensional ℚ sqrtTwoField := by
  rw [sqrtTwoField_def]
  exact IntermediateField.adjoin.finiteDimensional
    (Pell.isIntegral_int_of_quadratic_unit sqrt_two_poly_zero).tower_top

/-- The field $\mathbb{Q}(\sqrt{2})$ has degree $2$ over $\mathbb{Q}$. -/
theorem finrank_sqrtTwoField : Module.finrank ℚ sqrtTwoField = 2 := by
  rw [sqrtTwoField_def]
  exact Pell.finrank_adjoin_of_quadratic_unit sqrt_two_poly_zero irrational_sqrt_two

/-- Membership $\sqrt{2} \in \mathbb{Q}(\sqrt{2})$. -/
@[scoped simp]
theorem sqrt_two_mem_sqrtTwoField : Real.sqrt 2 ∈ sqrtTwoField := by
  rw [sqrtTwoField_def]
  exact IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2)

/-- Simplification $\sqrt{8} = 2\sqrt{2}$ in $\mathbb{R}$. -/
theorem sqrt_eight_eq_two_mul_sqrt_two : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- Membership $\sqrt{8} \in \mathbb{Q}(\sqrt{2})$. -/
theorem sqrt_eight_mem_sqrtTwoField : Real.sqrt 8 ∈ sqrtTwoField := by
  rw [sqrt_eight_eq_two_mul_sqrt_two]
  exact sqrtTwoField.mul_mem (ofNat_mem sqrtTwoField 2) sqrt_two_mem_sqrtTwoField

/-- Membership $2 \in \mathbb{Q}(\sqrt{2})$. -/
theorem two_mem_sqrtTwoField : (2 : ℝ) ∈ sqrtTwoField :=
  ofNat_mem sqrtTwoField 2

/-- Membership $4\sqrt{2} \in \mathbb{Q}(\sqrt{2})$. -/
theorem four_mul_sqrt_two_mem_sqrtTwoField : 4 * Real.sqrt 2 ∈ sqrtTwoField :=
  sqrtTwoField.mul_mem (ofNat_mem sqrtTwoField 4) sqrt_two_mem_sqrtTwoField

/-- Membership $3 + \sqrt{8} \in \mathbb{Q}(\sqrt{2})$. -/
theorem three_add_sqrt_eight_mem_sqrtTwoField : 3 + Real.sqrt 8 ∈ sqrtTwoField :=
  sqrtTwoField.add_mem (ofNat_mem sqrtTwoField 3) sqrt_eight_mem_sqrtTwoField

private noncomputable def evalQuadSqrtTwo (s : ℝ) (hs : s ^ 2 = 2) :
    QuadraticAlgebra ℚ 2 0 →+* ℝ where
  toFun z := (z.re : ℝ) + (z.im : ℝ) * s
  map_one' := by
    change ((1 : QuadraticAlgebra ℚ 2 0).re : ℝ) + ((1 : QuadraticAlgebra ℚ 2 0).im : ℝ) * s = 1
    have h1 : (1 : QuadraticAlgebra ℚ 2 0) = ⟨1, 0⟩ := rfl
    rw [h1]
    norm_num
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    linear_combination -(x.im : ℝ) * (y.im : ℝ) * hs
  map_zero' := by
    change ((0 : QuadraticAlgebra ℚ 2 0).re : ℝ) + ((0 : QuadraticAlgebra ℚ 2 0).im : ℝ) * s = 0
    have h0 : (0 : QuadraticAlgebra ℚ 2 0) = ⟨0, 0⟩ := rfl
    rw [h0]
    norm_num
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring

private lemma evalQuadSqrtTwo_injective :
    Function.Injective (evalQuadSqrtTwo (Real.sqrt 2) (Real.sq_sqrt (by norm_num))) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  change (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2 = 0 at hz
  have him : z.im = 0 := by
    by_contra hne
    have hsq : Real.sqrt 2 = ((-z.re / z.im : ℚ) : ℝ) := by
      have himR : (z.im : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast
      field_simp [himR]
      linarith
    exact irrational_sqrt_two ⟨-z.re / z.im, hsq.symm⟩
  have hre : z.re = 0 := by
    rw [him, Rat.cast_zero, zero_mul, add_zero] at hz
    exact Rat.cast_eq_zero.mp hz
  ext <;> simp [hre, him]

private def balancingQuadUnit : (QuadraticAlgebra ℚ 2 0)ˣ where
  val := ⟨3, 2⟩
  inv := ⟨3, -2⟩
  val_inv := by ext <;> norm_num
  inv_val := by ext <;> norm_num

private lemma map_balancingQuadUnit_zpow (f : QuadraticAlgebra ℚ 2 0 →+* ℝ) (n : ℤ) :
    f ↑(balancingQuadUnit ^ n) = (f ↑balancingQuadUnit) ^ n := by
  change ((Units.map f.toMonoidHom (balancingQuadUnit ^ n) : ℝˣ) : ℝ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

/-- **Galois-conjugation nonvanishing in $\mathbb{Q}(\sqrt{2})$**: for all integer exponents
$n_1, n_2 \in \mathbb{Z}$ and rationals $c_1, c_2, c_3 \in \mathbb{Q}$ with $0 < c_1$, $0 \le c_2$,
and $0 < c_3$, one has
$c_1 (3 + \sqrt{8})^{n_1} + c_2 (3 + \sqrt{8})^{n_2} \ne c_3 \sqrt{2}$. -/
theorem zpow_linComb_three_add_sqrt_eight_ne_mul_sqrt_two
    (n₁ n₂ : ℤ) {c₁ c₂ c₃ : ℚ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃) :
    (c₁ : ℝ) * (3 + Real.sqrt 8) ^ n₁ + (c₂ : ℝ) * (3 + Real.sqrt 8) ^ n₂ ≠
      (c₃ : ℝ) * Real.sqrt 2 := by
  intro heq
  let φPos := evalQuadSqrtTwo (Real.sqrt 2) (Real.sq_sqrt (by norm_num))
  let φNeg := evalQuadSqrtTwo (-Real.sqrt 2) (by rw [neg_sq]; exact Real.sq_sqrt (by norm_num))
  let c₁Q : QuadraticAlgebra ℚ 2 0 := ⟨c₁, 0⟩
  let c₂Q : QuadraticAlgebra ℚ 2 0 := ⟨c₂, 0⟩
  let z : QuadraticAlgebra ℚ 2 0 :=
    c₁Q * (balancingQuadUnit ^ n₁).val + c₂Q * (balancingQuadUnit ^ n₂).val - ⟨0, c₃⟩
  have hφ_pos_u : φPos ↑balancingQuadUnit = 3 + Real.sqrt 8 := by
    change ((3 : ℚ) : ℝ) + ((2 : ℚ) : ℝ) * Real.sqrt 2 = 3 + Real.sqrt 8
    rw [sqrt_eight_eq_two_mul_sqrt_two]
    norm_num
  have hφ_neg_u : φNeg ↑balancingQuadUnit = 3 - 2 * Real.sqrt 2 := by
    change ((3 : ℚ) : ℝ) + ((2 : ℚ) : ℝ) * (-Real.sqrt 2) = 3 - 2 * Real.sqrt 2
    norm_num
    ring
  have hz_pos : φPos z = 0 := by
    simp only [z, map_sub, map_add, map_mul]
    rw [show (balancingQuadUnit ^ n₁).val = ↑(balancingQuadUnit ^ n₁) from rfl,
      show (balancingQuadUnit ^ n₂).val = ↑(balancingQuadUnit ^ n₂) from rfl,
      map_balancingQuadUnit_zpow, map_balancingQuadUnit_zpow, hφ_pos_u]
    have hc₁' : φPos c₁Q = (c₁ : ℝ) := by simp [c₁Q, φPos, evalQuadSqrtTwo]
    have hc₂' : φPos c₂Q = (c₂ : ℝ) := by simp [c₂Q, φPos, evalQuadSqrtTwo]
    have hc₃' : φPos ⟨0, c₃⟩ = (c₃ : ℝ) * Real.sqrt 2 := by simp [φPos, evalQuadSqrtTwo]
    rw [hc₁', hc₂', hc₃', heq, sub_self]
  have hz0 : z = 0 := evalQuadSqrtTwo_injective (hz_pos.trans (map_zero φPos).symm)
  have hz_neg : φNeg z = 0 := by rw [hz0, map_zero]
  have hexpand : φNeg z =
      (c₁ : ℝ) * (3 - 2 * Real.sqrt 2) ^ n₁ +
        (c₂ : ℝ) * (3 - 2 * Real.sqrt 2) ^ n₂ + (c₃ : ℝ) * Real.sqrt 2 := by
    simp only [z, map_sub, map_add, map_mul]
    rw [show (balancingQuadUnit ^ n₁).val = ↑(balancingQuadUnit ^ n₁) from rfl,
      show (balancingQuadUnit ^ n₂).val = ↑(balancingQuadUnit ^ n₂) from rfl,
      map_balancingQuadUnit_zpow, map_balancingQuadUnit_zpow, hφ_neg_u]
    have hc₁' : φNeg c₁Q = (c₁ : ℝ) := by simp [c₁Q, φNeg, evalQuadSqrtTwo]
    have hc₂' : φNeg c₂Q = (c₂ : ℝ) := by simp [c₂Q, φNeg, evalQuadSqrtTwo]
    have hc₃' : φNeg ⟨0, c₃⟩ = -((c₃ : ℝ) * Real.sqrt 2) := by simp [φNeg, evalQuadSqrtTwo]
    rw [hc₁', hc₂', hc₃', sub_neg_eq_add]
  have hconj_pos : 0 < 3 - 2 * Real.sqrt 2 := by
    have hlt : 2 * Real.sqrt 2 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt 2)]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have ht1 : 0 < (c₁ : ℝ) * (3 - 2 * Real.sqrt 2) ^ n₁ :=
    mul_pos (Rat.cast_pos.mpr hc₁) (zpow_pos hconj_pos n₁)
  have ht2 : 0 ≤ (c₂ : ℝ) * (3 - 2 * Real.sqrt 2) ^ n₂ :=
    mul_nonneg (Rat.cast_nonneg.mpr hc₂) (zpow_pos hconj_pos n₂).le
  have ht3 : 0 < (c₃ : ℝ) * Real.sqrt 2 :=
    mul_pos (Rat.cast_pos.mpr hc₃) (Real.sqrt_pos.mpr zero_lt_two)
  have hsum_pos :
      0 < (c₁ : ℝ) * (3 - 2 * Real.sqrt 2) ^ n₁ +
        (c₂ : ℝ) * (3 - 2 * Real.sqrt 2) ^ n₂ + (c₃ : ℝ) * Real.sqrt 2 :=
    add_pos (add_pos_of_pos_of_nonneg ht1 ht2) ht3
  exact hsum_pos.ne' (hexpand.symm.trans hz_neg)

/-! ### Matveev's lower bound for real logarithmic forms -/

/-- **Matveev's lower bound for multiplicative linear forms**: for a finite-dimensional
intermediate field $L \subseteq \mathbb{R}$ over $\mathbb{Q}$ of degree $d_L = [L : \mathbb{Q}]$,
positive elements $\eta_1, \dots, \eta_l \in L$, and nonzero integers $b_1, \dots, b_l$ such that
$\Gamma = \prod_{i=1}^l \eta_i^{b_i} - 1 \ne 0$, whenever $|b_i| \le D$ and
$\max\{d_L h(\eta_i), |\log \eta_i|, 0.16\} \le A_i$ for all $i$, one has
$\log |\Gamma| > -1.4 \cdot 30^{l+3} l^{4.5} d_L^2 (1 + \log d_L)(1 + \log D) \prod_{i=1}^l A_i$. -/
theorem matveev_theorem
    {l : ℕ} (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L]
    (η : Fin l → L) (b : Fin l → ℤ) (D : ℝ) (A : Fin l → ℝ)
    (hη_pos : ∀ i : Fin l, 0 < (η i : ℝ))
    (hb_ne : ∀ i : Fin l, b i ≠ 0)
    (hΓ : (∏ i : Fin l, (η i : ℝ) ^ b i) - 1 ≠ 0)
    (hD : ∀ i : Fin l, |(b i : ℝ)| ≤ D)
    (hA : ∀ i : Fin l,
      max ((Module.finrank ℚ L : ℝ) * NumberField.absLogHeight₁ (η i : ℝ))
        (max |Real.log (η i : ℝ)| 0.16) ≤ A i) :
    -1.4 * 30 ^ (l + 3) * (l : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ L : ℝ) ^ 2 *
        (1 + Real.log (Module.finrank ℚ L)) * (1 + Real.log D) * (∏ i : Fin l, A i) <
      Real.log |(∏ i : Fin l, (η i : ℝ) ^ b i) - 1| := by
  have hl : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact False.elim (hΓ (by simp))
    · exact hpos
  have hΓ' : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (η i : ℝ)) ≠ 0 := by
    rwa [PaperLib.Real.mulLinearFormSubOne_def]
  have h := PaperLib.Real.matveev_linearForm_log hl L η b D A hη_pos hb_ne hΓ' hD hA
  rw [PaperLib.Real.matveevLowerBoundRHS_def, PaperLib.Real.mulLinearFormSubOne_def] at h
  linarith

/-- **Support-reduced Matveev lower bound**: Matveev's lower bound holds for arbitrary integer
exponents $b : \mathrm{Fin}\ l \to \mathbb{Z}$ (possibly containing zero entries) whenever
$\prod_{i=1}^l \eta_i^{b_i} - 1 \ne 0$. -/
theorem matveev_theorem_of_ne_zero
    {l : ℕ} (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L]
    (η : Fin l → L) (b : Fin l → ℤ) (D : ℝ) (A : Fin l → ℝ)
    (hη_pos : ∀ i : Fin l, 0 < (η i : ℝ))
    (hΓ : (∏ i : Fin l, (η i : ℝ) ^ b i) - 1 ≠ 0)
    (hD : ∀ i : Fin l, |(b i : ℝ)| ≤ D)
    (hA : ∀ i : Fin l,
      max ((Module.finrank ℚ L : ℝ) * NumberField.absLogHeight₁ (η i : ℝ))
        (max |Real.log (η i : ℝ)| 0.16) ≤ A i) :
    -1.4 * 30 ^ (l + 3) * (l : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ L : ℝ) ^ 2 *
        (1 + Real.log (Module.finrank ℚ L)) * (1 + Real.log D) * (∏ i : Fin l, A i) <
      Real.log |(∏ i : Fin l, (η i : ℝ) ^ b i) - 1| := by
  have hΓ' : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (η i : ℝ)) ≠ 0 := by
    rwa [PaperLib.Real.mulLinearFormSubOne_def]
  have h := (PaperLib.Real.satisfiesMatveevBound_iff l (Module.finrank ℚ L)
    (fun i ↦ (η i : ℝ)) b D A).mp
    (PaperLib.Real.satisfiesMatveevBound_of_ne_zero L hη_pos hΓ' hD hA)
  rw [PaperLib.Real.matveevLowerBoundRHS_def, PaperLib.Real.mulLinearFormSubOne_def] at h
  linarith

/-! ### Nearest-integer distance complements and Baker–Davenport reduction -/

/-- Every real number $x$ admits an integer $m \in \mathbb{Z}$ with $|x - m| = \|x\|$. -/
theorem exists_int_abs_sub_eq_distInt (x : ℝ) : ∃ m : ℤ, |x - m| = Real.distInt x :=
  let ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  ⟨m, hm.symm⟩

/-- Lower-bound criterion for `Real.distInt`: if $y \le |x - m|$ for every $m \in \mathbb{Z}$,
then $y \le \|x\|$. -/
theorem le_distInt {x y : ℝ} (h : ∀ m : ℤ, y ≤ |x - m|) : y ≤ Real.distInt x := by
  obtain ⟨m, hm⟩ := exists_int_abs_sub_eq_distInt x
  rw [← hm]
  exact h m

/-- **General integer Baker–Davenport reduction**: for integers $M, q, u, v, w \in \mathbb{Z}$ and
reals $\tau, \mu, A, B \in \mathbb{R}$ with $1 \le q$, $|u| \le M$, $0 < A$, and $1 < B$, if
$\varepsilon = \|\mu q\| - M \|\tau q\| > 0$ and $\log(A q / \varepsilon) / \log B \le w$, then
$|u \tau - v + \mu| \ge A B^{-w}$. -/
theorem not_abs_linearForm_lt_of_distInt_sub_pos
    {M q u v w : ℤ} {τ μ A B : ℝ}
    (hq : 1 ≤ q) (hu : |u| ≤ M) (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < Real.distInt (μ * q) - (M : ℝ) * Real.distInt (τ * q))
    (hw :
      Real.log (A * q / (Real.distInt (μ * q) - (M : ℝ) * Real.distInt (τ * q))) / Real.log B ≤
        w) :
    ¬ |(u : ℝ) * τ - v + μ| < A * B ^ (-(w : ℝ)) := by
  intro hlt
  set ε : ℝ := Real.distInt (μ * q) - (M : ℝ) * Real.distInt (τ * q)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q)
  have huR : |(u : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hu
  obtain ⟨m, hm⟩ := exists_int_abs_sub_eq_distInt (τ * q)
  have hdist : Real.distInt (μ * q) ≤
      (q : ℝ) * |(u : ℝ) * τ - v + μ| + (M : ℝ) * Real.distInt (τ * q) := by
    have h1 : Real.distInt (μ * q) ≤ |μ * q - ((v * q - u * m : ℤ) : ℝ)| :=
      Real.distInt_le_abs_sub_int (μ * q) (v * q - u * m)
    have hsplit : μ * q - ((v * q - u * m : ℤ) : ℝ) =
        (q : ℝ) * ((u : ℝ) * τ - v + μ) - (u : ℝ) * (τ * q - m) := by
      push_cast; ring
    have htri : |μ * q - ((v * q - u * m : ℤ) : ℝ)| ≤
        |(q : ℝ) * ((u : ℝ) * τ - v + μ)| + |(u : ℝ) * (τ * q - m)| := by
      rw [hsplit]
      exact abs_sub _ _
    have hmul1 : |(q : ℝ) * ((u : ℝ) * τ - v + μ)| = (q : ℝ) * |(u : ℝ) * τ - v + μ| := by
      rw [abs_mul, abs_of_pos hqR]
    have hmul2 : |(u : ℝ) * (τ * q - m)| ≤ (M : ℝ) * Real.distInt (τ * q) := by
      rw [abs_mul, hm]
      exact mul_le_mul_of_nonneg_right huR (Real.distInt_nonneg _)
    linarith
  have hε_lt : ε < (q : ℝ) * (A * B ^ (-(w : ℝ))) := by
    have hq_lt : (q : ℝ) * |(u : ℝ) * τ - v + μ| < (q : ℝ) * (A * B ^ (-(w : ℝ))) :=
      mul_lt_mul_of_pos_left hlt hqR
    linarith
  have hBpos : 0 < B := by linarith
  have hlogB : 0 < Real.log B := Real.log_pos hB
  have hAq_pos : 0 < A * (q : ℝ) := mul_pos hA hqR
  have hε_div_Aq : ε / (A * (q : ℝ)) < B ^ (-(w : ℝ)) := by
    rw [div_lt_iff₀ hAq_pos]
    linarith
  have hlog_lt : Real.log (ε / (A * (q : ℝ))) < Real.log (B ^ (-(w : ℝ))) :=
    Real.log_lt_log (div_pos hε hAq_pos) hε_div_Aq
  rw [Real.log_div hε.ne' hAq_pos.ne', Real.log_rpow hBpos] at hlog_lt
  have hw' : (Real.log (A * (q : ℝ)) - Real.log ε) / Real.log B ≤ (w : ℝ) := by
    rwa [← Real.log_div hAq_pos.ne' hε.ne']
  have hw_lt : (w : ℝ) < (Real.log (A * (q : ℝ)) - Real.log ε) / Real.log B := by
    rw [lt_div_iff₀ hlogB]
    linarith
  linarith

/-- **Dujella–Pethő Baker–Davenport reduction lemma**: let $M \ge 1$ be a positive integer,
$\tau \in \mathbb{R}$ be irrational, and $p / q$ be a convergent of the continued fraction of
$\tau$ with $q > 6 M$. For real numbers $A > 0$, $B > 1$, and $\mu \in \mathbb{R}$, if
$\varepsilon = \|\mu q\| - M \|\tau q\| > 0$, then there are no positive integers $u, v, w \ge 1$
with $u \le M$ and $w \ge \log(A q / \varepsilon) / \log B$ satisfying
$0 < |u \tau - v + \mu| < A B^{-w}$. -/
theorem baker_davenport_dujella_petho
    {M : ℕ} (hM : 1 ≤ M) {p : ℤ} {q : ℕ} {τ : ℝ} (hτ : Irrational τ)
    (hconv : ∃ k : ℕ, (GenContFract.of τ).convs k = (p : ℚ) / (q : ℚ))
    (hq : 6 * M < q) {A B μ : ℝ} (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < Real.distInt (μ * q) - (M : ℝ) * Real.distInt (τ * q)) :
    ¬ ∃ u v w : ℕ,
      1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧ u ≤ M ∧
      Real.log (A * q / (Real.distInt (μ * q) - (M : ℝ) * Real.distInt (τ * q))) /
        Real.log B ≤ w ∧
      0 < |(u : ℝ) * τ - v + μ| ∧
      |(u : ℝ) * τ - v + μ| < A * B ^ (-(w : ℝ)) := by
  rintro ⟨u, v, w, -, -, -, huM, hw, -, hlt⟩
  obtain ⟨k, hk⟩ := hconv
  have hq0 : 0 < q :=
    Nat.lt_of_lt_of_le (by decide : 0 < 6)
      ((Nat.le_mul_of_pos_right 6 hM).trans hq.le)
  have hconv_rat : τ.convergent k = (p : ℚ) / (q : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    rw [← Real.convs_eq_convergent, hk]
    push_cast
    rfl
  have hdvd : (τ.convergent k).den ∣ q := by
    set r := τ.convergent k
    have hmulQ : ((r.num : ℚ) / (r.den : ℚ)) * (q : ℚ) = (p : ℚ) := by
      rw [Rat.num_div_den, hconv_rat, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq0.ne')]
    have hr_den_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hmulQ' : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
      linear_combination (r.den : ℚ) * hmulQ - (q : ℚ) * div_mul_cancel₀ (r.num : ℚ) hr_den_ne
    have hmulZ : r.num * (q : ℤ) = p * (r.den : ℤ) := by exact_mod_cast hmulQ'
    have hdvdZ : ((r.den : ℤ)) ∣ (q : ℤ) :=
      r.isCoprime_num_den.symm.dvd_of_dvd_mul_left ⟨p, by linarith⟩
    exact Int.ofNat_dvd.mp hdvdZ
  have hq1_nat : 1 ≤ q :=
    (Nat.succ_le_of_lt (Nat.fib_pos.mpr (Nat.succ_pos k))).trans
      ((Real.fib_succ_le_den_convergent hτ k).trans (Nat.le_of_dvd hq0 hdvd))
  have hq1 : (1 : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hq1_nat
  have hu_abs : |(u : ℤ)| ≤ (M : ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg u)]
    exact Int.ofNat_le.mpr huM
  exact not_abs_linearForm_lt_of_distInt_sub_pos (M := (M : ℤ)) (q := (q : ℤ))
    (u := (u : ℤ)) (v := (v : ℤ)) (w := (w : ℤ)) hq1 hu_abs hA hB
    (by exact_mod_cast hε) (by exact_mod_cast hw) (by exact_mod_cast hlt)

/-! ### Gúzman Sánchez–Luca logarithmic-power inequality -/

/-- **Gúzman Sánchez–Luca logarithmic-power inequality**: for real numbers $r, H, L \in \mathbb{R}$
satisfying $1 \le r$, $0 < H$, $(4 r^2)^r < H$, and $L / (\log L)^r < H$, one has
$L < 2^r H (\log H)^r$. -/
theorem lt_two_rpow_mul_log_rpow {r H L : ℝ}
    (hr : 1 ≤ r) (_hH0 : 0 < H) (hH : (4 * r ^ 2) ^ r < H)
    (hHL : L / (Real.log L) ^ r < H) :
    L < 2 ^ r * H * (Real.log H) ^ r := by
  have hr_pos : 0 < r := by linarith
  have h4r2_gt1 : 1 < 4 * r ^ 2 := by nlinarith
  have h4r2_pos : 0 < 4 * r ^ 2 := by linarith
  have h4r2_ge4 : 4 ≤ 4 * r ^ 2 := by nlinarith
  have hH_gt1 : 1 < H := lt_trans (Real.one_lt_rpow h4r2_gt1 hr_pos) hH
  have hH_pos : 0 < H := by linarith
  have hlogH_gt : r * Real.log (4 * r ^ 2) < Real.log H := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos h4r2_pos r) hH
    rwa [Real.log_rpow h4r2_pos] at h
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hlog4_gt1 : 1 < Real.log (4 * r ^ 2) := by
    have h4r2 : Real.exp 1 < 4 * r ^ 2 := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_lt_log (Real.exp_pos 1) h4r2
    rwa [Real.log_exp] at h
  have hlogH_gt_r : r < Real.log H := by nlinarith
  have hlogH_pos : 0 < Real.log H := by linarith
  set x : ℝ := 2 ^ r * H * (Real.log H) ^ r
  have hx_pos : 0 < x := by positivity
  have h2r_gt1 : 1 < (2 : ℝ) ^ r := Real.one_lt_rpow (by norm_num) hr_pos
  have hlogHr_gt1 : 1 < (Real.log H) ^ r := Real.one_lt_rpow (by linarith) hr_pos
  have hH_lt_x : H < x := by
    have h1 : 1 < (2 : ℝ) ^ r * (Real.log H) ^ r := by nlinarith
    dsimp only [x]
    nlinarith
  have hlogx_gt_r : r < Real.log x := hlogH_gt_r.trans (Real.log_lt_log hH_pos hH_lt_x)
  have hlogx_lt : Real.log x < 2 * Real.log H := by
    have hlogx_eq : Real.log x = Real.log H + r * Real.log (2 * Real.log H) := by
      dsimp only [x]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hH_pos.ne',
        Real.log_rpow (by norm_num), Real.log_rpow hlogH_pos,
        Real.log_mul (by norm_num) hlogH_pos.ne']
      ring
    set u := Real.log H
    set s := u / (2 * r)
    have h4r2_eq : 4 * r ^ 2 = (2 * r) ^ 2 := by ring
    have hs_gt : Real.log (2 * r) < s := by
      rw [h4r2_eq, Real.log_pow] at hlogH_gt
      push_cast at hlogH_gt
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
      linarith
    have hs_pos : 0 < s := by positivity
    have hlog2s_lt : Real.log (2 * s) < s := by
      have hsub : Real.log (2 * s / Real.exp 1) ≤ 2 * s / Real.exp 1 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at hsub
      have hdiv_lt : 2 * s / Real.exp 1 < s := by
        rw [div_lt_iff₀ (Real.exp_pos 1)]
        nlinarith
      linarith
    have h2u_eq : 2 * u = (2 * r) * (2 * s) := by
      dsimp only [s]; field_simp [hr_pos.ne']
    have hlog2u_lt : Real.log (2 * u) < u / r := by
      rw [h2u_eq, Real.log_mul (by positivity) (by positivity)]
      have h2s : 2 * s = u / r := by dsimp only [s]; ring
      linarith
    have hr_log2u : r * Real.log (2 * u) < u := by
      have := mul_lt_mul_of_pos_left hlog2u_lt hr_pos
      rwa [mul_div_cancel₀ _ hr_pos.ne'] at this
    linarith
  have hH_lt_ratio : H < x / (Real.log x) ^ r := by
    have hlogx_pos : 0 < Real.log x := by linarith
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos r)]
    have hrpow_lt : (Real.log x) ^ r < (2 * Real.log H) ^ r :=
      Real.rpow_lt_rpow hlogx_pos.le hlogx_lt hr_pos
    rw [Real.mul_rpow (by norm_num) hlogH_pos.le] at hrpow_lt
    dsimp only [x]
    nlinarith
  by_contra! hle
  have hL_pos : 0 < L := lt_of_lt_of_le hx_pos hle
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogL_pos : 0 < Real.log L := hlogx_pos.trans_le (Real.log_le_log hx_pos hle)
  have hlog_ratio_le : Real.log L / Real.log x ≤ (L / x) ^ (1 / r) := by
    have hdiff_nn : 0 ≤ Real.log (L / x) := Real.log_nonneg ((one_le_div hx_pos).mpr hle)
    have h1 : Real.log L / Real.log x = 1 + Real.log (L / x) / Real.log x := by
      rw [Real.log_div hL_pos.ne' hx_pos.ne']
      field_simp [hlogx_pos.ne']
      ring
    have h2 : Real.log (L / x) / Real.log x ≤ Real.log (L / x) / r :=
      div_le_div_of_nonneg_left hdiff_nn hr_pos hlogx_gt_r.le
    have h3 : 1 + Real.log (L / x) / r ≤ Real.exp (Real.log (L / x) / r) := by
      linarith [Real.add_one_le_exp (Real.log (L / x) / r)]
    have h4 : Real.exp (Real.log (L / x) / r) = (L / x) ^ (1 / r) := by
      rw [Real.rpow_def_of_pos (div_pos hL_pos hx_pos)]
      ring_nf
    linarith
  have hrpow_le : (Real.log L / Real.log x) ^ r ≤ L / x := by
    have h := Real.rpow_le_rpow (by positivity) hlog_ratio_le hr_pos.le
    rw [← Real.rpow_mul (div_pos hL_pos hx_pos).le, one_div_mul_cancel hr_pos.ne',
      Real.rpow_one] at h
    exact h
  rw [Real.div_rpow hlogL_pos.le hlogx_pos.le] at hrpow_le
  have hmono : x / (Real.log x) ^ r ≤ L / (Real.log L) ^ r := by
    have hlogLr : 0 < (Real.log L) ^ r := Real.rpow_pos_of_pos hlogL_pos r
    have hlogxr : 0 < (Real.log x) ^ r := Real.rpow_pos_of_pos hlogx_pos r
    rw [div_le_div_iff₀ hlogxr hlogLr]
    rw [div_le_div_iff₀ hlogxr hx_pos] at hrpow_le
    linarith
  linarith

/-! ### Exponential linearization corollaries -/

/-- Rescaled exponential linearization: if $|e^z - 1| < y$, $y \le 1 / 2$, and $0 < c$, then
$|z / c| < 2 y / c$. -/
theorem abs_div_lt_of_abs_exp_sub_one_lt {z y c : ℝ}
    (h : |Real.exp z - 1| < y) (hy : y ≤ 1 / 2) (hc : 0 < c) :
    |z / c| < 2 * y / c := by
  rw [abs_div, abs_of_pos hc]
  exact div_lt_div_of_pos_right (Real.abs_lt_two_mul_of_abs_exp_sub_one_lt hy h) hc

/-- Rescaled multiplicative-to-linear-form reduction: for positive real bases $\alpha_i > 0$,
threshold $y \le 1 / 2$, and scale $c > 0$, if $|\prod_i \alpha_i^{b_i} - 1| < y$, then
$|\Lambda(\alpha, b) / c| < 2 y / c$. -/
theorem abs_linearFormInLog_div_lt_of_abs_prod_zpow_sub_one_lt
    {ι : Type*} [Fintype ι] {α : ι → ℝ} {b : ι → ℤ} {y c : ℝ}
    (hα : ∀ i, 0 < α i) (h : |(∏ i, α i ^ b i) - 1| < y) (hy : y ≤ 1 / 2) (hc : 0 < c) :
    |Real.linearFormInLog α b / c| < 2 * y / c := by
  rw [← Real.exp_linearFormInLog hα b] at h
  exact abs_div_lt_of_abs_exp_sub_one_lt h hy hc

end Papers.arxiv_2212_06372
