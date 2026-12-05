module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping
   Xing, "A New Construction of Nonlinear Codes via Algebraic Function Fields",
   arXiv:2208.14569, https://arxiv.org/abs/2208.14569, DOI:
   https://doi.org/10.1109/tit.2023.3280345. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14569.Construction
public import TauCeti.FieldTheory.FunctionField.Hermitian.Existence
public import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
public import TauCeti.FieldTheory.FunctionField.Hermitian.Translation
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois

/-!
# Maximal Function Fields, $L$-Polynomials, and Hermitian Maximality (`arXiv:2208.14569`)

Formalization of the Section 5 setup (`Nonlinear codes via maximal function fields`, compiled lines
703--713) together with the Hermitian function field maximality and rational-place count theorem
needed for Example 5.4 (`\label{ex:5.4}`) of Shu Liu, Liming Ma, Ting-Yi Wu, and Chaoping Xing, *A
new construction of nonlinear codes via algebraic function fields* (`arXiv:2208.14569v1`).

This module develops maximal function fields inside `namespace Papers.arxiv_2208_14569` under
standard Lean axioms:

1. **Maximal function fields (`IsMaximalFunctionField`)**:
   the Hasse--Weil upper equality $N_1(F / k) = q + 1 + 2 g \sqrt{q}$, instantiation on `RatFunc k`,
   bridge to `IsSerreMaximal`, squareness $q = r^2$ for prime power $r$ when $g \ge 1$, rationality
   $F \simeq_k \mathbb{F}_q(X)$ when $g = 0$, the $L$-polynomial formula
   $L_{F/k}(T) = (1 + r T)^{2g}$, binomial coefficients, effective divisor counts, and the Section 5
   nonlinear code specializations (`exists_code_maximal_of_le`, `exists_code_maximal_exact_dist`).
2. **Hermitian function fields (`IsHermitianCoordinates`)**:
   for any Hermitian function field $F = K(x, y)$ with $y^{p^n} + y = x^{p^n + 1}$ over a finite
   field $K$ of cardinality $(p^n)^2$ (`[ExpChar K p]`), $N_1(F / K) = (p^n)^3 + 1$
   (`closedPointCount_hermitian_eq`) and `IsMaximalFunctionField K F`
   (`isMaximalFunctionField_of_isHermitianCoordinates`).

## Source correspondence

* Section 5 setup (lines 706--712): `IsMaximalFunctionField`, `isMaximalFunctionField_ratFunc`,
  `exists_sq_eq_card_of_isMaximalFunctionField_of_one_le_genus`,
  `nonempty_algEquiv_ratFunc_of_isMaximalFunctionField_of_genus_eq_zero`,
  `zetaPolynomial_eq_pow_of_isMaximalFunctionField`,
  `coeff_zetaPolynomial_of_isMaximalFunctionField`,
  `effectiveDivisorCount_of_isMaximalFunctionField`, `exists_code_maximal_of_le`,
  `exists_code_maximal_exact_dist`.
* Hermitian maximality (`\cite[Lemma 6.4.4]{St09}`, used in `\label{ex:5.4}`, lines 777--779):
  `closedPointCount_hermitian_eq`, `isMaximalFunctionField_of_isHermitianCoordinates`.
-/

public section

namespace Papers.arxiv_2208_14569

open scoped BigOperators WithZero
open Polynomial TauCeti FunctionField
open TauCeti.AlgebraicGeometry

/-! ### 1. Maximal function fields, squareness, genus zero, and $L$-polynomial -/

section MaximalFunctionField

/-- An algebraic function field $F / k$ over a finite constant field $k$ of cardinality $q$ is
**maximal** (in the sense of Hasse--Weil) if its number of rational places satisfies
$N_1(F / k) = q + 1 + 2 g \sqrt{q}$. -/
def IsMaximalFunctionField (k F : Type*) [Field k] [Field F] [Algebra k F] : Prop :=
  (closedPointCount k F 1 : ℝ) =
    (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k)

/-- Definitional expansion of `IsMaximalFunctionField`. -/
theorem isMaximalFunctionField_def (k F : Type*) [Field k] [Field F] [Algebra k F] :
    IsMaximalFunctionField k F =
      ((closedPointCount k F 1 : ℝ) =
        (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k)) := by
  rfl

/-- Characterization of `IsMaximalFunctionField`. -/
@[simp, grind =]
theorem isMaximalFunctionField_iff (k F : Type*) [Field k] [Field F] [Algebra k F] :
    IsMaximalFunctionField k F ↔
      (closedPointCount k F 1 : ℝ) =
        (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k) := by
  rfl

/-- Every rational function field `RatFunc k` over a finite field `k` is maximal. -/
theorem isMaximalFunctionField_ratFunc (k : Type*) [Field k] [Finite k] :
    IsMaximalFunctionField k (RatFunc k) := by
  have hserre := isSerreMaximal_ratFunc k
  rw [isSerreMaximal_iff, genus_ratFunc, zero_mul, add_zero, ← closedPointCount_def] at hserre
  rw [isMaximalFunctionField_iff, hserre, genus_ratFunc, Nat.cast_zero, mul_zero, zero_mul,
    add_zero]
  push_cast
  rfl

/-- Equivalence between `n ≤ closedPointCount k F 1` and the Hasse--Weil upper bound
`n ≤ q + 1 + 2 g √q` for a maximal function field. -/
theorem le_closedPointCount_iff_of_isMaximalFunctionField
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hmax : IsMaximalFunctionField k F) (n : ℕ) :
    n ≤ closedPointCount k F 1 ↔
      (n : ℝ) ≤ (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k) := by
  rw [← (isMaximalFunctionField_iff k F).mp hmax]
  exact Nat.cast_le.symm

/-- Every Hasse--Weil maximal function field over an exact finite constant field is
Serre-maximal. -/
theorem isSerreMaximal_of_isMaximalFunctionField
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F) :
    IsSerreMaximal k F := by
  have hup := natCard_rationalPlaces_le_add_genus_mul_natSqrt_four_mul hF hex
  have hfloor : (Nat.sqrt (4 * Nat.card k) : ℝ) ≤ 2 * Real.sqrt (Nat.card k) := by
    rw [natSqrt_four_mul_eq_floor_two_sqrt]
    exact Nat.floor_le (by positivity)
  have hlow_real :
      (Nat.card k : ℝ) + 1 + (genus k F : ℝ) * (Nat.sqrt (4 * Nat.card k) : ℝ) ≤
        (closedPointCount k F 1 : ℝ) := by
    rw [(isMaximalFunctionField_iff k F).mp hmax]
    have hg_nonneg : (0 : ℝ) ≤ (genus k F : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlow : Nat.card k + 1 + genus k F * Nat.sqrt (4 * Nat.card k) ≤
      Nat.card {P : Place k F // P.degree = 1} := by
    rw [← closedPointCount_def]
    exact_mod_cast hlow_real
  rw [isSerreMaximal_iff]
  exact le_antisymm hup hlow

/-- For a maximal function field $F / k$ of positive genus $g \ge 1$ over an exact finite constant
field $k$, the cardinality $|k|$ is a square. -/
theorem isSquare_card_of_isMaximalFunctionField_of_one_le_genus
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F) (hg : 1 ≤ genus k F) :
    IsSquare (Nat.card k) := by
  have hup := natCard_rationalPlaces_le_add_genus_mul_natSqrt_four_mul hF hex
  rw [← closedPointCount_def] at hup
  have hup_real :
      (closedPointCount k F 1 : ℝ) ≤
        (Nat.card k : ℝ) + 1 + (genus k F : ℝ) * (Nat.sqrt (4 * Nat.card k) : ℝ) := by
    exact_mod_cast hup
  rw [(isMaximalFunctionField_iff k F).mp hmax] at hup_real
  have hg_pos : (0 : ℝ) < (genus k F : ℝ) := Nat.cast_pos.mpr hg
  have hsqrt_ge : 2 * Real.sqrt (Nat.card k) ≤ (Nat.sqrt (4 * Nat.card k) : ℝ) := by
    nlinarith
  have hfloor : (Nat.sqrt (4 * Nat.card k) : ℝ) ≤ 2 * Real.sqrt (Nat.card k) := by
    rw [natSqrt_four_mul_eq_floor_two_sqrt]
    exact Nat.floor_le (by positivity)
  have hsqrt_eq : (Nat.sqrt (4 * Nat.card k) : ℝ) = 2 * Real.sqrt (Nat.card k) :=
    le_antisymm hfloor hsqrt_ge
  have hsq_real : ((Nat.sqrt (4 * Nat.card k) : ℝ)) ^ 2 = 4 * (Nat.card k : ℝ) := by
    rw [hsqrt_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hdisc : finiteFieldDisc (Nat.card k) = 0 := by
    rw [finiteFieldDisc_def]
    have hZ : ((Nat.sqrt (4 * Nat.card k) : ℤ)) ^ 2 = 4 * (Nat.card k : ℤ) := by
      exact_mod_cast hsq_real
    omega
  exact (finiteFieldDisc_eq_zero_iff (Nat.card k)).mp hdisc

/-- If $F / k$ is a maximal function field of positive genus $g \ge 1$ over an exact finite constant
field $k$, then $|k|$ is a square and equals $r^2$ for a prime power $r$. -/
theorem exists_sq_eq_card_of_isMaximalFunctionField_of_one_le_genus
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F) (hg : 1 ≤ genus k F) :
    IsSquare (Nat.card k) ∧ ∃ r : ℕ, IsPrimePow r ∧ Nat.card k = r ^ 2 := by
  have hsq := isSquare_card_of_isMaximalFunctionField_of_one_le_genus hF hex hmax hg
  refine ⟨hsq, ?_⟩
  obtain ⟨r, hr⟩ := hsq
  have hr_sq : Nat.card k = r ^ 2 := by rw [hr, sq]
  let _ : Fintype k := Fintype.ofFinite k
  have hpp_k : IsPrimePow (Nat.card k) := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.isPrimePow_card k
  have hr_ne1 : r ≠ 1 := by
    rintro rfl
    have hlt : 1 < Nat.card k := Finite.one_lt_card
    omega
  have hr_dvd : r ∣ Nat.card k := ⟨r, hr⟩
  exact ⟨r, hpp_k.dvd hr_dvd hr_ne1, hr_sq⟩

/-- Every maximal function field $F / k$ of genus $0$ over a finite constant field $k$ is
$k$-algebra isomorphic to the rational function field `RatFunc k`. -/
theorem nonempty_algEquiv_ratFunc_of_isMaximalFunctionField_of_genus_eq_zero
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hmax : IsMaximalFunctionField k F) (hg : genus k F = 0) :
    Nonempty (F ≃ₐ[k] RatFunc k) := by
  have hcnt : closedPointCount k F 1 = Nat.card k + 1 := by
    have hreal : (closedPointCount k F 1 : ℝ) = ((Nat.card k + 1 : ℕ) : ℝ) := by
      rw [(isMaximalFunctionField_iff k F).mp hmax, hg, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      push_cast
      rfl
    exact_mod_cast hreal
  have h1 : 1 ≤ closedPointCount k F 1 := by
    rw [hcnt]
    omega
  obtain ⟨P, hP⟩ := (one_le_closedPointCount_iff hF 1).mp h1
  exact nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one hF hg
    ⟨WeilDivisor.ofPoint P, by rw [Divisor.degree_ofPoint, hP, Nat.cast_one]⟩

/-- Rational-place count formula $N_1(F / k) = q + 1 + 2 g r$ for a maximal function field when
$r^2 = |k|$. -/
theorem closedPointCount_eq_of_isMaximalFunctionField_of_sq
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hmax : IsMaximalFunctionField k F) {r : ℕ} (hr : r ^ 2 = Nat.card k) :
    closedPointCount k F 1 = Nat.card k + 1 + 2 * genus k F * r := by
  have hsqrt : Real.sqrt (Nat.card k : ℝ) = (r : ℝ) := by
    rw [← hr, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg r)]
  have hreal : (closedPointCount k F 1 : ℝ) = ((Nat.card k + 1 + 2 * genus k F * r : ℕ) : ℝ) := by
    rw [(isMaximalFunctionField_iff k F).mp hmax, hsqrt]
    push_cast
    ring
  exact_mod_cast hreal

/-- **$L$-polynomial of a maximal function field**: when $r^2 = |k|$,
$L_{F/k}(T) = (1 + r T)^{2 g}$. -/
theorem zetaPolynomial_eq_pow_of_isMaximalFunctionField
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F) {r : ℕ} (hr : r ^ 2 = Nat.card k) :
    zetaPolynomial k F = (1 + C (r : ℤ) * X) ^ (2 * genus k F) := by
  have hserre := isSerreMaximal_of_isMaximalFunctionField hF hex hmax
  have hL := zetaPolynomial_eq_pow_of_isSerreMaximal hF hex hserre
  have h4q : 4 * Nat.card k = (2 * r) * (2 * r) := by
    rw [← hr]
    ring
  have hsqrt : Nat.sqrt (4 * Nat.card k) = 2 * r := by
    rw [h4q, Nat.sqrt_eq]
  have hquad :
      (1 + C (Nat.sqrt (4 * Nat.card k) : ℤ) * X + C (Nat.card k : ℤ) * X ^ 2) =
        (1 + C (r : ℤ) * X) ^ 2 := by
    rw [hsqrt, ← hr]
    push_cast
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [hL, hquad, ← pow_mul]

/-- **Coefficients of the $L$-polynomial of a maximal function field**: when $r^2 = |k|$,
$[T^j] L_{F/k}(T) = \binom{2g}{j} r^j$ for $j \le 2g$ and $0$ for $j > 2g$. -/
theorem coeff_zetaPolynomial_of_isMaximalFunctionField
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F) {r : ℕ} (hr : r ^ 2 = Nat.card k) (j : ℕ) :
    (zetaPolynomial k F).coeff j =
      if j ≤ 2 * genus k F then ((2 * genus k F).choose j : ℤ) * (r : ℤ) ^ j else 0 := by
  rw [zetaPolynomial_eq_pow_of_isMaximalFunctionField hF hex hmax hr, add_comm 1 (C (r : ℤ) * X),
    add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (2 * genus k F + 1),
      ((C (r : ℤ) * X) ^ m * (1 : ℤ[X]) ^ (2 * genus k F - m) *
          ((2 * genus k F).choose m : ℤ[X])).coeff j =
        if j = m then ((2 * genus k F).choose m : ℤ) * (r : ℤ) ^ m else 0 := fun m _ ↦ by
    rw [one_pow, mul_one, mul_pow, ← map_pow, ← Polynomial.C_eq_natCast,
      mul_assoc (C ((r : ℤ) ^ m)), mul_comm (X ^ m), ← mul_assoc (C ((r : ℤ) ^ m)), ← map_mul,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm
      exact ite_eq_right_iff.mpr fun hjm ↦ absurd hjm.symm hm
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_le : m ≤ 2 * genus k F := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact ite_eq_right_iff.mpr fun hjm ↦ absurd (hjm ▸ hm_le) hj

/-- Coefficient formula `[T^j] L_{F/k}(T) = (2g).choose j * r ^ j` for `j ≤ 2 * genus k F` when
`r ^ 2 = Nat.card k`. -/
theorem coeff_zetaPolynomial_of_isMaximalFunctionField_of_le
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F) {r : ℕ} (hr : r ^ 2 = Nat.card k)
    {j : ℕ} (hj : j ≤ 2 * genus k F) :
    (zetaPolynomial k F).coeff j = ((2 * genus k F).choose j : ℤ) * (r : ℤ) ^ j := by
  rw [coeff_zetaPolynomial_of_isMaximalFunctionField hF hex hmax hr j, ite_eq_left hj]

/-- Integer effective-divisor expansion for a maximal function field when $r^2 = |k|$:
$(q - 1) A_i(F / k) = \sum_{j = 0}^i \binom{2g}{j} r^j (q^{i + 1 - j} - 1)$. -/
theorem intCast_card_sub_one_mul_effectiveDivisorCount_of_isMaximalFunctionField
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F) {r : ℕ} (hr : r ^ 2 = Nat.card k) (i : ℕ) :
    ((Nat.card k : ℤ) - 1) * (Divisor.effectiveDivisorCount k F i : ℤ) =
      ∑ j ∈ Finset.range (i + 1),
        ((2 * genus k F).choose j : ℤ) * (r : ℤ) ^ j * ((Nat.card k : ℤ) ^ (i + 1 - j) - 1) := by
  rw [intCast_card_sub_one_mul_effectiveDivisorCount_eq_sum_zetaPolynomial hF hex i]
  have hsum_sub :
      ∑ j ∈ Finset.range (min i (2 * genus k F) + 1),
          ((Nat.card k : ℤ) ^ (i + 1 - j) - 1) * (zetaPolynomial k F).coeff j =
        ∑ j ∈ Finset.range (i + 1),
          ((Nat.card k : ℤ) ^ (i + 1 - j) - 1) * (zetaPolynomial k F).coeff j := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _)))
      fun j hj1 hj2 ↦ ?_
    simp only [Finset.mem_range, not_lt] at hj1 hj2
    have hgt : 2 * genus k F < j := by omega
    rw [coeff_zetaPolynomial_of_gt k F hgt, mul_zero]
  rw [hsum_sub]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_zetaPolynomial_of_isMaximalFunctionField hF hex hmax hr j]
  split_ifs with hj
  · ring
  · have hch : (2 * genus k F).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hch]

/-- Real effective-divisor formula for a maximal function field when $r^2 = |k|$:
$A_i(F / k) = \sum_{j = 0}^i \binom{2g}{j} r^j \frac{q^{i + 1 - j} - 1}{q - 1}$. -/
theorem effectiveDivisorCount_of_isMaximalFunctionField
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F) {r : ℕ} (hr : r ^ 2 = Nat.card k) (i : ℕ) :
    (Divisor.effectiveDivisorCount k F i : ℝ) =
      ∑ j ∈ Finset.range (i + 1),
        ((2 * genus k F).choose j : ℝ) * (r : ℝ) ^ j *
          (((Nat.card k : ℝ) ^ (i + 1 - j) - 1) / ((Nat.card k : ℝ) - 1)) := by
  have hq : (1 : ℝ) < (Nat.card k : ℝ) := by exact_mod_cast Finite.one_lt_card (α := k)
  have hq_sub : (Nat.card k : ℝ) - 1 ≠ 0 := by linarith
  have hid := congr_arg (Int.cast : ℤ → ℝ)
    (intCast_card_sub_one_mul_effectiveDivisorCount_of_isMaximalFunctionField hF hex hmax hr i)
  push_cast at hid
  have hsum :
      (∑ j ∈ Finset.range (i + 1),
          ((2 * genus k F).choose j : ℝ) * (r : ℝ) ^ j *
            (((Nat.card k : ℝ) ^ (i + 1 - j) - 1) / ((Nat.card k : ℝ) - 1))) *
          ((Nat.card k : ℝ) - 1) =
        ∑ j ∈ Finset.range (i + 1),
          ((2 * genus k F).choose j : ℝ) * (r : ℝ) ^ j *
            ((Nat.card k : ℝ) ^ (i + 1 - j) - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, div_mul_cancel₀ _ hq_sub]
  refine mul_left_cancel₀ hq_sub ?_
  rw [hid, mul_comm ((Nat.card k : ℝ) - 1)]
  exact hsum.symm

/-- Specialization of the general nonlinear code construction to a maximal function field
(requiring the explicit guard $0 \le m + s$). -/
theorem exists_code_maximal_of_le
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F)
    {n : ℕ}
    (hn_high : (n : ℝ) ≤ (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k))
    {m : ℤ} (hm : 2 * (genus k F : ℤ) - 1 ≤ m) {s : ℕ} (hms : 0 ≤ m + (s : ℤ))
    (hdist_pos : 0 < (n : ℤ) - m - 2 * (s : ℤ)) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (∀ {m₀ : ℕ}, (m₀ : ℤ) = m - (genus k F : ℤ) + 1 →
        1 + ∑ i ∈ Finset.range (s + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F i ≤ C.card) ∧
      (1 : ℝ) + ∑ i ∈ Finset.range (s + 1),
          ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ (m - (genus k F : ℤ) + 1) *
            (Divisor.effectiveDivisorCount k F i : ℝ) ≤ (C.card : ℝ) ∧
      (n : ℤ) - m - 2 * (s : ℤ) ≤ ((C : Set (Fin n → Option k)).hammingMinDist : ℤ) := by
  have hn := (le_closedPointCount_iff_of_isMaximalFunctionField hmax n).mpr hn_high
  exact exists_code_construction hF hex hn hm hms hdist_pos

/-- Exact-distance nonlinear code specialization for a maximal function field. -/
theorem exists_code_maximal_exact_dist
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F)
    {n d : ℕ}
    (hn_high : (n : ℝ) ≤ (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k))
    {m : ℤ} (hm_pos : 1 ≤ m) (hm_low : 2 * (genus k F : ℤ) - 1 ≤ m)
    (hd_low : 2 ≤ d) (hd_high : (d : ℤ) ≤ (n : ℤ) - m) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      (∀ m' ∈ Finset.Icc (2 * (genus k F : ℤ) - 1) ((n : ℤ) - d), ∀ {m₀ s₀ : ℕ},
        (m₀ : ℤ) = m' - (genus k F : ℤ) + 1 → (2 * s₀ : ℤ) ≤ (n : ℤ) - d - m' →
        1 + ∑ i ∈ Finset.range (s₀ + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F i ≤ C.card) ∧
      (Finset.Icc (2 * (genus k F : ℤ) - 1) ((n : ℤ) - d)).sup'
        ⟨m, Finset.mem_Icc.mpr ⟨hm_low, by omega⟩⟩
        (fun m' ↦ 1 + ∑ i ∈ Finset.range (((n : ℤ) - (d : ℤ) - m').toNat / 2 + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ (m' - (genus k F : ℤ) + 1).toNat *
            Divisor.effectiveDivisorCount k F i) ≤ C.card ∧
      (∀ m' ∈ Finset.Icc (2 * (genus k F : ℤ) - 1) ((n : ℤ) - d),
        (1 : ℝ) + ∑ i ∈ Finset.range (((n : ℤ) - (d : ℤ) - m').toNat / 2 + 1),
          ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ (m' - (genus k F : ℤ) + 1) *
            (Divisor.effectiveDivisorCount k F i : ℝ) ≤ (C.card : ℝ)) ∧
      (Finset.Icc (2 * (genus k F : ℤ) - 1) ((n : ℤ) - d)).sup'
        ⟨m, Finset.mem_Icc.mpr ⟨hm_low, by omega⟩⟩
        (fun m' ↦ (1 : ℝ) + ∑ i ∈ Finset.range (((n : ℤ) - (d : ℤ) - m').toNat / 2 + 1),
          ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ (m' - (genus k F : ℤ) + 1) *
            (Divisor.effectiveDivisorCount k F i : ℝ)) ≤ (C.card : ℝ) := by
  have hn := (le_closedPointCount_iff_of_isMaximalFunctionField hmax n).mpr hn_high
  exact exists_code_construction_exact_dist hF hex hn hm_pos hm_low hd_low hd_high

end MaximalFunctionField

/-! ### 2. Rational-place count and maximality of Hermitian function fields -/

section HermitianMaximality

open scoped IntermediateField

private lemma cast_pow_eq_zero_of_expChar
    {K : Type*} [Field K] {p n : ℕ} [hExp : ExpChar K p] (hq : 1 < p ^ n) :
    ((p ^ n : ℕ) : K) = 0 := by
  cases hExp with
  | zero => simp at hq
  | prime hp =>
    have hn : n ≠ 0 := by
      rintro rfl
      simp at hq
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow hn]

private lemma evalOption_eq_some_zero_of_ord_pos
    {K F : Type*} [Field K] [Field F] [Algebra K F] {P : Place K F} (hP : P.degree = 1)
    {z : F} (hz : 0 < P.ord z) :
    evalOption hP z = some 0 := by
  rw [evalOption_eq_some_iff_valuation_sub_lt_one, map_zero, sub_zero]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · exact (P.valuation_lt_one_iff_ord_pos hz0).mpr hz

private lemma exists_hermitian_pole_place
    {K F : Type*} [Field K] [Field F] [Algebra K F] {q : ℕ} {x y : F}
    (h : IsHermitianCoordinates K q x y) (hq : 1 < q) :
    ∃ P_inf : Place K F, P_inf.degree = 1 ∧ P_inf.ord x < 0 := by
  have hF := h.isFunctionField
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  let G_inf := Divisor.poles hF (Units.mk0 x hx0)
  have hdeg : Divisor.degree G_inf = (q : ℤ) := by
    have hd := Divisor.degree_poles hF (Units.mk0 x hx0) h.transcendental_x
    rw [Units.val_mk0, h.finrank_adjoin_x hq] at hd
    exact hd
  have hG_ne : G_inf ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hdeg
    omega
  obtain ⟨P_inf, hP_supp⟩ := Finsupp.support_nonempty_iff.mpr hG_ne
  have hord_neg : P_inf.ord x < 0 := by
    have hm := (Divisor.mem_support_poles_iff hF).mp hP_supp
    simpa using hm
  have hdvd : (q : ℤ) ∣ -P_inf.ord x := by
    rw [dvd_neg]
    have hcop : IsCoprime (q : ℤ) (q + 1) := ⟨-1, 1, by ring⟩
    exact hcop.dvd_of_dvd_mul_left ⟨P_inf.ord y, (h.mul_ord_y_eq hq hord_neg).symm⟩
  have hq_le_coeff : (q : ℤ) ≤ G_inf.coeff P_inf := by
    have hcoeff : G_inf.coeff P_inf = -P_inf.ord x := by
      rw [Divisor.coeff_poles, Units.val_mk0, max_eq_left (by omega)]
    rw [hcoeff]
    exact Int.le_of_dvd (by omega) hdvd
  have hsingle : G_inf.coeff P_inf * (P_inf.degree : ℤ) ≤ Divisor.degree G_inf := by
    rw [Divisor.degree_eq_sum_support]
    exact Finset.single_le_sum
      (f := fun Q ↦ G_inf.coeff Q * (Q.degree : ℤ))
      (fun Q _ ↦ mul_nonneg (WeilDivisor.coeff_nonneg (Divisor.poles_nonneg hF _) Q)
        (Int.natCast_nonneg _))
      hP_supp
  have hdeg1 : 1 ≤ P_inf.degree := P_inf.one_le_degree_of_isFunctionField hF
  have hdeg_eq : P_inf.degree = 1 := by
    rw [hdeg] at hsingle
    nlinarith
  exact ⟨P_inf, hdeg_eq, hord_neg⟩

private lemma exists_hermitian_zero_place
    {K F : Type*} [Field K] [Field F] [Algebra K F] {q : ℕ} {x y : F}
    (h : IsHermitianCoordinates K q x y) (hq : 1 < q) :
    ∃ P₀ : Place K F, P₀.degree = 1 ∧ 0 < P₀.ord x ∧ 0 < P₀.ord y := by
  have hF := h.isFunctionField
  have hy0 : y ≠ 0 := h.transcendental_y.ne_zero
  have hadj_yx : K⟮y⟯⟮x⟯ = ⊤ :=
    IntermediateField.restrictScalars_injective K <| by
      rw [IntermediateField.adjoin_simple_adjoin_simple, Set.pair_comm y x, h.adjoin_eq_top,
        IntermediateField.restrictScalars_top]
  let poly_x : K⟮y⟯[X] :=
    X ^ (q + 1) - C (IntermediateField.AdjoinSimple.gen K y ^ q +
      IntermediateField.AdjoinSimple.gen K y)
  have hmonic : poly_x.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have hnatDeg : poly_x.natDegree = q + 1 := Polynomial.natDegree_X_pow_sub_C
    (IntermediateField.AdjoinSimple.gen K y ^ q + IntermediateField.AdjoinSimple.gen K y)
  have haeval : Polynomial.aeval x poly_x = 0 := by
    simp [poly_x, h.equation.symm]
  have hx_int : IsIntegral K⟮y⟯ x := ⟨poly_x, hmonic, by rwa [← Polynomial.aeval_def]⟩
  have _ : FiniteDimensional K⟮y⟯ K⟮y⟯⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx_int
  have hFD_y : FiniteDimensional K⟮y⟯ F := by
    rw [hadj_yx] at ‹FiniteDimensional K⟮y⟯ K⟮y⟯⟮x⟯›
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have hfin_le : Module.finrank K⟮y⟯ F ≤ q + 1 := by
    rw [← IntermediateField.finrank_top', ← hadj_yx, IntermediateField.adjoin.finrank hx_int,
      ← hnatDeg]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ haeval) hmonic.ne_zero
  let G₀ := Divisor.zeros hF (Units.mk0 y hy0)
  have hdeg_zeros : Divisor.degree G₀ = (Module.finrank K⟮y⟯ F : ℤ) := by
    have hd := Divisor.degree_zeros hF (Units.mk0 y hy0) h.transcendental_y
    rwa [Units.val_mk0] at hd
  have hfin_pos : 0 < Module.finrank K⟮y⟯ F := Module.finrank_pos
  have hG₀_ne : G₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hdeg_zeros
    omega
  obtain ⟨P₀, hP₀_supp⟩ := Finsupp.support_nonempty_iff.mpr hG₀_ne
  have hord_y : 0 < P₀.ord y := by
    have hm := (Divisor.mem_support_zeros_iff hF).mp hP₀_supp
    simpa using hm
  have hord_yq_gt : P₀.ord y < P₀.ord (y ^ q) := by
    rw [P₀.ord_pow]
    have hqZ : (1 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    nlinarith
  have hord_sum : P₀.ord (y ^ q + y) = P₀.ord y := by
    rw [P₀.ord_add_eq_min_of_ord_ne (pow_ne_zero q hy0) hy0 hord_yq_gt.ne',
      min_eq_right hord_yq_gt.le]
  have hord_eq : ((q : ℤ) + 1) * P₀.ord x = P₀.ord y := by
    have heq := congrArg P₀.ord h.equation
    rw [hord_sum, P₀.ord_pow, Nat.cast_add, Nat.cast_one] at heq
    exact heq.symm
  have hord_x : 1 ≤ P₀.ord x := by nlinarith
  have hcoeff_ge : (q : ℤ) + 1 ≤ G₀.coeff P₀ := by
    have hc : G₀.coeff P₀ = P₀.ord y := by
      rw [Divisor.coeff_zeros, Units.val_mk0, max_eq_left hord_y.le]
    rw [hc]
    nlinarith
  have hsingle : G₀.coeff P₀ * (P₀.degree : ℤ) ≤ Divisor.degree G₀ := by
    rw [Divisor.degree_eq_sum_support]
    exact Finset.single_le_sum
      (f := fun Q ↦ G₀.coeff Q * (Q.degree : ℤ))
      (fun Q _ ↦ mul_nonneg (WeilDivisor.coeff_nonneg (Divisor.zeros_nonneg hF _) Q)
        (Int.natCast_nonneg _))
      hP₀_supp
  have hdeg1 : 1 ≤ P₀.degree := P₀.one_le_degree_of_isFunctionField hF
  have hdeg_eq : P₀.degree = 1 := by
    rw [hdeg_zeros] at hsingle
    have hfinZ : (Module.finrank K⟮y⟯ F : ℤ) ≤ (q : ℤ) + 1 := by exact_mod_cast hfin_le
    nlinarith
  exact ⟨P₀, hdeg_eq, by omega, hord_y⟩

/-- **Rational-place count of a Hermitian function field (`\cite[Lemma 6.4.4]{St09}`)**: if $F / K$
has Hermitian coordinates $y^{p^n} + y = x^{p^n + 1}$ over a finite field $K$ of cardinality
$|K| = (p^n)^2$ (`[ExpChar K p]`), then $F / K$ has exactly $(p^n)^3 + 1$ rational places. -/
theorem closedPointCount_hermitian_eq
    {K F : Type*} [Field K] [Finite K] [Field F] [Algebra K F]
    {p n : ℕ} [ExpChar K p] {x y : F}
    (h : IsHermitianCoordinates K (p ^ n) x y) (hK : Nat.card K = (p ^ n) ^ 2) :
    closedPointCount K F 1 = (p ^ n) ^ 3 + 1 := by
  have hq : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have hchar : ((p ^ n : ℕ) : K) = 0 := cast_pow_eq_zero_of_expChar hq
  have hF := h.isFunctionField
  have hex := h.isIntegrallyClosedIn hq hchar
  have h2g := h.two_mul_genus_eq hq hchar
  obtain ⟨P_inf, hP_inf_deg, hP_inf_ord⟩ := exists_hermitian_pole_place h hq
  obtain ⟨P₀, hP₀_deg, hP₀_x, hP₀_y⟩ := exists_hermitian_zero_place h hq
  let T := hermitianTranslations K p n x y
  have hT_fin : Finite T := h.finite_hermitianTranslations
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Finite {P : Place K F // P.degree = 1} := (finite_setOf_place_degree_eq hF 1).to_subtype
  let orbitMap : Option T → {P : Place K F // P.degree = 1}
    | none => ⟨P_inf, hP_inf_deg⟩
    | some σ => ⟨σ.1⁻¹ • P₀, by rw [Place.degree_smul]; exact hP₀_deg⟩
  have horbit_nonneg : ∀ σ : T, 0 ≤ (σ.1⁻¹ • P₀).ord x := by
    intro σ
    obtain ⟨a, _, _, _, hσx, _⟩ := mem_hermitianTranslations.mp σ.2
    have hinv_symm : (σ.1⁻¹ : F ≃ₐ[K] F).symm = σ.1 := rfl
    rw [Place.ord_smul, hinv_symm, hσx]
    have hx_mem : x ∈ P₀.integers := P₀.mem_integers_iff_ord_nonneg.mpr hP₀_x.le
    exact P₀.mem_integers_iff_ord_nonneg.mp
      (add_mem hx_mem (P₀.algebraMap_mem_integers a))
  have hinj : Function.Injective orbitMap := by
    rintro (_ | σ₁) (_ | σ₂) heq
    · rfl
    · exfalso
      have hP_eq : P_inf = σ₂.1⁻¹ • P₀ := congrArg Subtype.val heq
      have h0 := horbit_nonneg σ₂
      rw [← hP_eq] at h0
      omega
    · exfalso
      have hP_eq : σ₁.1⁻¹ • P₀ = P_inf := congrArg Subtype.val heq
      have h0 := horbit_nonneg σ₁
      rw [hP_eq] at h0
      omega
    · congr 1
      have hP_eq : σ₁.1⁻¹ • P₀ = σ₂.1⁻¹ • P₀ := congrArg Subtype.val heq
      let τ : F ≃ₐ[K] F := σ₂.1 * σ₁.1⁻¹
      have hτ_mem : τ ∈ T := Subgroup.mul_mem _ σ₂.2 (Subgroup.inv_mem _ σ₁.2)
      have hfix : τ • P₀ = P₀ := by
        dsimp only [τ]
        rw [mul_smul, hP_eq, smul_inv_smul]
      obtain ⟨a, b, ha, hb, hτ_eq⟩ := h.exists_translation_eq hq hτ_mem
      have hτx : τ x = x + algebraMap K F a := by
        rw [← hτ_eq, h.translation_apply_x hq ha hb]
      have hτy : τ y = y + algebraMap K F (a ^ p ^ n) * x + algebraMap K F b := by
        rw [← hτ_eq, h.translation_apply_y hq ha hb]
      have hord_τx : 0 < P₀.ord (x + algebraMap K F a) := by
        rw [← hτx, ← hfix, Place.ord_smul_apply]
        exact hP₀_x
      have ha0 : a = 0 := by
        have he1 := evalOption_eq_some_zero_of_ord_pos hP₀_deg hord_τx
        have he2 := evalOption_eq_some_zero_of_ord_pos hP₀_deg hP₀_x
        have hsub := evalOption_sub he1 he2
        rw [add_sub_cancel_left, evalOption_algebraMap, sub_zero, Option.some.injEq] at hsub
        exact hsub
      have hτy' : τ y = y + algebraMap K F b := by
        rw [hτy, ha0, zero_pow (by omega : p ^ n ≠ 0), map_zero, zero_mul, add_zero]
      have hord_τy : 0 < P₀.ord (y + algebraMap K F b) := by
        rw [← hτy', ← hfix, Place.ord_smul_apply]
        exact hP₀_y
      have hb0 : b = 0 := by
        have he1 := evalOption_eq_some_zero_of_ord_pos hP₀_deg hord_τy
        have he2 := evalOption_eq_some_zero_of_ord_pos hP₀_deg hP₀_y
        have hsub := evalOption_sub he1 he2
        rw [add_sub_cancel_left, evalOption_algebraMap, sub_zero, Option.some.injEq] at hsub
        exact hsub
      subst ha0 hb0
      rw [h.translation_zero hq ha hb] at hτ_eq
      exact Subtype.ext (mul_inv_eq_one.mp hτ_eq.symm).symm
  have hlow : (p ^ n) ^ 3 + 1 ≤ closedPointCount K F 1 := by
    rw [closedPointCount_def]
    have hle := Nat.card_le_card_of_injective orbitMap hinj
    have hopt_card : Nat.card (Option T) = Nat.card T + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
    rw [hopt_card, h.natCard_hermitianTranslations hK] at hle
    exact hle
  have hup_serre := natCard_rationalPlaces_le_add_genus_mul_natSqrt_four_mul hF hex
  rw [← closedPointCount_def, hK] at hup_serre
  have hsqrt : Nat.sqrt (4 * (p ^ n) ^ 2) = 2 * p ^ n := by
    rw [show 4 * (p ^ n) ^ 2 = (2 * p ^ n) * (2 * p ^ n) by ring, Nat.sqrt_eq]
  rw [hsqrt] at hup_serre
  have hup : closedPointCount K F 1 ≤ (p ^ n) ^ 3 + 1 := by
    have hmul : genus K F * (2 * p ^ n) = p ^ n * (p ^ n - 1) * p ^ n := by
      calc genus K F * (2 * p ^ n)
          = (2 * genus K F) * p ^ n := by ring
        _ = p ^ n * (p ^ n - 1) * p ^ n := by rw [h2g]
    rw [hmul] at hup_serre
    have hq1 : 1 ≤ p ^ n := by omega
    have hident : (p ^ n) ^ 2 + 1 + p ^ n * (p ^ n - 1) * p ^ n = (p ^ n) ^ 3 + 1 := by
      zify [hq1]
      ring
    rwa [hident] at hup_serre
  exact le_antisymm hup hlow

/-- **Maximality of Hermitian function fields (`\cite[Lemma 6.4.4]{St09}`)**: every Hermitian
function field $F = K(x, y)$ with $y^{p^n} + y = x^{p^n + 1}$ over a finite field $K$ of
cardinality $|K| = (p^n)^2$ (`[ExpChar K p]`) satisfies `IsMaximalFunctionField K F`. -/
theorem isMaximalFunctionField_of_isHermitianCoordinates
    {K F : Type*} [Field K] [Finite K] [Field F] [Algebra K F]
    {p n : ℕ} [ExpChar K p] {x y : F}
    (h : IsHermitianCoordinates K (p ^ n) x y) (hK : Nat.card K = (p ^ n) ^ 2) :
    IsMaximalFunctionField K F := by
  have hq : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have hchar : ((p ^ n : ℕ) : K) = 0 := cast_pow_eq_zero_of_expChar hq
  have hcnt := closedPointCount_hermitian_eq h hK
  have h2g := h.two_mul_genus_eq hq hchar
  rw [isMaximalFunctionField_iff, hcnt, hK]
  have hsqrt : Real.sqrt (((p ^ n) ^ 2 : ℕ) : ℝ) = ((p ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_pow (p ^ n) 2, Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hsqrt]
  have h2gR : 2 * (genus K F : ℝ) = ((p ^ n : ℕ) : ℝ) * (((p ^ n : ℕ) : ℝ) - 1) := by
    have hq1 : 1 ≤ p ^ n := by omega
    have hcast : ((2 * genus K F : ℕ) : ℝ) = ((p ^ n * (p ^ n - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast h2g
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one] at hcast
    exact hcast
  rw [Nat.cast_add, Nat.cast_pow (p ^ n) 3, Nat.cast_pow (p ^ n) 2, Nat.cast_one]
  linear_combination -((p ^ n : ℕ) : ℝ) * h2gR

end HermitianMaximality

end Papers.arxiv_2208_14569
