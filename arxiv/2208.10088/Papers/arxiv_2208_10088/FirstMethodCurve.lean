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

public import Papers.arxiv_2208_10088.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 2: First-Method Parameters, Quartic (1), and Elliptic Curve $E$

This module formalizes the geometric setup of Section 2 of Tomita and Couto
(`arXiv:2208.10088v1`, lines 40–84): the parameters $(a, b) = ((m^2 - n^2)/2, (m^2 + n^2)/2)$,
the opposite-parity link, the quadratic parameterization solving $a x^2 + b y^2 = u^2$, quartic
equation (1), Washington's Weierstrass curve $E$, its integral scaling model and discriminant,
the explicit birational transformation formulas, and the rational point $P$ on $E$.

## Main declarations

- `Papers.arxiv_2208_10088.firstMethodA`, `Papers.arxiv_2208_10088.firstMethodB`,
  `Papers.arxiv_2208_10088.firstMethodIntA`, `Papers.arxiv_2208_10088.firstMethodIntB`,
  `Papers.arxiv_2208_10088.firstMethod_opposite_parity_link`:
  the parameters $(a, b) = ((m^2 - n^2)/2, (m^2 + n^2)/2)$ and the opposite-parity link.
- `Papers.arxiv_2208_10088.firstMethodParamX`, `Papers.arxiv_2208_10088.firstMethodParamY`,
  `Papers.arxiv_2208_10088.firstMethodParamU`,
  `Papers.arxiv_2208_10088.firstMethod_quarticEquation_iff`,
  `Papers.arxiv_2208_10088.firstMethod_ratSol_of_quarticEquation`:
  quadratic parameterization reducing to quartic equation (1).
- `Papers.arxiv_2208_10088.firstMethodCurve`, `Papers.arxiv_2208_10088.firstMethodIntCurve`,
  `Papers.arxiv_2208_10088.firstMethodCurve_eq_quarticWeierstrass`,
  `Papers.arxiv_2208_10088.firstMethodCurve_Δ`,
  `Papers.arxiv_2208_10088.isElliptic_firstMethodCurve_rat`:
  elliptic curve $E$, integral model, discriminant, and nondegeneracy criteria.
- `Papers.arxiv_2208_10088.firstMethodForwardU`, `Papers.arxiv_2208_10088.firstMethodForwardV`,
  `Papers.arxiv_2208_10088.firstMethodInverseX`, `Papers.arxiv_2208_10088.firstMethodInverseY`,
  `Papers.arxiv_2208_10088.firstMethod_birational_maps_eq`,
  `Papers.arxiv_2208_10088.firstMethodPoint`:
  explicit birational coordinate maps and the distinguished rational point $P$ on $E$.

## Source correspondence

* Section 2 (`main.tex`, lines 47–84):
  Brahmagupta specialization, quartic equation (1), elliptic curve $E$, birational maps, point
  $P$, and opposite-parity remark.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_10088

open WeierstrassCurve

private lemma algebraMap_self_apply {K : Type*} [Field K] (x : K) : algebraMap K K x = x := rfl

/-! ### Parameters $(a, b)$ and same-parity arithmetic -/

/-- The parameter $a = (m^2 - n^2)/2$ over a field $K$. -/
@[expose] def firstMethodA {K : Type*} [Field K] (m n : K) : K :=
  (m ^ 2 - n ^ 2) / 2

/-- Unfolding lemma for `firstMethodA`. -/
theorem firstMethodA_def {K : Type*} [Field K] (m n : K) :
    firstMethodA m n = (m ^ 2 - n ^ 2) / 2 := rfl

/-- The parameter $b = (m^2 + n^2)/2$ over a field $K$. -/
@[expose] def firstMethodB {K : Type*} [Field K] (m n : K) : K :=
  (m ^ 2 + n ^ 2) / 2

/-- Unfolding lemma for `firstMethodB`. -/
theorem firstMethodB_def {K : Type*} [Field K] (m n : K) :
    firstMethodB m n = (m ^ 2 + n ^ 2) / 2 := rfl

/-- The integer parameter $a = (m^2 - n^2)/2$ for same-parity integers $m, n$. -/
@[expose] def firstMethodIntA (m n : ℤ) : ℤ :=
  (m ^ 2 - n ^ 2) / 2

/-- Unfolding lemma for `firstMethodIntA`. -/
theorem firstMethodIntA_def (m n : ℤ) :
    firstMethodIntA m n = (m ^ 2 - n ^ 2) / 2 := rfl

/-- The integer parameter $b = (m^2 + n^2)/2$ for same-parity integers $m, n$. -/
@[expose] def firstMethodIntB (m n : ℤ) : ℤ :=
  (m ^ 2 + n ^ 2) / 2

/-- Unfolding lemma for `firstMethodIntB`. -/
theorem firstMethodIntB_def (m n : ℤ) :
    firstMethodIntB m n = (m ^ 2 + n ^ 2) / 2 := rfl

private lemma two_dvd_sq_sub_and_add_of_mod_eq {m n : ℤ} (hpar : m % 2 = n % 2) :
    (2 : ℤ) ∣ m ^ 2 - n ^ 2 ∧ (2 : ℤ) ∣ m ^ 2 + n ^ 2 := by
  rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases Int.even_or_odd n with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact ⟨⟨2 * (r ^ 2 - s ^ 2), by ring1⟩, ⟨2 * (r ^ 2 + s ^ 2), by ring1⟩⟩
  · omega
  · omega
  · exact ⟨⟨2 * (r ^ 2 + r - s ^ 2 - s), by ring1⟩, ⟨2 * (r ^ 2 + r + s ^ 2 + s) + 1, by ring1⟩⟩

/-- When $m$ and $n$ have the same parity, `(firstMethodIntA m n : ℚ)` agrees with
`firstMethodA (m : ℚ) (n : ℚ)`. -/
theorem firstMethodIntA_cast_rat {m n : ℤ} (hpar : m % 2 = n % 2) :
    (firstMethodIntA m n : ℚ) = firstMethodA (m : ℚ) (n : ℚ) := by
  obtain ⟨⟨k, hk⟩, _⟩ := two_dvd_sq_sub_and_add_of_mod_eq hpar
  rw [firstMethodIntA_def, firstMethodA_def, hk,
    Int.mul_ediv_cancel_left k (by decide : (2 : ℤ) ≠ 0)]
  have hkq : ((2 * k : ℤ) : ℚ) = (m : ℚ) ^ 2 - (n : ℚ) ^ 2 := by exact_mod_cast hk.symm
  push_cast at hkq ⊢
  linarith

/-- When $m$ and $n$ have the same parity, `(firstMethodIntB m n : ℚ)` agrees with
`firstMethodB (m : ℚ) (n : ℚ)`. -/
theorem firstMethodIntB_cast_rat {m n : ℤ} (hpar : m % 2 = n % 2) :
    (firstMethodIntB m n : ℚ) = firstMethodB (m : ℚ) (n : ℚ) := by
  obtain ⟨_, ⟨k, hk⟩⟩ := two_dvd_sq_sub_and_add_of_mod_eq hpar
  rw [firstMethodIntB_def, firstMethodB_def, hk,
    Int.mul_ediv_cancel_left k (by decide : (2 : ℤ) ≠ 0)]
  have hkq : ((2 * k : ℤ) : ℚ) = (m : ℚ) ^ 2 + (n : ℚ) ^ 2 := by exact_mod_cast hk.symm
  push_cast at hkq ⊢
  linarith

/-- For same-parity integers $m, n$, $a + b = m^2$. -/
theorem firstMethodIntA_add_firstMethodIntB {m n : ℤ} (hpar : m % 2 = n % 2) :
    firstMethodIntA m n + firstMethodIntB m n = m ^ 2 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [firstMethodIntA_cast_rat hpar, firstMethodIntB_cast_rat hpar,
    firstMethodA_def, firstMethodB_def]
  ring1

/-- For same-parity integers $m, n$, $2(a^2 + b^2) = m^4 + n^4$. -/
theorem two_mul_firstMethodIntA_sq_add_sq {m n : ℤ} (hpar : m % 2 = n % 2) :
    2 * (firstMethodIntA m n ^ 2 + firstMethodIntB m n ^ 2) = m ^ 4 + n ^ 4 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [firstMethodIntA_cast_rat hpar, firstMethodIntB_cast_rat hpar,
    firstMethodA_def, firstMethodB_def]
  ring1

/-- Opposite-parity equivalence: when $m, n \in \mathbb{Z}$ have opposite parity,
$h = m^4 + n^4$ is odd, $a^2 + b^2 = h / 2$ over $\mathbb{Q}$, and solutions of
$(a^2 + b^2)(x^4 + y^4) = z^4 + w^4$ correspond to $h(x^4 + y^4) = 2(z^4 + w^4)$. -/
theorem firstMethod_opposite_parity_link {m n : ℤ} (hpar : m % 2 ≠ n % 2) (x y z w : ℚ) :
    Odd (m ^ 4 + n ^ 4) ∧
      (IsRationalFourthPowerSumEq
        (firstMethodA (m : ℚ) (n : ℚ) ^ 2 + firstMethodB (m : ℚ) (n : ℚ) ^ 2) x y z w ↔
        ((m ^ 4 + n ^ 4 : ℤ) : ℚ) * (x ^ 4 + y ^ 4) = 2 * (z ^ 4 + w ^ 4)) := by
  refine ⟨?_, ?_⟩
  · rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
      rcases Int.even_or_odd n with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · omega
    · refine ⟨8 * r ^ 4 + 8 * s ^ 4 + 16 * s ^ 3 + 12 * s ^ 2 + 4 * s, by ring1⟩
    · refine ⟨8 * r ^ 4 + 16 * r ^ 3 + 12 * r ^ 2 + 4 * r + 8 * s ^ 4, by ring1⟩
    · omega
  · rw [isRationalFourthPowerSumEq_iff, firstMethodA_def, firstMethodB_def]
    push_cast
    constructor
    · intro h
      linear_combination (norm := ring1) 2 * h
    · intro h
      linear_combination (norm := ring1) h / 2

/-! ### Quadratic parameterization and quartic curve (1) -/

/-- The quadratic polynomial $x(k) = k^2 - 2 m k + 4 a - 3 m^2$. -/
@[expose] def firstMethodParamX {R : Type*} [Ring R] (m a k : R) : R :=
  k ^ 2 - 2 * m * k + 4 * a - 3 * m ^ 2

/-- Unfolding lemma for `firstMethodParamX`. -/
theorem firstMethodParamX_def {R : Type*} [Ring R] (m a k : R) :
    firstMethodParamX m a k = k ^ 2 - 2 * m * k + 4 * a - 3 * m ^ 2 := rfl

/-- The quadratic polynomial $y(k) = -k^2 - 2 m k + 4 a - m^2$. -/
@[expose] def firstMethodParamY {R : Type*} [Ring R] (m a k : R) : R :=
  -k ^ 2 - 2 * m * k + 4 * a - m ^ 2

/-- Unfolding lemma for `firstMethodParamY`. -/
theorem firstMethodParamY_def {R : Type*} [Ring R] (m a k : R) :
    firstMethodParamY m a k = -k ^ 2 - 2 * m * k + 4 * a - m ^ 2 := rfl

/-- The quadratic polynomial $u(k) = m k^2 + 2(m^2 - 2 a) k + m^3$ solving
$a x(k)^2 + b y(k)^2 = u(k)^2$ whenever $a + b = m^2$. -/
@[expose] def firstMethodParamU {R : Type*} [Ring R] (m a k : R) : R :=
  m * k ^ 2 + 2 * (m ^ 2 - 2 * a) * k + m ^ 3

/-- Unfolding lemma for `firstMethodParamU`. -/
theorem firstMethodParamU_def {R : Type*} [Ring R] (m a k : R) :
    firstMethodParamU m a k = m * k ^ 2 + 2 * (m ^ 2 - 2 * a) * k + m ^ 3 := rfl

/-- Whenever $a + b = m^2$, the quadratic parameterization $(x(k), y(k))$ satisfies
$a x(k)^2 + b y(k)^2 = u(k)^2$. -/
theorem firstMethodParam_first_eq {R : Type*} [CommRing R] {m a b : R} (hab : a + b = m ^ 2)
    (k : R) :
    firstMethodParamX m a k ^ 2 * a + firstMethodParamY m a k ^ 2 * b =
      firstMethodParamU m a k ^ 2 := by
  have hb : b = m ^ 2 - a := eq_sub_of_add_eq' hab
  rw [hb, firstMethodParamX_def, firstMethodParamY_def, firstMethodParamU_def]
  ring1

/-- Whenever $a + b = m^2$, $b x(k)^2 - a y(k)^2$ expands to the quartic polynomial in $k$
parameterized by $a$ and $m$. -/
theorem firstMethodParam_second_poly {R : Type*} [CommRing R] {m a b : R} (hab : a + b = m ^ 2)
    (k : R) :
    firstMethodParamX m a k ^ 2 * b - firstMethodParamY m a k ^ 2 * a =
      (m ^ 2 - 2 * a) * k ^ 4 - 4 * k ^ 3 * m ^ 3 + (4 * a * m ^ 2 - 2 * m ^ 4) * k ^ 2 +
        (-32 * a * m ^ 3 + 32 * a ^ 2 * m + 12 * m ^ 5) * k +
        48 * a ^ 2 * m ^ 2 - 32 * a ^ 3 - 34 * a * m ^ 4 + 9 * m ^ 6 := by
  have hb : b = m ^ 2 - a := eq_sub_of_add_eq' hab
  rw [hb, firstMethodParamX_def, firstMethodParamY_def]
  ring1

/-- Leading $U^4$-coefficient $5 m^4 n^2 + 4 n^6$ of the quartic curve. -/
@[expose] def firstMethodQuarticA {R : Type*} [Ring R] (m n : R) : R :=
  5 * m ^ 4 * n ^ 2 + 4 * n ^ 6

/-- Cubic $U^3$-coefficient $4 m^5 + 8 m n^4$ of the quartic curve. -/
@[expose] def firstMethodQuarticB {R : Type*} [Ring R] (m n : R) : R :=
  4 * m ^ 5 + 8 * m * n ^ 4

/-- Quadratic $U^2$-coefficient $-2 m^2 n^2$ of the quartic curve. -/
@[expose] def firstMethodQuarticC {R : Type*} [Ring R] (m n : R) : R :=
  -2 * m ^ 2 * n ^ 2

/-- Unfolding lemma for `firstMethodQuarticC`. -/
theorem firstMethodQuarticC_def {R : Type*} [Ring R] (m n : R) :
    firstMethodQuarticC m n = -2 * m ^ 2 * n ^ 2 := rfl

/-- Linear $U$-coefficient $-4 m^3$ of the quartic curve. -/
@[expose] def firstMethodQuarticD {R : Type*} [Ring R] (m : R) : R :=
  -4 * m ^ 3

/-- Unfolding lemma for `firstMethodQuarticD`. -/
theorem firstMethodQuarticD_def {R : Type*} [Ring R] (m : R) :
    firstMethodQuarticD m = -4 * m ^ 3 := rfl

/-- Constant term $n^2$ of the quartic curve. -/
@[expose] def firstMethodQuarticE {R : Type*} [Ring R] (n : R) : R :=
  n ^ 2

/-- Substitution $a = (m^2 - n^2)/2$, $b = (m^2 + n^2)/2$, $U = 1/k$, $V = v/k^2$ transforms
$b x(k)^2 - a y(k)^2 = v^2$ into the quartic curve. -/
theorem firstMethod_quarticEquation_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m n k v : K} (hk : k ≠ 0) :
    WeierstrassCurve.QuarticEquation (firstMethodQuarticA m n) (firstMethodQuarticB m n)
        (firstMethodQuarticC m n) (firstMethodQuarticD m) (firstMethodQuarticE n)
        (1 / k) (v / k ^ 2) ↔
      firstMethodParamX m (firstMethodA m n) k ^ 2 * firstMethodB m n -
        firstMethodParamY m (firstMethodA m n) k ^ 2 * firstMethodA m n = v ^ 2 := by
  have hab : firstMethodA m n + firstMethodB m n = m ^ 2 := by
    rw [firstMethodA_def, firstMethodB_def]
    field_simp [h2]
    ring1
  rw [WeierstrassCurve.quarticEquation_iff, firstMethodParam_second_poly hab k]
  simp only [firstMethodQuarticA, firstMethodQuarticB, firstMethodQuarticC,
    firstMethodQuarticD, firstMethodQuarticE, firstMethodA_def]
  generalize hu_def : (m ^ 2 - n ^ 2) / 2 = u
  have hu : 2 * u = m ^ 2 - n ^ 2 := by rw [← hu_def]; exact mul_div_cancel₀ _ h2
  have h8 : (8 : K) ≠ 0 := by convert mul_ne_zero (mul_ne_zero h2 h2) h2 using 1; ring1
  have h8P : 8 * ((m ^ 2 - 2 * u) * k ^ 4 - 4 * k ^ 3 * m ^ 3 +
      (4 * u * m ^ 2 - 2 * m ^ 4) * k ^ 2 +
      (-32 * u * m ^ 3 + 32 * u ^ 2 * m + 12 * m ^ 5) * k +
      48 * u ^ 2 * m ^ 2 - 32 * u ^ 3 - 34 * u * m ^ 4 + 9 * m ^ 6) =
      (8 * m ^ 2 - 8 * (2 * u)) * k ^ 4 - 32 * k ^ 3 * m ^ 3 +
        (16 * (2 * u) * m ^ 2 - 16 * m ^ 4) * k ^ 2 +
        (-128 * (2 * u) * m ^ 3 + 64 * (2 * u) ^ 2 * m + 96 * m ^ 5) * k +
        96 * (2 * u) ^ 2 * m ^ 2 - 32 * (2 * u) ^ 3 - 136 * (2 * u) * m ^ 4 + 72 * m ^ 6 := by
    ring1
  rw [hu] at h8P
  constructor
  · intro h
    have h' := congrArg (fun t ↦ 8 * (t * k ^ 4)) h
    field_simp [hk] at h'
    apply mul_left_cancel₀ h8
    linear_combination (norm := ring1) h8P - 8 * h' - 8 * k ^ 4 * hu
  · intro h
    field_simp [hk]
    apply mul_left_cancel₀ h8
    linear_combination (norm := ring1) h8P - 8 * h - 8 * k ^ 4 * hu

/-- Every solution $(U, V)$ of the quartic curve with $U \neq 0$ produces a rational solution
of $(a^2 + b^2)(x^4 + y^4) = z^4 + w^4$ via $k = 1 / U$ and $w = V k^2$. -/
theorem firstMethod_ratSol_of_quarticEquation {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m n U V : K} (hU : U ≠ 0)
    (hQ : WeierstrassCurve.QuarticEquation (firstMethodQuarticA m n) (firstMethodQuarticB m n)
      (firstMethodQuarticC m n) (firstMethodQuarticD m) (firstMethodQuarticE n) U V) :
    let k := 1 / U
    let a := firstMethodA m n
    let b := firstMethodB m n
    (a ^ 2 + b ^ 2) *
        (firstMethodParamX m a k ^ 4 + firstMethodParamY m a k ^ 4) =
      firstMethodParamU m a k ^ 4 + (V * k ^ 2) ^ 4 := by
  dsimp only
  set k : K := 1 / U
  set a : K := firstMethodA m n
  set b : K := firstMethodB m n
  have hk : k ≠ 0 := one_div_ne_zero hU
  have hU' : 1 / k = U := one_div_one_div U
  have hV' : (V * k ^ 2) / k ^ 2 = V := mul_div_cancel_right₀ V (pow_ne_zero 2 hk)
  have hQ' : WeierstrassCurve.QuarticEquation (firstMethodQuarticA m n) (firstMethodQuarticB m n)
      (firstMethodQuarticC m n) (firstMethodQuarticD m) (firstMethodQuarticE n)
      (1 / k) ((V * k ^ 2) / k ^ 2) := by
    rwa [hU', hV']
  have hsecond : firstMethodParamX m a k ^ 2 * b - firstMethodParamY m a k ^ 2 * a =
      (V * k ^ 2) ^ 2 :=
    (firstMethod_quarticEquation_iff h2 hk).mp hQ'
  have hab : a + b = m ^ 2 := by
    simp only [a, b, firstMethodA_def, firstMethodB_def]
    field_simp [h2]
    ring1
  have hfirst : firstMethodParamX m a k ^ 2 * a + firstMethodParamY m a k ^ 2 * b =
      firstMethodParamU m a k ^ 2 :=
    firstMethodParam_first_eq hab k
  calc
    (a ^ 2 + b ^ 2) * (firstMethodParamX m a k ^ 4 + firstMethodParamY m a k ^ 4)
      = ((firstMethodParamX m a k ^ 2) ^ 2 + (firstMethodParamY m a k ^ 2) ^ 2) *
          (a ^ 2 + b ^ 2) := by ring1
    _ = (firstMethodParamX m a k ^ 2 * a + firstMethodParamY m a k ^ 2 * b) ^ 2 +
          (firstMethodParamX m a k ^ 2 * b - firstMethodParamY m a k ^ 2 * a) ^ 2 :=
        brahmagupta_identity (firstMethodParamX m a k ^ 2) (firstMethodParamY m a k ^ 2) a b
    _ = (firstMethodParamU m a k ^ 2) ^ 2 + ((V * k ^ 2) ^ 2) ^ 2 := by rw [hfirst, hsecond]
    _ = firstMethodParamU m a k ^ 4 + (V * k ^ 2) ^ 4 := by ring1

/-! ### Elliptic curve $E$, birational equivalence, and integral scaling model -/

/-- The Weierstrass curve $E$ associated to the first-method quartic. -/
@[expose] def firstMethodCurve {K : Type*} [Field K] (m n : K) : WeierstrassCurve K where
  a₁ := -4 * m ^ 3 / n
  a₂ := -2 * m ^ 2 * (n ^ 4 + 2 * m ^ 4) / n ^ 2
  a₃ := 8 * n * m ^ 5 + 16 * m * n ^ 5
  a₄ := -20 * m ^ 4 * n ^ 4 - 16 * n ^ 8
  a₆ := 104 * m ^ 6 * n ^ 6 + 32 * m ^ 2 * n ^ 10 + 80 * m ^ 10 * n ^ 2

/-- Unfolding lemma for `firstMethodCurve`. -/
theorem firstMethodCurve_def {K : Type*} [Field K] (m n : K) :
    firstMethodCurve m n =
      ⟨-4 * m ^ 3 / n,
       -2 * m ^ 2 * (n ^ 4 + 2 * m ^ 4) / n ^ 2,
       8 * n * m ^ 5 + 16 * m * n ^ 5,
       -20 * m ^ 4 * n ^ 4 - 16 * n ^ 8,
       104 * m ^ 6 * n ^ 6 + 32 * m ^ 2 * n ^ 10 + 80 * m ^ 10 * n ^ 2⟩ :=
  rfl

/-- For $2 \neq 0$ and $n \neq 0$, `firstMethodCurve m n` is literally Washington's cubic model
`WeierstrassCurve.quarticWeierstrass` for the quartic with basepoint $(0, n)$. -/
theorem firstMethodCurve_eq_quarticWeierstrass {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m n : K} (hn : n ≠ 0) :
    firstMethodCurve m n =
      WeierstrassCurve.quarticWeierstrass (firstMethodQuarticA m n) (firstMethodQuarticB m n)
        (firstMethodQuarticC m n) (firstMethodQuarticD m) n := by
  have h4 : (4 : K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; ring1
  ext <;> simp only [firstMethodCurve, WeierstrassCurve.quarticWeierstrass_def,
    firstMethodQuarticA, firstMethodQuarticB, firstMethodQuarticC, firstMethodQuarticD] <;>
    field_simp [h2, h4, hn] <;> ring1

/-- The cleared-denominator integral Weierstrass curve $W_0$ over a commutative ring $R$, related
to `firstMethodCurve m n` by scaling $(X, Y) \mapsto (n^2 X, n^3 Y)$. -/
@[expose] def firstMethodIntCurve {R : Type*} [CommRing R] (m n : R) : WeierstrassCurve R where
  a₁ := -4 * m ^ 3
  a₂ := -2 * m ^ 2 * (n ^ 4 + 2 * m ^ 4)
  a₃ := (8 * n * m ^ 5 + 16 * m * n ^ 5) * n ^ 3
  a₄ := (-20 * m ^ 4 * n ^ 4 - 16 * n ^ 8) * n ^ 4
  a₆ := (104 * m ^ 6 * n ^ 6 + 32 * m ^ 2 * n ^ 10 + 80 * m ^ 10 * n ^ 2) * n ^ 6

/-- Unfolding lemma for `firstMethodIntCurve`. -/
theorem firstMethodIntCurve_def {R : Type*} [CommRing R] (m n : R) :
    firstMethodIntCurve m n =
      ⟨-4 * m ^ 3,
       -2 * m ^ 2 * (n ^ 4 + 2 * m ^ 4),
       (8 * n * m ^ 5 + 16 * m * n ^ 5) * n ^ 3,
       (-20 * m ^ 4 * n ^ 4 - 16 * n ^ 8) * n ^ 4,
       (104 * m ^ 6 * n ^ 6 + 32 * m ^ 2 * n ^ 10 + 80 * m ^ 10 * n ^ 2) * n ^ 6⟩ :=
  rfl

/-- The discriminant of `firstMethodIntCurve m n` equals
$262144 n^{12} (m^4 - n^4)^4 (m^4 + n^4)^2$. -/
theorem firstMethodIntCurve_Δ {R : Type*} [CommRing R] (m n : R) :
    (firstMethodIntCurve m n).Δ =
      262144 * n ^ 12 * (m ^ 4 - n ^ 4) ^ 4 * (m ^ 4 + n ^ 4) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, firstMethodIntCurve]
  ring1

/-- Scaling `(firstMethodIntCurve m n).baseChange K` by `VariableChange.mk (Units.mk0 n hn) 0 0 0`
yields `firstMethodCurve m n`. -/
theorem variableChange_firstMethodIntCurve {K : Type*} [Field K] {m n : K} (hn : n ≠ 0) :
    VariableChange.mk (Units.mk0 n hn) 0 0 0 • ((firstMethodIntCurve m n).baseChange K) =
      firstMethodCurve m n := by
  ext <;> simp only [WeierstrassCurve.variableChange_def, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, firstMethodIntCurve, firstMethodCurve, Units.val_mk0,
    Units.val_inv_eq_inv_val, algebraMap_self_apply] <;>
    field_simp [hn] <;> ring1

/-- For $n \neq 0$, the discriminant of `firstMethodCurve m n` is
$262144 (m^4 - n^4)^4 (m^4 + n^4)^2$. -/
theorem firstMethodCurve_Δ {K : Type*} [Field K] {m n : K} (hn : n ≠ 0) :
    (firstMethodCurve m n).Δ = 262144 * (m ^ 4 - n ^ 4) ^ 4 * (m ^ 4 + n ^ 4) ^ 2 := by
  rw [← variableChange_firstMethodIntCurve hn, WeierstrassCurve.variableChange_Δ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, firstMethodIntCurve_Δ]
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, algebraMap_self_apply]
  field_simp [hn]

/-- Over $\mathbb{Q}$, `firstMethodCurve m n` is an elliptic curve whenever $n \neq 0$ and
$|m| \neq |n|$. -/
theorem isElliptic_firstMethodCurve_rat {m n : ℤ} (hn : n ≠ 0) (hmn : m.natAbs ≠ n.natAbs) :
    (firstMethodCurve (m : ℚ) (n : ℚ)).IsElliptic := by
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, firstMethodCurve_Δ hnq]
  have h1 : (262144 : ℚ) ≠ 0 := by norm_num
  have h2 : ((m : ℚ) ^ 4 - (n : ℚ) ^ 4) ^ 4 ≠ 0 := by
    refine pow_ne_zero 4 ?_
    intro hsub
    have heq4 : m ^ 4 = n ^ 4 := by exact_mod_cast sub_eq_zero.mp hsub
    have habs4 : m.natAbs ^ 4 = n.natAbs ^ 4 := by
      simpa [Int.natAbs_pow] using congrArg Int.natAbs heq4
    exact hmn (Nat.pow_left_injective (by decide : 4 ≠ 0) habs4)
  have h3 : ((m : ℚ) ^ 4 + (n : ℚ) ^ 4) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 ?_
    have hm4 : 0 ≤ (m : ℚ) ^ 4 := by positivity
    have hnsq : 0 < (n : ℚ) ^ 2 := sq_pos_of_ne_zero hnq
    have hn4 : 0 < (n : ℚ) ^ 4 := by positivity
    linarith
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- Explicit coordinate formula for $U(X, Y)$ from $E$ to the quartic. -/
@[expose] def firstMethodForwardU {K : Type*} [Field K] (m n X Y : K) : K :=
  (2 * n ^ 2 * X - 4 * m ^ 2 * n ^ 4 - 8 * m ^ 6) / (Y * n)

/-- Explicit coordinate formula for $V(X, Y)$ from $E$ to the quartic. -/
@[expose] def firstMethodForwardV {K : Type*} [Field K] (m n X Y : K) : K :=
  (n ^ 4 * X ^ 3 - 6 * n ^ 6 * X ^ 2 * m ^ 2 - 12 * X ^ 2 * m ^ 6 * n ^ 2 +
    28 * n ^ 8 * m ^ 4 * X + 32 * n ^ 4 * m ^ 8 * X + 32 * m ^ 12 * X -
    16 * m ^ 9 * Y * n + 16 * n ^ 9 * m * Y + 16 * n ^ 12 * X -
    104 * n ^ 10 * m ^ 6 - 32 * n ^ 14 * m ^ 2 - 80 * n ^ 6 * m ^ 10) / (Y ^ 2 * n ^ 3)

/-- Explicit coordinate formula for $X(U, V)$ from the quartic to $E$. -/
@[expose] def firstMethodInverseX {K : Type*} [Field K] (m n U V : K) : K :=
  (2 * n * V + 2 * n ^ 2 - 4 * m ^ 3 * U) / U ^ 2

/-- Explicit coordinate formula for $Y(U, V)$ from the quartic to $E$. -/
@[expose] def firstMethodInverseY {K : Type*} [Field K] (m n U V : K) : K :=
  (4 * n ^ 3 * V + 4 * n ^ 4 - 8 * n ^ 2 * m ^ 3 * U -
    4 * n ^ 4 * m ^ 2 * U ^ 2 - 8 * m ^ 6 * U ^ 2) / (U ^ 3 * n)

/-- On any field with $2 \neq 0$ and $n \neq 0$, the explicit birational maps agree with
Washington's birational transformations on the regular locus $Y \neq 0$. -/
theorem firstMethod_birational_maps_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m n : K} (hn : n ≠ 0) (U V X Y : K) (hY : Y ≠ 0)
    (hE : (firstMethodCurve m n).toAffine.Equation X Y) :
    firstMethodInverseX m n U V =
        WeierstrassCurve.quarticToWeierstrassX (firstMethodQuarticD m) n U V ∧
      firstMethodInverseY m n U V =
        WeierstrassCurve.quarticToWeierstrassY (firstMethodQuarticC m n)
          (firstMethodQuarticD m) n U V ∧
      firstMethodForwardU m n X Y =
        WeierstrassCurve.weierstrassToQuarticU (firstMethodQuarticC m n)
          (firstMethodQuarticD m) n X Y ∧
      firstMethodForwardV m n X Y =
        WeierstrassCurve.weierstrassToQuarticV (firstMethodQuarticD m) n X
          (WeierstrassCurve.weierstrassToQuarticU (firstMethodQuarticC m n)
            (firstMethodQuarticD m) n X Y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [firstMethodInverseX, WeierstrassCurve.quarticToWeierstrassX_def,
      firstMethodQuarticD]
    ring1
  · simp only [firstMethodInverseY, WeierstrassCurve.quarticToWeierstrassY_def,
      firstMethodQuarticC, firstMethodQuarticD]
    field_simp [h2, hn]
    ring1
  · simp only [firstMethodForwardU, WeierstrassCurve.weierstrassToQuarticU_def,
      firstMethodQuarticC, firstMethodQuarticD]
    field_simp [h2, hn]
    ring1
  · rw [WeierstrassCurve.Affine.equation_iff] at hE
    simp only [firstMethodCurve] at hE
    field_simp [h2, hn] at hE
    simp only [firstMethodForwardV, WeierstrassCurve.weierstrassToQuarticV_def,
      WeierstrassCurve.weierstrassToQuarticU_def, firstMethodQuarticC, firstMethodQuarticD]
    field_simp [h2, hn, hY]
    linear_combination (norm := ring1) 8 * n ^ 2 * hE

/-- The $X$-coordinate $2 m^2 (n^4 + 2 m^4) / n^2$ of the distinguished point $P$ on $E$. -/
@[expose] def firstMethodPX {K : Type*} [Field K] (m n : K) : K :=
  2 * m ^ 2 * (n ^ 4 + 2 * m ^ 4) / n ^ 2

/-- Unfolding lemma for `firstMethodPX`. -/
theorem firstMethodPX_def {K : Type*} [Field K] (m n : K) :
    firstMethodPX m n = 2 * m ^ 2 * (n ^ 4 + 2 * m ^ 4) / n ^ 2 := rfl

/-- The $Y$-coordinate $-16 m (-m^8 + n^8) / n^3$ of the distinguished point $P$ on $E$. -/
@[expose] def firstMethodPY {K : Type*} [Field K] (m n : K) : K :=
  -16 * m * (-m ^ 8 + n ^ 8) / n ^ 3

/-- Unfolding lemma for `firstMethodPY`. -/
theorem firstMethodPY_def {K : Type*} [Field K] (m n : K) :
    firstMethodPY m n = -16 * m * (-m ^ 8 + n ^ 8) / n ^ 3 := rfl

/-- The point $P$ lies on `firstMethodCurve m n` whenever $n \neq 0$. -/
theorem equation_firstMethodCurve_P {K : Type*} [Field K] {m n : K} (hn : n ≠ 0) :
    (firstMethodCurve m n).toAffine.Equation (firstMethodPX m n) (firstMethodPY m n) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [firstMethodCurve, firstMethodPX, firstMethodPY]
  field_simp
  ring1

/-- Nonsingularity of $P$ on `firstMethodCurve (m : ℚ) (n : ℚ)` for $n \neq 0$ and
$|m| \neq |n|$. -/
theorem nonsingular_firstMethodCurve_P_rat {m n : ℤ} (hn : n ≠ 0) (hmn : m.natAbs ≠ n.natAbs) :
    (firstMethodCurve (m : ℚ) (n : ℚ)).toAffine.Nonsingular
      (firstMethodPX (m : ℚ) (n : ℚ)) (firstMethodPY (m : ℚ) (n : ℚ)) := by
  have : (firstMethodCurve (m : ℚ) (n : ℚ)).IsElliptic := isElliptic_firstMethodCurve_rat hn hmn
  have hΔ : (firstMethodCurve (m : ℚ) (n : ℚ)).Δ ≠ 0 :=
    isUnit_iff_ne_zero.mp (firstMethodCurve (m : ℚ) (n : ℚ)).isUnit_Δ
  exact ((firstMethodCurve (m : ℚ) (n : ℚ)).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    (equation_firstMethodCurve_P (Int.cast_ne_zero.mpr hn))

/-- The rational point $P$ on `firstMethodCurve (m : ℚ) (n : ℚ)`. -/
def firstMethodPoint {m n : ℤ} (hn : n ≠ 0) (hmn : m.natAbs ≠ n.natAbs) :
    (firstMethodCurve (m : ℚ) (n : ℚ)).toAffine.Point :=
  Affine.Point.some (firstMethodPX (m : ℚ) (n : ℚ)) (firstMethodPY (m : ℚ) (n : ℚ))
    (nonsingular_firstMethodCurve_P_rat hn hmn)

/-- Unfolding lemma for `firstMethodPoint`. -/
theorem firstMethodPoint_def {m n : ℤ} (hn : n ≠ 0) (hmn : m.natAbs ≠ n.natAbs) :
    firstMethodPoint hn hmn =
      Affine.Point.some (firstMethodPX (m : ℚ) (n : ℚ)) (firstMethodPY (m : ℚ) (n : ℚ))
        (nonsingular_firstMethodCurve_P_rat hn hmn) := by
  unfold firstMethodPoint
  rfl

end Papers.arxiv_2208_10088
