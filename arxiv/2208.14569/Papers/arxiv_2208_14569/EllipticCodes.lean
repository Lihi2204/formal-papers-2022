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
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

/-!
# Nonlinear Codes via Elliptic Curves and Alphabet Extension (`arXiv:2208.14569`)

Formalization of the Section 4 setup, Proposition 4.1 (`\label{prop:4.1}`), and Subsection 4.1
(`Alphabet extension`, `\label{prop:4.2}`, compiled lines 532--566) of Shu Liu, Liming Ma, Ting-Yi
Wu, and Chaoping Xing, *A new construction of nonlinear codes via algebraic function fields*
(`arXiv:2208.14569v1`). Subsection 4.2 (`Alphabet restriction`) and Subsection 4.3 (`Numerical
examples`) are formalized in `EllipticRestriction.lean` and `EllipticExamples.lean`.

This module develops the genus-one and Weierstrass elliptic code theory inside
`namespace Papers.arxiv_2208_14569` under standard Lean axioms:

1. **Elliptic $L$-polynomial, effective divisor counts, and general construction**:
   specializations of $L(t) = 1 + (N(E) - q - 1) t + q t^2$, the expansion
   $A_i = \sum_{j = 0}^{\min(i, 2)} a_j (q^{i + 1 - j} - 1) / (q - 1)$, the identity $A_1 = N(E)$,
   and the general nonlinear code construction at $g = 1$ for both abstract genus-one function
   fields and concrete elliptic curves `W : WeierstrassCurve k` (`[W.IsElliptic]`).
2. **Exact-distance nonlinear codes via elliptic curves (`\label{prop:4.1}`)**:
   `exists_code_elliptic_exact_dist` and `exists_code_weierstrass_exact_dist`.
3. **Comparison with alphabet extension of elliptic Goppa codes (`\label{prop:4.2}`)**:
   `exists_code_elliptic_gt_pow`, `exists_code_weierstrass_gt_pow`,
   `not_isMDS_elliptic_goppaEvalCode_of_card_add_three_le` (via Munuera's bound, Lemma 2.6
   `\label{lem:2.5}`), and `exists_code_elliptic_gt_goppa_alphabetExtension`.

## Source correspondence

* Section 4 setup (lines 535--540): `effectiveDivisorCount_one_eq_closedPointCount`,
  `effectiveDivisorCount_eq_sum_zetaPolynomial_of_genus_eq_one`, `exists_code_elliptic_of_le`,
  `closedPointCount_functionField_eq_pointCount`,
  `effectiveDivisorCount_one_functionField_eq_pointCount`, `zetaPolynomial_functionField_eq`,
  `coeff_zetaPolynomial_functionField`, `effectiveDivisorCount_functionField_eq_sum`,
  `exists_code_weierstrass_of_le`.
* `\label{prop:4.1}` (lines 542--547): `exists_code_elliptic_exact_dist`,
  `exists_code_weierstrass_exact_dist`.
* Subsection 4.1 & `\label{prop:4.2}` (lines 551--565):
  `not_isMDS_elliptic_goppaEvalCode_of_card_add_three_le`,
  `exists_code_elliptic_gt_goppa_alphabetExtension`, `exists_code_elliptic_gt_pow`,
  `exists_code_weierstrass_gt_pow`.
-/

public section

namespace Papers.arxiv_2208_14569

open scoped BigOperators
open Polynomial TauCeti Coding FunctionField
open TauCeti.AlgebraicGeometry

/-! ### 1. Elliptic $L$-polynomial, effective divisor counts, and general construction -/

section EllipticSetup

/-- For any algebraic function field $F / k$, the number $A_1(F / k)$ of effective divisors of
degree $1$ equals the number $N_1(F / k)$ (`closedPointCount k F 1`) of rational places. -/
theorem effectiveDivisorCount_one_eq_closedPointCount
    {k F : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F) :
    Divisor.effectiveDivisorCount k F 1 = closedPointCount k F 1 := by
  rw [effectiveDivisorCount_one_eq_rationalPlaceCount hF, rationalPlaceCount_def,
    closedPointCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)

/-- For a genus-one function field $F / k$ over an exact finite constant field $k$ of cardinality
$q$, the effective divisor count $A_i(F / k)$ expands over $j \in \{0, \dots, \min(i, 2)\}$ as
$A_i = \sum_{j = 0}^{\min(i, 2)} L_{F/k, j} (q^{i + 1 - j} - 1) / (q - 1)$. -/
theorem effectiveDivisorCount_eq_sum_zetaPolynomial_of_genus_eq_one
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) (i : ℕ) :
    (Divisor.effectiveDivisorCount k F i : ℝ) =
      ∑ j ∈ Finset.range (min i 2 + 1),
        ((zetaPolynomial k F).coeff j : ℝ) *
          (((Nat.card k : ℝ) ^ (i + 1 - j) - 1) / ((Nat.card k : ℝ) - 1)) := by
  have hsum := effectiveDivisorCount_eq_sum_zetaPolynomial hF hex i
  rw [hg, mul_one, Finset.sum_div] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Specialization of the general shell-union nonlinear code construction to a genus-one function
field $F / k$ ($g = 1$): for $n \le N_1(F / k)$, $m \ge 1$, and $s \ge 0$ with $m + 2s < n$, there
exists a $(q + 1)$-ary nonlinear code $C \subseteq (\mathrm{Option}\; k)^n$ of size
$|C| \ge 1 + \sum_{i = 0}^s (q - 1)^i q^m A_i$ and minimum distance $d(C) \ge n - m - 2s$. -/
theorem exists_code_elliptic_of_le
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n m s : ℕ} (hn : n ≤ closedPointCount k F 1) (hm : 1 ≤ m) (hdist : m + 2 * s < n) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      1 + ∑ i ∈ Finset.range (s + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ m * Divisor.effectiveDivisorCount k F i ≤ C.card ∧
      (1 : ℝ) + ∑ i ∈ Finset.range (s + 1),
          ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ m *
            (Divisor.effectiveDivisorCount k F i : ℝ) ≤ (C.card : ℝ) ∧
      n - m - 2 * s ≤ (C : Set (Fin n → Option k)).hammingMinDist := by
  have hmZ : 2 * (genus k F : ℤ) - 1 ≤ (m : ℤ) := by rw [hg]; omega
  have hms : (0 : ℤ) ≤ (m : ℤ) + (s : ℤ) := by omega
  have hpos : 0 < (n : ℤ) - (m : ℤ) - 2 * (s : ℤ) := by omega
  obtain ⟨C, hC2, hCnat, hCreal, hCdist⟩ := exists_code_construction hF hex hn hmZ hms hpos
  have hm0 : (m : ℤ) = (m : ℤ) - (genus k F : ℤ) + 1 := by rw [hg]; ring
  refine ⟨C, hC2, hCnat hm0, ?_, by omega⟩
  have hexp : (m : ℤ) - (genus k F : ℤ) + 1 = (m : ℤ) := by rw [hg]; ring
  rw [hexp, zpow_natCast] at hCreal
  exact hCreal

/-- For an elliptic Weierstrass curve $W / k$ over a finite field $k$, the number of rational
places of its function field $k(W)$ equals the projective point count `W.pointCount`. -/
theorem closedPointCount_functionField_eq_pointCount
    {k : Type*} [Field k] [Finite k] (W : WeierstrassCurve k) [W.IsElliptic] :
    closedPointCount k W.toAffine.FunctionField 1 = W.pointCount := by
  have hEll : W.toAffine.IsElliptic := inferInstance
  have hfin : Finite {p : k × k // W.toAffine.Equation p.1 p.2} := Subtype.finite
  rw [closedPointCount_def, ← Nat.card_congr W.toAffine.pointEquivDegreeOnePlace,
    ← W.pointCount_eq_card_point]

/-- For an elliptic Weierstrass curve $W / k$ over a finite field $k$, the degree-one effective
divisor count $A_1(k(W) / k)$ equals `W.pointCount`. -/
theorem effectiveDivisorCount_one_functionField_eq_pointCount
    {k : Type*} [Field k] [Finite k] (W : WeierstrassCurve k) [W.IsElliptic] :
    Divisor.effectiveDivisorCount k W.toAffine.FunctionField 1 = W.pointCount := by
  have hEll : W.toAffine.IsElliptic := inferInstance
  rw [effectiveDivisorCount_one_eq_closedPointCount W.toAffine.isFunctionField,
    closedPointCount_functionField_eq_pointCount W]

/-- Closed-form $L$-polynomial $L(T) = 1 + (N(W) - q - 1) T + q T^2$ for the function field of an
elliptic Weierstrass curve $W / k$ over a finite field $k$. -/
theorem zetaPolynomial_functionField_eq
    {k : Type*} [Field k] [Finite k] (W : WeierstrassCurve k) [W.IsElliptic] :
    zetaPolynomial k W.toAffine.FunctionField =
      1 + C ((W.pointCount : ℤ) - (Nat.card k : ℤ) - 1) * X +
        C (Nat.card k : ℤ) * X ^ 2 := by
  have hEll : W.toAffine.IsElliptic := inferInstance
  rw [zetaPolynomial_eq_of_genus_eq_one W.toAffine.isFunctionField
      W.toAffine.isIntegrallyClosedIn_functionField W.toAffine.genus_functionField,
    closedPointCount_functionField_eq_pointCount W]

/-- Explicit $L$-polynomial coefficients $a_0 = 1$, $a_1 = N(W) - q - 1$, $a_2 = q$, and $a_j = 0$
($j \ge 3$) for an elliptic Weierstrass curve $W / k$ over a finite field $k$. -/
theorem coeff_zetaPolynomial_functionField
    {k : Type*} [Field k] [Finite k] (W : WeierstrassCurve k) [W.IsElliptic] :
    (zetaPolynomial k W.toAffine.FunctionField).coeff 0 = 1 ∧
      (zetaPolynomial k W.toAffine.FunctionField).coeff 1 =
        (W.pointCount : ℤ) - (Nat.card k : ℤ) - 1 ∧
      (zetaPolynomial k W.toAffine.FunctionField).coeff 2 = (Nat.card k : ℤ) ∧
      ∀ j, 3 ≤ j → (zetaPolynomial k W.toAffine.FunctionField).coeff j = 0 := by
  have hEll : W.toAffine.IsElliptic := inferInstance
  have hc := coeff_zetaPolynomial_genus_eq_one W.toAffine.isFunctionField
    W.toAffine.isIntegrallyClosedIn_functionField W.toAffine.genus_functionField
  rwa [closedPointCount_functionField_eq_pointCount W] at hc

/-- Real $L$-polynomial expansion of $A_i(k(W) / k)$ for an elliptic Weierstrass curve $W / k$ over
a finite field $k$. -/
theorem effectiveDivisorCount_functionField_eq_sum
    {k : Type*} [Field k] [Finite k] (W : WeierstrassCurve k) [W.IsElliptic] (i : ℕ) :
    (Divisor.effectiveDivisorCount k W.toAffine.FunctionField i : ℝ) =
      ∑ j ∈ Finset.range (min i 2 + 1),
        ((zetaPolynomial k W.toAffine.FunctionField).coeff j : ℝ) *
          (((Nat.card k : ℝ) ^ (i + 1 - j) - 1) / ((Nat.card k : ℝ) - 1)) := by
  have hEll : W.toAffine.IsElliptic := inferInstance
  exact effectiveDivisorCount_eq_sum_zetaPolynomial_of_genus_eq_one W.toAffine.isFunctionField
    W.toAffine.isIntegrallyClosedIn_functionField W.toAffine.genus_functionField i

/-- Concrete elliptic Weierstrass specialization of `exists_code_elliptic_of_le`: for $n \le N(W)$,
$m \ge 1$, and $m + 2s < n$ (including $n = N(W)$), there exists a $(q + 1)$-ary nonlinear code
$C \subseteq (\mathrm{Option}\; k)^n$ with $|C| \ge 1 + \sum_{i = 0}^s (q - 1)^i q^m A_i$ and
$d(C) \ge n - m - 2s$. -/
theorem exists_code_weierstrass_of_le
    {k : Type*} [Field k] [Finite k] [DecidableEq k]
    (W : WeierstrassCurve k) [W.IsElliptic]
    {n m s : ℕ} (hn : n ≤ W.pointCount) (hm : 1 ≤ m) (hdist : m + 2 * s < n) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      1 + ∑ i ∈ Finset.range (s + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ m *
            Divisor.effectiveDivisorCount k W.toAffine.FunctionField i ≤ C.card ∧
      (1 : ℝ) + ∑ i ∈ Finset.range (s + 1),
          ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ m *
            (Divisor.effectiveDivisorCount k W.toAffine.FunctionField i : ℝ) ≤ (C.card : ℝ) ∧
      n - m - 2 * s ≤ (C : Set (Fin n → Option k)).hammingMinDist := by
  have hEll : W.toAffine.IsElliptic := inferInstance
  rw [← closedPointCount_functionField_eq_pointCount W] at hn
  exact exists_code_elliptic_of_le W.toAffine.isFunctionField
    W.toAffine.isIntegrallyClosedIn_functionField W.toAffine.genus_functionField hn hm hdist

end EllipticSetup

/-! ### 2. Proposition 4.1 (`\label{prop:4.1}`): exact-distance nonlinear codes -/

section ExactDistElliptic

/-- **Proposition 4.1 (`\label{prop:4.1}`, genus-one function field form)**: for a genus-one
function field $F / k$ over an exact finite constant field $k$ of order $q$, if
$q + 3 \le n \le N_1(F / k)$ and $2 \le d \le n - 1$, there exists a $(q + 1)$-ary nonlinear code
$C_E \subseteq (\mathrm{Option}\; k)^n$ of exact minimum distance $d$ satisfying
$|C_E| \ge 1 + \sum_{i = 0}^{\lfloor(n - d - m) / 2\rfloor} (q - 1)^i q^m A_i$ for every integer
$1 \le m \le n - d$ (in both `ℕ` and `ℝ` forms). -/
theorem exists_code_elliptic_exact_dist
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n d : ℕ} (hn_low : Nat.card k + 3 ≤ n) (hn_high : n ≤ closedPointCount k F 1)
    (hd_low : 2 ≤ d) (hd_high : d ≤ n - 1) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ n - d →
        1 + ∑ i ∈ Finset.range ((n - d - m) / 2 + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ m * Divisor.effectiveDivisorCount k F i ≤ C.card) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ n - d →
        (1 : ℝ) + ∑ i ∈ Finset.range ((n - d - m) / 2 + 1),
          ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ m *
            (Divisor.effectiveDivisorCount k F i : ℝ) ≤ (C.card : ℝ)) := by
  have hm_low : 2 * (genus k F : ℤ) - 1 ≤ (1 : ℤ) := by rw [hg]; norm_num
  have hd_le : (d : ℤ) ≤ (n : ℤ) - 1 := by omega
  obtain ⟨C, hC2, hCd, hCnat, _, _, _⟩ :=
    exists_code_construction_exact_dist hF hex hn_high le_rfl hm_low hd_low hd_le
  have hnat : ∀ m : ℕ, 1 ≤ m → m ≤ n - d →
      1 + ∑ i ∈ Finset.range ((n - d - m) / 2 + 1),
        (Nat.card k - 1) ^ i * Nat.card k ^ m * Divisor.effectiveDivisorCount k F i ≤ C.card := by
    intro m hm1 hm_le
    have hm_mem : (m : ℤ) ∈ Finset.Icc (2 * (genus k F : ℤ) - 1) ((n : ℤ) - d) := by
      rw [Finset.mem_Icc, hg]
      omega
    have hm0 : (m : ℤ) = (m : ℤ) - (genus k F : ℤ) + 1 := by rw [hg]; ring
    have hs0 : ((2 * ((n - d - m) / 2) : ℕ) : ℤ) ≤ (n : ℤ) - d - (m : ℤ) := by omega
    exact hCnat (m : ℤ) hm_mem hm0 hs0
  refine ⟨C, hC2, hCd, hnat, ?_⟩
  intro m hm1 hm_le
  have hq1 : 1 ≤ Nat.card k := Nat.one_le_iff_ne_zero.mpr Finite.card_pos.ne'
  have hcast :
      ((1 + ∑ i ∈ Finset.range ((n - d - m) / 2 + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ m * Divisor.effectiveDivisorCount k F i : ℕ) : ℝ) ≤
        (C.card : ℝ) := by
    exact_mod_cast hnat m hm1 hm_le
  push_cast [Nat.cast_sub hq1] at hcast
  exact hcast

/-- **Proposition 4.1 (`\label{prop:4.1}`, Weierstrass curve form)**: specialization of
`exists_code_elliptic_exact_dist` to `W : WeierstrassCurve k` (`[W.IsElliptic]`). -/
theorem exists_code_weierstrass_exact_dist
    {k : Type*} [Field k] [Finite k] [DecidableEq k]
    (W : WeierstrassCurve k) [W.IsElliptic]
    {n d : ℕ} (hn_low : Nat.card k + 3 ≤ n) (hn_high : n ≤ W.pointCount)
    (hd_low : 2 ≤ d) (hd_high : d ≤ n - 1) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ n - d →
        1 + ∑ i ∈ Finset.range ((n - d - m) / 2 + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ m *
            Divisor.effectiveDivisorCount k W.toAffine.FunctionField i ≤ C.card) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ n - d →
        (1 : ℝ) + ∑ i ∈ Finset.range ((n - d - m) / 2 + 1),
          ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ m *
            (Divisor.effectiveDivisorCount k W.toAffine.FunctionField i : ℝ) ≤ (C.card : ℝ)) := by
  have hEll : W.toAffine.IsElliptic := inferInstance
  rw [← closedPointCount_functionField_eq_pointCount W] at hn_high
  exact exists_code_elliptic_exact_dist W.toAffine.isFunctionField
    W.toAffine.isIntegrallyClosedIn_functionField W.toAffine.genus_functionField
    hn_low hn_high hd_low hd_high

end ExactDistElliptic

/-! ### 3. Subsection 4.1 (`\label{prop:4.2}`): comparison with alphabet extension -/

section AlphabetExtensionComparison

/-- **Proposition 4.2 (`\label{prop:4.2}`, genus-one function field form)**: for a genus-one
function field $F / k$ over an exact finite constant field $k$ of order $q$, if
$q + 3 \le n \le N_1(F / k)$ and $2 \le d \le n - 1$, there exists a $(q + 1)$-ary nonlinear code
$C_E \subseteq (\mathrm{Option}\; k)^n$ with exact minimum distance $d$ and cardinality
$|C_E| > q^{n - d}$. -/
theorem exists_code_elliptic_gt_pow
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n d : ℕ} (hn_low : Nat.card k + 3 ≤ n) (hn_high : n ≤ closedPointCount k F 1)
    (hd_low : 2 ≤ d) (hd_high : d ≤ n - 1) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      Nat.card k ^ (n - d) < C.card := by
  obtain ⟨C, hC2, hCd, hCnat, _⟩ :=
    exists_code_elliptic_exact_dist hF hex hg hn_low hn_high hd_low hd_high
  refine ⟨C, hC2, hCd, ?_⟩
  have h1 : 1 ≤ n - d := by omega
  have hbd := hCnat (n - d) h1 le_rfl
  rw [Nat.sub_self, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    one_mul, Divisor.effectiveDivisorCount_zero hF, mul_one] at hbd
  omega

/-- **Proposition 4.2 (`\label{prop:4.2}`, Weierstrass curve form)**: specialization of
`exists_code_elliptic_gt_pow` to `W : WeierstrassCurve k` (`[W.IsElliptic]`). -/
theorem exists_code_weierstrass_gt_pow
    {k : Type*} [Field k] [Finite k] [DecidableEq k]
    (W : WeierstrassCurve k) [W.IsElliptic]
    {n d : ℕ} (hn_low : Nat.card k + 3 ≤ n) (hn_high : n ≤ W.pointCount)
    (hd_low : 2 ≤ d) (hd_high : d ≤ n - 1) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      Nat.card k ^ (n - d) < C.card := by
  have hEll : W.toAffine.IsElliptic := inferInstance
  rw [← closedPointCount_functionField_eq_pointCount W] at hn_high
  exact exists_code_elliptic_gt_pow W.toAffine.isFunctionField
    W.toAffine.isIntegrallyClosedIn_functionField W.toAffine.genus_functionField
    hn_low hn_high hd_low hd_high

/-- **Non-existence of $[n, n - d + 1, d]$ elliptic Goppa MDS codes for $n \ge q + 3$**: on a
genus-one function field $F / k$ over an exact finite constant field $k$ of order $q$, if
$q + 3 \le n$ and $3 \le d \le n - 1$, no functional Goppa code $C_L(P, G)$ of length $n$,
dimension $n - d + 1$, and $0 < \deg G < n$ is MDS (`n ≥ q + 3` rules out Munuera's unique
sporadic exception $(q, n) = (4, 6)$ since $q = 4$ forces $n \ge 7$). -/
theorem not_isMDS_elliptic_goppaEvalCode_of_card_add_three_le
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n d : ℕ} (hn_low : Nat.card k + 3 ≤ n)
    (hd_low : 3 ≤ d) (hd_high : d ≤ n - 1)
    {P : Fin n → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hGpos : 0 < Divisor.degree G) (hGlt : Divisor.degree G < n)
    (hGsupp : ∀ i, G.coeff (P i) = 0)
    (hdim : Module.finrank k (Divisor.goppaEvalCode hP hGsupp) = n - d + 1) :
    ¬ IsMDS (Divisor.goppaEvalCode hP hGsupp) := by
  intro hMDS
  have hq2 : 2 ≤ Nat.card k := Finite.one_lt_card
  have hk2 : 2 ≤ Module.finrank k (Divisor.goppaEvalCode hP hGsupp) := by omega
  have hkn : Module.finrank k (Divisor.goppaEvalCode hP hGsupp) ≤ n - 2 := by omega
  have hn_gt : Nat.card k + 1 < n := by omega
  obtain ⟨hq4, hn6, -, -⟩ :=
    PaperLib.FunctionField.goppaEvalCode_elliptic_isMDS_gt_card_add_one hF hex hg hPinj hP hGpos
      hGlt hGsupp hMDS hk2 hkn hn_gt
  omega

/-- **Direct comparison against alphabet extension of an $[n, n - d, d]$ elliptic Goppa code**:
for $q + 3 \le n \le N_1(F / k)$ and $2 \le d \le n - 1$ on a genus-one function field $F / k$,
there exist injective rational evaluation places $P : \mathrm{Fin}\; n \to \mathrm{Place}\; k\; F$,
an auxiliary divisor $G = (n - d)(R_1 - R_2)$ avoiding $P$ whose elliptic Goppa code
`Divisor.goppaEvalCode hP hGsupp` has dimension $n - d$ and minimum distance at least $d$, a
$(q + 1)$-ary alphabet-extended code $C_{\mathrm{ext}} \subseteq (\mathrm{Option}\; k)^n$ via
`exists_code_alphabetExtension` of size $q^{n - d}$ and minimum distance at least $d$, and an
elliptic shell code $C_E \subseteq (\mathrm{Option}\; k)^n$ of exact minimum distance $d$ with
$C_{\mathrm{ext}}.\mathrm{card} = q^{n - d} < C_E.\mathrm{card}$. -/
theorem exists_code_elliptic_gt_goppa_alphabetExtension
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n d : ℕ} (hn_low : Nat.card k + 3 ≤ n) (hn_high : n ≤ closedPointCount k F 1)
    (hd_low : 2 ≤ d) (hd_high : d ≤ n - 1) :
    ∃ (P : Fin n → Place k F) (_ : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
      (R₁ R₂ : Place k F),
      let G : Divisor k F := ((n - d : ℕ) : ℤ) • (WeilDivisor.ofPoint R₁ - WeilDivisor.ofPoint R₂)
      ∃ (hGsupp : ∀ i, G.coeff (P i) = 0)
        (C_ext C_E : Finset (Fin n → Option k)),
        Module.finrank k (Divisor.goppaEvalCode hP hGsupp) = n - d ∧
        d ≤ (Divisor.goppaEvalCode hP hGsupp : Set (Fin n → k)).hammingMinDist ∧
        C_ext.card = Nat.card k ^ (n - d) ∧
        (C_ext : Set (Fin n → Option k)).hammingMinDist =
          (Divisor.goppaEvalCode hP hGsupp : Set (Fin n → k)).hammingMinDist ∧
        2 ≤ C_E.card ∧
        (C_E : Set (Fin n → Option k)).hammingMinDist = d ∧
        C_ext.card < C_E.card := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨P, hPinj, hP⟩ := exists_rationalPlaces_embedding hF hn_high
  obtain ⟨R₁, R₂, _, _, hGdeg, hGcoeff⟩ :=
    exists_constructionDivisor hF hex (le_refl (4 * genus k F + 3)) ((n - d : ℕ) : ℤ)
  let G : Divisor k F := ((n - d : ℕ) : ℤ) • (WeilDivisor.ofPoint R₁ - WeilDivisor.ofPoint R₂)
  have hGsupp : ∀ i, G.coeff (P i) = 0 := fun i ↦ hGcoeff (P i) (hP i)
  have hlow : 2 * (genus k F : ℤ) - 2 < Divisor.degree G := by
    rw [hg, hGdeg]
    omega
  have hhigh : Divisor.degree G < Fintype.card (Fin n) := by
    rw [hGdeg, Fintype.card_fin]
    omega
  have hdimZ := Divisor.finrank_goppaEvalCode_of_nonspecial hF hex hPinj hP hGsupp hlow hhigh
  rw [hg, hGdeg] at hdimZ
  have hdim : Module.finrank k (Divisor.goppaEvalCode hP hGsupp) = n - d := by omega
  have hne_bot : Divisor.goppaEvalCode hP hGsupp ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim
    omega
  have hdist_goppa : d ≤ (Divisor.goppaEvalCode hP hGsupp : Set (Fin n → k)).hammingMinDist := by
    have hZ := Divisor.sub_degree_le_hammingMinDist_goppaEvalCode hF hPinj hP hGsupp hne_bot
    rw [Fintype.card_fin, hGdeg] at hZ
    omega
  let C_lin : Finset (Fin n → k) :=
    (Set.toFinite (Divisor.goppaEvalCode hP hGsupp : Set (Fin n → k))).toFinset
  have hClin_coe : (C_lin : Set (Fin n → k)) =
      (Divisor.goppaEvalCode hP hGsupp : Set (Fin n → k)) :=
    Set.Finite.coe_toFinset _
  have hClin_card : C_lin.card = Nat.card k ^ (n - d) := by
    rw [← Set.ncard_coe_finset, hClin_coe, ← Nat.card_coe_set_eq]
    change Nat.card ↥(Divisor.goppaEvalCode hP hGsupp) = Nat.card k ^ (n - d)
    rw [Module.natCard_eq_pow_finrank (K := k), hdim]
  have hcard_le : Fintype.card k ≤ Fintype.card (Option k) := by
    rw [Fintype.card_option]
    omega
  obtain ⟨C_ext, hCext_card, hCext_dist⟩ := exists_code_alphabetExtension hcard_le C_lin
  rw [hClin_card] at hCext_card
  rw [hClin_coe] at hCext_dist
  obtain ⟨C_E, hCE2, hCE_dist, hCE_gt⟩ :=
    exists_code_elliptic_gt_pow hF hex hg hn_low hn_high hd_low hd_high
  exact ⟨P, hPinj, hP, R₁, R₂, hGsupp, C_ext, C_E, hdim, hdist_goppa, hCext_card, hCext_dist,
    hCE2, hCE_dist, hCext_card ▸ hCE_gt⟩

end AlphabetExtensionComparison

end Papers.arxiv_2208_14569
