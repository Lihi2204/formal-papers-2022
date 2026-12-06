module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Bovdi, V. Shchedryk, "Adequacy of
   nonsingular matrices over commutative principal ideal domains", arXiv:2209.01408,
   https://arxiv.org/abs/2209.01408. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2209_01408.DivisorStructure
public import Papers.arxiv_2209_01408.MatrixAdequacy
public import Papers.arxiv_2209_01408.SmithNormalForm
public import Papers.arxiv_2209_01408.TransformationSets

import PaperLib.RingTheory.Bezout.Basic
import Papers.arxiv_2209_01408.Adequacy
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Comparison with Gatalevych Adequacy

This module formalizes, in Lean with standard axioms, the constructive examples and structural
counterexamples from Sections 3 and 4 of V. Bovdi and V. Shchedryk, "Adequacy of nonsingular
matrices over commutative principal ideal domains" (`arXiv:2209.01408v2`):

1. **Example 1 (`example1`, `example1_int`)**: explicit construction of a Bovdi–Shchedryk left
   adequate part $S$ and decomposition $B = S T$ of $B$ with respect to $A$ over an arbitrary
   commutative PID (and instantiated over $\mathbb{Z}$) via Bézout lifting and Smith normal form
   data.
2. **Example 2 (`example2_int`)**: explicit demonstration over $\mathbb{Z}$ that left adequate
   parts of a nonsingular $2 \times 2$ matrix $B$ with respect to $A$ need not be unique up to
   strong right associates ($S$ and $S_1$ are both left adequate parts of $B$ with respect to $A$,
   yet $\neg\,\mathrm{IsStrongRightAssociate}\ S\ S_1$).
3. **Example 3 (`example3`, `example3_int`, `erratum_example3_cofactor`)**: comparison with
   Gatalevych's definition of left adequacy over a commutative PID (and over $\mathbb{Z}$),
   showing that:
   * a strict left divisor $S = \mathrm{diag}(1, d)$ of another matrix $S_1$ can participate in a
     Gatalevych left-adequate decomposition $B = S T$ while failing Bovdi–Shchedryk left adequacy
     ($\neg\,\mathrm{IsLeftAdequatePart}\ B\ A\ S$),
   * strong right associates $S U$ and $S_1 V$ with $U, V \in \mathrm{GL}_2(R)$ need not preserve
     left coprimality of the complementary factors $U^{-1} T$ and $V^{-1} T_1$ with $A$, and
   * the exact right cofactor of $S$ in $S_1$ is $\begin{pmatrix} 1 & 0 \\ d^2 + 1 & d^2
     \end{pmatrix}$ rather than $\begin{pmatrix} 1 & 0 \\ 1 & d^2 \end{pmatrix}$.

## Main declarations

* `Papers.arxiv_2209_01408.example1`: parametric construction of a left adequate part $S$ and
  factorization $B = S T$ over any commutative PID with strong normalization, matching Section 3,
  Example 1.
* `Papers.arxiv_2209_01408.example1_int`: concrete instantiation of Example 1 over $\mathbb{Z}$.
* `Papers.arxiv_2209_01408.example2_int`: non-uniqueness of left adequate parts up to strong
  right associates over $\mathbb{Z}$, matching Section 3, Example 2.
* `Papers.arxiv_2209_01408.example3`, `Papers.arxiv_2209_01408.example3_int`: non-minimality,
  Bovdi–Shchedryk failure of $S$, and right-coset instability of Gatalevych left-adequate
  decompositions, matching Section 4, Example 3.
* `Papers.arxiv_2209_01408.erratum_example3_cofactor`: verification of the corrected right
  cofactor $\begin{pmatrix} 1 & 0 \\ d^2 + 1 & d^2 \end{pmatrix}$ in $S_1 = S C$.

## Source correspondence

* `arXiv:2209.01408v2`, Section 3, Example 1: `example1`, `example1_int`.
* `arXiv:2209.01408v2`, Section 3, Example 2: `example2_int`.
* `arXiv:2209.01408v2`, Section 4, Example 3: `example3`, `example3_int`,
  `erratum_example3_cofactor`.
-/

public section

namespace Papers.arxiv_2209_01408

open scoped Matrix

/-! ### Private spectral and unitriangular helpers -/

section Helpers

private def mkLowerUni {R : Type*} [CommRing R] (x : R) : GL (Fin 2) R :=
  ⟨!![1, 0; x, 1], !![1, 0; -x, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private lemma mkLowerUni_val {R : Type*} [CommRing R] (x : R) :
    ((mkLowerUni x : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, 0; x, 1] := rfl

private lemma mkLowerUni_inv_val {R : Type*} [CommRing R] (x : R) :
    ((mkLowerUni x)⁻¹ : GL (Fin 2) R).1 = !![1, 0; -x, 1] := rfl

private lemma diagonal_fin_two {R : Type*} [CommRing R] (x y : R) :
    Matrix.diagonal ![x, y] = !![x, 0; 0, y] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma elemSpectrum_irreducible {R : Type*} [CommRing R] [NormalizationMonoid R]
    {p : R} (hp : p ∈ nonAssocSet R) (hpi : Irreducible p) :
    elemSpectrum p = {1, p} := by
  ext q
  simp only [mem_elemSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hqn, rfl | ⟨hqi, hqd⟩⟩
    · exact Or.inl rfl
    · obtain ⟨k, hk⟩ := hqd
      rcases hpi.isUnit_or_isUnit hk with hu | hu
      · exact (hqi.not_isUnit hu).elim
      · exact Or.inr (eq_of_associated_of_mem_nonAssocSet ⟨hu.unit, hk.symm⟩ hqn hp)
  · rintro (rfl | rfl)
    · exact ⟨one_mem_nonAssocSet R, Or.inl rfl⟩
    · exact ⟨hp, Or.inr ⟨hpi, dvd_rfl⟩⟩

private lemma elemSpectrum_pow_pos {R : Type*} [CommRing R] [IsBezout R]
    [NormalizationMonoid R] {p : R} {k : ℕ}
    (hp : p ∈ nonAssocSet R) (hpi : Irreducible p) (hk : 1 ≤ k) :
    elemSpectrum (p ^ k) = {1, p} := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simpa using elemSpectrum_irreducible hp hpi
    · rw [pow_succ, elemSpectrum_mul, ih (Nat.one_le_iff_ne_zero.mpr hm),
        elemSpectrum_irreducible hp hpi, Set.union_self]

private lemma elemSpectrum_prod_six {R : Type*} [CommRing R] [IsBezout R]
    [NormalizationMonoid R] {p₁ p₂ p₃ p₄ p₅ p₆ : R}
    (h₁ : p₁ ∈ nonAssocSet R) (hi₁ : Irreducible p₁)
    (h₂ : p₂ ∈ nonAssocSet R) (hi₂ : Irreducible p₂)
    (h₃ : p₃ ∈ nonAssocSet R) (hi₃ : Irreducible p₃)
    (h₄ : p₄ ∈ nonAssocSet R) (hi₄ : Irreducible p₄)
    (h₅ : p₅ ∈ nonAssocSet R) (hi₅ : Irreducible p₅)
    (h₆ : p₆ ∈ nonAssocSet R) (hi₆ : Irreducible p₆) :
    elemSpectrum (p₁ * p₂ ^ 2 * p₃ * p₄ * p₅) = {1, p₁, p₂, p₃, p₄, p₅} ∧
      elemSpectrum (p₁ * p₂ ^ 3 * p₃ ^ 2 * p₄ * p₆) = {1, p₁, p₂, p₃, p₄, p₆} := by
  rw [elemSpectrum_mul, elemSpectrum_mul, elemSpectrum_mul, elemSpectrum_mul,
    elemSpectrum_irreducible h₁ hi₁, elemSpectrum_pow_pos h₂ hi₂ (by decide),
    elemSpectrum_irreducible h₃ hi₃, elemSpectrum_irreducible h₄ hi₄,
    elemSpectrum_irreducible h₅ hi₅]
  refine ⟨?_, ?_⟩
  · ext q; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · rw [elemSpectrum_mul, elemSpectrum_mul, elemSpectrum_mul, elemSpectrum_mul,
      elemSpectrum_irreducible h₁ hi₁, elemSpectrum_pow_pos h₂ hi₂ (by decide),
      elemSpectrum_pow_pos h₃ hi₃ (by decide), elemSpectrum_irreducible h₄ hi₄,
      elemSpectrum_irreducible h₆ hi₆]
    ext q; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma prime_of_irreducible_of_isBezout_ex {R : Type*} [CommRing R] [IsBezout R] {p : R}
    (hp : Irreducible p) : Prime p := by
  classical
  refine ⟨hp.ne_zero, hp.not_isUnit, fun a b hab => ?_⟩
  obtain ⟨k, hk⟩ := IsBezout.gcd_dvd_left p a
  rcases hp.isUnit_or_isUnit hk with hd | hk_u
  · obtain ⟨u, v, huv⟩ := IsBezout.gcd_eq_sum p a
    have hcop : IsCoprime p a := ⟨↑hd.unit⁻¹ * u, ↑hd.unit⁻¹ * v, by
      calc ↑hd.unit⁻¹ * u * p + ↑hd.unit⁻¹ * v * a = ↑hd.unit⁻¹ * (u * p + v * a) := by ring
        _ = ↑hd.unit⁻¹ * IsBezout.gcd p a := by rw [huv]
        _ = 1 := hd.val_inv_mul⟩
    exact Or.inr (hcop.dvd_of_dvd_mul_left hab)
  · have hpd : p ∣ IsBezout.gcd p a := ⟨↑hk_u.unit⁻¹, by
      calc IsBezout.gcd p a = IsBezout.gcd p a * (k * ↑hk_u.unit⁻¹) := by
            rw [show (k : R) * ↑hk_u.unit⁻¹ = 1 from hk_u.mul_val_inv, mul_one]
        _ = (IsBezout.gcd p a * k) * ↑hk_u.unit⁻¹ := (mul_assoc _ _ _).symm
        _ = p * ↑hk_u.unit⁻¹ := by rw [← hk]⟩
    exact Or.inl (hpd.trans (IsBezout.gcd_dvd_right p a))

private lemma irreducible_int_of_natAbs_prime {z : ℤ} (h : Nat.Prime z.natAbs) :
    Irreducible z :=
  (Int.prime_iff_natAbs_prime.mpr h).irreducible

end Helpers

/-! ### 1. Section 3, Example 1: Constructive left adequate part over a PID -/

section ExampleOne

/-- Section 3, Example 1: For pairwise coprime normalized irreducible elements
$a, b, c, f, m, n$ of a commutative PID $R$, with $c x + a b y = 1$, the matrices
$A = \mathrm{diag}(ab, ab^2 c f m)$ and
$B = \begin{pmatrix} 1 & 0 \\ -f & 1 \end{pmatrix} \mathrm{diag}(b^2 c, ab^3 c^2 f n)$ admit the
explicit left-adequate decomposition $B = S T$ with
$S = \begin{pmatrix} b^2 & 0 \\ b^2 f(aby - 1) & ab^3 cf \end{pmatrix}$ and
$T = \begin{pmatrix} c & 0 \\ -y & cn \end{pmatrix}$. -/
private theorem gcd_mul_left_eq_of_isCoprime {R : Type*} [CommRing R] [NormalizedGCDMonoid R]
    {g x y : R} (hg : g ∈ nonAssocSet R) (hcop : IsCoprime x y) :
    GCDMonoid.gcd (g * x) (g * y) = g := by
  refine eq_of_associated_of_mem_nonAssocSet
    (associated_of_dvd_dvd ?_ (dvd_gcd (dvd_mul_right g x) (dvd_mul_right g y)))
    (gcd_mem_nonAssocSet _ _) hg
  obtain ⟨u, v, huv⟩ := hcop
  have hdvd : GCDMonoid.gcd (g * x) (g * y) ∣ (g * x) * u + (g * y) * v :=
    dvd_add ((GCDMonoid.gcd_dvd_left _ _).mul_right u) ((GCDMonoid.gcd_dvd_right _ _).mul_right v)
  have heq : (g * x) * u + (g * y) * v = g := by
    calc (g * x) * u + (g * y) * v = g * (u * x + v * y) := by ring
      _ = g * 1 := by rw [huv]
      _ = g := mul_one g
  rwa [heq] at hdvd

theorem example1 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [StrongNormalizationMonoid R]
    {a b c f m n x y : R}
    (ha_norm : a ∈ nonAssocSet R) (ha_irr : Irreducible a)
    (hb_norm : b ∈ nonAssocSet R) (hb_irr : Irreducible b)
    (hc_norm : c ∈ nonAssocSet R) (hc_irr : Irreducible c)
    (hf_norm : f ∈ nonAssocSet R) (hf_irr : Irreducible f)
    (hm_norm : m ∈ nonAssocSet R) (hm_irr : Irreducible m)
    (hn_norm : n ∈ nonAssocSet R) (hn_irr : Irreducible n)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (haf : IsCoprime a f)
    (_ham : IsCoprime a m) (han : IsCoprime a n)
    (hbc : IsCoprime b c) (hbf : IsCoprime b f) (_hbm : IsCoprime b m) (hbn : IsCoprime b n)
    (hcf : IsCoprime c f) (hcm : IsCoprime c m) (hcn : IsCoprime c n)
    (hfm : IsCoprime f m) (hfn : IsCoprime f n)
    (hbez : c * x + a * b * y = 1) :
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![a * b, a * b ^ 2 * c * f * m]
    let B : Matrix (Fin 2) (Fin 2) R :=
      !![1, 0; -f, 1] * Matrix.diagonal ![b ^ 2 * c, a * b ^ 3 * c ^ 2 * f * n]
    let P_B : GL (Fin 2) R :=
      ⟨!![1, 0; f, 1], !![1, 0; -f, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let S : Matrix (Fin 2) (Fin 2) R :=
      !![b ^ 2, 0; b ^ 2 * f * (a * b * y - 1), a * b ^ 3 * c * f]
    let T : Matrix (Fin 2) (Fin 2) R := !![c, 0; -y, c * n]
    let P_S : GL (Fin 2) R :=
      ⟨!![1, 0; c * f * x, 1], !![1, 0; -(c * f * x), 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    A.det ≠ 0 ∧ B.det ≠ 0 ∧
      IsSmithTransform A 1 1 (a * b) (a * b ^ 2 * c * f * m) ∧
      IsSmithTransform B P_B 1 (b ^ 2 * c) (a * b ^ 3 * c ^ 2 * f * n) ∧
      matrixSpectrum A = {1, a, b, c, f, m} ∧
      matrixSpectrum B = {1, a, b, c, f, n} ∧
      (∀ D : Matrix (Fin 2) (Fin 2) R, IsLeftGCD A B D →
        snfPair D = (b, a * b ^ 2 * c * f)) ∧
      ((P_B * (1 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
        !![1, 0; a * b * f * y, 1] * !![1, 0; c * f * x, 1] ∧
      B = S * T ∧
      IsSmithTransform S P_S 1 (b ^ 2) (a * b ^ 3 * c * f) ∧
      IsLeftAdequateDecomp B A S T ∧
      IsLeftAdequatePart B A S := by
  intro A B P_B S T P_S
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  have ha_ne : a ≠ 0 := ha_irr.ne_zero
  have hb_ne : b ≠ 0 := hb_irr.ne_zero
  have hc_ne : c ≠ 0 := hc_irr.ne_zero
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  have hm_ne : m ≠ 0 := hm_irr.ne_zero
  have hn_ne : n ≠ 0 := hn_irr.ne_zero
  have hAdet : A.det ≠ 0 := by
    simp only [A, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact mul_ne_zero (mul_ne_zero ha_ne hb_ne)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha_ne (pow_ne_zero 2 hb_ne)) hc_ne)
        hf_ne) hm_ne)
  have hBdet : B.det ≠ 0 := by
    have hdet1 : (!![(1 : R), 0; -f, 1]).det = 1 := by rw [Matrix.det_fin_two]; simp
    simp only [B, Matrix.det_mul, hdet1, one_mul, Matrix.det_diagonal, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb_ne) hc_ne)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha_ne (pow_ne_zero 3 hb_ne))
        (pow_ne_zero 2 hc_ne)) hf_ne) hn_ne)
  have hnorm_ab : a * b ∈ nonAssocSet R := mul_mem_nonAssocSet ha_norm hb_norm
  have hnorm_b2 : b ^ 2 ∈ nonAssocSet R := by rw [sq]; exact mul_mem_nonAssocSet hb_norm hb_norm
  have hnorm_b3 : b ^ 3 ∈ nonAssocSet R := by
    rw [pow_succ]; exact mul_mem_nonAssocSet hnorm_b2 hb_norm
  have hnorm_c2 : c ^ 2 ∈ nonAssocSet R := by rw [sq]; exact mul_mem_nonAssocSet hc_norm hc_norm
  have hnorm_α₂ : a * b ^ 2 * c * f * m ∈ nonAssocSet R :=
    mul_mem_nonAssocSet (mul_mem_nonAssocSet (mul_mem_nonAssocSet
      (mul_mem_nonAssocSet ha_norm hnorm_b2) hc_norm) hf_norm) hm_norm
  have hnorm_β₁ : b ^ 2 * c ∈ nonAssocSet R := mul_mem_nonAssocSet hnorm_b2 hc_norm
  have hnorm_β₂ : a * b ^ 3 * c ^ 2 * f * n ∈ nonAssocSet R :=
    mul_mem_nonAssocSet (mul_mem_nonAssocSet (mul_mem_nonAssocSet
      (mul_mem_nonAssocSet ha_norm hnorm_b3) hnorm_c2) hf_norm) hn_norm
  have hnorm_σ₂ : a * b ^ 3 * c * f ∈ nonAssocSet R :=
    mul_mem_nonAssocSet (mul_mem_nonAssocSet (mul_mem_nonAssocSet ha_norm hnorm_b3) hc_norm) hf_norm
  have hA : IsSmithTransform A 1 1 (a * b) (a * b ^ 2 * c * f * m) :=
    (isSmithTransform_def A 1 1 _ _).mpr ⟨by simp [A],
      ⟨b * c * f * m, by ring⟩, hnorm_ab, hnorm_α₂⟩
  have hB : IsSmithTransform B P_B 1 (b ^ 2 * c) (a * b ^ 3 * c ^ 2 * f * n) :=
    (isSmithTransform_def B P_B 1 _ _).mpr ⟨by
        simp only [B, P_B, diagonal_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp,
      ⟨a * b * c * f * n, by ring⟩, hnorm_β₁, hnorm_β₂⟩
  have hspec_both := elemSpectrum_prod_six ha_norm ha_irr hb_norm hb_irr hc_norm hc_irr
    hf_norm hf_irr hm_norm hm_irr hn_norm hn_irr
  have hspecA : matrixSpectrum A = {1, a, b, c, f, m} := by
    rw [hA.matrixSpectrum_eq]; exact hspec_both.1
  have hspecB : matrixSpectrum B = {1, a, b, c, f, n} := by
    rw [hB.matrixSpectrum_eq]; exact hspec_both.2
  have hτ_fac :
      ((P_B * (1 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
        !![1, 0; a * b * f * y, 1] * !![1, 0; c * f * x, 1] := by
    simp only [inv_one, mul_one, P_B]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    linear_combination -f * hbez
  have hBST : B = S * T := by
    simp only [B, S, T]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hS : IsSmithTransform S P_S 1 (b ^ 2) (a * b ^ 3 * c * f) := by
    refine (isSmithTransform_def S P_S 1 _ _).mpr ⟨?_, ⟨a * b * c * f, by ring⟩,
      hnorm_b2, hnorm_σ₂⟩
    simp only [S, P_S, diagonal_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    linear_combination b ^ 2 * f * hbez
  have hSdet : S.det ≠ 0 := fun h0 => hBdet (by rw [hBST, Matrix.det_mul, h0, zero_mul])
  have h_gcd1 : GCDMonoid.gcd (a * b) (b ^ 2 * c) = b := by
    rw [show a * b = b * a by ring, show b ^ 2 * c = b * (b * c) by ring]
    exact gcd_mul_left_eq_of_isCoprime hb_norm (hab.mul_right hac)
  have h_lcm1 : Associated (GCDMonoid.lcm (a * b) (b ^ 2 * c)) (a * b ^ 2 * c) := by
    have hprod := gcd_mul_lcm (a * b) (b ^ 2 * c)
    rw [h_gcd1] at hprod
    have hmul : b * GCDMonoid.lcm (a * b) (b ^ 2 * c) = b * (a * b ^ 2 * c) := by
      calc b * GCDMonoid.lcm (a * b) (b ^ 2 * c)
          = a * b * (b ^ 2 * c) := eq_of_associated_of_mem_nonAssocSet hprod
              (mul_mem_nonAssocSet hb_norm (lcm_mem_nonAssocSet _ _))
              (mul_mem_nonAssocSet hnorm_ab hnorm_β₁)
        _ = b * (a * b ^ 2 * c) := by ring
    exact Associated.of_eq (mul_left_cancel₀ hb_ne hmul)
  have h_gcd2 :
      GCDMonoid.gcd (a * b ^ 2 * c * f * m)
        (GCDMonoid.gcd (a * b ^ 3 * c ^ 2 * f * n)
          (GCDMonoid.lcm (a * b) (b ^ 2 * c) *
            ((P_B * (1 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0)) =
        a * b ^ 2 * c * f := by
    have hτ10 :
        ((P_B * (1 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = f := by
      simp [P_B]
    have hnorm_g : a * b ^ 2 * c * f ∈ nonAssocSet R :=
      mul_mem_nonAssocSet (mul_mem_nonAssocSet (mul_mem_nonAssocSet ha_norm hnorm_b2) hc_norm)
        hf_norm
    have hlcm_eq : GCDMonoid.lcm (a * b) (b ^ 2 * c) = a * b ^ 2 * c :=
      eq_of_associated_of_mem_nonAssocSet h_lcm1 (lcm_mem_nonAssocSet _ _)
        (mul_mem_nonAssocSet (mul_mem_nonAssocSet ha_norm hnorm_b2) hc_norm)
    rw [hτ10, hlcm_eq]
    have hinner :
        GCDMonoid.gcd (a * b ^ 3 * c ^ 2 * f * n) (a * b ^ 2 * c * f) = a * b ^ 2 * c * f := by
      conv_lhs =>
        arg 1
        rw [show a * b ^ 3 * c ^ 2 * f * n = (a * b ^ 2 * c * f) * (b * c * n) by ring]
      conv_lhs =>
        arg 2
        rw [show a * b ^ 2 * c * f = (a * b ^ 2 * c * f) * 1 by ring]
      exact gcd_mul_left_eq_of_isCoprime hnorm_g isCoprime_one_right
    rw [hinner]
    conv_lhs =>
      arg 1
      rw [show a * b ^ 2 * c * f * m = (a * b ^ 2 * c * f) * m by ring]
    conv_lhs =>
      arg 2
      rw [show a * b ^ 2 * c * f = (a * b ^ 2 * c * f) * 1 by ring]
    exact gcd_mul_left_eq_of_isCoprime hnorm_g isCoprime_one_right
  have h_all_gcd : ∀ D : Matrix (Fin 2) (Fin 2) R, IsLeftGCD A B D →
      snfPair D = (b, a * b ^ 2 * c * f) := by
    intro D hD
    rw [fact1_part1_snfPair hA hB hAdet hBdet D hD, h_gcd1, h_gcd2]
  have hS_cond1 : ∀ L : Matrix (Fin 2) (Fin 2) R,
      ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L := by
    classical
    refine (theorem2 hA hS hAdet hSdet).mpr ?_
    have hsub1 : elemSpectrum (b ^ 2) ⊆ elemSpectrum (a * b) :=
      elemSpectrum_subset_iff_irreducible_dvd.mpr fun p hp hp_b2 =>
        ((prime_of_irreducible_of_isBezout_ex hp).dvd_of_dvd_pow hp_b2).trans (dvd_mul_left b a)
    have hsub2 : elemSpectrum (a * b ^ 3 * c * f) ⊆ elemSpectrum (a * b ^ 2 * c * f * m) := by
      refine elemSpectrum_subset_iff_irreducible_dvd.mpr fun p hp hpdvd => ?_
      have hsq : (a * b ^ 3 * c * f) ∣ (a * b ^ 2 * c * f * m) ^ 2 :=
        ⟨a * b * c * f * m ^ 2, by ring⟩
      exact (prime_of_irreducible_of_isBezout_ex hp).dvd_of_dvd_pow (hpdvd.trans hsq)
    refine ⟨hsub1, hsub2, Or.inr ⟨{c, f}, by simp, ?_, 1, 0, x, 1, ?_⟩⟩
    · ext q
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_sdiff, mem_elemSpectrum_iff]
      constructor
      · rintro (rfl | rfl)
        · refine ⟨⟨hc_norm, Or.inr ⟨hc_irr, ⟨a * b ^ 3 * f, by ring⟩⟩⟩, ?_⟩
          rintro ⟨_, rfl | ⟨_, hcab⟩⟩
          · exact hc_irr.not_isUnit isUnit_one
          · rcases (prime_of_irreducible_of_isBezout_ex hc_irr).dvd_or_dvd hcab with hca | hcb
            · exact hc_irr.not_isUnit (hac.symm.isUnit_of_dvd' dvd_rfl hca)
            · exact hc_irr.not_isUnit (hbc.symm.isUnit_of_dvd' dvd_rfl hcb)
        · refine ⟨⟨hf_norm, Or.inr ⟨hf_irr, ⟨a * b ^ 3 * c, by ring⟩⟩⟩, ?_⟩
          rintro ⟨_, rfl | ⟨_, hfab⟩⟩
          · exact hf_irr.not_isUnit isUnit_one
          · rcases (prime_of_irreducible_of_isBezout_ex hf_irr).dvd_or_dvd hfab with hfa | hfb
            · exact hf_irr.not_isUnit (haf.symm.isUnit_of_dvd' dvd_rfl hfa)
            · exact hf_irr.not_isUnit (hbf.symm.isUnit_of_dvd' dvd_rfl hfb)
      · rintro ⟨⟨hqn, rfl | ⟨hqi, hqσ₂⟩⟩, hnot⟩
        · exact (hnot ⟨one_mem_nonAssocSet R, Or.inl rfl⟩).elim
        · have hq_not_ab : ¬ (q ∣ a * b) := fun hqab => hnot ⟨hqn, Or.inr ⟨hqi, hqab⟩⟩
          have hprime : Prime q := prime_of_irreducible_of_isBezout_ex hqi
          have hq_cf : q ∣ c * f := by
            have h1 : q ∣ (a * b ^ 3) * (c * f) := by convert hqσ₂ using 1; ring
            rcases hprime.dvd_or_dvd h1 with hab3 | hcf'
            · rcases hprime.dvd_or_dvd hab3 with ha_d | hb3
              · exact (hq_not_ab (ha_d.trans (dvd_mul_right a b))).elim
              · exact (hq_not_ab ((hprime.dvd_of_dvd_pow hb3).trans (dvd_mul_left b a))).elim
            · exact hcf'
          rcases hprime.dvd_or_dvd hq_cf with hqc | hqf
          · obtain ⟨k, hk⟩ := hqc
            rcases hc_irr.isUnit_or_isUnit hk with hu | hu
            · exact (hqi.not_isUnit hu).elim
            · exact Or.inl (eq_of_associated_of_mem_nonAssocSet ⟨hu.unit, hk.symm⟩ hqn hc_norm)
          · obtain ⟨k, hk⟩ := hqf
            rcases hf_irr.isUnit_or_isUnit hk with hu | hu
            · exact (hqi.not_isUnit hu).elim
            · exact Or.inr (eq_of_associated_of_mem_nonAssocSet ⟨hu.unit, hk.symm⟩ hqn hf_norm)
    · have hcf_ne : c ≠ f := by
        rintro rfl
        exact hc_irr.not_isUnit (isCoprime_self.mp hcf)
      rw [Finset.prod_pair hcf_ne]
      simp [P_S]
  have hTdet_eq : T.det = c ^ 2 * n := by
    rw [Matrix.det_fin_two]; simp only [T, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hno_α₁ : ∀ r : R, Irreducible r →
      r ∣ GCDMonoid.gcd (a * b ^ 2 * c * f * m)
        (GCDMonoid.gcd (a * b ^ 3 * c ^ 2 * f * n)
          (GCDMonoid.lcm (a * b) (b ^ 2 * c) *
            ((P_B * (1 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0)) →
      r ∣ a * b → ¬ (r ∣ T.det) := by
    rw [h_gcd2, hTdet_eq]
    intro r hr_irr _ hr_ab hr_T
    have hr_ab_or : r ∣ a ∨ r ∣ b := (prime_of_irreducible_of_isBezout_ex hr_irr).dvd_or_dvd hr_ab
    have hr_cn_or : r ∣ c ∨ r ∣ n := by
      rcases (prime_of_irreducible_of_isBezout_ex hr_irr).dvd_or_dvd hr_T with hc2 | hn_d
      · exact Or.inl ((prime_of_irreducible_of_isBezout_ex hr_irr).dvd_of_dvd_pow hc2)
      · exact Or.inr hn_d
    rcases hr_ab_or with hra | hrb <;> rcases hr_cn_or with hrc | hrn
    · exact hr_irr.not_isUnit (hac.isUnit_of_dvd' hra hrc)
    · exact hr_irr.not_isUnit (han.isUnit_of_dvd' hra hrn)
    · exact hr_irr.not_isUnit (hbc.isUnit_of_dvd' hrb hrc)
    · exact hr_irr.not_isUnit (hbn.isUnit_of_dvd' hrb hrn)
  have hdiv_τ : ∀ r : R, Irreducible r →
      r ∣ GCDMonoid.gcd (a * b ^ 2 * c * f * m)
        (GCDMonoid.gcd (a * b ^ 3 * c ^ 2 * f * n)
          (GCDMonoid.lcm (a * b) (b ^ 2 * c) *
            ((P_B * (1 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0)) →
      ¬ (r ∣ a * b) → r ∣ T.det →
      (r ∣ ((P_B * (1 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 ∧
          ¬ (r * (a * b ^ 3 * c * f) ∣ a * b ^ 3 * c ^ 2 * f * n)) ∨
        (¬ (r ∣ ((P_B * (1 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0) ∧
          ∃ u : ℕ, r ^ u ∣ b ^ 2 * c ∧ ¬ (r ^ (u + 1) ∣ b ^ 2 * c) ∧
            r ^ u ∣ a * b ^ 3 * c * f) := by
    rw [h_gcd2, hTdet_eq]
    intro r hr_irr hr_g hr_nab hr_T
    have hr_c : r ∣ c := by
      rcases (prime_of_irreducible_of_isBezout_ex hr_irr).dvd_or_dvd hr_T with hc2 | hrn
      · exact (prime_of_irreducible_of_isBezout_ex hr_irr).dvd_of_dvd_pow hc2
      · exfalso
        have hr_abcf : r ∣ (a * b) * (b * c * f) := by convert hr_g using 1; ring
        rcases (prime_of_irreducible_of_isBezout_ex hr_irr).dvd_or_dvd hr_abcf with h1 | hbcf
        · exact hr_nab h1
        · rcases (prime_of_irreducible_of_isBezout_ex hr_irr).dvd_or_dvd hbcf with hbc' | hrf
          · rcases (prime_of_irreducible_of_isBezout_ex hr_irr).dvd_or_dvd hbc' with hrb | hrc
            · exact hr_irr.not_isUnit (hbn.isUnit_of_dvd' hrb hrn)
            · exact hr_irr.not_isUnit (hcn.isUnit_of_dvd' hrc hrn)
          · exact hr_irr.not_isUnit (hfn.isUnit_of_dvd' hrf hrn)
    obtain ⟨k, hk⟩ := hr_c
    have hc_assoc : Associated r c := by
      rcases hc_irr.isUnit_or_isUnit hk with hu | hu
      · exact (hr_irr.not_isUnit hu).elim
      · exact ⟨hu.unit, hk.symm⟩
    have hr_dvd_c : r ∣ c := hc_assoc.dvd
    have hc_dvd_r : c ∣ r := hc_assoc.symm.dvd
    have hτ10 :
        ((P_B * (1 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = f := by
      simp [P_B]
    rw [hτ10]
    refine Or.inr ⟨fun hrf => hr_irr.not_isUnit (hcf.isUnit_of_dvd' hr_dvd_c hrf), 1,
      by rw [pow_one]; exact hr_dvd_c.trans (dvd_mul_left c (b ^ 2)), ?_,
      by rw [pow_one]; exact hr_dvd_c.trans ⟨a * b ^ 3 * f, by ring⟩⟩
    rw [pow_two]
    intro hr2_dvd
    have hc2_dvd : c * c ∣ b ^ 2 * c := (mul_dvd_mul hc_dvd_r hc_dvd_r).trans hr2_dvd
    obtain ⟨m₀, hm₀⟩ := hc2_dvd
    have hcb2 : c ∣ b ^ 2 := by
      refine ⟨m₀, mul_left_cancel₀ hc_ne ?_⟩
      calc c * b ^ 2 = b ^ 2 * c := by ring
        _ = c * (c * m₀) := by rw [hm₀]; ring
    exact hr_irr.not_isUnit (hbc.isUnit_of_dvd'
      ((prime_of_irreducible_of_isBezout_ex hr_irr).dvd_of_dvd_pow (hr_dvd_c.trans hcb2)) hr_dvd_c)
  have hdecomp : IsLeftAdequateDecomp B A S T :=
    isLeftAdequateDecomp_of_invariant_conditions hA hB hS hAdet hBdet hBST
      hS_cond1 hno_α₁ hdiv_τ
  exact ⟨hAdet, hBdet, hA, hB, hspecA, hspecB, h_all_gcd, hτ_fac, hBST, hS,
    hdecomp, (isLeftAdequatePart_def B A S).mpr ⟨T, hdecomp⟩⟩

/-- Unit-excluding spectrum equalities `properMatrixSpectrum A = {a, b, c, f, m}` and
`properMatrixSpectrum B = {a, b, c, f, n}` for Section 3, Example 1. -/
theorem example1_properMatrixSpectrum {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [StrongNormalizationMonoid R]
    {a b c f m n x y : R}
    (ha_norm : a ∈ nonAssocSet R) (ha_irr : Irreducible a)
    (hb_norm : b ∈ nonAssocSet R) (hb_irr : Irreducible b)
    (hc_norm : c ∈ nonAssocSet R) (hc_irr : Irreducible c)
    (hf_norm : f ∈ nonAssocSet R) (hf_irr : Irreducible f)
    (hm_norm : m ∈ nonAssocSet R) (hm_irr : Irreducible m)
    (hn_norm : n ∈ nonAssocSet R) (hn_irr : Irreducible n)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (haf : IsCoprime a f)
    (ham : IsCoprime a m) (han : IsCoprime a n)
    (hbc : IsCoprime b c) (hbf : IsCoprime b f) (hbm : IsCoprime b m) (hbn : IsCoprime b n)
    (hcf : IsCoprime c f) (hcm : IsCoprime c m) (hcn : IsCoprime c n)
    (hfm : IsCoprime f m) (hfn : IsCoprime f n)
    (hbez : c * x + a * b * y = 1) :
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![a * b, a * b ^ 2 * c * f * m]
    let B : Matrix (Fin 2) (Fin 2) R :=
      !![1, 0; -f, 1] * Matrix.diagonal ![b ^ 2 * c, a * b ^ 3 * c ^ 2 * f * n]
    properMatrixSpectrum A = {a, b, c, f, m} ∧ properMatrixSpectrum B = {a, b, c, f, n} := by
  have h := example1 ha_norm ha_irr hb_norm hb_irr hc_norm hc_irr hf_norm hf_irr hm_norm hm_irr
    hn_norm hn_irr hab hac haf ham han hbc hbf hbm hbn hcf hcm hcn hfm hfn hbez
  have h1a : a ≠ 1 := fun h1 => ha_irr.not_isUnit (h1 ▸ isUnit_one)
  have h1b : b ≠ 1 := fun h1 => hb_irr.not_isUnit (h1 ▸ isUnit_one)
  have h1c : c ≠ 1 := fun h1 => hc_irr.not_isUnit (h1 ▸ isUnit_one)
  have h1f : f ≠ 1 := fun h1 => hf_irr.not_isUnit (h1 ▸ isUnit_one)
  have h1m : m ≠ 1 := fun h1 => hm_irr.not_isUnit (h1 ▸ isUnit_one)
  have h1n : n ≠ 1 := fun h1 => hn_irr.not_isUnit (h1 ▸ isUnit_one)
  refine ⟨?_, ?_⟩
  · rw [properMatrixSpectrum_eq_sdiff_one, h.2.2.2.2.1]
    ext q
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hq, hne1⟩
      · exact (hne1 rfl).elim
      · exact hq
    · intro hq
      refine ⟨Or.inr hq, ?_⟩
      rintro rfl
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> contradiction
  · rw [properMatrixSpectrum_eq_sdiff_one, h.2.2.2.2.2.1]
    ext q
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hq, hne1⟩
      · exact (hne1 rfl).elim
      · exact hq
    · intro hq
      refine ⟨Or.inr hq, ?_⟩
      rintro rfl
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> contradiction

/-- Concrete integer instantiation of Section 3, Example 1 with
$(a, b, c, f, m, n) = (2, 3, 5, 7, 11, 13)$ and Bézout coefficients $(x, y) = (-7, 6)$
($5 \cdot (-7) + 6 \cdot 6 = 1$). -/
theorem example1_int :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![6, 6930]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -7, 1] * Matrix.diagonal ![45, 122850]
    let S : Matrix (Fin 2) (Fin 2) ℤ := !![9, 0; 2205, 1890]
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![5, 0; -6, 65]
    A.det ≠ 0 ∧ B.det ≠ 0 ∧ B = S * T ∧
      IsLeftAdequateDecomp B A S T ∧ IsLeftAdequatePart B A S := by
  have h := example1 (a := (2 : ℤ)) (b := 3) (c := 5) (f := 7) (m := 11) (n := 13)
    (mem_nonAssocSet_int_iff.mpr (by decide)) (irreducible_int_of_natAbs_prime (by decide))
    (mem_nonAssocSet_int_iff.mpr (by decide)) (irreducible_int_of_natAbs_prime (by decide))
    (mem_nonAssocSet_int_iff.mpr (by decide)) (irreducible_int_of_natAbs_prime (by decide))
    (mem_nonAssocSet_int_iff.mpr (by decide)) (irreducible_int_of_natAbs_prime (by decide))
    (mem_nonAssocSet_int_iff.mpr (by decide)) (irreducible_int_of_natAbs_prime (by decide))
    (mem_nonAssocSet_int_iff.mpr (by decide)) (irreducible_int_of_natAbs_prime (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide : (5 : ℤ) * (-7) + 2 * 3 * 6 = 1)
  dsimp only at h
  norm_num only at h
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

end ExampleOne

/-! ### 2. Section 3, Example 2: Non-uniqueness up to strong right associates -/

section ExampleTwo

/-- Section 3, Example 2: Over $\mathbb{Z}$, for
$A = \mathrm{diag}(2, 2 \cdot 3 \cdot 5 \cdot 7) = \mathrm{diag}(2, 210)$ and
$B = \begin{pmatrix} 1 & 0 \\ -3 & 1 \end{pmatrix}
\mathrm{diag}(2 \cdot 3^2 \cdot 5^2, 2^2 \cdot 3^3 \cdot 5^4)$,
both
$S = \begin{pmatrix} 1 & 0 \\ -15 & 1 \end{pmatrix} \mathrm{diag}(2, 2700)$ and
$S_1 = \begin{pmatrix} 1 & 0 \\ 15 & 1 \end{pmatrix} \mathrm{diag}(2, 2700)$
are left adequate parts of $B$ with respect to $A$, yet $S$ and $S_1$ are not strong right
associates. -/
theorem example2_int :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![2, 210]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -3, 1] * Matrix.diagonal ![450, 67500]
    let Φ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![2, 2700]
    let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -15, 1] * Φ
    let S₁ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 15, 1] * Φ
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![225, 0; 2, 25]
    let T₁ : Matrix (Fin 2) (Fin 2) ℤ := !![225, 0; -3, 25]
    A.det ≠ 0 ∧ B.det ≠ 0 ∧
      (∀ D : Matrix (Fin 2) (Fin 2) ℤ, IsLeftGCD A B D → snfPair D = (2, 30)) ∧
      B = S * T ∧ B = S₁ * T₁ ∧
      IsLeftAdequateDecomp B A S T ∧ IsLeftAdequatePart B A S ∧
      IsLeftAdequateDecomp B A S₁ T₁ ∧ IsLeftAdequatePart B A S₁ ∧
      ¬ IsStrongRightAssociate S S₁ := by
  intro A B Φ S S₁ T T₁
  let P_B : GL (Fin 2) ℤ := mkLowerUni 3
  let P_S : GL (Fin 2) ℤ := mkLowerUni 15
  let P_S₁ : GL (Fin 2) ℤ := mkLowerUni (-15)
  have h2_irr : Irreducible (2 : ℤ) := irreducible_int_of_natAbs_prime (by decide)
  have h3_irr : Irreducible (3 : ℤ) := irreducible_int_of_natAbs_prime (by decide)
  have h5_irr : Irreducible (5 : ℤ) := irreducible_int_of_natAbs_prime (by decide)
  have hAdet : A.det ≠ 0 := by decide
  have hBdet : B.det ≠ 0 := by decide
  have hA : IsSmithTransform A 1 1 2 210 :=
    (isSmithTransform_def A 1 1 2 210).mpr ⟨by simp [A], ⟨105, by ring⟩,
      mem_nonAssocSet_int_iff.mpr (by decide), mem_nonAssocSet_int_iff.mpr (by decide)⟩
  have hB : IsSmithTransform B P_B 1 450 67500 :=
    (isSmithTransform_def B P_B 1 450 67500).mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide, ⟨150, by ring⟩,
      mem_nonAssocSet_int_iff.mpr (by decide), mem_nonAssocSet_int_iff.mpr (by decide)⟩
  have hS : IsSmithTransform S P_S 1 2 2700 :=
    (isSmithTransform_def S P_S 1 2 2700).mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide, ⟨1350, by ring⟩,
      mem_nonAssocSet_int_iff.mpr (by decide), mem_nonAssocSet_int_iff.mpr (by decide)⟩
  have hS₁ : IsSmithTransform S₁ P_S₁ 1 2 2700 :=
    (isSmithTransform_def S₁ P_S₁ 1 2 2700).mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide, ⟨1350, by ring⟩,
      mem_nonAssocSet_int_iff.mpr (by decide), mem_nonAssocSet_int_iff.mpr (by decide)⟩
  have hBST : B = S * T := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hBS₁T₁ : B = S₁ * T₁ := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hSdet : S.det ≠ 0 := by decide
  have hS₁det : S₁.det ≠ 0 := by decide
  have h_gcd_all : ∀ D : Matrix (Fin 2) (Fin 2) ℤ, IsLeftGCD A B D → snfPair D = (2, 30) := by
    intro D hD
    rw [fact1_part1_snfPair hA hB hAdet hBdet D hD]
    have hτ10 :
        ((P_B * (1 : GL (Fin 2) ℤ)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 3 := by
      simp [P_B, mkLowerUni_val]
    rw [hτ10]; decide
  have hspec_2700_210 : elemSpectrum (2700 : ℤ) ⊆ elemSpectrum (210 : ℤ) := by
    refine elemSpectrum_subset_iff_irreducible_dvd.mpr fun p hp hp2700 => ?_
    exact (prime_of_irreducible_of_isBezout_ex hp).dvd_of_dvd_pow
      (hp2700.trans (by decide : (2700 : ℤ) ∣ 210 ^ 3))
  have hsdiff_eq : elemSpectrum (2700 : ℤ) \ elemSpectrum (2 : ℤ) = ({3, 5} : Finset ℤ) := by
    ext q
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_sdiff, mem_elemSpectrum_iff]
    constructor
    · rintro ⟨⟨hqn, rfl | ⟨hqi, hq2700⟩⟩, hnot⟩
      · exact (hnot ⟨one_mem_nonAssocSet ℤ, Or.inl rfl⟩).elim
      · have hpos : 0 ≤ q := mem_nonAssocSet_int_iff.mp hqn
        have hne2 : q ≠ 2 := by
          rintro rfl
          exact hnot ⟨mem_nonAssocSet_int_iff.mpr (by decide), Or.inr ⟨h2_irr, dvd_rfl⟩⟩
        have hprime : Prime q := prime_of_irreducible_of_isBezout_ex hqi
        have hpow : q ∣ 2 ^ 2 * 3 ^ 3 * 5 ^ 2 := by simpa using hq2700
        rcases hprime.dvd_or_dvd hpow with h23 | h5
        · rcases hprime.dvd_or_dvd h23 with h2 | h3
          · have hle2 : q ≤ 2 := Int.le_of_dvd (by decide) (hprime.dvd_of_dvd_pow h2)
            interval_cases q <;> simp_all
          · have hle3 : q ≤ 3 := Int.le_of_dvd (by decide) (hprime.dvd_of_dvd_pow h3)
            interval_cases q <;> simp_all
        · have hle5 : q ≤ 5 := Int.le_of_dvd (by decide) (hprime.dvd_of_dvd_pow h5)
          interval_cases q <;> simp_all
    · rintro (rfl | rfl)
      · refine ⟨⟨mem_nonAssocSet_int_iff.mpr (by decide),
          Or.inr ⟨h3_irr, ⟨900, by ring⟩⟩⟩, ?_⟩
        rintro ⟨_, h1 | ⟨_, hq2⟩⟩
        · omega
        · have hle : (3 : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hq2
          omega
      · refine ⟨⟨mem_nonAssocSet_int_iff.mpr (by decide),
          Or.inr ⟨h5_irr, ⟨540, by ring⟩⟩⟩, ?_⟩
        rintro ⟨_, h1 | ⟨_, hq2⟩⟩
        · omega
        · have hle : (5 : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hq2
          omega
  have hS_cond1 : ∀ L : Matrix (Fin 2) (Fin 2) ℤ,
      ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L :=
    (theorem2 hA hS hAdet hSdet).mpr
      ⟨Set.Subset.rfl, hspec_2700_210, Or.inr ⟨{3, 5}, by simp, hsdiff_eq.symm, 1, 0, 1, 1,
        by ext i j; fin_cases i <;> fin_cases j <;> decide⟩⟩
  have hS₁_cond1 : ∀ L : Matrix (Fin 2) (Fin 2) ℤ,
      ¬ IsUnit L → IsLeftDivisor L S₁ → ¬ IsLeftCoprime A L :=
    (theorem2 hA hS₁ hAdet hS₁det).mpr
      ⟨Set.Subset.rfl, hspec_2700_210, Or.inr ⟨{3, 5}, by simp, hsdiff_eq.symm, 1, 0, -1, 1,
        by ext i j; fin_cases i <;> fin_cases j <;> decide⟩⟩
  have hω₂_eq : GCDMonoid.gcd (210 : ℤ)
      (GCDMonoid.gcd 67500 (GCDMonoid.lcm 2 450 *
        ((P_B * (1 : GL (Fin 2) ℤ)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0)) = 30 := by
    have hτ10 :
        ((P_B * (1 : GL (Fin 2) ℤ)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 3 := by
      simp [P_B, mkLowerUni_val]
    rw [hτ10]; decide
  have hno_α₁ : ∀ r : ℤ, Irreducible r →
      r ∣ GCDMonoid.gcd (210 : ℤ)
        (GCDMonoid.gcd 67500 (GCDMonoid.lcm 2 450 *
          ((P_B * (1 : GL (Fin 2) ℤ)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0)) →
      r ∣ 2 → ¬ (r ∣ T.det) := by
    rw [hω₂_eq]
    intro r hr_irr _ hr2 hrT
    have hTdet : T.det = 5625 := by decide
    rw [hTdet] at hrT
    exact hr_irr.not_isUnit ((by decide : IsCoprime (2 : ℤ) 5625).isUnit_of_dvd' hr2 hrT)
  have hno_α₁' : ∀ r : ℤ, Irreducible r →
      r ∣ GCDMonoid.gcd (210 : ℤ)
        (GCDMonoid.gcd 67500 (GCDMonoid.lcm 2 450 *
          ((P_B * (1 : GL (Fin 2) ℤ)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0)) →
      r ∣ 2 → ¬ (r ∣ T₁.det) := by
    rw [hω₂_eq]
    intro r hr_irr _ hr2 hrT₁
    have hT₁det : T₁.det = 5625 := by decide
    rw [hT₁det] at hrT₁
    exact hr_irr.not_isUnit ((by decide : IsCoprime (2 : ℤ) 5625).isUnit_of_dvd' hr2 hrT₁)
  have hdiv_τ_common : ∀ {M : Matrix (Fin 2) (Fin 2) ℤ}, M.det = 5625 →
      ∀ r : ℤ, Irreducible r → r ∣ (30 : ℤ) → ¬ (r ∣ 2) → r ∣ M.det →
      (r ∣ (3 : ℤ) ∧ ¬ (r * 2700 ∣ 67500)) ∨
        (¬ (r ∣ (3 : ℤ)) ∧ ∃ u : ℕ, r ^ u ∣ (450 : ℤ) ∧ ¬ (r ^ (u + 1) ∣ (450 : ℤ)) ∧
          r ^ u ∣ (2700 : ℤ)) := by
    intro M hMdet r hr_irr hr30 _ hrM
    rw [hMdet] at hrM
    have hr_g : r ∣ GCDMonoid.gcd (30 : ℤ) 5625 := dvd_gcd hr30 hrM
    have hg15 : GCDMonoid.gcd (30 : ℤ) 5625 = 15 := by decide
    rw [hg15] at hr_g
    have hr_prime : Prime r := prime_of_irreducible_of_isBezout_ex hr_irr
    have hr_g' : r ∣ (3 : ℤ) * 5 := by simpa using hr_g
    rcases hr_prime.dvd_or_dvd hr_g' with hr3 | hr5
    · refine Or.inl ⟨hr3, fun h => ?_⟩
      obtain ⟨k, hk⟩ := hr3
      rcases h3_irr.isUnit_or_isUnit hk with hu | hu
      · exact hr_irr.not_isUnit hu
      · have hassoc : Associated r 3 := ⟨hu.unit, hk.symm⟩
        have h3dvd : (3 : ℤ) * 2700 ∣ 67500 := (hassoc.symm.mul_right 2700).dvd.trans h
        omega
    · refine Or.inr ⟨fun hr3 => hr_irr.not_isUnit
        ((by decide : IsCoprime (5 : ℤ) 3).isUnit_of_dvd' hr5 hr3), 2, ?_, ?_, ?_⟩
      · exact (pow_dvd_pow_of_dvd hr5 2).trans (by decide : (5 : ℤ) ^ 2 ∣ 450)
      · intro h5cube
        obtain ⟨k, hk⟩ := hr5
        rcases h5_irr.isUnit_or_isUnit hk with hu | hu
        · exact hr_irr.not_isUnit hu
        · have hassoc : Associated r 5 := ⟨hu.unit, hk.symm⟩
          have h125 : (5 : ℤ) ^ 3 ∣ 450 := (pow_dvd_pow_of_dvd hassoc.symm.dvd 3).trans h5cube
          omega
      · exact (pow_dvd_pow_of_dvd hr5 2).trans (by decide : (5 : ℤ) ^ 2 ∣ 2700)
  have hτ10_eq :
      ((P_B * (1 : GL (Fin 2) ℤ)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 3 := by
    simp [P_B, mkLowerUni_val]
  have hdecomp : IsLeftAdequateDecomp B A S T := by
    refine isLeftAdequateDecomp_of_invariant_conditions hA hB hS hAdet hBdet hBST
      hS_cond1 hno_α₁ ?_
    rw [hω₂_eq, hτ10_eq]
    exact hdiv_τ_common (by decide)
  have hdecomp₁ : IsLeftAdequateDecomp B A S₁ T₁ := by
    refine isLeftAdequateDecomp_of_invariant_conditions hA hB hS₁ hAdet hBdet hBS₁T₁
      hS₁_cond1 hno_α₁' ?_
    rw [hω₂_eq, hτ10_eq]
    exact hdiv_τ_common (by decide)
  have hnot_assoc : ¬ IsStrongRightAssociate S S₁ := by
    rw [isStrongRightAssociate_def]
    rintro ⟨U, hU⟩
    have h00 := congr_fun (congr_fun hU 0) 0
    have h10 := congr_fun (congr_fun hU 1) 0
    simp only [S, S₁, Φ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true] at h00 h10
    norm_num at h00 h10
    omega
  exact ⟨hAdet, hBdet, h_gcd_all, hBST, hBS₁T₁,
    hdecomp, (isLeftAdequatePart_def B A S).mpr ⟨T, hdecomp⟩,
    hdecomp₁, (isLeftAdequatePart_def B A S₁).mpr ⟨T₁, hdecomp₁⟩,
    hnot_assoc⟩

end ExampleTwo

/-! ### 3. Section 4, Example 3: Gatalevych adequacy comparison and coset instability -/

section ExampleThree

/-- Section 4, Example 3 (cofactor correction): For $S = \mathrm{diag}(1, d)$ and
$S_1 = \begin{pmatrix} 1 & 0 \\ d^3 + d & d^3 \end{pmatrix}$, the exact right cofactor $C$
satisfying $S_1 = S C$ is $\begin{pmatrix} 1 & 0 \\ d^2 + 1 & d^2 \end{pmatrix}$, whereas the
printed matrix $\begin{pmatrix} 1 & 0 \\ 1 & d^2 \end{pmatrix}$ differs whenever $d^3 \ne 0$. -/
theorem erratum_example3_cofactor {R : Type*} [CommRing R] (d : R) :
    let S : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![1, d]
    let S₁ : Matrix (Fin 2) (Fin 2) R := !![1, 0; d ^ 3 + d, d ^ 3]
    S₁ = S * !![1, 0; d ^ 2 + 1, d ^ 2] ∧
      (d ^ 3 ≠ 0 → S₁ ≠ S * !![1, 0; 1, d ^ 2]) := by
  intro S S₁
  refine ⟨?_, fun hd3 h => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S, S₁] <;> ring
  · have h10 := congr_fun (congr_fun h 1) 0
    simp only [S, S₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, mul_one,
      one_ne_zero, ite_false, zero_add] at h10
    exact hd3 (by linear_combination h10)

/-- Section 4, Example 3: For pairwise coprime normalized irreducible elements $a, d, c$ of a
commutative PID $R$, with $A = \mathrm{diag}(a, a^2 d c)$ and
$B = \begin{pmatrix} 1 & 0 \\ d & d^3 c^2 \end{pmatrix}$:
1. Both $B = S T$ (with $S = \mathrm{diag}(1, d)$) and $B = S_1 T_1$ (with
   $S_1 = \begin{pmatrix} 1 & 0 \\ d^3 + d & d^3 \end{pmatrix}$) are Gatalevych left-adequate
   decompositions of $B$ with respect to $A$, even though $S$ is a strict left divisor of $S_1$
   ($\mathrm{IsLeftDivisor}\ S\ S_1$ and $\neg\,\mathrm{IsStrongRightAssociate}\ S\ S_1$).
2. $S$ fails Bovdi–Shchedryk left adequacy ($\neg\,\mathrm{IsLeftAdequatePart}\ B\ A\ S$).
3. Multiplying $S$ and $S_1$ on the right by $U = \begin{pmatrix} 1 & 0 \\ 1 - d & 1 \end{pmatrix}$
   and $V = \begin{pmatrix} 1 & 0 \\ -1 & 1 \end{pmatrix}$ in $\mathrm{GL}_2(R)$ produces
   decompositions $B = (S U)(U^{-1} T) = (S_1 V)(V^{-1} T_1)$ whose complementary factors
   $T' = U^{-1} T$ and $T_1' = V^{-1} T_1$ are no longer left coprime to $A$. -/
theorem example3 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [StrongNormalizationMonoid R]
    {a d c : R}
    (ha_norm : a ∈ nonAssocSet R) (ha_irr : Irreducible a)
    (hd_norm : d ∈ nonAssocSet R) (hd_irr : Irreducible d)
    (hc_norm : c ∈ nonAssocSet R) (hc_irr : Irreducible c)
    (had : IsCoprime a d) (hac : IsCoprime a c) :
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![a, a ^ 2 * d * c]
    let B : Matrix (Fin 2) (Fin 2) R := !![1, 0; d, d ^ 3 * c ^ 2]
    let A₁ : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![a, a ^ 2 * c]
    let S : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![1, d]
    let T : Matrix (Fin 2) (Fin 2) R := !![1, 0; 1, 1] * Matrix.diagonal ![1, d ^ 2 * c ^ 2]
    let S₁ : Matrix (Fin 2) (Fin 2) R := !![1, 0; d ^ 3 + d, d ^ 3]
    let T₁ : Matrix (Fin 2) (Fin 2) R := !![1, 0; -1, c ^ 2]
    let U : GL (Fin 2) R :=
      ⟨!![1, 0; 1 - d, 1], !![1, 0; -(1 - d), 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let V : GL (Fin 2) R :=
      ⟨!![1, 0; -1, 1], !![1, 0; 1, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    A = S * A₁ ∧
      B = S * T ∧
      IsLeftCoprime A T ∧
      IsGatalevychLeftAdequateDecomp B A S T ∧
      IsGatalevychLeftAdequateTo B A ∧
      ¬ IsLeftAdequatePart B A S ∧
      B = S₁ * T₁ ∧
      IsLeftCoprime A T₁ ∧
      IsGatalevychLeftAdequateDecomp B A S₁ T₁ ∧
      IsLeftDivisor S S₁ ∧
      ¬ IsStrongRightAssociate S S₁ ∧
      B = (S * U.1) * (U⁻¹.1 * T) ∧
      B = (S₁ * V.1) * (V⁻¹.1 * T₁) ∧
      U⁻¹.1 * T = !![1, 0; d, 1] * Matrix.diagonal ![1, d ^ 2 * c ^ 2] ∧
      V⁻¹.1 * T₁ = Matrix.diagonal ![1, c ^ 2] ∧
      ¬ IsLeftCoprime A (U⁻¹.1 * T) ∧
      ¬ IsLeftCoprime A (V⁻¹.1 * T₁) := by
  intro A B A₁ S T S₁ T₁ U V
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  have ha_ne : a ≠ 0 := ha_irr.ne_zero
  have hd_ne : d ≠ 0 := hd_irr.ne_zero
  have hc_ne : c ≠ 0 := hc_irr.ne_zero
  have hAdet : A.det ≠ 0 := by
    simp only [A, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact mul_ne_zero ha_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha_ne) hd_ne) hc_ne)
  have hTdet : T.det ≠ 0 := by
    simp only [T, diagonal_fin_two, Matrix.det_mul, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      sub_zero]
    exact mul_ne_zero (pow_ne_zero 2 hd_ne) (pow_ne_zero 2 hc_ne)
  have hT₁det : T₁.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [T₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      sub_zero]
    exact pow_ne_zero 2 hc_ne
  have hnorm_a2 : a ^ 2 ∈ nonAssocSet R := by rw [sq]; exact mul_mem_nonAssocSet ha_norm ha_norm
  have hnorm_d2 : d ^ 2 ∈ nonAssocSet R := by rw [sq]; exact mul_mem_nonAssocSet hd_norm hd_norm
  have hnorm_d3 : d ^ 3 ∈ nonAssocSet R := by
    rw [pow_succ]; exact mul_mem_nonAssocSet hnorm_d2 hd_norm
  have hnorm_c2 : c ^ 2 ∈ nonAssocSet R := by rw [sq]; exact mul_mem_nonAssocSet hc_norm hc_norm
  have hA : IsSmithTransform A 1 1 a (a ^ 2 * d * c) :=
    (isSmithTransform_def A 1 1 _ _).mpr ⟨by simp [A], ⟨a * d * c, by ring⟩, ha_norm,
      mul_mem_nonAssocSet (mul_mem_nonAssocSet hnorm_a2 hd_norm) hc_norm⟩
  let P_T : GL (Fin 2) R := mkLowerUni (-1)
  have hT : IsSmithTransform T P_T 1 1 (d ^ 2 * c ^ 2) :=
    (isSmithTransform_def T P_T 1 _ _).mpr ⟨by
        simp only [T, P_T, mkLowerUni_inv_val, inv_one, Units.val_one, mul_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp,
      one_dvd _, one_mem_nonAssocSet R, mul_mem_nonAssocSet hnorm_d2 hnorm_c2⟩
  let P_S₁ : GL (Fin 2) R := mkLowerUni (-d)
  let Q_S₁ : GL (Fin 2) R := mkLowerUni (-1)
  have hS₁ : IsSmithTransform S₁ P_S₁ Q_S₁ 1 (d ^ 3) :=
    (isSmithTransform_def S₁ P_S₁ Q_S₁ _ _).mpr ⟨by
        simp only [S₁, P_S₁, Q_S₁, mkLowerUni_inv_val, diagonal_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp; ring,
      one_dvd _, one_mem_nonAssocSet R, hnorm_d3⟩
  let P_T₁ : GL (Fin 2) R := mkLowerUni 1
  have hT₁ : IsSmithTransform T₁ P_T₁ 1 1 (c ^ 2) :=
    (isSmithTransform_def T₁ P_T₁ 1 _ _).mpr ⟨by
        simp only [T₁, P_T₁, mkLowerUni_inv_val, inv_one, Units.val_one, mul_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp,
      one_dvd _, one_mem_nonAssocSet R, hnorm_c2⟩
  have hASA₁ : A = S * A₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, S, A₁]; ring
  have hBST : B = S * T := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, S, T, diagonal_fin_two]; ring
  have hBS₁T₁ : B = S₁ * T₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, S₁, T₁]
  have hcop_AT : IsLeftCoprime A T := by
    have hcop_iff := fact1_part2 (isElementaryDivisorRing_of_isPrincipalIdealRing R)
      hA hT hAdet hTdet
    dsimp only at hcop_iff
    rw [hcop_iff]
    have hτ10 :
        ((P_T * (1 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = -1 := by
      simp [P_T, mkLowerUni_val]
    have hlcm : GCDMonoid.lcm a (1 : R) = a :=
      eq_of_associated_of_mem_nonAssocSet
        (associated_of_dvd_dvd (lcm_dvd dvd_rfl (one_dvd a)) (dvd_lcm_left a 1))
        (lcm_mem_nonAssocSet a 1) ha_norm
    rw [hτ10, hlcm, mul_neg_one]
    have hcop_dc_a : IsCoprime (d ^ 2 * c ^ 2) (-a) :=
      ((had.symm.pow_left).mul_left (hac.symm.pow_left)).neg_right
    have hg_unit :
        IsUnit (GCDMonoid.gcd (a ^ 2 * d * c) (GCDMonoid.gcd (d ^ 2 * c ^ 2) (-a))) := by
      rw [gcd_isUnit_iff_isRelPrime]
      intro p hp1 hp2
      exact hcop_dc_a.isUnit_of_dvd'
        (hp2.trans (GCDMonoid.gcd_dvd_left _ _)) (hp2.trans (GCDMonoid.gcd_dvd_right _ _))
    exact eq_of_associated_of_mem_nonAssocSet (associated_one_iff_isUnit.mpr hg_unit)
      (gcd_mem_nonAssocSet _ _) (one_mem_nonAssocSet R)
  have hcop_AT₁ : IsLeftCoprime A T₁ := by
    have hcop_iff := fact1_part2 (isElementaryDivisorRing_of_isPrincipalIdealRing R)
      hA hT₁ hAdet hT₁det
    dsimp only at hcop_iff
    rw [hcop_iff]
    have hτ10 :
        ((P_T₁ * (1 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
      simp [P_T₁, mkLowerUni_val]
    have hlcm : GCDMonoid.lcm a (1 : R) = a :=
      eq_of_associated_of_mem_nonAssocSet
        (associated_of_dvd_dvd (lcm_dvd dvd_rfl (one_dvd a)) (dvd_lcm_left a 1))
        (lcm_mem_nonAssocSet a 1) ha_norm
    rw [hτ10, hlcm, mul_one]
    have hcop_c2_a : IsCoprime (c ^ 2) a := hac.symm.pow_left
    have hg_unit :
        IsUnit (GCDMonoid.gcd (a ^ 2 * d * c) (GCDMonoid.gcd (c ^ 2) a)) := by
      rw [gcd_isUnit_iff_isRelPrime]
      intro p hp1 hp2
      exact hcop_c2_a.isUnit_of_dvd'
        (hp2.trans (GCDMonoid.gcd_dvd_left _ _)) (hp2.trans (GCDMonoid.gcd_dvd_right _ _))
    exact eq_of_associated_of_mem_nonAssocSet (associated_one_iff_isUnit.mpr hg_unit)
      (gcd_mem_nonAssocSet _ _) (one_mem_nonAssocSet R)
  have hS_meet : ∀ L : Matrix (Fin 2) (Fin 2) R,
      ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L := by
    intro L hL_nu hLS hAL
    have hAL_div : IsLeftDivisor L A := hLS.trans ((isLeftDivisor_def S A).mpr ⟨A₁, hASA₁⟩)
    have hLcd : IsLeftCommonDivisor L A L :=
      (isLeftCommonDivisor_def L A L).mpr ⟨hAL_div, isLeftDivisor_refl L⟩
    exact hL_nu ((isLeftCoprime_def A L).mp hAL L hLcd)
  have hS₁det : S₁.det ≠ 0 := by
    have : S₁.det = d ^ 3 := by rw [Matrix.det_fin_two]; simp [S₁]
    rw [this]; exact pow_ne_zero 3 hd_ne
  have hS₁_meet : ∀ L : Matrix (Fin 2) (Fin 2) R,
      ¬ IsUnit L → IsLeftDivisor L S₁ → ¬ IsLeftCoprime A L := by
    refine (theorem2 hA hS₁ hAdet hS₁det).mpr ?_
    refine ⟨elemSpectrum_subset_of_dvd (one_dvd a),
      elemSpectrum_subset_iff_irreducible_dvd.mpr fun p hp hp_d3 =>
        ((prime_of_irreducible_of_isBezout_ex hp).dvd_of_dvd_pow hp_d3).trans ⟨a ^ 2 * c, by ring⟩,
      Or.inr ⟨{d}, by simp, ?_, 1, 0, -1, 1, ?_⟩⟩
    · ext q
      simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_sdiff, mem_elemSpectrum_iff]
      constructor
      · intro hqd_eq
        rw [hqd_eq]
        refine ⟨⟨hd_norm, Or.inr ⟨hd_irr, ⟨d ^ 2, by ring⟩⟩⟩, ?_⟩
        rintro ⟨_, h1 | ⟨_, hda⟩⟩
        · exact hd_irr.not_isUnit (h1 ▸ isUnit_one)
        · exact hd_irr.not_isUnit (had.symm.isUnit_of_dvd' dvd_rfl hda)
      · rintro ⟨⟨hqn, rfl | ⟨hqi, hqd3⟩⟩, hnot⟩
        · exact (hnot ⟨one_mem_nonAssocSet R, Or.inl rfl⟩).elim
        · have hqd : q ∣ d := (prime_of_irreducible_of_isBezout_ex hqi).dvd_of_dvd_pow hqd3
          obtain ⟨k, hk⟩ := hqd
          rcases hd_irr.isUnit_or_isUnit hk with hu | hu
          · exact (hqi.not_isUnit hu).elim
          · exact eq_of_associated_of_mem_nonAssocSet ⟨hu.unit, hk.symm⟩ hqn hd_norm
    · simp only [Finset.prod_singleton, P_S₁, mkLowerUni_val, Units.val_one, mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp
  have hgat : IsGatalevychLeftAdequateDecomp B A S T :=
    matrix_isGatalevychLeftAdequateDecomp_iff.mpr ⟨hBST, hcop_AT, hS_meet⟩
  have hgat₁ : IsGatalevychLeftAdequateDecomp B A S₁ T₁ :=
    matrix_isGatalevychLeftAdequateDecomp_iff.mpr ⟨hBS₁T₁, hcop_AT₁, hS₁_meet⟩
  have hnot_bovdi : ¬ IsLeftAdequatePart B A S := by
    rw [isLeftAdequatePart_def]
    rintro ⟨T', hdecomp'⟩
    rcases matrix_isLeftAdequateDecomp_iff.mp hdecomp' with ⟨hBT', _, hcond2⟩
    have hT'_eq : T' = T :=
      matrix_isLeftRegular_of_det_ne_zero (by
        have : S.det = d := by simp [S, Matrix.det_diagonal, Fin.prod_univ_two]
        rw [this]; exact hd_ne) (hBT'.symm.trans hBST)
    subst hT'_eq
    let t' : Matrix (Fin 2) (Fin 2) R := !![1, 0; 1, d ^ 2]
    have ht'_nu : ¬ IsUnit t' := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : t'.det = d ^ 2 := by rw [Matrix.det_fin_two]; simp [t']
      rw [hdet]
      exact fun hu => hd_irr.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self d (by decide)) hu)
    have ht'_div : IsLeftDivisor t' T := by
      refine (isLeftDivisor_def t' T).mpr ⟨Matrix.diagonal ![1, c ^ 2], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [t', T, diagonal_fin_two]
    obtain ⟨P, hP_nu, hP_div, hP_cop⟩ := hcond2 t' ht'_nu ht'_div
    have hSt'_eq : S * t' = S₁ * !![1, 0; -1, 1] := by
      ext i j
      simp only [S, t', S₁, diagonal_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      fin_cases i <;> fin_cases j <;> simp; ring
    have hP_div_S₁ : IsLeftDivisor P S₁ := by
      rcases (isLeftDivisor_def P (S * t')).mp hP_div with ⟨Q, hQ⟩
      refine (isLeftDivisor_def P S₁).mpr ⟨Q * !![1, 0; 1, 1], ?_⟩
      calc S₁ = (S₁ * !![1, 0; -1, 1]) * !![1, 0; 1, 1] := by
              ext i j
              simp only [S₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one]
              fin_cases i <;> fin_cases j <;> simp; ring
        _ = (S * t') * !![1, 0; 1, 1] := by rw [← hSt'_eq]
        _ = P * (Q * !![1, 0; 1, 1]) := by rw [hQ, Matrix.mul_assoc]
    exact hS₁_meet P hP_nu hP_div_S₁ hP_cop
  have hS_div_S₁ : IsLeftDivisor S S₁ :=
    (isLeftDivisor_def S S₁).mpr ⟨!![1, 0; d ^ 2 + 1, d ^ 2], (erratum_example3_cofactor d).1⟩
  have hS_not_assoc_S₁ : ¬ IsStrongRightAssociate S S₁ := by
    rw [isStrongRightAssociate_def]
    rintro ⟨W, hW⟩
    have h01 := congr_fun (congr_fun hW 0) 1
    have h11 := congr_fun (congr_fun hW 1) 1
    simp only [S, S₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true] at h01 h11
    simp only [zero_ne_one, ite_false, zero_mul, add_zero] at h01
    have hw01 : W.1 0 1 = 0 := by linear_combination -h01
    have hd_eq : d * 1 = d * (d ^ 2 * W.1 1 1) := by
      calc d * 1 = d := mul_one d
        _ = (d ^ 3 + d) * W.1 0 1 + d ^ 3 * W.1 1 1 := h11
        _ = d * (d ^ 2 * W.1 1 1) := by rw [hw01]; ring
    have hd_dvd_one : d ∣ 1 := by
      refine ⟨d * W.1 1 1, ?_⟩
      calc 1 = d ^ 2 * W.1 1 1 := mul_left_cancel₀ hd_ne hd_eq
        _ = d * (d * W.1 1 1) := by ring
    exact hd_irr.not_isUnit (isUnit_of_dvd_one hd_dvd_one)
  have hB_U : B = (S * U.1) * (U⁻¹.1 * T) := by
    calc B = S * T := hBST
      _ = S * ((U * U⁻¹ : GL (Fin 2) R).1 * T) := by simp
      _ = (S * U.1) * (U⁻¹.1 * T) := by simp [Matrix.mul_assoc]
  have hB_V : B = (S₁ * V.1) * (V⁻¹.1 * T₁) := by
    calc B = S₁ * T₁ := hBS₁T₁
      _ = S₁ * ((V * V⁻¹ : GL (Fin 2) R).1 * T₁) := by simp
      _ = (S₁ * V.1) * (V⁻¹.1 * T₁) := by simp [Matrix.mul_assoc]
  have hUinv : (U⁻¹.1 : Matrix (Fin 2) (Fin 2) R) = !![1, 0; -(1 - d), 1] := rfl
  have hVinv : (V⁻¹.1 : Matrix (Fin 2) (Fin 2) R) = !![1, 0; 1, 1] := rfl
  have hT'_eq : U⁻¹.1 * T = !![1, 0; d, 1] * Matrix.diagonal ![1, d ^ 2 * c ^ 2] := by
    rw [hUinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, diagonal_fin_two]
  have hT₁'_eq : V⁻¹.1 * T₁ = Matrix.diagonal ![1, c ^ 2] := by
    rw [hVinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [T₁]
  have hnot_cop_T' : ¬ IsLeftCoprime A (U⁻¹.1 * T) := by
    rw [isLeftCoprime_def]; push Not
    refine ⟨S,
      (isLeftCommonDivisor_def S A _).mpr ⟨(isLeftDivisor_def S A).mpr ⟨A₁, hASA₁⟩, ?_⟩, ?_⟩
    · rw [hT'_eq]
      refine (isLeftDivisor_def S _).mpr ⟨!![1, 0; 1, d * c ^ 2], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [S]; ring
    · rw [Matrix.isUnit_iff_isUnit_det]
      have : S.det = d := by simp [S, Matrix.det_diagonal, Fin.prod_univ_two]
      rw [this]; exact hd_irr.not_isUnit
  have hnot_cop_T₁' : ¬ IsLeftCoprime A (V⁻¹.1 * T₁) := by
    rw [isLeftCoprime_def]; push Not
    let C : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![1, c]
    refine ⟨C, (isLeftCommonDivisor_def C A _).mpr
      ⟨(isLeftDivisor_def C A).mpr ⟨Matrix.diagonal ![a, a ^ 2 * d], ?_⟩, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, C]; ring
    · rw [hT₁'_eq]
      refine (isLeftDivisor_def C _).mpr ⟨C, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [C]; ring
    · rw [Matrix.isUnit_iff_isUnit_det]
      have : C.det = c := by simp [C, Matrix.det_diagonal, Fin.prod_univ_two]
      rw [this]; exact hc_irr.not_isUnit
  exact ⟨hASA₁, hBST, hcop_AT, hgat,
    (isGatalevychLeftAdequateTo_def B A).mpr ⟨S, T, hgat⟩, hnot_bovdi,
    hBS₁T₁, hcop_AT₁, hgat₁,
    hS_div_S₁, hS_not_assoc_S₁,
    hB_U, hB_V, hT'_eq, hT₁'_eq, hnot_cop_T', hnot_cop_T₁'⟩

/-- Concrete integer instantiation of Section 4, Example 3 with $(a, d, c) = (2, 3, 5)$. -/
theorem example3_int :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![2, 60]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 3, 675]
    let S : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, 3]
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1] * Matrix.diagonal ![1, 225]
    let S₁ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 30, 27]
    let T₁ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 25]
    IsGatalevychLeftAdequateDecomp B A S T ∧
      ¬ IsLeftAdequatePart B A S ∧
      IsGatalevychLeftAdequateDecomp B A S₁ T₁ ∧
      IsLeftDivisor S S₁ ∧
      ¬ IsStrongRightAssociate S S₁ := by
  have h := example3 (a := (2 : ℤ)) (d := 3) (c := 5)
    (mem_nonAssocSet_int_iff.mpr (by decide)) (irreducible_int_of_natAbs_prime (by decide))
    (mem_nonAssocSet_int_iff.mpr (by decide)) (irreducible_int_of_natAbs_prime (by decide))
    (mem_nonAssocSet_int_iff.mpr (by decide)) (irreducible_int_of_natAbs_prime (by decide))
    (by decide) (by decide)
  norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Int.reducePow, Int.reduceMul,
    Int.reduceAdd] at h
  rcases h with ⟨_, _, _, hgat, _, hnot_bovdi, _, _, hgat₁, hdiv, hnot_assoc, _⟩
  exact ⟨hgat, hnot_bovdi, hgat₁, hdiv, hnot_assoc⟩

end ExampleThree

end Papers.arxiv_2209_01408
