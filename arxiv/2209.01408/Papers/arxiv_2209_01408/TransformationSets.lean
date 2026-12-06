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

public import Papers.arxiv_2209_01408.SmithNormalForm
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.LinearCombination

/-!
# Transformation Sets `LSet` and Left Divisibility / GCD Criteria

This module formalizes, in Lean with standard axioms, the transformation sets and $2 \times 2$
matrix divisibility and left greatest common divisor criteria for V. Bovdi and V. Shchedryk,
"Adequacy of nonsingular matrices over commutative principal ideal domains" (arXiv:2209.01408v2):

1. **Transformation sets $\mathbf{L}_{\alpha_1, \beta_2}$ (`LSet`) and canonical quotient
   `quotGCD`**: subgroup-stable sets of matrices in $\mathrm{GL}_2(R)$ whose $(2, 1)$-entry is
   divisible by $\beta_2 / (\beta_2, \alpha_1)$.
2. **Non-uniqueness bound (`property_two_two`)**, **left divisibility criteria (`fact2_dvd_mul`,
   `fact2`, `fact2_of_isElementaryDivisorRing`, `fact2_iff_exists_mul`)**, and **left divisor family
   (`fact3`, `fact3_of_isElementaryDivisorRing`, `fact3_snfPair`)** for $2 \times 2$ matrices with
   prescribed Smith normal form $\mathrm{diag}(\beta_1, \beta_2)$ over commutative Bézout /
   elementary divisor domains.
3. **Matrix factorization and divisibility helpers**: Bézout coprime lifting
   (`exists_coprime_dvd_add_mul`), $2 \times 2$ invertible matrix factorization
   (`exists_gl_mul_eq_of_gcd_dvd`), and universal divisor criteria
   (`mon_thm_five_three_all_divisors`, `mon_thm_five_three_diag_sq`).
4. **Left GCD invariant factors and coprimality criterion (`fact1_part1`, `fact1_part2`,
   `fact1`, `fact1_part1_snfPair`)**: explicit Smith normal form
   $\mathrm{diag}((\alpha_1, \beta_1), (\alpha_2, \beta_2, [\alpha_1, \beta_1]\tau_{21}))$ of
   $(A, B)_l$ for nonsingular $2 \times 2$ matrices over a commutative elementary divisor domain.
5. **Statement-discrepancy witness (`LSetLiteral`, `erratum_LSet_l12_counterexample_int`)**:
   counterexample on `Matrix (Fin 2) (Fin 2) ℤ` showing that coupling the $(2, 1)$-entry of
   $\mathbf{L}_{\alpha_1, \beta_2}$ to the $(1, 2)$-entry $l_{12}$ rather than an independent
   parameter $l_{21} \in R$ violates the "only if" direction of left divisibility.

## Main declarations

* `Papers.arxiv_2209_01408.quotGCD`, `Papers.arxiv_2209_01408.LSet`: canonical quotient
  $a / \gcd(a, b)$ and transformation set
  $\mathbf{L}_{\alpha_1, \beta_2} \subseteq \mathrm{GL}_2(R)$, with subgroup closure
  (`one_mem_LSet`, `mul_mem_LSet`, `inv_mem_LSet`).
* `Papers.arxiv_2209_01408.property_two_two`, `Papers.arxiv_2209_01408.fact2_dvd_mul`,
  `Papers.arxiv_2209_01408.fact2`, `Papers.arxiv_2209_01408.fact2_of_isElementaryDivisorRing`,
  `Papers.arxiv_2209_01408.fact2_iff_exists_mul`, `Papers.arxiv_2209_01408.fact3`,
  `Papers.arxiv_2209_01408.fact3_of_isElementaryDivisorRing`,
  `Papers.arxiv_2209_01408.fact3_snfPair`: left transforming matrix comparison, left divisibility
  criteria, and parameterization of left divisors with prescribed Smith normal form.
* `Papers.arxiv_2209_01408.mon_thm_five_three_all_divisors`,
  `Papers.arxiv_2209_01408.mon_thm_five_three_diag_sq`,
  `Papers.arxiv_2209_01408.exists_coprime_dvd_add_mul`,
  `Papers.arxiv_2209_01408.exists_gl_mul_eq_of_gcd_dvd`: divisibility and $\mathrm{GL}_2(R)$
  factorization lemmas used in the adequacy proofs.
* `Papers.arxiv_2209_01408.fact1_part1`, `Papers.arxiv_2209_01408.fact1_part2`,
  `Papers.arxiv_2209_01408.fact1`, `Papers.arxiv_2209_01408.fact1_part1_snfPair`: Smith normal
  form of $(A, B)_l$ and left coprimality characterization for nonsingular $2 \times 2$ matrices
  over a commutative elementary divisor domain (and `snfPair` specialization over a PID).
* `Papers.arxiv_2209_01408.LSetLiteral`,
  `Papers.arxiv_2209_01408.erratum_LSet_l12_counterexample_int`: literal $(1, 2)$-coupled set
  and integer counterexample.

## Source correspondence

* Section 2, Equation `(3)`: `quotGCD`, `LSet`, `LSetLiteral`.
* Section 2, Fact 1: `fact1_part1`, `fact1_part2`, `fact1`, `fact1_part1_snfPair`.
* Section 2, Fact 2: `fact2_dvd_mul`, `fact2`, `fact2_of_isElementaryDivisorRing`,
  `fact2_iff_exists_mul`.
* Section 2, Fact 3: `fact3`, `fact3_of_isElementaryDivisorRing`, `fact3_snfPair`.
* Section 2, auxiliary matrix divisibility and factorization properties cited from Shchedryk's
  monograph: `property_two_two`, `mon_thm_five_three_all_divisors`, `mon_thm_five_three_diag_sq`,
  `exists_coprime_dvd_add_mul`, `exists_gl_mul_eq_of_gcd_dvd`.
-/

public section

namespace Papers.arxiv_2209_01408

section TransformationSets

/-- Canonical quotient $a / \gcd(a, b)$ satisfying `GCDMonoid.gcd a b * quotGCD a b = a`. -/
noncomputable def quotGCD {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (a b : R) : R := by
  classical exact if a = 0 then 0 else Classical.choose (GCDMonoid.gcd_dvd_left a b)

theorem quotGCD_def {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (a b : R) :
    quotGCD a b =
      by classical exact if a = 0 then 0 else Classical.choose (GCDMonoid.gcd_dvd_left a b) := by
  unfold quotGCD; rfl

@[simp] theorem gcd_mul_quotGCD {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (a b : R) :
    GCDMonoid.gcd a b * quotGCD a b = a := by
  classical
  rw [quotGCD_def]; split_ifs with ha
  · simp [ha]
  · exact (Classical.choose_spec (GCDMonoid.gcd_dvd_left a b)).symm

@[simp] theorem quotGCD_zero_left {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (b : R) :
    quotGCD (0 : R) b = 0 := by
  classical rw [quotGCD_def]; simp

/-- The canonical quotient `quotGCD a b` divides $a$. -/
theorem quotGCD_dvd_left {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (a b : R) :
    quotGCD a b ∣ a := ⟨GCDMonoid.gcd a b, by rw [mul_comm, gcd_mul_quotGCD]⟩

/-- Over a commutative Bézout domain with normalized GCDs, if $a \ne 0$ or $b \ne 0$, then
`quotGCD a b` divides $x$ if and only if $a \mid x b$. -/
theorem quotGCD_dvd_iff_dvd_mul {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [NormalizedGCDMonoid R] {a b x : R} (hab : a ≠ 0 ∨ b ≠ 0) :
    quotGCD a b ∣ x ↔ a ∣ x * b := by
  have hg_ne : GCDMonoid.gcd a b ≠ 0 := fun h0 => by
    rcases hab with ha | hb
    · exact ha (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_left a b))
    · exact hb (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_right a b))
  constructor
  · rintro ⟨k, rfl⟩; obtain ⟨m, hm⟩ := GCDMonoid.gcd_dvd_right a b
    refine ⟨m * k, ?_⟩
    calc (quotGCD a b * k) * b = (quotGCD a b * k) * (GCDMonoid.gcd a b * m) := by
          nth_rw 2 [hm]
      _ = (GCDMonoid.gcd a b * quotGCD a b) * (m * k) := by ring
      _ = a * (m * k) := by rw [gcd_mul_quotGCD]
  · intro haxb; obtain ⟨u, v, huv⟩ := IsBezout.gcd_eq_sum a b
    obtain ⟨w, hw⟩ := IsBezout.associated_gcd_gcd R (x := a) (y := b)
    have hgx : a ∣ x * GCDMonoid.gcd a b := by
      have hsum : a ∣ x * (u * a + v * b) * (w : R) := by
        rw [show x * (u * a + v * b) * (w : R) =
            u * (w : R) * (x * a) + v * (w : R) * (x * b) by ring]
        exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left a x) _) (dvd_mul_of_dvd_right haxb _)
      have hw' : (u * a + v * b) * (w : R) = GCDMonoid.gcd a b := by rw [huv]; exact hw
      rwa [mul_assoc x (u * a + v * b) (w : R), hw'] at hsum
    obtain ⟨k, hk⟩ := hgx; refine ⟨k, mul_left_cancel₀ hg_ne ?_⟩
    calc GCDMonoid.gcd a b * x = x * GCDMonoid.gcd a b := mul_comm _ _
      _ = a * k := hk
      _ = GCDMonoid.gcd a b * (quotGCD a b * k) := by rw [← mul_assoc, gcd_mul_quotGCD]

/-- The transformation set $\mathbf{L}_{\alpha_1, \beta_2} \subseteq \mathrm{GL}_2(R)$ consisting
of matrices whose $(2, 1)$-entry is divisible by $\beta_2 / (\beta_2, \alpha_1)$. -/
def LSet {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (α₁ β₂ : R) : Set (GL (Fin 2) R) :=
  {L : GL (Fin 2) R | quotGCD β₂ α₁ ∣ (L : Matrix (Fin 2) (Fin 2) R) 1 0}

theorem LSet_def {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (α₁ β₂ : R) :
    LSet α₁ β₂ = {L : GL (Fin 2) R | quotGCD β₂ α₁ ∣ (L : Matrix (Fin 2) (Fin 2) R) 1 0} := by
  unfold LSet; rfl

@[simp, grind =]
theorem mem_LSet_iff {R : Type*} [CommRing R] [NormalizedGCDMonoid R]
    {α₁ β₂ : R} {L : GL (Fin 2) R} :
    L ∈ LSet α₁ β₂ ↔ quotGCD β₂ α₁ ∣ (L : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  rw [LSet_def]; rfl

/-- Over a commutative Bézout domain with normalized GCDs, if $\beta_2 \ne 0$ or $\alpha_1 \ne 0$,
then $L \in \mathbf{L}_{\alpha_1, \beta_2}$ if and only if $\beta_2 \mid L_{1,0} \alpha_1$. -/
theorem mem_LSet_iff_dvd_mul {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [NormalizedGCDMonoid R] {α₁ β₂ : R} (h : β₂ ≠ 0 ∨ α₁ ≠ 0) {L : GL (Fin 2) R} :
    L ∈ LSet α₁ β₂ ↔ β₂ ∣ (L : Matrix (Fin 2) (Fin 2) R) 1 0 * α₁ := by
  rw [mem_LSet_iff]; exact quotGCD_dvd_iff_dvd_mul h

/-- The identity matrix $1 \in \mathrm{GL}_2(R)$ belongs to `LSet α₁ β₂`. -/
theorem one_mem_LSet {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (α₁ β₂ : R) :
    (1 : GL (Fin 2) R) ∈ LSet α₁ β₂ := by rw [mem_LSet_iff]; simp

/-- The transformation set `LSet α₁ β₂` is closed under multiplication in $\mathrm{GL}_2(R)$. -/
theorem mul_mem_LSet {R : Type*} [CommRing R] [NormalizedGCDMonoid R] {α₁ β₂ : R}
    {L₁ L₂ : GL (Fin 2) R} (h₁ : L₁ ∈ LSet α₁ β₂) (h₂ : L₂ ∈ LSet α₁ β₂) :
    L₁ * L₂ ∈ LSet α₁ β₂ := by
  rw [mem_LSet_iff] at h₁ h₂ ⊢
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)

private lemma gl_fin_two_inv_eq_adjugate {R : Type*} [CommRing R] (L : GL (Fin 2) R) :
    (↑L⁻¹ : Matrix (Fin 2) (Fin 2) R) =
      (↑(Matrix.GeneralLinearGroup.det L)⁻¹ : R) • L.1.adjugate := by
  have h1 : (L.1.det) • (↑L⁻¹ : Matrix (Fin 2) (Fin 2) R) = L.1.adjugate := by
    have hmul := congrArg (fun M => (↑L⁻¹ : Matrix (Fin 2) (Fin 2) R) * M) (Matrix.mul_adjugate L.1)
    simpa [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] using hmul.symm
  rw [← h1, smul_smul]
  have hunit : (↑(Matrix.GeneralLinearGroup.det L)⁻¹ : R) * L.1.det = 1 := by
    rw [show L.1.det = (Matrix.GeneralLinearGroup.det L : R) from rfl, Units.inv_mul]
  rw [hunit, one_smul]

/-- The transformation set `LSet α₁ β₂` is closed under inversion in $\mathrm{GL}_2(R)$. -/
theorem inv_mem_LSet {R : Type*} [CommRing R] [NormalizedGCDMonoid R] {α₁ β₂ : R}
    {L : GL (Fin 2) R} (h : L ∈ LSet α₁ β₂) : L⁻¹ ∈ LSet α₁ β₂ := by
  rw [mem_LSet_iff] at h ⊢
  rw [gl_fin_two_inv_eq_adjugate L, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact dvd_mul_of_dvd_right h.neg_right _

/-- If $P, Q$ and $P', Q'$ both realize the $2 \times 2$ Smith transformation of $A$ with
invariant factors $\alpha_1, \alpha_2$ and $\alpha_1 \ne 0$, then $(P' P^{-1})_{1,0}$ is a
multiple of $\alpha_2 / \alpha_1$. -/
theorem property_two_two {R : Type*} [CommRing R] [IsDomain R] [NormalizationMonoid R]
    {A : Matrix (Fin 2) (Fin 2) R} {P Q P' Q' : GL (Fin 2) R} {α₁ α₂ : R}
    (h1 : IsSmithTransform A P Q α₁ α₂) (h2 : IsSmithTransform A P' Q' α₁ α₂) (hα₁ : α₁ ≠ 0) :
    ∃ (f₂₁ q : R), α₂ = α₁ * q ∧
      ((P' * P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = q * f₂₁ := by
  obtain ⟨q, hq⟩ := (isSmithTransform_iff.mp h1).2.1
  have heq : (P' * P⁻¹).1 * Matrix.diagonal ![α₁, α₂] =
      Matrix.diagonal ![α₁, α₂] * (Q'⁻¹ * Q).1 := by
    calc (P' * P⁻¹).1 * Matrix.diagonal ![α₁, α₂]
        = P'.1 * (P⁻¹.1 * Matrix.diagonal ![α₁, α₂] * Q⁻¹.1) * Q.1 := by
          simp only [Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_right]
      _ = P'.1 * A * Q.1 := by rw [← (isSmithTransform_def A P Q α₁ α₂ |>.mp h1).1]
      _ = P'.1 * (P'⁻¹.1 * Matrix.diagonal ![α₁, α₂] * Q'⁻¹.1) * Q.1 := by
          rw [← (isSmithTransform_def A P' Q' α₁ α₂ |>.mp h2).1]
      _ = Matrix.diagonal ![α₁, α₂] * (Q'⁻¹ * Q).1 := by
          simp only [Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 0) heq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h10
  rw [hq] at h10
  refine ⟨(Q'⁻¹ * Q : GL (Fin 2) R).1 1 0, q, hq, mul_right_cancel₀ hα₁ (by
    calc (P' * P⁻¹).1 1 0 * α₁ = (α₁ * q) * (Q'⁻¹ * Q).1 1 0 := h10
      _ = (q * (Q'⁻¹ * Q).1 1 0) * α₁ := by ring)⟩

/-- Left divisibility criterion over any commutative ring with normalization: under Smith
transformations $A = P_A^{-1} \mathrm{diag}(\alpha_1, \alpha_2) Q_A^{-1}$ and
$B = P_B^{-1} \mathrm{diag}(\beta_1, \beta_2) Q_B^{-1}$, $B$ is a left divisor of $A$ if and only
if $\beta_1 \mid \alpha_1$, $\beta_2 \mid \alpha_2$, and
$\beta_2 \mid (P_B P_A^{-1})_{2,1} \alpha_1$. -/
theorem fact2_dvd_mul {R : Type*} [CommRing R] [NormalizationMonoid R]
    {A B : Matrix (Fin 2) (Fin 2) R} {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂) :
    IsLeftDivisor B A ↔
      β₁ ∣ α₁ ∧ β₂ ∣ α₂ ∧
      β₂ ∣ ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 * α₁ := by
  have hA_eq := (isSmithTransform_def A P_A Q_A α₁ α₂ |>.mp hA).1
  have hB_eq := (isSmithTransform_def B P_B Q_B β₁ β₂ |>.mp hB).1
  have hα := (isSmithTransform_def A P_A Q_A α₁ α₂ |>.mp hA).2.1
  have hβ := (isSmithTransform_def B P_B Q_B β₁ β₂ |>.mp hB).2.1
  let L : GL (Fin 2) R := P_B * P_A⁻¹
  have hdiv_iff : IsLeftDivisor B A ↔
      β₁ ∣ L.1 0 0 * α₁ ∧ β₁ ∣ L.1 0 1 * α₂ ∧ β₂ ∣ L.1 1 0 * α₁ ∧ β₂ ∣ L.1 1 1 * α₂ := by
    rw [isLeftDivisor_def]
    constructor
    · rintro ⟨C, hC⟩; let M : Matrix (Fin 2) (Fin 2) R := Q_B⁻¹.1 * C * Q_A.1
      have hM : L.1 * Matrix.diagonal ![α₁, α₂] = Matrix.diagonal ![β₁, β₂] * M := by
        calc L.1 * Matrix.diagonal ![α₁, α₂]
            = P_B.1 * (P_A⁻¹.1 * Matrix.diagonal ![α₁, α₂] * Q_A⁻¹.1) * Q_A.1 := by
              simp only [L, Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_right]
          _ = P_B.1 * A * Q_A.1 := by rw [← hA_eq]
          _ = P_B.1 * (P_B⁻¹.1 * Matrix.diagonal ![β₁, β₂] * Q_B⁻¹.1 * C) * Q_A.1 := by
              rw [hC, hB_eq]
          _ = Matrix.diagonal ![β₁, β₂] * M := by
              simp only [M, Matrix.mul_assoc, Units.mul_inv_cancel_left]
      refine ⟨⟨M 0 0, ?_⟩, ⟨M 0 1, ?_⟩, ⟨M 1 0, ?_⟩, ⟨M 1 1, ?_⟩⟩
      · simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using
          congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 0 0) hM
      · simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using
          congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 0 1) hM
      · simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using
          congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 1 0) hM
      · simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using
          congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 1 1) hM
    · rintro ⟨⟨m00, hm00⟩, ⟨m01, hm01⟩, ⟨m10, hm10⟩, ⟨m11, hm11⟩⟩
      let M : Matrix (Fin 2) (Fin 2) R := !![m00, m01; m10, m11]
      refine ⟨Q_B.1 * M * Q_A⁻¹.1, ?_⟩
      have hM : L.1 * Matrix.diagonal ![α₁, α₂] = Matrix.diagonal ![β₁, β₂] * M := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, Matrix.mul_diagonal, Matrix.diagonal_mul, hm00, hm01, hm10, hm11]
      calc A = P_A⁻¹.1 * Matrix.diagonal ![α₁, α₂] * Q_A⁻¹.1 := hA_eq
        _ = P_B⁻¹.1 * (L.1 * Matrix.diagonal ![α₁, α₂]) * Q_A⁻¹.1 := by
            simp only [L, Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
        _ = P_B⁻¹.1 * (Matrix.diagonal ![β₁, β₂] * M) * Q_A⁻¹.1 := by rw [hM]
        _ = B * (Q_B.1 * M * Q_A⁻¹.1) := by
            rw [hB_eq]; simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
  rw [hdiv_iff]; constructor
  · rintro ⟨h00, _, h10, h11⟩
    obtain ⟨u, hu⟩ := Matrix.isUnits_det_units L
    have hdet_eq : L.1 0 0 * L.1 1 1 - L.1 0 1 * L.1 1 0 = (u : R) := by
      rw [hu, Matrix.det_fin_two]
    have hβα₁ : β₁ ∣ α₁ := Units.dvd_mul_left.mp (by
      rw [← hdet_eq, show (L.1 0 0 * L.1 1 1 - L.1 0 1 * L.1 1 0) * α₁ =
          L.1 1 1 * (L.1 0 0 * α₁) - L.1 0 1 * (L.1 1 0 * α₁) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right h00 _) (dvd_mul_of_dvd_right (hβ.trans h10) _))
    have hβα₂ : β₂ ∣ α₂ := Units.dvd_mul_left.mp (by
      rw [← hdet_eq, show (L.1 0 0 * L.1 1 1 - L.1 0 1 * L.1 1 0) * α₂ =
          L.1 0 0 * (L.1 1 1 * α₂) - L.1 0 1 * (L.1 1 0 * α₂) by ring]
      obtain ⟨k, hk⟩ := hα
      exact dvd_sub (dvd_mul_of_dvd_right h11 _)
        (dvd_mul_of_dvd_right (by rw [hk, ← mul_assoc]; exact dvd_mul_of_dvd_left h10 k) _))
    exact ⟨hβα₁, hβα₂, h10⟩
  · rintro ⟨h1, h2, hL⟩
    exact ⟨dvd_mul_of_dvd_right h1 _, dvd_mul_of_dvd_right (hβ.trans h2) _,
      hL, dvd_mul_of_dvd_right h2 _⟩

/-- Left divisibility criterion for $2 \times 2$ matrices over a commutative Bézout domain with
normalized GCDs: under Smith transformations
$A = P_A^{-1} \mathrm{diag}(\alpha_1, \alpha_2) Q_A^{-1}$ and
$B = P_B^{-1} \mathrm{diag}(\beta_1, \beta_2) Q_B^{-1}$ with $\beta_2 \ne 0 \lor \alpha_1 \ne 0$,
$B$ is a left divisor of $A$ if and only if $\beta_1 \mid \alpha_1$, $\beta_2 \mid \alpha_2$, and
$P_B P_A^{-1} \in \mathbf{L}_{\alpha_1, \beta_2}$. -/
theorem fact2 {R : Type*} [CommRing R] [IsDomain R] [IsBezout R] [NormalizedGCDMonoid R]
    {A B : Matrix (Fin 2) (Fin 2) R} {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hne : β₂ ≠ 0 ∨ α₁ ≠ 0) :
    IsLeftDivisor B A ↔ β₁ ∣ α₁ ∧ β₂ ∣ α₂ ∧ P_B * P_A⁻¹ ∈ LSet α₁ β₂ := by
  rw [fact2_dvd_mul hA hB, mem_LSet_iff_dvd_mul hne]

/-- Fact 2 over any commutative elementary divisor domain with normalized GCDs. -/
theorem fact2_of_isElementaryDivisorRing {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] (hEDR : IsElementaryDivisorRing R)
    {A B : Matrix (Fin 2) (Fin 2) R} {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hne : β₂ ≠ 0 ∨ α₁ ≠ 0) :
    IsLeftDivisor B A ↔ β₁ ∣ α₁ ∧ β₂ ∣ α₂ ∧ P_B * P_A⁻¹ ∈ LSet α₁ β₂ := by
  let _ : IsBezout R := isBezout_of_isElementaryDivisorRing hEDR
  exact fact2 hA hB hne

/-- Multiplicative transforming-matrix form of the $2 \times 2$ left divisibility criterion:
under Smith transformations $A = P_A^{-1} \mathrm{diag}(\alpha_1, \alpha_2) Q_A^{-1}$ and
$B = P_B^{-1} \mathrm{diag}(\beta_1, \beta_2) Q_B^{-1}$ with $\beta_2 \ne 0 \lor \alpha_1 \ne 0$,
$B$ is a left divisor of $A$ if and only if $\beta_1 \mid \alpha_1$, $\beta_2 \mid \alpha_2$, and
$P_B = L P_A$ for some $L \in \mathbf{L}_{\alpha_1, \beta_2}$. -/
theorem fact2_iff_exists_mul {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [NormalizedGCDMonoid R] {A B : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hne : β₂ ≠ 0 ∨ α₁ ≠ 0) :
    IsLeftDivisor B A ↔ β₁ ∣ α₁ ∧ β₂ ∣ α₂ ∧ ∃ L ∈ LSet α₁ β₂, P_B = L * P_A := by
  rw [fact2 hA hB hne]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun hL => ⟨P_B * P_A⁻¹, hL, ?_⟩, ?_⟩
  · simp [mul_assoc]
  · rintro ⟨L, hL, rfl⟩
    simpa [mul_assoc] using hL

/-- Parameterization of all left divisors $M$ of $A$ with prescribed Smith normal form
$\mathrm{diag}(\beta_1, \beta_2)$ over a commutative Bézout domain with normalized GCDs, where
$\beta_1 \mid \beta_2$, $\beta_1 \mid \alpha_1$, $\beta_2 \mid \alpha_2$, and
$\beta_2 \ne 0 \lor \alpha_1 \ne 0$. -/
theorem fact3 {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [NormalizedGCDMonoid R] {A : Matrix (Fin 2) (Fin 2) R} {P_A Q_A : GL (Fin 2) R}
    {α₁ α₂ β₁ β₂ : R} (hA : IsSmithTransform A P_A Q_A α₁ α₂)
    (hβ_norm₁ : β₁ ∈ nonAssocSet R) (hβ_norm₂ : β₂ ∈ nonAssocSet R) (hβ : β₁ ∣ β₂)
    (hβα₁ : β₁ ∣ α₁) (hβα₂ : β₂ ∣ α₂) (hne : β₂ ≠ 0 ∨ α₁ ≠ 0) (M : Matrix (Fin 2) (Fin 2) R) :
    (IsLeftDivisor M A ∧ IsSmithNormalForm M ![β₁, β₂]) ↔
      ∃ L ∈ LSet α₁ β₂, ∃ Q : GL (Fin 2) R,
        M = (↑(L * P_A)⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![β₁, β₂] * Q.1 := by
  constructor
  · rintro ⟨hMA, hsnf⟩
    obtain ⟨P_M, Q_M, hPM⟩ := isSmithNormalForm_fin_two_iff.mp hsnf
    refine ⟨P_M * P_A⁻¹, ((fact2 hA hPM hne).mp hMA).2.2, Q_M⁻¹, ?_⟩
    rw [show (P_M * P_A⁻¹) * P_A = P_M by simp [mul_assoc]]
    exact (isSmithTransform_def M P_M Q_M β₁ β₂ |>.mp hPM).1
  · rintro ⟨L, hL, Q, rfl⟩
    have hM : IsSmithTransform
        ((↑(L * P_A)⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![β₁, β₂] * Q.1)
        (L * P_A) Q⁻¹ β₁ β₂ :=
      (isSmithTransform_def _ (L * P_A) Q⁻¹ β₁ β₂).mpr ⟨by simp, hβ, hβ_norm₁, hβ_norm₂⟩
    exact ⟨(fact2 hA hM hne).mpr ⟨hβα₁, hβα₂, by simpa [mul_assoc] using hL⟩,
      isSmithNormalForm_fin_two_iff.mpr ⟨_, _, hM⟩⟩

/-- Fact 3 over any commutative elementary divisor domain with normalized GCDs. -/
theorem fact3_of_isElementaryDivisorRing {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] (hEDR : IsElementaryDivisorRing R)
    {A : Matrix (Fin 2) (Fin 2) R} {P_A Q_A : GL (Fin 2) R}
    {α₁ α₂ β₁ β₂ : R} (hA : IsSmithTransform A P_A Q_A α₁ α₂)
    (hβ_norm₁ : β₁ ∈ nonAssocSet R) (hβ_norm₂ : β₂ ∈ nonAssocSet R) (hβ : β₁ ∣ β₂)
    (hβα₁ : β₁ ∣ α₁) (hβα₂ : β₂ ∣ α₂) (hne : β₂ ≠ 0 ∨ α₁ ≠ 0) (M : Matrix (Fin 2) (Fin 2) R) :
    (IsLeftDivisor M A ∧ IsSmithNormalForm M ![β₁, β₂]) ↔
      ∃ L ∈ LSet α₁ β₂, ∃ Q : GL (Fin 2) R,
        M = (↑(L * P_A)⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![β₁, β₂] * Q.1 := by
  let _ : IsBezout R := isBezout_of_isElementaryDivisorRing hEDR
  exact fact3 hA hβ_norm₁ hβ_norm₂ hβ hβα₁ hβα₂ hne M

/-- Fact 3 specialized to a commutative PID with `snfPair`. -/
theorem fact3_snfPair {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizedGCDMonoid R] {A : Matrix (Fin 2) (Fin 2) R} {P_A Q_A : GL (Fin 2) R}
    {α₁ α₂ β₁ β₂ : R} (hA : IsSmithTransform A P_A Q_A α₁ α₂)
    (hβ_norm₁ : β₁ ∈ nonAssocSet R) (hβ_norm₂ : β₂ ∈ nonAssocSet R) (hβ : β₁ ∣ β₂)
    (hβα₁ : β₁ ∣ α₁) (hβα₂ : β₂ ∣ α₂) (hne : β₂ ≠ 0 ∨ α₁ ≠ 0) (M : Matrix (Fin 2) (Fin 2) R) :
    (IsLeftDivisor M A ∧ snfPair M = (β₁, β₂)) ↔
      ∃ L ∈ LSet α₁ β₂, ∃ Q : GL (Fin 2) R,
        M = (↑(L * P_A)⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![β₁, β₂] * Q.1 := by
  have hsnf_iff : snfPair M = (β₁, β₂) ↔ IsSmithNormalForm M ![β₁, β₂] := by
    rw [isSmithNormalForm_fin_two_iff]
    constructor
    · intro h
      obtain ⟨P, Q, hPQ⟩ := exists_isSmithTransform_snfPair M
      rw [h] at hPQ
      exact ⟨P, Q, hPQ⟩
    · rintro ⟨P, Q, hPQ⟩
      exact hPQ.snfPair_eq
  rw [hsnf_iff]
  exact fact3 hA hβ_norm₁ hβ_norm₂ hβ hβα₁ hβα₂ hne M

/-- Over a commutative PID with normalized GCDs, if $A$ has Smith transformation
$A = P_A^{-1} \mathrm{diag}(\alpha_1, \alpha_2) Q_A^{-1}$ with $\alpha_1 \ne 0$ and every
$2 \times 2$ matrix $M$ with `snfPair M = (1, ω)` (for normalized $\omega$) is a left divisor of
$A$, then $\omega \mid \alpha_1$. -/
theorem mon_thm_five_three_all_divisors {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizedGCDMonoid R] {A : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A : GL (Fin 2) R} {α₁ α₂ ω : R} (hA : IsSmithTransform A P_A Q_A α₁ α₂)
    (hα₁ : α₁ ≠ 0) (hω_norm : ω ∈ nonAssocSet R)
    (hall : ∀ M : Matrix (Fin 2) (Fin 2) R, snfPair M = (1, ω) → IsLeftDivisor M A) :
    ω ∣ α₁ := by
  let S : GL (Fin 2) R := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    gl_mul_two_eq_one 0 1 1 0 0 1 1 0 (by ring) (by ring) (by ring) (by ring),
    gl_mul_two_eq_one 0 1 1 0 0 1 1 0 (by ring) (by ring) (by ring) (by ring)⟩
  let M : Matrix (Fin 2) (Fin 2) R := (↑(S * P_A)⁻¹ : Matrix (Fin 2) (Fin 2) R) *
    Matrix.diagonal ![1, ω]
  have hM : IsSmithTransform M (S * P_A) 1 1 ω :=
    (isSmithTransform_def M (S * P_A) 1 1 ω).mpr
      ⟨by simp [M], one_dvd ω, one_mem_nonAssocSet R, hω_norm⟩
  have hS_in : S ∈ LSet α₁ ω := by
    simpa [mul_assoc] using ((fact2 hA hM (Or.inr hα₁)).mp (hall M hM.snfPair_eq)).2.2
  rw [mem_LSet_iff_dvd_mul (Or.inr hα₁)] at hS_in; simpa [S] using hS_in

/-- Over a commutative PID with normalized GCDs, if $B$ has Smith transformation
$B = P_B^{-1} \mathrm{diag}(\mu_1, \mu_2) Q_B^{-1}$ with $\mu_1 \ne 0$ and $q \mid \mu_1$, then
every $2 \times 2$ matrix $M$ with `snfPair M = (q, q)` is a left divisor of $B$. -/
theorem mon_thm_five_three_diag_sq {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizedGCDMonoid R] {B M : Matrix (Fin 2) (Fin 2) R}
    {P_B Q_B : GL (Fin 2) R} {μ₁ μ₂ q : R} (hB : IsSmithTransform B P_B Q_B μ₁ μ₂)
    (hμ₁ : μ₁ ≠ 0) (hq_dvd : q ∣ μ₁) (hM_snf : snfPair M = (q, q)) : IsLeftDivisor M B := by
  obtain ⟨P_M, Q_M, hM⟩ := exists_isSmithTransform_snfPair M
  rw [hM_snf] at hM
  refine (fact2 hB hM (Or.inr hμ₁)).mpr ⟨hq_dvd, hq_dvd.trans (isSmithTransform_iff.mp hB).2.1, ?_⟩
  rw [mem_LSet_iff_dvd_mul (Or.inr hμ₁)]; exact dvd_mul_of_dvd_right hq_dvd _

section CoprimeLift

private lemma isCoprime_of_gcd_dvd_one {R : Type*} [CommRing R] [IsBezout R]
    [NormalizedGCDMonoid R] {x y : R} (h : IsUnit (GCDMonoid.gcd x y)) : IsCoprime x y := by
  obtain ⟨u, v, huv⟩ := IsBezout.gcd_eq_sum x y
  obtain ⟨w, hw⟩ := IsBezout.associated_gcd_gcd R (x := x) (y := y)
  have hwu : IsUnit (IsBezout.gcd x y) := (IsUnit.mul_iff.mp (hw.symm ▸ h)).1
  exact ⟨↑hwu.unit⁻¹ * u, ↑hwu.unit⁻¹ * v, by
    calc ↑hwu.unit⁻¹ * u * x + ↑hwu.unit⁻¹ * v * y = ↑hwu.unit⁻¹ * (u * x + v * y) := by ring
      _ = 1 := by rw [huv]; exact hwu.val_inv_mul⟩

private lemma isCoprime_div_gcd {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [NormalizedGCDMonoid R] {x y d x' y' : R} (hd : d = GCDMonoid.gcd x y)
    (hd0 : d ≠ 0) (hx : x = d * x') (hy : y = d * y') : IsCoprime x' y' := by
  refine isCoprime_of_gcd_dvd_one (isUnit_of_dvd_one ?_)
  have hdvd : d * GCDMonoid.gcd x' y' ∣ d := by
    conv_rhs => rw [hd]
    refine dvd_gcd ?_ ?_
    · conv_rhs => rw [hx]
      exact mul_dvd_mul_left d (GCDMonoid.gcd_dvd_left x' y')
    · conv_rhs => rw [hy]
      exact mul_dvd_mul_left d (GCDMonoid.gcd_dvd_right x' y')
  obtain ⟨k, hk⟩ := hdvd
  exact ⟨k, mul_left_cancel₀ hd0 (by rw [mul_one, ← mul_assoc, ← hk])⟩

private lemma exists_isCoprime_add_mul_of_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {a b c : R} (hc : c ≠ 0) (hab : IsCoprime a b) :
    ∃ m : R, IsCoprime (a + m * b) c := by
  let _ : NormalizationMonoid R := Classical.arbitrary _
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  have hrel : ∃ s t : R, c = s * t ∧ IsCoprime t a ∧
      ∀ s' : R, ¬ IsUnit s' → s' ∣ s → ¬ IsCoprime s' a := by
    refine WellFounded.induction (C := fun x => x ≠ 0 → ∃ s t : R, x = s * t ∧
        IsCoprime t a ∧ ∀ s' : R, ¬ IsUnit s' → s' ∣ s → ¬ IsCoprime s' a)
      (wellFounded_dvdNotUnit (α := R)) c (fun x ih hx => ?_) hc
    by_cases hdiv : ∃ d : R, ¬ IsUnit d ∧ d ∣ x ∧ IsCoprime d a
    · rcases hdiv with ⟨d, hd_nu, ⟨x₁, hx₁⟩, hd_cop⟩
      have hx_eq : x = x₁ * d := by rw [mul_comm, hx₁]
      have hx₁_ne : x₁ ≠ 0 := fun h0 => hx (by rw [hx_eq, h0, zero_mul])
      obtain ⟨s, t, hst, ht_cop, hs_min⟩ := ih x₁ ⟨hx₁_ne, d, hd_nu, hx_eq⟩ hx₁_ne
      exact ⟨s, t * d, by rw [hx_eq, hst, mul_assoc], ht_cop.mul_left hd_cop, hs_min⟩
    · push Not at hdiv; exact ⟨x, 1, (mul_one x).symm, isCoprime_one_left, hdiv⟩
  obtain ⟨ca, cb, hcab, hcb_cop, hca_min⟩ := hrel
  refine ⟨cb, IsRelPrime.isCoprime fun p hp1 hpc => ?_⟩; by_contra hp_nu
  let g₁ := GCDMonoid.gcd p cb
  by_cases hg₁_u : IsUnit g₁
  · have hp_ca : p ∣ ca := (isCoprime_of_gcd_dvd_one hg₁_u).dvd_of_dvd_mul_right (hcab ▸ hpc)
    let g₂ := GCDMonoid.gcd p a
    have hg₂_nu : ¬ IsUnit g₂ := fun hu => hca_min p hp_nu hp_ca (isCoprime_of_gcd_dvd_one hu)
    have hg₂_a : g₂ ∣ a := GCDMonoid.gcd_dvd_right p a
    have hg₂_b : g₂ ∣ b := (hcb_cop.symm.of_isCoprime_of_dvd_left hg₂_a).dvd_of_dvd_mul_left
      ((dvd_add_right hg₂_a).mp ((GCDMonoid.gcd_dvd_left p a).trans hp1))
    exact hg₂_nu (hab.isUnit_of_dvd' hg₂_a hg₂_b)
  · have hg₁_cb : g₁ ∣ cb := GCDMonoid.gcd_dvd_right p cb
    have hg₁_a : g₁ ∣ a :=
      (dvd_add_left (dvd_mul_of_dvd_left hg₁_cb b)).mp ((GCDMonoid.gcd_dvd_left p cb).trans hp1)
    exact hg₁_u (hcb_cop.isUnit_of_dvd' hg₁_cb hg₁_a)

/-- Over a commutative PID, given coprime $u, v \in R$ such that every common divisor of $a$ and
$b$ divides $v$, there exist coprime $x, y \in R$ with $a \mid x$ and $b \mid x u + y v$. -/
theorem exists_coprime_dvd_add_mul {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {u v a b : R} (huv : IsCoprime u v)
    (hg : ∀ d : R, d ∣ a → d ∣ b → d ∣ v) :
    ∃ x y : R, IsCoprime x y ∧ a ∣ x ∧ b ∣ x * u + y * v := by
  by_cases hb0 : b = 0
  · subst hb0; refine ⟨-v, u, huv.symm.neg_left, (hg a dvd_rfl (dvd_zero a)).neg_right, ?_⟩
    rw [neg_mul, mul_comm u v]; simp
  by_cases ha0 : a = 0
  · subst ha0; exact ⟨0, 1, isCoprime_one_right, dvd_rfl, by simpa using hg b (dvd_zero b) dvd_rfl⟩
  let _ : NormalizationMonoid R := Classical.arbitrary _
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  let d := GCDMonoid.gcd a b
  have hd0 : d ≠ 0 := fun h0 => ha0 (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_left a b))
  obtain ⟨r₁, hr₁⟩ := GCDMonoid.gcd_dvd_left a b
  obtain ⟨r₂, hr₂⟩ := GCDMonoid.gcd_dvd_right a b
  obtain ⟨v₀, hv₀⟩ := hg d (GCDMonoid.gcd_dvd_left a b) (GCDMonoid.gcd_dvd_right a b)
  have hr₁_ne : r₁ ≠ 0 := fun h => ha0 (by rw [hr₁, h, mul_zero])
  have hr₂_ne : r₂ ≠ 0 := fun h => hb0 (by rw [hr₂, h, mul_zero])
  have hr₁₂ : IsCoprime r₁ r₂ := isCoprime_div_gcd rfl hd0 hr₁ hr₂
  let g := GCDMonoid.gcd r₂ v₀
  have hg0 : g ≠ 0 := fun h0 => hr₂_ne (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_left r₂ v₀))
  obtain ⟨r₂', hr₂'⟩ := GCDMonoid.gcd_dvd_left r₂ v₀
  obtain ⟨v₀', hv₀'⟩ := GCDMonoid.gcd_dvd_right r₂ v₀
  obtain ⟨s, t, hst⟩ := (isCoprime_div_gcd rfl hg0 hr₂' hv₀').symm
  let x₀ := a * g
  have hx₀_ne : x₀ ≠ 0 := mul_ne_zero ha0 hg0
  let a' := -(s * r₁ * u); let b' := r₂'; let e := GCDMonoid.gcd a' b'
  have hb'_ne : b' ≠ 0 := fun h => hr₂_ne (by rw [hr₂', show r₂' = b' from rfl, h, mul_zero])
  have he0 : e ≠ 0 := fun h0 => hb'_ne (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_right a' b'))
  have he_cop_x₀ : IsCoprime e x₀ := by
    have he_b' : e ∣ r₂' := GCDMonoid.gcd_dvd_right a' b'
    have he_r₁ : IsCoprime e r₁ :=
      hr₁₂.symm.of_isCoprime_of_dvd_left (he_b'.trans ⟨g, by rw [mul_comm, hr₂']⟩)
    have hsr : IsCoprime r₂' s := ⟨t, v₀', by linear_combination hst⟩
    have he_s : IsCoprime e s := hsr.symm.of_isCoprime_of_dvd_right he_b' |>.symm
    have he_a' : e ∣ s * (r₁ * u) := by
      have hdiv : e ∣ -a' := (GCDMonoid.gcd_dvd_left a' b').neg_right
      dsimp only [a'] at hdiv; rwa [neg_neg, mul_assoc] at hdiv
    have he_u : e ∣ u := (he_s.mul_right he_r₁).dvd_of_dvd_mul_left (by rwa [mul_assoc])
    have hdg_v : d * g ∣ v := by
      rw [hv₀]; exact mul_dvd_mul_left d (GCDMonoid.gcd_dvd_right r₂ v₀)
    have he_dg : IsCoprime e (d * g) :=
      ((huv.of_isCoprime_of_dvd_right hdg_v).symm.of_isCoprime_of_dvd_right he_u).symm
    rw [show x₀ = (d * g) * r₁ by dsimp only [x₀]; rw [hr₁]; ring]
    exact he_dg.mul_right he_r₁
  obtain ⟨a'', ha''⟩ := GCDMonoid.gcd_dvd_left a' b'
  obtain ⟨b'', hb''⟩ := GCDMonoid.gcd_dvd_right a' b'
  obtain ⟨m, hm_cop⟩ :=
    exists_isCoprime_add_mul_of_ne_zero hx₀_ne (isCoprime_div_gcd rfl he0 ha'' hb'')
  let y := a' + m * b'
  have hy_eq : y = e * (a'' + m * b'') := by
    calc y = a' + m * b' := rfl
      _ = e * a'' + m * (e * b'') := by rw [← ha'', ← hb'']
      _ = e * (a'' + m * b'') := by ring
  refine ⟨x₀, y, by rw [hy_eq]; exact (he_cop_x₀.mul_left hm_cop).symm, dvd_mul_right a g,
    ⟨r₁ * u * t + m * v₀', ?_⟩⟩
  calc x₀ * u + y * v
      = (d * r₁ * g) * u + (-(s * r₁ * u) + m * r₂') * (d * (g * v₀')) := by
        dsimp only [x₀, y, a', b']; rw [hr₁, hv₀, hv₀']
    _ = d * g * (r₁ * u * (1 - s * v₀') + m * r₂' * v₀') := by ring
    _ = d * g * (r₁ * u * (t * r₂') + m * r₂' * v₀') := by
        rw [show (1 : R) - s * v₀' = t * r₂' by linear_combination -hst]
    _ = b * (r₁ * u * t + m * v₀') := by
        dsimp only [g, d]; rw [show GCDMonoid.gcd a b * GCDMonoid.gcd r₂ v₀ *
            (r₁ * u * (t * r₂') + m * r₂' * v₀') =
          (GCDMonoid.gcd a b * (GCDMonoid.gcd r₂ v₀ * r₂')) * (r₁ * u * t + m * v₀') by ring,
          ← hr₂', ← hr₂]

/-- Over a commutative PID, if every common divisor of $a$ and $b$ divides the $(2, 1)$-entry
$\tau_{1,0}$ of $\tau \in \mathrm{GL}_2(R)$, then $\tau$ factors as $\tau = F L$ in
$\mathrm{GL}_2(R)$ with $a \mid F_{1,0}$ and $b \mid L_{1,0}$. -/
theorem exists_gl_mul_eq_of_gcd_dvd {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (τ : GL (Fin 2) R) {a b : R}
    (hg : ∀ d : R, d ∣ a → d ∣ b → d ∣ (τ : Matrix (Fin 2) (Fin 2) R) 1 0) :
    ∃ F L : GL (Fin 2) R,
      a ∣ (F : Matrix (Fin 2) (Fin 2) R) 1 0 ∧
      b ∣ (L : Matrix (Fin 2) (Fin 2) R) 1 0 ∧ τ = F * L := by
  have huv : IsCoprime (τ.1 0 0) (τ.1 1 0) := by
    have hdet_u : IsUnit τ.1.det := Matrix.isUnits_det_units τ
    rw [Matrix.det_fin_two] at hdet_u
    exact ⟨↑hdet_u.unit⁻¹ * τ.1 1 1, -(↑hdet_u.unit⁻¹ * τ.1 0 1), by
      have h1 : (↑hdet_u.unit⁻¹ : R) * (τ.1 0 0 * τ.1 1 1 - τ.1 0 1 * τ.1 1 0) = 1 :=
        hdet_u.val_inv_mul
      linear_combination h1⟩
  obtain ⟨x, y, hxy, hax, hbxy⟩ := exists_coprime_dvd_add_mul huv hg
  obtain ⟨p, q, hpq⟩ := hxy
  let Finv : GL (Fin 2) R := mkGLTwo hpq
  refine ⟨Finv⁻¹, Finv * τ, ?_, ?_, by simp⟩
  · rw [show Finv = mkGLTwo hpq from rfl, mkGLTwo_inv_val hpq]
    simpa using hax.neg_right
  · simpa [Finv, mkGLTwo_val, Matrix.mul_apply, Fin.sum_univ_two] using hbxy

end CoprimeLift

section FactOne

private lemma sum_fin_four {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma gl_mul_inv_val {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (U : GL n R) : U.1 * U⁻¹.1 = 1 := by
  rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]; simp

private lemma gl_inv_mul_val {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (U : GL n R) : U⁻¹.1 * U.1 = 1 := by
  rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; simp

private def blockDiagTwoGL {R : Type*} [CommRing R] (Q₁ Q₂ : GL (Fin 2) R) : GL (Fin 4) R :=
  let toMat (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
    Matrix.of fun i j =>
      if hi : (i : ℕ) < 2 then
        if hj : (j : ℕ) < 2 then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else
        if hj : (j : ℕ) < 2 then 0 else B ⟨i - 2, by omega⟩ ⟨j - 2, by omega⟩
  have hmul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) R) :
      toMat A₁ B₁ * toMat A₂ B₂ = toMat (A₁ * A₂) (B₁ * B₂) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMat, Matrix.mul_apply, sum_fin_four, Fin.sum_univ_two]
  ⟨toMat Q₁.1 Q₂.1, toMat Q₁⁻¹.1 Q₂⁻¹.1,
    by rw [hmul, gl_mul_inv_val Q₁, gl_mul_inv_val Q₂]
       ext i j; fin_cases i <;> fin_cases j <;> simp [toMat],
    by rw [hmul, gl_inv_mul_val Q₁, gl_inv_mul_val Q₂]
       ext i j; fin_cases i <;> fin_cases j <;> simp [toMat]⟩

private def concatColsTwo {R : Type*} (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 4) R :=
  Matrix.of fun i j => if h : (j : ℕ) < 2 then A i ⟨j, h⟩ else B i ⟨j - 2, by omega⟩

private def minorTwo {R : Type*} [CommRing R] (N : Matrix (Fin 2) (Fin 4) R)
    (j₁ j₂ : Fin 4) : R :=
  N 0 j₁ * N 1 j₂ - N 0 j₂ * N 1 j₁

private lemma det_mul_four_eq_sum_minorTwo {R : Type*} [CommRing R]
    (N : Matrix (Fin 2) (Fin 4) R) (C : Matrix (Fin 4) (Fin 2) R) :
    (N * C).det =
      ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, minorTwo N j₁ j₂ * (C j₁ 0 * C j₂ 1) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, sum_fin_four, minorTwo]
  ring

private lemma dvd_minorTwo_of_eq_mul_rectDiag {R : Type*} [CommRing R]
    {N : Matrix (Fin 2) (Fin 4) R} {U : GL (Fin 2) R} {V : GL (Fin 4) R} {d : Fin 2 → R}
    (hN : N = U.1 * Matrix.rectDiagonal 2 4 d * V.1) (j₁ j₂ : Fin 4) :
    d 0 * d 1 ∣ minorTwo N j₁ j₂ := by
  let C : Matrix (Fin 4) (Fin 2) R := Matrix.of fun k i => if i = 0 then V.1 k j₁ else V.1 k j₂
  have hdet : minorTwo N j₁ j₂ = U.1.det * (Matrix.rectDiagonal 2 4 d * C).det := by
    have hsub : N.submatrix id ![j₁, j₂] = U.1 * (Matrix.rectDiagonal 2 4 d * C) := by
      ext a b
      rw [hN, Matrix.mul_assoc]
      fin_cases b <;>
        simp [C, Matrix.mul_apply, sum_fin_four, Fin.sum_univ_two]
    have hdet' := congrArg Matrix.det hsub
    rw [Matrix.det_mul] at hdet'
    have hl : (N.submatrix id ![j₁, j₂]).det = minorTwo N j₁ j₂ := by
      rw [Matrix.det_fin_two]; simp [minorTwo]
    rwa [hl] at hdet'
  rw [hdet, det_mul_four_eq_sum_minorTwo]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun k₁ _ => Finset.dvd_sum fun k₂ _ =>
    dvd_mul_of_dvd_left ?_ _) _
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp [minorTwo, Matrix.rectDiagonal, dvd_neg]

private lemma dvd_prod_diag_of_dvd_minorTwo {R : Type*} [CommRing R]
    {N : Matrix (Fin 2) (Fin 4) R} {U : GL (Fin 2) R} {V : GL (Fin 4) R} {d : Fin 2 → R}
    (hUV : U.1 * N * V.1 = Matrix.rectDiagonal 2 4 d) {g : R}
    (hg : ∀ j₁ j₂ : Fin 4, g ∣ minorTwo N j₁ j₂) :
    g ∣ d 0 * d 1 := by
  let C : Matrix (Fin 4) (Fin 2) R := V.1.submatrix id (Fin.castAdd 2)
  have hNC : U.1 * (N * C) = Matrix.diagonal d := by
    rw [← Matrix.mul_assoc]
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 4) R => M i (Fin.castAdd 2 j)) hUV
    fin_cases i <;> fin_cases j <;>
      simpa [C, Matrix.mul_apply, sum_fin_four, Fin.sum_univ_two, Matrix.rectDiagonal] using hij
  have hdet := congrArg Matrix.det hNC
  rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
  have hNC_dvd : g ∣ (N * C).det := by
    rw [det_mul_four_eq_sum_minorTwo]
    exact Finset.dvd_sum fun j₁ _ => Finset.dvd_sum fun j₂ _ => dvd_mul_of_dvd_left (hg j₁ j₂) _
  exact hdet ▸ dvd_mul_of_dvd_right hNC_dvd _

/-- Smith normal form of the left greatest common divisor $(A, B)_l$ for nonsingular $2 \times 2$
matrices $A, B$ over a commutative elementary divisor domain with normalized GCDs. -/
theorem fact1_part1 {R : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    (hEDR : IsElementaryDivisorRing R) {A B : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) :
    let τ : Matrix (Fin 2) (Fin 2) R := (P_B * P_A⁻¹ : GL (Fin 2) R)
    let ω₁ := GCDMonoid.gcd α₁ β₁
    let ω₂ := GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂ (GCDMonoid.lcm α₁ β₁ * τ 1 0))
    ∀ D : Matrix (Fin 2) (Fin 2) R, IsLeftGCD A B D → IsSmithNormalForm D ![ω₁, ω₂] := by
  intro τ ω₁ ω₂ D hD_gcd
  let _ : IsBezout R := isBezout_of_isElementaryDivisorRing hEDR
  obtain ⟨hα₁_ne, _⟩ := hA.ne_zero_of_det_ne_zero hAdet
  obtain ⟨hβ₁_ne, _⟩ := hB.ne_zero_of_det_ne_zero hBdet
  have hω₁_ne : ω₁ ≠ 0 := fun h0 => hα₁_ne (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_left α₁ β₁))
  have hω_chain : ω₁ ∣ ω₂ := dvd_gcd
    ((GCDMonoid.gcd_dvd_left α₁ β₁).trans (isSmithTransform_iff.mp hA).2.1)
    (dvd_gcd ((GCDMonoid.gcd_dvd_right α₁ β₁).trans (isSmithTransform_iff.mp hB).2.1)
      (dvd_mul_of_dvd_left ((GCDMonoid.gcd_dvd_left α₁ β₁).trans (dvd_lcm_left α₁ β₁)) _))
  let M : Matrix (Fin 2) (Fin 4) R := concatColsTwo A B
  obtain ⟨d₀, hd_sf⟩ := ((isElementaryDivisorRing_def R).mp hEDR).2 2 4 M
  obtain ⟨U, V, hUV₀, hchain⟩ := (isSmithForm_def M d₀).mp hd_sf
  let d : Fin 2 → R := fun i => d₀ ⟨i.1, by omega⟩
  have hUV : U.1 * M * V.1 = Matrix.rectDiagonal 2 4 d := by
    rw [hUV₀]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.rectDiagonal, d]
  have hd01 : d 0 ∣ d 1 := hchain ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  let D₀ : Matrix (Fin 2) (Fin 2) R := U⁻¹.1 * Matrix.diagonal d
  have hM_eq : M = U⁻¹.1 * Matrix.rectDiagonal 2 4 d * V⁻¹.1 := by
    calc M = (U⁻¹.1 * U.1) * M * (V.1 * V⁻¹.1) := by
          rw [gl_inv_mul_val U, gl_mul_inv_val V, Matrix.one_mul, Matrix.mul_one]
      _ = U⁻¹.1 * (U.1 * M * V.1) * V⁻¹.1 := by simp only [Matrix.mul_assoc]
      _ = U⁻¹.1 * Matrix.rectDiagonal 2 4 d * V⁻¹.1 := by rw [hUV]
  have hD₀_A : IsLeftDivisor D₀ A := by
    rw [isLeftDivisor_def]
    refine ⟨V⁻¹.1.submatrix (Fin.castAdd 2) (Fin.castAdd 2), ?_⟩
    ext i j
    have hij := congrArg (fun X : Matrix (Fin 2) (Fin 4) R => X i (Fin.castAdd 2 j)) hM_eq
    rw [Matrix.mul_assoc] at hij
    fin_cases i <;> fin_cases j <;>
      simpa [D₀, M, concatColsTwo, Matrix.mul_apply, sum_fin_four,
        Fin.sum_univ_two, Matrix.rectDiagonal, add_assoc, mul_assoc] using hij
  have hD₀_B : IsLeftDivisor D₀ B := by
    rw [isLeftDivisor_def]
    refine ⟨V⁻¹.1.submatrix (Fin.castAdd 2) (Fin.natAdd 2), ?_⟩
    ext i j
    have hij := congrArg (fun X : Matrix (Fin 2) (Fin 4) R => X i (Fin.natAdd 2 j)) hM_eq
    rw [Matrix.mul_assoc] at hij
    fin_cases i <;> fin_cases j <;>
      simpa [D₀, M, concatColsTwo, Matrix.mul_apply, sum_fin_four,
        Fin.sum_univ_two, Matrix.rectDiagonal, add_assoc, mul_assoc] using hij
  have hD₀_eq :
      D₀ = A * V.1.submatrix (Fin.castAdd 2) (Fin.castAdd 2) +
        B * V.1.submatrix (Fin.natAdd 2) (Fin.castAdd 2) := by
    have hdiag_eq : Matrix.diagonal d = U.1 * (A * V.1.submatrix (Fin.castAdd 2) (Fin.castAdd 2) +
        B * V.1.submatrix (Fin.natAdd 2) (Fin.castAdd 2)) := by
      ext i j
      have hij := congrArg (fun X : Matrix (Fin 2) (Fin 4) R => X i (Fin.castAdd 2 j)) hUV
      rw [Matrix.mul_assoc] at hij
      fin_cases i <;> fin_cases j <;>
        simpa [M, concatColsTwo, Matrix.mul_apply, sum_fin_four,
          Fin.sum_univ_two, Matrix.rectDiagonal, add_assoc] using hij.symm
    calc D₀ = U⁻¹.1 * Matrix.diagonal d := rfl
      _ = U⁻¹.1 * (U.1 * (A * V.1.submatrix (Fin.castAdd 2) (Fin.castAdd 2) +
            B * V.1.submatrix (Fin.natAdd 2) (Fin.castAdd 2))) := by rw [hdiag_eq]
      _ = (U⁻¹.1 * U.1) * (A * V.1.submatrix (Fin.castAdd 2) (Fin.castAdd 2) +
            B * V.1.submatrix (Fin.natAdd 2) (Fin.castAdd 2)) := (Matrix.mul_assoc _ _ _).symm
      _ = A * V.1.submatrix (Fin.castAdd 2) (Fin.castAdd 2) +
            B * V.1.submatrix (Fin.natAdd 2) (Fin.castAdd 2) := by
          rw [gl_inv_mul_val U, Matrix.one_mul]
  have hD₀_gcd : IsLeftGCD A B D₀ := by
    rw [isLeftGCD_def, isLeftCommonDivisor_def]
    refine ⟨⟨hD₀_A, hD₀_B⟩, fun E hE => ?_⟩
    rw [isLeftCommonDivisor_def, isLeftDivisor_def, isLeftDivisor_def] at hE
    rcases hE with ⟨⟨A₁, hEA⟩, ⟨B₁, hEB⟩⟩
    rw [isLeftDivisor_def]
    refine ⟨A₁ * V.1.submatrix (Fin.castAdd 2) (Fin.castAdd 2) +
        B₁ * V.1.submatrix (Fin.natAdd 2) (Fin.castAdd 2), ?_⟩
    rw [hD₀_eq, hEA, hEB, mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
  let τGL : GL (Fin 2) R := P_B * P_A⁻¹
  let τInv : Matrix (Fin 2) (Fin 2) R := (τGL⁻¹ : GL (Fin 2) R).1
  let N : Matrix (Fin 2) (Fin 4) R :=
    concatColsTwo (Matrix.diagonal ![α₁, α₂]) (τInv * Matrix.diagonal ![β₁, β₂])
  have hPMQ : P_A.1 * M * (blockDiagTwoGL Q_A Q_B).1 = N := by
    have hA_tr := (isSmithTransform_iff.mp hA).1
    have hτ_inv : P_A.1 * P_B⁻¹.1 = τInv := by
      have hgl : P_A * P_B⁻¹ = τGL⁻¹ := by simp [τGL, mul_inv_rev]
      rw [← Matrix.GeneralLinearGroup.coe_mul]
      exact congrArg (fun G : GL (Fin 2) R => (G : Matrix (Fin 2) (Fin 2) R)) hgl
    have hB_tr : P_A.1 * B * Q_B.1 = τInv * Matrix.diagonal ![β₁, β₂] := by
      calc P_A.1 * B * Q_B.1
          = (P_A.1 * (P_B⁻¹.1 * P_B.1)) * B * Q_B.1 := by rw [gl_inv_mul_val P_B, Matrix.mul_one]
        _ = (P_A.1 * P_B⁻¹.1) * (P_B.1 * B * Q_B.1) := by simp only [Matrix.mul_assoc]
        _ = τInv * Matrix.diagonal ![β₁, β₂] := by
            rw [(isSmithTransform_iff.mp hB).1, hτ_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [N, M, concatColsTwo, blockDiagTwoGL, Matrix.mul_apply, sum_fin_four,
        Fin.sum_univ_two, Matrix.of_apply]
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 0 0) hA_tr
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 0 1) hA_tr
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 0 0) hB_tr
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 0 1) hB_tr
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 1 0) hA_tr
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 1 1) hA_tr
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 1 0) hB_tr
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 1 1) hB_tr
  let U' : GL (Fin 2) R := U * P_A⁻¹
  let V' : GL (Fin 4) R := (blockDiagTwoGL Q_A Q_B)⁻¹ * V
  have hUV' : U'.1 * N * V'.1 = Matrix.rectDiagonal 2 4 d := by
    calc U'.1 * N * V'.1
        = U.1 * ((P_A⁻¹.1 * P_A.1) * M *
            ((blockDiagTwoGL Q_A Q_B).1 * (blockDiagTwoGL Q_A Q_B)⁻¹.1)) * V.1 := by
          simp only [U', V', Matrix.GeneralLinearGroup.coe_mul, ← hPMQ, Matrix.mul_assoc]
      _ = U.1 * M * V.1 := by
          rw [gl_inv_mul_val P_A, Matrix.one_mul,
            gl_mul_inv_val (blockDiagTwoGL Q_A Q_B), Matrix.mul_one]
      _ = Matrix.rectDiagonal 2 4 d := hUV
  have hN_eq : N = U'⁻¹.1 * Matrix.rectDiagonal 2 4 d * V'⁻¹.1 := by
    calc N = (U'⁻¹.1 * U'.1) * N * (V'.1 * V'⁻¹.1) := by
          rw [gl_inv_mul_val U', gl_mul_inv_val V', Matrix.one_mul, Matrix.mul_one]
      _ = U'⁻¹.1 * (U'.1 * N * V'.1) * V'⁻¹.1 := by simp only [Matrix.mul_assoc]
      _ = U'⁻¹.1 * Matrix.rectDiagonal 2 4 d * V'⁻¹.1 := by rw [hUV']
  have hd0_dvd_N : ∀ i j, d 0 ∣ N i j := by
    intro i j
    rw [hN_eq, Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
    rw [Matrix.mul_apply]
    refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right ?_ _
    fin_cases k <;> fin_cases l <;> simp [Matrix.rectDiagonal, hd01]
  have hd0_dvd_α₁ : d 0 ∣ α₁ := by simpa [N, concatColsTwo] using hd0_dvd_N 0 0
  have hd0_dvd_β₁ : d 0 ∣ β₁ := by
    have h02 : d 0 ∣ τInv 0 0 * β₁ := by simpa [N, concatColsTwo] using hd0_dvd_N 0 2
    have h12 : d 0 ∣ τInv 1 0 * β₁ := by simpa [N, concatColsTwo] using hd0_dvd_N 1 2
    have h00 : τGL.1 0 0 * τInv 0 0 + τGL.1 0 1 * τInv 1 0 = 1 := by
      have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 0 0) (gl_mul_inv_val τGL)
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
      exact h
    calc d 0 ∣ τGL.1 0 0 * (τInv 0 0 * β₁) + τGL.1 0 1 * (τInv 1 0 * β₁) :=
          dvd_add (dvd_mul_of_dvd_right h02 _) (dvd_mul_of_dvd_right h12 _)
      _ = (τGL.1 0 0 * τInv 0 0 + τGL.1 0 1 * τInv 1 0) * β₁ := by ring
      _ = β₁ := by rw [h00, one_mul]
  have hω₁_dvd_d0 : ω₁ ∣ d 0 := by
    have hω₁_N : ∀ i j, ω₁ ∣ N i j := by
      have hα₁_α₂ : α₁ ∣ α₂ := (isSmithTransform_iff.mp hA).2.1
      have hβ₁_β₂ : β₁ ∣ β₂ := (isSmithTransform_iff.mp hB).2.1
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp only
      · change ω₁ ∣ N 0 0
        rw [show N 0 0 = α₁ by simp [N, concatColsTwo]]; exact GCDMonoid.gcd_dvd_left α₁ β₁
      · change ω₁ ∣ N 0 1
        rw [show N 0 1 = 0 by simp [N, concatColsTwo]]; exact dvd_zero ω₁
      · change ω₁ ∣ N 0 2
        rw [show N 0 2 = τInv 0 0 * β₁ by
          simp [N, concatColsTwo, Matrix.mul_apply, Fin.sum_univ_two]]
        exact dvd_mul_of_dvd_right (GCDMonoid.gcd_dvd_right α₁ β₁) _
      · change ω₁ ∣ N 0 3
        rw [show N 0 3 = τInv 0 1 * β₂ by
          simp [N, concatColsTwo, Matrix.mul_apply, Fin.sum_univ_two]]
        exact dvd_mul_of_dvd_right ((GCDMonoid.gcd_dvd_right α₁ β₁).trans hβ₁_β₂) _
      · change ω₁ ∣ N 1 0
        rw [show N 1 0 = 0 by simp [N, concatColsTwo]]; exact dvd_zero ω₁
      · change ω₁ ∣ N 1 1
        rw [show N 1 1 = α₂ by simp [N, concatColsTwo]]
        exact (GCDMonoid.gcd_dvd_left α₁ β₁).trans hα₁_α₂
      · change ω₁ ∣ N 1 2
        rw [show N 1 2 = τInv 1 0 * β₁ by
          simp [N, concatColsTwo, Matrix.mul_apply, Fin.sum_univ_two]]
        exact dvd_mul_of_dvd_right (GCDMonoid.gcd_dvd_right α₁ β₁) _
      · change ω₁ ∣ N 1 3
        rw [show N 1 3 = τInv 1 1 * β₂ by
          simp [N, concatColsTwo, Matrix.mul_apply, Fin.sum_univ_two]]
        exact dvd_mul_of_dvd_right ((GCDMonoid.gcd_dvd_right α₁ β₁).trans hβ₁_β₂) _
    have hd0_eq := congrArg (fun X : Matrix (Fin 2) (Fin 4) R => X 0 0) hUV'
    rw [Matrix.rectDiagonal_apply_same 2 4 d 0 0 rfl (by decide)] at hd0_eq
    change (U'.1 * N * V'.1) 0 0 = d 0 at hd0_eq
    rw [← hd0_eq, Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hω₁_N l k) _
  have hass_d0 : Associated (d 0) ω₁ :=
    associated_of_dvd_dvd (dvd_gcd hd0_dvd_α₁ hd0_dvd_β₁) hω₁_dvd_d0
  have hτ_u21 : Associated (τInv 1 0) (τ 1 0) := by
    have hinv : τInv = (↑(Matrix.GeneralLinearGroup.det τGL)⁻¹ : R) • τGL.1.adjugate :=
      gl_fin_two_inv_eq_adjugate τGL
    have h10 : τInv 1 0 = -(↑(Matrix.GeneralLinearGroup.det τGL)⁻¹ : R) * τ 1 0 := by
      rw [hinv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
      simp [τ, τGL, neg_mul]
    refine ⟨-(Matrix.GeneralLinearGroup.det τGL), ?_⟩
    rw [h10]
    calc (-(↑(Matrix.GeneralLinearGroup.det τGL)⁻¹ : R) * τ 1 0) *
          ((-(Matrix.GeneralLinearGroup.det τGL) : Rˣ) : R)
        = ((↑(Matrix.GeneralLinearGroup.det τGL)⁻¹ : R) *
            (Matrix.GeneralLinearGroup.det τGL : R)) * τ 1 0 := by simp; ring
      _ = τ 1 0 := by rw [Units.inv_mul, one_mul]
  have hlcm_assoc : Associated (ω₁ * GCDMonoid.lcm α₁ β₁) (α₁ * β₁) :=
    GCDMonoid.gcd_mul_lcm α₁ β₁
  have hω_dvd_minor : ∀ j₁ j₂ : Fin 4, ω₁ * ω₂ ∣ minorTwo N j₁ j₂ := by
    have hα₁_α₂ : α₁ ∣ α₂ := (isSmithTransform_iff.mp hA).2.1
    have hβ₁_β₂ : β₁ ∣ β₂ := (isSmithTransform_iff.mp hB).2.1
    have hω₁_α₁ : ω₁ ∣ α₁ := GCDMonoid.gcd_dvd_left α₁ β₁
    have hω₁_β₁ : ω₁ ∣ β₁ := GCDMonoid.gcd_dvd_right α₁ β₁
    have hω₂_α₂ : ω₂ ∣ α₂ := GCDMonoid.gcd_dvd_left α₂ _
    have hω₂_β₂ : ω₂ ∣ β₂ := (GCDMonoid.gcd_dvd_right α₂ _).trans (GCDMonoid.gcd_dvd_left β₂ _)
    have hω₂_lcm : ω₂ ∣ GCDMonoid.lcm α₁ β₁ * τ 1 0 :=
      (GCDMonoid.gcd_dvd_right α₂ _).trans (GCDMonoid.gcd_dvd_right β₂ _)
    have hN00 : N 0 0 = α₁ := by simp [N, concatColsTwo]
    have hN01 : N 0 1 = 0 := by simp [N, concatColsTwo]
    have hN10 : N 1 0 = 0 := by simp [N, concatColsTwo]
    have hN11 : N 1 1 = α₂ := by simp [N, concatColsTwo]
    have hN02 : N 0 2 = τInv 0 0 * β₁ := by
      simp [N, concatColsTwo, Matrix.mul_apply, Fin.sum_univ_two]
    have hN03 : N 0 3 = τInv 0 1 * β₂ := by
      simp [N, concatColsTwo, Matrix.mul_apply, Fin.sum_univ_two]
    have hN12 : N 1 2 = τInv 1 0 * β₁ := by
      simp [N, concatColsTwo, Matrix.mul_apply, Fin.sum_univ_two]
    have hN13 : N 1 3 = τInv 1 1 * β₂ := by
      simp [N, concatColsTwo, Matrix.mul_apply, Fin.sum_univ_two]
    have hlcm_dvd : ω₁ * ω₂ ∣ α₁ * β₁ * τInv 1 0 := by
      have h1 : ω₁ * ω₂ ∣ (ω₁ * GCDMonoid.lcm α₁ β₁) * τ 1 0 := by
        simpa [mul_assoc] using mul_dvd_mul_left ω₁ hω₂_lcm
      exact h1.trans (mul_dvd_mul hlcm_assoc.dvd hτ_u21.symm.dvd)
    have hfin0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    have hfin1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have hfin2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have hfin3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp only
    · simp [minorTwo]
    · rw [hfin0, hfin1, minorTwo, hN00, hN01, hN10, hN11, mul_zero, sub_zero]
      exact mul_dvd_mul hω₁_α₁ hω₂_α₂
    · rw [hfin0, hfin2, minorTwo, hN00, hN10, hN02, hN12, mul_zero, sub_zero]
      exact hlcm_dvd.trans ⟨1, by ring⟩
    · rw [hfin0, hfin3, minorTwo, hN00, hN10, hN03, hN13, mul_zero, sub_zero]
      exact (mul_dvd_mul hω₁_α₁ hω₂_β₂).trans ⟨τInv 1 1, by ring⟩
    · rw [hfin1, hfin0, minorTwo, hN00, hN01, hN10, hN11, zero_mul, zero_sub]
      exact dvd_neg.mpr (mul_dvd_mul hω₁_α₁ hω₂_α₂)
    · simp [minorTwo]
    · rw [hfin1, hfin2, minorTwo, hN01, hN11, hN02, hN12, zero_mul, zero_sub]
      exact dvd_neg.mpr ((mul_dvd_mul hω₁_β₁ hω₂_α₂).trans ⟨τInv 0 0, by ring⟩)
    · rw [hfin1, hfin3, minorTwo, hN01, hN11, hN03, hN13, zero_mul, zero_sub]
      exact dvd_neg.mpr ((mul_dvd_mul (hω₁_β₁.trans hβ₁_β₂) hω₂_α₂).trans ⟨τInv 0 1, by ring⟩)
    · rw [hfin2, hfin0, minorTwo, hN00, hN10, hN02, hN12, mul_zero, zero_sub]
      exact dvd_neg.mpr (hlcm_dvd.trans ⟨1, by ring⟩)
    · rw [hfin2, hfin1, minorTwo, hN01, hN11, hN02, hN12, zero_mul, sub_zero]
      exact (mul_dvd_mul hω₁_β₁ hω₂_α₂).trans ⟨τInv 0 0, by ring⟩
    · simp [minorTwo]
    · rw [hfin2, hfin3, minorTwo, hN02, hN12, hN03, hN13]
      exact (mul_dvd_mul hω₁_β₁ hω₂_β₂).trans
        ⟨τInv 0 0 * τInv 1 1 - τInv 0 1 * τInv 1 0, by ring⟩
    · rw [hfin3, hfin0, minorTwo, hN00, hN10, hN03, hN13, mul_zero, zero_sub]
      exact dvd_neg.mpr ((mul_dvd_mul hω₁_α₁ hω₂_β₂).trans ⟨τInv 1 1, by ring⟩)
    · rw [hfin3, hfin1, minorTwo, hN01, hN11, hN03, hN13, zero_mul, sub_zero]
      exact (mul_dvd_mul (hω₁_β₁.trans hβ₁_β₂) hω₂_α₂).trans ⟨τInv 0 1, by ring⟩
    · rw [hfin3, hfin2, minorTwo, hN02, hN12, hN03, hN13]
      rw [show (τInv 0 1 * β₂) * (τInv 1 0 * β₁) - (τInv 0 0 * β₁) * (τInv 1 1 * β₂) =
        -((β₁ * β₂) * (τInv 0 0 * τInv 1 1 - τInv 0 1 * τInv 1 0)) by ring]
      exact dvd_neg.mpr ((mul_dvd_mul hω₁_β₁ hω₂_β₂).trans
        ⟨τInv 0 0 * τInv 1 1 - τInv 0 1 * τInv 1 0, by ring⟩)
    · simp [minorTwo]
  have hω_dvd_d : ω₁ * ω₂ ∣ d 0 * d 1 := dvd_prod_diag_of_dvd_minorTwo hUV' hω_dvd_minor
  have hd_dvd_minor : ∀ j₁ j₂ : Fin 4, d 0 * d 1 ∣ minorTwo N j₁ j₂ :=
    dvd_minorTwo_of_eq_mul_rectDiag hN_eq
  obtain ⟨u₀, hu₀⟩ := hass_d0.symm
  let d₁' : R := (u₀ : R) * d 1
  have hd01_eq : d 0 * d 1 = ω₁ * d₁' := by
    calc d 0 * d 1 = (ω₁ * (u₀ : R)) * d 1 := by rw [hu₀]
      _ = ω₁ * d₁' := by ring
  have hd₁'_dvd_ω₂ : d₁' ∣ ω₂ := by
    obtain ⟨α₁', hα₁'⟩ := GCDMonoid.gcd_dvd_left α₁ β₁
    obtain ⟨β₁', hβ₁'⟩ := GCDMonoid.gcd_dvd_right α₁ β₁
    have hcop_αβ : IsCoprime α₁' β₁' :=
      isCoprime_div_gcd (x := α₁) (y := β₁) rfl hω₁_ne hα₁' hβ₁'
    have hα₁_α₂ : α₁ ∣ α₂ := (isSmithTransform_iff.mp hA).2.1
    have hβ₁_β₂ : β₁ ∣ β₂ := (isSmithTransform_iff.mp hB).2.1
    have cancel_ω₁ : ∀ {x y : R}, ω₁ * x ∣ ω₁ * y → x ∣ y := by
      rintro x y ⟨k, hk⟩
      exact ⟨k, mul_left_cancel₀ hω₁_ne (by linear_combination hk)⟩
    have hN00 : N 0 0 = α₁ := by simp [N, concatColsTwo]
    have hN01 : N 0 1 = 0 := by simp [N, concatColsTwo]
    have hN10 : N 1 0 = 0 := by simp [N, concatColsTwo]
    have hN11 : N 1 1 = α₂ := by simp [N, concatColsTwo]
    have hN02 : N 0 2 = τInv 0 0 * β₁ := by
      simp [N, concatColsTwo, Matrix.mul_apply, Fin.sum_univ_two]
    have hN03 : N 0 3 = τInv 0 1 * β₂ := by
      simp [N, concatColsTwo, Matrix.mul_apply, Fin.sum_univ_two]
    have hN12 : N 1 2 = τInv 1 0 * β₁ := by
      simp [N, concatColsTwo, Matrix.mul_apply, Fin.sum_univ_two]
    have hN13 : N 1 3 = τInv 1 1 * β₂ := by
      simp [N, concatColsTwo, Matrix.mul_apply, Fin.sum_univ_two]
    have hm12 : d₁' ∣ α₁' * α₂ := cancel_ω₁ (by
      have h := hd_dvd_minor 0 1
      rw [hd01_eq, minorTwo, hN00, hN01, hN10, hN11, mul_zero, sub_zero] at h
      rw [hα₁', show (GCDMonoid.gcd α₁ β₁ * α₁') * α₂ = ω₁ * (α₁' * α₂) by ring] at h
      exact h)
    have hm34 : d₁' ∣ β₁' * β₂ := cancel_ω₁ (by
      have h := hd_dvd_minor 2 3
      rw [hd01_eq] at h
      have hdetU : IsUnit (τInv 0 0 * τInv 1 1 - τInv 0 1 * τInv 1 0) := by
        rw [← Matrix.det_fin_two]; exact Matrix.isUnits_det_units τGL⁻¹
      have hsimp : minorTwo N 2 3 =
          (τInv 0 0 * τInv 1 1 - τInv 0 1 * τInv 1 0) * (ω₁ * (β₁' * β₂)) := by
        rw [minorTwo, hN02, hN03, hN12, hN13]
        calc (τInv 0 0 * β₁) * (τInv 1 1 * β₂) - (τInv 0 1 * β₂) * (τInv 1 0 * β₁)
            = (τInv 0 0 * τInv 1 1 - τInv 0 1 * τInv 1 0) * (β₁ * β₂) := by ring
          _ = (τInv 0 0 * τInv 1 1 - τInv 0 1 * τInv 1 0) * (ω₁ * (β₁' * β₂)) := by
              rw [hβ₁']; ring
      rw [hsimp] at h
      exact hdetU.dvd_mul_left.mp h)
    have hm13 : d₁' ∣ GCDMonoid.lcm α₁ β₁ * τ 1 0 := cancel_ω₁ (by
      have h := hd_dvd_minor 0 2
      rw [hd01_eq] at h
      have hsimp : minorTwo N 0 2 = α₁ * β₁ * τInv 1 0 := by
        rw [minorTwo, hN00, hN10, hN02, hN12]; ring
      rw [hsimp] at h
      calc ω₁ * d₁' ∣ (α₁ * β₁) * τInv 1 0 := h
        _ ∣ (ω₁ * GCDMonoid.lcm α₁ β₁) * τInv 1 0 :=
            mul_dvd_mul_right hlcm_assoc.symm.dvd (τInv 1 0)
        _ = ω₁ * (GCDMonoid.lcm α₁ β₁ * τInv 1 0) := mul_assoc _ _ _
        _ ∣ ω₁ * (GCDMonoid.lcm α₁ β₁ * τ 1 0) :=
            mul_dvd_mul_left ω₁ (mul_dvd_mul_left (GCDMonoid.lcm α₁ β₁) hτ_u21.dvd))
    have hm14 : d₁' ∣ α₁' * β₂ * τInv 1 1 := cancel_ω₁ (by
      have h := hd_dvd_minor 0 3
      rw [hd01_eq] at h
      have hsimp : minorTwo N 0 3 = ω₁ * (α₁' * β₂ * τInv 1 1) := by
        rw [minorTwo, hN00, hN10, hN03, hN13, hα₁']; ring
      rwa [hsimp] at h)
    have hm23 : d₁' ∣ α₂ * β₁' * τInv 0 0 := cancel_ω₁ (by
      have h := hd_dvd_minor 1 2
      rw [hd01_eq] at h
      have hsimp : minorTwo N 1 2 = -(ω₁ * (α₂ * β₁' * τInv 0 0)) := by
        rw [minorTwo, hN01, hN11, hN02, hN12, hβ₁']; ring
      rwa [hsimp, dvd_neg] at h)
    have hm13_alt1 : d₁' ∣ α₂ * β₁' * τInv 1 0 := by
      have hlcm_dvd : GCDMonoid.lcm α₁ β₁ ∣ α₂ * β₁' := cancel_ω₁ (by
        rw [hlcm_assoc.dvd_iff_dvd_left, show ω₁ * (α₂ * β₁') = α₂ * (ω₁ * β₁') by ring, ← hβ₁']
        exact mul_dvd_mul_right hα₁_α₂ β₁)
      exact (hm13.trans (mul_dvd_mul_left _ hτ_u21.symm.dvd)).trans
        (mul_dvd_mul_right hlcm_dvd _)
    have hm13_alt2 : d₁' ∣ α₁' * β₂ * τInv 1 0 := by
      have hlcm_dvd : GCDMonoid.lcm α₁ β₁ ∣ α₁' * β₂ := cancel_ω₁ (by
        rw [hlcm_assoc.dvd_iff_dvd_left, show ω₁ * (α₁' * β₂) = (ω₁ * α₁') * β₂ by ring, ← hα₁']
        exact mul_dvd_mul_left α₁ hβ₁_β₂)
      exact (hm13.trans (mul_dvd_mul_left _ hτ_u21.symm.dvd)).trans
        (mul_dvd_mul_right hlcm_dvd _)
    have hcop_col : IsCoprime (τInv 0 0) (τInv 1 0) := by
      have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 0 0) (gl_mul_inv_val τGL)
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
      exact ⟨τGL.1 0 0, τGL.1 0 1, by linear_combination h⟩
    have hcop_row : IsCoprime (τInv 1 0) (τInv 1 1) := by
      have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 1 1) (gl_inv_mul_val τGL)
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
      exact ⟨τGL.1 0 1, τGL.1 1 1, by linear_combination h⟩
    have hd₁'_α₂β₁' : d₁' ∣ α₂ * β₁' := by
      obtain ⟨r, s, hrs⟩ := hcop_col
      have heq : α₂ * β₁' = (α₂ * β₁' * τInv 0 0) * r + (α₂ * β₁' * τInv 1 0) * s := by
        calc α₂ * β₁' = (α₂ * β₁') * (r * τInv 0 0 + s * τInv 1 0) := by rw [hrs, mul_one]
          _ = (α₂ * β₁' * τInv 0 0) * r + (α₂ * β₁' * τInv 1 0) * s := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left hm23 r) (dvd_mul_of_dvd_left hm13_alt1 s)
    have hd₁'_α₂ : d₁' ∣ α₂ := by
      obtain ⟨r, s, hrs⟩ := hcop_αβ
      have heq : α₂ = (α₁' * α₂) * r + (α₂ * β₁') * s := by
        calc α₂ = α₂ * (r * α₁' + s * β₁') := by rw [hrs, mul_one]
          _ = (α₁' * α₂) * r + (α₂ * β₁') * s := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left hm12 r) (dvd_mul_of_dvd_left hd₁'_α₂β₁' s)
    have hd₁'_α₁'β₂ : d₁' ∣ α₁' * β₂ := by
      obtain ⟨r, s, hrs⟩ := hcop_row
      have heq : α₁' * β₂ = (α₁' * β₂ * τInv 1 0) * r + (α₁' * β₂ * τInv 1 1) * s := by
        calc α₁' * β₂ = (α₁' * β₂) * (r * τInv 1 0 + s * τInv 1 1) := by rw [hrs, mul_one]
          _ = (α₁' * β₂ * τInv 1 0) * r + (α₁' * β₂ * τInv 1 1) * s := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left hm13_alt2 r) (dvd_mul_of_dvd_left hm14 s)
    have hd₁'_β₂ : d₁' ∣ β₂ := by
      obtain ⟨r, s, hrs⟩ := hcop_αβ
      have heq : β₂ = (α₁' * β₂) * r + (β₁' * β₂) * s := by
        calc β₂ = β₂ * (r * α₁' + s * β₁') := by rw [hrs, mul_one]
          _ = (α₁' * β₂) * r + (β₁' * β₂) * s := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left hd₁'_α₁'β₂ r) (dvd_mul_of_dvd_left hm34 s)
    exact dvd_gcd hd₁'_α₂ (dvd_gcd hd₁'_β₂ hm13)
  have hω₂_dvd_d₁' : ω₂ ∣ d₁' := by
    rw [hd01_eq] at hω_dvd_d
    obtain ⟨k, hk⟩ := hω_dvd_d
    exact ⟨k, mul_left_cancel₀ hω₁_ne (by linear_combination hk)⟩
  have hd1_d1' : Associated (d 1) d₁' := ⟨u₀, by simp [d₁', mul_comm]⟩
  have hass_d1 : Associated (d 1) ω₂ :=
    hd1_d1'.trans (associated_of_dvd_dvd hd₁'_dvd_ω₂ hω₂_dvd_d₁')
  obtain ⟨v₀, hv₀⟩ := hass_d0.symm
  obtain ⟨v₁, hv₁⟩ := hass_d1.symm
  let Vdiag : GL (Fin 2) R :=
    ⟨Matrix.diagonal ![(v₀ : R), (v₁ : R)], Matrix.diagonal ![(↑v₀⁻¹ : R), (↑v₁⁻¹ : R)],
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
         congr 1; ext i; fin_cases i <;> simp,
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
         congr 1; ext i; fin_cases i <;> simp⟩
  have hD₀_st : IsSmithTransform D₀ U Vdiag⁻¹ ω₁ ω₂ := by
    rw [isSmithTransform_def]
    refine ⟨?_, hω_chain, gcd_mem_nonAssocSet _ _, gcd_mem_nonAssocSet _ _⟩
    simp only [D₀, inv_inv, Vdiag, Matrix.mul_assoc]
    congr 1
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [hv₀, hv₁]
    · simp [Matrix.diagonal_apply_ne _ hij]
  obtain ⟨W₀, hW⟩ := (isStrongRightAssociate_def D D₀).mp
    (matrix_isStrongRightAssociate_of_isLeftGCD (Or.inl hAdet) hD_gcd hD₀_gcd)
  let W : GL (Fin 2) R :=
    ⟨W₀.1, (W₀⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ).1, Units.mul_inv W₀, Units.inv_mul W₀⟩
  have hD_st : IsSmithTransform D U (W⁻¹ * Vdiag⁻¹) ω₁ ω₂ := by
    rw [isSmithTransform_def]
    refine ⟨?_, hω_chain, gcd_mem_nonAssocSet _ _, gcd_mem_nonAssocSet _ _⟩
    calc D = D₀ * (W : Matrix (Fin 2) (Fin 2) R) := hW
      _ = ((↑U⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![ω₁, ω₂] *
            (↑(Vdiag⁻¹)⁻¹ : Matrix (Fin 2) (Fin 2) R)) * (W : Matrix (Fin 2) (Fin 2) R) := by
          rw [((isSmithTransform_def D₀ U Vdiag⁻¹ ω₁ ω₂).mp hD₀_st).1]
      _ = (↑U⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![ω₁, ω₂] *
            (↑(W⁻¹ * Vdiag⁻¹)⁻¹ : Matrix (Fin 2) (Fin 2) R) := by
          simp [Matrix.mul_assoc]
  exact isSmithNormalForm_fin_two_iff.mpr ⟨U, W⁻¹ * Vdiag⁻¹, hD_st⟩

/-- Left coprimality criterion for nonsingular $2 \times 2$ matrices over a commutative elementary
divisor domain with normalized GCDs. -/
theorem fact1_part2 {R : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    (hEDR : IsElementaryDivisorRing R) {A B : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) :
    let τ : Matrix (Fin 2) (Fin 2) R := (P_B * P_A⁻¹ : GL (Fin 2) R)
    IsLeftCoprime A B ↔
      GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂ (GCDMonoid.lcm α₁ β₁ * τ 1 0)) = 1 := by
  intro τ
  let _ : IsBezout R := isBezout_of_isElementaryDivisorRing hEDR
  obtain ⟨D, _, _, hD_gcd, -⟩ := exists_isLeftGCD_bezout_of_isBezout A B
  have hsnf := fact1_part1 hEDR hA hB hAdet hBdet D hD_gcd
  obtain ⟨P_D, Q_D, hD_st⟩ := isSmithNormalForm_fin_two_iff.mp hsnf
  constructor
  · intro hcop
    have hDu : IsUnit D := hD_gcd.isUnit_of_isLeftCoprime hcop
    have h11 : IsSmithTransform D (hDu.unit)⁻¹ 1 1 1 :=
      (isSmithTransform_def D (hDu.unit)⁻¹ 1 1 1).mpr
        ⟨by rw [show (Matrix.diagonal ![(1 : R), 1]) = 1 from by
          ext i j; fin_cases i <;> fin_cases j <;> simp]; simp,
          dvd_rfl, one_mem_nonAssocSet R, one_mem_nonAssocSet R⟩
    exact (hD_st.eq_of_isSmithTransform h11).2
  · intro hω₂
    rw [hω₂] at hD_st
    have hω₁_u : IsUnit (GCDMonoid.gcd α₁ β₁) :=
      isUnit_of_dvd_one (isSmithTransform_iff.mp hD_st).2.1
    exact hD_gcd.isLeftCoprime_of_isUnit ((Matrix.isUnit_iff_isUnit_det D).mpr
      ((hD_st.associated_det).isUnit_iff.mp (by simpa using hω₁_u)))

/-- Combined Smith normal form formula for $(A, B)_l$ and left coprimality criterion for
nonsingular $2 \times 2$ matrices over a commutative elementary divisor domain with normalized
GCDs. -/
theorem fact1 {R : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    (hEDR : IsElementaryDivisorRing R) {A B : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) :
    let τ : Matrix (Fin 2) (Fin 2) R := (P_B * P_A⁻¹ : GL (Fin 2) R)
    let ω₁ := GCDMonoid.gcd α₁ β₁
    let ω₂ := GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂ (GCDMonoid.lcm α₁ β₁ * τ 1 0))
    (∀ D : Matrix (Fin 2) (Fin 2) R, IsLeftGCD A B D → IsSmithNormalForm D ![ω₁, ω₂]) ∧
      (IsLeftCoprime A B ↔ ω₂ = 1) :=
  ⟨fact1_part1 hEDR hA hB hAdet hBdet, fact1_part2 hEDR hA hB hAdet hBdet⟩

/-- Specialization of `fact1_part1` to `snfPair` over a commutative PID with normalized GCDs. -/
theorem fact1_part1_snfPair {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizedGCDMonoid R] {A B : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) :
    let τ : Matrix (Fin 2) (Fin 2) R := (P_B * P_A⁻¹ : GL (Fin 2) R)
    let ω₁ := GCDMonoid.gcd α₁ β₁
    let ω₂ := GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂ (GCDMonoid.lcm α₁ β₁ * τ 1 0))
    ∀ D : Matrix (Fin 2) (Fin 2) R, IsLeftGCD A B D → snfPair D = (ω₁, ω₂) := by
  intro τ ω₁ ω₂ D hD_gcd
  obtain ⟨P, Q, hPQ⟩ := isSmithNormalForm_fin_two_iff.mp
    (fact1_part1 (isElementaryDivisorRing_of_isPrincipalIdealRing R) hA hB hAdet hBdet D hD_gcd)
  exact hPQ.snfPair_eq

end FactOne

section ErratumTwo

/-- Subset of $\mathrm{GL}_2(R)$ in which the $(2, 1)$-entry equals
$\beta_2 / \gcd(\beta_2, \alpha_1)$ times the $(1, 2)$-entry. -/
def LSetLiteral {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (α₁ β₂ : R) :
    Set (GL (Fin 2) R) :=
  {L : GL (Fin 2) R |
    (L : Matrix (Fin 2) (Fin 2) R) 1 0 = quotGCD β₂ α₁ * (L : Matrix (Fin 2) (Fin 2) R) 0 1}

theorem LSetLiteral_def {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (α₁ β₂ : R) :
    LSetLiteral α₁ β₂ = {L : GL (Fin 2) R |
      (L : Matrix (Fin 2) (Fin 2) R) 1 0 = quotGCD β₂ α₁ * (L : Matrix (Fin 2) (Fin 2) R) 0 1} := by
  unfold LSetLiteral; rfl

/-- Counterexample on `Matrix (Fin 2) (Fin 2) ℤ` showing that under `LSetLiteral`, the
"only if" direction of left divisibility fails. -/
theorem erratum_LSet_l12_counterexample_int :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![2, 2]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 2]
    let P_B : GL (Fin 2) ℤ := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> decide,
      by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
    A.det ≠ 0 ∧ B.det ≠ 0 ∧ IsSmithTransform A 1 1 2 2 ∧ IsSmithTransform B P_B 1 1 2 ∧
      IsLeftDivisor B A ∧ (1 : ℤ) ∣ 2 ∧ (2 : ℤ) ∣ 2 ∧
      P_B * (1 : GL (Fin 2) ℤ)⁻¹ ∈ LSet (2 : ℤ) 2 ∧
      P_B * (1 : GL (Fin 2) ℤ)⁻¹ ∉ LSetLiteral (2 : ℤ) 2 := by
  dsimp only
  let P_B : GL (Fin 2) ℤ := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  have hA : IsSmithTransform (Matrix.diagonal ![(2 : ℤ), 2]) 1 1 2 2 :=
    (isSmithTransform_def _ 1 1 2 2).mpr ⟨by simp, dvd_rfl,
      mem_nonAssocSet_int_iff.mpr (by decide), mem_nonAssocSet_int_iff.mpr (by decide)⟩
  have hB : IsSmithTransform !![(1 : ℤ), 0; -1, 2] P_B 1 1 2 :=
    (isSmithTransform_def _ P_B 1 1 2).mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide, ⟨2, by ring⟩,
      mem_nonAssocSet_int_iff.mpr (by decide), mem_nonAssocSet_int_iff.mpr (by decide)⟩
  have hBA : IsLeftDivisor !![(1 : ℤ), 0; -1, 2] (Matrix.diagonal ![2, 2]) :=
    (isLeftDivisor_def _ _).mpr
      ⟨!![2, 0; 1, 1], by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  have hL : P_B * (1 : GL (Fin 2) ℤ)⁻¹ ∈ LSet (2 : ℤ) 2 := by
    rw [mem_LSet_iff_dvd_mul (Or.inl (by decide : (2 : ℤ) ≠ 0))]; simp [P_B]
  have hnotL : P_B * (1 : GL (Fin 2) ℤ)⁻¹ ∉ LSetLiteral (2 : ℤ) 2 := by
    rw [LSetLiteral_def, Set.mem_ofPred_eq]
    have h01 :
        ((P_B * (1 : GL (Fin 2) ℤ)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
      simp [P_B]
    have h10 :
        ((P_B * (1 : GL (Fin 2) ℤ)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
      simp [P_B]
    rw [h01, h10, mul_zero]; decide
  exact ⟨by decide, by decide, hA, hB, hBA, ⟨2, by ring⟩, dvd_rfl, hL, hnotL⟩

end ErratumTwo

end TransformationSets

end Papers.arxiv_2209_01408
