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
2. **Non-uniqueness bound (`property_two_two`)**, **left divisibility criteria (`fact2`,
   `fact2_iff_exists_mul`)**, and **left divisor family (`fact3`)** for $2 \times 2$ matrices with
   prescribed Smith normal form $\mathrm{diag}(\beta_1, \beta_2)$.
3. **Matrix factorization and divisibility helpers**: Bézout coprime lifting
   (`exists_coprime_dvd_add_mul`), $2 \times 2$ invertible matrix factorization
   (`exists_gl_mul_eq_of_gcd_dvd`), and universal divisor criteria
   (`mon_thm_five_three_all_divisors`, `mon_thm_five_three_diag_sq`).
4. **Left GCD invariant factors and coprimality criterion (`fact1_part1`, `fact1_part2`,
   `fact1`)**: explicit Smith normal form
   $\mathrm{diag}((\alpha_1, \beta_1), (\alpha_2, \beta_2, [\alpha_1, \beta_1]\tau_{21}))$ of
   $(A, B)_l$ for nonsingular $2 \times 2$ matrices over a commutative PID.
5. **Statement-discrepancy witness (`LSetLiteral`, `erratum_LSet_l12_counterexample_int`)**:
   counterexample on `Matrix (Fin 2) (Fin 2) ℤ` showing that coupling the $(2, 1)$-entry of
   $\mathbf{L}_{\alpha_1, \beta_2}$ to the $(1, 2)$-entry $l_{12}$ rather than an independent
   parameter $l_{21} \in R$ violates the "only if" direction of left divisibility.

## Main declarations

* `Papers.arxiv_2209_01408.quotGCD`, `Papers.arxiv_2209_01408.LSet`: canonical quotient
  $a / \gcd(a, b)$ and transformation set
  $\mathbf{L}_{\alpha_1, \beta_2} \subseteq \mathrm{GL}_2(R)$, with subgroup closure
  (`one_mem_LSet`, `mul_mem_LSet`, `inv_mem_LSet`).
* `Papers.arxiv_2209_01408.property_two_two`, `Papers.arxiv_2209_01408.fact2`,
  `Papers.arxiv_2209_01408.fact2_iff_exists_mul`, `Papers.arxiv_2209_01408.fact3`: left
  transforming matrix comparison, left divisibility criteria, and parameterization of left divisors
  with prescribed Smith normal form.
* `Papers.arxiv_2209_01408.mon_thm_five_three_all_divisors`,
  `Papers.arxiv_2209_01408.mon_thm_five_three_diag_sq`,
  `Papers.arxiv_2209_01408.exists_coprime_dvd_add_mul`,
  `Papers.arxiv_2209_01408.exists_gl_mul_eq_of_gcd_dvd`: divisibility and $\mathrm{GL}_2(R)$
  factorization lemmas used in the adequacy proofs.
* `Papers.arxiv_2209_01408.fact1_part1`, `Papers.arxiv_2209_01408.fact1_part2`,
  `Papers.arxiv_2209_01408.fact1`: Smith normal form of $(A, B)_l$ and left coprimality
  characterization for nonsingular $2 \times 2$ matrices over a commutative PID.
* `Papers.arxiv_2209_01408.LSetLiteral`,
  `Papers.arxiv_2209_01408.erratum_LSet_l12_counterexample_int`: literal $(1, 2)$-coupled set
  and integer counterexample.

## Source correspondence

* Section 2, Equation `(3)`: `quotGCD`, `LSet`, `LSetLiteral`.
* Section 2, Fact 1: `fact1_part1`, `fact1_part2`, `fact1`.
* Section 2, Fact 2: `fact2`, `fact2_iff_exists_mul`.
* Section 2, Fact 3: `fact3`.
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
  rw [hdiv_iff, mem_LSet_iff_dvd_mul hne]; constructor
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
$\mathrm{diag}(\beta_1, \beta_2)$ over a commutative PID with normalized GCDs, where
$\beta_1 \mid \beta_2$, $\beta_1 \mid \alpha_1$, $\beta_2 \mid \alpha_2$, and
$\beta_2 \ne 0 \lor \alpha_1 \ne 0$. -/
theorem fact3 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizedGCDMonoid R] {A : Matrix (Fin 2) (Fin 2) R} {P_A Q_A : GL (Fin 2) R}
    {α₁ α₂ β₁ β₂ : R} (hA : IsSmithTransform A P_A Q_A α₁ α₂)
    (hβ_norm₁ : β₁ ∈ nonAssocSet R) (hβ_norm₂ : β₂ ∈ nonAssocSet R) (hβ : β₁ ∣ β₂)
    (hβα₁ : β₁ ∣ α₁) (hβα₂ : β₂ ∣ α₂) (hne : β₂ ≠ 0 ∨ α₁ ≠ 0) (M : Matrix (Fin 2) (Fin 2) R) :
    (IsLeftDivisor M A ∧ snfPair M = (β₁, β₂)) ↔
      ∃ L ∈ LSet α₁ β₂, ∃ Q : GL (Fin 2) R,
        M = (↑(L * P_A)⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![β₁, β₂] * Q.1 := by
  constructor
  · rintro ⟨hMA, hsnf⟩
    obtain ⟨P_M, Q_M, hPM⟩ := exists_isSmithTransform_snfPair M
    rw [hsnf] at hPM
    refine ⟨P_M * P_A⁻¹, ((fact2 hA hPM hne).mp hMA).2.2, Q_M⁻¹, ?_⟩
    rw [show (P_M * P_A⁻¹) * P_A = P_M by simp [mul_assoc]]
    exact (isSmithTransform_def M P_M Q_M β₁ β₂ |>.mp hPM).1
  · rintro ⟨L, hL, Q, rfl⟩
    have hM : IsSmithTransform
        ((↑(L * P_A)⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![β₁, β₂] * Q.1)
        (L * P_A) Q⁻¹ β₁ β₂ :=
      (isSmithTransform_def _ (L * P_A) Q⁻¹ β₁ β₂).mpr ⟨by simp, hβ, hβ_norm₁, hβ_norm₂⟩
    exact ⟨(fact2 hA hM hne).mpr ⟨hβα₁, hβα₂, by simpa [mul_assoc] using hL⟩, hM.snfPair_eq⟩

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

private lemma common_dvd_quotGCD_dvd_entry {R : Type*} [CommRing R] [IsDomain R]
    [IsBezout R] [NormalizedGCDMonoid R] {ω₂ α₁ β₁ t : R}
    (hω₂_ne : ω₂ ≠ 0) (hα₁_ne : α₁ ≠ 0) (hβ₁_ne : β₁ ≠ 0)
    (hdiv : ω₂ ∣ GCDMonoid.lcm α₁ β₁ * t)
    {d : R} (hd₁ : d ∣ quotGCD ω₂ α₁) (hd₂ : d ∣ quotGCD ω₂ β₁) : d ∣ t := by
  let g₁ := GCDMonoid.gcd ω₂ α₁; let g₂ := GCDMonoid.gcd ω₂ β₁
  have hg₁_ne : g₁ ≠ 0 := fun h0 => hα₁_ne (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_right ω₂ α₁))
  have hg₂_ne : g₂ ≠ 0 := fun h0 => hβ₁_ne (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_right ω₂ β₁))
  obtain ⟨α₁', hα₁'⟩ := GCDMonoid.gcd_dvd_right ω₂ α₁
  obtain ⟨β₁', hβ₁'⟩ := GCDMonoid.gcd_dvd_right ω₂ β₁
  have hd_α₁' := (isCoprime_div_gcd (x := ω₂) (y := α₁) rfl hg₁_ne
    (gcd_mul_quotGCD ω₂ α₁).symm hα₁').of_isCoprime_of_dvd_left hd₁
  have hd_β₁' := (isCoprime_div_gcd (x := ω₂) (y := β₁) rfl hg₂_ne
    (gcd_mul_quotGCD ω₂ β₁).symm hβ₁').of_isCoprime_of_dvd_left hd₂
  obtain ⟨m, hm⟩ := hd₁.trans (quotGCD_dvd_left ω₂ α₁)
  have hd0 : d ≠ 0 := fun h0 => hω₂_ne (by simp [hm, h0])
  have hg₁_m : g₁ ∣ m := by
    obtain ⟨k₁, hk₁⟩ := hd₁; refine ⟨k₁, mul_left_cancel₀ hd0 ?_⟩
    rw [mul_left_comm, ← hk₁, gcd_mul_quotGCD, hm]
  have hg₂_m : g₂ ∣ m := by
    obtain ⟨k₂, hk₂⟩ := hd₂; refine ⟨k₂, mul_left_cancel₀ hd0 ?_⟩
    rw [mul_left_comm, ← hk₂, gcd_mul_quotGCD, hm]
  let L := GCDMonoid.lcm g₁ g₂
  have hL_ne : L ≠ 0 := fun h0 =>
    (mul_ne_zero hg₁_ne hg₂_ne) (zero_dvd_iff.mp (h0 ▸ lcm_dvd_mul g₁ g₂))
  have hlcm_dvd : GCDMonoid.lcm α₁ β₁ ∣ L * α₁' * β₁' := by
    refine lcm_dvd ?_ ?_
    · conv_lhs => rw [hα₁']
      rw [show L * α₁' * β₁' = (L * β₁') * α₁' by ring]
      exact mul_dvd_mul_right (dvd_mul_of_dvd_left (dvd_lcm_left g₁ g₂) β₁') α₁'
    · conv_lhs => rw [hβ₁']
      rw [show L * α₁' * β₁' = (L * α₁') * β₁' by ring]
      exact mul_dvd_mul_right (dvd_mul_of_dvd_left (dvd_lcm_right g₁ g₂) α₁') β₁'
  obtain ⟨r, hr⟩ := hlcm_dvd
  have hd_prod : d * L ∣ L * (α₁' * β₁' * t) := by
    refine (hm ▸ mul_dvd_mul_left d (lcm_dvd hg₁_m hg₂_m)).trans (hdiv.trans ?_)
    exact ⟨r, by rw [show L * (α₁' * β₁' * t) = (L * α₁' * β₁') * t by ring, hr]; ring⟩
  obtain ⟨k, hk⟩ := hd_prod
  exact (hd_α₁'.mul_right hd_β₁').dvd_of_dvd_mul_left ⟨k, mul_left_cancel₀ hL_ne (by
    have hLdk : L * (d * k) = (d * L) * k := by ring
    rw [hLdk, ← hk])⟩

/-- Smith normal form of the left greatest common divisor $(A, B)_l$ for nonsingular $2 \times 2$
matrices $A, B$ over a commutative PID with normalized GCDs. -/
theorem fact1_part1 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizedGCDMonoid R] {A B : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) :
    let τ : Matrix (Fin 2) (Fin 2) R := (P_B * P_A⁻¹ : GL (Fin 2) R)
    let ω₁ := GCDMonoid.gcd α₁ β₁
    let ω₂ := GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂ (GCDMonoid.lcm α₁ β₁ * τ 1 0))
    ∀ D : Matrix (Fin 2) (Fin 2) R, IsLeftGCD A B D → snfPair D = (ω₁, ω₂) := by
  intro τ ω₁ ω₂ D hD_gcd
  rw [isLeftGCD_def, isLeftCommonDivisor_def] at hD_gcd
  obtain ⟨hα₁_ne, hα₂_ne⟩ := hA.ne_zero_of_det_ne_zero hAdet
  obtain ⟨hβ₁_ne, _⟩ := hB.ne_zero_of_det_ne_zero hBdet
  have hω₂_ne : ω₂ ≠ 0 := fun h0 => hα₂_ne (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_left α₂ _))
  have hω_chain : ω₁ ∣ ω₂ := dvd_gcd
    ((GCDMonoid.gcd_dvd_left α₁ β₁).trans (isSmithTransform_iff.mp hA).2.1)
    (dvd_gcd ((GCDMonoid.gcd_dvd_right α₁ β₁).trans (isSmithTransform_iff.mp hB).2.1)
      (dvd_mul_of_dvd_left ((GCDMonoid.gcd_dvd_left α₁ β₁).trans (dvd_lcm_left α₁ β₁)) _))
  obtain ⟨P_D, Q_D, δ₁, δ₂, hD⟩ := exists_isSmithTransform D
  obtain ⟨hδ₁_ne, _⟩ := hD.ne_zero_of_det_ne_zero
    (fun h0 => hAdet (zero_dvd_iff.mp (h0 ▸ hD_gcd.1.1.det_dvd)))
  have hf2A := (fact2 hA hD (Or.inr hα₁_ne)).mp hD_gcd.1.1
  have hf2B := (fact2 hB hD (Or.inr hβ₁_ne)).mp hD_gcd.1.2
  have hδ₁_dvd_ω₁ : δ₁ ∣ ω₁ := dvd_gcd hf2A.1 hf2B.1
  have hδ₂_dvd_ω₂ : δ₂ ∣ ω₂ := by
    refine dvd_gcd hf2A.2.1 (dvd_gcd hf2B.2.1 ?_)
    let X : GL (Fin 2) R := P_D * P_A⁻¹; let Y : GL (Fin 2) R := P_D * P_B⁻¹
    let τGL : GL (Fin 2) R := P_B * P_A⁻¹
    have hX10 : X.1 1 0 = Y.1 1 0 * τGL.1 0 0 + Y.1 1 1 * τGL.1 1 0 := by
      rw [show X = Y * τGL by simp [X, Y, τGL, mul_assoc],
        Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    let L := GCDMonoid.lcm α₁ β₁
    have hdivX_L : δ₂ ∣ X.1 1 0 * L := by
      obtain ⟨k, hk⟩ := dvd_lcm_left α₁ β₁
      change δ₂ ∣ X.1 1 0 * GCDMonoid.lcm α₁ β₁
      rw [hk, ← mul_assoc]; exact dvd_mul_of_dvd_left
        ((mem_LSet_iff_dvd_mul (Or.inr hα₁_ne)).mp hf2A.2.2) k
    have hdivY_L : δ₂ ∣ Y.1 1 0 * L := by
      obtain ⟨k, hk⟩ := dvd_lcm_right α₁ β₁
      change δ₂ ∣ Y.1 1 0 * GCDMonoid.lcm α₁ β₁
      rw [hk, ← mul_assoc]; exact dvd_mul_of_dvd_left
        ((mem_LSet_iff_dvd_mul (Or.inr hβ₁_ne)).mp hf2B.2.2) k
    have hY11 : δ₂ ∣ Y.1 1 1 * (L * τ 1 0) := by
      rw [show Y.1 1 1 * (L * τ 1 0) = (X.1 1 0 * L) - τGL.1 0 0 * (Y.1 1 0 * L) by
        rw [show τ 1 0 = τGL.1 1 0 from rfl, hX10]; ring]
      exact dvd_sub hdivX_L (dvd_mul_of_dvd_right hdivY_L _)
    have hY10 : δ₂ ∣ Y.1 1 0 * (L * τ 1 0) := by
      rw [show Y.1 1 0 * (L * τ 1 0) = (Y.1 1 0 * L) * τ 1 0 by ring]
      exact dvd_mul_of_dvd_left hdivY_L _
    obtain ⟨u, hu⟩ := Matrix.isUnits_det_units Y
    exact Units.dvd_mul_left.mp (by
      rw [hu, Matrix.det_fin_two, show (Y.1 0 0 * Y.1 1 1 - Y.1 0 1 * Y.1 1 0) * (L * τ 1 0) =
          Y.1 0 0 * (Y.1 1 1 * (L * τ 1 0)) - Y.1 0 1 * (Y.1 1 0 * (L * τ 1 0)) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hY11 _) (dvd_mul_of_dvd_right hY10 _))
  have hE_exists : ∃ E : Matrix (Fin 2) (Fin 2) R,
      IsLeftCommonDivisor E A B ∧ ∃ P_E Q_E, IsSmithTransform E P_E Q_E ω₁ ω₂ := by
    let τGL : GL (Fin 2) R := P_B * P_A⁻¹
    have huv : IsCoprime (τGL.1 1 1) (-τGL.1 1 0) := by
      have hdet_u : IsUnit τGL.1.det := Matrix.isUnits_det_units τGL
      rw [Matrix.det_fin_two] at hdet_u
      exact ⟨↑hdet_u.unit⁻¹ * τGL.1 0 0, ↑hdet_u.unit⁻¹ * τGL.1 0 1, by
        have h1 : (↑hdet_u.unit⁻¹ : R) * (τGL.1 0 0 * τGL.1 1 1 - τGL.1 0 1 * τGL.1 1 0) = 1 :=
          hdet_u.val_inv_mul
        linear_combination h1⟩
    have hω₂_dvd : ω₂ ∣ GCDMonoid.lcm α₁ β₁ * τGL.1 1 0 :=
      (GCDMonoid.gcd_dvd_right α₂ (GCDMonoid.gcd β₂ (GCDMonoid.lcm α₁ β₁ * τ 1 0))).trans
        (GCDMonoid.gcd_dvd_right β₂ (GCDMonoid.lcm α₁ β₁ * τ 1 0))
    have hg_div : ∀ d : R, d ∣ quotGCD ω₂ α₁ → d ∣ quotGCD ω₂ β₁ → d ∣ -τGL.1 1 0 :=
      fun d hd1 hd2 => (common_dvd_quotGCD_dvd_entry hω₂_ne hα₁_ne hβ₁_ne hω₂_dvd hd1 hd2).neg_right
    obtain ⟨x, y, hxy, hx_div, hy_div⟩ := exists_coprime_dvd_add_mul huv hg_div
    obtain ⟨p, q, hpq⟩ := hxy
    let X : GL (Fin 2) R := mkGLTwo hpq
    let P_E : GL (Fin 2) R := X * P_A
    let E : Matrix (Fin 2) (Fin 2) R := P_E⁻¹.1 * Matrix.diagonal ![ω₁, ω₂]
    have hE_st : IsSmithTransform E P_E 1 ω₁ ω₂ :=
      (isSmithTransform_def E P_E 1 ω₁ ω₂).mpr
        ⟨by simp [E], hω_chain, gcd_mem_nonAssocSet _ _, gcd_mem_nonAssocSet _ _⟩
    have hEA : IsLeftDivisor E A := (fact2 hA hE_st (Or.inr hα₁_ne)).mpr
      ⟨GCDMonoid.gcd_dvd_left α₁ β₁, GCDMonoid.gcd_dvd_left _ _, by
        rw [show P_E * P_A⁻¹ = X by simp [P_E, mul_assoc], mem_LSet_iff]
        simpa [X, mkGLTwo_val] using hx_div⟩
    have hEB : IsLeftDivisor E B := (fact2 hB hE_st (Or.inr hβ₁_ne)).mpr
      ⟨GCDMonoid.gcd_dvd_right α₁ β₁,
        (GCDMonoid.gcd_dvd_right _ _).trans (GCDMonoid.gcd_dvd_left _ _), by
        rw [show P_E * P_B⁻¹ = X * τGL⁻¹ by simp [P_E, τGL, mul_assoc], mem_LSet_iff,
          Matrix.GeneralLinearGroup.coe_mul, gl_fin_two_inv_eq_adjugate τGL, Matrix.mul_smul,
          Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.adjugate_fin_two]
        simp only [X, mkGLTwo_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact dvd_mul_of_dvd_right (by simpa [mul_comm, add_comm] using hy_div) _⟩
    exact ⟨E, (isLeftCommonDivisor_def E A B).mpr ⟨hEA, hEB⟩, P_E, 1, hE_st⟩
  obtain ⟨E, hE_cd, P_E, Q_E, hE_st⟩ := hE_exists
  have hED := (fact2 hD hE_st (Or.inr hδ₁_ne)).mp (hD_gcd.2 E hE_cd)
  rw [hD.snfPair_eq,
    eq_of_dvd_of_mem_nonAssocSet (isSmithTransform_def D P_D Q_D δ₁ δ₂ |>.mp hD).2.2.1
      (gcd_mem_nonAssocSet _ _) hδ₁_dvd_ω₁ hED.1,
    eq_of_dvd_of_mem_nonAssocSet (isSmithTransform_def D P_D Q_D δ₁ δ₂ |>.mp hD).2.2.2
      (gcd_mem_nonAssocSet _ _) hδ₂_dvd_ω₂ hED.2.1]

/-- Left coprimality criterion for nonsingular $2 \times 2$ matrices over a commutative PID with
normalized GCDs. -/
theorem fact1_part2 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizedGCDMonoid R] {A B : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) :
    let τ : Matrix (Fin 2) (Fin 2) R := (P_B * P_A⁻¹ : GL (Fin 2) R)
    IsLeftCoprime A B ↔
      GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂ (GCDMonoid.lcm α₁ β₁ * τ 1 0)) = 1 := by
  intro τ
  obtain ⟨D, _, _, hD_gcd, -⟩ := exists_isLeftGCD_bezout_of_isBezout A B
  have hsnf := fact1_part1 hA hB hAdet hBdet D hD_gcd
  constructor
  · intro hcop
    have hDu : IsUnit D := hD_gcd.isUnit_of_isLeftCoprime hcop
    have hD_st : IsSmithTransform D (hDu.unit)⁻¹ 1 1 1 :=
      (isSmithTransform_def D (hDu.unit)⁻¹ 1 1 1).mpr
        ⟨by rw [show (Matrix.diagonal ![(1 : R), 1]) = 1 from by
          ext i j; fin_cases i <;> fin_cases j <;> simp]; simp,
          dvd_rfl, one_mem_nonAssocSet R, one_mem_nonAssocSet R⟩
    have h11 : snfPair D = (1, 1) := hD_st.snfPair_eq
    exact (Prod.mk.inj (hsnf.symm.trans h11)).2
  · intro hω₂
    obtain ⟨P_D, Q_D, hD_st⟩ := exists_isSmithTransform_snfPair D
    rw [hsnf, hω₂] at hD_st
    have hω₁_u : IsUnit (GCDMonoid.gcd α₁ β₁) :=
      isUnit_of_dvd_one (isSmithTransform_iff.mp hD_st).2.1
    exact hD_gcd.isLeftCoprime_of_isUnit ((Matrix.isUnit_iff_isUnit_det D).mpr
      ((hD_st.associated_det).isUnit_iff.mp (by simpa using hω₁_u)))

/-- Combined Smith normal form formula for $(A, B)_l$ and left coprimality criterion for
nonsingular $2 \times 2$ matrices over a commutative PID with normalized GCDs. -/
theorem fact1 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizedGCDMonoid R] {A B : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) :
    let τ : Matrix (Fin 2) (Fin 2) R := (P_B * P_A⁻¹ : GL (Fin 2) R)
    let ω₁ := GCDMonoid.gcd α₁ β₁
    let ω₂ := GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂ (GCDMonoid.lcm α₁ β₁ * τ 1 0))
    (∀ D : Matrix (Fin 2) (Fin 2) R, IsLeftGCD A B D → snfPair D = (ω₁, ω₂)) ∧
      (IsLeftCoprime A B ↔ ω₂ = 1) :=
  ⟨fact1_part1 hA hB hAdet hBdet, fact1_part2 hA hB hAdet hBdet⟩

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
