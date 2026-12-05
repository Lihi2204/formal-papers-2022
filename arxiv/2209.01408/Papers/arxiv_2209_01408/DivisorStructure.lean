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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2209_01408.Adequacy
public import Papers.arxiv_2209_01408.SmithNormalForm
public import Papers.arxiv_2209_01408.TransformationSets

import PaperLib.RingTheory.Bezout.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Structure of Matrix Left Divisors with Nontrivial Left Common Divisors

This module formalizes, in Lean with standard axioms, the ideal-divisibility bridge and the
structural characterizations of $2 \times 2$ matrix left divisors sharing nontrivial left common
divisors for V. Bovdi and V. Shchedryk, "Adequacy of nonsingular matrices over commutative
principal ideal domains" (arXiv:2209.01408v2):

1. **Matrix ideal–divisibility bridge**: equivalence between principal right ideal inclusion and
   left divisibility (`rightIdeal_le_iff_isLeftDivisor`,
   `matrix_rightIdeal_le_iff_isLeftDivisor`), between right-ideal coprimality
   $B R^{n \times n} + A R^{n \times n} = R^{n \times n}$ and `IsLeftCoprime A B` over commutative
   Bézout domains (`matrix_rightIdeal_sup_eq_top_iff_isLeftCoprime`), and divisibility
   characterizations of Bovdi–Shchedryk and Gatalevych left-adequate matrix decompositions
   (`matrix_isLeftAdequateDecomp_iff`, `matrix_isGatalevychLeftAdequateDecomp_iff`).
2. **Difference-spectrum product (`diffSpectrumProd`)**: product of all normalized irreducibles in
   $\Sigma(\sigma_2) \setminus \Sigma(\alpha_1)$ for $\sigma_2 \ne 0$ (guarded by $0$ at
   $\sigma_2 = 0$), together with divisibility, coprimality, and spectral-inclusion criteria.
3. **Characterization of matrices whose non-unit left divisors meet $A$ (`theorem2_iff_dvd`,
   `theorem2`, `theorem2_transform_indep`)**: spectral and left transforming matrix criterion for
   nonsingular $A, S \in R^{2 \times 2}$ over a commutative PID, together with independence from
   the choices of $P_A, P_S \in \mathrm{GL}_2(R)$.
4. **Spectral inclusion into the left GCD (`lemma2`)**: if $B = S T$ and every non-unit left
   divisor of $S$ is not left coprime to $A$, then $\Sigma(S) \subseteq \Sigma((A, B)_l)$.
5. **Compatibility criterion for left divisors of $B$ (`lemma3_iff_dvd`, `lemma3`,
   `lemma3_exists_leftDivisor`, `lemma3_transform_indep`)**: joint divisibility condition
   $\gcd(\sigma_2 / \gcd(\sigma_2, \beta_1),
   \prod_{q \in \Sigma(\sigma_2) \setminus \Sigma(\alpha_1)} q) \mid \tau_{21}$
   on $\tau = P_B P_A^{-1}$, existential construction of compatible left divisors $S$ of $B$ with
   prescribed Smith normal form $\mathrm{diag}(\sigma_1, \sigma_2)$, and invariance under changes
   of transforming matrices.
6. **Non-unit left divisor boundary witness (`unit_leftDivisor_isLeftCoprime_int`)**: explicit
   witness on `Matrix (Fin 2) (Fin 2) ℤ` showing that unit left divisors such as $I_2$ are always
   left coprime to $A = \mathrm{diag}(2, 2)$, explaining why quantification over left divisors $L$
   of $S$ restricts to non-units $\neg\,\mathrm{IsUnit}\ L$.

## Main declarations

* `Papers.arxiv_2209_01408.matrix_rightIdeal_le_iff_isLeftDivisor`,
  `Papers.arxiv_2209_01408.matrix_rightIdeal_sup_eq_top_iff_isLeftCoprime`,
  `Papers.arxiv_2209_01408.matrix_isLeftAdequateDecomp_iff`,
  `Papers.arxiv_2209_01408.matrix_isGatalevychLeftAdequateDecomp_iff`: matrix right-ideal to
  left-divisibility / left-coprimality dictionary over commutative Bézout domains.
* `Papers.arxiv_2209_01408.diffSpectrumProd`: product of elements of
  $\Sigma(\sigma_2) \setminus \Sigma(\alpha_1)$ for $\sigma_2 \ne 0$, with
  `diffSpectrumProd_eq_prod_of_finset`, `diffSpectrumProd_eq_one_iff_subset`,
  `diffSpectrumProd_dvd_iff`, `isCoprime_diffSpectrumProd_right`, and
  `diffSpectrumProd_dvd_of_subset`.
* `Papers.arxiv_2209_01408.theorem2_iff_dvd`, `Papers.arxiv_2209_01408.theorem2`,
  `Papers.arxiv_2209_01408.theorem2_transform_indep`: characterization of $2 \times 2$
  nonsingular matrices $S$ whose non-unit left divisors all share a non-unit left common divisor
  with $A$, and transforming-matrix invariance.
* `Papers.arxiv_2209_01408.lemma2`: spectral containment $\Sigma(S) \subseteq \Sigma((A, B)_l)$.
* `Papers.arxiv_2209_01408.lemma3_iff_dvd`, `Papers.arxiv_2209_01408.lemma3`,
  `Papers.arxiv_2209_01408.lemma3_exists_leftDivisor`,
  `Papers.arxiv_2209_01408.lemma3_transform_indep`: characterization and existence of left
  divisors $S$ of $B$ whose non-unit left divisors all meet $A$.
* `Papers.arxiv_2209_01408.unit_leftDivisor_isLeftCoprime_int`,
  `Papers.arxiv_2209_01408.lemma3_witness_and_break_int`: integer boundary and kernel witness/break
  theorems for non-unit left divisors and `lemma3` / `lemma3_exists_leftDivisor`.

## Source correspondence

* Section 1 & Section 4: `matrix_isLeftAdequateDecomp_iff`,
  `matrix_isGatalevychLeftAdequateDecomp_iff`.
* Section 1, Theorem 2 and Section 2, Equation `(5)`:
  `diffSpectrumProd`, `theorem2_iff_dvd`, `theorem2`, `theorem2_transform_indep`,
  `unit_leftDivisor_isLeftCoprime_int`.
* Section 2, Lemma 2: `lemma2`.
* Section 2, Lemma 3, Equation `(6)`:
  `lemma3_iff_dvd`, `lemma3`, `lemma3_exists_leftDivisor`, `lemma3_transform_indep`,
  `lemma3_witness_and_break_int`.
-/

public section

namespace Papers.arxiv_2209_01408

open scoped Matrix

/-! ### 1. Matrix ideal–divisibility bridge -/

section MatrixIdealBridge

/-- In any ring $K$, inclusion of principal right ideals $a K \subseteq b K$ holds if and only if
$b$ is a left divisor of $a$. -/
theorem rightIdeal_le_iff_isLeftDivisor {K : Type*} [Ring K] {a b : K} :
    rightIdeal a ≤ rightIdeal b ↔ IsLeftDivisor b a := by
  rw [rightIdeal_le_rightIdeal_iff, isLeftDivisor_def]

/-- For $n \times n$ matrices over a ring $R$, inclusion of principal right ideals
$A R^{n \times n} \subseteq B R^{n \times n}$ holds if and only if $B$ is a left divisor of
$A$. -/
theorem matrix_rightIdeal_le_iff_isLeftDivisor {R : Type*} [Ring R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} :
    rightIdeal A ≤ rightIdeal B ↔ IsLeftDivisor B A :=
  rightIdeal_le_iff_isLeftDivisor

/-- Left coprimality in a monoid is symmetric. -/
theorem isLeftCoprime_comm {K : Type*} [Monoid K] {A B : K} :
    IsLeftCoprime A B ↔ IsLeftCoprime B A := by
  simp only [isLeftCoprime_def, isLeftCommonDivisor_def, and_comm]

/-- Strong right associates in a monoid have the same left divisors. -/
theorem IsStrongRightAssociate.isLeftDivisor_iff {K : Type*} [Monoid K] {M N L : K}
    (h : IsStrongRightAssociate M N) : IsLeftDivisor L M ↔ IsLeftDivisor L N := by
  rw [isStrongRightAssociate_def] at h
  rcases h with ⟨U, rfl⟩
  rw [isLeftDivisor_def, isLeftDivisor_def]
  exact ⟨fun ⟨C, hC⟩ => ⟨C * ↑U⁻¹, by rw [← mul_assoc, ← hC, mul_assoc, Units.mul_inv, mul_one]⟩,
    fun ⟨C, hC⟩ => ⟨C * U, by rw [← mul_assoc, ← hC]⟩⟩

/-- Over a commutative Bézout domain, two $n \times n$ matrices $A, B$ satisfy
$B R^{n \times n} + A R^{n \times n} = R^{n \times n}$ if and only if $A$ and $B$ are left
coprime. -/
theorem matrix_rightIdeal_sup_eq_top_iff_isLeftCoprime {R : Type*} [CommRing R] [IsDomain R]
    [IsBezout R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} :
    rightIdeal B ⊔ rightIdeal A = ⊤ ↔ IsLeftCoprime A B := by
  rw [rightIdeal_sup_eq_top_iff, isLeftCoprime_def]
  constructor
  · rintro ⟨X, Y, hXY⟩ D hD
    rw [isLeftCommonDivisor_def, isLeftDivisor_def, isLeftDivisor_def] at hD
    rcases hD with ⟨⟨A₁, rfl⟩, ⟨B₁, rfl⟩⟩
    refine IsUnit.of_mul_eq_one (B₁ * X + A₁ * Y) ?_
    calc D * (B₁ * X + A₁ * Y) = D * B₁ * X + D * A₁ * Y := by
          rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 1 := hXY
  · intro hcop
    obtain ⟨D, X, Y, hD, hD_eq⟩ := exists_isLeftGCD_bezout_of_isBezout A B
    have hu : IsUnit D := hD.isUnit_of_isLeftCoprime ((isLeftCoprime_def A B).mpr hcop)
    let U : Matrix (Fin n) (Fin n) R := ((hu.unit⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) :
      Matrix (Fin n) (Fin n) R)
    refine ⟨Y * U, X * U, ?_⟩
    calc B * (Y * U) + A * (X * U)
        = (A * X + B * Y) * U := by
          rw [add_comm, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = D * U := by rw [← hD_eq]
      _ = 1 := hu.mul_val_inv

/-- Over a commutative Bézout domain, a factorization $B = S T$ in $R^{n \times n}$ is a
Bovdi–Shchedryk left-adequate decomposition with respect to $A$ if and only if no non-unit left
divisor of $S$ is left coprime to $A$ and, for every non-unit left divisor $T_1$ of $T$, the
product $S T_1$ admits a non-unit left divisor $P$ that is left coprime to $A$. -/
theorem matrix_isLeftAdequateDecomp_iff {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    {n : ℕ} {B A S T : Matrix (Fin n) (Fin n) R} :
    IsLeftAdequateDecomp B A S T ↔
      B = S * T ∧
        (∀ L : Matrix (Fin n) (Fin n) R, ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L) ∧
        (∀ T₁ : Matrix (Fin n) (Fin n) R, ¬ IsUnit T₁ → IsLeftDivisor T₁ T →
          ∃ P : Matrix (Fin n) (Fin n) R, ¬ IsUnit P ∧ IsLeftDivisor P (S * T₁) ∧
            IsLeftCoprime A P) := by
  rw [isLeftAdequateDecomp_def]
  simp only [ne_eq, matrix_rightIdeal_le_iff_isLeftDivisor, matrix_rightIdeal_eq_top_iff_isUnit,
    matrix_rightIdeal_sup_eq_top_iff_isLeftCoprime]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact ⟨fun h L hnu hdiv => h L hnu hdiv hnu, fun h L hnu hdiv _ => h L hnu hdiv⟩
  · constructor
    · intro h T₁ hnu hdiv
      rcases h T₁ hnu hdiv hnu with ⟨P, Q, hP_nu, hPQ, hcop⟩
      exact ⟨P, hP_nu, (isLeftDivisor_def P (S * T₁)).mpr ⟨Q, hPQ⟩, hcop⟩
    · intro h T₁ hnu hdiv _
      rcases h T₁ hnu hdiv with ⟨P, hP_nu, hP_div, hcop⟩
      rcases (isLeftDivisor_def P (S * T₁)).mp hP_div with ⟨Q, hPQ⟩
      exact ⟨P, Q, hP_nu, hPQ, hcop⟩

/-- Over a commutative Bézout domain, a factorization $B = S T$ in $R^{n \times n}$ is a
Gatalevych left-adequate decomposition with respect to $A$ if and only if $A$ and $T$ are left
coprime and no non-unit left divisor of $S$ is left coprime to $A$. -/
theorem matrix_isGatalevychLeftAdequateDecomp_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsBezout R] {n : ℕ} {B A S T : Matrix (Fin n) (Fin n) R} :
    IsGatalevychLeftAdequateDecomp B A S T ↔
      B = S * T ∧ IsLeftCoprime A T ∧
        (∀ L : Matrix (Fin n) (Fin n) R, ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L) := by
  rw [isGatalevychLeftAdequateDecomp_def]
  simp only [ne_eq, matrix_rightIdeal_le_iff_isLeftDivisor, matrix_rightIdeal_eq_top_iff_isUnit,
    matrix_rightIdeal_sup_eq_top_iff_isLeftCoprime]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h L hnu hdiv => h L hnu hdiv hnu, fun h L hnu hdiv _ => h L hnu hdiv⟩

end MatrixIdealBridge

/-! ### 2. Difference-spectrum product (`diffSpectrumProd`) -/

section DiffSpectrumProd

private lemma mem_diff_elemSpectrum_iff {R : Type*} [CommRing R] [NormalizationMonoid R]
    {σ₂ α₁ q : R} :
    q ∈ elemSpectrum σ₂ \ elemSpectrum α₁ ↔
      q ∈ nonAssocSet R ∧ Irreducible q ∧ q ∣ σ₂ ∧ ¬ q ∣ α₁ := by
  rw [Set.mem_sdiff, mem_elemSpectrum_iff]
  constructor
  · rintro ⟨⟨hq_norm, rfl | ⟨hq_irr, hq_σ₂⟩⟩, hnot⟩
    · exact (hnot (one_mem_elemSpectrum α₁)).elim
    · exact ⟨hq_norm, hq_irr, hq_σ₂,
        mt (mem_elemSpectrum_of_irreducible hq_norm hq_irr).mpr hnot⟩
  · rintro ⟨hq_norm, hq_irr, hq_σ₂, hndvd⟩
    exact ⟨⟨hq_norm, Or.inr ⟨hq_irr, hq_σ₂⟩⟩,
      mt (mem_elemSpectrum_of_irreducible hq_norm hq_irr).mp hndvd⟩

private lemma isCoprime_of_irreducible_mem_nonAssocSet_ne {R : Type*} [CommRing R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {p q : R}
    (hp_norm : p ∈ nonAssocSet R) (hq_norm : q ∈ nonAssocSet R)
    (hp_irr : Irreducible p) (hq_irr : Irreducible q) (hne : p ≠ q) :
    IsCoprime p q := by
  refine IsRelPrime.isCoprime fun d hdp hdq => ?_
  rcases hp_irr.dvd_iff.mp hdp with hu | hass_p
  · exact hu
  · rcases hq_irr.dvd_iff.mp hdq with hu | hass_q
    · exact hu
    · exact (hne (eq_of_associated_of_mem_nonAssocSet
        (hass_p.trans hass_q.symm) hp_norm hq_norm)).elim

private lemma isCoprime_of_irreducible_not_dvd {R : Type*} [CommRing R]
    [IsPrincipalIdealRing R] {q a : R} (hq_irr : Irreducible q) (hndvd : ¬ q ∣ a) :
    IsCoprime q a := by
  refine IsRelPrime.isCoprime fun d hdq hda => ?_
  rcases hq_irr.dvd_iff.mp hdq with hu | hass
  · exact hu
  · exact (hndvd (hass.dvd.trans hda)).elim

/-- Product of all normalized irreducible elements in $\Sigma(\sigma_2) \setminus \Sigma(\alpha_1)$
when $\sigma_2 \ne 0$, and $0$ when $\sigma_2 = 0$. -/
noncomputable def diffSpectrumProd {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] (σ₂ α₁ : R) : R := by
  classical
  exact if h : σ₂ = 0 then 0
    else ∏ q ∈ ((elemSpectrum_finite h).sdiff (t := elemSpectrum α₁)).toFinset, q

/-- Definitional unfolding of `diffSpectrumProd`. -/
theorem diffSpectrumProd_def {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] (σ₂ α₁ : R) :
    diffSpectrumProd σ₂ α₁ = by
      classical
      exact if h : σ₂ = 0 then 0
        else ∏ q ∈ ((elemSpectrum_finite h).sdiff (t := elemSpectrum α₁)).toFinset, q := by
  unfold diffSpectrumProd; rfl

/-- At $\sigma_2 = 0$, `diffSpectrumProd 0 α₁` takes the guarded value $0$. -/
@[simp]
theorem diffSpectrumProd_zero_left {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] (α₁ : R) :
    diffSpectrumProd 0 α₁ = 0 := by
  classical
  rw [diffSpectrumProd_def]
  simp

/-- For $\sigma_2 \ne 0$ and any finite set $s$ representing
$\Sigma(\sigma_2) \setminus \Sigma(\alpha_1)$, `diffSpectrumProd σ₂ α₁` equals
$\prod_{q \in s} q$. -/
theorem diffSpectrumProd_eq_prod_of_finset {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {σ₂ α₁ : R} (hσ₂ : σ₂ ≠ 0)
    {s : Finset R} (hs : (s : Set R) = elemSpectrum σ₂ \ elemSpectrum α₁) :
    diffSpectrumProd σ₂ α₁ = ∏ q ∈ s, q := by
  classical
  rw [diffSpectrumProd_def]
  split_ifs with h0
  · exact (hσ₂ h0).elim
  · have hfin_eq : ((elemSpectrum_finite h0).sdiff (t := elemSpectrum α₁)).toFinset = s := by
      ext q
      rw [Set.Finite.mem_toFinset, ← hs, Finset.mem_coe]
    rw [hfin_eq]

/-- For $\sigma_2 \ne 0$, `diffSpectrumProd σ₂ α₁` is nonzero. -/
theorem diffSpectrumProd_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {σ₂ α₁ : R} (hσ₂ : σ₂ ≠ 0) :
    diffSpectrumProd σ₂ α₁ ≠ 0 := by
  classical
  let s : Finset R := ((elemSpectrum_finite hσ₂).sdiff (t := elemSpectrum α₁)).toFinset
  have hs : (s : Set R) = elemSpectrum σ₂ \ elemSpectrum α₁ := Set.Finite.coe_toFinset _
  rw [diffSpectrumProd_eq_prod_of_finset hσ₂ hs, Finset.prod_ne_zero_iff]
  intro q hq
  have hq_mem : q ∈ elemSpectrum σ₂ \ elemSpectrum α₁ := hs ▸ Finset.mem_coe.mpr hq
  exact (mem_diff_elemSpectrum_iff.mp hq_mem).2.1.ne_zero

/-- Every element $q \in \Sigma(\sigma_2) \setminus \Sigma(\alpha_1)$ divides
`diffSpectrumProd σ₂ α₁`. -/
theorem dvd_diffSpectrumProd_of_mem {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {σ₂ α₁ q : R}
    (hq : q ∈ elemSpectrum σ₂ \ elemSpectrum α₁) :
    q ∣ diffSpectrumProd σ₂ α₁ := by
  classical
  by_cases hσ₂ : σ₂ = 0
  · subst hσ₂; simp
  · let s : Finset R := ((elemSpectrum_finite hσ₂).sdiff (t := elemSpectrum α₁)).toFinset
    have hs : (s : Set R) = elemSpectrum σ₂ \ elemSpectrum α₁ := Set.Finite.coe_toFinset _
    rw [diffSpectrumProd_eq_prod_of_finset hσ₂ hs]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_coe.mp (hs.symm ▸ hq))

/-- For $\sigma_2 \ne 0$, `diffSpectrumProd σ₂ α₁ = 1` holds if and only if
$\Sigma(\sigma_2) \subseteq \Sigma(\alpha_1)$. -/
theorem diffSpectrumProd_eq_one_iff_subset {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {σ₂ α₁ : R} (hσ₂ : σ₂ ≠ 0) :
    diffSpectrumProd σ₂ α₁ = 1 ↔ elemSpectrum σ₂ ⊆ elemSpectrum α₁ := by
  constructor
  · intro h1 q hq
    by_contra hq_not
    have hq_diff : q ∈ elemSpectrum σ₂ \ elemSpectrum α₁ := ⟨hq, hq_not⟩
    have hdvd1 : q ∣ (1 : R) := h1 ▸ dvd_diffSpectrumProd_of_mem hq_diff
    exact (mem_diff_elemSpectrum_iff.mp hq_diff).2.1.not_isUnit (isUnit_of_dvd_one hdvd1)
  · intro hsub
    have hempty : ((∅ : Finset R) : Set R) = elemSpectrum σ₂ \ elemSpectrum α₁ := by
      rw [Finset.coe_empty, Set.sdiff_eq_empty.mpr hsub]
    rw [diffSpectrumProd_eq_prod_of_finset hσ₂ hempty, Finset.prod_empty]

/-- For $\sigma_2 \ne 0$, `diffSpectrumProd σ₂ α₁` divides $x$ if and only if every
$q \in \Sigma(\sigma_2) \setminus \Sigma(\alpha_1)$ divides $x$. -/
theorem diffSpectrumProd_dvd_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {σ₂ α₁ x : R} (hσ₂ : σ₂ ≠ 0) :
    diffSpectrumProd σ₂ α₁ ∣ x ↔ ∀ q ∈ elemSpectrum σ₂ \ elemSpectrum α₁, q ∣ x := by
  classical
  constructor
  · exact fun hdvd q hq => (dvd_diffSpectrumProd_of_mem hq).trans hdvd
  · intro hall
    let s : Finset R := ((elemSpectrum_finite hσ₂).sdiff (t := elemSpectrum α₁)).toFinset
    have hs : (s : Set R) = elemSpectrum σ₂ \ elemSpectrum α₁ := Set.Finite.coe_toFinset _
    rw [diffSpectrumProd_eq_prod_of_finset hσ₂ hs]
    have hsub : (s : Set R) ⊆ elemSpectrum σ₂ \ elemSpectrum α₁ := hs.subset
    have hall_s : ∀ q ∈ s, q ∣ x := fun q hq => hall q (hsub (Finset.mem_coe.mpr hq))
    clear hs
    revert hsub hall_s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert p t hp_not_mem ih =>
      intro hsub hall_s
      have hp_diff : p ∈ elemSpectrum σ₂ \ elemSpectrum α₁ :=
        hsub (Finset.mem_coe.mpr (Finset.mem_insert_self p t))
      have ht_sub : (t : Set R) ⊆ elemSpectrum σ₂ \ elemSpectrum α₁ :=
        fun q hq => hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hq)))
      have hcop_prod : IsCoprime p (∏ q ∈ t, q) := by
        refine IsCoprime.prod_right fun q hq => ?_
        have hq_diff : q ∈ elemSpectrum σ₂ \ elemSpectrum α₁ := ht_sub (Finset.mem_coe.mpr hq)
        have hp_info := mem_diff_elemSpectrum_iff.mp hp_diff
        have hq_info := mem_diff_elemSpectrum_iff.mp hq_diff
        exact isCoprime_of_irreducible_mem_nonAssocSet_ne hp_info.1 hq_info.1 hp_info.2.1
          hq_info.2.1 (fun heq => hp_not_mem (heq ▸ hq))
      rw [Finset.prod_insert hp_not_mem]
      exact hcop_prod.mul_dvd (hall_s p (Finset.mem_insert_self p t))
        (ih ht_sub fun q hq => hall_s q (Finset.mem_insert_of_mem hq))

/-- For $\sigma_2 \ne 0$, `diffSpectrumProd σ₂ α₁` is coprime to $\alpha_1$. -/
theorem isCoprime_diffSpectrumProd_right {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {σ₂ α₁ : R} (hσ₂ : σ₂ ≠ 0) :
    IsCoprime (diffSpectrumProd σ₂ α₁) α₁ := by
  classical
  let s : Finset R := ((elemSpectrum_finite hσ₂).sdiff (t := elemSpectrum α₁)).toFinset
  have hs : (s : Set R) = elemSpectrum σ₂ \ elemSpectrum α₁ := Set.Finite.coe_toFinset _
  rw [diffSpectrumProd_eq_prod_of_finset hσ₂ hs]
  refine IsCoprime.prod_left fun q hq => ?_
  have hq_diff : q ∈ elemSpectrum σ₂ \ elemSpectrum α₁ := hs ▸ Finset.mem_coe.mpr hq
  have hq_info := mem_diff_elemSpectrum_iff.mp hq_diff
  exact isCoprime_of_irreducible_not_dvd hq_info.2.1 hq_info.2.2.2

/-- For $\sigma_2 \ne 0$, if $\Sigma(\sigma_2) \subseteq \Sigma(\alpha_2)$, then
`diffSpectrumProd σ₂ α₁` divides $\alpha_2$. -/
theorem diffSpectrumProd_dvd_of_subset {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {σ₂ α₁ α₂ : R}
    (hσ₂ : σ₂ ≠ 0) (hsub : elemSpectrum σ₂ ⊆ elemSpectrum α₂) :
    diffSpectrumProd σ₂ α₁ ∣ α₂ := by
  rw [diffSpectrumProd_dvd_iff hσ₂]
  intro q hq
  have hq_info := mem_diff_elemSpectrum_iff.mp hq
  exact (mem_elemSpectrum_of_irreducible hq_info.1 hq_info.2.1).mp (hsub hq.1)

/-- For $\sigma_2 \ne 0$, `diffSpectrumProd σ₂ α₁` divides $\sigma_2$. -/
theorem diffSpectrumProd_dvd_left {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {σ₂ α₁ : R} (hσ₂ : σ₂ ≠ 0) :
    diffSpectrumProd σ₂ α₁ ∣ σ₂ :=
  diffSpectrumProd_dvd_of_subset hσ₂ Set.Subset.rfl

end DiffSpectrumProd

/-! ### 3. Criterion for all non-unit left divisors of `S` to meet `A` (`theorem2`) -/

section TheoremTwo

private lemma prime_of_irreducible_of_isBezout_ds {R : Type*} [CommRing R] [IsBezout R] {p : R}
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

private lemma irreducible_det_of_isSmithTransform_one {R : Type*} [CommRing R]
    [NormalizationMonoid R] {M : Matrix (Fin 2) (Fin 2) R} {P Q : GL (Fin 2) R} {q : R}
    (hM : IsSmithTransform M P Q 1 q) (hq : Irreducible q) :
    Irreducible M.det := by
  have hass : Associated q M.det := by simpa using hM.associated_det
  exact hass.irreducible hq

private lemma diffSpectrumProd_dvd_entry_iff_disj {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] {P_A P_S : GL (Fin 2) R} {σ₂ α₁ : R}
    (hσ₂ : σ₂ ≠ 0) :
    diffSpectrumProd σ₂ α₁ ∣ ((P_S * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 ↔
      (elemSpectrum σ₂ ⊆ elemSpectrum α₁ ∨
        ∃ s : Finset R, s.Nonempty ∧ (s : Set R) = elemSpectrum σ₂ \ elemSpectrum α₁ ∧
          ∃ m₁₁ m₁₂ m₂₁ m₂₂ : R,
            (P_S : Matrix (Fin 2) (Fin 2) R) =
              !![m₁₁, m₁₂; (∏ q ∈ s, q) * m₂₁, m₂₂] * (P_A : Matrix (Fin 2) (Fin 2) R)) := by
  classical
  constructor
  · intro hdvd
    by_cases hsub : elemSpectrum σ₂ ⊆ elemSpectrum α₁
    · exact Or.inl hsub
    · right
      let s : Finset R := ((elemSpectrum_finite hσ₂).sdiff (t := elemSpectrum α₁)).toFinset
      have hs : (s : Set R) = elemSpectrum σ₂ \ elemSpectrum α₁ := Set.Finite.coe_toFinset _
      have hs_ne : s.Nonempty := by
        obtain ⟨q, hq₁, hq₂⟩ := Set.not_subset.mp hsub
        exact ⟨q, Finset.mem_coe.mp (hs.symm ▸ ⟨hq₁, hq₂⟩)⟩
      rw [diffSpectrumProd_eq_prod_of_finset hσ₂ hs] at hdvd
      rcases hdvd with ⟨m₂₁, hm₂₁⟩
      let M : Matrix (Fin 2) (Fin 2) R := (P_S * P_A⁻¹ : GL (Fin 2) R)
      have hm₂₁' : M 1 0 = (∏ q ∈ s, q) * m₂₁ := hm₂₁
      refine ⟨s, hs_ne, hs, M 0 0, M 0 1, m₂₁, M 1 1, ?_⟩
      have hM_eq : M = !![M 0 0, M 0 1; (∏ q ∈ s, q) * m₂₁, M 1 1] := by
        rw [← hm₂₁']
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [← hM_eq]
      change (P_S : Matrix (Fin 2) (Fin 2) R) =
        ((P_S * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
          (P_A : Matrix (Fin 2) (Fin 2) R)
      simp [Matrix.mul_assoc]
  · rintro (hsub | ⟨s, _, hs, m₁₁, m₁₂, m₂₁, m₂₂, hPS⟩)
    · rw [(diffSpectrumProd_eq_one_iff_subset hσ₂).mpr hsub]
      exact one_dvd _
    · rw [diffSpectrumProd_eq_prod_of_finset hσ₂ hs]
      have hmul : ((P_S * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
          !![m₁₁, m₁₂; (∏ q ∈ s, q) * m₂₁, m₂₂] := by
        calc ((P_S * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
            = (P_S : Matrix (Fin 2) (Fin 2) R) * (↑P_A⁻¹ : Matrix (Fin 2) (Fin 2) R) := rfl
          _ = !![m₁₁, m₁₂; (∏ q ∈ s, q) * m₂₁, m₂₂] *
                ((P_A : Matrix (Fin 2) (Fin 2) R) * (↑P_A⁻¹ : Matrix (Fin 2) (Fin 2) R)) := by
              rw [hPS, Matrix.mul_assoc]
          _ = !![m₁₁, m₁₂; (∏ q ∈ s, q) * m₂₁, m₂₂] := by simp
      exact ⟨m₂₁, by simpa using congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 1 0) hmul⟩

/-- Unified divisibility form of the non-unit left-divisor criterion: for nonsingular $2 \times 2$
matrices $A = P_A^{-1} \mathrm{diag}(\alpha_1, \alpha_2) Q_A^{-1}$ and
$S = P_S^{-1} \mathrm{diag}(\sigma_1, \sigma_2) Q_S^{-1}$ over a commutative PID, every non-unit
left divisor of $S$ fails to be left coprime to $A$ if and only if
$\Sigma(\sigma_1) \subseteq \Sigma(\alpha_1)$, $\Sigma(\sigma_2) \subseteq \Sigma(\alpha_2)$, and
`diffSpectrumProd σ₂ α₁` divides $(P_S P_A^{-1})_{2,1}$. -/
theorem theorem2_iff_dvd {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] {A S : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_S Q_S : GL (Fin 2) R} {α₁ α₂ σ₁ σ₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hS : IsSmithTransform S P_S Q_S σ₁ σ₂)
    (hAdet : A.det ≠ 0) (hSdet : S.det ≠ 0) :
    (∀ L : Matrix (Fin 2) (Fin 2) R, ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L) ↔
      elemSpectrum σ₁ ⊆ elemSpectrum α₁ ∧
      elemSpectrum σ₂ ⊆ elemSpectrum α₂ ∧
      diffSpectrumProd σ₂ α₁ ∣ ((P_S * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  obtain ⟨hα₁_ne, _⟩ := hA.ne_zero_of_det_ne_zero hAdet
  obtain ⟨hσ₁_ne, hσ₂_ne⟩ := hS.ne_zero_of_det_ne_zero hSdet
  constructor
  · intro hall
    have h₁ : elemSpectrum σ₁ ⊆ elemSpectrum α₁ := by
      intro ω hω
      rw [mem_elemSpectrum_iff] at hω
      rcases hω with ⟨hω_norm, rfl | ⟨hω_irr, hω_σ₁⟩⟩
      · exact one_mem_elemSpectrum α₁
      · refine (mem_elemSpectrum_of_irreducible hω_norm hω_irr).mpr ?_
        refine mon_thm_five_three_all_divisors hA hα₁_ne hω_norm fun M hM_snf => ?_
        obtain ⟨P_M, Q_M, hM⟩ := exists_isSmithTransform_snfPair M
        rw [hM_snf] at hM
        have hM_irr : Irreducible M.det := irreducible_det_of_isSmithTransform_one hM hω_irr
        have hM_nu : ¬ IsUnit M := mt (Matrix.isUnit_iff_isUnit_det M).mp hM_irr.not_isUnit
        have hMS : IsLeftDivisor M S :=
          (fact2 hS hM (Or.inr hσ₁_ne)).mpr
            ⟨one_dvd σ₁, hω_σ₁.trans (isSmithTransform_iff.mp hS).2.1,
              (mem_LSet_iff_dvd_mul (Or.inr hσ₁_ne)).mpr (dvd_mul_of_dvd_right hω_σ₁ _)⟩
        exact lemma1 hM_irr (hall M hM_nu hMS)
    have h₂ : elemSpectrum σ₂ ⊆ elemSpectrum α₂ := by
      intro μ hμ
      rw [mem_elemSpectrum_iff] at hμ
      rcases hμ with ⟨hμ_norm, rfl | ⟨hμ_irr, hμ_σ₂⟩⟩
      · exact one_mem_elemSpectrum α₂
      · refine (mem_elemSpectrum_of_irreducible hμ_norm hμ_irr).mpr ?_
        let C : Matrix (Fin 2) (Fin 2) R :=
          (↑P_S⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![1, μ]
        have hC : IsSmithTransform C P_S 1 1 μ :=
          (isSmithTransform_def C P_S 1 1 μ).mpr
            ⟨by simp [C], one_dvd μ, one_mem_nonAssocSet R, hμ_norm⟩
        have hC_irr : Irreducible C.det := irreducible_det_of_isSmithTransform_one hC hμ_irr
        have hC_nu : ¬ IsUnit C := mt (Matrix.isUnit_iff_isUnit_det C).mp hC_irr.not_isUnit
        have hCS : IsLeftDivisor C S :=
          (fact2 hS hC (Or.inr hσ₁_ne)).mpr
            ⟨one_dvd σ₁, hμ_σ₂, by simp⟩
        have hCA : IsLeftDivisor C A := lemma1 hC_irr (hall C hC_nu hCS)
        exact ((fact2 hA hC (Or.inr hα₁_ne)).mp hCA).2.1
    have h₃ : diffSpectrumProd σ₂ α₁ ∣
        ((P_S * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
      rw [diffSpectrumProd_dvd_iff hσ₂_ne]
      intro q hq
      rcases mem_diff_elemSpectrum_iff.mp hq with ⟨hq_norm, hq_irr, hq_σ₂, hq_nα₁⟩
      let D : Matrix (Fin 2) (Fin 2) R :=
        (↑P_S⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![1, q]
      have hD : IsSmithTransform D P_S 1 1 q :=
        (isSmithTransform_def D P_S 1 1 q).mpr
          ⟨by simp [D], one_dvd q, one_mem_nonAssocSet R, hq_norm⟩
      have hD_irr : Irreducible D.det := irreducible_det_of_isSmithTransform_one hD hq_irr
      have hD_nu : ¬ IsUnit D := mt (Matrix.isUnit_iff_isUnit_det D).mp hD_irr.not_isUnit
      have hDS : IsLeftDivisor D S :=
        (fact2 hS hD (Or.inr hσ₁_ne)).mpr
          ⟨one_dvd σ₁, hq_σ₂, by simp⟩
      have hDA : IsLeftDivisor D A := lemma1 hD_irr (hall D hD_nu hDS)
      have hL_in : P_S * P_A⁻¹ ∈ LSet α₁ q := ((fact2 hA hD (Or.inr hα₁_ne)).mp hDA).2.2
      have hmul_dvd : q ∣ ((P_S * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 * α₁ :=
        (mem_LSet_iff_dvd_mul (Or.inr hα₁_ne)).mp hL_in
      exact (prime_of_irreducible_of_isBezout_ds hq_irr).dvd_or_dvd hmul_dvd |>.resolve_right hq_nα₁
    exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, hdvd⟩ L hL_nu hLS
    obtain ⟨P_L, Q_L, l₁, l₂, hL⟩ := exists_isSmithTransform L
    have hLdet : L.det ≠ 0 := fun h0 => hSdet (zero_dvd_iff.mp (h0 ▸ hLS.det_dvd))
    obtain ⟨hl₁_ne, hl₂_ne⟩ := hL.ne_zero_of_det_ne_zero hLdet
    have hf2S := (fact2 hS hL (Or.inr hσ₁_ne)).mp hLS
    have hl₂_nu : ¬ IsUnit l₂ := by
      intro hu₂
      have hu₁ : IsUnit l₁ := isUnit_of_dvd_unit (isSmithTransform_iff.mp hL).2.1 hu₂
      have hu_det : IsUnit L.det := hL.associated_det.isUnit_iff.mp (hu₁.mul hu₂)
      exact hL_nu ((Matrix.isUnit_iff_isUnit_det L).mpr hu_det)
    obtain ⟨p₀, hp₀_irr, hp₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hl₂_nu hl₂_ne
    let γ : R := normalize p₀
    have hγ_norm : γ ∈ nonAssocSet R := normalize_mem_nonAssocSet p₀
    have hγ_irr : Irreducible γ := irreducible_normalize_iff.mpr hp₀_irr
    have hγ_l₂ : γ ∣ l₂ := normalize_dvd_iff.mpr hp₀_dvd
    have hγ_σ₂ : γ ∣ σ₂ := hγ_l₂.trans hf2S.2.1
    have hγ_mem_σ₂ : γ ∈ elemSpectrum σ₂ :=
      (mem_elemSpectrum_of_irreducible hγ_norm hγ_irr).mpr hγ_σ₂
    have hγ_α₂ : γ ∣ α₂ :=
      (mem_elemSpectrum_of_irreducible hγ_norm hγ_irr).mp (h₂ hγ_mem_σ₂)
    let F₁ : Matrix (Fin 2) (Fin 2) R :=
      (↑P_L⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![1, γ]
    have hF₁ : IsSmithTransform F₁ P_L 1 1 γ :=
      (isSmithTransform_def F₁ P_L 1 1 γ).mpr
        ⟨by simp [F₁], one_dvd γ, one_mem_nonAssocSet R, hγ_norm⟩
    have hF₁_irr : Irreducible F₁.det := irreducible_det_of_isSmithTransform_one hF₁ hγ_irr
    have hF₁_nu : ¬ IsUnit F₁ := mt (Matrix.isUnit_iff_isUnit_det F₁).mp hF₁_irr.not_isUnit
    have hF₁L : IsLeftDivisor F₁ L :=
      (fact2 hL hF₁ (Or.inr hl₁_ne)).mpr
        ⟨one_dvd l₁, hγ_l₂, by simp⟩
    have hF₁A : IsLeftDivisor F₁ A := by
      refine (fact2 hA hF₁ (Or.inr hα₁_ne)).mpr ⟨one_dvd α₁, hγ_α₂, ?_⟩
      rw [mem_LSet_iff_dvd_mul (Or.inr hα₁_ne)]
      by_cases hγ_in_α₁ : γ ∈ elemSpectrum α₁
      · exact dvd_mul_of_dvd_right
          ((mem_elemSpectrum_of_irreducible hγ_norm hγ_irr).mp hγ_in_α₁) _
      · refine dvd_mul_of_dvd_left ?_ α₁
        have hF₁S : IsLeftDivisor F₁ S := hF₁L.trans hLS
        have hLS_γ : γ ∣ ((P_L * P_S⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 * σ₁ :=
          (mem_LSet_iff_dvd_mul (Or.inr hσ₁_ne)).mp
            (((fact2 hS hF₁ (Or.inr hσ₁_ne)).mp hF₁S).2.2)
        have hγ_nσ₁ : ¬ γ ∣ σ₁ := fun h =>
          hγ_in_α₁ (h₁ ((mem_elemSpectrum_of_irreducible hγ_norm hγ_irr).mpr h))
        have hγ_PLS : γ ∣ ((P_L * P_S⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 :=
          (prime_of_irreducible_of_isBezout_ds hγ_irr).dvd_or_dvd hLS_γ |>.resolve_right hγ_nσ₁
        have hγ_PSA : γ ∣ ((P_S * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 :=
          (dvd_diffSpectrumProd_of_mem ⟨hγ_mem_σ₂, hγ_in_α₁⟩).trans hdvd
        have hprod_eq : P_L * P_A⁻¹ = (P_L * P_S⁻¹) * (P_S * P_A⁻¹) := by simp [mul_assoc]
        rw [hprod_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        exact dvd_add (dvd_mul_of_dvd_left hγ_PLS _) (dvd_mul_of_dvd_right hγ_PSA _)
    intro hcop
    exact hF₁_nu ((isLeftCoprime_def A L).mp hcop F₁
      ((isLeftCommonDivisor_def F₁ A L).mpr ⟨hF₁A, hF₁L⟩))

/-- For nonsingular $2 \times 2$ matrices
$A = P_A^{-1} \mathrm{diag}(\alpha_1, \alpha_2) Q_A^{-1}$ and
$S = P_S^{-1} \mathrm{diag}(\sigma_1, \sigma_2) Q_S^{-1}$ over a commutative PID, every non-unit
left divisor of $S$ shares a non-unit left common divisor with $A$ if and only if
$\Sigma(\sigma_1) \subseteq \Sigma(\alpha_1)$, $\Sigma(\sigma_2) \subseteq \Sigma(\alpha_2)$, and
either $\Sigma(\sigma_2) \subseteq \Sigma(\alpha_1)$ or
$\Sigma(\sigma_2) \setminus \Sigma(\alpha_1) = \{q_1, \dots, q_k\}$ ($k \ge 1$) with
$P_S = \begin{bmatrix} m_{11} & m_{12} \\ (q_1 \cdots q_k) m_{21} & m_{22} \end{bmatrix} P_A$. -/
theorem theorem2 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] {A S : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_S Q_S : GL (Fin 2) R} {α₁ α₂ σ₁ σ₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hS : IsSmithTransform S P_S Q_S σ₁ σ₂)
    (hAdet : A.det ≠ 0) (hSdet : S.det ≠ 0) :
    (∀ L : Matrix (Fin 2) (Fin 2) R, ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L) ↔
      elemSpectrum σ₁ ⊆ elemSpectrum α₁ ∧
      elemSpectrum σ₂ ⊆ elemSpectrum α₂ ∧
      (elemSpectrum σ₂ ⊆ elemSpectrum α₁ ∨
        ∃ s : Finset R, s.Nonempty ∧ (s : Set R) = elemSpectrum σ₂ \ elemSpectrum α₁ ∧
          ∃ m₁₁ m₁₂ m₂₁ m₂₂ : R,
            (P_S : Matrix (Fin 2) (Fin 2) R) =
              !![m₁₁, m₁₂; (∏ q ∈ s, q) * m₂₁, m₂₂] * (P_A : Matrix (Fin 2) (Fin 2) R)) := by
  rw [theorem2_iff_dvd hA hS hAdet hSdet,
    diffSpectrumProd_dvd_entry_iff_disj (hS.ne_zero_of_det_ne_zero hSdet).2]

/-- Invariance of the $(2, 1)$-divisibility condition
`diffSpectrumProd σ₂ α₁ ∣ (P_S * P_A⁻¹) 1 0` under replacing the Smith transforming matrices
$(P_A, Q_A)$ and $(P_S, Q_S)$ of nonsingular $A, S \in R^{2 \times 2}$ by any other Smith
transforming pairs $(P_A', Q_A')$ and $(P_S', Q_S')$. -/
theorem theorem2_transform_indep {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] {A S : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_A' Q_A' P_S Q_S P_S' Q_S' : GL (Fin 2) R} {α₁ α₂ σ₁ σ₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hA' : IsSmithTransform A P_A' Q_A' α₁ α₂)
    (hS : IsSmithTransform S P_S Q_S σ₁ σ₂) (hS' : IsSmithTransform S P_S' Q_S' σ₁ σ₂)
    (hAdet : A.det ≠ 0) (hSdet : S.det ≠ 0)
    (h₁ : elemSpectrum σ₁ ⊆ elemSpectrum α₁) (h₂ : elemSpectrum σ₂ ⊆ elemSpectrum α₂) :
    diffSpectrumProd σ₂ α₁ ∣ ((P_S * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 ↔
      diffSpectrumProd σ₂ α₁ ∣ ((P_S' * P_A'⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 :=
  ⟨fun hd => ((theorem2_iff_dvd hA' hS' hAdet hSdet).mp
      ((theorem2_iff_dvd hA hS hAdet hSdet).mpr ⟨h₁, h₂, hd⟩)).2.2,
    fun hd => ((theorem2_iff_dvd hA hS hAdet hSdet).mp
      ((theorem2_iff_dvd hA' hS' hAdet hSdet).mpr ⟨h₁, h₂, hd⟩)).2.2⟩

end TheoremTwo

/-! ### 4. Spectral containment in the left greatest common divisor (`lemma2`) -/

section LemmaTwo

/-- Over a commutative PID, if $B = S T$ in $R^{2 \times 2}$, every non-unit left divisor of $S$
fails to be left coprime to $A$, and $D$ is a left greatest common divisor of $A$ and $B$, then
$\Sigma(S) \subseteq \Sigma(D)$. -/
theorem lemma2 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizationMonoid R] {A B S T D : Matrix (Fin 2) (Fin 2) R}
    (hB : B = S * T)
    (hdiv : ∀ L : Matrix (Fin 2) (Fin 2) R,
      ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L)
    (hGCD : IsLeftGCD A B D) :
    matrixSpectrum S ⊆ matrixSpectrum D := by
  intro μ hμ
  obtain ⟨P_S, Q_S, hS⟩ := exists_isSmithTransform_snfPair S
  rw [matrixSpectrum_def, mem_elemSpectrum_iff] at hμ
  rcases hμ with ⟨hμ_norm, rfl | ⟨hμ_irr, σ₂', hσ₂'⟩⟩
  · exact one_mem_matrixSpectrum D
  · let S₁ : Matrix (Fin 2) (Fin 2) R :=
      (↑P_S⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![1, μ]
    let S₂ : Matrix (Fin 2) (Fin 2) R :=
      Matrix.diagonal ![(snfPair S).1, σ₂'] * (↑Q_S⁻¹ : Matrix (Fin 2) (Fin 2) R)
    have hS₁_st : IsSmithTransform S₁ P_S 1 1 μ :=
      (isSmithTransform_def S₁ P_S 1 1 μ).mpr
        ⟨by simp [S₁], one_dvd μ, one_mem_nonAssocSet R, hμ_norm⟩
    have hS₁_irr : Irreducible S₁.det := irreducible_det_of_isSmithTransform_one hS₁_st hμ_irr
    have hS₁_nu : ¬ IsUnit S₁ := mt (Matrix.isUnit_iff_isUnit_det S₁).mp hS₁_irr.not_isUnit
    have hS₁S : IsLeftDivisor S₁ S := by
      refine (isLeftDivisor_def S₁ S).mpr ⟨S₂, ?_⟩
      have hdiag : Matrix.diagonal ![1, μ] * Matrix.diagonal ![(snfPair S).1, σ₂'] =
          Matrix.diagonal ![(snfPair S).1, (snfPair S).2] := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i; fin_cases i <;> simp [hσ₂']
      calc S = (↑P_S⁻¹ : Matrix (Fin 2) (Fin 2) R) *
            Matrix.diagonal ![(snfPair S).1, (snfPair S).2] *
            (↑Q_S⁻¹ : Matrix (Fin 2) (Fin 2) R) :=
              (isSmithTransform_def S P_S Q_S (snfPair S).1 (snfPair S).2 |>.mp hS).1
        _ = S₁ * S₂ := by simp only [S₁, S₂, Matrix.mul_assoc, ← hdiag]
    have hS₁A : IsLeftDivisor S₁ A := lemma1 hS₁_irr (hdiv S₁ hS₁_nu hS₁S)
    have hS₁B : IsLeftDivisor S₁ B := hS₁S.trans ((isLeftDivisor_def S B).mpr ⟨T, hB⟩)
    have hS₁D : IsLeftDivisor S₁ D :=
      ((isLeftGCD_def A B D).mp hGCD).2 S₁ ((isLeftCommonDivisor_def S₁ A B).mpr ⟨hS₁A, hS₁B⟩)
    have hμ_detS₁ : μ ∣ S₁.det := by
      have hass : Associated μ S₁.det := by simpa using hS₁_st.associated_det
      exact hass.dvd
    rw [matrixSpectrum_eq_elemSpectrum_det]
    exact (mem_elemSpectrum_of_irreducible hμ_norm hμ_irr).mpr (hμ_detS₁.trans hS₁D.det_dvd)

end LemmaTwo

/-! ### 5. Compatibility criterion for left divisors of `B` meeting `A` (`lemma3`) -/

section LemmaThree

/-- Unified divisibility characterization of left divisors $S$ of $B$ whose non-unit left divisors
all fail to be left coprime to $A$, combining the conditions on $S$ with the $(2, 1)$-entry gcd
divisibility condition on $P_B P_A^{-1}$. -/
theorem lemma3_iff_dvd {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizedGCDMonoid R] {A B S : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B P_S Q_S : GL (Fin 2) R} {α₁ α₂ β₁ β₂ σ₁ σ₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hS : IsSmithTransform S P_S Q_S σ₁ σ₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) (hBS : IsLeftDivisor S B) :
    (∀ L : Matrix (Fin 2) (Fin 2) R, ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L) ↔
      (elemSpectrum σ₁ ⊆ elemSpectrum α₁ ∧
        elemSpectrum σ₂ ⊆ elemSpectrum α₂ ∧
        diffSpectrumProd σ₂ α₁ ∣ ((P_S * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0) ∧
      GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁) ∣
        ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  have hSdet : S.det ≠ 0 := fun h0 => hBdet (zero_dvd_iff.mp (h0 ▸ hBS.det_dvd))
  rw [theorem2_iff_dvd hA hS hAdet hSdet]
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  obtain ⟨hβ₁_ne, _⟩ := hB.ne_zero_of_det_ne_zero hBdet
  have hSB_L : P_S * P_B⁻¹ ∈ LSet β₁ σ₂ := ((fact2 hB hS (Or.inr hβ₁_ne)).mp hBS).2.2
  have hBS_inv : P_B * P_S⁻¹ ∈ LSet β₁ σ₂ := by
    simpa [mul_assoc] using inv_mem_LSet hSB_L
  have hq_dvd : quotGCD σ₂ β₁ ∣ ((P_B * P_S⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 :=
    mem_LSet_iff.mp hBS_inv
  have hprod : P_B * P_A⁻¹ = (P_B * P_S⁻¹) * (P_S * P_A⁻¹) := by simp [mul_assoc]
  rw [hprod, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add
    (dvd_mul_of_dvd_left ((GCDMonoid.gcd_dvd_left _ _).trans hq_dvd) _)
    (dvd_mul_of_dvd_right ((GCDMonoid.gcd_dvd_right _ _).trans h.2.2) _)

/-- For nonsingular $2 \times 2$ matrices $A, B, S$ over a commutative PID with normalized GCDs
such that $S$ is a left divisor of $B$, every non-unit left divisor of $S$ shares a non-unit left
common divisor with $A$ if and only if $S$ satisfies the spectral and transforming-matrix
conditions with respect to $A$ and `GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁)`
divides $(P_B P_A^{-1})_{2,1}$. -/
theorem lemma3 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizedGCDMonoid R] {A B S : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B P_S Q_S : GL (Fin 2) R} {α₁ α₂ β₁ β₂ σ₁ σ₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hS : IsSmithTransform S P_S Q_S σ₁ σ₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) (hBS : IsLeftDivisor S B) :
    (∀ L : Matrix (Fin 2) (Fin 2) R, ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L) ↔
      (elemSpectrum σ₁ ⊆ elemSpectrum α₁ ∧
        elemSpectrum σ₂ ⊆ elemSpectrum α₂ ∧
        (elemSpectrum σ₂ ⊆ elemSpectrum α₁ ∨
          ∃ s : Finset R, s.Nonempty ∧ (s : Set R) = elemSpectrum σ₂ \ elemSpectrum α₁ ∧
            ∃ m₁₁ m₁₂ m₂₁ m₂₂ : R,
              (P_S : Matrix (Fin 2) (Fin 2) R) =
                !![m₁₁, m₁₂; (∏ q ∈ s, q) * m₂₁, m₂₂] * (P_A : Matrix (Fin 2) (Fin 2) R))) ∧
      GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁) ∣
        ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  have hSdet : S.det ≠ 0 := fun h0 => hBdet (zero_dvd_iff.mp (h0 ▸ hBS.det_dvd))
  rw [lemma3_iff_dvd hA hB hS hAdet hBdet hBS,
    diffSpectrumProd_dvd_entry_iff_disj (hS.ne_zero_of_det_ne_zero hSdet).2]

/-- Existential compatibility criterion for prescribed invariant factors $(\sigma_1, \sigma_2)$:
given nonsingular $A, B \in R^{2 \times 2}$ over a commutative PID with normalized GCDs and
$\sigma_1, \sigma_2 \in R^*$ satisfying $\sigma_1 \mid \sigma_2$, $\sigma_1 \mid \beta_1$,
$\sigma_2 \mid \beta_2$, $\Sigma(\sigma_1) \subseteq \Sigma(\alpha_1)$, and
$\Sigma(\sigma_2) \subseteq \Sigma(\alpha_2)$, there exists a left divisor $S$ of $B$ with
`snfPair S = (σ₁, σ₂)` whose non-unit left divisors all meet $A$ if and only if
`GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁)` divides $(P_B P_A^{-1})_{2,1}$. -/
theorem lemma3_exists_leftDivisor {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizedGCDMonoid R] {A B : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ σ₁ σ₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0)
    (hσ₁_norm : σ₁ ∈ nonAssocSet R) (hσ₂_norm : σ₂ ∈ nonAssocSet R)
    (hσ₁₂ : σ₁ ∣ σ₂) (hσβ₁ : σ₁ ∣ β₁) (hσβ₂ : σ₂ ∣ β₂)
    (hσα₁ : elemSpectrum σ₁ ⊆ elemSpectrum α₁) (hσα₂ : elemSpectrum σ₂ ⊆ elemSpectrum α₂) :
    (∃ S : Matrix (Fin 2) (Fin 2) R, IsLeftDivisor S B ∧ snfPair S = (σ₁, σ₂) ∧
      ∀ L : Matrix (Fin 2) (Fin 2) R, ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L) ↔
      GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁) ∣
        ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  constructor
  · rintro ⟨S, hSB, hsnf, hdiv⟩
    obtain ⟨P_S, Q_S, hS⟩ := exists_isSmithTransform_snfPair S
    rw [hsnf] at hS
    exact ((lemma3_iff_dvd hA hB hS hAdet hBdet hSB).mp hdiv).2
  · intro hgcd_dvd
    obtain ⟨hβ₁_ne, _⟩ := hB.ne_zero_of_det_ne_zero hBdet
    obtain ⟨F, D, hF_dvd, hD_dvd, hFD⟩ := exists_gl_mul_eq_of_gcd_dvd (P_B * P_A⁻¹)
      (a := quotGCD σ₂ β₁) (b := diffSpectrumProd σ₂ α₁)
      (fun d hd₁ hd₂ => (dvd_gcd hd₁ hd₂).trans hgcd_dvd)
    let C : GL (Fin 2) R := F⁻¹
    have hC_in : C ∈ LSet β₁ σ₂ := inv_mem_LSet (mem_LSet_iff.mpr hF_dvd)
    have hCD_eq : C * P_B = D * P_A := by
      calc C * P_B = F⁻¹ * ((P_B * P_A⁻¹) * P_A) := by simp [C, mul_assoc]
        _ = F⁻¹ * ((F * D) * P_A) := by rw [hFD]
        _ = D * P_A := by simp [mul_assoc]
    let P_S : GL (Fin 2) R := C * P_B
    let S : Matrix (Fin 2) (Fin 2) R :=
      (↑P_S⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![σ₁, σ₂]
    have hS : IsSmithTransform S P_S 1 σ₁ σ₂ :=
      (isSmithTransform_def S P_S 1 σ₁ σ₂).mpr ⟨by simp [S], hσ₁₂, hσ₁_norm, hσ₂_norm⟩
    have hSB : IsLeftDivisor S B :=
      (fact2 hB hS (Or.inr hβ₁_ne)).mpr
        ⟨hσβ₁, hσβ₂, by simpa [P_S, mul_assoc] using hC_in⟩
    have hSdet : S.det ≠ 0 := fun h0 => hBdet (zero_dvd_iff.mp (h0 ▸ hSB.det_dvd))
    have hPSA_eq : P_S * P_A⁻¹ = D := by
      change (C * P_B) * P_A⁻¹ = D
      rw [hCD_eq]
      simp [mul_assoc]
    refine ⟨S, hSB, hS.snfPair_eq, (theorem2_iff_dvd hA hS hAdet hSdet).mpr ⟨hσα₁, hσα₂, ?_⟩⟩
    rwa [hPSA_eq]

private lemma gcd_dvd_transformed_entry {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizedGCDMonoid R]
    {A B : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_A' Q_A' P_B Q_B P_B' Q_B' : GL (Fin 2) R} {α₁ α₂ β₁ β₂ σ₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hA' : IsSmithTransform A P_A' Q_A' α₁ α₂)
    (hB : IsSmithTransform B P_B Q_B β₁ β₂) (hB' : IsSmithTransform B P_B' Q_B' β₁ β₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0)
    (hσβ₂ : σ₂ ∣ β₂) (hσα₂ : elemSpectrum σ₂ ⊆ elemSpectrum α₂)
    (hdvd : GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁) ∣
      ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0) :
    GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁) ∣
      ((P_B' * P_A'⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  obtain ⟨hα₁_ne, _⟩ := hA.ne_zero_of_det_ne_zero hAdet
  obtain ⟨hβ₁_ne, hβ₂_ne⟩ := hB.ne_zero_of_det_ne_zero hBdet
  have hσ₂_ne : σ₂ ≠ 0 := fun h0 => hβ₂_ne (zero_dvd_iff.mp (h0 ▸ hσβ₂))
  obtain ⟨h₂₁, q_B, hq_B, hH10⟩ := property_two_two hB hB' hβ₁_ne
  obtain ⟨t₂₁, q_A, hq_A, hT10⟩ := property_two_two hA' hA hα₁_ne
  let g : R := GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁)
  have hquot_qB : quotGCD σ₂ β₁ ∣ q_B :=
    (quotGCD_dvd_iff_dvd_mul (Or.inr hβ₁_ne)).mpr (by rw [mul_comm, ← hq_B]; exact hσβ₂)
  have hdiff_qA : diffSpectrumProd σ₂ α₁ ∣ q_A :=
    (isCoprime_diffSpectrumProd_right hσ₂_ne).dvd_of_dvd_mul_left
      (hq_A ▸ diffSpectrumProd_dvd_of_subset hσ₂_ne hσα₂)
  have hg_H10 : g ∣ ((P_B' * P_B⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
    rw [hH10]
    exact dvd_mul_of_dvd_left ((GCDMonoid.gcd_dvd_left _ _).trans hquot_qB) h₂₁
  have hg_T10 : g ∣ ((P_A * P_A'⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
    rw [hT10]
    exact dvd_mul_of_dvd_left ((GCDMonoid.gcd_dvd_right _ _).trans hdiff_qA) t₂₁
  have hdecomp : P_B' * P_A'⁻¹ = (P_B' * P_B⁻¹) * (P_B * P_A⁻¹) * (P_A * P_A'⁻¹) := by
    simp [mul_assoc]
  rw [hdecomp, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  refine dvd_add ?_ (dvd_mul_of_dvd_right hg_T10 _)
  rw [Matrix.mul_apply, Fin.sum_univ_two, add_mul]
  exact dvd_add
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg_H10 _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _)

/-- Independence of the $(2, 1)$-entry gcd divisibility condition
`GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁) ∣ (P_B * P_A⁻¹) 1 0` from the choices
of Smith transforming matrices $(P_A, Q_A)$ and $(P_B, Q_B)$ for nonsingular
$A, B \in R^{2 \times 2}$. -/
theorem lemma3_transform_indep {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [NormalizedGCDMonoid R] {A B : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_A' Q_A' P_B Q_B P_B' Q_B' : GL (Fin 2) R} {α₁ α₂ β₁ β₂ σ₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hA' : IsSmithTransform A P_A' Q_A' α₁ α₂)
    (hB : IsSmithTransform B P_B Q_B β₁ β₂) (hB' : IsSmithTransform B P_B' Q_B' β₁ β₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0)
    (hσβ₂ : σ₂ ∣ β₂) (hσα₂ : elemSpectrum σ₂ ⊆ elemSpectrum α₂) :
    GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁) ∣
        ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 ↔
      GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁) ∣
        ((P_B' * P_A'⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 :=
  ⟨gcd_dvd_transformed_entry hA hA' hB hB' hAdet hBdet hσβ₂ hσα₂,
    gcd_dvd_transformed_entry hA' hA hB' hB hAdet hBdet hσβ₂ hσα₂⟩

end LemmaThree

/-! ### 6. Boundary witness for non-unit left divisors -/

section BoundaryWitness

/-- Over $\mathbb{Z}$, the nonsingular matrix $A = \mathrm{diag}(2, 2)$ satisfies the spectral and
transforming-matrix conditions with $S = A$ (so every non-unit left divisor of $A$ shares a
non-unit left common divisor with $A$), whereas the unit matrix $I_2 \in \mathbb{Z}^{2 \times 2}$
is a left divisor of $A$ satisfying `IsLeftCoprime A 1`. -/
theorem unit_leftDivisor_isLeftCoprime_int :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![(2 : ℤ), 2]
    A.det ≠ 0 ∧
      IsSmithTransform A 1 1 2 2 ∧
      (elemSpectrum (2 : ℤ) ⊆ elemSpectrum (2 : ℤ) ∧
        elemSpectrum (2 : ℤ) ⊆ elemSpectrum (2 : ℤ) ∧
        (elemSpectrum (2 : ℤ) ⊆ elemSpectrum (2 : ℤ) ∨
          ∃ s : Finset ℤ, s.Nonempty ∧ (s : Set ℤ) = elemSpectrum (2 : ℤ) \ elemSpectrum (2 : ℤ) ∧
            ∃ m₁₁ m₁₂ m₂₁ m₂₂ : ℤ,
              ((1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
                !![m₁₁, m₁₂; (∏ q ∈ s, q) * m₂₁, m₂₂] *
                  ((1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ))) ∧
      (∀ L : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsUnit L → IsLeftDivisor L A → ¬ IsLeftCoprime A L) ∧
      IsUnit (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      IsLeftDivisor (1 : Matrix (Fin 2) (Fin 2) ℤ) A ∧
      IsLeftCoprime A (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro A
  have hAdet : A.det ≠ 0 := by
    simp [A, Matrix.det_diagonal, Fin.prod_univ_two]
  have h2_norm : (2 : ℤ) ∈ nonAssocSet ℤ := mem_nonAssocSet_int_iff.mpr (by omega)
  have hA : IsSmithTransform A 1 1 2 2 :=
    (isSmithTransform_def A 1 1 2 2).mpr ⟨by simp [A], dvd_rfl, h2_norm, h2_norm⟩
  have hrhs :
      elemSpectrum (2 : ℤ) ⊆ elemSpectrum (2 : ℤ) ∧
      elemSpectrum (2 : ℤ) ⊆ elemSpectrum (2 : ℤ) ∧
      (elemSpectrum (2 : ℤ) ⊆ elemSpectrum (2 : ℤ) ∨
        ∃ s : Finset ℤ, s.Nonempty ∧ (s : Set ℤ) = elemSpectrum (2 : ℤ) \ elemSpectrum (2 : ℤ) ∧
          ∃ m₁₁ m₁₂ m₂₁ m₂₂ : ℤ,
            ((1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
              !![m₁₁, m₁₂; (∏ q ∈ s, q) * m₂₁, m₂₂] *
                ((1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) :=
    ⟨Set.Subset.rfl, Set.Subset.rfl, Or.inl Set.Subset.rfl⟩
  have hcop1 : IsLeftCoprime A (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [isLeftCoprime_def]
    intro D hD
    rcases ((isLeftDivisor_def D 1).mp ((isLeftCommonDivisor_def D A 1).mp hD).2) with ⟨C, hC⟩
    exact IsUnit.of_mul_eq_one C hC.symm
  exact ⟨hAdet, hA, hrhs, (theorem2 hA hA hAdet hAdet).mpr hrhs,
    isUnit_one, isLeftDivisor_of_isUnit isUnit_one A, hcop1⟩

/-- Concrete integer witness and break test for `lemma3` and `lemma3_exists_leftDivisor`:
with $A = \mathrm{diag}(1, 3)$, $B' = \mathrm{diag}(1, 3)$ satisfies the divisibility condition
$3 \mid 0$ and admits $S = \mathrm{diag}(1, 3)$ as a compatible left divisor, whereas
$B = \begin{pmatrix} 1 & 0 \\ -1 & 1 \end{pmatrix} \mathrm{diag}(1, 3)$ has
$(P_B P_A^{-1})_{1,0} = 1$ with $\gcd(3, 3) = 3 \nmid 1$ and hence admits no left divisor $S$
with `snfPair S = (1, 3)` whose non-unit left divisors all meet $A$. -/
theorem lemma3_witness_and_break_int :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![(1 : ℤ), 3]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 1] * Matrix.diagonal ![(1 : ℤ), 3]
    (∀ L : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsUnit L → IsLeftDivisor L A → ¬ IsLeftCoprime A L) ∧
      (∃ S : Matrix (Fin 2) (Fin 2) ℤ, IsLeftDivisor S A ∧ snfPair S = (1, 3) ∧
        ∀ L : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L) ∧
      ¬ (∃ S : Matrix (Fin 2) (Fin 2) ℤ, IsLeftDivisor S B ∧ snfPair S = (1, 3) ∧
        ∀ L : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L) := by
  intro A B
  have hAdet : A.det ≠ 0 := by decide
  have hBdet : B.det ≠ 0 := by decide
  have h3_norm : (3 : ℤ) ∈ nonAssocSet ℤ := mem_nonAssocSet_int_iff.mpr (by decide)
  have hA : IsSmithTransform A 1 1 1 3 :=
    (isSmithTransform_def A 1 1 1 3).mpr ⟨by simp [A], one_dvd 3, one_mem_nonAssocSet ℤ, h3_norm⟩
  let P_B : GL (Fin 2) ℤ := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  have hB : IsSmithTransform B P_B 1 1 3 :=
    (isSmithTransform_def B P_B 1 1 3).mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide,
        one_dvd 3, one_mem_nonAssocSet ℤ, h3_norm⟩
  have h3_irr : Irreducible (3 : ℤ) := by
    refine ⟨by rw [Int.isUnit_iff]; decide, fun a b hab => ?_⟩
    have hnat : a.natAbs * b.natAbs = 3 := by
      simpa [Int.natAbs_mul] using congr_arg Int.natAbs hab.symm
    have ha_le : a.natAbs ≤ 3 := Nat.le_of_dvd (by decide) ⟨b.natAbs, hnat.symm⟩
    rw [Int.isUnit_iff_natAbs_eq, Int.isUnit_iff_natAbs_eq]
    interval_cases ha : a.natAbs
    · simp at hnat
    · exact Or.inl rfl
    · omega
    · exact Or.inr (by omega)
  have hs_diff : (({3} : Finset ℤ) : Set ℤ) = elemSpectrum (3 : ℤ) \ elemSpectrum (1 : ℤ) := by
    ext q
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_sdiff, elemSpectrum_one,
      mem_elemSpectrum_iff]
    constructor
    · rintro rfl
      exact ⟨⟨h3_norm, Or.inr ⟨h3_irr, dvd_rfl⟩⟩, by decide⟩
    · rintro ⟨⟨hq_norm, rfl | ⟨hq_irr, hq3⟩⟩, hne1⟩
      · exact (hne1 rfl).elim
      · have hq0 : 0 ≤ q := mem_nonAssocSet_int_iff.mp hq_norm
        have hqle : q ≤ 3 := Int.le_of_dvd (by decide) hq3
        interval_cases q
        · exact (hq_irr.ne_zero rfl).elim
        · exact (hne1 rfl).elim
        · exact absurd hq3 (by decide)
        · rfl
  have hdiff_eq : diffSpectrumProd (3 : ℤ) 1 = 3 := by
    rw [diffSpectrumProd_eq_prod_of_finset (by decide) hs_diff, Finset.prod_singleton]
  have hquot_eq : quotGCD (3 : ℤ) 1 = 3 := by
    have hmul := gcd_mul_quotGCD (3 : ℤ) 1
    have hgcd1 : GCDMonoid.gcd (3 : ℤ) 1 = 1 := by decide
    rwa [hgcd1, one_mul] at hmul
  have hgcd_eq : GCDMonoid.gcd (quotGCD (3 : ℤ) 1) (diffSpectrumProd (3 : ℤ) 1) = 3 := by
    rw [hquot_eq, hdiff_eq]; decide
  have hwit_ex : ∃ S : Matrix (Fin 2) (Fin 2) ℤ, IsLeftDivisor S A ∧ snfPair S = (1, 3) ∧
      ∀ L : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L := by
    rw [lemma3_exists_leftDivisor hA hA hAdet hAdet (one_mem_nonAssocSet ℤ) h3_norm
      (one_dvd 3) (one_dvd 1) (dvd_refl 3) Set.Subset.rfl Set.Subset.rfl, hgcd_eq]
    simp
  have hwit : ∀ L : Matrix (Fin 2) (Fin 2) ℤ,
      ¬ IsUnit L → IsLeftDivisor L A → ¬ IsLeftCoprime A L := by
    refine (lemma3 hA hA hA hAdet hAdet (isLeftDivisor_refl A)).mpr ⟨⟨Set.Subset.rfl,
      Set.Subset.rfl, Or.inr ⟨{3}, Finset.singleton_nonempty 3, hs_diff, 1, 0, 0, 1, by
        simp only [Finset.prod_singleton, Units.val_one, Matrix.mul_one]
        ext i j; fin_cases i <;> fin_cases j <;> decide⟩⟩, ?_⟩
    rw [hgcd_eq]; simp
  have hbreak : ¬ (∃ S : Matrix (Fin 2) (Fin 2) ℤ, IsLeftDivisor S B ∧ snfPair S = (1, 3) ∧
      ∀ L : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L) := by
    rw [lemma3_exists_leftDivisor hA hB hAdet hBdet (one_mem_nonAssocSet ℤ) h3_norm
      (one_dvd 3) (one_dvd 1) (dvd_refl 3) Set.Subset.rfl Set.Subset.rfl, hgcd_eq]
    have h10 : ((P_B * (1 : GL (Fin 2) ℤ)⁻¹ : GL (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by simp [P_B]
    rw [h10]; decide
  exact ⟨hwit, hwit_ex, hbreak⟩

end BoundaryWitness

end Papers.arxiv_2209_01408
