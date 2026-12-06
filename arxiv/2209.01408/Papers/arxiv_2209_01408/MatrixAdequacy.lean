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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2209_01408.Adequacy
public import Papers.arxiv_2209_01408.DivisorStructure

import PaperLib.RingTheory.Bezout.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.LinearCombination

/-!
# Adequacy of Nonsingular $2 \times 2$ Matrices over Commutative PIDs

This module formalizes, in Lean with standard axioms, the invariant-factor criterion for
left-adequate decompositions of nonsingular $2 \times 2$ matrices, the constructive existence of
left and right adequate parts via Helmer relatively prime splittings, and the two-sided adequacy
of the set of nonsingular $2 \times 2$ matrices over any commutative principal ideal domain for
V. Bovdi and V. Shchedryk, "Adequacy of nonsingular matrices over commutative principal ideal
domains" (`arXiv:2209.01408v2`):

1. **Invariant-factor criterion for left-adequate matrix decompositions
   (`isLeftAdequateDecomp_of_invariant_conditions`,
   `isLeftAdequatePart_of_invariant_conditions`)**: sufficient Smith-normal-form and
   transforming-entry conditions guaranteeing that a factorization $B = S T$ of nonsingular
   $2 \times 2$ matrices over a commutative PID is a Bovdi–Shchedryk left-adequate decomposition
   with respect to $A$, covering all spectral and prime-power cases (`Case 1`, `Case 2a`, and
   `Case 2b`).
2. **Constructive existence of left-adequate decompositions
   (`exists_isLeftAdequateDecomp_of_isSmithTransform`,
   `exists_isLeftAdequateDecomp_nonsingular_of_det_ne_zero`,
   `isLeftAdequateTo_of_det_ne_zero`)**: Helmer relatively prime splittings constructing the
   prescribed invariant factors $(\sigma_1, \sigma_2)$ of a left adequate part $S$ of $B$ with
   respect to $A$ and verifying compatibility with $(P_B P_A^{-1})_{2,1}$.
3. **Right adequacy and two-sided adequacy of nonsingular $2 \times 2$ matrices
   (`isRightAdequateTo_of_det_ne_zero`, `isLeftAdequateSet_nonsingular_matrix`,
   `isRightAdequateSet_nonsingular_matrix`, `theorem1`)**: transpose duality from left adequacy to
   right adequacy and adequacy of $\{A \in R^{2 \times 2} \mid \det(A) \ne 0\}$ over every
   commutative PID.

## Main declarations

* `Papers.arxiv_2209_01408.isLeftAdequateDecomp_of_invariant_conditions`,
  `Papers.arxiv_2209_01408.isLeftAdequatePart_of_invariant_conditions`: reusable invariant-factor
  criterion establishing `IsLeftAdequateDecomp B A S T` and `IsLeftAdequatePart B A S` for
  nonsingular $2 \times 2$ matrices over a commutative PID with normalized GCDs.
* `Papers.arxiv_2209_01408.exists_isLeftAdequateDecomp_of_isSmithTransform`,
  `Papers.arxiv_2209_01408.exists_isLeftAdequateDecomp_nonsingular_of_det_ne_zero`,
  `Papers.arxiv_2209_01408.isLeftAdequateTo_of_det_ne_zero`: existence of nonsingular
  left-adequate decompositions $B = S T$ with $\Sigma(S) \subseteq \Sigma((A, B)_l)$ and left
  adequacy between arbitrary nonsingular $2 \times 2$ matrices over a commutative PID.
* `Papers.arxiv_2209_01408.isRightAdequateTo_of_det_ne_zero`,
  `Papers.arxiv_2209_01408.exists_isRightAdequateDecomp_nonsingular_of_det_ne_zero`: right
  adequacy and nonsingular right-adequate decompositions via matrix transposition.
* `Papers.arxiv_2209_01408.isLeftAdequateSet_nonsingular_matrix`,
  `Papers.arxiv_2209_01408.isRightAdequateSet_nonsingular_matrix`,
  `Papers.arxiv_2209_01408.theorem1`: left, right, and two-sided adequacy of the set of
  nonsingular $2 \times 2$ matrices over a commutative PID.

## Source correspondence

* `arXiv:2209.01408v2`, Section 2, proof of Theorem 1:
  `isLeftAdequateDecomp_of_invariant_conditions`, `isLeftAdequatePart_of_invariant_conditions`.
* `arXiv:2209.01408v2`, Section 2, proof of Theorem 1, Equations `(7)`–`(9)`:
  `exists_isLeftAdequateDecomp_of_isSmithTransform`,
  `exists_isLeftAdequateDecomp_nonsingular_of_det_ne_zero`, `isLeftAdequateTo_of_det_ne_zero`.
* `arXiv:2209.01408v2`, Section 1, Theorem 1 and Section 2:
  `isRightAdequateTo_of_det_ne_zero`, `isLeftAdequateSet_nonsingular_matrix`,
  `isRightAdequateSet_nonsingular_matrix`, `theorem1`.
-/

public section

namespace Papers.arxiv_2209_01408

open scoped Matrix

/-! ### 1. Arithmetic, GCD, and Helmer-splitting helpers -/

section ArithmeticHelpers

private lemma prime_of_irreducible_of_isBezout_ma {R : Type*} [CommRing R] [IsBezout R] {p : R}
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

private lemma eq_one_of_isUnit_of_mem_nonAssocSet {R : Type*} [CommRing R]
    [NormalizationMonoid R] {x : R} (hu : IsUnit x) (hx : x ∈ nonAssocSet R) : x = 1 := by
  rw [← mem_nonAssocSet_iff.mp hx, normalize_eq_one.mpr hu]

private lemma gcd_eq_one_of_isRelPrime {R : Type*} [CommRing R] [NormalizedGCDMonoid R]
    {a b : R} (h : IsRelPrime a b) : GCDMonoid.gcd a b = 1 :=
  eq_one_of_isUnit_of_mem_nonAssocSet
    (h (GCDMonoid.gcd_dvd_left a b) (GCDMonoid.gcd_dvd_right a b))
    (gcd_mem_nonAssocSet a b)

private lemma gcd_one_right_eq_one {R : Type*} [CommRing R] [NormalizedGCDMonoid R] (a : R) :
    GCDMonoid.gcd a 1 = 1 :=
  gcd_eq_one_of_isRelPrime fun _ _ hd => isUnit_of_dvd_one hd

private lemma isCoprime_of_irreducible_not_dvd {R : Type*} [CommRing R]
    [IsPrincipalIdealRing R] {r a : R} (hr : Irreducible r) (hndvd : ¬ (r ∣ a)) :
    IsCoprime r a := by
  refine IsRelPrime.isCoprime fun d hdr hda => ?_
  rcases hr.dvd_iff.mp hdr with hu | hass
  · exact hu
  · exact (hndvd (hass.dvd.trans hda)).elim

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

private lemma exists_eq_pow_mul_and_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {x r : R} (hx : x ≠ 0) (hr : Irreducible r) :
    ∃ (e : ℕ) (s : R), x = r ^ e * s ∧ ¬ (r ∣ s) := by
  refine WellFounded.induction
    (C := fun y => y ≠ 0 → ∃ (e : ℕ) (s : R), y = r ^ e * s ∧ ¬ (r ∣ s))
    (wellFounded_dvdNotUnit (α := R)) x (fun y ih hy => ?_) hx
  by_cases hdvd : r ∣ y
  · rcases hdvd with ⟨y₁, hy₁⟩
    have hy₁_ne : y₁ ≠ 0 := fun h0 => hy (by rw [hy₁, h0, mul_zero])
    have hdnu : DvdNotUnit y₁ y := ⟨hy₁_ne, r, hr.not_isUnit, by rw [mul_comm, hy₁]⟩
    rcases ih y₁ hdnu hy₁_ne with ⟨e, s, hy₁_eq, hns⟩
    exact ⟨e + 1, s, by rw [hy₁, hy₁_eq]; ring, hns⟩
  · exact ⟨0, y, by simp, hdvd⟩

private lemma helmer_dvd_of_irreducible_dvd {R : Type*} [CommRing R]
    [IsPrincipalIdealRing R] {s a p : R}
    (hs_min : ∀ s' : R, ¬ IsUnit s' → s' ∣ s → ¬ IsCoprime s' a)
    (hp_irr : Irreducible p) (hp_s : p ∣ s) : p ∣ a := by
  by_contra hp_na
  exact hs_min p hp_irr.not_isUnit hp_s (isCoprime_of_irreducible_not_dvd hp_irr hp_na)

private lemma helmer_not_dvd_right_of_irreducible_dvd {R : Type*} [CommRing R]
    {t a p : R} (ht_cop : IsCoprime t a) (hp_irr : Irreducible p) (hp_a : p ∣ a) :
    ¬ (p ∣ t) :=
  fun hp_t => hp_irr.not_isUnit (ht_cop.isUnit_of_dvd' hp_t hp_a)

private lemma prod_dvd_of_normalized_irreducible_dvd {R : Type*} [CommRing R]
    [IsPrincipalIdealRing R] [NormalizationMonoid R] (u : Finset R) {x : R}
    (hnorm : ∀ q ∈ u, q ∈ nonAssocSet R) (hirr : ∀ q ∈ u, Irreducible q)
    (hdvd : ∀ q ∈ u, q ∣ x) : (∏ q ∈ u, q) ∣ x := by
  classical
  revert hnorm hirr hdvd
  induction u using Finset.induction_on with
  | empty =>
    intro _ _ _
    simp
  | @insert p v hp_not_mem ih =>
    intro hnorm hirr hdvd
    have hp_in : p ∈ insert p v := Finset.mem_insert_self p v
    have hv_sub : ∀ q ∈ v, q ∈ insert p v := fun _ hq => Finset.mem_insert_of_mem hq
    have hcop : IsCoprime p (∏ q ∈ v, q) :=
      IsCoprime.prod_right fun q hq =>
        isCoprime_of_irreducible_mem_nonAssocSet_ne
          (hnorm p hp_in) (hnorm q (hv_sub q hq))
          (hirr p hp_in) (hirr q (hv_sub q hq))
          (fun heq => hp_not_mem (heq ▸ hq))
    rw [Finset.prod_insert hp_not_mem]
    exact hcop.mul_dvd (hdvd p hp_in)
      (ih (fun q hq => hnorm q (hv_sub q hq))
        (fun q hq => hirr q (hv_sub q hq))
        (fun q hq => hdvd q (hv_sub q hq)))

end ArithmeticHelpers

/-! ### 2. Invariant-factor criterion for left-adequate decompositions -/

section InvariantCriterion

private lemma case1_exists_leftDivisor {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizedGCDMonoid R]
    {A B ST₁ D₀ : Matrix (Fin 2) (Fin 2) R} {P_ST₁ Q_ST₁ : GL (Fin 2) R} {μ₁ μ₂ ω₂ : R}
    (hST₁ : IsSmithTransform ST₁ P_ST₁ Q_ST₁ μ₁ μ₂) (hμ₁_ne : μ₁ ≠ 0)
    (hST₁_B : IsLeftDivisor ST₁ B) (hD₀_gcd : IsLeftGCD A B D₀)
    (hD₀_spec : matrixSpectrum D₀ = elemSpectrum ω₂)
    (hnot_sub : ¬ (matrixSpectrum ST₁ ⊆ elemSpectrum ω₂)) :
    ∃ P : Matrix (Fin 2) (Fin 2) R, ¬ IsUnit P ∧ IsLeftDivisor P ST₁ ∧ IsLeftCoprime A P := by
  obtain ⟨t, ht_in, ht_not⟩ := Set.not_subset.mp hnot_sub
  rw [hST₁.matrixSpectrum_eq, mem_elemSpectrum_iff] at ht_in
  rcases ht_in with ⟨ht_norm, rfl | ⟨ht_irr, ht_μ₂⟩⟩
  · exact (ht_not (one_mem_elemSpectrum ω₂)).elim
  · let L : Matrix (Fin 2) (Fin 2) R :=
      (↑P_ST₁⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![1, t]
    have hL : IsSmithTransform L P_ST₁ 1 1 t :=
      (isSmithTransform_def L P_ST₁ 1 1 t).mpr
        ⟨by simp [L], one_dvd t, one_mem_nonAssocSet R, ht_norm⟩
    have hass : Associated t L.det := by simpa using hL.associated_det
    have hL_irr : Irreducible L.det := hass.irreducible ht_irr
    have hL_nu : ¬ IsUnit L := mt (Matrix.isUnit_iff_isUnit_det L).mp hL_irr.not_isUnit
    have hL_ST₁ : IsLeftDivisor L ST₁ :=
      (fact2 hST₁ hL (Or.inr hμ₁_ne)).mpr
        ⟨one_dvd μ₁, ht_μ₂, by rw [mul_inv_cancel]; exact one_mem_LSet μ₁ t⟩
    have hcop : IsLeftCoprime A L := by
      by_contra hnot_cop
      have hLA : IsLeftDivisor L A := lemma1 hL_irr hnot_cop
      have hLB : IsLeftDivisor L B := hL_ST₁.trans hST₁_B
      have hLD₀ : IsLeftDivisor L D₀ :=
        ((isLeftGCD_def A B D₀).mp hD₀_gcd).2 L ((isLeftCommonDivisor_def L A B).mpr ⟨hLA, hLB⟩)
      have ht_D₀ : t ∈ matrixSpectrum D₀ := by
        rw [matrixSpectrum_eq_elemSpectrum_det]
        exact (mem_elemSpectrum_of_irreducible ht_norm ht_irr).mpr (hass.dvd.trans hLD₀.det_dvd)
      exact ht_not (hD₀_spec ▸ ht_D₀)
    exact ⟨L, hL_nu, hL_ST₁, hcop⟩

private lemma case2a_exists_leftDivisor {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizedGCDMonoid R]
    {A ST₁ : Matrix (Fin 2) (Fin 2) R} {P_A Q_A P_ST₁ Q_ST₁ : GL (Fin 2) R} {α₁ α₂ μ₁ μ₂ r : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hST₁ : IsSmithTransform ST₁ P_ST₁ Q_ST₁ μ₁ μ₂)
    (hAdet : A.det ≠ 0) (hμ₁_ne : μ₁ ≠ 0)
    (hr_norm : r ∈ nonAssocSet R) (hr_irr : Irreducible r) (hr_nα₁ : ¬ (r ∣ α₁)) (hr_μ₁ : r ∣ μ₁) :
    ∃ P : Matrix (Fin 2) (Fin 2) R, ¬ IsUnit P ∧ IsLeftDivisor P ST₁ ∧ IsLeftCoprime A P := by
  let S_swap : GL (Fin 2) R := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    gl_mul_two_eq_one 0 1 1 0 0 1 1 0 (by ring) (by ring) (by ring) (by ring),
    gl_mul_two_eq_one 0 1 1 0 0 1 1 0 (by ring) (by ring) (by ring) (by ring)⟩
  let P_M : GL (Fin 2) R := S_swap * P_A
  let M : Matrix (Fin 2) (Fin 2) R :=
    (↑P_M⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![r, r]
  let M₁ : Matrix (Fin 2) (Fin 2) R :=
    (↑P_M⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![1, r]
  let M₂ : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal ![r, 1]
  have hM : IsSmithTransform M P_M 1 r r :=
    (isSmithTransform_def M P_M 1 r r).mpr ⟨by simp [M], dvd_rfl, hr_norm, hr_norm⟩
  have hM_ST₁ : IsLeftDivisor M ST₁ :=
    mon_thm_five_three_diag_sq hST₁ hμ₁_ne hr_μ₁ hM.snfPair_eq
  have hM₁_M : IsLeftDivisor M₁ M := by
    refine (isLeftDivisor_def M₁ M).mpr ⟨M₂, ?_⟩
    have hdiag : Matrix.diagonal ![1, r] * Matrix.diagonal ![r, 1] = Matrix.diagonal ![r, r] := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
    simp only [M, M₁, M₂, Matrix.mul_assoc, hdiag]
  have hM₁_ST₁ : IsLeftDivisor M₁ ST₁ := hM₁_M.trans hM_ST₁
  have hM₁ : IsSmithTransform M₁ P_M 1 1 r :=
    (isSmithTransform_def M₁ P_M 1 1 r).mpr
      ⟨by simp [M₁], one_dvd r, one_mem_nonAssocSet R, hr_norm⟩
  have hass : Associated r M₁.det := by simpa using hM₁.associated_det
  have hM₁_irr : Irreducible M₁.det := hass.irreducible hr_irr
  have hM₁_nu : ¬ IsUnit M₁ := mt (Matrix.isUnit_iff_isUnit_det M₁).mp hM₁_irr.not_isUnit
  have hcop : IsLeftCoprime A M₁ := by
    refine (fact1_part2 (isElementaryDivisorRing_of_isPrincipalIdealRing R)
      hA hM₁ hAdet hM₁_irr.ne_zero).mpr ?_
    have hPM_PA : P_M * P_A⁻¹ = S_swap := by simp [P_M, mul_assoc]
    have h10 : ((P_M * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
      rw [hPM_PA]; rfl
    rw [h10, mul_one]
    have hgcd_r : GCDMonoid.gcd r (GCDMonoid.lcm α₁ 1) = 1 := by
      refine gcd_eq_one_of_isRelPrime fun d hdr hdl => ?_
      rcases hr_irr.dvd_iff.mp hdr with hu | hass_d
      · exact hu
      · exact (hr_nα₁ (hass_d.dvd.trans (hdl.trans (lcm_dvd dvd_rfl (one_dvd α₁))))).elim
    rw [hgcd_r, gcd_one_right_eq_one]
  exact ⟨M₁, hM₁_nu, hM₁_ST₁, hcop⟩

private lemma case2b_exists_leftDivisor {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizedGCDMonoid R]
    {A B ST₁ : Matrix (Fin 2) (Fin 2) R} {P_A Q_A P_B Q_B P_ST₁ Q_ST₁ : GL (Fin 2) R}
    {α₁ α₂ β₁ β₂ μ₁ μ₂ r : R} {u : ℕ}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hST₁ : IsSmithTransform ST₁ P_ST₁ Q_ST₁ μ₁ μ₂)
    (hAdet : A.det ≠ 0) (hβ₁_ne : β₁ ≠ 0) (hμ₁_ne : μ₁ ≠ 0) (hST₁_B : IsLeftDivisor ST₁ B)
    (hr_irr : Irreducible r) (hr_nα₁ : ¬ (r ∣ α₁))
    (hr_nτ : ¬ (r ∣ ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0))
    (hru_β₁ : r ^ u ∣ β₁) (hn_ru1_β₁ : ¬ (r ^ (u + 1) ∣ β₁))
    (hr_pow_μμ : r ^ (u + 1) ∣ μ₁ * μ₂) (hr_nμ₁ : ¬ (r ∣ μ₁)) :
    ∃ P : Matrix (Fin 2) (Fin 2) R, ¬ IsUnit P ∧ IsLeftDivisor P ST₁ ∧ IsLeftCoprime A P := by
  have hr_pow_μ₂ : r ^ (u + 1) ∣ μ₂ :=
    ((isCoprime_of_irreducible_not_dvd hr_irr hr_nμ₁).pow_left).dvd_of_dvd_mul_left
      (mul_comm μ₁ μ₂ ▸ hr_pow_μμ)
  let q : R := normalize (r ^ (u + 1))
  have hq_norm : q ∈ nonAssocSet R := normalize_mem_nonAssocSet _
  have hq_μ₂ : q ∣ μ₂ := normalize_dvd_iff.mpr hr_pow_μ₂
  have hq_ne : q ≠ 0 := normalize_eq_zero.not.mpr (pow_ne_zero (u + 1) hr_irr.ne_zero)
  have hq_nu : ¬ IsUnit q := fun hu =>
    hr_irr.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self r (Nat.succ_ne_zero u))
      ((normalize_associated (r ^ (u + 1))).isUnit_iff.mp hu))
  let K : Matrix (Fin 2) (Fin 2) R :=
    (↑P_ST₁⁻¹ : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![1, q]
  have hK : IsSmithTransform K P_ST₁ 1 1 q :=
    (isSmithTransform_def K P_ST₁ 1 1 q).mpr
      ⟨by simp [K], one_dvd q, one_mem_nonAssocSet R, hq_norm⟩
  have hassK : Associated q K.det := by simpa using hK.associated_det
  have hK_det : K.det ≠ 0 := fun h0 => hq_ne (hassK.eq_zero_iff.mpr h0)
  have hK_nu : ¬ IsUnit K := fun hu =>
    hq_nu (hassK.isUnit_iff.mpr ((Matrix.isUnit_iff_isUnit_det K).mp hu))
  have hK_ST₁ : IsLeftDivisor K ST₁ :=
    (fact2 hST₁ hK (Or.inr hμ₁_ne)).mpr
      ⟨one_dvd μ₁, hq_μ₂, by rw [mul_inv_cancel]; exact one_mem_LSet μ₁ q⟩
  have hK_B : IsLeftDivisor K B := hK_ST₁.trans hST₁_B
  let X : GL (Fin 2) R := P_ST₁ * P_B⁻¹
  have hX_in : X ∈ LSet β₁ q := ((fact2 hB hK (Or.inr hβ₁_ne)).mp hK_B).2.2
  have hr_pow_Xβ₁ : r ^ (u + 1) ∣ (X : Matrix (Fin 2) (Fin 2) R) 1 0 * β₁ :=
    normalize_dvd_iff.mp ((mem_LSet_iff_dvd_mul (Or.inr hβ₁_ne)).mp hX_in)
  obtain ⟨m₁, hm₁⟩ := hru_β₁
  have hr_nm₁ : ¬ (r ∣ m₁) := by
    rintro ⟨c, hc⟩
    exact hn_ru1_β₁ ⟨c, by rw [hm₁, hc]; ring⟩
  have hr_Xm₁ : r ∣ (X : Matrix (Fin 2) (Fin 2) R) 1 0 * m₁ := by
    obtain ⟨k, hk⟩ := hr_pow_Xβ₁
    refine ⟨k, mul_left_cancel₀ (pow_ne_zero u hr_irr.ne_zero) ?_⟩
    calc r ^ u * ((X : Matrix (Fin 2) (Fin 2) R) 1 0 * m₁)
        = (X : Matrix (Fin 2) (Fin 2) R) 1 0 * (r ^ u * m₁) := by ring
      _ = r ^ (u + 1) * k := by rw [← hm₁, hk]
      _ = r ^ u * (r * k) := by ring
  have hr_prime : Prime r := prime_of_irreducible_of_isBezout_ma hr_irr
  have hr_X10 : r ∣ (X : Matrix (Fin 2) (Fin 2) R) 1 0 :=
    (hr_prime.dvd_or_dvd hr_Xm₁).resolve_right hr_nm₁
  have hr_nX11 : ¬ (r ∣ (X : Matrix (Fin 2) (Fin 2) R) 1 1) := by
    intro hr_X11
    have hdet_u : IsUnit (X : Matrix (Fin 2) (Fin 2) R).det := Matrix.isUnits_det_units X
    have hr_det : r ∣ (X : Matrix (Fin 2) (Fin 2) R).det := by
      rw [Matrix.det_fin_two]
      exact dvd_sub (dvd_mul_of_dvd_right hr_X11 _) (dvd_mul_of_dvd_right hr_X10 _)
    exact hr_irr.not_isUnit (isUnit_of_dvd_unit hr_det hdet_u)
  let τ' : Matrix (Fin 2) (Fin 2) R := (P_ST₁ * P_A⁻¹ : GL (Fin 2) R)
  have hr_nτ' : ¬ (r ∣ τ' 1 0) := by
    intro hr_τ'
    have hmul : P_ST₁ * P_A⁻¹ = X * (P_B * P_A⁻¹) := by simp [X, mul_assoc]
    have hτ'_eq : τ' 1 0 =
        (X : Matrix (Fin 2) (Fin 2) R) 1 0 *
          ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 +
        (X : Matrix (Fin 2) (Fin 2) R) 1 1 *
          ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
      change ((P_ST₁ * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = _
      rw [hmul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hτ'_eq] at hr_τ'
    have hr_prod : r ∣ (X : Matrix (Fin 2) (Fin 2) R) 1 1 *
        ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 :=
      (dvd_add_right (dvd_mul_of_dvd_left hr_X10 _)).mp hr_τ'
    rcases hr_prime.dvd_or_dvd hr_prod with h1 | h2
    · exact hr_nX11 h1
    · exact hr_nτ h2
  have hcop : IsLeftCoprime A K := by
    refine (fact1_part2 (isElementaryDivisorRing_of_isPrincipalIdealRing R)
      hA hK hAdet hK_det).mpr ?_
    have hgcd_q : GCDMonoid.gcd q (GCDMonoid.lcm α₁ 1 * τ' 1 0) = 1 := by
      refine gcd_eq_one_of_isRelPrime fun d hdq hdm => ?_
      by_contra hd_nu
      have hd_ne : d ≠ 0 := fun h0 => hq_ne (zero_dvd_iff.mp (h0 ▸ hdq))
      obtain ⟨p, hp_irr, hp_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
      have hp_rpow : p ∣ r ^ (u + 1) := dvd_normalize_iff.mp (hp_d.trans hdq)
      have hp_r : p ∣ r := (prime_of_irreducible_of_isBezout_ma hp_irr).dvd_of_dvd_pow hp_rpow
      have hass_rp : Associated r p :=
        (hr_irr.dvd_iff.mp hp_r).resolve_left hp_irr.not_isUnit
      have hr_m : r ∣ GCDMonoid.lcm α₁ 1 * τ' 1 0 := hass_rp.dvd.trans (hp_d.trans hdm)
      rcases hr_prime.dvd_or_dvd hr_m with h1 | h2
      · exact hr_nα₁ (h1.trans (lcm_dvd dvd_rfl (one_dvd α₁)))
      · exact hr_nτ' h2
    change GCDMonoid.gcd α₂ (GCDMonoid.gcd q (GCDMonoid.lcm α₁ 1 * τ' 1 0)) = 1
    rw [hgcd_q, gcd_one_right_eq_one]
  exact ⟨K, hK_nu, hK_ST₁, hcop⟩

/-- Invariant-factor criterion for a factorization $B = S T$ of nonsingular $2 \times 2$ matrices
over a commutative principal ideal domain with normalized GCDs to form a left-adequate
decomposition of $B$ with respect to $A$: suppose $A, B, S$ have Smith transformations with
invariant factors $(\alpha_1, \alpha_2)$, $(\beta_1, \beta_2)$, $(\sigma_1, \sigma_2)$, let
$\tau = P_B P_A^{-1}$ and $\omega_2 = \gcd(\alpha_2, \gcd(\beta_2, \mathrm{lcm}(\alpha_1, \beta_1)
\tau_{2,1}))$, suppose no non-unit left divisor of $S$ is left coprime to $A$, no irreducible
divisor of $\gcd(\omega_2, \alpha_1)$ divides $\det(T)$, and every irreducible $r \mid \omega_2$
with $r \nmid \alpha_1$ and $r \mid \det(T)$ either divides $\tau_{2,1}$ with
$r \sigma_2 \nmid \beta_2$ or fails to divide $\tau_{2,1}$ while $\sigma_2$ carries at least the
exact $r$-adic power dividing $\beta_1$. Then `IsLeftAdequateDecomp B A S T` holds. -/
theorem isLeftAdequateDecomp_of_invariant_conditions {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizedGCDMonoid R]
    {A B S T : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B P_S Q_S : GL (Fin 2) R} {α₁ α₂ β₁ β₂ σ₁ σ₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hS : IsSmithTransform S P_S Q_S σ₁ σ₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) (hBST : B = S * T)
    (hS_cond1 : ∀ L : Matrix (Fin 2) (Fin 2) R,
      ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L)
    (hno_α₁ : ∀ r : R, Irreducible r →
      r ∣ GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂
        (GCDMonoid.lcm α₁ β₁ * ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0)) →
      r ∣ α₁ → ¬ (r ∣ T.det))
    (hdiv_τ : ∀ r : R, Irreducible r →
      r ∣ GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂
        (GCDMonoid.lcm α₁ β₁ * ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0)) →
      ¬ (r ∣ α₁) → r ∣ T.det →
      (r ∣ ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 ∧ ¬ (r * σ₂ ∣ β₂)) ∨
        (¬ (r ∣ ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0) ∧
          ∃ u : ℕ, r ^ u ∣ β₁ ∧ ¬ (r ^ (u + 1) ∣ β₁) ∧ r ^ u ∣ σ₂)) :
    IsLeftAdequateDecomp B A S T := by
  classical
  rw [matrix_isLeftAdequateDecomp_iff]
  refine ⟨hBST, hS_cond1, fun T₁ hT₁_nu hT₁T => ?_⟩
  obtain ⟨T₂, hT_eq⟩ := (isLeftDivisor_def T₁ T).mp hT₁T
  have hB_eq : B = (S * T₁) * T₂ := by rw [hBST, hT_eq, Matrix.mul_assoc]
  have hST₁_B : IsLeftDivisor (S * T₁) B := (isLeftDivisor_def (S * T₁) B).mpr ⟨T₂, hB_eq⟩
  have hST₁_det : (S * T₁).det ≠ 0 :=
    fun h0 => hBdet (by rw [hB_eq, Matrix.det_mul, h0, zero_mul])
  have hSdet : S.det ≠ 0 := fun h0 => hST₁_det (by rw [Matrix.det_mul, h0, zero_mul])
  have hT₁_det : T₁.det ≠ 0 := fun h0 => hST₁_det (by rw [Matrix.det_mul, h0, mul_zero])
  obtain ⟨hβ₁_ne, _⟩ := hB.ne_zero_of_det_ne_zero hBdet
  obtain ⟨_, hσ₂_ne⟩ := hS.ne_zero_of_det_ne_zero hSdet
  obtain ⟨P_ST₁, Q_ST₁, μ₁, μ₂, hST₁⟩ := exists_isSmithTransform (S * T₁)
  obtain ⟨hμ₁_ne, _⟩ := hST₁.ne_zero_of_det_ne_zero hST₁_det
  let τ : Matrix (Fin 2) (Fin 2) R := (P_B * P_A⁻¹ : GL (Fin 2) R)
  let ω₂ : R := GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂ (GCDMonoid.lcm α₁ β₁ * τ 1 0))
  obtain ⟨D₀, _, _, hD₀_gcd, -⟩ := exists_isLeftGCD_bezout_of_isBezout A B
  have hD₀_snf : snfPair D₀ = (GCDMonoid.gcd α₁ β₁, ω₂) :=
    fact1_part1_snfPair hA hB hAdet hBdet D₀ hD₀_gcd
  have hD₀_spec : matrixSpectrum D₀ = elemSpectrum ω₂ := by rw [matrixSpectrum_def, hD₀_snf]
  by_cases hspec : matrixSpectrum (S * T₁) ⊆ elemSpectrum ω₂
  · have hT₁_det_nu : ¬ IsUnit T₁.det := mt (Matrix.isUnit_iff_isUnit_det T₁).mpr hT₁_nu
    obtain ⟨r₀, hr₀_irr, hr₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hT₁_det_nu hT₁_det
    let r : R := normalize r₀
    have hr_norm : r ∈ nonAssocSet R := normalize_mem_nonAssocSet r₀
    have hr_irr : Irreducible r := irreducible_normalize_iff.mpr hr₀_irr
    have hr_T₁ : r ∣ T₁.det := normalize_dvd_iff.mpr hr₀_dvd
    have hr_T : r ∣ T.det := hr_T₁.trans hT₁T.det_dvd
    have hr_ST₁ : r ∣ (S * T₁).det := by
      rw [Matrix.det_mul]; exact dvd_mul_of_dvd_right hr_T₁ S.det
    have hr_in_ω₂ : r ∈ elemSpectrum ω₂ := by
      refine hspec ?_
      rw [matrixSpectrum_eq_elemSpectrum_det]
      exact (mem_elemSpectrum_of_irreducible hr_norm hr_irr).mpr hr_ST₁
    have hr_ω₂ : r ∣ ω₂ := (mem_elemSpectrum_of_irreducible hr_norm hr_irr).mp hr_in_ω₂
    have hr_nα₁ : ¬ (r ∣ α₁) := fun hr_α₁ => hno_α₁ r hr_irr hr_ω₂ hr_α₁ hr_T
    have hdet_dvd_μμ : σ₂ * T₁.det ∣ μ₁ * μ₂ := by
      have h1 : σ₂ * T₁.det ∣ (σ₁ * σ₂) * T₁.det :=
        mul_dvd_mul_right (dvd_mul_left σ₂ σ₁) T₁.det
      have h2 : (σ₁ * σ₂) * T₁.det ∣ (S * T₁).det := by
        rw [Matrix.det_mul]; exact mul_dvd_mul_right hS.associated_det.dvd T₁.det
      exact h1.trans (h2.trans hST₁.associated_det.symm.dvd)
    rcases hdiv_τ r hr_irr hr_ω₂ hr_nα₁ hr_T with
      ⟨_, hn_rσ₂⟩ | ⟨hr_nτ, u, hru_β₁, hn_ru1_β₁, hru_σ₂⟩
    · obtain ⟨e, s₀, hσ₂_eq, hr_ns₀⟩ := exists_eq_pow_mul_and_not_dvd hσ₂_ne hr_irr
      have hSB : IsLeftDivisor S B := (isLeftDivisor_def S B).mpr ⟨T, hBST⟩
      have hσ₂_β₂ : σ₂ ∣ β₂ := ((fact2 hB hS (Or.inr hβ₁_ne)).mp hSB).2.1
      have hμ₂_β₂ : μ₂ ∣ β₂ := ((fact2 hB hST₁ (Or.inr hβ₁_ne)).mp hST₁_B).2.1
      have hn_rpow_μ₂ : ¬ (r ^ (e + 1) ∣ μ₂) := by
        intro hrpow_μ₂
        have hs₀_β₂ : s₀ ∣ β₂ := dvd_trans ⟨r ^ e, by rw [hσ₂_eq, mul_comm]⟩ hσ₂_β₂
        have hcop_s₀ : IsCoprime (r ^ (e + 1)) s₀ :=
          (isCoprime_of_irreducible_not_dvd hr_irr hr_ns₀).pow_left
        have hprod_β₂ : r ^ (e + 1) * s₀ ∣ β₂ :=
          hcop_s₀.mul_dvd (hrpow_μ₂.trans hμ₂_β₂) hs₀_β₂
        exact hn_rσ₂ (by rwa [show r * σ₂ = r ^ (e + 1) * s₀ by rw [hσ₂_eq]; ring])
      have hrpow_μμ : r ^ (e + 1) ∣ μ₁ * μ₂ :=
        (by rw [pow_succ]; exact mul_dvd_mul ⟨s₀, hσ₂_eq⟩ hr_T₁ :
          r ^ (e + 1) ∣ σ₂ * T₁.det).trans hdet_dvd_μμ
      have hr_μ₁ : r ∣ μ₁ := by
        by_contra hr_nμ₁
        exact hn_rpow_μ₂
          (((isCoprime_of_irreducible_not_dvd hr_irr hr_nμ₁).pow_left).dvd_of_dvd_mul_left
            (mul_comm μ₁ μ₂ ▸ hrpow_μμ))
      exact case2a_exists_leftDivisor hA hST₁ hAdet hμ₁_ne hr_norm hr_irr hr_nα₁ hr_μ₁
    · have hrpow_μμ : r ^ (u + 1) ∣ μ₁ * μ₂ :=
        (by rw [pow_succ]; exact mul_dvd_mul hru_σ₂ hr_T₁ :
          r ^ (u + 1) ∣ σ₂ * T₁.det).trans hdet_dvd_μμ
      by_cases hr_μ₁ : r ∣ μ₁
      · exact case2a_exists_leftDivisor hA hST₁ hAdet hμ₁_ne hr_norm hr_irr hr_nα₁ hr_μ₁
      · exact case2b_exists_leftDivisor hA hB hST₁ hAdet hβ₁_ne hμ₁_ne hST₁_B
          hr_irr hr_nα₁ hr_nτ hru_β₁ hn_ru1_β₁ hrpow_μμ hr_μ₁
  · exact case1_exists_leftDivisor hST₁ hμ₁_ne hST₁_B hD₀_gcd hD₀_spec hspec

/-- Sufficient Smith-normal-form and transforming-entry criterion concluding directly that $S$ is a
left adequate part of $B$ with respect to $A$ for nonsingular $2 \times 2$ matrices over a
commutative principal ideal domain with normalized GCDs. -/
theorem isLeftAdequatePart_of_invariant_conditions {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizedGCDMonoid R]
    {A B S T : Matrix (Fin 2) (Fin 2) R}
    {P_A Q_A P_B Q_B P_S Q_S : GL (Fin 2) R} {α₁ α₂ β₁ β₂ σ₁ σ₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hS : IsSmithTransform S P_S Q_S σ₁ σ₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) (hBST : B = S * T)
    (hS_cond1 : ∀ L : Matrix (Fin 2) (Fin 2) R,
      ¬ IsUnit L → IsLeftDivisor L S → ¬ IsLeftCoprime A L)
    (hno_α₁ : ∀ r : R, Irreducible r →
      r ∣ GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂
        (GCDMonoid.lcm α₁ β₁ * ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0)) →
      r ∣ α₁ → ¬ (r ∣ T.det))
    (hdiv_τ : ∀ r : R, Irreducible r →
      r ∣ GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂
        (GCDMonoid.lcm α₁ β₁ * ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0)) →
      ¬ (r ∣ α₁) → r ∣ T.det →
      (r ∣ ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 ∧ ¬ (r * σ₂ ∣ β₂)) ∨
        (¬ (r ∣ ((P_B * P_A⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0) ∧
          ∃ u : ℕ, r ^ u ∣ β₁ ∧ ¬ (r ^ (u + 1) ∣ β₁) ∧ r ^ u ∣ σ₂)) :
    IsLeftAdequatePart B A S :=
  (isLeftAdequatePart_def B A S).mpr
    ⟨T, isLeftAdequateDecomp_of_invariant_conditions hA hB hS hAdet hBdet hBST
      hS_cond1 hno_α₁ hdiv_τ⟩

end InvariantCriterion

/-! ### 3. Constructive existence of left-adequate parts for nonsingular `2 × 2` matrices -/

section LeftAdequacyExistence

private lemma exists_adequate_invariant_factors {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizedGCDMonoid R]
    {α₁ α₂ β₁ β₂ τ₂₁ : R} (hβ₁_ne : β₁ ≠ 0) (hβ₂_ne : β₂ ≠ 0)
    (hα₁₂ : α₁ ∣ α₂) (hβ₁₂ : β₁ ∣ β₂) :
    let ω₂ := GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂ (GCDMonoid.lcm α₁ β₁ * τ₂₁))
    ∃ σ₁ σ₂ : R,
      σ₁ ∈ nonAssocSet R ∧ σ₂ ∈ nonAssocSet R ∧ σ₁ ∣ σ₂ ∧ σ₁ ∣ β₁ ∧ σ₂ ∣ β₂ ∧
      elemSpectrum σ₁ ⊆ elemSpectrum α₁ ∧ elemSpectrum σ₂ ⊆ elemSpectrum ω₂ ∧
      GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁) ∣ τ₂₁ ∧
      (∀ r : R, Irreducible r → r ∣ ω₂ → r ∣ α₁ →
        ∀ e₁ e₂ : ℕ, r ^ e₁ ∣ β₁ → r ^ e₂ ∣ β₂ → r ^ e₁ ∣ σ₁ ∧ r ^ e₂ ∣ σ₂) ∧
      (∀ r : R, Irreducible r → r ∣ ω₂ → ¬ (r ∣ α₁) →
        (r ∣ τ₂₁ ∧ ¬ (r * σ₂ ∣ β₂)) ∨
          (¬ (r ∣ τ₂₁) ∧ ∃ u : ℕ, r ^ u ∣ β₁ ∧ ¬ (r ^ (u + 1) ∣ β₁) ∧ r ^ u ∣ σ₂)) := by
  classical
  intro ω₂
  have hω₁_ω₂ : GCDMonoid.gcd α₁ β₁ ∣ ω₂ :=
    dvd_gcd ((GCDMonoid.gcd_dvd_left α₁ β₁).trans hα₁₂)
      (dvd_gcd ((GCDMonoid.gcd_dvd_right α₁ β₁).trans hβ₁₂)
        (dvd_mul_of_dvd_left ((GCDMonoid.gcd_dvd_left α₁ β₁).trans (dvd_lcm_left α₁ β₁)) τ₂₁))
  obtain ⟨t₁, hrel₁⟩ := exists_isRelativelyPrimePart_of_isPrincipalIdealRing α₁ hβ₁_ne
  obtain ⟨s₁, hβ₁_eq, ht₁_cop, hs₁_min⟩ := (isRelativelyPrimePart_def β₁ α₁ t₁).mp hrel₁
  have hs₁_ne : s₁ ≠ 0 := fun h0 => hβ₁_ne (by rw [hβ₁_eq, h0, zero_mul])
  obtain ⟨t₂, hrel₂⟩ := exists_isRelativelyPrimePart_of_isPrincipalIdealRing ω₂ hβ₂_ne
  obtain ⟨s₂, hβ₂_eq, ht₂_cop, hs₂_min⟩ := (isRelativelyPrimePart_def β₂ ω₂ t₂).mp hrel₂
  have hs₂_ne : s₂ ≠ 0 := fun h0 => hβ₂_ne (by rw [hβ₂_eq, h0, zero_mul])
  obtain ⟨b₂, hrel₃⟩ := exists_isRelativelyPrimePart_of_isPrincipalIdealRing (α₁ * τ₂₁) hs₂_ne
  obtain ⟨a₂, hs₂_eq, hb₂_cop, ha₂_min⟩ :=
    (isRelativelyPrimePart_def s₂ (α₁ * τ₂₁) b₂).mp hrel₃
  have hb₂_ne : b₂ ≠ 0 := fun h0 => hs₂_ne (by rw [hs₂_eq, h0, mul_zero])
  let c : R := GCDMonoid.gcd b₂ β₁
  have hc_ne : c ≠ 0 := fun h0 => hb₂_ne (zero_dvd_iff.mp (h0 ▸ GCDMonoid.gcd_dvd_left b₂ β₁))
  let σ₁ : R := normalize s₁
  let σ₂ : R := normalize (a₂ * c)
  have hσ₁_norm : σ₁ ∈ nonAssocSet R := normalize_mem_nonAssocSet s₁
  have hσ₂_norm : σ₂ ∈ nonAssocSet R := normalize_mem_nonAssocSet (a₂ * c)
  have hσ₁_β₁ : σ₁ ∣ β₁ := normalize_dvd_iff.mpr ⟨t₁, hβ₁_eq⟩
  have hσ₂_s₂ : σ₂ ∣ s₂ :=
    normalize_dvd_iff.mpr (hs₂_eq ▸ mul_dvd_mul_left a₂ (GCDMonoid.gcd_dvd_left b₂ β₁))
  have hσ₂_β₂ : σ₂ ∣ β₂ := hσ₂_s₂.trans ⟨t₂, hβ₂_eq⟩
  have hσ₂_ne : σ₂ ≠ 0 := fun h0 => hβ₂_ne (zero_dvd_iff.mp (h0 ▸ hσ₂_β₂))
  have hs₁_a₂ : s₁ ∣ a₂ := by
    have hs₁_β₂ : s₁ ∣ β₂ := dvd_trans ⟨t₁, hβ₁_eq⟩ hβ₁₂
    have hcop_s₁_t₂ : IsCoprime s₁ t₂ := by
      refine IsRelPrime.isCoprime fun d hds hdt => ?_
      by_contra hd_nu
      have hd_ne : d ≠ 0 := fun h0 => hs₁_ne (zero_dvd_iff.mp (h0 ▸ hds))
      obtain ⟨p, hp_irr, hp_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
      have hp_α₁ : p ∣ α₁ := helmer_dvd_of_irreducible_dvd hs₁_min hp_irr (hp_d.trans hds)
      have hp_β₁ : p ∣ β₁ := (hp_d.trans hds).trans ⟨t₁, hβ₁_eq⟩
      have hp_ω₂ : p ∣ ω₂ := (dvd_gcd hp_α₁ hp_β₁).trans hω₁_ω₂
      exact helmer_not_dvd_right_of_irreducible_dvd ht₂_cop hp_irr hp_ω₂ (hp_d.trans hdt)
    have hs₁_s₂ : s₁ ∣ s₂ := hcop_s₁_t₂.dvd_of_dvd_mul_right (hβ₂_eq ▸ hs₁_β₂)
    have hcop_s₁_b₂ : IsCoprime s₁ b₂ := by
      refine IsRelPrime.isCoprime fun d hds hdb => ?_
      by_contra hd_nu
      have hd_ne : d ≠ 0 := fun h0 => hs₁_ne (zero_dvd_iff.mp (h0 ▸ hds))
      obtain ⟨p, hp_irr, hp_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
      have hp_α₁ : p ∣ α₁ := helmer_dvd_of_irreducible_dvd hs₁_min hp_irr (hp_d.trans hds)
      exact helmer_not_dvd_right_of_irreducible_dvd hb₂_cop hp_irr
        (dvd_mul_of_dvd_left hp_α₁ τ₂₁) (hp_d.trans hdb)
    exact hcop_s₁_b₂.dvd_of_dvd_mul_right (hs₂_eq ▸ hs₁_s₂)
  have hσ₁₂ : σ₁ ∣ σ₂ :=
    dvd_normalize_iff.mpr (normalize_dvd_iff.mpr (hs₁_a₂.trans (dvd_mul_right a₂ c)))
  have hσα₁ : elemSpectrum σ₁ ⊆ elemSpectrum α₁ :=
    elemSpectrum_subset_iff_irreducible_dvd.mpr fun p hp_irr hp_σ₁ =>
      helmer_dvd_of_irreducible_dvd hs₁_min hp_irr (dvd_normalize_iff.mp hp_σ₁)
  have hσω₂ : elemSpectrum σ₂ ⊆ elemSpectrum ω₂ :=
    elemSpectrum_subset_iff_irreducible_dvd.mpr fun p hp_irr hp_σ₂ =>
      helmer_dvd_of_irreducible_dvd hs₂_min hp_irr (hp_σ₂.trans hσ₂_s₂)
  have hquot_a₂ : quotGCD σ₂ β₁ ∣ a₂ := by
    have hc_σ₂ : c ∣ σ₂ := dvd_normalize_iff.mpr (dvd_mul_left c a₂)
    have hc_gcd : c ∣ GCDMonoid.gcd σ₂ β₁ := dvd_gcd hc_σ₂ (GCDMonoid.gcd_dvd_right b₂ β₁)
    obtain ⟨k, hk⟩ := hc_gcd
    have hmul_eq : k * quotGCD σ₂ β₁ = a₂ * ↑(normUnit (a₂ * c)) := by
      refine mul_left_cancel₀ hc_ne ?_
      calc c * (k * quotGCD σ₂ β₁)
          = GCDMonoid.gcd σ₂ β₁ * quotGCD σ₂ β₁ := by rw [← mul_assoc, ← hk]
        _ = σ₂ := gcd_mul_quotGCD σ₂ β₁
        _ = (a₂ * c) * ↑(normUnit (a₂ * c)) := normalize_apply (a₂ * c)
        _ = c * (a₂ * ↑(normUnit (a₂ * c))) := by ring
    refine ⟨k * ↑(normUnit (a₂ * c))⁻¹, ?_⟩
    calc a₂ = (a₂ * ↑(normUnit (a₂ * c))) * ↑(normUnit (a₂ * c))⁻¹ := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (k * quotGCD σ₂ β₁) * ↑(normUnit (a₂ * c))⁻¹ := by rw [hmul_eq]
      _ = quotGCD σ₂ β₁ * (k * ↑(normUnit (a₂ * c))⁻¹) := by ring
  have hgcd_τ : GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁) ∣ τ₂₁ := by
    let g : R := GCDMonoid.gcd (quotGCD σ₂ β₁) (diffSpectrumProd σ₂ α₁)
    have hg_a₂ : g ∣ a₂ := (GCDMonoid.gcd_dvd_left _ _).trans hquot_a₂
    let s : Finset R := ((elemSpectrum_finite hσ₂_ne).sdiff (t := elemSpectrum α₁)).toFinset
    have hs : (s : Set R) = elemSpectrum σ₂ \ elemSpectrum α₁ := Set.Finite.coe_toFinset _
    have hmem_s : ∀ q ∈ s, q ∈ nonAssocSet R ∧ Irreducible q ∧ ¬ (q ∣ α₁) := by
      intro q hq
      have hq_diff : q ∈ elemSpectrum σ₂ \ elemSpectrum α₁ := hs ▸ Finset.mem_coe.mpr hq
      rcases mem_elemSpectrum_iff.mp hq_diff.1 with ⟨hq_norm, rfl | ⟨hq_irr, _⟩⟩
      · exact (hq_diff.2 (one_mem_elemSpectrum α₁)).elim
      · exact ⟨hq_norm, hq_irr, mt (mem_elemSpectrum_of_irreducible hq_norm hq_irr).mpr hq_diff.2⟩
    let d₁ : R := ∏ q ∈ s with q ∣ τ₂₁, q
    let d₂ : R := ∏ q ∈ s with ¬ (q ∣ τ₂₁), q
    have hprod_split : diffSpectrumProd σ₂ α₁ = d₁ * d₂ := by
      rw [diffSpectrumProd_eq_prod_of_finset hσ₂_ne hs]
      exact (Finset.prod_filter_mul_prod_filter_not s (fun q => q ∣ τ₂₁) id).symm
    have hcop_g_d₂ : IsCoprime g d₂ := by
      have hd₂_a₂ : IsCoprime d₂ a₂ := by
        refine IsCoprime.prod_left fun q hq => ?_
        obtain ⟨hq_s, hq_nτ⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, hq_irr, hq_nα₁⟩ := hmem_s q hq_s
        have hq_na₂ : ¬ (q ∣ a₂) := by
          intro hq_a₂
          have hq_mul : q ∣ α₁ * τ₂₁ := helmer_dvd_of_irreducible_dvd ha₂_min hq_irr hq_a₂
          rcases (prime_of_irreducible_of_isBezout_ma hq_irr).dvd_or_dvd hq_mul with h1 | h2
          · exact hq_nα₁ h1
          · exact hq_nτ h2
        exact isCoprime_of_irreducible_not_dvd hq_irr hq_na₂
      exact (hd₂_a₂.of_isCoprime_of_dvd_right hg_a₂).symm
    have hg_d₁ : g ∣ d₁ :=
      hcop_g_d₂.dvd_of_dvd_mul_right (hprod_split ▸ GCDMonoid.gcd_dvd_right _ _)
    have hd₁_τ : d₁ ∣ τ₂₁ :=
      prod_dvd_of_normalized_irreducible_dvd (s.filter (fun q => q ∣ τ₂₁))
        (fun q hq => (hmem_s q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => (hmem_s q (Finset.mem_filter.mp hq).1).2.1)
        (fun q hq => (Finset.mem_filter.mp hq).2)
    exact hg_d₁.trans hd₁_τ
  refine ⟨σ₁, σ₂, hσ₁_norm, hσ₂_norm, hσ₁₂, hσ₁_β₁, hσ₂_β₂, hσα₁, hσω₂, hgcd_τ, ?_, ?_⟩
  · intro r hr_irr hr_ω₂ hr_α₁ e₁ e₂ hre₁_β₁ hre₂_β₂
    have hr_nt₁ : ¬ (r ∣ t₁) := helmer_not_dvd_right_of_irreducible_dvd ht₁_cop hr_irr hr_α₁
    have hre₁_s₁ : r ^ e₁ ∣ s₁ :=
      ((isCoprime_of_irreducible_not_dvd hr_irr hr_nt₁).pow_left).dvd_of_dvd_mul_right
        (hβ₁_eq ▸ hre₁_β₁)
    have hr_nt₂ : ¬ (r ∣ t₂) := helmer_not_dvd_right_of_irreducible_dvd ht₂_cop hr_irr hr_ω₂
    have hre₂_s₂ : r ^ e₂ ∣ s₂ :=
      ((isCoprime_of_irreducible_not_dvd hr_irr hr_nt₂).pow_left).dvd_of_dvd_mul_right
        (hβ₂_eq ▸ hre₂_β₂)
    have hr_nb₂ : ¬ (r ∣ b₂) :=
      helmer_not_dvd_right_of_irreducible_dvd hb₂_cop hr_irr (dvd_mul_of_dvd_left hr_α₁ τ₂₁)
    have hre₂_a₂ : r ^ e₂ ∣ a₂ :=
      ((isCoprime_of_irreducible_not_dvd hr_irr hr_nb₂).pow_left).dvd_of_dvd_mul_right
        (hs₂_eq ▸ hre₂_s₂)
    exact ⟨dvd_normalize_iff.mpr hre₁_s₁, dvd_normalize_iff.mpr (dvd_mul_of_dvd_left hre₂_a₂ c)⟩
  · intro r hr_irr hr_ω₂ hr_nα₁
    by_cases hr_τ : r ∣ τ₂₁
    · refine Or.inl ⟨hr_τ, ?_⟩
      intro hrσ₂_β₂
      obtain ⟨e₂, m₂, hm₂, hr_nm₂⟩ := exists_eq_pow_mul_and_not_dvd hβ₂_ne hr_irr
      have hr_nt₂ : ¬ (r ∣ t₂) := helmer_not_dvd_right_of_irreducible_dvd ht₂_cop hr_irr hr_ω₂
      have hre₂_s₂ : r ^ e₂ ∣ s₂ :=
        ((isCoprime_of_irreducible_not_dvd hr_irr hr_nt₂).pow_left).dvd_of_dvd_mul_right
          (hβ₂_eq ▸ ⟨m₂, hm₂⟩)
      have hr_nb₂ : ¬ (r ∣ b₂) :=
        helmer_not_dvd_right_of_irreducible_dvd hb₂_cop hr_irr (dvd_mul_of_dvd_right hr_τ α₁)
      have hre₂_a₂ : r ^ e₂ ∣ a₂ :=
        ((isCoprime_of_irreducible_not_dvd hr_irr hr_nb₂).pow_left).dvd_of_dvd_mul_right
          (hs₂_eq ▸ hre₂_s₂)
      have hre₂_σ₂ : r ^ e₂ ∣ σ₂ := dvd_normalize_iff.mpr (dvd_mul_of_dvd_left hre₂_a₂ c)
      obtain ⟨k, hk⟩ := (mul_dvd_mul_left r hre₂_σ₂).trans hrσ₂_β₂
      refine hr_nm₂ ⟨k, mul_left_cancel₀ (pow_ne_zero e₂ hr_irr.ne_zero) ?_⟩
      calc r ^ e₂ * m₂ = β₂ := hm₂.symm
        _ = (r * r ^ e₂) * k := hk
        _ = r ^ e₂ * (r * k) := by ring
    · refine Or.inr ⟨hr_τ, ?_⟩
      obtain ⟨u, m₁, hm₁, hr_nm₁⟩ := exists_eq_pow_mul_and_not_dvd hβ₁_ne hr_irr
      have hru_β₁ : r ^ u ∣ β₁ := ⟨m₁, hm₁⟩
      have hn_ru1_β₁ : ¬ (r ^ (u + 1) ∣ β₁) := by
        rintro ⟨k, hk⟩
        refine hr_nm₁ ⟨k, mul_left_cancel₀ (pow_ne_zero u hr_irr.ne_zero) ?_⟩
        calc r ^ u * m₁ = β₁ := hm₁.symm
          _ = r ^ (u + 1) * k := hk
          _ = r ^ u * (r * k) := by ring
      have hr_nt₂ : ¬ (r ∣ t₂) := helmer_not_dvd_right_of_irreducible_dvd ht₂_cop hr_irr hr_ω₂
      have hru_s₂ : r ^ u ∣ s₂ :=
        ((isCoprime_of_irreducible_not_dvd hr_irr hr_nt₂).pow_left).dvd_of_dvd_mul_right
          (hβ₂_eq ▸ hru_β₁.trans hβ₁₂)
      have hr_na₂ : ¬ (r ∣ a₂) := by
        intro hr_a₂
        have hr_mul : r ∣ α₁ * τ₂₁ := helmer_dvd_of_irreducible_dvd ha₂_min hr_irr hr_a₂
        rcases (prime_of_irreducible_of_isBezout_ma hr_irr).dvd_or_dvd hr_mul with h1 | h2
        · exact hr_nα₁ h1
        · exact hr_τ h2
      have hru_b₂ : r ^ u ∣ b₂ :=
        ((isCoprime_of_irreducible_not_dvd hr_irr hr_na₂).pow_left).dvd_of_dvd_mul_left
          (by rwa [← hs₂_eq])
      have hru_σ₂ : r ^ u ∣ σ₂ :=
        dvd_normalize_iff.mpr (dvd_mul_of_dvd_right (dvd_gcd hru_b₂ hru_β₁) a₂)
      exact ⟨u, hru_β₁, hn_ru1_β₁, hru_σ₂⟩

/-- Constructive existence of a nonsingular left-adequate decomposition $B = S T$ with respect to
$A$ for nonsingular $2 \times 2$ matrices equipped with Smith transformations over a commutative
principal ideal domain with normalized GCDs, together with spectral containment
$\Sigma(S) \subseteq \Sigma(\omega_2)$ in the second invariant factor of $(A, B)_l$. -/
theorem exists_isLeftAdequateDecomp_of_isSmithTransform {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [NormalizedGCDMonoid R]
    {A B : Matrix (Fin 2) (Fin 2) R} {P_A Q_A P_B Q_B : GL (Fin 2) R} {α₁ α₂ β₁ β₂ : R}
    (hA : IsSmithTransform A P_A Q_A α₁ α₂) (hB : IsSmithTransform B P_B Q_B β₁ β₂)
    (hAdet : A.det ≠ 0) (hBdet : B.det ≠ 0) :
    let τ : Matrix (Fin 2) (Fin 2) R := (P_B * P_A⁻¹ : GL (Fin 2) R)
    let ω₂ := GCDMonoid.gcd α₂ (GCDMonoid.gcd β₂ (GCDMonoid.lcm α₁ β₁ * τ 1 0))
    ∃ S T : Matrix (Fin 2) (Fin 2) R,
      S.det ≠ 0 ∧ T.det ≠ 0 ∧ matrixSpectrum S ⊆ elemSpectrum ω₂ ∧
      IsLeftAdequateDecomp B A S T := by
  intro τ ω₂
  obtain ⟨hβ₁_ne, hβ₂_ne⟩ := hB.ne_zero_of_det_ne_zero hBdet
  have hα₁₂ : α₁ ∣ α₂ := (isSmithTransform_iff.mp hA).2.1
  have hβ₁₂ : β₁ ∣ β₂ := (isSmithTransform_iff.mp hB).2.1
  obtain ⟨σ₁, σ₂, hσ₁_norm, hσ₂_norm, hσ₁₂, hσβ₁, hσβ₂, hσα₁, hσω₂, hgcd_τ, hval_α₁, hval_τ⟩ :=
    exists_adequate_invariant_factors (τ₂₁ := τ 1 0) hβ₁_ne hβ₂_ne hα₁₂ hβ₁₂
  have hσα₂ : elemSpectrum σ₂ ⊆ elemSpectrum α₂ :=
    hσω₂.trans (elemSpectrum_subset_of_dvd (GCDMonoid.gcd_dvd_left α₂ _))
  obtain ⟨S, hSB, hS_snf, hS_cond1⟩ :=
    (lemma3_exists_leftDivisor hA hB hAdet hBdet hσ₁_norm hσ₂_norm
      hσ₁₂ hσβ₁ hσβ₂ hσα₁ hσα₂).mpr hgcd_τ
  obtain ⟨T, hBST⟩ := (isLeftDivisor_def S B).mp hSB
  have hSdet : S.det ≠ 0 :=
    fun h0 => hBdet (by rw [hBST, Matrix.det_mul, h0, zero_mul])
  have hTdet : T.det ≠ 0 :=
    fun h0 => hBdet (by rw [hBST, Matrix.det_mul, h0, mul_zero])
  obtain ⟨P_S, Q_S, hS⟩ := exists_isSmithTransform_snfPair S
  rw [hS_snf] at hS
  have hS_spec : matrixSpectrum S ⊆ elemSpectrum ω₂ := by
    rw [hS.matrixSpectrum_eq]
    exact hσω₂
  have hass_prod : Associated ((σ₁ * σ₂) * T.det) (β₁ * β₂) := by
    have h1 : Associated ((σ₁ * σ₂) * T.det) B.det := by
      rw [hBST, Matrix.det_mul]
      exact hS.associated_det.mul_right T.det
    exact h1.trans hB.associated_det.symm
  have hno_α₁ : ∀ r : R, Irreducible r → r ∣ ω₂ → r ∣ α₁ → ¬ (r ∣ T.det) := by
    intro r hr_irr hr_ω₂ hr_α₁ hr_T
    obtain ⟨e₁, m₁, hm₁, hr_nm₁⟩ := exists_eq_pow_mul_and_not_dvd hβ₁_ne hr_irr
    obtain ⟨e₂, m₂, hm₂, hr_nm₂⟩ := exists_eq_pow_mul_and_not_dvd hβ₂_ne hr_irr
    obtain ⟨hre₁_σ₁, hre₂_σ₂⟩ := hval_α₁ r hr_irr hr_ω₂ hr_α₁ e₁ e₂ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    have hrpow_lhs : r ^ (e₁ + e₂ + 1) ∣ (σ₁ * σ₂) * T.det := by
      rw [pow_succ, pow_add]
      exact mul_dvd_mul (mul_dvd_mul hre₁_σ₁ hre₂_σ₂) hr_T
    obtain ⟨k, hk⟩ := hrpow_lhs.trans hass_prod.dvd
    have hr_mm : r ∣ m₁ * m₂ := by
      refine ⟨k, mul_left_cancel₀ (pow_ne_zero (e₁ + e₂) hr_irr.ne_zero) ?_⟩
      calc r ^ (e₁ + e₂) * (m₁ * m₂)
          = (r ^ e₁ * m₁) * (r ^ e₂ * m₂) := by rw [pow_add]; ring
        _ = β₁ * β₂ := by rw [← hm₁, ← hm₂]
        _ = r ^ (e₁ + e₂ + 1) * k := hk
        _ = r ^ (e₁ + e₂) * (r * k) := by rw [pow_succ]; ring
    rcases (prime_of_irreducible_of_isBezout_ma hr_irr).dvd_or_dvd hr_mm with h1 | h2
    · exact hr_nm₁ h1
    · exact hr_nm₂ h2
  have hdiv_τ : ∀ r : R, Irreducible r → r ∣ ω₂ → ¬ (r ∣ α₁) → r ∣ T.det →
      (r ∣ τ 1 0 ∧ ¬ (r * σ₂ ∣ β₂)) ∨
        (¬ (r ∣ τ 1 0) ∧ ∃ u : ℕ, r ^ u ∣ β₁ ∧ ¬ (r ^ (u + 1) ∣ β₁) ∧ r ^ u ∣ σ₂) :=
    fun r hr_irr hr_ω₂ hr_nα₁ _ => hval_τ r hr_irr hr_ω₂ hr_nα₁
  exact ⟨S, T, hSdet, hTdet, hS_spec,
    isLeftAdequateDecomp_of_invariant_conditions hA hB hS hAdet hBdet hBST
      hS_cond1 hno_α₁ hdiv_τ⟩

/-- Over a commutative principal ideal domain, every pair of nonsingular $2 \times 2$ matrices
$B, A$ admits a nonsingular left-adequate decomposition $B = S T$ of $B$ with respect to $A$. -/
theorem exists_isLeftAdequateDecomp_nonsingular_of_det_ne_zero {R : Type*} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] {B A : Matrix (Fin 2) (Fin 2) R}
    (hB : B.det ≠ 0) (hA : A.det ≠ 0) :
    ∃ S T : Matrix (Fin 2) (Fin 2) R,
      S.det ≠ 0 ∧ T.det ≠ 0 ∧ IsLeftAdequateDecomp B A S T := by
  let _ : NormalizationMonoid R := Classical.arbitrary _
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  obtain ⟨P_A, Q_A, α₁, α₂, hA_st⟩ := exists_isSmithTransform A
  obtain ⟨P_B, Q_B, β₁, β₂, hB_st⟩ := exists_isSmithTransform B
  obtain ⟨S, T, hSdet, hTdet, _, hdecomp⟩ :=
    exists_isLeftAdequateDecomp_of_isSmithTransform hA_st hB_st hA hB
  exact ⟨S, T, hSdet, hTdet, hdecomp⟩

/-- Over a commutative principal ideal domain, every nonsingular $2 \times 2$ matrix $B$ is left
adequate to every nonsingular $2 \times 2$ matrix $A$. -/
theorem isLeftAdequateTo_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {B A : Matrix (Fin 2) (Fin 2) R}
    (hB : B.det ≠ 0) (hA : A.det ≠ 0) :
    IsLeftAdequateTo B A := by
  obtain ⟨S, T, _, _, hdecomp⟩ := exists_isLeftAdequateDecomp_nonsingular_of_det_ne_zero hB hA
  exact isLeftAdequateTo_iff_exists_decomp.mpr ⟨S, T, hdecomp⟩

end LeftAdequacyExistence

/-! ### 4. Right adequacy and two-sided adequacy of nonsingular `2 × 2` matrices (`theorem1`) -/

section TheoremOne

/-- Over a commutative principal ideal domain, every pair of nonsingular $2 \times 2$ matrices
$B, A$ admits a nonsingular right-adequate decomposition $B = T S$ of $B$ with respect to $A$. -/
theorem exists_isRightAdequateDecomp_nonsingular_of_det_ne_zero {R : Type*} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] {B A : Matrix (Fin 2) (Fin 2) R}
    (hB : B.det ≠ 0) (hA : A.det ≠ 0) :
    ∃ S T : Matrix (Fin 2) (Fin 2) R,
      S.det ≠ 0 ∧ T.det ≠ 0 ∧ IsRightAdequateDecomp B A S T := by
  obtain ⟨S, T, hSdet, hTdet, hdecomp⟩ :=
    exists_isLeftAdequateDecomp_nonsingular_of_det_ne_zero
      (B := Bᵀ) (A := Aᵀ) (by rwa [Matrix.det_transpose]) (by rwa [Matrix.det_transpose])
  refine ⟨Sᵀ, Tᵀ, by rwa [Matrix.det_transpose], by rwa [Matrix.det_transpose], ?_⟩
  rw [matrix_isRightAdequateDecomp_iff_transpose, Matrix.transpose_transpose,
    Matrix.transpose_transpose]
  exact hdecomp

/-- Over a commutative principal ideal domain, every nonsingular $2 \times 2$ matrix $B$ is right
adequate to every nonsingular $2 \times 2$ matrix $A$. -/
theorem isRightAdequateTo_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {B A : Matrix (Fin 2) (Fin 2) R}
    (hB : B.det ≠ 0) (hA : A.det ≠ 0) :
    IsRightAdequateTo B A := by
  rw [matrix_isRightAdequateTo_iff_transpose]
  exact isLeftAdequateTo_of_det_ne_zero
    (by rwa [Matrix.det_transpose]) (by rwa [Matrix.det_transpose])

/-- Over a commutative principal ideal domain, the set of nonsingular $2 \times 2$ matrices is a
left adequate set. -/
theorem isLeftAdequateSet_nonsingular_matrix (R : Type*) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    IsLeftAdequateSet {A : Matrix (Fin 2) (Fin 2) R | A.det ≠ 0} := by
  rw [isLeftAdequateSet_def]
  exact fun _ hB _ _ hA => isLeftAdequateTo_of_det_ne_zero hB hA

/-- Over a commutative principal ideal domain, the set of nonsingular $2 \times 2$ matrices is a
right adequate set. -/
theorem isRightAdequateSet_nonsingular_matrix (R : Type*) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    IsRightAdequateSet {A : Matrix (Fin 2) (Fin 2) R | A.det ≠ 0} :=
  isRightAdequateSet_of_transpose_mem_of_isLeftAdequateSet
    (fun M hM => by rw [Set.mem_ofPred_eq] at hM ⊢; rwa [Matrix.det_transpose])
    (isLeftAdequateSet_nonsingular_matrix R)

/-- Over a commutative principal ideal domain, the set of nonsingular $2 \times 2$ matrices is an
adequate set. -/
theorem theorem1 (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    IsAdequateSet {A : Matrix (Fin 2) (Fin 2) R | A.det ≠ 0} :=
  isAdequateSet_of_transpose_mem_of_isLeftAdequateSet
    (fun M hM => by rw [Set.mem_ofPred_eq] at hM ⊢; rwa [Matrix.det_transpose])
    (isLeftAdequateSet_nonsingular_matrix R)

end TheoremOne

end Papers.arxiv_2209_01408
