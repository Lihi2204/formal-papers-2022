module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Yiasemides, "The Variance of the
   Sum of Two Squares over Intervals in $\mathbb{F}_q [T]$: I", arXiv:2204.04459 (v1),
   https://arxiv.org/abs/2204.04459. Original paper copyright (c) 2022 Michael Yiasemides,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2204_04459.HankelEnumeration
public import Papers.arxiv_2204_04459.QuadraticMultiset

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Characteristic-2 Sum-of-Two-Squares Distribution, Exact Variance, and Counterexamples

Exact characteristic-`2` analysis and explicit `ZMod 2` counterexamples for Yiasemides
(`arXiv:2204.04459v1`), proved under standard Lean axioms:

1. **Characteristic-`2` polynomial squares and Frobenius bijection**: over any finite field `F`
   with `ringChar F = 2`, `(P ^ 2).coeff (2 * k) = P.coeff k ^ 2`, `(P ^ 2).coeff (2 * k + 1) = 0`,
   and `x ↦ x ^ 2` is bijective on `F`.
2. **Exact distribution, interval sums, second moment, and variance in characteristic `2`**:
   - `sumTwoSqFixed_char_two_of_odd_coeff_eq_zero` and
     `sumTwoSqFixed_char_two_of_odd_coeff_ne_zero`: for `m < n` and `B ∈ ℳ_{2n}`, `S_{γ; m}(B)`
     equals `q ^ m` when all odd-degree coefficients of `B` vanish, and `0` otherwise.
   - `sum_polyInterval_sumTwoSqFixed_char_two_of_odd_coeff_eq_zero` and
     `sum_polyInterval_sumTwoSqFixed_char_two_of_odd_coeff_ne_zero`: for `m < n`, `h ≤ 2 * n`,
     and `A ∈ ℳ_{2n}`, the short-interval sum `∑_{B ∈ I(A; h)} S_{γ; m}(B)` equals
     `q ^ (m + (h + 1) / 2)` when all odd-degree coefficients of `A` of index `≥ h` vanish, and
     `0` otherwise.
   - `secondMoment_char_two` and `intervalVariance_char_two`: exact closed forms for the second
     moment `q ^ (n + 2 * m + h + (h + 1) / 2)` and variance
     `q ^ (2 * m + h) / q ^ (2 * n) * (q ^ (n + (h + 1) / 2) - q ^ h)`, which is strictly positive
     for every `h < 2 * n` (`intervalVariance_pos_char_two_of_lt`).
3. **Compiling characteristic-`2` counterexamples**:
   - `lowerSkewTriangularHankel_multisets_char_two_counterexample`: over `ZMod 2`, the `2 × 2`
     lower skew-triangular Hankel matrix `M = seqHankel 2 2 ![0, 1, 0]` has
     `strictHankelPi M = 2`, `quadMultiset M ≠ fieldProdMultiset (ZMod 2)`, and
     `monicQuadMultiset M ≠ fieldUnivMultiset (ZMod 2)`.
   - `alpha_contribution_char_two_counterexample`: over `ZMod 2`, there is a nontrivial character
     `ψ : AddChar (ZMod 2) ℂ` for which the monic quadratic character sum of
     `seqHankel 2 2 ![0, 1, 0]` equals `2 ≠ 0` despite `strictHankelPi = 2`.
   - `intervalVariance_char_two_counterexample`: over `ZMod 2` with `γ = 1`, `n = 1`, `m = 0`,
     `h = 1`, `intervalVariance 1 1 0 1 = 1 ≠ 0`, witnessing that the odd-characteristic hypothesis
     is necessary for the variance evaluation.

## Main declarations

* `Papers.arxiv_2204_04459.sq_coeff_char_two`,
  `Papers.arxiv_2204_04459.sq_coeff_odd_char_two`.
* `Papers.arxiv_2204_04459.sumTwoSqFixed_char_two_of_odd_coeff_eq_zero`,
  `Papers.arxiv_2204_04459.sumTwoSqFixed_char_two_of_odd_coeff_ne_zero`,
  `Papers.arxiv_2204_04459.sum_polyInterval_sumTwoSqFixed_char_two_of_odd_coeff_eq_zero`,
  `Papers.arxiv_2204_04459.sum_polyInterval_sumTwoSqFixed_char_two_of_odd_coeff_ne_zero`,
  `Papers.arxiv_2204_04459.secondMoment_char_two`,
  `Papers.arxiv_2204_04459.intervalVariance_char_two`,
  `Papers.arxiv_2204_04459.intervalVariance_pos_char_two_of_lt`.
* `Papers.arxiv_2204_04459.lowerSkewTriangularHankel_multisets_char_two_counterexample`,
  `Papers.arxiv_2204_04459.alpha_contribution_char_two_counterexample`,
  `Papers.arxiv_2204_04459.intervalVariance_char_two_counterexample`.

## Source correspondence

* `Sums_of_Squares_p1_v1.tex`:
  * Section 1 (`Theorem 1`), Section 3.3 (`Lemma 2`–`Lemma 4`), and Section 4
    (`Lemma 1`): odd-characteristic necessity witnesses
    `lowerSkewTriangularHankel_multisets_char_two_counterexample`,
    `alpha_contribution_char_two_counterexample`, `intervalVariance_char_two_counterexample`,
    together with the complete characteristic-`2` variance formula `intervalVariance_char_two`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_04459

/-! ### 1. Characteristic-2 Polynomial Squares and Frobenius Bijection -/

section CharTwoAlgebra

private theorem two_eq_zero_of_ringChar_eq_two {R : Type*} [Ring R] (hchar : ringChar R = 2) :
    (2 : R) = 0 := by
  have hcp : CharP R 2 := ringChar.of_eq hchar
  exact CharP.cast_eq_zero R 2

private theorem add_sq_char_two {R : Type*} [CommRing R] (hchar : ringChar R = 2) (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : R) = 0 := two_eq_zero_of_ringChar_eq_two hchar
  rw [add_sq, mul_assoc, h2, zero_mul, add_zero]

private theorem frob_injective_char_two {F : Type*} [Field F] (hchar : ringChar F = 2) :
    Function.Injective (fun x : F ↦ x ^ 2) := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hchar
  intro x y hxy
  dsimp only at hxy
  have hsub : (x - y) ^ 2 = 0 := by
    calc (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by ring
      _ = y ^ 2 - 0 * x * y + y ^ 2 := by rw [hxy, h2]
      _ = 2 * y ^ 2 := by ring
      _ = 0 := by rw [h2, zero_mul]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)

private noncomputable def frobEquivCharTwo {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) : F ≃ F :=
  Equiv.ofBijective (fun x : F ↦ x ^ 2)
    (Finite.injective_iff_bijective.mp (frob_injective_char_two hchar))

private theorem frobEquivCharTwo_symm_sq {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) (y : F) :
    (frobEquivCharTwo hchar).symm y ^ 2 = y :=
  (frobEquivCharTwo hchar).apply_symm_apply y

/-- In characteristic `2`, the coefficients of `P ^ 2` satisfy `(P ^ 2).coeff (2 * k) =
P.coeff k ^ 2` at even indices and `(P ^ 2).coeff (2 * k + 1) = 0` at odd indices. -/
theorem sq_coeff_char_two {F : Type*} [CommRing F] (hchar : ringChar F = 2)
    (P : F[X]) (k : ℕ) :
    (P ^ 2).coeff (2 * k) = P.coeff k ^ 2 ∧ (P ^ 2).coeff (2 * k + 1) = 0 := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hchar
  have h2P : (2 : F[X]) = 0 := by
    rw [← map_ofNat (Polynomial.C (R := F)) 2, h2, map_zero]
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    have hsq : (P + Q) ^ 2 = P ^ 2 + Q ^ 2 := by
      rw [add_sq, mul_assoc, h2P, zero_mul, add_zero]
    rw [hsq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      ihP.1, ihQ.1, ihP.2, ihQ.2, add_zero, add_sq_char_two hchar]
    exact ⟨rfl, rfl⟩
  | monomial d a =>
    have hmsq : (Polynomial.monomial d a) ^ 2 = Polynomial.monomial (2 * d) (a ^ 2) := by
      rw [sq, Polynomial.monomial_mul_monomial, ← two_mul, ← sq]
    rw [hmsq, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    constructor
    · split_ifs with h1 h2' h2'
      · rfl
      · omega
      · omega
      · simp
    · exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- In characteristic `2`, every odd-indexed coefficient of `P ^ 2` vanishes. -/
theorem sq_coeff_odd_char_two {F : Type*} [CommRing F] (hchar : ringChar F = 2)
    (P : F[X]) {r : ℕ} (hr : Odd r) :
    (P ^ 2).coeff r = 0 := by
  obtain ⟨k, rfl⟩ := hr
  exact (sq_coeff_char_two hchar P k).2

/-- Counting monic polynomials of degree `d` with prescribed coefficients outside `freeIdx`. -/
private theorem card_filter_monicsDeg_coeff_eq {F : Type*} [Field F] [Fintype F]
    (d : ℕ) (freeIdx : Finset (Fin d)) (fix : Fin d → F)
    [DecidablePred fun (P : F[X]) ↦ ∀ i : Fin d, i ∉ freeIdx → P.coeff i.1 = fix i] :
    ((monicsDeg (F := F) d).filter
      fun (P : F[X]) ↦ ∀ i : Fin d, i ∉ freeIdx → P.coeff i.1 = fix i).card =
      Fintype.card F ^ freeIdx.card := by
  classical
  let toVec : (freeIdx → F) → (Fin d → F) := fun u i ↦
    if hi : i ∈ freeIdx then u ⟨i, hi⟩ else fix i
  let toP : (freeIdx → F) → F[X] := fun u ↦ ((monicsDegEquivVec (F := F) d).symm (toVec u)).1
  have hcoeff : ∀ (u : freeIdx → F) (i : Fin d), (toP u).coeff i.1 = toVec u i := fun u i ↦
    coeff_monicsDegEquivVec_symm_lt (F := F) d (toVec u) i
  have huniv : (Finset.univ : Finset (freeIdx → F)).card = Fintype.card F ^ freeIdx.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
  rw [← huniv]
  symm
  refine Finset.card_bij (fun u _ ↦ toP u) ?_ ?_ ?_
  · intro u _
    refine Finset.mem_filter.mpr ⟨((monicsDegEquivVec (F := F) d).symm (toVec u)).2, fun i hi ↦ ?_⟩
    rw [hcoeff u i]
    dsimp only [toVec]
    exact dite_eq_right hi
  · intro u₁ _ u₂ _ hu
    ext ⟨i, hi⟩
    have h1 := hcoeff u₁ i
    have h2 := hcoeff u₂ i
    dsimp only [toVec] at h1 h2
    rw [dite_eq_left hi] at h1 h2
    rw [← h1, ← h2, hu]
  · intro P hP
    obtain ⟨hPmonic, hPfix⟩ := Finset.mem_filter.mp hP
    refine ⟨fun j ↦ P.coeff j.1.1, Finset.mem_univ _, ?_⟩
    change ((monicsDegEquivVec (F := F) d).symm (toVec fun j ↦ P.coeff j.1.1)).1 = P
    have heq : (monicsDegEquivVec (F := F) d).symm
        (toVec fun j ↦ P.coeff j.1.1) = ⟨P, hPmonic⟩ := by
      rw [Equiv.symm_apply_eq]
      ext i
      rw [monicsDegEquivVec_apply]
      dsimp only [toVec]
      split_ifs with hi
      · rfl
      · exact (hPfix i hi).symm
    exact congrArg Subtype.val heq

end CharTwoAlgebra

/-! ### 2. Exact Characteristic-2 Sum-of-Two-Squares Distribution and Variance -/

section CharTwoVariance

/-- Over a finite field `F` of characteristic `2`, if every odd-degree coefficient of
`B ∈ ℳ_{2n}` (`m < n`) vanishes, then `S_{γ; m}(B) = q ^ m`. -/
theorem sumTwoSqFixed_char_two_of_odd_coeff_eq_zero {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) {γ : F} {n m : ℕ} (hmn : m < n)
    {B : F[X]} (hB : B ∈ monicsDeg (F := F) (2 * n))
    (hodd : ∀ k : ℕ, Odd k → B.coeff k = 0) :
    sumTwoSqFixed γ n m B = Fintype.card F ^ m := by
  classical
  rw [sumTwoSqFixed_def]
  let φ := frobEquivCharTwo hchar
  let mkE : F[X] → {E : F[X] // E ∈ monicsDeg (F := F) n} := fun G ↦
    (monicsDegEquivVec (F := F) n).symm fun i ↦
      φ.symm (B.coeff (2 * i.1) - γ * G.coeff i.1 ^ 2)
  have hmkE_eq : ∀ {G : F[X]}, G ∈ monicsDeg (F := F) m →
      B = (mkE G).1 ^ 2 + Polynomial.C γ * G ^ 2 := by
    intro G hG
    obtain ⟨hBm, hBd⟩ := mem_monicsDeg.mp hB
    obtain ⟨_, hGd⟩ := mem_monicsDeg.mp hG
    obtain ⟨_, hEd⟩ := mem_monicsDeg.mp (mkE G).2
    ext r
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | hr
    · rw [← two_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        (sq_coeff_char_two hchar _ k).1, (sq_coeff_char_two hchar G k).1]
      rcases lt_trichotomy k n with hlt | hkn | hgt
      · have hcoeff : (mkE G).1.coeff k = φ.symm (B.coeff (2 * k) - γ * G.coeff k ^ 2) :=
          coeff_monicsDegEquivVec_symm_lt n _ ⟨k, hlt⟩
        rw [hcoeff, frobEquivCharTwo_symm_sq hchar, sub_add_cancel]
      · subst hkn
        have hEn : (mkE G).1.coeff k = 1 := coeff_monicsDegEquivVec_symm_self k _
        have hGn : G.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hBn : B.coeff (2 * k) = 1 := by
          rw [← hBd, ← Polynomial.leadingCoeff, hBm.leadingCoeff]
        rw [hEn, hGn, hBn]
        ring
      · have hE0 : (mkE G).1.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hG0 : G.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hB0 : B.coeff (2 * k) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hE0, hG0, hB0]
        ring
    · rw [hodd r hr, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        sq_coeff_odd_char_two hchar _ hr, sq_coeff_odd_char_two hchar G hr, mul_zero, add_zero]
  have huniq : ∀ {E G : F[X]}, G ∈ monicsDeg (F := F) m →
      B = E ^ 2 + Polynomial.C γ * G ^ 2 → E = (mkE G).1 := by
    intro E G hG hEG
    have hsq : E ^ 2 = (mkE G).1 ^ 2 :=
      add_right_cancel (hEG.symm.trans (hmkE_eq hG))
    ext k
    apply frob_injective_char_two hchar
    change E.coeff k ^ 2 = (mkE G).1.coeff k ^ 2
    rw [← (sq_coeff_char_two hchar E k).1, ← (sq_coeff_char_two hchar (mkE G).1 k).1, hsq]
  rw [← card_monicsDeg (F := F) m]
  symm
  refine Finset.card_bij (fun G _ ↦ ((mkE G).1, G)) ?_ ?_ ?_
  · intro G hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(mkE G).2, hG⟩, hmkE_eq hG⟩
  · intro G₁ _ G₂ _ h
    exact (Prod.mk.inj h).2
  · intro p hp
    obtain ⟨hmem, hpeq⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hG⟩ := Finset.mem_product.mp hmem
    exact ⟨p.2, hG, Prod.ext (huniq hG hpeq).symm rfl⟩

/-- Over a finite field `F` of characteristic `2`, if `B` has at least one nonzero odd-degree
coefficient, then `S_{γ; m}(B) = 0`. -/
theorem sumTwoSqFixed_char_two_of_odd_coeff_ne_zero {F : Type*} [Field F]
    [Fintype F] (hchar : ringChar F = 2) {γ : F} {n m : ℕ} {B : F[X]}
    (hodd : ∃ k : ℕ, Odd k ∧ B.coeff k ≠ 0) :
    sumTwoSqFixed γ n m B = 0 := by
  classical
  rw [sumTwoSqFixed_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  obtain ⟨k, hk, hne⟩ := hodd
  apply hne
  rw [hp, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    sq_coeff_odd_char_two hchar p.1 hk, sq_coeff_odd_char_two hchar p.2 hk,
    mul_zero, add_zero]

/-- Over a finite field `F` of characteristic `2`, if every odd-degree coefficient of
`A ∈ ℳ_{2n}` of index `≥ h` vanishes (`m < n`, `h ≤ 2 * n`), then
`∑_{B ∈ I(A; h)} S_{γ; m}(B) = q ^ (m + (h + 1) / 2)`. -/
theorem sum_polyInterval_sumTwoSqFixed_char_two_of_odd_coeff_eq_zero {F : Type*} [Field F]
    [Fintype F] (hchar : ringChar F = 2) {γ : F} {n m h : ℕ} (hmn : m < n) (hh : h ≤ 2 * n)
    {A : F[X]} (hA : A ∈ monicsDeg (F := F) (2 * n))
    (hAodd : ∀ k : ℕ, h ≤ k → Odd k → A.coeff k = 0) :
    ∑ B ∈ polyInterval A h, sumTwoSqFixed γ n m B =
      Fintype.card F ^ (m + (h + 1) / 2) := by
  classical
  have hterm : ∀ B ∈ polyInterval A h, sumTwoSqFixed γ n m B =
      if ∀ k : ℕ, Odd k → B.coeff k = 0 then Fintype.card F ^ m else 0 := by
    intro B hB
    split_ifs with hBodd
    · exact sumTwoSqFixed_char_two_of_odd_coeff_eq_zero hchar hmn
        ((mem_polyInterval_of_mem_monicsDeg_iff hA hh).mp hB).1 hBodd
    · push Not at hBodd
      exact sumTwoSqFixed_char_two_of_odd_coeff_ne_zero hchar hBodd
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  set T := (polyInterval A h).filter (fun B ↦ ∀ k : ℕ, Odd k → B.coeff k = 0)
  set freeIdx : Finset (Fin (2 * n)) :=
    Finset.univ.filter fun i : Fin (2 * n) ↦ i.1 < h ∧ i.1 % 2 = 0
  set fix : Fin (2 * n) → F := fun i ↦ if i.1 < h then 0 else A.coeff i.1
  have hTeq : T = (monicsDeg (F := F) (2 * n)).filter
      fun B ↦ ∀ i : Fin (2 * n), i ∉ freeIdx → B.coeff i.1 = fix i := by
    ext B
    simp only [T, freeIdx, fix, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hBint, hBodd⟩
      refine ⟨((mem_polyInterval_of_mem_monicsDeg_iff hA hh).mp hBint).1, fun i hi ↦ ?_⟩
      split_ifs with hih
      · exact hBodd i.1 ⟨i.1 / 2, by omega⟩
      · exact mem_polyInterval_iff_coeff_eq.mp hBint i.1 (by omega)
    · rintro ⟨hBmonic, hBfix⟩
      have hBint : B ∈ polyInterval A h := by
        rw [mem_polyInterval_of_mem_monicsDeg_iff hA hh]
        refine ⟨hBmonic, fun i hi ↦ ?_⟩
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
        have hfix := hBfix ⟨i, hi2⟩ (by dsimp; omega)
        simpa [show ¬ i < h by omega] using hfix
      refine ⟨hBint, fun k hk ↦ ?_⟩
      rcases lt_or_ge k h with hkh | hkh
      · obtain ⟨r, rfl⟩ := hk
        have hfix := hBfix ⟨2 * r + 1, by omega⟩ (by dsimp; omega)
        simpa [hkh] using hfix
      · rw [mem_polyInterval_iff_coeff_eq.mp hBint k hkh, hAodd k hkh hk]
  have hfree_card : freeIdx.card = (h + 1) / 2 := by
    rw [← Finset.card_range ((h + 1) / 2)]
    symm
    refine Finset.card_bij (fun j hj ↦ ⟨2 * j, by
        have := Finset.mem_range.mp hj; omega⟩) ?_ ?_ ?_
    · intro j hj
      have := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro j₁ _ j₂ _ heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · intro i hi
      obtain ⟨_, hi1, hi2⟩ := Finset.mem_filter.mp hi
      exact ⟨i.1 / 2, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
  rw [hTeq, card_filter_monicsDeg_coeff_eq, hfree_card, ← pow_add, add_comm]

/-- Over a finite field `F` of characteristic `2`, if `A` has a nonzero odd-degree coefficient of
index `≥ h`, then `∑_{B ∈ I(A; h)} S_{γ; m}(B) = 0`. -/
theorem sum_polyInterval_sumTwoSqFixed_char_two_of_odd_coeff_ne_zero {F : Type*}
    [Field F] [Fintype F] (hchar : ringChar F = 2) {γ : F} {n m h : ℕ} {A : F[X]}
    (hAodd : ∃ k : ℕ, h ≤ k ∧ Odd k ∧ A.coeff k ≠ 0) :
    ∑ B ∈ polyInterval A h, sumTwoSqFixed γ n m B = 0 := by
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  obtain ⟨k, hkh, hkodd, hne⟩ := hAodd
  refine sumTwoSqFixed_char_two_of_odd_coeff_ne_zero hchar ⟨k, hkodd, ?_⟩
  rwa [mem_polyInterval_iff_coeff_eq.mp hB k hkh]

/-- Over a finite field `F` of characteristic `2`, the exact unnormalized second moment of
short-interval sums of `S_{γ; m}` over `ℳ_{2n}` (`m < n`, `h ≤ 2 * n`) equals
`q ^ (n + 2 * m + h + (h + 1) / 2)`. -/
theorem secondMoment_char_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) {γ : F} {n m h : ℕ} (hmn : m < n) (hh : h ≤ 2 * n) :
    ∑ A ∈ monicsDeg (F := F) (2 * n),
        (∑ B ∈ polyInterval A h, sumTwoSqFixed γ n m B) ^ 2 =
      Fintype.card F ^ (n + 2 * m + h + (h + 1) / 2) := by
  classical
  have hterm : ∀ A ∈ monicsDeg (F := F) (2 * n),
      (∑ B ∈ polyInterval A h, sumTwoSqFixed γ n m B) ^ 2 =
        if ∀ k : ℕ, h ≤ k → Odd k → A.coeff k = 0 then
          (Fintype.card F ^ (m + (h + 1) / 2)) ^ 2
        else 0 := by
    intro A hA
    split_ifs with hAodd
    · rw [sum_polyInterval_sumTwoSqFixed_char_two_of_odd_coeff_eq_zero hchar hmn hh hA hAodd]
    · push Not at hAodd
      rw [sum_polyInterval_sumTwoSqFixed_char_two_of_odd_coeff_ne_zero hchar hAodd,
        zero_pow (by norm_num)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  set S := (monicsDeg (F := F) (2 * n)).filter (fun A ↦ ∀ k : ℕ, h ≤ k → Odd k → A.coeff k = 0)
  set freeIdx : Finset (Fin (2 * n)) :=
    Finset.univ.filter fun i : Fin (2 * n) ↦ i.1 < h ∨ i.1 % 2 = 0
  set forcedIdx : Finset (Fin (2 * n)) :=
    Finset.univ.filter fun i : Fin (2 * n) ↦ h ≤ i.1 ∧ i.1 % 2 = 1
  have hforced_card : forcedIdx.card = n - h / 2 := by
    rw [← Nat.card_Ico (h / 2) n]
    symm
    refine Finset.card_bij (fun j hj ↦ ⟨2 * j + 1, by
        have := (Finset.mem_Ico.mp hj).2; omega⟩) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro j₁ _ j₂ _ heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · intro i hi
      obtain ⟨_, hi1, hi2⟩ := Finset.mem_filter.mp hi
      exact ⟨i.1 / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hfree_card : freeIdx.card = n + h / 2 := by
    have hunion : freeIdx ∪ forcedIdx = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        freeIdx, forcedIdx]
      omega
    have hdisj : Disjoint freeIdx forcedIdx := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨_, h1'⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, h2'⟩ := Finset.mem_filter.mp h2
      omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hforced_card] at hsum
    omega
  have hSeq : S = (monicsDeg (F := F) (2 * n)).filter
      fun A ↦ ∀ i : Fin (2 * n), i ∉ freeIdx → A.coeff i.1 = 0 := by
    ext A
    simp only [S, freeIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hAmonic, hAodd⟩
      exact ⟨hAmonic, fun i hi ↦ hAodd i.1 (by omega) ⟨i.1 / 2, by omega⟩⟩
    · rintro ⟨hAmonic, hAfix⟩
      refine ⟨hAmonic, fun k hk hodd ↦ ?_⟩
      rcases lt_or_ge k (2 * n) with hklt | hkge
      · obtain ⟨r, rfl⟩ := hodd
        exact hAfix ⟨2 * r + 1, hklt⟩ (by dsimp; omega)
      · obtain ⟨_, hd⟩ := mem_monicsDeg.mp hAmonic
        obtain ⟨r, rfl⟩ := hodd
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hSeq, card_filter_monicsDeg_coeff_eq, hfree_card, ← pow_mul, ← pow_add]
  congr 1
  omega

/-- Exact short-interval variance formula over any finite field `F` of characteristic `2`
(`m < n`, `h ≤ 2 * n`):
`Var_{2n, h}(S_{γ; m}) = q ^ (2 * m + h) / q ^ (2 * n) * (q ^ (n + (h + 1) / 2) - q ^ h)`. -/
theorem intervalVariance_char_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) {γ : F} {n m h : ℕ} (hmn : m < n) (hh : h ≤ 2 * n) :
    intervalVariance γ n m h =
      (Fintype.card F : ℝ) ^ (2 * m + h) / (Fintype.card F : ℝ) ^ (2 * n) *
        ((Fintype.card F : ℝ) ^ (n + (h + 1) / 2) - (Fintype.card F : ℝ) ^ h) := by
  rw [intervalVariance_eq_sub_div hmn hh]
  have hmom : (∑ A ∈ monicsDeg (F := F) (2 * n),
      (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2) =
      (Fintype.card F : ℝ) ^ (n + 2 * m + h + (h + 1) / 2) := by
    exact_mod_cast secondMoment_char_two (γ := γ) hchar hmn hh
  rw [hmom]
  set q : ℝ := (Fintype.card F : ℝ)
  have h1 : q ^ (n + 2 * m + h + (h + 1) / 2) =
      q ^ (2 * m + h) * q ^ (n + (h + 1) / 2) := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : q ^ (2 * (m + h)) = q ^ (2 * m + h) * q ^ h := by
    rw [← pow_add]
    congr 1
    omega
  rw [h1, h2, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Over any finite field `F` of characteristic `2`, the short-interval variance
`intervalVariance γ n m h` is strictly positive whenever `m < n` and `h < 2 * n`. -/
theorem intervalVariance_pos_char_two_of_lt {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) {γ : F} {n m h : ℕ} (hmn : m < n) (hh : h < 2 * n) :
    0 < intervalVariance γ n m h := by
  rw [intervalVariance_char_two hchar hmn hh.le]
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := lt_trans zero_lt_one hq1
  have hexp : h < n + (h + 1) / 2 := by omega
  have hdiff : 0 < (Fintype.card F : ℝ) ^ (n + (h + 1) / 2) - (Fintype.card F : ℝ) ^ h :=
    sub_pos.mpr (pow_lt_pow_right₀ hq1 hexp)
  exact mul_pos (div_pos (pow_pos hq0 _) (pow_pos hq0 _)) hdiff

end CharTwoVariance

/-! ### 3. Explicit Characteristic-2 Counterexamples over `ZMod 2` -/

section CharTwoCounterexamples

private theorem seqHankel_two_zmod_two_eq :
    seqHankel 2 2 (![0, 1, 0] : Fin 3 → ZMod 2) =
      Matrix.hankelOfSeq 2 2 (fun k ↦ if k = 1 then (1 : ZMod 2) else 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [seqHankel_apply_of_lt, Matrix.hankelOfSeq_apply]

/-- Over `ZMod 2`, the `2 × 2` sequence Hankel matrix `M = seqHankel 2 2 ![0, 1, 0]` is non-strict
lower skew-triangular with `strictHankelPi M = 2`, yet `quadMultiset M ≠ fieldProdMultiset (ZMod 2)`
and `monicQuadMultiset M ≠ fieldUnivMultiset (ZMod 2)`. -/
theorem lowerSkewTriangularHankel_multisets_char_two_counterexample :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := seqHankel 2 2 (![0, 1, 0] : Fin 3 → ZMod 2)
    IsLowerSkewTriangularHankel M ∧
      strictHankelPi M = 2 ∧
      quadMultiset M ≠ fieldProdMultiset (ZMod 2) ∧
      monicQuadMultiset M ≠ fieldUnivMultiset (ZMod 2) := by
  intro M
  obtain ⟨hskew, hquad, hmonic⟩ := quadMultiset_counterexample_char_two
  have hM : M = Matrix.hankelOfSeq 2 2 (fun k ↦ if k = 1 then (1 : ZMod 2) else 0) :=
    seqHankel_two_zmod_two_eq
  rw [← hM] at hskew hquad hmonic
  have hpi : strictHankelPi M = 2 := by
    have hdiag : finBlockDiag2 (zero_add 2)
        (0 : Matrix (Fin 0) (Fin 0) (ZMod 2)) M = M := by
      ext i j
      simp [finBlockDiag2_apply]
    have h := strictHankelPi_finBlockDiag2_zero_of_isLowerSkewTriangularHankel
      (zero_add 2) hskew
    rwa [hdiag] at h
  exact ⟨hskew, hpi, hquad, hmonic⟩

/-- Over `ZMod 2`, for `α = ![0, 1, 0]`, there exists a nontrivial additive character
`ψ : AddChar (ZMod 2) ℂ` for which `strictHankelPi (seqHankel 2 2 α) = 2` while the monic
quadratic character sum `∑ e, ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel 2 2 α *ᵥ Fin.snoc e 1))` equals
`2` and is therefore nonzero. -/
theorem alpha_contribution_char_two_counterexample :
    let α : Fin 3 → ZMod 2 := ![0, 1, 0]
    ∃ ψ : AddChar (ZMod 2) ℂ,
      ψ ≠ 1 ∧
        strictHankelPi (seqHankel 2 2 α) = 2 ∧
        (∑ e : Fin 1 → ZMod 2,
          ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel 2 2 α *ᵥ Fin.snoc e 1))) = 2 ∧
        (∑ e : Fin 1 → ZMod 2,
          ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel 2 2 α *ᵥ Fin.snoc e 1))) ≠ 0 := by
  intro α
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_addChar (ZMod 2)
  have hpi : strictHankelPi (seqHankel 2 2 α) = 2 :=
    lowerSkewTriangularHankel_multisets_char_two_counterexample.2.1
  have hval : ∀ e : Fin 1 → ZMod 2,
      Fin.snoc e 1 ⬝ᵥ (seqHankel 2 2 α *ᵥ Fin.snoc e 1) = 0 := by
    intro e
    rw [seqHankel_two_zmod_two_eq]
    let v : Fin 2 → ZMod 2 := Fin.snoc e 1
    change v ⬝ᵥ (Matrix.hankelOfSeq 2 2 (fun k ↦ if k = 1 then (1 : ZMod 2) else 0) *ᵥ v) = 0
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Fin.val_zero,
      Fin.val_one, Matrix.hankelOfSeq_apply]
    change v 0 * (0 * v 0 + 1 * v 1) + v 1 * (1 * v 0 + 0 * v 1) = 0
    rw [show v 0 * (0 * v 0 + 1 * v 1) + v 1 * (1 * v 0 + 0 * v 1) =
        (2 : ZMod 2) * (v 0 * v 1) by ring,
      show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have hsum : (∑ e : Fin 1 → ZMod 2,
      ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel 2 2 α *ᵥ Fin.snoc e 1))) = 2 := by
    simp [hval, ZMod.card]
  exact ⟨ψ, hψ, hpi, hsum, by rw [hsum]; norm_num⟩

/-- Over `ZMod 2` with `γ = 1`, `n = 1`, `m = 0`, and `h = 1` (`m < n` and `n ≤ h ≤ 2 * n`),
`intervalVariance (1 : ZMod 2) 1 0 1 = 1 ≠ 0`, witnessing that the odd-characteristic hypothesis
is required for the variance to vanish in the regime `n ≤ h ≤ 2 * n`. -/
theorem intervalVariance_char_two_counterexample :
    intervalVariance (1 : ZMod 2) 1 0 1 = 1 ∧ intervalVariance (1 : ZMod 2) 1 0 1 ≠ 0 := by
  have hchar : ringChar (ZMod 2) = 2 := ringChar.eq_iff.mpr (ZMod.charP 2)
  have hvar := intervalVariance_char_two (F := ZMod 2) hchar (γ := (1 : ZMod 2))
    (n := 1) (m := 0) (h := 1) (by omega) (by omega)
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast ZMod.card 2
  rw [hcard] at hvar
  have hval : intervalVariance (1 : ZMod 2) 1 0 1 = 1 := by
    rw [hvar]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end CharTwoCounterexamples

end Papers.arxiv_2204_04459
