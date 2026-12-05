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

public import Papers.arxiv_2204_04459.HankelPairCount
public import Papers.arxiv_2204_04459.QuadraticMultiset

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fourier–Hankel Second Moment, Character-Sum Evaluation, and Pair-Count Reduction

Formalization under standard Lean axioms of the Fourier–Hankel second-moment identity, the Hankel
quadratic character-sum evaluation (Section 4, Lemma 1), and the reduction of the short-interval
second moment of `sumTwoSqFixed` to the simultaneous strict `(ρ, π)`-pair count `hankelPairCount`
from Section 4 of Yiasemides (`arXiv:2204.04459v1`).

## Main declarations

* `Papers.arxiv_2204_04459.sumTwoSqFixed_eq_sum_addChar`,
  `Papers.arxiv_2204_04459.secondMoment_eq_sum_hankel_addChar`.
* `Papers.arxiv_2204_04459.sum_addChar_monicQuad_eq_zero_of_two_le_strictHankelPi`,
  `Papers.arxiv_2204_04459.sum_addChar_monicQuad_mul_neg_of_strictHankelPi_le_one`,
  `Papers.arxiv_2204_04459.sum_addChar_seqHankel_eq_zero_of_two_le_pi`,
  `Papers.arxiv_2204_04459.sum_addChar_seqHankel_mul_neg_eq_zero_of_two_le_pi`,
  `Papers.arxiv_2204_04459.sum_addChar_seqHankel_mul_neg_of_pi_le_one`,
  `Papers.arxiv_2204_04459.sum_addChar_smul_seqHankel_eq_zero_of_two_le_pi`,
  `Papers.arxiv_2204_04459.sum_addChar_smul_seqHankel_mul_neg_of_pi_le_one`.
* `Papers.arxiv_2204_04459.secondMoment_eq_sum_hankelPairCount`.

## Source correspondence

* `Sums_of_Squares_p1_v1.tex`:
  * Section 4, lines 1233–1317
    (`\label{statement, main theorem with m cases, first Hankel expression}`):
    `sumTwoSqFixed_eq_sum_addChar`, `secondMoment_eq_sum_hankel_addChar`.
  * Section 4, Lemma 1, lines 1484–1589 (`\label{lemma, main theorem alpha contributions}`):
    `sum_addChar_monicQuad_eq_zero_of_two_le_strictHankelPi`,
    `sum_addChar_monicQuad_mul_neg_of_strictHankelPi_le_one`,
    `sum_addChar_seqHankel_eq_zero_of_two_le_pi`,
    `sum_addChar_seqHankel_mul_neg_eq_zero_of_two_le_pi`,
    `sum_addChar_seqHankel_mul_neg_of_pi_le_one`,
    `sum_addChar_smul_seqHankel_eq_zero_of_two_le_pi`,
    `sum_addChar_smul_seqHankel_mul_neg_of_pi_le_one`.
  * Section 4, lines 1318–1335: `secondMoment_eq_sum_hankelPairCount`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_04459

/-! ### 1. Fourier–Hankel Second-Moment Identity -/

section FourierHankelIdentity

private theorem addChar_map_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ψ.map_add_eq_mul, ih]

private theorem coeff_monicsDegEquivVec_symm_eq_snoc {F : Type*} [Field F] [Fintype F]
    (n : ℕ) (e : Fin n → F) :
    (fun i : Fin (n + 1) ↦ ((monicsDegEquivVec (F := F) n).symm e).1.coeff i.1) =
      Fin.snoc e 1 := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last, coeff_monicsDegEquivVec_symm_self]
  · simp [Fin.snoc_castSucc, coeff_monicsDegEquivVec_symm_lt]

private theorem sum_coeff_sq_eq_dotProduct_seqHankel {F : Type*} [CommSemiring F] {n k : ℕ}
    (hk : k ≤ n) (α : Fin (2 * n + 1) → F) {P : F[X]} (hP : P.natDegree ≤ k) :
    ∑ i : Fin (2 * n + 1), α i * (P ^ 2).coeff i.1 =
      (fun i : Fin (k + 1) ↦ P.coeff i.1) ⬝ᵥ
        (seqHankel (k + 1) (k + 1) α *ᵥ fun j : Fin (k + 1) ↦ P.coeff j.1) := by
  let α' : Fin (k + k + 1) → F := fun i ↦ α ⟨i.1, by omega⟩
  have hmat : seqHankel (k + 1) (k + 1) α' = seqHankel (k + 1) (k + 1) α := by
    ext i j
    rw [seqHankel_apply_of_lt α' i j (by omega), seqHankel_apply_of_lt α i j (by omega)]
  have hconv := sum_coeff_mul_eq_dotProduct_seqHankel α' hP hP
  rw [hmat, ← sq] at hconv
  rw [← hconv]
  have hdeg : (P ^ 2).natDegree ≤ k + k :=
    le_trans Polynomial.natDegree_pow_le (by omega)
  let f : ℕ → F := fun i ↦ if hi : i < 2 * n + 1 then α ⟨i, hi⟩ * (P ^ 2).coeff i else 0
  have hlhs : ∑ i : Fin (2 * n + 1), α i * (P ^ 2).coeff i.1 =
      ∑ i ∈ Finset.range (2 * n + 1), f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [f]; rw [dite_eq_left i.isLt]
  have hrhs : ∑ i : Fin (k + k + 1), α' i * (P ^ 2).coeff i.1 =
      ∑ i ∈ Finset.range (k + k + 1), f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [f, α']; rw [dite_eq_left (show i.1 < 2 * n + 1 by omega)]
  rw [hlhs, hrhs]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  dsimp [f]
  split_ifs with hlt
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rfl

/-- Additive-character Hankel representation of the fixed-degree sum-of-two-squares count
`sumTwoSqFixed γ n m B` for any polynomial `B` of degree at most `2 * n`, with `m < n` and any
nontrivial additive character `ψ : AddChar F ℂ`. -/
theorem sumTwoSqFixed_eq_sum_addChar {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (γ : F) {n m : ℕ} (hmn : m < n) {B : F[X]}
    (hB : B ∈ polysDegLe (F := F) (2 * n)) :
    (sumTwoSqFixed γ n m B : ℂ) =
      ((Fintype.card F : ℂ) ^ (2 * n + 1))⁻¹ *
        ∑ α : Fin (2 * n + 1) → F,
          (∑ e : Fin n → F,
              ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) α *ᵥ Fin.snoc e 1))) *
            (∑ f : Fin m → F,
              ψ (Fin.snoc f 1 ⬝ᵥ ((γ • seqHankel (m + 1) (m + 1) α) *ᵥ Fin.snoc f 1))) *
            ψ (-(∑ i : Fin (2 * n + 1), α i * B.coeff i.1)) := by
  classical
  rw [sumTwoSqFixed_def, Finset.card_filter, Nat.cast_sum]
  have hterm : ∀ p ∈ monicsDeg (F := F) n ×ˢ monicsDeg (F := F) m,
      ((if B = p.1 ^ 2 + Polynomial.C γ * p.2 ^ 2 then 1 else 0 : ℕ) : ℂ) =
        ((Fintype.card F : ℂ) ^ (2 * n + 1))⁻¹ *
          ∑ α : Fin (2 * n + 1) → F,
            ψ ((fun i : Fin (n + 1) ↦ p.1.coeff i.1) ⬝ᵥ
                (seqHankel (n + 1) (n + 1) α *ᵥ fun j : Fin (n + 1) ↦ p.1.coeff j.1)) *
              ψ ((fun i : Fin (m + 1) ↦ p.2.coeff i.1) ⬝ᵥ
                ((γ • seqHankel (m + 1) (m + 1) α) *ᵥ fun j : Fin (m + 1) ↦ p.2.coeff j.1)) *
              ψ (-(∑ i : Fin (2 * n + 1), α i * B.coeff i.1)) := by
    rintro ⟨E, G⟩ hp
    obtain ⟨hE, hG⟩ := Finset.mem_product.mp hp
    have hC : E ^ 2 + Polynomial.C γ * G ^ 2 ∈ polysDegLe (F := F) (2 * n) :=
      monicsDeg_subset_polysDegLe (2 * n) (sq_add_C_mul_sq_mem_monicsDeg hE hG hmn)
    have hcast : ((if B = E ^ 2 + Polynomial.C γ * G ^ 2 then 1 else 0 : ℕ) : ℂ) =
        if E ^ 2 + Polynomial.C γ * G ^ 2 = B then 1 else 0 := by
      simp only [eq_comm (a := B)]
      split_ifs <;> simp
    rw [hcast, ← poly_eq_indicator_of_addChar hψ hC hB]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← addChar_map_sum]
    have hEd : E.natDegree ≤ n := (mem_monicsDeg.mp hE).2.le
    have hGd : G.natDegree ≤ m := (mem_monicsDeg.mp hG).2.le
    have hsplit : ∑ i : Fin (2 * n + 1),
        α i * ((E ^ 2 + Polynomial.C γ * G ^ 2).coeff i.1 - B.coeff i.1) =
        (∑ i : Fin (2 * n + 1), α i * (E ^ 2).coeff i.1) +
          γ * (∑ i : Fin (2 * n + 1), α i * (G ^ 2).coeff i.1) +
          -(∑ i : Fin (2 * n + 1), α i * B.coeff i.1) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]; ring
    rw [hsplit, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      sum_coeff_sq_eq_dotProduct_seqHankel le_rfl α hEd,
      sum_coeff_sq_eq_dotProduct_seqHankel hmn.le α hGd]
    congr 2
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_product]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  congr 1
  · rw [← Finset.sum_coe_sort (monicsDeg (F := F) n)]
    refine (Fintype.sum_equiv (monicsDegEquivVec (F := F) n).symm _ _ fun e ↦ ?_).symm
    rw [coeff_monicsDegEquivVec_symm_eq_snoc]
  · rw [← Finset.sum_coe_sort (monicsDeg (F := F) m)]
    refine (Fintype.sum_equiv (monicsDegEquivVec (F := F) m).symm _ _ fun f ↦ ?_).symm
    rw [coeff_monicsDegEquivVec_symm_eq_snoc]

private def combineVec {F : Type*} {k h : ℕ} (hh : h ≤ k + 1)
    (u : Fin h → F) (v : Fin (k + 1 - h) → F) : Fin (k + 1) → F :=
  fun i ↦ if hi : i.1 < h then u ⟨i.1, hi⟩ else v ⟨i.1 - h, by omega⟩

private def splitVecEquiv (F : Type*) {k h : ℕ} (hh : h ≤ k + 1) :
    (Fin (k + 1) → F) ≃ (Fin h → F) × (Fin (k + 1 - h) → F) where
  toFun a := (fun j ↦ a ⟨j.1, by omega⟩, fun j ↦ a ⟨h + j.1, by omega⟩)
  invFun p := combineVec hh p.1 p.2
  left_inv a := by
    funext i
    dsimp [combineVec]
    split_ifs with hi
    · rfl
    · exact congrArg a (Fin.ext (by dsimp; omega))
  right_inv p := by
    ext j
    · simp [combineVec, j.isLt]
    · simp only [combineVec, show ¬ h + j.1 < h by omega, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))

private theorem sum_fin_split {M : Type*} [AddCommMonoid M] {k h : ℕ} (hh : h ≤ k + 1)
    (f : Fin (k + 1) → M) :
    ∑ i : Fin (k + 1), f i =
      (∑ j : Fin h, f ⟨j.1, by omega⟩) + (∑ j : Fin (k + 1 - h), f ⟨h + j.1, by omega⟩) := by
  let e : Fin h ⊕ Fin (k + 1 - h) ≃ Fin (k + 1) :=
    finSumFinEquiv.trans (Fin.castOrderIso (by omega : h + (k + 1 - h) = k + 1)).toEquiv
  rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp [e]))
  · exact Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp [e]))

private theorem sum_mul_combineVec {F : Type*} [Semiring F] {k h : ℕ} (hh : h ≤ k + 1)
    (α : Fin (k + 1) → F) (u : Fin h → F) (v : Fin (k + 1 - h) → F) :
    ∑ i : Fin (k + 1), α i * combineVec hh u v i =
      (∑ j : Fin h, α ⟨j.1, by omega⟩ * u j) +
      (∑ j : Fin (k + 1 - h), α ⟨h + j.1, by omega⟩ * v j) := by
  rw [sum_fin_split hh]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [combineVec, j.isLt]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [combineVec, show ¬ h + j.1 < h by omega, ↓reduceDIte]
    congr 2
    exact Fin.ext (by dsimp; omega)

private theorem sum_addChar_neg_dotProduct {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {k : ℕ} (c : Fin k → F) [Decidable (c = 0)] :
    ∑ x : Fin k → F, ψ (-(∑ j : Fin k, c j * x j)) =
      if c = 0 then (Fintype.card F : ℂ) ^ k else 0 := by
  classical
  have hrew : ∀ x : Fin k → F,
      ψ (-(∑ j : Fin k, c j * x j)) = ∏ j : Fin k, ψ (x j * (-c j)) := fun x ↦ by
    rw [← Finset.sum_neg_distrib, addChar_map_sum]
    exact Finset.prod_congr rfl fun j _ ↦ congrArg ψ (by ring)
  simp_rw [hrew]
  rw [show (∑ x : Fin k → F, ∏ j : Fin k, ψ (x j * (-c j))) =
      ∏ j : Fin k, ∑ a : F, ψ (a * (-c j)) from by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (j : Fin k) (a : F) ↦ ψ (a * (-c j)))).symm]
  simp_rw [sum_addChar_mul hψ, neg_eq_zero]
  split_ifs with hc
  · subst hc; simp
  · obtain ⟨j₀, hj₀⟩ : ∃ j : Fin k, c j ≠ 0 := by by_contra! h; exact hc (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

private theorem sum_filter_polysDegLe_degree_sub_lt {F M : Type*} [Field F] [Fintype F]
    [AddCommMonoid M] {k h : ℕ} (hh : h ≤ k + 1)
    (a_low : Fin h → F) (a_high : Fin (k + 1 - h) → F) (f : F[X] → M) :
    let A := ((polysDegLeEquivVec (F := F) k).symm (combineVec hh a_low a_high)).1
    ∑ B ∈ (polysDegLe (F := F) k).filter (fun B ↦ (B - A).degree < h), f B =
      ∑ b_low : Fin h → F,
        f ((polysDegLeEquivVec (F := F) k).symm (combineVec hh b_low a_high)).1 := by
  intro A
  let emb : (Fin h → F) ↪ F[X] :=
    ⟨fun b_low ↦ ((polysDegLeEquivVec (F := F) k).symm (combineVec hh b_low a_high)).1,
      fun u₁ u₂ hu ↦ by
        have hv : combineVec hh u₁ a_high = combineVec hh u₂ a_high :=
          (polysDegLeEquivVec (F := F) k).symm.injective (Subtype.ext hu)
        funext j
        simpa [combineVec, j.isLt] using congr_fun hv ⟨j.1, by omega⟩⟩
  have hset : (polysDegLe (F := F) k).filter (fun B ↦ (B - A).degree < h) =
      (Finset.univ : Finset (Fin h → F)).map emb := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, ← mem_polyInterval,
      mem_polyInterval_iff_coeff_eq]
    have hA_mem := ((polysDegLeEquivVec (F := F) k).symm (combineVec hh a_low a_high)).2
    refine ⟨fun ⟨hB, hcoeff⟩ ↦ ⟨fun j ↦ B.coeff j.1, ?_⟩, ?_⟩
    · have hv : combineVec hh (fun j ↦ B.coeff j.1) a_high =
          polysDegLeEquivVec (F := F) k ⟨B, hB⟩ := by
        funext i
        rw [polysDegLeEquivVec_apply]
        dsimp [combineVec]
        split_ifs with hi
        · rfl
        · have hAi : A.coeff i.1 = a_high ⟨i.1 - h, by omega⟩ := by
            dsimp [A]; rw [coeff_polysDegLeEquivVec_symm]; simp [combineVec, hi]
          rw [← hAi, hcoeff i.1 (by omega)]
      have hsub := congrArg (polysDegLeEquivVec (F := F) k).symm hv
      rw [Equiv.symm_apply_apply] at hsub
      exact congrArg Subtype.val hsub
    · rintro ⟨b_low, rfl⟩
      have hemb : emb b_low =
          ((polysDegLeEquivVec (F := F) k).symm (combineVec hh b_low a_high)).1 := rfl
      rw [hemb]
      have hB_mem := ((polysDegLeEquivVec (F := F) k).symm (combineVec hh b_low a_high)).2
      refine ⟨hB_mem, fun i hi ↦ ?_⟩
      by_cases hlt : i < k + 1
      · change ((polysDegLeEquivVec (F := F) k).symm
            (combineVec hh b_low a_high)).1.coeff (⟨i, hlt⟩ : Fin (k + 1)).1 =
          ((polysDegLeEquivVec (F := F) k).symm
            (combineVec hh a_low a_high)).1.coeff (⟨i, hlt⟩ : Fin (k + 1)).1
        rw [coeff_polysDegLeEquivVec_symm, coeff_polysDegLeEquivVec_symm]
        simp [combineVec, show ¬ i < h by omega]
      · have hBdeg : ((polysDegLeEquivVec (F := F) k).symm
            (combineVec hh b_low a_high)).1.natDegree ≤ k :=
          mem_polysDegLe_iff_natDegree_le.mp hB_mem
        have hAdeg : A.natDegree ≤ k := mem_polysDegLe_iff_natDegree_le.mp hA_mem
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [hset, Finset.sum_map]
  rfl

/-- Fourier–Hankel second-moment identity: for `m < n`, `h ≤ 2 * n`, and any nontrivial additive
character `ψ : AddChar F ℂ`, the short-interval second moment of `sumTwoSqFixed γ n m` over
`A ∈ monicsDeg (2 * n)` equals `q ^ (2 * h) / q ^ (2 * n + 1)` times the sum over zero-prefix
sequences `α ∈ zeroPrefixSeqFinset F (2 * n) h` of paired Hankel quadratic character sums. -/
theorem secondMoment_eq_sum_hankel_addChar {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (γ : F) {n m h : ℕ} (hmn : m < n) (hh : h ≤ 2 * n) :
    (∑ A ∈ monicsDeg (F := F) (2 * n),
        (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℂ)) ^ 2) =
      (Fintype.card F : ℂ) ^ (2 * h) / (Fintype.card F : ℂ) ^ (2 * n + 1) *
        ∑ α ∈ zeroPrefixSeqFinset F (2 * n) h,
          (∑ e : Fin n → F, ∑ f : Fin m → F,
            ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) α *ᵥ Fin.snoc e 1) +
              Fin.snoc f 1 ⬝ᵥ ((γ • seqHankel (m + 1) (m + 1) α) *ᵥ Fin.snoc f 1))) *
          (∑ e : Fin n → F, ∑ f : Fin m → F,
            ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) (-α) *ᵥ Fin.snoc e 1) +
              Fin.snoc f 1 ⬝ᵥ ((γ • seqHankel (m + 1) (m + 1) (-α)) *ᵥ Fin.snoc f 1))) := by
  classical
  have hh1 : h ≤ 2 * n + 1 := by omega
  set q : ℂ := (Fintype.card F : ℂ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let Q : (Fin (2 * n + 1) → F) → ℂ := fun α ↦
    (∑ e : Fin n → F,
        ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) α *ᵥ Fin.snoc e 1))) *
      (∑ f : Fin m → F,
        ψ (Fin.snoc f 1 ⬝ᵥ ((γ • seqHankel (m + 1) (m + 1) α) *ᵥ Fin.snoc f 1)))
  have hQ_eq : ∀ α : Fin (2 * n + 1) → F,
      Q α = ∑ e : Fin n → F, ∑ f : Fin m → F,
        ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) α *ᵥ Fin.snoc e 1) +
          Fin.snoc f 1 ⬝ᵥ ((γ • seqHankel (m + 1) (m + 1) α) *ᵥ Fin.snoc f 1)) := fun α ↦ by
    dsimp [Q]; simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hcast :
      (∑ A ∈ monicsDeg (F := F) (2 * n),
          (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℂ)) ^ 2) =
        ∑ A ∈ polysDegLe (F := F) (2 * n),
          (∑ B ∈ (polysDegLe (F := F) (2 * n)).filter (fun B ↦ (B - A).degree < h),
            (sumTwoSqFixed γ n m B : ℂ)) ^ 2 := by
    exact_mod_cast sum_monicsDeg_sq_eq_sum_polysDegLe_sq (F := F) (γ := γ) hmn hh
  rw [hcast, ← Finset.sum_coe_sort (polysDegLe (F := F) (2 * n))]
  let eqA : (Fin h → F) × (Fin (2 * n + 1 - h) → F) ≃
      {A : F[X] // A ∈ polysDegLe (F := F) (2 * n)} :=
    ((polysDegLeEquivVec (F := F) (2 * n)).trans (splitVecEquiv F hh1)).symm
  rw [← Fintype.sum_equiv eqA _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hinner : ∀ (a_low : Fin h → F) (a_high : Fin (2 * n + 1 - h) → F),
      (∑ B ∈ (polysDegLe (F := F) (2 * n)).filter
          (fun B ↦ (B - (eqA (a_low, a_high)).1).degree < h),
          (sumTwoSqFixed γ n m B : ℂ)) =
        (q ^ (2 * n + 1))⁻¹ * q ^ h *
          ∑ α ∈ zeroPrefixSeqFinset F (2 * n) h,
            Q α * ψ (-(∑ j : Fin (2 * n + 1 - h), α ⟨h + j.1, by omega⟩ * a_high j)) := by
    intro a_low a_high
    change ∑ B ∈ (polysDegLe (F := F) (2 * n)).filter
        (fun B ↦ (B - ((polysDegLeEquivVec (F := F) (2 * n)).symm
          (combineVec hh1 a_low a_high)).1).degree < h),
        (sumTwoSqFixed γ n m B : ℂ) = _
    rw [sum_filter_polysDegLe_degree_sub_lt hh1 a_low a_high]
    have hsub : ∀ b_low : Fin h → F,
        (sumTwoSqFixed γ n m
            ((polysDegLeEquivVec (F := F) (2 * n)).symm (combineVec hh1 b_low a_high)).1 : ℂ) =
          (q ^ (2 * n + 1))⁻¹ *
            ∑ α : Fin (2 * n + 1) → F,
              Q α * ψ (-(∑ j : Fin (2 * n + 1 - h), α ⟨h + j.1, by omega⟩ * a_high j)) *
                ψ (-(∑ j : Fin h, α ⟨j.1, by omega⟩ * b_low j)) := fun b_low ↦ by
      rw [sumTwoSqFixed_eq_sum_addChar hψ γ hmn
        ((polysDegLeEquivVec (F := F) (2 * n)).symm (combineVec hh1 b_low a_high)).2]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp_rw [coeff_polysDegLeEquivVec_symm, sum_mul_combineVec hh1, neg_add,
        AddChar.map_add_eq_mul]
      dsimp [Q]; ring
    simp_rw [hsub]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have horth : ∀ α : Fin (2 * n + 1) → F,
        (∑ b_low : Fin h → F,
            Q α * ψ (-(∑ j : Fin (2 * n + 1 - h), α ⟨h + j.1, by omega⟩ * a_high j)) *
              ψ (-(∑ j : Fin h, α ⟨j.1, by omega⟩ * b_low j))) =
          if α ∈ zeroPrefixSeqFinset F (2 * n) h then
            q ^ h * (Q α * ψ (-(∑ j : Fin (2 * n + 1 - h), α ⟨h + j.1, by omega⟩ * a_high j)))
          else 0 := fun α ↦ by
      rw [← Finset.mul_sum, sum_addChar_neg_dotProduct hψ]
      have hcond : (fun j : Fin h ↦ α ⟨j.1, by omega⟩) = 0 ↔
          α ∈ zeroPrefixSeqFinset F (2 * n) h := by
        rw [mem_zeroPrefixSeqFinset]
        exact ⟨fun h0 i hi ↦ congr_fun h0 ⟨i.1, hi⟩,
          fun h0 ↦ funext fun j ↦ h0 ⟨j.1, by omega⟩ j.isLt⟩
      simp only [hcond]
      split_ifs <;> ring
    simp_rw [horth]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum,
      mul_assoc]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  have hsq : ∀ a_high : Fin (2 * n + 1 - h) → F,
      ((q ^ (2 * n + 1))⁻¹ * q ^ h *
          ∑ α ∈ zeroPrefixSeqFinset F (2 * n) h,
            Q α * ψ (-(∑ j : Fin (2 * n + 1 - h), α ⟨h + j.1, by omega⟩ * a_high j))) ^ 2 =
        ((q ^ (2 * n + 1))⁻¹ * q ^ h) ^ 2 *
          ∑ α ∈ zeroPrefixSeqFinset F (2 * n) h, ∑ β ∈ zeroPrefixSeqFinset F (2 * n) h,
            Q α * Q β *
              ψ (-(∑ j : Fin (2 * n + 1 - h),
                (α ⟨h + j.1, by omega⟩ + β ⟨h + j.1, by omega⟩) * a_high j)) := fun a_high ↦ by
    rw [mul_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hadd :
        -(∑ j : Fin (2 * n + 1 - h), α ⟨h + j.1, by omega⟩ * a_high j) +
          -(∑ j : Fin (2 * n + 1 - h), β ⟨h + j.1, by omega⟩ * a_high j) =
        -(∑ j : Fin (2 * n + 1 - h),
          (α ⟨h + j.1, by omega⟩ + β ⟨h + j.1, by omega⟩) * a_high j) := by
      rw [← neg_add, ← Finset.sum_add_distrib]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by ring)
    calc Q α * ψ (-(∑ j : Fin (2 * n + 1 - h), α ⟨h + j.1, by omega⟩ * a_high j)) *
          (Q β * ψ (-(∑ j : Fin (2 * n + 1 - h), β ⟨h + j.1, by omega⟩ * a_high j)))
        = Q α * Q β * (ψ (-(∑ j : Fin (2 * n + 1 - h), α ⟨h + j.1, by omega⟩ * a_high j)) *
            ψ (-(∑ j : Fin (2 * n + 1 - h), β ⟨h + j.1, by omega⟩ * a_high j))) := by ring
      _ = Q α * Q β * ψ (-(∑ j : Fin (2 * n + 1 - h),
            (α ⟨h + j.1, by omega⟩ + β ⟨h + j.1, by omega⟩) * a_high j)) := by
          rw [← AddChar.map_add_eq_mul, hadd]
  simp_rw [hsq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum_alpha : ∀ α ∈ zeroPrefixSeqFinset F (2 * n) h,
      (∑ a_high : Fin (2 * n + 1 - h) → F, ∑ β ∈ zeroPrefixSeqFinset F (2 * n) h,
          Q α * Q β *
            ψ (-(∑ j : Fin (2 * n + 1 - h),
              (α ⟨h + j.1, by omega⟩ + β ⟨h + j.1, by omega⟩) * a_high j))) =
        q ^ (2 * n + 1 - h) * (Q α * Q (-α)) := by
    intro α hα
    rw [Finset.sum_comm]
    have hbeta : ∀ β ∈ zeroPrefixSeqFinset F (2 * n) h,
        (∑ a_high : Fin (2 * n + 1 - h) → F,
            Q α * Q β *
              ψ (-(∑ j : Fin (2 * n + 1 - h),
                (α ⟨h + j.1, by omega⟩ + β ⟨h + j.1, by omega⟩) * a_high j))) =
          if β = -α then q ^ (2 * n + 1 - h) * (Q α * Q β) else 0 := by
      intro β hβ
      rw [← Finset.mul_sum, sum_addChar_neg_dotProduct hψ]
      have hcond : (fun j : Fin (2 * n + 1 - h) ↦
            α ⟨h + j.1, by omega⟩ + β ⟨h + j.1, by omega⟩) = 0 ↔ β = -α := by
        refine ⟨fun h0 ↦ funext fun i ↦ ?_, fun hba ↦ funext fun j ↦ by subst hba; simp⟩
        by_cases hi : i.1 < h
        · rw [Pi.neg_apply, mem_zeroPrefixSeqFinset.mp hα i hi,
            mem_zeroPrefixSeqFinset.mp hβ i hi, neg_zero]
        · have hsum0 := congr_fun h0 ⟨i.1 - h, by omega⟩
          have hidx : (⟨h + (i.1 - h), by omega⟩ : Fin (2 * n + 1)) = i :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at hsum0
          exact eq_neg_of_add_eq_zero_right hsum0
      simp only [hcond]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hbeta, Finset.sum_ite_eq']
    simp [neg_mem_zeroPrefixSeqFinset hα]
  rw [Finset.sum_congr rfl hsum_alpha, ← Finset.mul_sum]
  simp_rw [← hQ_eq]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have hpow : q ^ h * q ^ (2 * n + 1 - h) = q ^ (2 * n + 1) := by
    rw [← pow_add]; congr 1; omega
  have hq2n : q ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hq0
  have hpow2 : q ^ (2 * h) = (q ^ h) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [mul_pow, inv_pow, hpow2]
  calc q ^ h * (((q ^ (2 * n + 1)) ^ 2)⁻¹ * (q ^ h) ^ 2) * q ^ (2 * n + 1 - h)
      = (q ^ h * q ^ (2 * n + 1 - h)) * ((q ^ (2 * n + 1)) ^ 2)⁻¹ * (q ^ h) ^ 2 := by ring
    _ = q ^ (2 * n + 1) * ((q ^ (2 * n + 1))⁻¹ * (q ^ (2 * n + 1))⁻¹) * (q ^ h) ^ 2 := by
        rw [hpow, sq, mul_inv]
    _ = (q ^ h) ^ 2 / q ^ (2 * n + 1) := by
        rw [← mul_assoc, mul_inv_cancel₀ hq2n, one_mul, div_eq_mul_inv, mul_comm]

end FourierHankelIdentity

/-! ### 2. Evaluation of Hankel Quadratic Character Sums (Section 4, Lemma 1) -/

section HankelCharacterSums

/-- Mapping any function `f` over `monicQuadMultiset M` (`(n + 1) × (n + 1)` matrix `M`) and
summing recovers `∑ e : Fin n → R, f (Fin.snoc e 1 ⬝ᵥ (M *ᵥ Fin.snoc e 1))`. -/
theorem sum_map_monicQuadMultiset {R R' : Type*} [Semiring R] [Fintype R] [AddCommMonoid R']
    {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (f : R → R') :
    ((monicQuadMultiset M).map f).sum =
      ∑ e : Fin n → R, f (Fin.snoc e 1 ⬝ᵥ (M *ᵥ Fin.snoc e 1)) := by
  rw [monicQuadMultiset_succ_def, Multiset.map_map]; rfl

/-- Paired quadratic character-sum product on a single `l × l` non-strict lower skew-triangular
Hankel block: `(∑_{v} ψ(vᵀ B v)) * (∑_{v} ψ(vᵀ (-B) v)) = q ^ l`. -/
theorem IsLowerSkewTriangularHankel.sum_map_quadMultiset_mul_neg {F R' : Type*} [Field F]
    [Fintype F] [CommSemiring R'] [IsDomain R'] (hchar : ringChar F ≠ 2) {ψ : AddChar F R'}
    (hψ : ψ ≠ 1) {l : ℕ} {B : Matrix (Fin l) (Fin l) F} (hB : IsLowerSkewTriangularHankel B) :
    ((quadMultiset B).map ψ).sum * ((quadMultiset (-B)).map ψ).sum =
      (Fintype.card F : R') ^ l := by
  rw [hB.quadMultiset_eq hchar, hB.neg.quadMultiset_eq hchar, mainSkewDiagEntry_neg]
  by_cases hev : Even l
  · rw [ite_eq_left hev, ite_eq_left hev, sum_map_iterMinkowskiSum_addChar,
      sum_map_fieldProdMultiset_addChar hψ, ← pow_add]
    obtain ⟨k, rfl⟩ := hev; congr 1; omega
  · rw [ite_eq_right hev, ite_eq_right hev, sum_map_minkowskiSum_addChar,
      sum_map_minkowskiSum_addChar, sum_map_iterMinkowskiSum_addChar,
      sum_map_fieldProdMultiset_addChar hψ]
    set q : R' := (Fintype.card F : R')
    set Splus := ((fieldSqMultiset F (mainSkewDiagEntry B)).map ψ).sum
    set Sminus := ((fieldSqMultiset F (-mainSkewDiagEntry B)).map ψ).sum
    have hS : Splus * Sminus = q := by
      rw [← sum_map_minkowskiSum_addChar,
        fieldSqMultiset_minkowskiSum_neg hchar hB.mainSkewDiagEntry_ne_zero,
        sum_map_fieldProdMultiset_addChar hψ]
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
    rw [show (2 * k + 1 - 1) / 2 = k by omega,
      show (q ^ k * Splus) * (q ^ k * Sminus) = q ^ k * q ^ k * (Splus * Sminus) by ring,
      hS, ← pow_add, ← pow_succ]
    congr 1; omega

private theorem sum_map_quadMultiset_mul_neg_of_zeroPad_eq_zero {F R' : Type*} [Field F]
    [Fintype F] [CommSemiring R'] [IsDomain R'] (hchar : ringChar F ≠ 2) {ψ : AddChar F R'}
    (hψ : ψ ≠ 1) :
    ∀ {r : ℕ} {M : Matrix (Fin r) (Fin r) F} {Q : HankelPartition r},
      HasHankelPartition M Q → Q.zeroPad = 0 →
      ((quadMultiset M).map ψ).sum * ((quadMultiset (-M)).map ψ).sum =
        (Fintype.card F : R') ^ r
  | r, M, Q, hM, hzp => by
    have hpi_pos : 1 ≤ Q.piParam := by have := Q.head_pos; omega
    by_cases hnil : Q.tailBlocks = []
    · obtain ⟨H1', hH1', rfl⟩ := (hasHankelPartition_nil_iff hnil).mp hM
      have hsum : Q.zeroPad + Q.piParam = r := by
        have := Q.sum_eq; rw [hnil, List.sum_nil] at this; omega
      rw [finBlockDiag2_neg, neg_zero, quadMultiset_finBlockDiag2, quadMultiset_finBlockDiag2,
        quadMultiset_zero]
      simp only [hzp, pow_zero, fieldZeroMultiset_one, zero_minkowskiSum_singleton_zero]
      rw [(hH1'.resolve_left (by omega)).sum_map_quadMultiset_mul_neg hchar hψ,
        show Q.piParam = r by omega]
    · obtain ⟨Mtop, H1', htop, hH1', rfl⟩ := (hasHankelPartition_cons_iff hnil).mp hM
      have ih := sum_map_quadMultiset_mul_neg_of_zeroPad_eq_zero hchar hψ htop
        (Q.peelTail_zeroPad hnil)
      rw [finBlockDiag2_neg, finBlockDiag2_neg, neg_zero, quadMultiset_finBlockDiag2,
        quadMultiset_finBlockDiag2, quadMultiset_finBlockDiag2, quadMultiset_finBlockDiag2,
        quadMultiset_zero]
      simp only [hzp, pow_zero, fieldZeroMultiset_one, zero_minkowskiSum_singleton_zero,
        sum_map_minkowskiSum_addChar]
      have hr_eq : Q.rhoParam + Q.piParam = r := by
        have := Q.sum_eq; rw [← HankelPartition.rhoParam_def] at this; omega
      calc
        (((quadMultiset Mtop).map ψ).sum * ((quadMultiset H1').map ψ).sum) *
            (((quadMultiset (-Mtop)).map ψ).sum * ((quadMultiset (-H1')).map ψ).sum)
            = (((quadMultiset Mtop).map ψ).sum * ((quadMultiset (-Mtop)).map ψ).sum) *
                (((quadMultiset H1').map ψ).sum * ((quadMultiset (-H1')).map ψ).sum) := by ring
        _ = (Fintype.card F : R') ^ r := by
          rw [ih, (hH1'.resolve_left (by omega)).sum_map_quadMultiset_mul_neg hchar hψ,
            ← pow_add, hr_eq]
termination_by r _ _ _ _ => r
decreasing_by exact Q.rhoParam_lt

/-- For any reduced matrix `M` with partition `P` satisfying `2 ≤ P.piParam`, the nontrivial
additive character sum over `monicQuadMultiset M` vanishes. -/
theorem HasHankelPartition.sum_map_monicQuadMultiset_eq_zero {F R' : Type*} [Field F] [Fintype F]
    [CommSemiring R'] [IsDomain R'] (hchar : ringChar F ≠ 2) {ψ : AddChar F R'} (hψ : ψ ≠ 1)
    {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {P : HankelPartition n}
    (hM : HasHankelPartition M P) (hpi : 2 ≤ P.piParam) :
    ((monicQuadMultiset M).map ψ).sum = 0 := by
  rw [hM.monicQuadMultiset_eq hchar, sum_map_minkowskiSum_addChar]
  have hG0 : ((hankelTrailingQuadMultiset M P).map ψ).sum = 0 := by
    by_cases hev : Even P.piParam
    · rw [hankelTrailingQuadMultiset_of_two_le_even M hpi hev]
      simp [sum_map_fieldUnivMultiset_addChar hψ]
    · have hod : Odd P.piParam := Nat.not_even_iff_odd.mp hev
      rw [hankelTrailingQuadMultiset_of_three_le_odd M (by obtain ⟨k, hk⟩ := hod; omega) hod]
      simp [sum_map_fieldUnivMultiset_addChar hψ]
  rw [hG0, mul_zero]

/-- For any reduced `(n + 1) × (n + 1)` matrix `M` with partition `P` satisfying `P.piParam ≤ 1`,
`(∑_{x ∈ MS_ℳ(M)} ψ(x)) * (∑_{x ∈ MS_ℳ(-M)} ψ(x)) = q ^ (2 * n - P.rhoParam)`. -/
theorem HasHankelPartition.sum_map_monicQuadMultiset_mul_neg {F R' : Type*} [Field F] [Fintype F]
    [CommSemiring R'] [IsDomain R'] (hchar : ringChar F ≠ 2) {ψ : AddChar F R'} (hψ : ψ ≠ 1)
    {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F} {P : HankelPartition (n + 1)}
    (hM : HasHankelPartition M P) (hpi : P.piParam ≤ 1) :
    ((monicQuadMultiset M).map ψ).sum * ((monicQuadMultiset (-M)).map ψ).sum =
      (Fintype.card F : R') ^ (2 * n - P.rhoParam) := by
  have htail_prod : ∀ {m : ℕ} (hsum : P.zeroPad + P.piParam = m) (hm1 : 1 ≤ m)
      (H1' : Matrix (Fin P.piParam) (Fin P.piParam) F)
      (hH1' : P.piParam = 0 ∨ IsLowerSkewTriangularHankel H1'),
      let tailMat := finBlockDiag2 hsum (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1'
      ((monicQuadMultiset tailMat).map ψ).sum * ((monicQuadMultiset (-tailMat)).map ψ).sum =
        (Fintype.card F : R') ^ (2 * (m - 1)) := by
    intro m hsum hm1 H1' hH1' tailMat
    have hneg_tail : -tailMat =
        finBlockDiag2 hsum (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) (-H1') := by
      dsimp [tailMat]; rw [finBlockDiag2_neg, neg_zero]
    rcases eq_or_ne P.piParam 0 with hpi0 | hpi_ne
    · rw [show tailMat = 0 from finBlockDiag2_zero_piZero hsum hpi0 H1', neg_zero,
        monicQuadMultiset_zero hm1, sum_map_fieldZeroMultiset_addChar]
      push_cast; rw [← pow_add, ← two_mul]
    · have hpi1 : P.piParam = 1 := by omega
      have hskew : IsLowerSkewTriangularHankel H1' := hH1'.resolve_left hpi_ne
      rw [hneg_tail, monicQuadMultiset_finBlockDiag2 hsum (by omega),
        monicQuadMultiset_finBlockDiag2 hsum (by omega), quadMultiset_zero,
        hskew.monicQuadMultiset_eq hchar, hskew.neg.monicQuadMultiset_eq hchar,
        ite_eq_left hpi1, ite_eq_left hpi1, mainSkewDiagEntry_neg]
      simp only [sum_map_minkowskiSum_addChar, sum_map_fieldZeroMultiset_addChar,
        Multiset.map_singleton, Multiset.sum_singleton]
      push_cast; set qz : R' := (Fintype.card F : R') ^ P.zeroPad
      have hcancel : ψ (mainSkewDiagEntry H1') * ψ (-mainSkewDiagEntry H1') = 1 := by
        rw [← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one]
      rw [show (qz * ψ (mainSkewDiagEntry H1')) * (qz * ψ (-mainSkewDiagEntry H1')) =
            qz * qz * (ψ (mainSkewDiagEntry H1') * ψ (-mainSkewDiagEntry H1')) by ring,
        hcancel, mul_one]
      dsimp [qz]; rw [← pow_add, ← two_mul, show m - 1 = P.zeroPad by omega]
  by_cases hnil : P.tailBlocks = []
  · have hr0 : P.rhoParam = 0 := by rw [HankelPartition.rhoParam_def, hnil, List.sum_nil]
    obtain ⟨H1', hH1', rfl⟩ := (hasHankelPartition_nil_iff hnil).mp hM
    have hsum : P.zeroPad + P.piParam = n + 1 := by
      have := P.sum_eq; rw [hnil, List.sum_nil] at this; omega
    simpa [hr0] using htail_prod hsum (Nat.succ_pos n) H1' hH1'
  · obtain ⟨Mtop, H1', htop, hH1', rfl⟩ := (hasHankelPartition_cons_iff hnil).mp hM
    have hm1 : 1 ≤ P.zeroPad + P.piParam := by have := P.head_pos; omega
    have htop_prod := sum_map_quadMultiset_mul_neg_of_zeroPad_eq_zero hchar hψ htop
      (P.peelTail_zeroPad hnil)
    have hbot_prod := htail_prod rfl hm1 H1' hH1'
    let tailMat := finBlockDiag2 (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
      (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1'
    have hsum_full : P.rhoParam + (P.zeroPad + P.piParam) = n + 1 := by
      have := P.sum_eq; rw [← HankelPartition.rhoParam_def] at this; omega
    rw [finBlockDiag2_neg, monicQuadMultiset_finBlockDiag2 hsum_full hm1,
      monicQuadMultiset_finBlockDiag2 hsum_full hm1, sum_map_minkowskiSum_addChar,
      sum_map_minkowskiSum_addChar]
    calc
      (((quadMultiset Mtop).map ψ).sum * ((monicQuadMultiset tailMat).map ψ).sum) *
          (((quadMultiset (-Mtop)).map ψ).sum * ((monicQuadMultiset (-tailMat)).map ψ).sum)
          = (((quadMultiset Mtop).map ψ).sum * ((quadMultiset (-Mtop)).map ψ).sum) *
              (((monicQuadMultiset tailMat).map ψ).sum *
                ((monicQuadMultiset (-tailMat)).map ψ).sum) := by ring
      _ = (Fintype.card F : R') ^ (2 * n - P.rhoParam) := by
        rw [htop_prod, hbot_prod, ← pow_add]; congr 1; omega

/-- **Vanishing of monic Hankel quadratic character sums when `2 ≤ strictHankelPi H`**
(Section 4, Lemma 1, odd characteristic, nontrivial additive character `ψ`). -/
theorem sum_addChar_monicQuad_eq_zero_of_two_le_strictHankelPi
    {F R' : Type*} [Field F] [Fintype F] [CommSemiring R'] [IsDomain R']
    (hchar : ringChar F ≠ 2) {ψ : AddChar F R'} (hψ : ψ ≠ 1) {n : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hH : H.IsHankelMatrix)
    (hpi : 2 ≤ strictHankelPi H) :
    ∑ e : Fin n → F, ψ (Fin.snoc e 1 ⬝ᵥ (H *ᵥ Fin.snoc e 1)) = 0 := by
  rw [← sum_map_monicQuadMultiset H ψ, ← monicQuadMultiset_hankelRed H]
  have hpiP : 2 ≤ (hankelPartition (Nat.succ_pos n) H hH).piParam := by
    rwa [strictHankelPi_hankelPartition (Nat.succ_pos n) hH]
  exact (hasHankelPartition_hankelRed (Nat.succ_pos n) hH).sum_map_monicQuadMultiset_eq_zero
    hchar hψ hpiP

/-- **Paired product of monic Hankel quadratic character sums when `strictHankelPi H ≤ 1`**
(Section 4, Lemma 1, odd characteristic, nontrivial additive character `ψ`):
`(∑_{e} ψ(e'ᵀ H e')) * (∑_{e} ψ(e'ᵀ (-H) e')) = q ^ (2 * n - strictHankelRho H)`. -/
theorem sum_addChar_monicQuad_mul_neg_of_strictHankelPi_le_one
    {F R' : Type*} [Field F] [Fintype F] [CommSemiring R'] [IsDomain R']
    (hchar : ringChar F ≠ 2) {ψ : AddChar F R'} (hψ : ψ ≠ 1) {n : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hH : H.IsHankelMatrix)
    (hpi : strictHankelPi H ≤ 1) :
    (∑ e : Fin n → F, ψ (Fin.snoc e 1 ⬝ᵥ (H *ᵥ Fin.snoc e 1))) *
        (∑ e : Fin n → F, ψ (Fin.snoc e 1 ⬝ᵥ ((-H) *ᵥ Fin.snoc e 1))) =
      (Fintype.card F : R') ^ (2 * n - strictHankelRho H) := by
  rw [← sum_map_monicQuadMultiset H ψ, ← sum_map_monicQuadMultiset (-H) ψ,
    ← monicQuadMultiset_hankelRed H, ← monicQuadMultiset_hankelRed (-H), hankelRed_neg]
  have hpiP : (hankelPartition (Nat.succ_pos n) H hH).piParam ≤ 1 := by
    rwa [strictHankelPi_hankelPartition (Nat.succ_pos n) hH]
  rw [(hasHankelPartition_hankelRed (Nat.succ_pos n) hH).sum_map_monicQuadMultiset_mul_neg
      hchar hψ hpiP,
    strictHankelRho_hankelPartition (Nat.succ_pos n) hH]

/-- Equivalent formulation of `sum_addChar_monicQuad_mul_neg_of_strictHankelPi_le_one` with
`ψ (-(e'ᵀ H e'))` in the second factor. -/
theorem sum_addChar_monicQuad_mul_sum_neg_of_strictHankelPi_le_one
    {F R' : Type*} [Field F] [Fintype F] [CommSemiring R'] [IsDomain R']
    (hchar : ringChar F ≠ 2) {ψ : AddChar F R'} (hψ : ψ ≠ 1) {n : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hH : H.IsHankelMatrix)
    (hpi : strictHankelPi H ≤ 1) :
    (∑ e : Fin n → F, ψ (Fin.snoc e 1 ⬝ᵥ (H *ᵥ Fin.snoc e 1))) *
        (∑ e : Fin n → F, ψ (-(Fin.snoc e 1 ⬝ᵥ (H *ᵥ Fin.snoc e 1)))) =
      (Fintype.card F : R') ^ (2 * n - strictHankelRho H) := by
  simp_rw [show ∀ e : Fin n → F,
    -(Fin.snoc e 1 ⬝ᵥ (H *ᵥ Fin.snoc e 1)) = Fin.snoc e 1 ⬝ᵥ ((-H) *ᵥ Fin.snoc e 1) from
    fun e ↦ by simp [Matrix.neg_mulVec]]
  exact sum_addChar_monicQuad_mul_neg_of_strictHankelPi_le_one hchar hψ hH hpi

/-- Vanishing of the monic quadratic additive-character sum attached to
`seqHankel (n + 1) (n + 1) α` when `2 ≤ strictHankelPi (seqHankel (n + 1) (n + 1) α)` in odd
characteristic. -/
theorem sum_addChar_seqHankel_eq_zero_of_two_le_pi {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ}
    {α : Fin (2 * n + 1) → F}
    (hpi : 2 ≤ strictHankelPi (seqHankel (n + 1) (n + 1) α)) :
    (∑ e : Fin n → F,
      ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) α *ᵥ Fin.snoc e 1))) = 0 :=
  sum_addChar_monicQuad_eq_zero_of_two_le_strictHankelPi hchar hψ
    (isHankel_seqHankel (n + 1) (n + 1) α) hpi

/-- Vanishing of the paired product of monic quadratic additive-character sums for `α` and `-α`
when `2 ≤ strictHankelPi (seqHankel (n + 1) (n + 1) α)` in odd characteristic. -/
theorem sum_addChar_seqHankel_mul_neg_eq_zero_of_two_le_pi {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ}
    {α : Fin (2 * n + 1) → F}
    (hpi : 2 ≤ strictHankelPi (seqHankel (n + 1) (n + 1) α)) :
    (∑ e : Fin n → F,
        ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) α *ᵥ Fin.snoc e 1))) *
      (∑ e : Fin n → F,
        ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) (-α) *ᵥ Fin.snoc e 1))) = 0 := by
  rw [sum_addChar_seqHankel_eq_zero_of_two_le_pi hchar hψ hpi, zero_mul]

/-- Exact evaluation of the paired product of monic quadratic additive-character sums for `α` and
`-α` when `strictHankelPi (seqHankel (n + 1) (n + 1) α) ≤ 1` in odd characteristic: the product
equals `q ^ (2 * n - strictHankelRho (seqHankel (n + 1) (n + 1) α))`. -/
theorem sum_addChar_seqHankel_mul_neg_of_pi_le_one {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ}
    {α : Fin (2 * n + 1) → F}
    (hpi : strictHankelPi (seqHankel (n + 1) (n + 1) α) ≤ 1) :
    (∑ e : Fin n → F,
        ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) α *ᵥ Fin.snoc e 1))) *
      (∑ e : Fin n → F,
        ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) (-α) *ᵥ Fin.snoc e 1))) =
      (Fintype.card F : ℂ) ^ (2 * n - strictHankelRho (seqHankel (n + 1) (n + 1) α)) := by
  rw [seqHankel_neg]
  exact sum_addChar_monicQuad_mul_neg_of_strictHankelPi_le_one hchar hψ
    (isHankel_seqHankel (n + 1) (n + 1) α) hpi

/-- Scaled vanishing of the monic quadratic additive-character sum attached to
`γ • seqHankel (m + 1) (m + 1) α` for `γ ≠ 0` when
`2 ≤ strictHankelPi (seqHankel (m + 1) (m + 1) α)` in odd characteristic. -/
theorem sum_addChar_smul_seqHankel_eq_zero_of_two_le_pi {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {γ : F} (hγ : γ ≠ 0)
    {k m : ℕ} {α : Fin (k + 1) → F}
    (hpi : 2 ≤ strictHankelPi (seqHankel (m + 1) (m + 1) α)) :
    (∑ f : Fin m → F,
      ψ (Fin.snoc f 1 ⬝ᵥ ((γ • seqHankel (m + 1) (m + 1) α) *ᵥ Fin.snoc f 1))) = 0 := by
  have hH : (γ • seqHankel (m + 1) (m + 1) α).IsHankelMatrix := by
    rw [← seqHankel_smul]; exact isHankel_seqHankel (m + 1) (m + 1) (γ • α)
  have hpi' : 2 ≤ strictHankelPi (γ • seqHankel (m + 1) (m + 1) α) := by
    rwa [strictHankelPi_smul_of_ne_zero hγ]
  exact sum_addChar_monicQuad_eq_zero_of_two_le_strictHankelPi hchar hψ hH hpi'

/-- Scaled paired-product evaluation for `γ • seqHankel (m + 1) (m + 1) α` (`γ ≠ 0`) when
`strictHankelPi (seqHankel (m + 1) (m + 1) α) ≤ 1` in odd characteristic: the product equals
`q ^ (2 * m - strictHankelRho (seqHankel (m + 1) (m + 1) α))`, independent of `γ ≠ 0`. -/
theorem sum_addChar_smul_seqHankel_mul_neg_of_pi_le_one {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {γ : F} (hγ : γ ≠ 0)
    {k m : ℕ} {α : Fin (k + 1) → F}
    (hpi : strictHankelPi (seqHankel (m + 1) (m + 1) α) ≤ 1) :
    (∑ f : Fin m → F,
        ψ (Fin.snoc f 1 ⬝ᵥ ((γ • seqHankel (m + 1) (m + 1) α) *ᵥ Fin.snoc f 1))) *
      (∑ f : Fin m → F,
        ψ (Fin.snoc f 1 ⬝ᵥ ((γ • seqHankel (m + 1) (m + 1) (-α)) *ᵥ Fin.snoc f 1))) =
      (Fintype.card F : ℂ) ^ (2 * m - strictHankelRho (seqHankel (m + 1) (m + 1) α)) := by
  have hH : (γ • seqHankel (m + 1) (m + 1) α).IsHankelMatrix := by
    rw [← seqHankel_smul]; exact isHankel_seqHankel (m + 1) (m + 1) (γ • α)
  have hpi' : strictHankelPi (γ • seqHankel (m + 1) (m + 1) α) ≤ 1 := by
    rwa [strictHankelPi_smul_of_ne_zero hγ]
  rw [seqHankel_neg, smul_neg,
    sum_addChar_monicQuad_mul_neg_of_strictHankelPi_le_one hchar hψ hH hpi',
    strictHankelRho_smul_of_ne_zero hγ]

end HankelCharacterSums

/-! ### 3. Second-Moment Reduction to Simultaneous Strict `(ρ, π)`-Pair Counts -/

section SecondMomentReduction

/-- Reduction of the short-interval second moment of `sumTwoSqFixed γ n m` (`γ ≠ 0`, `m < n`,
`h ≤ 2 * n`) over a finite field of odd characteristic (`ringChar F ≠ 2`) to a weighted sum of
the simultaneous strict `(ρ, π)`-pair counts `hankelPairCount F n m h ρ₂ ρ₁`. -/
theorem secondMoment_eq_sum_hankelPairCount {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n m h : ℕ}
    (hmn : m < n) (hh : h ≤ 2 * n) :
    (∑ A ∈ monicsDeg (F := F) (2 * n),
        (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2) =
      (Fintype.card F : ℝ) ^ (2 * m + 2 * h) / (Fintype.card F : ℝ) *
        ∑ ρ₂ ∈ Finset.range (m + 1), ∑ ρ₁ ∈ Finset.range (n + 1),
          (hankelPairCount F n m h ρ₂ ρ₁ : ℝ) /
            ((Fintype.card F : ℝ) ^ (ρ₁ + ρ₂)) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_addChar F
  rw [secondMoment_eq_sum_hankel_addChar hψ γ hmn hh]
  set q : ℂ := (Fintype.card F : ℂ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let S : Finset (Fin (2 * n + 1) → F) :=
    (zeroPrefixSeqFinset F (2 * n) h).filter fun α ↦
      strictHankelPi (seqHankel (m + 1) (m + 1) α) ≤ 1 ∧
        strictHankelPi (seqHankel (n + 1) (n + 1) α) ≤ 1
  have hterm : ∀ α : Fin (2 * n + 1) → F,
      (∑ e : Fin n → F, ∑ f : Fin m → F,
        ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) α *ᵥ Fin.snoc e 1) +
          Fin.snoc f 1 ⬝ᵥ ((γ • seqHankel (m + 1) (m + 1) α) *ᵥ Fin.snoc f 1))) *
      (∑ e : Fin n → F, ∑ f : Fin m → F,
        ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) (-α) *ᵥ Fin.snoc e 1) +
          Fin.snoc f 1 ⬝ᵥ ((γ • seqHankel (m + 1) (m + 1) (-α)) *ᵥ Fin.snoc f 1))) =
      if strictHankelPi (seqHankel (m + 1) (m + 1) α) ≤ 1 ∧
          strictHankelPi (seqHankel (n + 1) (n + 1) α) ≤ 1 then
        q ^ (2 * n - strictHankelRho (seqHankel (n + 1) (n + 1) α)) *
          q ^ (2 * m - strictHankelRho (seqHankel (m + 1) (m + 1) α))
      else 0 := by
    intro α
    have hfact : ∀ β : Fin (2 * n + 1) → F,
        (∑ e : Fin n → F, ∑ f : Fin m → F,
          ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) β *ᵥ Fin.snoc e 1) +
            Fin.snoc f 1 ⬝ᵥ ((γ • seqHankel (m + 1) (m + 1) β) *ᵥ Fin.snoc f 1))) =
        (∑ e : Fin n → F,
            ψ (Fin.snoc e 1 ⬝ᵥ (seqHankel (n + 1) (n + 1) β *ᵥ Fin.snoc e 1))) *
          (∑ f : Fin m → F,
            ψ (Fin.snoc f 1 ⬝ᵥ ((γ • seqHankel (m + 1) (m + 1) β) *ᵥ Fin.snoc f 1))) := fun β ↦ by
      simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfact α, hfact (-α)]
    split_ifs with hpi
    · rw [mul_mul_mul_comm, sum_addChar_seqHankel_mul_neg_of_pi_le_one hchar hψ hpi.2,
        sum_addChar_smul_seqHankel_mul_neg_of_pi_le_one hchar hψ hγ hpi.1]
    · by_cases hpi_m : 2 ≤ strictHankelPi (seqHankel (m + 1) (m + 1) α)
      · rw [sum_addChar_smul_seqHankel_eq_zero_of_two_le_pi hchar hψ hγ hpi_m, mul_zero, zero_mul]
      · have hpi_n : 2 ≤ strictHankelPi (seqHankel (n + 1) (n + 1) α) := by omega
        rw [sum_addChar_seqHankel_eq_zero_of_two_le_pi hchar hψ hpi_n, zero_mul, zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  change q ^ (2 * h) / q ^ (2 * n + 1) *
      ∑ α ∈ S, q ^ (2 * n - strictHankelRho (seqHankel (n + 1) (n + 1) α)) *
        q ^ (2 * m - strictHankelRho (seqHankel (m + 1) (m + 1) α)) = _
  let g : (Fin (2 * n + 1) → F) → ℕ × ℕ := fun α ↦
    (strictHankelRho (seqHankel (m + 1) (m + 1) α),
      strictHankelRho (seqHankel (n + 1) (n + 1) α))
  have hmaps : ∀ α ∈ S, g α ∈ Finset.range (m + 1) ×ˢ Finset.range (n + 1) := fun α _ ↦ by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨strictHankelRho_lt (Nat.succ_pos m) _,
      strictHankelRho_lt (Nat.succ_pos n) _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ₂ hρ₂ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ₁ hρ₁ ↦ ?_
  have hfib : S.filter (fun α ↦ g α = (ρ₂, ρ₁)) = hankelPairSeqFinset F n m h ρ₂ ρ₁ := by
    ext α; simp only [S, g, Finset.mem_filter, mem_hankelPairSeqFinset, Prod.mk.injEq]; tauto
  rw [hfib]
  have hconst : ∀ α ∈ hankelPairSeqFinset F n m h ρ₂ ρ₁,
      q ^ (2 * n - strictHankelRho (seqHankel (n + 1) (n + 1) α)) *
        q ^ (2 * m - strictHankelRho (seqHankel (m + 1) (m + 1) α)) =
      q ^ (2 * n - ρ₁) * q ^ (2 * m - ρ₂) := fun α hα ↦ by
    obtain ⟨_, h2, _, h1, _⟩ := mem_hankelPairSeqFinset.mp hα; rw [h1, h2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← hankelPairCount_def]
  have hρ₂_le : ρ₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hρ₂)
  have hρ₁_le : ρ₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hρ₁)
  have hpow_eq :
      q ^ (2 * h) / q ^ (2 * n + 1) * (q ^ (2 * n - ρ₁) * q ^ (2 * m - ρ₂)) =
        q ^ (2 * m + 2 * h) / q * (1 / q ^ (ρ₁ + ρ₂)) := by
    field_simp
    rw [← pow_add, ← pow_add, ← pow_succ, ← pow_add, ← pow_add]
    congr 1; omega
  calc q ^ (2 * h) / q ^ (2 * n + 1) *
        ((hankelPairCount F n m h ρ₂ ρ₁ : ℂ) * (q ^ (2 * n - ρ₁) * q ^ (2 * m - ρ₂)))
      = (hankelPairCount F n m h ρ₂ ρ₁ : ℂ) *
          (q ^ (2 * h) / q ^ (2 * n + 1) * (q ^ (2 * n - ρ₁) * q ^ (2 * m - ρ₂))) := by ring
    _ = (hankelPairCount F n m h ρ₂ ρ₁ : ℂ) *
          (q ^ (2 * m + 2 * h) / q * (1 / q ^ (ρ₁ + ρ₂))) := by rw [hpow_eq]
    _ = q ^ (2 * m + 2 * h) / q * ((hankelPairCount F n m h ρ₂ ρ₁ : ℂ) / q ^ (ρ₁ + ρ₂)) := by
        ring

end SecondMomentReduction

end Papers.arxiv_2204_04459
