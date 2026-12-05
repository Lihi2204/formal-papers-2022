module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joey Forsman, "Root closure of ideals",
   arXiv:2210.11979, https://arxiv.org/abs/2210.11979. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.IntegralClosure.MonomialIdeal
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2210_11979.Defs

import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Localization.Ideal

/-!
# Closure Properties of `#`, `⊞`, and `♮`

Formalization of Section 1 remarks/propositions and Section 2 of Joey Forsman,
*Root closure of ideals* (`arXiv:2210.11979`):
the finite-sum description of `Subring.rootStep`, identification of `Subring.rootClosureUnion`
with root closure, failure of `idealSharpSet` to be an ideal, closure-operator axioms for
`idealBoxedSharp` and `idealNaturalClosure`, multiplicative containments, containment hierarchy
`I ≤ I^# ≤ I^{⊞} ≤ I^♮ ≤ \overline{I}`, coincidence for monomial ideals over a field,
persistence under ring homomorphisms, commutation with localization, and colon ideal bounds.

## Main declarations

* `Papers.arxiv_2210_11979.mem_rootStep_iff_finite_sum`,
  `Papers.arxiv_2210_11979.rootClosureUnion_is_rootClosure`: Section 1 ring remarks and
  proposition on `Subring.rootStep` and `Subring.rootClosureUnion`.
* `Papers.arxiv_2210_11979.not_isIdeal_idealSharpSet_cex`: counterexample in `ℂ[X, Y]`
  showing `idealSharpSet` need not be an ideal.
* `Papers.arxiv_2210_11979.idealSharp_mul_le`,
  `Papers.arxiv_2210_11979.idealBoxedSharp_mul_le`,
  `Papers.arxiv_2210_11979.idealSharp_idealBoxedSharp`,
  `Papers.arxiv_2210_11979.idealNaturalClosure`: multiplicative containments and ideal structure
  for `I^♮`.
* `Papers.arxiv_2210_11979.isClosureOperation_idealBoxedSharp`,
  `Papers.arxiv_2210_11979.idealBoxedSharp_eq_idealRootClosure`,
  `Papers.arxiv_2210_11979.idealNaturalClosure_mul_le`,
  `Papers.arxiv_2210_11979.idealSharp_idealNaturalClosure`,
  `Papers.arxiv_2210_11979.isClosureOperation_idealNaturalClosure`: closure-operation theorems
  and root-closure characterization of `I^{⊞}`.
* `Papers.arxiv_2210_11979.containment_chain`,
  `Papers.arxiv_2210_11979.monomial_closures_eq`,
  `Papers.arxiv_2210_11979.idealSharp_map_le`,
  `Papers.arxiv_2210_11979.idealBoxedSharp_map_le`,
  `Papers.arxiv_2210_11979.idealNaturalClosure_map_le`,
  `Papers.arxiv_2210_11979.map_idealSharp_localization`,
  `Papers.arxiv_2210_11979.map_idealBoxedSharp_localization`,
  `Papers.arxiv_2210_11979.map_idealNaturalClosure_localization`,
  `Papers.arxiv_2210_11979.idealSharp_colon_le`,
  `Papers.arxiv_2210_11979.idealBoxedSharp_colon_le`,
  `Papers.arxiv_2210_11979.idealNaturalClosure_colon_le`: hierarchy, monomial collapse,
  persistence, localization, and colon ideal properties.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.11979`):
* Section 1, Remark (alternative finite-sum description of `A^#`): `mem_rootStep_iff_finite_sum`.
* Section 1, Proposition (`A^{⊞}` is the root closure of `A` in `B`):
  `rootClosureUnion_is_rootClosure`.
* Section 1, Remark (`idealSharpSet` is not an ideal in `ℂ[X, Y]`):
  `not_isIdeal_idealSharpSet_cex`.
*  (parts 1–2; part 3 non-idempotence in `Examples.lean`):
  `prop_sharp_closure_extensional`, `prop_sharp_closure_monotone`.
* : `idealSharp_mul_le`, `idealSharpIter_mul_le`,
  `idealBoxedSharp_mul_le`, `idealSharp_pow_le`, `idealSharpIter_pow_le`,
  `idealBoxedSharp_pow_le`.
* : `idealSharp_idealBoxedSharp`.
* Section 2, Proposition (`I^♮` is an ideal): `isIdeal_idealNaturalClosureSet`,
  `idealNaturalClosure`, `coe_idealNaturalClosure`, `mem_idealNaturalClosure_iff`.
* : `isClosureOperation_idealBoxedSharp`, `idealBoxedSharpOperator`.
* Section 2, Proposition (`I^{⊞}` is the root closure of `I`):
  `isRootClosedIdeal_idealBoxedSharp`, `idealBoxedSharp_eq_idealRootClosure`,
  `isRootClosedIdeal_iff_idealBoxedSharp_eq`.
* : `idealNaturalClosure_mul_le`, `idealNaturalClosure_pow_le`.
* : `idealSharp_idealNaturalClosure`,
  `idealBoxedSharp_idealNaturalClosure`.
* : `isClosureOperation_idealNaturalClosure`,
  `idealNaturalClosureOperator`.
* : `idealBoxedSharp_le_idealNaturalClosure`,
  `idealNaturalClosure_le_integralClosureIdeal`, `containment_chain`.
* : `integralClosureIdeal_le_idealSharp_of_isMonomialIdeal`,
  `monomial_closures_eq`.
* : `idealSharp_map_le`, `idealSharpIter_map_le`,
  `idealBoxedSharp_map_le`, `idealNaturalClosure_map_le`.
* : `map_idealSharp_localization`,
  `map_idealSharpIter_localization`, `map_idealBoxedSharp_localization`,
  `map_idealNaturalClosure_localization`.
* : `idealSharp_colon_le`, `idealSharpIter_colon_le`,
  `idealBoxedSharp_colon_le`, `idealNaturalClosure_colon_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_11979

section Section1Results

/-- Alternative finite-sum characterization of `A.rootStep` using `Fin r`-indexed sums. -/
theorem mem_rootStep_iff_finite_sum {B : Type*} [CommRing B] {A : Subring B} {x : B} :
    x ∈ A.rootStep ↔
      ∃ (r : ℕ) (b : Fin r → B), (∀ i : Fin r, ∃ n : ℕ, 1 ≤ n ∧ b i ^ n ∈ A) ∧
        x = ∑ i : Fin r, b i := by
  rw [Subring.mem_rootStep_iff_exists_list_sum]
  refine ⟨fun ⟨s, hs, hxs⟩ ↦ ?_, fun ⟨r, b, hb, hxb⟩ ↦ ?_⟩
  · refine ⟨s.length, fun i ↦ s[i], fun i ↦ hs s[i] (List.getElem_mem i.isLt), ?_⟩
    have hof : List.ofFn (fun i : Fin s.length ↦ s[i]) = s := by simp
    rw [hxs, ← List.sum_ofFn, hof]
  · refine ⟨List.ofFn b, fun y hy ↦ ?_, by rw [hxb, List.sum_ofFn]⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact hb i

/-- `A.rootClosureUnion` is the root closure of `A` in `B`: it is root closed in `B` and equals
the intersection of all root-closed subrings of `B` containing `A`. -/
theorem rootClosureUnion_is_rootClosure {B : Type*} [CommRing B] (A : Subring B) :
    IsRootClosedIn A.rootClosureUnion B ∧
      A.rootClosureUnion = sInf {T : Subring B | A ≤ T ∧ IsRootClosedIn T B} :=
  ⟨A.isRootClosedIn_rootClosureUnion, A.rootClosureUnion_eq_sInf⟩

section NonIdealCounterexample

open MvPolynomial (X monomial)
open scoped Pointwise

private lemma mem_span_sq_fin_two_coeff_support {f : MvPolynomial (Fin 2) ℂ}
    (hf : f ∈ (Ideal.span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) ℂ)))
    {d : Fin 2 →₀ ℕ} (hd : d ∈ f.support) : 2 ≤ d 0 ∨ 2 ≤ d 1 := by
  rw [Ideal.mem_span_pair] at hf
  obtain ⟨g₁, g₂, rfl⟩ := hf
  have hmem : d ∈ (g₁ * X 0 ^ 2).support ∪ (g₂ * X 1 ^ 2).support :=
    MvPolynomial.support_add hd
  rcases Finset.mem_union.mp hmem with h₁ | h₂
  · left
    have hmul : (g₁ * X 0 ^ 2 : MvPolynomial (Fin 2) ℂ) =
        g₁ * monomial (Finsupp.single 0 2) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    rw [hmul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_monomial'] at h₁
    split_ifs at h₁ with hle
    · exact le_trans (by simp) (Finsupp.le_def.mp hle 0)
    · exact absurd rfl h₁
  · right
    have hmul : (g₂ * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) =
        g₂ * monomial (Finsupp.single 1 2) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    rw [hmul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_monomial'] at h₂
    split_ifs at h₂ with hle
    · exact le_trans (by simp) (Finsupp.le_def.mp hle 1)
    · exact absurd rfl h₂

private lemma pow_mem_span_sq_fin_two_support {n : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f ∈ (Ideal.span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) ℂ)) ^ n)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ f.support) :
    ∃ j ≤ n, Finsupp.single 0 (2 * j) + Finsupp.single 1 (2 * (n - j)) ≤ d := by
  induction n generalizing f d with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    rw [pow_succ] at hf
    have hmain : ∀ r ∈ (Ideal.span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) ℂ)) ^ n *
          Ideal.span {X 0 ^ 2, X 1 ^ 2},
        ∀ d ∈ r.support, ∃ j ≤ n + 1,
          Finsupp.single 0 (2 * j) + Finsupp.single 1 (2 * (n + 1 - j)) ≤ d := by
      intro r hr
      refine Submodule.mul_induction_on hr ?_ ?_
      · intro p hp q hq d hd
        have hmul : d ∈ (p.support + q.support : Finset (Fin 2 →₀ ℕ)) :=
          MvPolynomial.support_mul p q hd
        obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp hmul
        obtain ⟨j, hj, hle₁⟩ := ih hp hd₁
        rcases mem_span_sq_fin_two_coeff_support hq hd₂ with h20 | h21
        · refine ⟨j + 1, Nat.succ_le_succ hj, fun i ↦ ?_⟩
          fin_cases i
          · have h0 := Finsupp.le_def.mp hle₁ 0
            simp at h0 ⊢
            omega
          · have h1 := Finsupp.le_def.mp hle₁ 1
            simp at h1 ⊢
            omega
        · refine ⟨j, Nat.le_succ_of_le hj, fun i ↦ ?_⟩
          fin_cases i
          · have h0 := Finsupp.le_def.mp hle₁ 0
            simp at h0 ⊢
            omega
          · have h1 := Finsupp.le_def.mp hle₁ 1
            simp only [Fin.isValue, Fin.mk_one, Finsupp.coe_add, Pi.add_apply, ne_eq,
              one_ne_zero, not_false_eq_true, Finsupp.single_eq_of_ne, Finsupp.single_eq_same,
              zero_add, ge_iff_le] at h1 ⊢
            have hsub : 2 * (n + 1 - j) = 2 * (n - j) + 2 := by omega
            rw [hsub]
            omega
      · intro u v hu hv d hd
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hu' | hv'
        · exact hu d hu'
        · exact hv d hv'
    exact hmain f hf d hd

private lemma coeff_add_pow_single_one_sub {n : ℕ} (hn : 1 ≤ n) :
    ((X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℂ) ^ (2 * n)).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 (2 * n - 1)) = (2 * n : ℂ) := by
  rw [add_pow]
  simp only [MvPolynomial.coeff_sum]
  let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (2 * n - 1)
  have hsingle :
      ∀ k ∈ Finset.range (2 * n + 1),
        (X (0 : Fin 2) ^ k * X (1 : Fin 2) ^ (2 * n - k) *
            MvPolynomial.C (((2 * n).choose k : ℕ) : ℂ)).coeff d₀ =
          if k = 1 then (2 * n : ℂ) else 0 := fun k _ ↦ by
    have hmon :
        (X (0 : Fin 2) ^ k * X (1 : Fin 2) ^ (2 * n - k) *
            MvPolynomial.C (((2 * n).choose k : ℕ) : ℂ)) =
          monomial (Finsupp.single 0 k + Finsupp.single 1 (2 * n - k))
            ((2 * n).choose k : ℂ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul,
        mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases hk1 : k = 1
    · subst hk1
      simp [d₀, Nat.choose_one_right]
    · split_ifs with heq
      · exfalso
        have h0 := DFunLike.congr_fun heq 0
        simp only [d₀, Finsupp.add_apply, Finsupp.single_eq_same] at h0
        have h10 : (Finsupp.single (1 : Fin 2) (2 * n - k)) 0 = 0 := by simp
        have h10' : (Finsupp.single (1 : Fin 2) (2 * n - 1)) 0 = 0 := by simp
        rw [h10, h10', add_zero, add_zero] at h0
        exact hk1 h0
      · simp
  have hsum :
      (∑ k ∈ Finset.range (2 * n + 1),
          (X (0 : Fin 2) ^ k * X (1 : Fin 2) ^ (2 * n - k) *
              (((2 * n).choose k : ℕ) : MvPolynomial (Fin 2) ℂ)).coeff d₀) =
        ∑ k ∈ Finset.range (2 * n + 1),
          (X (0 : Fin 2) ^ k * X (1 : Fin 2) ^ (2 * n - k) *
              MvPolynomial.C (((2 * n).choose k : ℕ) : ℂ)).coeff d₀ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MvPolynomial.C_eq_natCast]
  have hmem : 1 ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  rw [hsum, Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
  simp [hmem]

/-- Counterexample in `ℂ[X, Y]` showing `idealSharpSet I` need not be an ideal: for
`I = ⟨X^2, Y^2⟩`, the elements `X^2`, `2XY`, and `Y^2` lie in `idealSharpSet I`, yet their sum
`(X + Y)^2` does not. -/
theorem not_isIdeal_idealSharpSet_cex :
    let I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {X 0 ^ 2, X 1 ^ 2}
    X 0 ^ 2 ∈ idealSharpSet I ∧ 2 * X 0 * X 1 ∈ idealSharpSet I ∧
      X 1 ^ 2 ∈ idealSharpSet I ∧ (X 0 + X 1) ^ 2 ∉ idealSharpSet I ∧
      ¬ ∃ K : Ideal (MvPolynomial (Fin 2) ℂ), (K : Set (MvPolynomial (Fin 2) ℂ)) =
        idealSharpSet I := by
  intro I
  have hx0 : X (0 : Fin 2) ^ 2 ∈ idealSharpSet I :=
    mem_idealSharpSet_iff.mpr
      ⟨1, le_rfl, by rw [pow_one, pow_one]; exact Ideal.subset_span (by simp)⟩
  have h2xy : 2 * X (0 : Fin 2) * X 1 ∈ idealSharpSet I := by
    rw [mem_idealSharpSet_iff]
    refine ⟨2, by decide, ?_⟩
    have hpow : (2 * X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℂ) ^ 2 =
        4 * (X 0 ^ 2 * X 1 ^ 2) := by ring
    rw [hpow, sq]
    exact Ideal.mul_mem_left _ 4
      (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  have hx1 : X (1 : Fin 2) ^ 2 ∈ idealSharpSet I :=
    mem_idealSharpSet_iff.mpr
      ⟨1, le_rfl, by rw [pow_one, pow_one]; exact Ideal.subset_span (by simp)⟩
  have hnot : (X (0 : Fin 2) + X 1) ^ 2 ∉ idealSharpSet I := by
    rw [mem_idealSharpSet_iff]
    rintro ⟨n, hn, hpow⟩
    rw [← pow_mul] at hpow
    let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (2 * n - 1)
    have hsupp : d₀ ∈ ((X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℂ) ^ (2 * n)).support := by
      rw [MvPolynomial.mem_support_iff, coeff_add_pow_single_one_sub hn]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
    obtain ⟨j, hj, hle⟩ := pow_mem_span_sq_fin_two_support hpow hsupp
    have h0 := Finsupp.le_def.mp hle 0
    have h1 := Finsupp.le_def.mp hle 1
    simp only [d₀, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
    omega
  refine ⟨hx0, h2xy, hx1, hnot, ?_⟩
  rintro ⟨K, hK⟩
  have hmemK : ∀ p : MvPolynomial (Fin 2) ℂ, p ∈ K ↔ p ∈ idealSharpSet I := fun p ↦ by
    rw [← SetLike.mem_coe, hK]
  have hsum : X (0 : Fin 2) ^ 2 + 2 * X 0 * X 1 + X 1 ^ 2 ∈ K :=
    K.add_mem (K.add_mem ((hmemK _).mpr hx0) ((hmemK _).mpr h2xy)) ((hmemK _).mpr hx1)
  have hsq : (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℂ) ^ 2 =
      X 0 ^ 2 + 2 * X 0 * X 1 + X 1 ^ 2 := by ring
  exact hnot ((hmemK _).mp (hsq ▸ hsum))

end NonIdealCounterexample

end Section1Results

section Section2ClosureProperties

variable {A : Type*} [CommRing A]

/-- Condition (1) of `IsClosureOperation` holds for `idealSharp`: `I ≤ idealSharp I`. -/
theorem prop_sharp_closure_extensional (I : Ideal A) : I ≤ idealSharp I :=
  le_idealSharp I

/-- Condition (2) of `IsClosureOperation` holds for `idealSharp`:
`I ≤ J → idealSharp I ≤ idealSharp J`. -/
theorem prop_sharp_closure_monotone {I J : Ideal A} (hIJ : I ≤ J) :
    idealSharp I ≤ idealSharp J :=
  idealSharp_mono hIJ

/-- Multiplicative containment `I^# * J^# ≤ (I * J)^#`. -/
theorem idealSharp_mul_le (I J : Ideal A) :
    idealSharp I * idealSharp J ≤ idealSharp (I * J) := by
  rw [idealSharp_def, idealSharp_def, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨n₁, hn₁, hx'⟩ := mem_idealSharpSet_iff.mp hx
  obtain ⟨n₂, hn₂, hy'⟩ := mem_idealSharpSet_iff.mp hy
  refine mem_idealSharp_of_pow_mem (Nat.mul_pos hn₁ hn₂) ?_
  rw [mul_pow, mul_pow]
  refine Ideal.mul_mem_mul ?_ ?_
  · rw [pow_mul, pow_mul]
    exact Ideal.pow_mem_pow hx' n₂
  · rw [mul_comm n₁ n₂, pow_mul, pow_mul]
    exact Ideal.pow_mem_pow hy' n₁

/-- Iterated multiplicative containment `I^{#_ℓ} * J^{#_ℓ} ≤ (I * J)^{#_ℓ}` for every `ℓ : ℕ`. -/
theorem idealSharpIter_mul_le (I J : Ideal A) (ℓ : ℕ) :
    idealSharpIter I ℓ * idealSharpIter J ℓ ≤ idealSharpIter (I * J) ℓ := by
  induction ℓ with
  | zero =>
    rw [idealSharpIter_zero, idealSharpIter_zero, idealSharpIter_zero]
  | succ ℓ ih =>
    rw [idealSharpIter_succ, idealSharpIter_succ, idealSharpIter_succ]
    exact (idealSharp_mul_le _ _).trans (idealSharp_mono ih)

/-- Multiplicative containment `I^{⊞} * J^{⊞} ≤ (I * J)^{⊞}`. -/
theorem idealBoxedSharp_mul_le (I J : Ideal A) :
    idealBoxedSharp I * idealBoxedSharp J ≤ idealBoxedSharp (I * J) := by
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨ℓ₁, hℓ₁⟩ := mem_idealBoxedSharp_iff.mp hx
  obtain ⟨ℓ₂, hℓ₂⟩ := mem_idealBoxedSharp_iff.mp hy
  let ℓ := max ℓ₁ ℓ₂
  have hx' : x ∈ idealSharpIter I ℓ := idealSharpIter_mono I (le_max_left ℓ₁ ℓ₂) hℓ₁
  have hy' : y ∈ idealSharpIter J ℓ := idealSharpIter_mono J (le_max_right ℓ₁ ℓ₂) hℓ₂
  exact idealSharpIter_le_idealBoxedSharp (I * J) ℓ
    (idealSharpIter_mul_le I J ℓ (Ideal.mul_mem_mul hx' hy'))

/-- Power containment `(I^#)^n ≤ (I^n)^#` for every `n : ℕ`. -/
theorem idealSharp_pow_le (I : Ideal A) (n : ℕ) :
    idealSharp I ^ n ≤ idealSharp (I ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    exact le_idealSharp ⊤
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono_left ih).trans (idealSharp_mul_le (I ^ n) I)

/-- Iterated power containment `(I^{#_ℓ})^n ≤ (I^n)^{#_ℓ}` for all `ℓ, n : ℕ`. -/
theorem idealSharpIter_pow_le (I : Ideal A) (ℓ n : ℕ) :
    idealSharpIter I ℓ ^ n ≤ idealSharpIter (I ^ n) ℓ := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    exact le_idealSharpIter ⊤ ℓ
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono_left ih).trans (idealSharpIter_mul_le (I ^ n) I ℓ)

/-- Power containment `(I^{⊞})^n ≤ (I^n)^{⊞}` for every `n : ℕ`. -/
theorem idealBoxedSharp_pow_le (I : Ideal A) (n : ℕ) :
    idealBoxedSharp I ^ n ≤ idealBoxedSharp (I ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    exact le_idealBoxedSharp ⊤
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono_left ih).trans (idealBoxedSharp_mul_le (I ^ n) I)

private theorem exists_level_mem_idealSharpIter_pow (I : Ideal A) {k : ℕ} {r : A}
    (hr : r ∈ idealBoxedSharp I ^ k) : ∃ ℓ : ℕ, r ∈ idealSharpIter I ℓ ^ k := by
  induction k generalizing r with
  | zero => exact ⟨0, hr⟩
  | succ k ih =>
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr (fun p hp q hq ↦ ?_) (fun u v hu hv ↦ ?_)
    · obtain ⟨ℓ₁, hℓ₁⟩ := ih hp
      obtain ⟨ℓ₂, hℓ₂⟩ := mem_idealBoxedSharp_iff.mp hq
      refine ⟨max ℓ₁ ℓ₂, ?_⟩
      rw [pow_succ]
      exact Ideal.mul_mem_mul
        (Ideal.pow_right_mono (idealSharpIter_mono I (le_max_left ℓ₁ ℓ₂)) k hℓ₁)
        (idealSharpIter_mono I (le_max_right ℓ₁ ℓ₂) hℓ₂)
    · obtain ⟨ℓ₁, hℓ₁⟩ := hu
      obtain ⟨ℓ₂, hℓ₂⟩ := hv
      exact ⟨max ℓ₁ ℓ₂, (idealSharpIter I (max ℓ₁ ℓ₂) ^ (k + 1)).add_mem
        (Ideal.pow_right_mono (idealSharpIter_mono I (le_max_left ℓ₁ ℓ₂)) (k + 1) hℓ₁)
        (Ideal.pow_right_mono (idealSharpIter_mono I (le_max_right ℓ₁ ℓ₂)) (k + 1) hℓ₂)⟩

private lemma list_sum_mem_ideal {J : Ideal A} (s : List A) (hs : ∀ b ∈ s, b ∈ J) :
    s.sum ∈ J := by
  induction s with
  | nil => simp
  | cons b t ih =>
    rw [List.sum_cons]
    exact J.add_mem (hs b List.mem_cons_self)
      (ih fun c hc ↦ hs c (List.mem_cons_of_mem b hc))

/-- Applying `idealSharp` to `idealBoxedSharp I` leaves it unchanged: `(I^{⊞})^# = I^{⊞}`. -/
theorem idealSharp_idealBoxedSharp (I : Ideal A) :
    idealSharp (idealBoxedSharp I) = idealBoxedSharp I := by
  refine le_antisymm (fun x hx ↦ ?_) (le_idealSharp _)
  rw [mem_idealSharp_iff_exists_list_sum] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  choose exps hexps_pos hexps_mem using fun b (hb : b ∈ s) ↦ mem_idealSharpSet_iff.mp (hs b hb)
  let n : ℕ := (s.attach.map fun b ↦ exps b.1 b.2).prod
  have hn_pos : 1 ≤ n := by
    have hprod : ∀ l : List ℕ, (∀ m ∈ l, 1 ≤ m) → 1 ≤ l.prod := fun l hl ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.prod_cons]
        exact Nat.mul_pos (hl a List.mem_cons_self)
          (ih fun m hm ↦ hl m (List.mem_cons_of_mem a hm))
    refine hprod _ fun m hm ↦ ?_
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
    exact hexps_pos b.1 b.2
  have hpow_n : ∀ b (hb : b ∈ s), b ^ n ∈ idealBoxedSharp I ^ n := fun b hb ↦ by
    have hdvd : exps b hb ∣ n := by
      refine List.dvd_prod ?_
      rw [List.mem_map]
      exact ⟨⟨b, hb⟩, List.mem_attach s ⟨b, hb⟩, rfl⟩
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, pow_mul, pow_mul]
    exact Ideal.pow_mem_pow (hexps_mem b hb) q
  have hterm_level : ∀ b (hb : b ∈ s),
      ∃ ℓ : ℕ, b ^ n ∈ idealSharpIter I ℓ ^ n := fun b hb ↦
    exists_level_mem_idealSharpIter_pow I (hpow_n b hb)
  choose lvls hlvls using hterm_level
  let L : ℕ := (s.attach.map fun b ↦ lvls b.1 b.2).foldr max 0
  have hle_L : ∀ b (hb : b ∈ s), lvls b hb ≤ L := fun b hb ↦ by
    have hmemL : lvls b hb ∈ s.attach.map fun b ↦ lvls b.1 b.2 :=
      List.mem_map.mpr ⟨⟨b, hb⟩, List.mem_attach s ⟨b, hb⟩, rfl⟩
    have hfold : ∀ (l : List ℕ) (m : ℕ), m ∈ l → m ≤ l.foldr max 0 := fun l m hm ↦ by
      induction l with
      | nil => contradiction
      | cons a t ih =>
        rw [List.foldr_cons]
        rcases List.mem_cons.mp hm with rfl | hmt
        · exact le_max_left _ _
        · exact (ih hmt).trans (le_max_right _ _)
    exact hfold _ _ hmemL
  refine list_sum_mem_ideal s fun b hb ↦ ?_
  refine idealSharpIter_le_idealBoxedSharp I (L + 1) ?_
  rw [idealSharpIter_succ]
  refine mem_idealSharp_of_pow_mem hn_pos ?_
  exact Ideal.pow_right_mono (idealSharpIter_mono I (hle_L b hb)) n (hlvls b hb)

/-- The set `idealNaturalClosureSet I = {x | ∃ n ≥ 1, x ^ n ∈ (I ^ n)^{⊞}}` is closed under
addition, `0`, and scalar multiplication, hence forms an ideal of `A`. -/
theorem isIdeal_idealNaturalClosureSet (I : Ideal A) :
    (0 : A) ∈ idealNaturalClosureSet I ∧
      (∀ {x y : A}, x ∈ idealNaturalClosureSet I → y ∈ idealNaturalClosureSet I →
        x + y ∈ idealNaturalClosureSet I) ∧
      (∀ (r : A) {x : A}, x ∈ idealNaturalClosureSet I → r * x ∈ idealNaturalClosureSet I) := by
  refine ⟨mem_idealNaturalClosureSet_iff.mpr ⟨1, le_rfl, by simp⟩,
    fun {x y} hx hy ↦ ?_, fun r {x} hx ↦ ?_⟩
  · obtain ⟨n₁, hn₁, hx_mem⟩ := mem_idealNaturalClosureSet_iff.mp hx
    obtain ⟨n₂, hn₂, hy_mem⟩ := mem_idealNaturalClosureSet_iff.mp hy
    let n := n₁ * n₂
    have hn_pos : 1 ≤ n := Nat.mul_pos hn₁ hn₂
    have hxn : x ^ n ∈ idealBoxedSharp (I ^ n) := by
      rw [show n = n₁ * n₂ from rfl, pow_mul, pow_mul]
      exact idealBoxedSharp_pow_le (I ^ n₁) n₂ (Ideal.pow_mem_pow hx_mem n₂)
    have hyn : y ^ n ∈ idealBoxedSharp (I ^ n) := by
      rw [show n = n₂ * n₁ from Nat.mul_comm n₁ n₂, pow_mul, pow_mul]
      exact idealBoxedSharp_pow_le (I ^ n₂) n₁ (Ideal.pow_mem_pow hy_mem n₁)
    rw [mem_idealNaturalClosureSet_iff]
    refine ⟨n, hn_pos, ?_⟩
    have hxy_mem : ∀ i : ℕ, i ≤ n →
        x ^ i * y ^ (n - i) ∈ idealBoxedSharp (I ^ n) := fun i hi ↦ by
      rw [← idealSharp_idealBoxedSharp (I ^ n)]
      refine mem_idealSharp_of_pow_mem hn_pos ?_
      rw [mul_pow]
      have hxpow : (x ^ i) ^ n ∈ idealBoxedSharp (I ^ n) ^ i := by
        rw [show (x ^ i) ^ n = (x ^ n) ^ i by ring]
        exact Ideal.pow_mem_pow hxn i
      have hypow : (y ^ (n - i)) ^ n ∈ idealBoxedSharp (I ^ n) ^ (n - i) := by
        rw [show (y ^ (n - i)) ^ n = (y ^ n) ^ (n - i) by ring]
        exact Ideal.pow_mem_pow hyn (n - i)
      have hmul := Ideal.mul_mem_mul hxpow hypow
      rwa [← pow_add, Nat.add_sub_cancel' hi] at hmul
    rw [add_pow]
    refine (idealBoxedSharp (I ^ n)).sum_mem fun i hi ↦ ?_
    exact (idealBoxedSharp (I ^ n)).mul_mem_right _
      (hxy_mem i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  · obtain ⟨n, hn, hx_mem⟩ := mem_idealNaturalClosureSet_iff.mp hx
    rw [mem_idealNaturalClosureSet_iff]
    refine ⟨n, hn, ?_⟩
    rw [mul_pow]
    exact (idealBoxedSharp (I ^ n)).mul_mem_left (r ^ n) hx_mem

/-- The natural closure `I^♮` of an ideal `I`, bundled as an `Ideal A`. -/
def idealNaturalClosure (I : Ideal A) : Ideal A where
  carrier := idealNaturalClosureSet I
  zero_mem' := (isIdeal_idealNaturalClosureSet I).1
  add_mem' hx hy := (isIdeal_idealNaturalClosureSet I).2.1 hx hy
  smul_mem' r _ hx := (isIdeal_idealNaturalClosureSet I).2.2 r hx

/-- Definitional unfolding of the carrier of `idealNaturalClosure`. -/
theorem coe_idealNaturalClosure (I : Ideal A) :
    (idealNaturalClosure I : Set A) = idealNaturalClosureSet I := by rfl

/-- Membership characterization for `idealNaturalClosure`. -/
@[simp, grind =]
theorem mem_idealNaturalClosure_iff {I : Ideal A} {x : A} :
    x ∈ idealNaturalClosure I ↔ ∃ n : ℕ, 1 ≤ n ∧ x ^ n ∈ idealBoxedSharp (I ^ n) := by
  rw [← SetLike.mem_coe, coe_idealNaturalClosure, mem_idealNaturalClosureSet_iff]

/-- Every ideal `I` is contained in `idealNaturalClosure I`. -/
theorem le_idealNaturalClosure (I : Ideal A) : I ≤ idealNaturalClosure I := fun _ hx ↦
  mem_idealNaturalClosure_iff.mpr ⟨1, le_rfl, by simpa only [pow_one] using le_idealBoxedSharp I hx⟩

/-- `idealNaturalClosure` is monotone under ideal inclusion. -/
theorem idealNaturalClosure_mono {I J : Ideal A} (hIJ : I ≤ J) :
    idealNaturalClosure I ≤ idealNaturalClosure J := fun _ hx ↦ by
  obtain ⟨n, hn, hxn⟩ := mem_idealNaturalClosure_iff.mp hx
  exact mem_idealNaturalClosure_iff.mpr
    ⟨n, hn, idealBoxedSharp_mono (Ideal.pow_right_mono hIJ n) hxn⟩

/-- Idempotence of `idealBoxedSharp`: `(I^{⊞})^{⊞} = I^{⊞}`. -/
theorem idealBoxedSharp_idem (I : Ideal A) :
    idealBoxedSharp I = idealBoxedSharp (idealBoxedSharp I) := by
  refine le_antisymm (le_idealBoxedSharp _) (fun x hx ↦ ?_)
  obtain ⟨ℓ, _, hℓ⟩ := mem_idealBoxedSharp_iff_pos.mp hx
  have hiter : ∀ m : ℕ, idealSharpIter (idealBoxedSharp I) m = idealBoxedSharp I := fun m ↦ by
    induction m with
    | zero => rw [idealSharpIter_zero]
    | succ m ih => rw [idealSharpIter_succ, ih, idealSharp_idealBoxedSharp]
  rwa [hiter ℓ] at hℓ

/-- `idealBoxedSharp` is a closure operation on `Ideal A`. -/
theorem isClosureOperation_idealBoxedSharp :
    IsClosureOperation (idealBoxedSharp : Ideal A → Ideal A) :=
  ⟨le_idealBoxedSharp, fun _ _ h ↦ idealBoxedSharp_mono h, idealBoxedSharp_idem⟩

/-- `idealBoxedSharp` bundled as a `ClosureOperator (Ideal A)`. -/
def idealBoxedSharpOperator : ClosureOperator (Ideal A) :=
  isClosureOperation_idealBoxedSharp.toClosureOperator

/-- Evaluation of `idealBoxedSharpOperator`. -/
@[simp, grind =]
lemma idealBoxedSharpOperator_apply (I : Ideal A) :
    idealBoxedSharpOperator I = idealBoxedSharp I :=
  IsClosureOperation.toClosureOperator_apply isClosureOperation_idealBoxedSharp I

/-- `idealBoxedSharp I` is root closed in `A`. -/
theorem isRootClosedIdeal_idealBoxedSharp (I : Ideal A) :
    IsRootClosedIdeal (idealBoxedSharp I) := by
  rw [isRootClosedIdeal_iff]
  intro x n hn hx
  rw [← idealSharp_idealBoxedSharp I]
  exact mem_idealSharp_of_pow_mem hn hx

/-- If `J` is root closed in `A`, then `idealSharpIter J ℓ = J` for all `ℓ : ℕ`. -/
private theorem idealSharpIter_eq_self_of_isRootClosedIdeal {J : Ideal A}
    (hJ : IsRootClosedIdeal J) (ℓ : ℕ) : idealSharpIter J ℓ = J := by
  induction ℓ with
  | zero => rw [idealSharpIter_zero]
  | succ ℓ ih =>
    rw [idealSharpIter_succ, ih]
    refine le_antisymm ?_ (le_idealSharp J)
    rw [idealSharp_def, Ideal.span_le]
    intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_idealSharpSet_iff.mp hx
    exact (isRootClosedIdeal_iff.mp hJ) hn hxn

/-- `idealBoxedSharp I` equals `idealRootClosure I`, the smallest root-closed ideal containing
`I`. -/
theorem idealBoxedSharp_eq_idealRootClosure (I : Ideal A) :
    idealBoxedSharp I = idealRootClosure I := by
  rw [idealRootClosure_def]
  refine le_antisymm ?_ (sInf_le ⟨le_idealBoxedSharp I, isRootClosedIdeal_idealBoxedSharp I⟩)
  refine le_sInf fun J ⟨hIJ, hJ⟩ x hx ↦ ?_
  obtain ⟨ℓ, hℓ⟩ := mem_idealBoxedSharp_iff.mp hx
  have hle := idealSharpIter_mono_ideal hIJ ℓ hℓ
  rwa [idealSharpIter_eq_self_of_isRootClosedIdeal hJ ℓ] at hle

/-- An ideal `I` is root closed in `A` if and only if `idealBoxedSharp I = I`. -/
theorem isRootClosedIdeal_iff_idealBoxedSharp_eq {I : Ideal A} :
    IsRootClosedIdeal I ↔ idealBoxedSharp I = I := by
  refine ⟨fun hI ↦ le_antisymm ?_ (le_idealBoxedSharp I),
    fun heq ↦ heq ▸ isRootClosedIdeal_idealBoxedSharp I⟩
  rw [idealBoxedSharp_eq_idealRootClosure, idealRootClosure_def]
  exact sInf_le ⟨le_rfl, hI⟩

/-- Multiplicative containment `I^♮ * J^♮ ≤ (I * J)^♮`. -/
theorem idealNaturalClosure_mul_le (I J : Ideal A) :
    idealNaturalClosure I * idealNaturalClosure J ≤ idealNaturalClosure (I * J) := by
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨n₁, hn₁, hx'⟩ := mem_idealNaturalClosure_iff.mp hx
  obtain ⟨n₂, hn₂, hy'⟩ := mem_idealNaturalClosure_iff.mp hy
  rw [mem_idealNaturalClosure_iff]
  refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
  rw [mul_pow, mul_pow]
  have hx'' : x ^ (n₁ * n₂) ∈ idealBoxedSharp (I ^ (n₁ * n₂)) := by
    rw [pow_mul, pow_mul]
    exact idealBoxedSharp_pow_le (I ^ n₁) n₂ (Ideal.pow_mem_pow hx' n₂)
  have hy'' : y ^ (n₁ * n₂) ∈ idealBoxedSharp (J ^ (n₁ * n₂)) := by
    rw [mul_comm n₁ n₂, pow_mul, pow_mul]
    exact idealBoxedSharp_pow_le (J ^ n₂) n₁ (Ideal.pow_mem_pow hy' n₁)
  exact idealBoxedSharp_mul_le _ _ (Ideal.mul_mem_mul hx'' hy'')

/-- Power containment `(I^♮)^n ≤ (I^n)^♮` for every `n : ℕ`. -/
theorem idealNaturalClosure_pow_le (I : Ideal A) (n : ℕ) :
    idealNaturalClosure I ^ n ≤ idealNaturalClosure (I ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    exact le_idealNaturalClosure ⊤
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono_left ih).trans (idealNaturalClosure_mul_le (I ^ n) I)

/-- Applying `idealSharp` to `idealNaturalClosure I` leaves it unchanged: `(I^♮)^# = I^♮`. -/
theorem idealSharp_idealNaturalClosure (I : Ideal A) :
    idealSharp (idealNaturalClosure I) = idealNaturalClosure I := by
  refine le_antisymm ?_ (le_idealSharp _)
  rw [idealSharp_def, Ideal.span_le]
  intro x hx
  obtain ⟨n₁, hn₁, hx₁⟩ := mem_idealSharpSet_iff.mp hx
  obtain ⟨n₂, hn₂, hx₂⟩ := mem_idealNaturalClosure_iff.mp (idealNaturalClosure_pow_le I n₁ hx₁)
  rw [SetLike.mem_coe, mem_idealNaturalClosure_iff]
  refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
  simpa only [pow_mul] using hx₂

/-- Iterated `idealSharpIter` leaves `idealNaturalClosure I` unchanged. -/
theorem idealSharpIter_idealNaturalClosure (I : Ideal A) (ℓ : ℕ) :
    idealSharpIter (idealNaturalClosure I) ℓ = idealNaturalClosure I := by
  induction ℓ with
  | zero => rw [idealSharpIter_zero]
  | succ ℓ ih => rw [idealSharpIter_succ, ih, idealSharp_idealNaturalClosure]

/-- Applying `idealBoxedSharp` to `idealNaturalClosure I` leaves it unchanged:
`(I^♮)^{⊞} = I^♮`. -/
theorem idealBoxedSharp_idealNaturalClosure (I : Ideal A) :
    idealBoxedSharp (idealNaturalClosure I) = idealNaturalClosure I := by
  refine le_antisymm (fun x hx ↦ ?_) (le_idealBoxedSharp _)
  obtain ⟨ℓ, hℓ⟩ := mem_idealBoxedSharp_iff.mp hx
  rwa [idealSharpIter_idealNaturalClosure] at hℓ

/-- Idempotence of `idealNaturalClosure`: `(I^♮)^♮ = I^♮`. -/
theorem idealNaturalClosure_idem (I : Ideal A) :
    idealNaturalClosure I = idealNaturalClosure (idealNaturalClosure I) := by
  refine le_antisymm (le_idealNaturalClosure _) (fun x hx ↦ ?_)
  obtain ⟨n₁, hn₁, hx₁⟩ := mem_idealNaturalClosure_iff.mp hx
  have hle : idealBoxedSharp (idealNaturalClosure I ^ n₁) ≤
      idealBoxedSharp (idealNaturalClosure (I ^ n₁)) :=
    idealBoxedSharp_mono (idealNaturalClosure_pow_le I n₁)
  have hx' : x ^ n₁ ∈ idealNaturalClosure (I ^ n₁) := by
    rw [← idealBoxedSharp_idealNaturalClosure (I ^ n₁)]
    exact hle hx₁
  obtain ⟨n₂, hn₂, hx''⟩ := mem_idealNaturalClosure_iff.mp hx'
  rw [mem_idealNaturalClosure_iff]
  refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
  simpa only [pow_mul] using hx''

/-- `idealNaturalClosure` is a closure operation on `Ideal A`. -/
theorem isClosureOperation_idealNaturalClosure :
    IsClosureOperation (idealNaturalClosure : Ideal A → Ideal A) :=
  ⟨le_idealNaturalClosure, fun _ _ h ↦ idealNaturalClosure_mono h, idealNaturalClosure_idem⟩

/-- `idealNaturalClosure` bundled as a `ClosureOperator (Ideal A)`. -/
def idealNaturalClosureOperator : ClosureOperator (Ideal A) :=
  isClosureOperation_idealNaturalClosure.toClosureOperator

/-- Evaluation of `idealNaturalClosureOperator`. -/
@[simp, grind =]
lemma idealNaturalClosureOperator_apply (I : Ideal A) :
    idealNaturalClosureOperator I = idealNaturalClosure I :=
  IsClosureOperation.toClosureOperator_apply isClosureOperation_idealNaturalClosure I

/-- `idealBoxedSharp I` is contained in `idealNaturalClosure I`. -/
theorem idealBoxedSharp_le_idealNaturalClosure (I : Ideal A) :
    idealBoxedSharp I ≤ idealNaturalClosure I := fun _ hx ↦
  mem_idealNaturalClosure_iff.mpr ⟨1, le_rfl, by simpa only [pow_one] using hx⟩

/-- `idealSharp I` is contained in `I.integralClosureIdeal`. -/
theorem idealSharp_le_integralClosureIdeal (I : Ideal A) :
    idealSharp I ≤ I.integralClosureIdeal := by
  rw [idealSharp_def, Ideal.span_le]
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_idealSharpSet_iff.mp hx
  exact Ideal.pow_mem_pow_imp_mem_integralClosureIdeal hn hxn

/-- `idealSharpIter I ℓ` is contained in `I.integralClosureIdeal` for every `ℓ : ℕ`. -/
theorem idealSharpIter_le_integralClosureIdeal (I : Ideal A) (ℓ : ℕ) :
    idealSharpIter I ℓ ≤ I.integralClosureIdeal := by
  induction ℓ with
  | zero =>
    rw [idealSharpIter_zero]
    exact Ideal.le_integralClosureIdeal I
  | succ ℓ ih =>
    rw [idealSharpIter_succ]
    refine (idealSharp_mono ih).trans ?_
    refine (idealSharp_le_integralClosureIdeal _).trans ?_
    rw [Ideal.integralClosureIdeal_idem]

/-- `idealBoxedSharp I` is contained in `I.integralClosureIdeal`. -/
theorem idealBoxedSharp_le_integralClosureIdeal (I : Ideal A) :
    idealBoxedSharp I ≤ I.integralClosureIdeal := by
  intro x hx
  obtain ⟨ℓ, hℓ⟩ := mem_idealBoxedSharp_iff.mp hx
  exact idealSharpIter_le_integralClosureIdeal I ℓ hℓ

/-- `idealNaturalClosure I` is contained in `I.integralClosureIdeal`. -/
theorem idealNaturalClosure_le_integralClosureIdeal (I : Ideal A) :
    idealNaturalClosure I ≤ I.integralClosureIdeal := by
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_idealNaturalClosure_iff.mp hx
  exact Ideal.mem_integralClosureIdeal_of_pow_mem_integralClosureIdeal_pow hn
    (idealBoxedSharp_le_integralClosureIdeal (I ^ n) hxn)

/-- The containment chain `I ≤ I^# ≤ I^{⊞} ≤ I^♮ ≤ \overline{I}` holds for every ideal `I`. -/
theorem containment_chain (I : Ideal A) :
    I ≤ idealSharp I ∧ idealSharp I ≤ idealBoxedSharp I ∧
      idealBoxedSharp I ≤ idealNaturalClosure I ∧
      idealNaturalClosure I ≤ I.integralClosureIdeal :=
  ⟨le_idealSharp I, idealSharp_le_idealBoxedSharp I,
    idealBoxedSharp_le_idealNaturalClosure I, idealNaturalClosure_le_integralClosureIdeal I⟩

/-- For a monomial ideal over a field, `\overline{I} ≤ I^#`. -/
theorem integralClosureIdeal_le_idealSharp_of_isMonomialIdeal {ι k : Type*} [Field k]
    {I : Ideal (MvPolynomial ι k)} (hI : MvPolynomial.IsMonomialIdeal I) :
    I.integralClosureIdeal ≤ idealSharp I := by
  rw [hI.integralClosureIdeal_eq_span_field, idealSharp_def]
  exact Ideal.span_mono fun m ⟨_, _, n, hn, hm⟩ ↦ mem_idealSharpSet_iff.mpr ⟨n, hn, hm⟩

/-- For a monomial ideal over a field, the closures `I^#`, `I^{⊞}`, `I^♮`, and
`I.integralClosureIdeal` all coincide. -/
theorem monomial_closures_eq {ι k : Type*} [Field k] {I : Ideal (MvPolynomial ι k)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    idealSharp I = I.integralClosureIdeal ∧ idealBoxedSharp I = I.integralClosureIdeal ∧
      idealNaturalClosure I = I.integralClosureIdeal := by
  have h1 : idealSharp I = I.integralClosureIdeal :=
    le_antisymm (idealSharp_le_integralClosureIdeal I)
      (integralClosureIdeal_le_idealSharp_of_isMonomialIdeal hI)
  have h2 : idealBoxedSharp I = I.integralClosureIdeal :=
    le_antisymm (idealBoxedSharp_le_integralClosureIdeal I)
      (h1 ▸ idealSharp_le_idealBoxedSharp I)
  have h3 : idealNaturalClosure I = I.integralClosureIdeal :=
    le_antisymm (idealNaturalClosure_le_integralClosureIdeal I)
      (h2 ▸ idealBoxedSharp_le_idealNaturalClosure I)
  exact ⟨h1, h2, h3⟩

section Functoriality

variable {B : Type*} [CommRing B] (φ : A →+* B)

/-- Persistence of `idealSharp` under a ring homomorphism `φ : A →+* B`:
`(I^#).map φ ≤ (I.map φ)^#`. -/
theorem idealSharp_map_le (I : Ideal A) :
    (idealSharp I).map φ ≤ idealSharp (I.map φ) := by
  rw [Ideal.map_le_iff_le_comap, idealSharp_def, Ideal.span_le]
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_idealSharpSet_iff.mp hx
  rw [SetLike.mem_coe, Ideal.mem_comap]
  refine mem_idealSharp_of_pow_mem hn ?_
  rw [← map_pow, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem φ hxn

/-- Persistence of `idealSharpIter` under `φ : A →+* B`:
`(I^{#_ℓ}).map φ ≤ (I.map φ)^{#_ℓ}`. -/
theorem idealSharpIter_map_le (I : Ideal A) (ℓ : ℕ) :
    (idealSharpIter I ℓ).map φ ≤ idealSharpIter (I.map φ) ℓ := by
  induction ℓ with
  | zero => rw [idealSharpIter_zero, idealSharpIter_zero]
  | succ ℓ ih =>
    rw [idealSharpIter_succ, idealSharpIter_succ]
    exact (idealSharp_map_le φ _).trans (idealSharp_mono ih)

/-- Persistence of `idealBoxedSharp` under `φ : A →+* B`:
`(I^{⊞}).map φ ≤ (I.map φ)^{⊞}`. -/
theorem idealBoxedSharp_map_le (I : Ideal A) :
    (idealBoxedSharp I).map φ ≤ idealBoxedSharp (I.map φ) := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  obtain ⟨ℓ, hℓ⟩ := mem_idealBoxedSharp_iff.mp hx
  rw [Ideal.mem_comap]
  exact idealSharpIter_le_idealBoxedSharp (I.map φ) ℓ
    (idealSharpIter_map_le φ I ℓ (Ideal.mem_map_of_mem φ hℓ))

/-- Persistence of `idealNaturalClosure` under `φ : A →+* B`:
`(I^♮).map φ ≤ (I.map φ)^♮`. -/
theorem idealNaturalClosure_map_le (I : Ideal A) :
    (idealNaturalClosure I).map φ ≤ idealNaturalClosure (I.map φ) := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_idealNaturalClosure_iff.mp hx
  rw [Ideal.mem_comap, mem_idealNaturalClosure_iff]
  refine ⟨n, hn, ?_⟩
  rw [← map_pow, ← Ideal.map_pow]
  exact idealBoxedSharp_map_le φ (I ^ n) (Ideal.mem_map_of_mem φ hxn)

end Functoriality

section Localization

variable (S : Submonoid A) {Aₛ : Type*} [CommRing Aₛ] [Algebra A Aₛ] [IsLocalization S Aₛ]

include S in
/-- Localization commutes with `idealSharp`: `S⁻¹(I^#) = (S⁻¹I)^#`. -/
theorem map_idealSharp_localization (I : Ideal A) :
    (idealSharp I).map (algebraMap A Aₛ) = idealSharp (I.map (algebraMap A Aₛ)) := by
  refine le_antisymm (idealSharp_map_le (algebraMap A Aₛ) I) ?_
  rw [idealSharp_def, Ideal.span_le]
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_idealSharpSet_iff.mp hx
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S x
  rw [← IsLocalization.mk'_pow, ← Ideal.map_pow,
    IsLocalization.mk'_mem_map_algebraMap_iff S] at hxn
  obtain ⟨u, hu, hua⟩ := hxn
  have hua_pow : (u * a) ^ n ∈ I ^ n := by
    rw [mul_pow, show u ^ n = u ^ (n - 1) * u from by rw [← pow_succ, Nat.sub_add_cancel hn],
      mul_assoc]
    exact (I ^ n).mul_mem_left (u ^ (n - 1)) hua
  have hmem_map : algebraMap A Aₛ (u * a) ∈ (idealSharp I).map (algebraMap A Aₛ) :=
    Ideal.mem_map_of_mem _ (mem_idealSharp_of_pow_mem hn hua_pow)
  obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units Aₛ (⟨u, hu⟩ * s))
  have hmul_eq : IsLocalization.mk' Aₛ a s = inv * algebraMap A Aₛ (u * a) := by
    calc IsLocalization.mk' Aₛ a s
        = (inv * algebraMap A Aₛ ↑(⟨u, hu⟩ * s)) * IsLocalization.mk' Aₛ a s := by
            rw [mul_comm inv, hinv, one_mul]
      _ = inv * (algebraMap A Aₛ u * (algebraMap A Aₛ s * IsLocalization.mk' Aₛ a s)) := by
            simp only [Submonoid.coe_mul, map_mul, mul_assoc]
      _ = inv * algebraMap A Aₛ (u * a) := by
            rw [mul_comm (algebraMap A Aₛ (s : A)), IsLocalization.mk'_spec, ← map_mul]
  rw [SetLike.mem_coe, hmul_eq]
  exact ((idealSharp I).map (algebraMap A Aₛ)).mul_mem_left _ hmem_map

include S in
/-- Localization commutes with `idealSharpIter` for all `ℓ : ℕ`:
`S⁻¹(I^{#_ℓ}) = (S⁻¹I)^{#_ℓ}`. -/
theorem map_idealSharpIter_localization (I : Ideal A) (ℓ : ℕ) :
    (idealSharpIter I ℓ).map (algebraMap A Aₛ) = idealSharpIter (I.map (algebraMap A Aₛ)) ℓ := by
  induction ℓ with
  | zero => rw [idealSharpIter_zero, idealSharpIter_zero]
  | succ ℓ ih =>
    rw [idealSharpIter_succ, idealSharpIter_succ,
      map_idealSharp_localization (Aₛ := Aₛ) S (idealSharpIter I ℓ), ih]

include S in
/-- Localization commutes with `idealBoxedSharp`: `S⁻¹(I^{⊞}) = (S⁻¹I)^{⊞}`. -/
theorem map_idealBoxedSharp_localization (I : Ideal A) :
    (idealBoxedSharp I).map (algebraMap A Aₛ) = idealBoxedSharp (I.map (algebraMap A Aₛ)) := by
  refine le_antisymm (idealBoxedSharp_map_le (algebraMap A Aₛ) I) fun x hx ↦ ?_
  obtain ⟨ℓ, hℓ⟩ := mem_idealBoxedSharp_iff.mp hx
  rw [← map_idealSharpIter_localization (Aₛ := Aₛ) S I ℓ] at hℓ
  exact Ideal.map_mono (idealSharpIter_le_idealBoxedSharp I ℓ) hℓ

include S in
/-- Localization commutes with `idealNaturalClosure`: `S⁻¹(I^♮) = (S⁻¹I)^♮`. -/
theorem map_idealNaturalClosure_localization (I : Ideal A) :
    (idealNaturalClosure I).map (algebraMap A Aₛ) =
      idealNaturalClosure (I.map (algebraMap A Aₛ)) := by
  refine le_antisymm (idealNaturalClosure_map_le (algebraMap A Aₛ) I) ?_
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_idealNaturalClosure_iff.mp hx
  rw [← Ideal.map_pow, ← map_idealBoxedSharp_localization (Aₛ := Aₛ) S (I ^ n)] at hxn
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S x
  rw [← IsLocalization.mk'_pow, IsLocalization.mk'_mem_map_algebraMap_iff S] at hxn
  obtain ⟨u, hu, hua⟩ := hxn
  have hua_pow : (u * a) ^ n ∈ idealBoxedSharp (I ^ n) := by
    rw [mul_pow, show u ^ n = u ^ (n - 1) * u from by rw [← pow_succ, Nat.sub_add_cancel hn],
      mul_assoc]
    exact (idealBoxedSharp (I ^ n)).mul_mem_left (u ^ (n - 1)) hua
  have hmem_map : algebraMap A Aₛ (u * a) ∈ (idealNaturalClosure I).map (algebraMap A Aₛ) :=
    Ideal.mem_map_of_mem _ (mem_idealNaturalClosure_iff.mpr ⟨n, hn, hua_pow⟩)
  obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units Aₛ (⟨u, hu⟩ * s))
  have hmul_eq : IsLocalization.mk' Aₛ a s = inv * algebraMap A Aₛ (u * a) := by
    calc IsLocalization.mk' Aₛ a s
        = (inv * algebraMap A Aₛ ↑(⟨u, hu⟩ * s)) * IsLocalization.mk' Aₛ a s := by
            rw [mul_comm inv, hinv, one_mul]
      _ = inv * (algebraMap A Aₛ u * (algebraMap A Aₛ s * IsLocalization.mk' Aₛ a s)) := by
            simp only [Submonoid.coe_mul, map_mul, mul_assoc]
      _ = inv * algebraMap A Aₛ (u * a) := by
            rw [mul_comm (algebraMap A Aₛ (s : A)), IsLocalization.mk'_spec, ← map_mul]
  rw [hmul_eq]
  exact ((idealNaturalClosure I).map (algebraMap A Aₛ)).mul_mem_left _ hmem_map

end Localization

section Colon

private theorem colon_pow_le_pow_colon (I J : Ideal A) (n : ℕ) :
    I.colon (J : Set A) ^ n ≤ (I ^ n).colon (J ^ n : Ideal A) := by
  have hmul_le : I.colon (J : Set A) * J ≤ I :=
    Submodule.mul_le.mpr fun r hr j hj ↦ Submodule.mem_colon.mp hr j hj
  have hpow : I.colon (J : Set A) ^ n * J ^ n ≤ I ^ n := by
    rw [← mul_pow]
    exact Ideal.pow_right_mono hmul_le n
  intro x hx
  rw [Submodule.mem_colon]
  intro k hk
  exact hpow (Ideal.mul_mem_mul hx hk)

/-- Colon containment `(I : J)^# ≤ (I^# : J)`. -/
theorem idealSharp_colon_le (I J : Ideal A) :
    idealSharp (I.colon (J : Set A)) ≤ (idealSharp I).colon (J : Set A) := by
  rw [idealSharp_def, Ideal.span_le]
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_idealSharpSet_iff.mp hx
  rw [SetLike.mem_coe, Submodule.mem_colon]
  intro j hj
  refine mem_idealSharp_of_pow_mem hn ?_
  rw [smul_eq_mul, mul_pow]
  have hx' := colon_pow_le_pow_colon I J n hxn
  exact Submodule.mem_colon.mp hx' (j ^ n) (Ideal.pow_mem_pow hj n)

/-- Iterated colon containment `(I : J)^{#_ℓ} ≤ (I^{#_ℓ} : J)` for every `ℓ : ℕ`. -/
theorem idealSharpIter_colon_le (I J : Ideal A) (ℓ : ℕ) :
    idealSharpIter (I.colon (J : Set A)) ℓ ≤ (idealSharpIter I ℓ).colon (J : Set A) := by
  induction ℓ with
  | zero => rw [idealSharpIter_zero, idealSharpIter_zero]
  | succ ℓ ih =>
    rw [idealSharpIter_succ, idealSharpIter_succ]
    exact (idealSharp_mono ih).trans (idealSharp_colon_le (idealSharpIter I ℓ) J)

/-- Colon containment `(I : J)^{⊞} ≤ (I^{⊞} : J)`. -/
theorem idealBoxedSharp_colon_le (I J : Ideal A) :
    idealBoxedSharp (I.colon (J : Set A)) ≤ (idealBoxedSharp I).colon (J : Set A) := by
  intro x hx
  obtain ⟨ℓ, hℓ⟩ := mem_idealBoxedSharp_iff.mp hx
  have hmem := idealSharpIter_colon_le I J ℓ hℓ
  rw [Submodule.mem_colon] at hmem ⊢
  intro j hj
  exact idealSharpIter_le_idealBoxedSharp I ℓ (hmem j hj)

/-- Colon containment `(I : J)^♮ ≤ (I^♮ : J)`. -/
theorem idealNaturalClosure_colon_le (I J : Ideal A) :
    idealNaturalClosure (I.colon (J : Set A)) ≤ (idealNaturalClosure I).colon (J : Set A) := by
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_idealNaturalClosure_iff.mp hx
  rw [Submodule.mem_colon]
  intro j hj
  rw [mem_idealNaturalClosure_iff]
  refine ⟨n, hn, ?_⟩
  rw [smul_eq_mul, mul_pow]
  have hx' := idealBoxedSharp_colon_le (I ^ n) (J ^ n)
    (idealBoxedSharp_mono (colon_pow_le_pow_colon I J n) hxn)
  exact Submodule.mem_colon.mp hx' (j ^ n) (Ideal.pow_mem_pow hj n)

end Colon

end Section2ClosureProperties

end Papers.arxiv_2210_11979
