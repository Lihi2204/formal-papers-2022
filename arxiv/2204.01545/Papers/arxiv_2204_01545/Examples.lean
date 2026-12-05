module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Vincenzo Pallozzi
   Lavorante, "A General Construction of Permutation Polynomials of $\Bbb F_{q^2}$",
   arXiv:2204.01545, https://arxiv.org/abs/2204.01545. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01545.CosetCounting
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Additional Examples and Parameter Enumeration (Section 5)

Formalization of Section 5 of Hou and Pallozzi Lavorante, *A General Construction of Permutation
Polynomials of $\mathbb{F}_{q^2}$*, under standard Lean axioms:

1. **Example 5.1 (`isPermutation_example5_1`)**: the $d = 1, \tau_0 = 0$ self-dual specialization
   $X^r h(X^{q - 1})$ with $\gcd(r, q - 1) = 1$, $\gcd(r - t_0, q + 1) = 1$, and
   $h \in \mathcal{L}_0(t_0, 0; \lambda_0)$.
2. **Example 5.2 (`isPermutation_example5_2`, `example5_2_paramSet`,
   `mem_cosetPolyClass_example5_2_explicit`, `isPermutation_example5_2_explicit`)**: the $d = 1$
   split-self-dual family $h \in \mathcal{L}_0(t_0, \tau_0; 1)$ and explicit construction
   $h(X) = 1 + X^2 + X^{(q + 1) / 2}(a^q + a X^2)$ for odd $q \ge 5$ and $a \in \mathcal{A}$.
3. **Lemma 5.3 (`natCard_example5_2_paramSet`,
   `natCard_example5_2_paramSet_of_mod_four_eq_three`)**: exact cardinality $(q^2 - 1) / 4$
   ($q \equiv 3 \pmod{4}$) and $(q^2 - 9) / 4$ ($q \equiv 1 \pmod{4}$) of $\mathcal{A}$.
4. **Example 5.4 (`example5_4_modPoly`, `F47Sq`, `isPrimitiveRoot_ε_six`, `ε`,
   `example5_4_τ`, `example5_4_π`, `example5_4_L_mem_cosetPolyClass`,
   `cosetCoeffMatrix_example5_4_eq`, `algCoeffMatrix_example5_4_eq`,
   `isPermutation_example5_4`)**: complete verification over $\mathbb{F}_{47^2} \cong
   \mathbb{F}_{47}[X] / (X^2 + X + 13)$ at $d = 6, r = 3$.
-/

@[expose] public section

namespace Papers.arxiv_2204_01545

open Finset Polynomial FiniteField

/-! ### 1. Example 5.1 (`d = 1, τ₀ = 0`) -/

section Example51

private lemma coeff_finset_sum_ex {E ι : Type*} [Semiring E] (s : Finset ι) (f : ι → E[X])
    (j : ℕ) : (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ih => simp [Finset.sum_insert ha]

private lemma algOutputPoly_one_zero_eq {E : Type*} [Field E] {q : ℕ} {h : E[X]}
    (hdeg : h.natDegree < q + 1) : algOutputPoly q 1 1 (fun _ ↦ 0) (fun _ ↦ h) = h := by
  ext n
  rw [algOutputPoly_def, cosetIndexPoly_def, coeff_finset_sum_ex]
  simp only [Nat.div_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    coeff_monomial, Finsupp.single_apply, algCoeffMatrix_apply, Nat.cast_one, inv_one, one_mul,
    pow_zero, CharP.cast_eq_zero, neg_zero, zpow_zero, mul_one, mul_zero]
  by_cases hn : n < q + 1
  · rw [Finset.sum_eq_single ⟨n, by omega⟩]
    · simp
    · intro i _ hne
      rw [ite_eq_right_iff]; intro hi; simp only [Fin.val_zero, zero_mul, add_zero] at hi
      exact (hne (Fin.ext hi)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero (fun i _ ↦ ite_eq_right (by have := i.2; omega)),
      coeff_eq_zero_of_natDegree_lt (by omega)]

/-- **Example 5.1**: for $|E| = q^2$, $\sigma(a) = a^q$, $\gcd(r, q - 1) = 1$, $0 \le t_0 < q + 1$,
$\gcd(r - t_0, q + 1) = 1$, and $h \in \mathcal{L}_0(t_0, 0; \lambda_0)$, the polynomial
$X^r h(X^{q - 1})$ permutes $E$. -/
theorem isPermutation_example5_1 {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {r : ℕ} (hr : 0 < r) (hcop_r : Nat.Coprime r (q - 1))
    {t₀ : ℕ} (ht₀ : t₀ < q + 1)
    (hcop_e : Int.gcd ((r : ℤ) - (t₀ : ℤ)) (q + 1) = 1)
    {lam₀ : E} {h : E[X]} (hh : h ∈ cosetPolyClass q 1 1 σ 0 t₀ 0 lam₀) :
    (X ^ r * h.comp (X ^ (q - 1))).IsPermutation := by
  rcases hh with ⟨_, _, hh0⟩
  rw [ite_eq_left rfl] at hh0
  rcases hh0 with ⟨hh_ne, hh_deg, hh_rev, hh_cop⟩
  have hlam₀_ne : lam₀ ≠ 0 := fun h0 ↦ by
    rw [h0, C_0, zero_mul] at hh_rev
    have hc := congrArg (fun p : E[X] ↦ p.coeff 0) hh_rev
    rw [coeff_mapReverse, ite_eq_left (Nat.zero_le _), Nat.sub_zero, coeff_zero] at hc
    exact leadingCoeff_ne_zero.mpr hh_ne ((map_eq_zero_iff σ σ.injective).mp hc)
  have hlam₀_pow : lam₀ ^ (q + 1) = 1 := by
    rw [pow_succ, mul_comm, ← hσ]
    exact Polynomial.IsConjSelfDual.norm_unit_eq_one
      (isQuadraticInvolution_of_apply_eq_pow' hq hσ).involutive hh_ne hlam₀_ne hh_rev
  have hlam_mem : ∀ k : ZMod 1, lam₀ ∈ cosetOfUnity (q + 1) 1 (1 : E) 0 := fun _ ↦ by
    rw [mem_cosetOfUnity_iff, Nat.div_one, ZMod.val_zero, pow_zero]; exact ⟨hlam₀_pow, hlam₀_pow⟩
  have hL_all : ∀ k : ZMod 1, h ∈ cosetPolyClass q 1 1 σ k t₀ 0 lam₀ := fun k ↦ by
    rw [Subsingleton.elim k 0]; refine ⟨by omega, Or.inl rfl, ?_⟩
    rw [ite_eq_left rfl]; exact ⟨hh_ne, hh_deg, hh_rev, hh_cop⟩
  have hcop_all : ∀ k : ZMod 1,
      Int.gcd ((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - (t₀ : ℤ) + ((0 : ℕ) : ℤ)) ((q + 1) / 1) = 1 :=
    fun _ ↦ by simpa [Nat.div_one] using hcop_e
  have hbij : Function.Bijective
      (fun k : ZMod 1 ↦
        (0 : ZMod 1) +
          (((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - (t₀ : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ZMod 1) * k) :=
    ⟨fun a b _ ↦ Subsingleton.elim a b, fun a ↦ ⟨a, Subsingleton.elim _ _⟩⟩
  rw [← algOutputPoly_one_zero_eq (h := h) (hh_deg ▸ ht₀)]
  exact (isPermutation_algOutputPoly hq (one_dvd _) IsPrimitiveRoot.one hσ hr hcop_r
    (fun _ ↦ by simpa using ht₀) hlam_mem hL_all hcop_all hbij).1

end Example51

/-! ### 2. Example 5.2 (`d = 1`, Split-Self-Dual Family) -/

section Example52

private lemma odd_sq_sub_one_div_two (k : ℕ) : ((2 * k + 1) ^ 2 - 1) / 2 = 2 * k * (k + 1) := by
  have : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
  omega

private lemma two_dvd_odd_sq_sub_one (k : ℕ) : 2 ∣ (2 * k + 1) ^ 2 - 1 :=
  ⟨2 * k * (k + 1), by have : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
                       omega⟩

private lemma ringChar_ne_two_of_odd_sq {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hodd : Odd q) : ringChar E ≠ 2 := by
  intro hchar2
  let _ : Fintype E := Fintype.ofFinite E
  have : CharP E 2 := ringChar.of_eq hchar2
  obtain ⟨m, _, hcard⟩ := FiniteField.card E 2
  have h2m : 2 ^ (m : ℕ) = q ^ 2 := by rw [← hcard, ← Nat.card_eq_fintype_card, hq]
  have hm_ne0 : (m : ℕ) ≠ 0 := fun hm0 ↦ by
    rw [hm0, pow_zero] at h2m; have := two_le_of_natCard_eq_sq hq; nlinarith
  exact (Nat.not_even_iff_odd.mpr hodd)
    (even_iff_two_dvd.mpr (Nat.Prime.dvd_of_dvd_pow Nat.prime_two (h2m ▸ dvd_pow_self 2 hm_ne0)))

private lemma neg_one_ne_one_of_char_ne_two {E : Type*} [Field E] [Finite E]
    (hchar : ringChar E ≠ 2) : (-1 : E) ≠ 1 := fun h1 ↦
  hchar ((Nat.dvd_prime Nat.prime_two).mp
    (ringChar.dvd (by linear_combination -h1 : (2 : E) = 0)) |>.resolve_left
    (CharP.char_is_prime E (ringChar E)).ne_one)

/-- **Example 5.2 (General Family)**: for $|E| = q^2$, $\sigma(a) = a^q$, $\gcd(r, q - 1) = 1$,
$0 \le t_0 < q + 1$, $q + 1 - t_0 \le \tau_0 \le t_0$, $\gcd(r - t_0 + \tau_0, q + 1) = 1$, and
$h \in \mathcal{L}_0(t_0, \tau_0; 1)$, the polynomial $X^r h(X^{q - 1})$ permutes $E$. -/
theorem isPermutation_example5_2 {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {r : ℕ} (hr : 0 < r) (hcop_r : Nat.Coprime r (q - 1))
    {t₀ τ₀ : ℕ} (ht₀ : t₀ < q + 1) (hτ₀_lo : q + 1 - t₀ ≤ τ₀) (hτ₀_hi : τ₀ ≤ t₀)
    (hcop_e : Int.gcd ((r : ℤ) - (t₀ : ℤ) + (τ₀ : ℤ)) (q + 1) = 1)
    {h : E[X]} (hh : h ∈ cosetPolyClass q 1 1 σ 0 t₀ τ₀ 1) :
    (X ^ r * h.comp (X ^ (q - 1))).IsPermutation := by
  have hh_pos : h ∈ cosetPolyClassPos q 1 1 σ 0 t₀ τ₀ 1 := by
    rcases hh with ⟨_, _, hh_body⟩
    rwa [ite_eq_right (by omega : τ₀ ≠ 0)] at hh_body
  rcases hh_pos with ⟨_, P, Q, _, hQ0, rfl, hPdeg, _, hQdeg, _⟩
  have hQterm_deg : (X ^ ((q + 1) / 1 - τ₀) * Q).natDegree = t₀ := by
    rw [natDegree_X_pow_mul ((q + 1) / 1 - τ₀) hQ0, hQdeg, Nat.div_one]; omega
  have hh_deg : (P + X ^ ((q + 1) / 1 - τ₀) * Q).natDegree = t₀ := by
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hQterm_deg]
  have hlam_mem : ∀ k : ZMod 1, (1 : E) ∈ cosetOfUnity (q + 1) 1 (1 : E) 0 := fun _ ↦ by
    rw [mem_cosetOfUnity_iff, Nat.div_one, ZMod.val_zero, pow_zero]; exact ⟨one_pow _, one_pow _⟩
  have hL_all : ∀ k : ZMod 1,
      P + X ^ ((q + 1) / 1 - τ₀) * Q ∈ cosetPolyClass q 1 1 σ k t₀ τ₀ 1 := fun k ↦ by
    rw [Subsingleton.elim k 0]; exact hh
  have hcop_all : ∀ k : ZMod 1,
      Int.gcd ((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - (t₀ : ℤ) + (τ₀ : ℤ)) ((q + 1) / 1) = 1 :=
    fun _ ↦ by simpa [Nat.div_one] using hcop_e
  have hbij : Function.Bijective
      (fun k : ZMod 1 ↦
        (0 : ZMod 1) +
          (((r : ℤ) - 2 * ((0 : ℕ) : ℤ) - (t₀ : ℤ) + (τ₀ : ℤ) : ℤ) : ZMod 1) * k) :=
    ⟨fun a b _ ↦ Subsingleton.elim a b, fun a ↦ ⟨a, Subsingleton.elim _ _⟩⟩
  rw [← algOutputPoly_one_zero_eq (h := P + X ^ ((q + 1) / 1 - τ₀) * Q) (hh_deg ▸ ht₀)]
  exact (isPermutation_algOutputPoly hq (one_dvd _) IsPrimitiveRoot.one hσ hr hcop_r
    (fun _ ↦ by simpa using ht₀) hlam_mem hL_all hcop_all hbij).1

/-- The parameter locus $\mathcal{A} = \{a \in E^\times : (1 + a)^{(q^2 - 1) / 2} =
(1 - a)^{(q^2 - 1) / 2} = (-1)^{(q - 1) / 2}\}$ of Example 5.2 and Lemma 5.3. -/
def example5_2_paramSet (E : Type*) [Field E] (q : ℕ) : Set E :=
  {a : E | a ≠ 0 ∧ (1 + a) ^ ((q ^ 2 - 1) / 2) = (-1 : E) ^ ((q - 1) / 2) ∧
    (1 - a) ^ ((q ^ 2 - 1) / 2) = (-1 : E) ^ ((q - 1) / 2)}

/-- Membership characterization for `example5_2_paramSet`. -/
@[simp, grind =]
theorem mem_example5_2_paramSet_iff {E : Type*} [Field E] {q : ℕ} {a : E} :
    a ∈ example5_2_paramSet E q ↔
      a ≠ 0 ∧ (1 + a) ^ ((q ^ 2 - 1) / 2) = (-1 : E) ^ ((q - 1) / 2) ∧
        (1 - a) ^ ((q ^ 2 - 1) / 2) = (-1 : E) ^ ((q - 1) / 2) :=
  Iff.rfl

private lemma one_sub_sign_mul_ne_zero_of_mem_example5_2_paramSet {E : Type*} [Field E] {q : ℕ}
    (hodd : Odd q) (hq5 : 5 ≤ q) {a : E} (ha : a ∈ example5_2_paramSet E q)
    {ε : E} (hε : ε = 1 ∨ ε = -1) : 1 - ε * a ≠ 0 := by
  have hpow_pos : 0 < (q ^ 2 - 1) / 2 := by
    rcases hodd with ⟨k, rfl⟩; rw [odd_sq_sub_one_div_two]; nlinarith
  rcases ha with ⟨_, h1p, h1m⟩
  have hneg_ne : ((-1 : E) ^ ((q - 1) / 2)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rcases hε with rfl | rfl
  · intro h0; rw [one_mul] at h0; rw [h0, zero_pow hpow_pos.ne'] at h1m; exact hneg_ne h1m.symm
  · intro h0
    have h1a : 1 + a = 0 := by linear_combination h0
    rw [h1a, zero_pow hpow_pos.ne'] at h1p; exact hneg_ne h1p.symm

/-- **Example 5.2 (Explicit Class Membership and Coprimality)**: for odd $q \ge 5$, $|E| = q^2$,
$\sigma(x) = x^q$, and $a \in \mathcal{A}$, the polynomial
$h(X) = 1 + X^2 + X^{(q + 1) / 2}(a^q + a X^2)$ belongs to
$\mathcal{L}_0((q + 5) / 2, (q + 1) / 2; 1)$. -/
theorem mem_cosetPolyClass_example5_2_explicit {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hodd : Odd q) (hq5 : 5 ≤ q)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {a : E} (ha : a ∈ example5_2_paramSet E q) :
    (1 + X ^ 2 + X ^ ((q + 1) / 2) * (C (a ^ q) + C a * X ^ 2)) ∈
      cosetPolyClass q 1 1 σ 0 ((q + 5) / 2) ((q + 1) / 2) 1 := by
  have hσ_invol : Function.Involutive σ :=
    (isQuadraticInvolution_of_apply_eq_pow' hq hσ).involutive
  have hchar : ringChar E ≠ 2 := ringChar_ne_two_of_odd_sq hq hodd
  have hneg1_ne1 : (-1 : E) ≠ 1 := neg_one_ne_one_of_char_ne_two hchar
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  rcases hodd with ⟨k, rfl⟩
  have hk2 : 2 ≤ k := by omega
  have hq1_div2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hq5_div2 : (2 * k + 1 + 5) / 2 = k + 3 := by omega
  have hq_sub1_div2 : (2 * k + 1 - 1) / 2 = k := by omega
  have hqsq_sub1_div2 : ((2 * k + 1) ^ 2 - 1) / 2 = (2 * k + 1 - 1) * (k + 1) := by
    rw [odd_sq_sub_one_div_two, show 2 * k + 1 - 1 = 2 * k by omega]
  rw [hq1_div2, hq5_div2]
  have ha0 : a ≠ 0 := ha.1
  have haq0 : a ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ ha0
  refine ⟨by omega, Or.inr ⟨by rw [Nat.div_one]; omega, by omega⟩, ?_⟩
  rw [ite_eq_right (by omega : k + 1 ≠ 0)]
  let P : E[X] := 1 + X ^ 2
  let Q : E[X] := C (a ^ (2 * k + 1)) + C a * X ^ 2
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : E[X] ↦ p.coeff 0) h0; simp [P] at hc
  have hQ0 : Q ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : E[X] ↦ p.coeff 0) h0
    simp only [Q, coeff_add, coeff_C_zero, coeff_C_mul_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte,
      add_zero, coeff_zero] at hc
    exact haq0 hc
  have hPdeg : P.natDegree = 2 := by dsimp only [P]; rw [add_comm]; compute_degree!
  have hQdeg : Q.natDegree = 2 := by
    dsimp only [Q]
    have hlt : (C (a ^ (2 * k + 1)) : E[X]).natDegree < (C a * X ^ 2).natDegree := by
      rw [natDegree_C, natDegree_C_mul_X_pow 2 a ha0]; decide
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_C_mul_X_pow 2 a ha0]
  have hPrev : P.mapReverse σ = C 1 * P := by
    ext i; rw [coeff_mapReverse, hPdeg, C_1, one_mul]
    rcases i with _ | _ | _ | i <;> simp [P, coeff_one, coeff_X_pow]
  have hQrev : Q.mapReverse σ = C (1 * (1 : E) ^ (0 : ZMod 1).val) * Q := by
    rw [ZMod.val_zero, pow_zero, mul_one, C_1, one_mul]
    ext i; rw [coeff_mapReverse, hQdeg]
    rcases i with _ | _ | _ | i
    · simp only [Q, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]; norm_num; rw [hσ]
    · simp only [Q, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]; norm_num
    · simp only [Q, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]; norm_num; rw [← hσ, hσ_invol]
    · rw [ite_eq_right (by omega)]
      simp only [Q, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]; norm_num
  have hcop : IsCoprime (1 + X ^ 2 + X ^ (k + 1) * (C (a ^ (2 * k + 1)) + C a * X ^ 2))
      (X ^ ((2 * k + 1 + 1) / 1) - C ((1 : E) ^ (0 : ZMod 1).val)) := by
    rw [Nat.div_one, ZMod.val_zero, pow_zero, C_1, isCoprime_X_pow_sub_one_iff hdvd]
    intro x hx hval
    simp only [eval_add, eval_one, eval_pow, eval_X, eval_mul, eval_C] at hval
    have hden_ne : a ^ (2 * k + 1) + a * x ^ 2 ≠ 0 := by
      intro hden0
      have hx2 : x ^ 2 = -1 :=
        eq_neg_of_add_eq_zero_right (by linear_combination hval - x ^ (k + 1) * hden0)
      have haq_eq : a ^ (2 * k + 1) = a := by linear_combination hden0 - a * hx2
      have hx_q1 : (-1 : E) ^ (k + 1) = 1 := by
        rw [← hx2, ← pow_mul, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]; exact hx
      have hk_odd : Odd k := Nat.not_even_iff_odd.mp fun hk_even ↦
        hneg1_ne1 ((hk_even.add_odd odd_one).neg_one_pow.symm.trans hx_q1)
      have h1a_ne : 1 + a ≠ 0 :=
        one_sub_sign_mul_ne_zero_of_mem_example5_2_paramSet
          ⟨k, rfl⟩ hq5 ha (Or.inr rfl) |> fun h ↦ by simpa [sub_neg_eq_add] using h
      have h1a_q : (1 + a) ^ (2 * k + 1) = 1 + a := by
        rw [← hσ, map_add, map_one, hσ, haq_eq]
      have h1a_pow1 : (1 + a) ^ (((2 * k + 1) ^ 2 - 1) / 2) = 1 := by
        rw [hqsq_sub1_div2, pow_mul]
        have h1a_sub1 : (1 + a) ^ (2 * k + 1 - 1) = 1 := by
          apply mul_right_cancel₀ h1a_ne
          rw [← pow_succ, show 2 * k + 1 - 1 + 1 = 2 * k + 1 by omega, h1a_q, one_mul]
        rw [h1a_sub1, one_pow]
      have h1a_spec := ha.2.1
      rw [hq_sub1_div2, hk_odd.neg_one_pow] at h1a_spec
      exact hneg1_ne1 (h1a_spec.symm.trans h1a_pow1)
    have hxk1 : x ^ (k + 1) = -(1 + x ^ 2) / (a ^ (2 * k + 1) + a * x ^ 2) := by
      rw [eq_div_iff hden_ne]; linear_combination hval
    have hsq_eq : (1 + x ^ 2) ^ 2 = (a ^ (2 * k + 1) + a * x ^ 2) ^ 2 := by
      have h1 : (x ^ (k + 1)) ^ 2 = 1 := by
        rw [← pow_mul, show (k + 1) * 2 = 2 * k + 1 + 1 by ring]; exact hx
      rw [hxk1, div_pow, neg_sq, div_eq_one_iff_eq (pow_ne_zero 2 hden_ne)] at h1
      exact h1
    have hbranch (ε : E) (hε : ε = 1 ∨ ε = -1)
        (hmem : (1 - ε * a) ^ (((2 * k + 1) ^ 2 - 1) / 2) = (-1 : E) ^ k)
        (heq : 1 + x ^ 2 = ε * (a ^ (2 * k + 1) + a * x ^ 2)) : False := by
      have hdenε : 1 - ε * a ≠ 0 :=
        one_sub_sign_mul_ne_zero_of_mem_example5_2_paramSet ⟨k, rfl⟩ hq5 ha hε
      have hσε : σ ε = ε := by rcases hε with rfl | rfl <;> simp
      have hx2_eq : x ^ 2 = -(1 - ε * a) ^ (2 * k + 1 - 1) := by
        apply mul_left_cancel₀ hdenε
        have hmul_eq : (1 - ε * a) * x ^ 2 = -(1 - ε * a) ^ (2 * k + 1) := by
          rw [← hσ, map_sub, map_one, map_mul, hσε, hσ]; linear_combination heq
        rw [hmul_eq, mul_neg, ← pow_succ', show 2 * k + 1 - 1 + 1 = 2 * k + 1 by omega]
      refine hneg1_ne1 ?_
      calc (-1 : E) = (-1 : E) ^ (2 * k + 1) := (Odd.neg_one_pow ⟨k, rfl⟩).symm
        _ = (-1 : E) ^ (k + 1) * (-1 : E) ^ k := by rw [← pow_add]; congr 1; ring
        _ = (-1 : E) ^ (k + 1) * (1 - ε * a) ^ (((2 * k + 1) ^ 2 - 1) / 2) := by rw [hmem]
        _ = (-(1 - ε * a) ^ (2 * k + 1 - 1)) ^ (k + 1) := by
            rw [hqsq_sub1_div2, pow_mul]; conv_rhs => rw [neg_eq_neg_one_mul, mul_pow]
        _ = x ^ (2 * k + 1 + 1) := by rw [← hx2_eq, ← pow_mul]; rfl
        _ = 1 := hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · exact hbranch 1 (Or.inl rfl) (by rw [one_mul]; convert ha.2.2 using 2; omega)
        (by linear_combination hpos)
    · exact hbranch (-1) (Or.inr rfl)
        (by have hplus : 1 - (-1 : E) * a = 1 + a := by ring
            rw [hplus]; convert ha.2.1 using 2; omega)
        (by linear_combination hneg)
  refine ⟨hcop, P, Q, hP0, hQ0, ?_, by omega, hPrev, ?_, hQrev⟩
  · dsimp only [P, Q]; rw [Nat.div_one, show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega]
  · rw [Nat.div_one, hQdeg]; omega

private lemma exists_prime_pow_of_natCard_eq_sq {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) : ∃ n : ℕ, q = (ringChar E) ^ n := by
  let _ : Fintype E := Fintype.ofFinite E
  let p := ringChar E
  have hp : p.Prime := CharP.char_is_prime E p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, _, hcard⟩ := FiniteField.card E p
  have hpm : p ^ (m : ℕ) = q ^ 2 := by rw [← hcard, ← Nat.card_eq_fintype_card, hq]
  have hm_even : (m : ℕ) = 2 * q.factorization p := by
    have hfac := congrArg (fun k : ℕ ↦ k.factorization p) hpm
    simp only [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, Nat.factorization_pow,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
    exact hfac
  have hsq : q ^ 2 = (p ^ q.factorization p) ^ 2 := by rw [← hpm, hm_even, mul_comm, pow_mul]
  exact ⟨q.factorization p, (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsq⟩

/-- **Example 5.2 (Explicit Permutation Polynomial)**: for odd $q \ge 5$, $|E| = q^2$,
$\gcd(r, q - 1) = 1$, $\gcd(r - 2, q + 1) = 1$, and $a \in \mathcal{A}$, the polynomial
$X^r (1 + X^{2 (q - 1)} + a^q X^{(q^2 - 1) / 2} + a X^{(q + 5) (q - 1) / 2})$ permutes $E$. -/
theorem isPermutation_example5_2_explicit {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hodd : Odd q) (hq5 : 5 ≤ q)
    {r : ℕ} (hcop_r : Nat.Coprime r (q - 1))
    (hcop_e : Int.gcd ((r : ℤ) - 2) (q + 1) = 1)
    {a : E} (ha : a ∈ example5_2_paramSet E q) :
    (X ^ r * (1 + X ^ 2 + X ^ ((q + 1) / 2) * (C (a ^ q) + C a * X ^ 2)).comp
      (X ^ (q - 1))).IsPermutation := by
  obtain ⟨σ, hσ⟩ : ∃ σ : E →+* E, ∀ x : E, σ x = x ^ q := by
    have : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E (ringChar E)⟩
    obtain ⟨n, hqn⟩ := exists_prime_pow_of_natCard_eq_sq hq
    exact ⟨iterateFrobenius E (ringChar E) n, fun x ↦ by rw [iterateFrobenius_def, hqn]⟩
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
    subst hr0; rw [Nat.coprime_zero_left] at hcop_r; omega
  rcases hodd with ⟨k, rfl⟩
  have hk2 : 2 ≤ k := by omega
  have hq1_div2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hq5_div2 : (2 * k + 1 + 5) / 2 = k + 3 := by omega
  have hh := mem_cosetPolyClass_example5_2_explicit hq ⟨k, rfl⟩ hq5 hσ ha
  refine isPermutation_example5_2 hq hσ hr hcop_r (by omega) (by omega) (by omega) ?_ hh
  have he : ((r : ℤ) - (((2 * k + 1 + 5) / 2 : ℕ) : ℤ) + (((2 * k + 1 + 1) / 2 : ℕ) : ℤ)) =
      (r : ℤ) - 2 := by rw [hq5_div2, hq1_div2]; push_cast; ring
  rwa [he]

end Example52

/-! ### 3. Lemma 5.3 (`|\mathcal{A}|`) -/

section Lemma53

private lemma exists_sq_iff_pow_div_two_eq_one {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hodd : Odd q) {z : E} (hz : z ≠ 0) :
    (∃ w : E, w ^ 2 = z) ↔ z ^ ((q ^ 2 - 1) / 2) = 1 := by
  let _ : Fintype E := Fintype.ofFinite E
  have hdvd2 : 2 ∣ Nat.card E - 1 := by
    rw [hq]; rcases hodd with ⟨k, rfl⟩; exact two_dvd_odd_sq_sub_one k
  have hdiv2 : (Nat.card E - 1) / 2 = (q ^ 2 - 1) / 2 := by rw [hq]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hpow ↦ ?_⟩
  · have hw0 : w ≠ 0 := fun h0 ↦ hz (by rw [← hw, h0, zero_pow (by decide)])
    rw [← hw, ← pow_mul, show 2 * ((q ^ 2 - 1) / 2) = Nat.card E - 1 by
      rw [← hdiv2]; exact Nat.mul_div_cancel' hdvd2, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one w hw0
  · set m := (Nat.card E - 1) / 2
    have hm_dvd : m ∣ Nat.card E - 1 := ⟨2, (Nat.div_mul_cancel hdvd2).symm⟩
    have hm_pos : 0 < m := by
      have := two_le_of_natCard_eq_sq hq
      rcases hodd with ⟨k, rfl⟩
      rw [hdiv2, odd_sq_sub_one_div_two]; nlinarith
    have hdiv_m : (Nat.card E - 1) / m = 2 := by
      rw [← Nat.div_mul_cancel hdvd2, Nat.mul_div_right 2 hm_pos]
    obtain ⟨w, _, hw⟩ := exists_pow_card_sub_one_div_eq hm_dvd (hdiv2.symm ▸ hpow)
    rw [hdiv_m] at hw
    exact ⟨w, hw⟩

private lemma two_is_square_of_natCard_eq_sq {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hodd : Odd q) :
    ∃ s : E, s ≠ 0 ∧ s ^ 2 = 2 := by
  have hchar : ringChar E ≠ 2 := ringChar_ne_two_of_odd_sq hq hodd
  have h2_ne : (2 : E) ≠ 0 := fun h20 ↦ by
    have hp : (ringChar E).Prime := CharP.char_is_prime E (ringChar E)
    exact hchar ((Nat.dvd_prime Nat.prime_two).mp (ringChar.dvd h20) |>.resolve_left hp.ne_one)
  let p := ringChar E
  have hp : p.Prime := CharP.char_is_prime E p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hqn⟩ := exists_prime_pow_of_natCard_eq_sq hq
  have hp_sub_dvd_q_sub : p - 1 ∣ q - 1 := by
    rw [hqn]
    simpa using Nat.sub_dvd_pow_sub_pow p 1 n
  have hq_sub_dvd : q - 1 ∣ (q ^ 2 - 1) / 2 := by
    rcases hodd with ⟨k, rfl⟩; refine ⟨k + 1, ?_⟩
    rw [odd_sq_sub_one_div_two, show 2 * k + 1 - 1 = 2 * k by omega]
  let f : ZMod p →+* E := ZMod.castHom (dvd_refl p) E
  have hf2 : f 2 = (2 : E) := map_ofNat f 2
  have h2_prime_pow : (2 : E) ^ (p - 1) = 1 := by
    have h2p_ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ h2_ne (by rw [← hf2, h0, map_zero])
    rw [← hf2, ← map_pow, ZMod.pow_card_sub_one_eq_one h2p_ne, map_one]
  have h2_pow1 : (2 : E) ^ ((q ^ 2 - 1) / 2) = 1 := by
    rcases dvd_trans hp_sub_dvd_q_sub hq_sub_dvd with ⟨t, ht⟩
    rw [ht, pow_mul, h2_prime_pow, one_pow]
  obtain ⟨s, hs⟩ := (exists_sq_iff_pow_div_two_eq_one hq hodd h2_ne).mpr h2_pow1
  exact ⟨s, fun h0 ↦ h2_ne (by rw [← hs, h0, zero_pow (by decide)]), hs⟩

/-- **Lemma 5.3 (Sharp Enumeration)**: over a finite field $E$ of cardinality $|E| = q^2$ with
$q$ odd, the parameter set $\mathcal{A} = \{a \in E^\times : (1 + a)^{(q^2 - 1)/2} =
(1 - a)^{(q^2 - 1)/2} = (-1)^{(q - 1)/2}\}$ has cardinality $(q^2 - 1) / 4$ when
$q \equiv 3 \pmod{4}$ and $(q^2 - 9) / 4$ when $q \equiv 1 \pmod{4}$. -/
theorem natCard_example5_2_paramSet {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hodd : Odd q) :
    Nat.card (example5_2_paramSet E q) =
      if q % 4 = 3 then (q ^ 2 - 1) / 4 else (q ^ 2 - 9) / 4 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hchar : ringChar E ≠ 2 := ringChar_ne_two_of_odd_sq hq hodd
  have hneg1_ne1 : (-1 : E) ≠ 1 := neg_one_ne_one_of_char_ne_two hchar
  have h2_ne : (2 : E) ≠ 0 := fun h20 ↦ hneg1_ne1 (by linear_combination -h20)
  have hdvd2 : 2 ∣ Nat.card E - 1 := by
    rw [hq]; rcases hodd with ⟨k, rfl⟩; exact two_dvd_odd_sq_sub_one k
  have hdiv2 : (Nat.card E - 1) / 2 = (q ^ 2 - 1) / 2 := by rw [hq]
  have hpow_pos : 0 < (q ^ 2 - 1) / 2 := by
    rcases hodd with ⟨k, rfl⟩; rw [odd_sq_sub_one_div_two]; nlinarith
  set η : E := (-1 : E) ^ ((q - 1) / 2)
  have hη_sq : η ^ 2 = 1 := by
    dsimp only [η]; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hη_ne : η ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨u, hu0, hu_pow'⟩ := exists_pow_card_sub_one_div_eq hdvd2 hη_sq
  have hu_pow : u ^ ((q ^ 2 - 1) / 2) = η := hdiv2 ▸ hu_pow'
  let X : Finset (E × E) := Finset.univ.filter fun p : E × E ↦ p.1 ^ 2 + p.2 ^ 2 = 2 * u
  have hX_card : X.card = q ^ 2 - 1 := by
    have hcnt := twoPowRepCount_two_of_natCard_eq_sq hq hodd (mul_ne_zero h2_ne hu0)
    rwa [twoPowRepCount_eq_card_filter] at hcnt
  let A : Finset E := Finset.univ.filter fun a : E ↦ a ∈ example5_2_paramSet E q
  have hA_card : Nat.card (example5_2_paramSet E q) = A.card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_bij (fun a _ ↦ a.1)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
  rw [hA_card]
  let φ : E × E → E := fun p ↦ u⁻¹ * p.1 ^ 2 - 1
  have hfiber_iff (a : E) (p : E × E) :
      (p ∈ X ∧ φ p = a) ↔ (p.1 ^ 2 = u * (1 + a) ∧ p.2 ^ 2 = u * (1 - a)) := by
    simp only [X, φ, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hsum, hφ⟩ ↦ ?_, fun ⟨hx2, hy2⟩ ↦ ⟨by rw [hx2, hy2]; ring, ?_⟩⟩
    · have hx2 : p.1 ^ 2 = u * (1 + a) := by
        rw [← hφ, add_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      exact ⟨hx2, by linear_combination hsum - hx2⟩
    · rw [hx2, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]; ring
  let X₁ : Finset (E × E) := X.filter fun p ↦ φ p ∈ A
  have hX₁_card : X₁.card = 4 * A.card := by
    dsimp only [X₁]
    rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := A)
      (fun p hp ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp hp).2)]
    have hfiber_card (a : E) (ha : a ∈ A) :
        ((X.filter fun p ↦ φ p ∈ A).filter fun p ↦ φ p = a).card = 4 := by
      have ha_mem := (Finset.mem_filter.mp ha).2
      have h1p_ne : 1 + a ≠ 0 := fun h0 ↦
        hη_ne (by change (-1 : E) ^ ((q - 1) / 2) = 0; rw [← ha_mem.2.1, h0, zero_pow hpow_pos.ne'])
      have h1m_ne : 1 - a ≠ 0 := fun h0 ↦
        hη_ne (by change (-1 : E) ^ ((q - 1) / 2) = 0; rw [← ha_mem.2.2, h0, zero_pow hpow_pos.ne'])
      obtain ⟨x₀, hx₀⟩ := (exists_sq_iff_pow_div_two_eq_one hq hodd (mul_ne_zero hu0 h1p_ne)).mpr
        (by rw [mul_pow, hu_pow, ha_mem.2.1, ← sq, hη_sq])
      obtain ⟨y₀, hy₀⟩ := (exists_sq_iff_pow_div_two_eq_one hq hodd (mul_ne_zero hu0 h1m_ne)).mpr
        (by rw [mul_pow, hu_pow, ha_mem.2.2, ← sq, hη_sq])
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦
        mul_ne_zero hu0 h1p_ne (by rw [← hx₀, h0, zero_pow (by decide)])
      have hy₀_ne : y₀ ≠ 0 := fun h0 ↦
        mul_ne_zero hu0 h1m_ne (by rw [← hy₀, h0, zero_pow (by decide)])
      have hset_eq : ((X.filter fun p ↦ φ p ∈ A).filter fun p ↦ φ p = a) =
          ({x₀, -x₀} : Finset E) ×ˢ ({y₀, -y₀} : Finset E) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨⟨hpX, _⟩, hφa⟩ ↦ ?_, fun ⟨hx_pm, hy_pm⟩ ↦ ?_⟩
        · obtain ⟨hx2, hy2⟩ := (hfiber_iff a p).mp ⟨hpX, hφa⟩
          exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp (hx2.trans hx₀.symm),
            sq_eq_sq_iff_eq_or_eq_neg.mp (hy2.trans hy₀.symm)⟩
        · have hx2 : p.1 ^ 2 = u * (1 + a) := by rcases hx_pm with h | h <;> simp [h, hx₀]
          have hy2 : p.2 ^ 2 = u * (1 - a) := by rcases hy_pm with h | h <;> simp [h, hy₀]
          obtain ⟨hpX, hφa⟩ := (hfiber_iff a p).mpr ⟨hx2, hy2⟩
          exact ⟨⟨hpX, hφa ▸ ha⟩, hφa⟩
      rw [hset_eq, Finset.card_product,
        Finset.card_pair (fun h ↦ hx₀_ne
          ((mul_eq_zero.mp (by linear_combination h : (2 : E) * x₀ = 0)).resolve_left h2_ne)),
        Finset.card_pair (fun h ↦ hy₀_ne
          ((mul_eq_zero.mp (by linear_combination h : (2 : E) * y₀ = 0)).resolve_left h2_ne))]
    rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm]
  have hnot_mem_A_iff (p : E × E) (hp : p ∈ X) :
      φ p ∉ A ↔ (p.1 ^ 2 = u ∨ p.1 = 0 ∨ p.2 = 0) := by
    have h1p : 1 + φ p = u⁻¹ * p.1 ^ 2 := by dsimp only [φ]; ring
    have h1m : 1 - φ p = u⁻¹ * p.2 ^ 2 := by
      have hy2 := ((hfiber_iff (φ p) p).mp ⟨hp, rfl⟩).2
      rw [hy2, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, mem_example5_2_paramSet_iff,
      not_and_or]
    refine ⟨fun hnot ↦ ?_, fun hbad ↦ ?_⟩
    · rcases hnot with h0 | h1 | h2
      · left; push Not at h0; dsimp only [φ] at h0
        have h1_eq : u⁻¹ * p.1 ^ 2 = 1 := by linear_combination h0
        rw [← mul_one u, ← h1_eq, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      · right; left; by_contra hx0; apply h1
        rw [h1p, mul_pow, inv_pow, hu_pow, ← pow_mul, show 2 * ((q ^ 2 - 1) / 2) = Nat.card E - 1 by
          rw [← hdiv2]; exact Nat.mul_div_cancel' hdvd2, Nat.card_eq_fintype_card,
          FiniteField.pow_card_sub_one_eq_one p.1 hx0, mul_one,
          inv_eq_of_mul_eq_one_right (sq η ▸ hη_sq)]
      · right; right; by_contra hy0; apply h2
        rw [h1m, mul_pow, inv_pow, hu_pow, ← pow_mul, show 2 * ((q ^ 2 - 1) / 2) = Nat.card E - 1 by
          rw [← hdiv2]; exact Nat.mul_div_cancel' hdvd2, Nat.card_eq_fintype_card,
          FiniteField.pow_card_sub_one_eq_one p.2 hy0, mul_one,
          inv_eq_of_mul_eq_one_right (sq η ▸ hη_sq)]
    · rcases hbad with hxu | hx0 | hy0
      · left; push Not; dsimp only [φ]; rw [hxu, inv_mul_cancel₀ hu0, sub_self]
      · right; left; rw [h1p, hx0, zero_pow (by decide), mul_zero, zero_pow hpow_pos.ne']
        exact hη_ne.symm
      · right; right; rw [h1m, hy0, zero_pow (by decide), mul_zero, zero_pow hpow_pos.ne']
        exact hη_ne.symm
  let X₂ : Finset (E × E) := X.filter fun p ↦ p.1 ^ 2 = u
  let X₃ : Finset (E × E) := X.filter fun p ↦ p.1 = 0 ∨ p.2 = 0
  have hdisj_23 : Disjoint X₂ X₃ := by
    rw [Finset.disjoint_left]; intro p hp2 hp3
    have hxu := (Finset.mem_filter.mp hp2).2
    have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
    rcases (Finset.mem_filter.mp hp3).2 with hx0 | hy0
    · rw [hx0, zero_pow (by decide)] at hxu; exact hu0 hxu.symm
    · rw [hy0, zero_pow (by decide), add_zero] at hsum; exact hu0 (by linear_combination hxu - hsum)
  have hcomp_eq : X \ X₁ = X₂ ∪ X₃ := by
    ext p; simp only [X₁, X₂, X₃, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hpX, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases (hnot_mem_A_iff p hpX).mp (fun hA ↦ hnot ⟨hpX, hA⟩) with h1 | h2 | h3
      · exact Or.inl ⟨hpX, h1⟩
      · exact Or.inr ⟨hpX, Or.inl h2⟩
      · exact Or.inr ⟨hpX, Or.inr h3⟩
    · rcases h with ⟨hpX, h1⟩ | ⟨hpX, h23⟩
      · exact ⟨hpX, fun ⟨_, hA⟩ ↦ (hnot_mem_A_iff p hpX).mpr (Or.inl h1) hA⟩
      · exact ⟨hpX, fun ⟨_, hA⟩ ↦ (hnot_mem_A_iff p hpX).mpr (Or.inr h23) hA⟩
  have hpart_card : X₁.card + X₂.card + X₃.card = q ^ 2 - 1 := by
    have h1 : (X \ X₁).card + X₁.card = X.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ X)
    rw [hcomp_eq, Finset.card_union_of_disjoint hdisj_23, hX_card] at h1; omega
  obtain ⟨s, hs0, hs2⟩ := two_is_square_of_natCard_eq_sq hq hodd
  by_cases hmod4 : q % 4 = 3
  · rw [ite_eq_left hmod4]
    have hη_neg1 : η = -1 := Odd.neg_one_pow ⟨q / 4, by omega⟩
    have hno_sq_u : ∀ w : E, w ^ 2 ≠ u := fun w hw ↦ hneg1_ne1
      ((hu_pow.symm.trans ((exists_sq_iff_pow_div_two_eq_one hq hodd hu0).mp ⟨w, hw⟩)).symm.trans
        hη_neg1).symm
    have hno_sq_2u : ∀ w : E, w ^ 2 ≠ 2 * u := fun w hw ↦ hno_sq_u (s⁻¹ * w)
      (by rw [mul_pow, inv_pow, hs2, hw, ← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul])
    have hX₂_empty : X₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      hno_sq_u p.1 (Finset.mem_filter.mp hp).2
    have hX₃_empty : X₃ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rcases (Finset.mem_filter.mp hp).2 with hx0 | hy0
      · rw [hx0, zero_pow (by decide), zero_add] at hsum; exact hno_sq_2u p.2 hsum
      · rw [hy0, zero_pow (by decide), add_zero] at hsum; exact hno_sq_2u p.1 hsum
    rw [hX₁_card, hX₂_empty, hX₃_empty, Finset.card_empty, add_zero, add_zero] at hpart_card
    omega
  · rw [ite_eq_right hmod4]
    have hη_one : η = 1 := by rcases hodd with ⟨k, rfl⟩; exact Even.neg_one_pow ⟨k / 2, by omega⟩
    obtain ⟨w, hw⟩ := (exists_sq_iff_pow_div_two_eq_one hq hodd hu0).mpr (hu_pow.trans hη_one)
    have hw0 : w ≠ 0 := fun h0 ↦ hu0 (by rw [← hw, h0, zero_pow (by decide)])
    have hX₂_eq : X₂ = ({w, -w} : Finset E) ×ˢ ({w, -w} : Finset E) := by
      ext p; simp only [X₂, X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hsum, hxu⟩ ↦ ?_, fun ⟨hx_pm, hy_pm⟩ ↦ ?_⟩
      · have hyu : p.2 ^ 2 = u := by linear_combination hsum - hxu
        exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp (hxu.trans hw.symm),
          sq_eq_sq_iff_eq_or_eq_neg.mp (hyu.trans hw.symm)⟩
      · have hx2 : p.1 ^ 2 = u := by rcases hx_pm with h | h <;> simp [h, hw]
        have hy2 : p.2 ^ 2 = u := by rcases hy_pm with h | h <;> simp [h, hw]
        exact ⟨by linear_combination hx2 + hy2, hx2⟩
    have hX₂_card : X₂.card = 4 := by
      rw [hX₂_eq, Finset.card_product, Finset.card_pair (fun h ↦ hw0
        ((mul_eq_zero.mp (by linear_combination h : (2 : E) * w = 0)).resolve_left h2_ne))]
    let z : E := s * w
    have hz0 : z ≠ 0 := mul_ne_zero hs0 hw0
    have hz2 : z ^ 2 = 2 * u := by dsimp only [z]; rw [mul_pow, hs2, hw]
    let X₃a : Finset (E × E) := {(0, z), (0, -z)}
    let X₃b : Finset (E × E) := {(z, 0), (-z, 0)}
    have hX₃_eq : X₃ = X₃a ∪ X₃b := by
      ext p; simp only [X₃, X, X₃a, X₃b, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      refine ⟨fun ⟨hsum, h0⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases h0 with hx0 | hy0
        · have hy2 : p.2 ^ 2 = z ^ 2 := by rw [hz2, ← hsum, hx0, zero_pow (by decide), zero_add]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy1 | hy2'
          · exact Or.inl (Or.inl ⟨hx0, hy1⟩)
          · exact Or.inl (Or.inr ⟨hx0, hy2'⟩)
        · have hx2 : p.1 ^ 2 = z ^ 2 := by rw [hz2, ← hsum, hy0, zero_pow (by decide), add_zero]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hx1 | hx2'
          · exact Or.inr (Or.inl ⟨hx1, hy0⟩)
          · exact Or.inr (Or.inr ⟨hx2', hy0⟩)
      · rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2, hz2]
    have hdisj_3ab : Disjoint X₃a X₃b := by
      rw [Finset.disjoint_left]; intro p hpa hpb
      simp only [X₃a, X₃b, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hpa hpb
      rcases hpa with ⟨hx0, _⟩ | ⟨hx0, _⟩ <;> rcases hpb with ⟨hxz, _⟩ | ⟨hxz, _⟩ <;>
        first | exact hz0 (hxz.symm.trans hx0) | exact hz0 (neg_eq_zero.mp (hxz.symm.trans hx0))
    have hX₃_card : X₃.card = 4 := by
      rw [hX₃_eq, Finset.card_union_of_disjoint hdisj_3ab,
        Finset.card_pair (fun h ↦ hz0 (by
          have := congrArg Prod.snd h; dsimp at this
          exact (mul_eq_zero.mp (by linear_combination this : (2 : E) * z = 0)).resolve_left
            h2_ne)),
        Finset.card_pair (fun h ↦ hz0 (by
          have := congrArg Prod.fst h; dsimp at this
          exact (mul_eq_zero.mp (by linear_combination this : (2 : E) * z = 0)).resolve_left
            h2_ne))]
    rw [hX₁_card, hX₂_card, hX₃_card] at hpart_card
    omega

/-- **Lemma 5.3 ($q \equiv 3 \pmod{4}$ Case)**: when $q \equiv 3 \pmod{4}$ and $|E| = q^2$,
$|\mathcal{A}| = (q^2 - 1) / 4$. -/
theorem natCard_example5_2_paramSet_of_mod_four_eq_three {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hodd : Odd q) (hmod4 : q % 4 = 3) :
    Nat.card (example5_2_paramSet E q) = (q ^ 2 - 1) / 4 := by
  rw [natCard_example5_2_paramSet hq hodd, ite_eq_left hmod4]

end Lemma53

/-! ### 4. Example 5.4 (`q = 47, d = 6, r = 3`) -/

section Example54

local instance instFactPrime47 : Fact (Nat.Prime 47) := ⟨by decide⟩

/-- The irreducible quadratic polynomial $X^2 + X + 13 \in \mathbb{F}_{47}[X]$ defining
$\mathbb{F}_{47^2}$ in Example 5.4. -/
noncomputable def example5_4_modPoly : (ZMod 47)[X] := X ^ 2 + X + 13

/-- `example5_4_modPoly` is irreducible over $\mathbb{F}_{47}$. -/
theorem irreducible_example5_4_modPoly : Irreducible example5_4_modPoly := by
  have hdeg : example5_4_modPoly.natDegree = 2 := by
    dsimp only [example5_4_modPoly]; rw [add_assoc]; compute_degree!
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hab; rw [hab, natDegree_zero] at hdeg; omega
  have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hab; rw [hab, natDegree_zero] at hdeg; omega
  have hsum : a.natDegree + b.natDegree = 2 := by rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha_deg : a.natDegree = 0
  · left; have haC : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero ha_deg
    rw [haC]; exact isUnit_C.mpr (Ne.isUnit fun h0 ↦ ha0 (by rw [haC, h0, C_0]))
  · by_cases hb_deg : b.natDegree = 0
    · right; have hbC : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero hb_deg
      rw [hbC]; exact isUnit_C.mpr (Ne.isUnit fun h0 ↦ hb0 (by rw [hbC, h0, C_0]))
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have hlc : a.coeff 1 ≠ 0 := by rw [← ha1]; exact leadingCoeff_ne_zero.mpr ha0
      let x : ZMod 47 := -(a.coeff 0) * (a.coeff 1)⁻¹
      have hax : a.eval x = 0 := by
        rw [eval_eq_sum_range, ha1, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          pow_zero, mul_one, pow_one]
        dsimp only [x]; linear_combination -(a.coeff 0) * mul_inv_cancel₀ hlc
      have hpx : example5_4_modPoly.eval x = 0 := by rw [hab, eval_mul, hax, zero_mul]
      dsimp only [example5_4_modPoly] at hpx
      simp only [eval_add, eval_pow, eval_X, eval_ofNat] at hpx
      exact (by decide : ∀ y : ZMod 47, y ^ 2 + y + 13 ≠ 0) x hpx

/-- The finite field $\mathbb{F}_{47^2} = \mathbb{F}_{47}[X] / (X^2 + X + 13)$ of Example 5.4. -/
abbrev F47Sq : Type := AdjoinRoot example5_4_modPoly

noncomputable instance instFieldF47Sq : Field F47Sq :=
  @AdjoinRoot.instField _ _ example5_4_modPoly ⟨irreducible_example5_4_modPoly⟩

/-- Coordinate representation $a + b \gamma$ of elements of $\mathbb{F}_{47^2}$. -/
@[ext]
private structure F47Pair where
  /-- Constant coordinate in $\mathbb{F}_{47}$. -/
  re : ZMod 47
  /-- Coefficient of $\gamma$ in $\mathbb{F}_{47}$. -/
  im : ZMod 47
deriving DecidableEq, Fintype

private lemma zmod47_nsmul_zero (x : ZMod 47) : ((0 : ℕ) : ZMod 47) * x = 0 := by simp
private lemma zmod47_nsmul_succ (n : ℕ) (x : ZMod 47) :
    ((n + 1 : ℕ) : ZMod 47) * x = (n : ZMod 47) * x + x := by push_cast; ring
private lemma zmod47_zsmul_zero (x : ZMod 47) : ((0 : ℤ) : ZMod 47) * x = 0 := by simp
private lemma zmod47_zsmul_succ (n : ℕ) (x : ZMod 47) :
    ((n.succ : ℤ) : ZMod 47) * x = (n : ℤ) * x + x := by push_cast; ring
private lemma zmod47_zsmul_neg (n : ℕ) (x : ZMod 47) :
    ((Int.negSucc n : ℤ) : ZMod 47) * x = -(((n.succ : ℕ) : ℤ) * x) := by push_cast; ring
private lemma zmod47_ldist_re (a1 a2 b1 b2 c1 c2 : ZMod 47) :
    a1 * (b1 + c1) - 13 * a2 * (b2 + c2) =
      (a1 * b1 - 13 * a2 * b2) + (a1 * c1 - 13 * a2 * c2) := by ring
private lemma zmod47_ldist_im (a1 a2 b1 b2 c1 c2 : ZMod 47) :
    a1 * (b2 + c2) + a2 * (b1 + c1) - a2 * (b2 + c2) =
      (a1 * b2 + a2 * b1 - a2 * b2) + (a1 * c2 + a2 * c1 - a2 * c2) := by ring
private lemma zmod47_rdist_re (a1 a2 b1 b2 c1 c2 : ZMod 47) :
    (a1 + b1) * c1 - 13 * (a2 + b2) * c2 =
      (a1 * c1 - 13 * a2 * c2) + (b1 * c1 - 13 * b2 * c2) := by ring
private lemma zmod47_rdist_im (a1 a2 b1 b2 c1 c2 : ZMod 47) :
    (a1 + b1) * c2 + (a2 + b2) * c1 - (a2 + b2) * c2 =
      (a1 * c2 + a2 * c1 - a2 * c2) + (b1 * c2 + b2 * c1 - b2 * c2) := by ring
private lemma zmod47_zero_mul_re (a1 a2 : ZMod 47) : 0 * a1 - 13 * 0 * a2 = 0 := by ring
private lemma zmod47_zero_mul_im (a1 a2 : ZMod 47) : 0 * a2 + 0 * a1 - 0 * a2 = 0 := by ring
private lemma zmod47_mul_zero_re (a1 a2 : ZMod 47) : a1 * 0 - 13 * a2 * 0 = 0 := by ring
private lemma zmod47_mul_zero_im (a1 a2 : ZMod 47) : a1 * 0 + a2 * 0 - a2 * 0 = 0 := by ring
private lemma zmod47_mul_assoc_re (a1 a2 b1 b2 c1 c2 : ZMod 47) :
    (a1 * b1 - 13 * a2 * b2) * c1 - 13 * (a1 * b2 + a2 * b1 - a2 * b2) * c2 =
      a1 * (b1 * c1 - 13 * b2 * c2) - 13 * a2 * (b1 * c2 + b2 * c1 - b2 * c2) := by ring
private lemma zmod47_mul_assoc_im (a1 a2 b1 b2 c1 c2 : ZMod 47) :
    (a1 * b1 - 13 * a2 * b2) * c2 + (a1 * b2 + a2 * b1 - a2 * b2) * c1 -
      (a1 * b2 + a2 * b1 - a2 * b2) * c2 =
      a1 * (b1 * c2 + b2 * c1 - b2 * c2) + a2 * (b1 * c1 - 13 * b2 * c2) -
        a2 * (b1 * c2 + b2 * c1 - b2 * c2) := by ring
private lemma zmod47_one_mul_re (a1 a2 : ZMod 47) : 1 * a1 - 13 * 0 * a2 = a1 := by ring
private lemma zmod47_one_mul_im (a1 a2 : ZMod 47) : 1 * a2 + 0 * a1 - 0 * a2 = a2 := by ring
private lemma zmod47_mul_one_re (a1 a2 : ZMod 47) : a1 * 1 - 13 * a2 * 0 = a1 := by ring
private lemma zmod47_mul_one_im (a1 a2 : ZMod 47) : a1 * 0 + a2 * 1 - a2 * 0 = a2 := by ring
private lemma zmod47_natCast_succ (n : ℕ) :
    ((n + 1 : ℕ) : ZMod 47) = (n : ZMod 47) + 1 := by push_cast; ring
private lemma zmod47_intCast_negSucc (n : ℕ) :
    ((Int.negSucc n : ℤ) : ZMod 47) = -((n + 1 : ℕ) : ZMod 47) := by push_cast; ring
private lemma zmod47_mul_comm_re (a1 a2 b1 b2 : ZMod 47) :
    a1 * b1 - 13 * a2 * b2 = b1 * a1 - 13 * b2 * a2 := by ring
private lemma zmod47_mul_comm_im (a1 a2 b1 b2 : ZMod 47) :
    a1 * b2 + a2 * b1 - a2 * b2 = b1 * a2 + b2 * a1 - b2 * a2 := by ring

private instance instCommRingF47Pair : CommRing F47Pair where
  zero := ⟨0, 0⟩; one := ⟨1, 0⟩
  add a b := ⟨a.re + b.re, a.im + b.im⟩; neg a := ⟨-a.re, -a.im⟩
  sub a b := ⟨a.re - b.re, a.im - b.im⟩
  mul a b := ⟨a.re * b.re - 13 * a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩
  nsmul n a := ⟨n * a.re, n * a.im⟩; zsmul z a := ⟨z * a.re, z * a.im⟩
  natCast n := ⟨n, 0⟩; intCast z := ⟨z, 0⟩
  add_assoc _ _ _ := F47Pair.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := F47Pair.ext (zero_add _) (zero_add _)
  add_zero _ := F47Pair.ext (add_zero _) (add_zero _)
  nsmul_zero a := by exact F47Pair.ext (zmod47_nsmul_zero a.re) (zmod47_nsmul_zero a.im)
  nsmul_succ n a := by exact F47Pair.ext (zmod47_nsmul_succ n a.re) (zmod47_nsmul_succ n a.im)
  zsmul_zero' a := by exact F47Pair.ext (zmod47_zsmul_zero a.re) (zmod47_zsmul_zero a.im)
  zsmul_succ' n a := by exact F47Pair.ext (zmod47_zsmul_succ n a.re) (zmod47_zsmul_succ n a.im)
  zsmul_neg' n a := by exact F47Pair.ext (zmod47_zsmul_neg n a.re) (zmod47_zsmul_neg n a.im)
  neg_add_cancel _ := F47Pair.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := F47Pair.ext (add_comm _ _) (add_comm _ _)
  left_distrib a b c := by
    exact F47Pair.ext (zmod47_ldist_re a.re a.im b.re b.im c.re c.im)
      (zmod47_ldist_im a.re a.im b.re b.im c.re c.im)
  right_distrib a b c := by
    exact F47Pair.ext (zmod47_rdist_re a.re a.im b.re b.im c.re c.im)
      (zmod47_rdist_im a.re a.im b.re b.im c.re c.im)
  zero_mul a := by exact F47Pair.ext (zmod47_zero_mul_re a.re a.im) (zmod47_zero_mul_im a.re a.im)
  mul_zero a := by exact F47Pair.ext (zmod47_mul_zero_re a.re a.im) (zmod47_mul_zero_im a.re a.im)
  mul_assoc a b c := by
    exact F47Pair.ext (zmod47_mul_assoc_re a.re a.im b.re b.im c.re c.im)
      (zmod47_mul_assoc_im a.re a.im b.re b.im c.re c.im)
  one_mul a := by exact F47Pair.ext (zmod47_one_mul_re a.re a.im) (zmod47_one_mul_im a.re a.im)
  mul_one a := by exact F47Pair.ext (zmod47_mul_one_re a.re a.im) (zmod47_mul_one_im a.re a.im)
  natCast_zero := rfl
  natCast_succ n := by exact F47Pair.ext (zmod47_natCast_succ n) rfl
  intCast_ofNat _ := rfl
  intCast_negSucc n := by exact F47Pair.ext (zmod47_intCast_negSucc n) neg_zero.symm
  sub_eq_add_neg _ _ := F47Pair.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_comm a b := by
    exact F47Pair.ext (zmod47_mul_comm_re a.re a.im b.re b.im)
      (zmod47_mul_comm_im a.re a.im b.re b.im)

private lemma zmod47_zmod_mul_re (a b : ZMod 47) : a * b = a * b - 13 * 0 * 0 := by ring

/-- Canonical embedding of $\mathbb{F}_{47}$ into `F47Pair`. -/
private def f47PairOfZMod : ZMod 47 →+* F47Pair where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' a b := by exact F47Pair.ext (zmod47_zmod_mul_re a b) (zmod47_zero_mul_im b 0).symm
  map_zero' := rfl
  map_add' _ _ := F47Pair.ext rfl (add_zero (0 : ZMod 47)).symm

/-- Ring isomorphism from $\mathbb{F}_{47^2}$ to `F47Pair`. -/
private noncomputable def toF47Pair : F47Sq →+* F47Pair :=
  AdjoinRoot.lift f47PairOfZMod ⟨0, 1⟩ (by
    change eval₂ f47PairOfZMod ⟨0, 1⟩ (X ^ 2 + X + C (13 : ZMod 47)) = 0
    rw [eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C]; decide)

/-- The root $\gamma$ of $X^2 + X + 13$ in $\mathbb{F}_{47^2}$. -/
noncomputable def γ : F47Sq := AdjoinRoot.root example5_4_modPoly

/-- The primitive $6$-th root of unity $\varepsilon = \gamma^{46 \cdot 8}$ in
$\mathbb{F}_{47^2}$. -/
noncomputable def ε : F47Sq := γ ^ (46 * 8)

/-- Inverse coordinate map from `F47Pair` to $\mathbb{F}_{47^2}$. -/
private noncomputable def ofF47Pair (p : F47Pair) : F47Sq :=
  AdjoinRoot.of example5_4_modPoly p.re + AdjoinRoot.of example5_4_modPoly p.im * γ

private lemma γ_sq : γ ^ 2 = -γ - AdjoinRoot.of example5_4_modPoly 13 := by
  have h0 : AdjoinRoot.mk example5_4_modPoly (X ^ 2 + X + 13) = 0 := AdjoinRoot.mk_self
  rw [map_add, map_add, map_pow, AdjoinRoot.mk_X, map_ofNat] at h0
  change γ ^ 2 + γ + AdjoinRoot.of example5_4_modPoly 13 = 0 at h0
  linear_combination h0

private lemma F47Pair.re_add (p q : F47Pair) : (p + q).re = p.re + q.re := rfl
private lemma F47Pair.im_add (p q : F47Pair) : (p + q).im = p.im + q.im := rfl
private lemma F47Pair.re_mul (p q : F47Pair) : (p * q).re = p.re * q.re - 13 * p.im * q.im := rfl
private lemma F47Pair.im_mul (p q : F47Pair) :
    (p * q).im = p.re * q.im + p.im * q.re - p.im * q.im := rfl
private lemma ofF47Pair_add (p q : F47Pair) : ofF47Pair (p + q) = ofF47Pair p + ofF47Pair q := by
  dsimp only [ofF47Pair]; rw [F47Pair.re_add, F47Pair.im_add, map_add, map_add]; ring
private lemma ofF47Pair_mul_gen (p : F47Pair) : ofF47Pair (p * ⟨0, 1⟩) = ofF47Pair p * γ := by
  dsimp only [ofF47Pair]; rw [F47Pair.re_mul, F47Pair.im_mul]
  rw [map_sub, map_sub, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
    map_ofNat _ 13, map_zero, map_one]
  calc
    AdjoinRoot.of example5_4_modPoly p.re * 0 - AdjoinRoot.of example5_4_modPoly 13 *
        AdjoinRoot.of example5_4_modPoly p.im * 1 +
        (AdjoinRoot.of example5_4_modPoly p.re * 1 + AdjoinRoot.of example5_4_modPoly p.im * 0 -
          AdjoinRoot.of example5_4_modPoly p.im * 1) * γ
      = AdjoinRoot.of example5_4_modPoly p.re * γ +
          AdjoinRoot.of example5_4_modPoly p.im *
            (-γ - AdjoinRoot.of example5_4_modPoly 13) := by ring
    _ = (AdjoinRoot.of example5_4_modPoly p.re +
          AdjoinRoot.of example5_4_modPoly p.im * γ) * γ := by rw [← γ_sq]; ring
private lemma ofF47Pair_toF47Pair (x : F47Sq) : ofF47Pair (toF47Pair x) = x := by
  induction x using AdjoinRoot.induction_on with
  | ih P =>
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq => rw [map_add, map_add, ofF47Pair_add, ihp, ihq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      change ofF47Pair (toF47Pair (AdjoinRoot.of example5_4_modPoly a * γ ^ n)) =
        AdjoinRoot.of example5_4_modPoly a * γ ^ n
      induction n with
      | zero =>
        simp only [pow_zero, mul_one, toF47Pair, AdjoinRoot.lift_of]
        dsimp only [ofF47Pair, f47PairOfZMod]; simp
      | succ n ihn =>
        rw [pow_succ, ← mul_assoc, map_mul,
          show toF47Pair γ = ⟨0, 1⟩ from AdjoinRoot.lift_root _, ofF47Pair_mul_gen, ihn]

/-- Injectivity of `toF47Pair`. -/
private lemma toF47Pair_injective : Function.Injective toF47Pair :=
  Function.LeftInverse.injective ofF47Pair_toF47Pair

/-- Right inverse property of `ofF47Pair` for `toF47Pair`. -/
private lemma toF47Pair_ofF47Pair (p : F47Pair) : toF47Pair (ofF47Pair p) = p := by
  dsimp only [ofF47Pair, toF47Pair, γ]
  rw [map_add, map_mul, AdjoinRoot.lift_of, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  exact F47Pair.ext
    (by dsimp [f47PairOfZMod]; rw [F47Pair.re_add, F47Pair.re_mul]; ring)
    (by dsimp [f47PairOfZMod]; rw [F47Pair.im_add, F47Pair.im_mul]; ring)

noncomputable instance instFiniteF47Sq : Finite F47Sq := by
  let _ : Fintype F47Sq := Fintype.ofBijective ofF47Pair
    ⟨Function.LeftInverse.injective toF47Pair_ofF47Pair,
      fun x ↦ ⟨toF47Pair x, ofF47Pair_toF47Pair x⟩⟩
  exact Finite.of_fintype F47Sq
local instance instCharPF47Sq : CharP F47Sq 47 where
  cast_eq_zero_iff n := by
    rw [← map_natCast (AdjoinRoot.of example5_4_modPoly),
      map_eq_zero_iff _ (RingHom.injective _), CharP.cast_eq_zero_iff (ZMod 47) 47]
local instance instExpCharF47Sq : ExpChar F47Sq 47 := ExpChar.prime (by decide)

/-- The cardinality of $\mathbb{F}_{47^2}$ is $47^2$. -/
theorem natCard_F47Sq : Nat.card F47Sq = 47 ^ 2 := by
  rw [Nat.card_congr (Equiv.ofBijective ofF47Pair
      ⟨Function.LeftInverse.injective toF47Pair_ofF47Pair,
        fun x ↦ ⟨toF47Pair x, ofF47Pair_toF47Pair x⟩⟩).symm,
    Nat.card_congr (Equiv.mk (fun p : F47Pair ↦ (p.re, p.im)) (fun p ↦ ⟨p.1, p.2⟩)
      (fun ⟨_, _⟩ ↦ rfl) (fun ⟨_, _⟩ ↦ rfl)),
    Nat.card_prod, Nat.card_zmod, ← sq]

/-- The $47$-th power Frobenius endomorphism on $\mathbb{F}_{47^2}$ acts by $x \mapsto x^{47}$. -/
theorem frob_F47Sq_apply (x : F47Sq) : frobenius F47Sq 47 x = x ^ 47 := frobenius_def 47 x

/-- Componentwise addition modulo 47 on `ℕ × ℕ`. -/
private def add47 (x y : ℕ × ℕ) : ℕ × ℕ := ((x.1 + y.1) % 47, (x.2 + y.2) % 47)
/-- Multiplication modulo 47 and $\gamma^2 + \gamma + 13 = 0$ on `ℕ × ℕ`. -/
private def mul47 (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + 34 * x.2 * y.2) % 47, (x.1 * y.2 + x.2 * y.1 + 46 * x.2 * y.2) % 47)
/-- Exponentiation on `ℕ × ℕ` using `mul47`. -/
private def pow47 (x : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => mul47 x (pow47 x n)
/-- Natural-number coordinates of an `F47Pair`. -/
private def toNat47 (p : F47Pair) : ℕ × ℕ := (p.re.val, p.im.val)

private lemma toNat47_injective : Function.Injective toNat47 := fun _ _ h ↦
  F47Pair.ext (ZMod.val_injective 47 (Prod.ext_iff.mp h).1)
    (ZMod.val_injective 47 (Prod.ext_iff.mp h).2)
private lemma eq_of_toNat47_toF47Pair {x y : F47Sq}
    (h : toNat47 (toF47Pair x) = toNat47 (toF47Pair y)) : x = y :=
  toF47Pair_injective (toNat47_injective h)
private def pair47 (a b : ℕ) : F47Pair := ⟨(a : ZMod 47), (b : ZMod 47)⟩
private lemma toNat47_pair47 (a b : ℕ) : toNat47 (pair47 a b) = (a % 47, b % 47) :=
  Prod.ext (ZMod.val_natCast 47 a) (ZMod.val_natCast 47 b)
private lemma F47Pair.re_zero : (0 : F47Pair).re = 0 := rfl
private lemma F47Pair.im_zero : (0 : F47Pair).im = 0 := rfl
private lemma F47Pair.re_one : (1 : F47Pair).re = 1 := rfl
private lemma F47Pair.im_one : (1 : F47Pair).im = 0 := rfl
private lemma F47Pair.re_natCast (n : ℕ) : (n : F47Pair).re = n := rfl
private lemma F47Pair.im_natCast (n : ℕ) : (n : F47Pair).im = 0 := rfl

private lemma toNat47_zero : toNat47 0 = (0, 0) := by
  dsimp only [toNat47]; rw [F47Pair.re_zero, F47Pair.im_zero, ZMod.val_zero]
private lemma toNat47_one : toNat47 1 = (1, 0) := by
  dsimp only [toNat47]; rw [F47Pair.re_one, F47Pair.im_one, ZMod.val_one, ZMod.val_zero]
private lemma toNat47_ofNat (n : ℕ) [n.AtLeastTwo] :
    toNat47 (no_index (OfNat.ofNat n) : F47Pair) = (n % 47, 0) := by
  dsimp only [toNat47]
  rw [show (no_index (OfNat.ofNat n) : F47Pair) = (n : F47Pair) from rfl,
    F47Pair.re_natCast, F47Pair.im_natCast, ZMod.val_natCast, ZMod.val_zero]
private lemma toNat47_add (p q : F47Pair) : toNat47 (p + q) = add47 (toNat47 p) (toNat47 q) := by
  dsimp only [toNat47, add47]; rw [F47Pair.re_add, F47Pair.im_add, ZMod.val_add, ZMod.val_add]
private lemma toNat47_mul (p q : F47Pair) : toNat47 (p * q) = mul47 (toNat47 p) (toNat47 q) := by
  dsimp only [toNat47, mul47]; rw [F47Pair.re_mul, F47Pair.im_mul]
  congr 1
  · rw [← ZMod.val_natCast 47]; congr 1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    rw [(by decide : (34 : ZMod 47) = -13)]; ring
  · rw [← ZMod.val_natCast 47]; congr 1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    rw [(by decide : (46 : ZMod 47) = -1)]; ring
private lemma toNat47_pow (p : F47Pair) (n : ℕ) : toNat47 (p ^ n) = pow47 (toNat47 p) n := by
  induction n with
  | zero => rw [pow_zero]; exact toNat47_one
  | succ n ihn => rw [pow_succ', toNat47_mul, ihn]; rfl
private lemma toF47Pair_of_toNat47 {p : F47Pair} {a b : ℕ} (h : toNat47 p = (a, b)) :
    p = pair47 a b := by
  have h1 : p.re.val = a := (Prod.ext_iff.mp h).1
  have h2 : p.im.val = b := (Prod.ext_iff.mp h).2
  have ha : a < 47 := h1 ▸ ZMod.val_lt p.re
  have hb : b < 47 := h2 ▸ ZMod.val_lt p.im
  apply toNat47_injective; rw [h, toNat47_pair47]
  exact Prod.ext (Nat.mod_eq_of_lt ha).symm (Nat.mod_eq_of_lt hb).symm
private lemma toF47Pair_γ : toF47Pair γ = pair47 0 1 := AdjoinRoot.lift_root _
private lemma toF47Pair_γ_pow46 : toF47Pair (γ ^ 46) = pair47 28 29 := by
  apply toF47Pair_of_toNat47
  have h11 : toF47Pair (γ ^ 11) = (pair47 0 1 ^ 5) ^ 2 * pair47 0 1 := by
    rw [show (11 : ℕ) = 5 * 2 + 1 by decide, pow_add, pow_mul, pow_one, map_mul, map_pow,
      map_pow, toF47Pair_γ]
  have h23 : toF47Pair (γ ^ 23) = (toF47Pair (γ ^ 11)) ^ 2 * pair47 0 1 := by
    rw [show (23 : ℕ) = 11 * 2 + 1 by decide, pow_add, pow_mul, pow_one, map_mul, map_pow,
      toF47Pair_γ]
  rw [show (46 : ℕ) = 23 * 2 by decide, pow_mul, map_pow, h23, h11]
  simp only [toNat47_mul, toNat47_pow, toNat47_pair47]; decide
private lemma toF47Pair_ε : toF47Pair ε = pair47 27 6 := by
  apply toF47Pair_of_toNat47
  change toNat47 (toF47Pair (γ ^ (46 * 8))) = (27, 6)
  rw [pow_mul, map_pow, toF47Pair_γ_pow46, toNat47_pow, toNat47_pair47]; decide
private lemma toF47Pair_six_inv : toF47Pair ((6 : F47Sq)⁻¹) = pair47 8 0 := by
  have h6 : (6 : F47Sq) ≠ 0 := fun h0 ↦ by
    have h' := congrArg (toNat47 ∘ toF47Pair) h0
    simp only [Function.comp_apply, map_ofNat, map_zero, toNat47_ofNat, toNat47_zero] at h'
    revert h'; decide
  have hmul : toF47Pair ((6 : F47Sq) * (6 : F47Sq)⁻¹) = toF47Pair 1 := by rw [mul_inv_cancel₀ h6]
  rw [map_mul, map_ofNat, map_one] at hmul
  have h68 : (6 : F47Pair) * pair47 8 0 = 1 := by
    apply toNat47_injective; rw [toNat47_mul, toNat47_ofNat, toNat47_pair47, toNat47_one]; decide
  calc
    toF47Pair ((6 : F47Sq)⁻¹) = (pair47 8 0 * (6 : F47Pair)) * toF47Pair ((6 : F47Sq)⁻¹) := by
      rw [mul_comm _ (6 : F47Pair), h68, one_mul]
    _ = pair47 8 0 := by rw [mul_assoc, hmul, mul_one]

/-- $\varepsilon = \gamma^{46 \cdot 8}$ is a primitive $6$-th root of unity in
$\mathbb{F}_{47^2}$. -/
theorem isPrimitiveRoot_ε_six : IsPrimitiveRoot ε 6 := by
  have hε6 : ε ^ 6 = 1 := by
    apply eq_of_toNat47_toF47Pair
    rw [map_pow, map_one, toF47Pair_ε, toNat47_pow, toNat47_pair47, toNat47_one]; decide
  have hε_small (l : ℕ) (hl0 : 0 < l) (hl6 : l < 6) : ε ^ l ≠ 1 := fun h1 ↦ by
    have h' := congrArg (toNat47 ∘ toF47Pair) h1
    simp only [Function.comp_apply, map_pow, map_one, toF47Pair_ε, toNat47_pow,
      toNat47_pair47, toNat47_one] at h'
    interval_cases l <;> revert h' <;> decide
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hε6, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hpow_mod : ε ^ (l % 6) = 1 := by
    have hl' : (ε ^ 6) ^ (l / 6) * ε ^ (l % 6) = 1 := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod l 6]; exact hl
    rwa [hε6, one_pow, one_mul] at hl'
  exact hε_small (l % 6)
    (Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
    (Nat.mod_lt l (by decide)) hpow_mod

private lemma ε_inv_eq_pow_five : ε⁻¹ = ε ^ 5 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact isPrimitiveRoot_ε_six.pow_eq_one)

/-- Shift sequence $s_k$ ($k \in \mathbb{Z} / 6\mathbb{Z}$) from Table 2 of Example 5.4. -/
def example5_4_s (k : ZMod 6) : ℕ :=
  match k.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 3 | _ => 0

/-- Degree sequence $t_k$ ($k \in \mathbb{Z} / 6\mathbb{Z}$) from Table 2 of Example 5.4. -/
def example5_4_t (k : ZMod 6) : ℕ :=
  match k.val with | 0 => 0 | 1 => 5 | 2 => 2 | 3 => 5 | 4 => 0 | _ => 7
/-- Parameter sequence $\tau_k$ ($k \in \mathbb{Z} / 6\mathbb{Z}$) from Table 2 of Example 5.4. -/
def example5_4_τ (k : ZMod 6) : ℕ :=
  match k.val with | 0 => 0 | 1 => 5 | 2 => 0 | 3 => 3 | 4 => 0 | _ => 1
/-- Coset-index map $\pi(k)$ ($k \in \mathbb{Z} / 6\mathbb{Z}$) from Table 2 of Example 5.4. -/
def example5_4_π (k : ZMod 6) : ZMod 6 :=
  match k.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 2 | _ => 2
/-- Multiplier sequence $\lambda_k = \gamma^{46 \pi(k)}$ ($k \in \mathbb{Z} / 6\mathbb{Z}$) from
Table 2 of Example 5.4. -/
noncomputable def example5_4_lam (k : ZMod 6) : F47Sq :=
  match k.val with
  | 0 => 1 | 1 => γ ^ (46 * 2) | 2 => γ ^ 46 | 3 => γ ^ 46 | 4 => γ ^ (46 * 2) | _ => γ ^ (46 * 2)
/-- Polynomial sequence $L_k \in \mathcal{L}_k(t_k, \tau_k; \lambda_k)$ ($k \in \mathbb{Z} /
6\mathbb{Z}$) in Example 5.4. -/
noncomputable def example5_4_L (k : ZMod 6) : F47Sq[X] :=
  match k.val with
  | 0 => 1
  | 1 => C (γ ^ 2) + X ^ 3 * (C (γ ^ (46 * 38)) + X ^ 2)
  | 2 => C (γ ^ (46 * 47)) + X ^ 2
  | 3 => C (γ ^ (46 * 47)) + X ^ 2 + X ^ 5 * C (γ ^ 25)
  | 4 => C (γ ^ 2)
  | _ => C (γ ^ (46 * 46)) + X ^ 6 + X ^ 7 * C (γ ^ 42)

private noncomputable def evalF47Pair (P : F47Sq[X]) (x : F47Pair) : F47Pair :=
  ∑ i ∈ Finset.range (P.natDegree + 1), toF47Pair (P.coeff i) * x ^ i
private lemma toF47Pair_eval (P : F47Sq[X]) (x : F47Sq) :
    toF47Pair (P.eval x) = evalF47Pair P (toF47Pair x) := by
  rw [eval_eq_sum_range, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_pow]
private noncomputable def coeffF47Pair (P : F47Sq[X]) (n : ℕ) : F47Pair := toF47Pair (P.coeff n)

private lemma coeffF47Pair_one (n : ℕ) : coeffF47Pair 1 n = if n = 0 then 1 else 0 := by
  dsimp only [coeffF47Pair]; rw [Polynomial.coeff_one]; split_ifs <;> simp
private lemma coeffF47Pair_C (a : F47Sq) (n : ℕ) :
    coeffF47Pair (C a) n = if n = 0 then toF47Pair a else 0 := by
  dsimp only [coeffF47Pair]; rw [Polynomial.coeff_C]; split_ifs <;> simp
private lemma coeffF47Pair_X_pow (m n : ℕ) : coeffF47Pair (X ^ m) n = if n = m then 1 else 0 := by
  dsimp only [coeffF47Pair]; rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
private lemma coeffF47Pair_add (P Q : F47Sq[X]) (n : ℕ) :
    coeffF47Pair (P + Q) n = coeffF47Pair P n + coeffF47Pair Q n := by
  dsimp only [coeffF47Pair]; rw [Polynomial.coeff_add, map_add]
private lemma coeffF47Pair_X_pow_mul (s : ℕ) (P : F47Sq[X]) (n : ℕ) :
    coeffF47Pair (X ^ s * P) n = if s ≤ n then coeffF47Pair P (n - s) else 0 := by
  dsimp only [coeffF47Pair]; rw [coeff_X_pow_mul']; split_ifs <;> simp
private lemma coeffF47Pair_X_mul (P : F47Sq[X]) (n : ℕ) :
    coeffF47Pair (X * P) n = if 1 ≤ n then coeffF47Pair P (n - 1) else 0 := by
  simpa using coeffF47Pair_X_pow_mul 1 P n
private lemma coeffF47Pair_mul_X_pow (a : F47Sq) (m n : ℕ) :
    coeffF47Pair (C a * X ^ m) n = if n = m then toF47Pair a else 0 := by
  dsimp only [coeffF47Pair]; rw [coeff_C_mul_X_pow]; split_ifs <;> simp
private lemma F47Sq_pow_ne_zero (m : ℕ) : γ ^ m ≠ 0 := by
  have hγ0 : γ ≠ 0 := fun h0 ↦ by
    have h' := congrArg (toNat47 ∘ toF47Pair) h0
    simp only [Function.comp_apply, toF47Pair_γ, map_zero, toNat47_pair47, toNat47_zero] at h'
    revert h'; decide
  exact pow_ne_zero m hγ0
private lemma zmod6_cases {P : ZMod 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (k : ZMod 6) : P k := by
  obtain ⟨v, hv⟩ := k; interval_cases v <;> assumption
private lemma zmod6_val_cases :
    (0 : ZMod 6).val = 0 ∧ (1 : ZMod 6).val = 1 ∧ (2 : ZMod 6).val = 2 ∧
      (3 : ZMod 6).val = 3 ∧ (4 : ZMod 6).val = 4 ∧ (5 : ZMod 6).val = 5 := by decide
private lemma toF47Pair_γ_pow2 : toF47Pair (γ ^ 2) = pair47 34 46 := by
  apply toF47Pair_of_toNat47; rw [map_pow, toF47Pair_γ, toNat47_pow, toNat47_pair47]; decide
private lemma toF47Pair_γ_pow25 : toF47Pair (γ ^ 25) = pair47 23 28 :=
  toF47Pair_of_toNat47 (by
    rw [show (25 : ℕ) = 5 * 5 by decide, pow_mul, map_pow, map_pow, toF47Pair_γ,
      toNat47_pow, toNat47_pow, toNat47_pair47]; decide)
private lemma toF47Pair_γ_pow42 : toF47Pair (γ ^ 42) = pair47 17 2 :=
  toF47Pair_of_toNat47 (by
    rw [show (42 : ℕ) = 7 * 6 by decide, pow_mul, map_pow, map_pow, toF47Pair_γ,
      toNat47_pow, toNat47_pow, toNat47_pair47]; decide)
private lemma toF47Pair_γ_pow92 : toF47Pair (γ ^ 92) = pair47 3 31 :=
  toF47Pair_of_toNat47 (by
    rw [show (92 : ℕ) = 46 * 2 by decide, pow_mul, map_pow, toF47Pair_γ_pow46, toNat47_pow,
      toNat47_pair47]; decide)
private lemma toF47Pair_γ_pow94 : toF47Pair (γ ^ 94) = pair47 35 1 :=
  toF47Pair_of_toNat47 (by
    rw [show (94 : ℕ) = 92 + 2 by decide, pow_add, map_mul, toF47Pair_γ_pow92,
      toF47Pair_γ_pow2, toNat47_mul, toNat47_pair47, toNat47_pair47]; decide)
private lemma toF47Pair_γ_pow1748 : toF47Pair (γ ^ 1748) = pair47 2 36 :=
  toF47Pair_of_toNat47 (by
    rw [show (1748 : ℕ) = 46 * (7 * 5 + 3) by decide, pow_mul, pow_add, pow_mul, map_mul,
      map_pow, map_pow, toF47Pair_γ_pow46, map_pow, toF47Pair_γ_pow46]
    simp only [toNat47_mul, toNat47_pow, toNat47_pair47]; decide)
private lemma toF47Pair_γ_pow2116 : toF47Pair (γ ^ 2116) = pair47 19 16 :=
  toF47Pair_of_toNat47 (by
    rw [show (2116 : ℕ) = 46 * (7 * 6 + 4) by decide, pow_mul, pow_add, pow_mul, map_mul,
      map_pow, map_pow, toF47Pair_γ_pow46, map_pow, toF47Pair_γ_pow46]
    simp only [toNat47_mul, toNat47_pow, toNat47_pair47]; decide)
private lemma toF47Pair_γ_pow2162 : toF47Pair (γ ^ 2162) = pair47 46 18 :=
  toF47Pair_of_toNat47 (by
    rw [show (2162 : ℕ) = 2116 + 46 by decide, pow_add, map_mul, toF47Pair_γ_pow2116,
      toF47Pair_γ_pow46, toNat47_mul, toNat47_pair47, toNat47_pair47]; decide)
private lemma toF47Pair_γ_pow1175 : toF47Pair (γ ^ 1175) = pair47 42 19 :=
  toF47Pair_of_toNat47 (by
    rw [show (1175 : ℕ) = 25 * (7 * 6 + 5) by decide, pow_mul, pow_add, pow_mul, map_mul,
      map_pow, map_pow, toF47Pair_γ_pow25, map_pow, toF47Pair_γ_pow25]
    simp only [toNat47_mul, toNat47_pow, toNat47_pair47]; decide)
private lemma toF47Pair_γ_pow1974 : toF47Pair (γ ^ 1974) = pair47 15 45 :=
  toF47Pair_of_toNat47 (by
    rw [show (1974 : ℕ) = 46 * (7 * 6) + 42 by decide, pow_add, pow_mul, pow_mul, map_mul,
      map_pow, map_pow, toF47Pair_γ_pow46, toF47Pair_γ_pow42, toNat47_mul, toNat47_pow,
      toNat47_pow, toNat47_pair47, toNat47_pair47]; decide)
private lemma toF47Pair_ε_pow2 : toF47Pair (ε ^ 2) = pair47 26 6 :=
  toF47Pair_of_toNat47 (by rw [map_pow, toF47Pair_ε, toNat47_pow, toNat47_pair47]; decide)
private lemma toF47Pair_ε_pow3 : toF47Pair (ε ^ 3) = pair47 46 0 :=
  toF47Pair_of_toNat47 (by rw [map_pow, toF47Pair_ε, toNat47_pow, toNat47_pair47]; decide)
private lemma toF47Pair_ε_pow4 : toF47Pair (ε ^ 4) = pair47 20 41 :=
  toF47Pair_of_toNat47 (by rw [map_pow, toF47Pair_ε, toNat47_pow, toNat47_pair47]; decide)
private lemma toF47Pair_ε_pow5 : toF47Pair (ε ^ 5) = pair47 21 41 :=
  toF47Pair_of_toNat47 (by rw [map_pow, toF47Pair_ε, toNat47_pow, toNat47_pair47]; decide)
private def evalHorner47 (cs : List (ℕ × ℕ)) (x : ℕ × ℕ) : ℕ × ℕ :=
  cs.foldl (fun acc c ↦ add47 (mul47 acc x) c) (0, 0)
private def noRootInCoset47 (cs : List (ℕ × ℕ)) (rhs : ℕ × ℕ) : Bool :=
  (List.range 47).all fun a ↦
    (List.range 47).all fun b ↦
      !(pow47 (a, b) 8 == rhs) || !(evalHorner47 cs (a, b) == (0, 0))
private lemma noRootInCoset47_spec {cs : List (ℕ × ℕ)} {rhs : ℕ × ℕ}
    (h : noRootInCoset47 cs rhs = true) :
    ∀ a ∈ List.range 47, ∀ b ∈ List.range 47,
      pow47 (a, b) 8 = rhs → evalHorner47 cs (a, b) ≠ (0, 0) := by
  intro a ha b hb hp hev
  simp only [noRootInCoset47, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq] at h
  rcases h a ha b hb with h1 | h2
  · exact h1 hp
  · exact h2 hev

private lemma toNat47_poly2 (c0 c1 c2 x : F47Pair) :
    toNat47 (c0 * x ^ 0 + c1 * x ^ 1 + c2 * x ^ 2) =
      evalHorner47 [toNat47 c2, toNat47 c1, toNat47 c0] (toNat47 x) := by
  rw [show c0 * x ^ 0 + c1 * x ^ 1 + c2 * x ^ 2 = ((0 * x + c2) * x + c1) * x + c0 by ring]
  simp only [evalHorner47, List.foldl, toNat47_add, toNat47_mul, toNat47_zero]
private lemma toNat47_poly5 (c0 c1 c2 c3 c4 c5 x : F47Pair) :
    toNat47 (c0 * x ^ 0 + c1 * x ^ 1 + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5) =
      evalHorner47 [toNat47 c5, toNat47 c4, toNat47 c3, toNat47 c2, toNat47 c1, toNat47 c0]
        (toNat47 x) := by
  rw [show c0 * x ^ 0 + c1 * x ^ 1 + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5 =
    (((((0 * x + c5) * x + c4) * x + c3) * x + c2) * x + c1) * x + c0 by ring]
  simp only [evalHorner47, List.foldl, toNat47_add, toNat47_mul, toNat47_zero]
private lemma toNat47_poly7 (c0 c1 c2 c3 c4 c5 c6 c7 x : F47Pair) :
    toNat47 (c0 * x ^ 0 + c1 * x ^ 1 + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5 +
        c6 * x ^ 6 + c7 * x ^ 7) =
      evalHorner47 [toNat47 c7, toNat47 c6, toNat47 c5, toNat47 c4, toNat47 c3, toNat47 c2,
        toNat47 c1, toNat47 c0] (toNat47 x) := by
  rw [show c0 * x ^ 0 + c1 * x ^ 1 + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5 +
    c6 * x ^ 6 + c7 * x ^ 7 =
    (((((((0 * x + c7) * x + c6) * x + c5) * x + c4) * x + c3) * x + c2) * x + c1) * x + c0 by
    ring]
  simp only [evalHorner47, List.foldl, toNat47_add, toNat47_mul, toNat47_zero]

private lemma isCoprime_F47Sq_of_horner (k : ZMod 6) (P : F47Sq[X]) {d : ℕ}
    (hdeg : P.natDegree ≤ d) (cs : List (ℕ × ℕ))
    (hhorner : ∀ x : F47Pair,
      toNat47 (∑ i ∈ Finset.range (d + 1), coeffF47Pair P i * x ^ i) =
        evalHorner47 cs (toNat47 x))
    (hcheck : noRootInCoset47 cs (toNat47 (toF47Pair (ε ^ k.val))) = true) :
    IsCoprime P (X ^ ((47 + 1) / 6) - C (ε ^ k.val)) := by
  have hdvd : 47 + 1 ∣ Nat.card F47Sq - 1 := by rw [natCard_F47Sq]; decide
  rw [isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity hdvd (by decide : 6 ∣ 47 + 1)
    isPrimitiveRoot_ε_six k]
  intro x hx heval
  have hpow : pow47 (toNat47 (toF47Pair x)) 8 = toNat47 (toF47Pair (ε ^ k.val)) := by
    rw [← toNat47_pow, ← map_pow]; exact congrArg (toNat47 ∘ toF47Pair) hx.2
  have hev : evalF47Pair P (toF47Pair x) = 0 := by rw [← toF47Pair_eval, heval, map_zero]
  have hsub : evalF47Pair P (toF47Pair x) =
      ∑ i ∈ Finset.range (d + 1), coeffF47Pair P i * (toF47Pair x) ^ i :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ by
      rw [Finset.mem_range] at hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  refine noRootInCoset47_spec hcheck _ (List.mem_range.mpr (ZMod.val_lt _))
    _ (List.mem_range.mpr (ZMod.val_lt _)) hpow ?_
  change evalHorner47 cs (toNat47 (toF47Pair x)) = (0, 0)
  rw [← hhorner, ← hsub, hev]; exact toNat47_zero

private lemma nat_ne_small :
    (((1 : ℕ) = 0) ↔ False) ∧ (((2 : ℕ) = 0) ↔ False) ∧ (((3 : ℕ) = 0) ↔ False) ∧
    (((4 : ℕ) = 0) ↔ False) ∧ (((5 : ℕ) = 0) ↔ False) ∧ (((6 : ℕ) = 0) ↔ False) ∧
    (((7 : ℕ) = 0) ↔ False) ∧ (((0 : ℕ) = 2) ↔ False) ∧ (((1 : ℕ) = 2) ↔ False) ∧
    (((3 : ℕ) = 2) ↔ False) ∧ (((4 : ℕ) = 2) ↔ False) ∧ (((5 : ℕ) = 2) ↔ False) ∧
    (((0 : ℕ) = 6) ↔ False) ∧ (((1 : ℕ) = 6) ↔ False) ∧ (((2 : ℕ) = 6) ↔ False) ∧
    (((3 : ℕ) = 6) ↔ False) ∧ (((4 : ℕ) = 6) ↔ False) ∧ (((5 : ℕ) = 6) ↔ False) ∧
    (((7 : ℕ) = 6) ↔ False) := by decide

private lemma example5_4_L_isCoprime (k : ZMod 6) :
    IsCoprime (example5_4_L k) (X ^ ((47 + 1) / 6) - C (ε ^ k.val)) := by
  have hval := zmod6_val_cases
  have hne := nat_ne_small
  induction k using zmod6_cases
  · simp only [example5_4_L, hval]; exact isCoprime_one_left
  · refine isCoprime_F47Sq_of_horner 1 _ (d := 5)
      (by simp only [example5_4_L, hval]; compute_degree!)
      [(1, 0), (0, 0), (2, 36), (0, 0), (0, 0), (34, 46)] (fun x ↦ ?_)
      (by simp only [hval, pow_one, toF47Pair_ε, toNat47_pair47]; decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      example5_4_L, hval, coeffF47Pair_add, coeffF47Pair_C, coeffF47Pair_X_pow_mul,
      coeffF47Pair_X_pow]
    rw [toNat47_poly5]; refine congrArg (fun l ↦ evalHorner47 l (toNat47 x)) ?_
    simp only [Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceMul, hne, ite_true, ite_false,
      toF47Pair_γ_pow2, toF47Pair_γ_pow1748, toNat47_add, toNat47_pair47, toNat47_zero,
      toNat47_one]; decide
  · refine isCoprime_F47Sq_of_horner 2 _ (d := 2)
      (by simp only [example5_4_L, hval]; compute_degree!)
      [(1, 0), (0, 0), (46, 18)] (fun x ↦ ?_)
      (by simp only [hval, toF47Pair_ε_pow2, toNat47_pair47]; decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      example5_4_L, hval, coeffF47Pair_add, coeffF47Pair_C, coeffF47Pair_X_pow]
    rw [toNat47_poly2]; refine congrArg (fun l ↦ evalHorner47 l (toNat47 x)) ?_
    simp only [Nat.reduceMul, hne, ite_true, ite_false, toF47Pair_γ_pow2162, toNat47_add,
      toNat47_pair47, toNat47_zero, toNat47_one]; decide
  · refine isCoprime_F47Sq_of_horner 3 _ (d := 5)
      (by simp only [example5_4_L, hval]; compute_degree!)
      [(23, 28), (0, 0), (0, 0), (1, 0), (0, 0), (46, 18)] (fun x ↦ ?_)
      (by simp only [hval, toF47Pair_ε_pow3, toNat47_pair47]; decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      example5_4_L, hval, coeffF47Pair_add, coeffF47Pair_C, coeffF47Pair_X_pow_mul,
      coeffF47Pair_X_pow]
    rw [toNat47_poly5]; refine congrArg (fun l ↦ evalHorner47 l (toNat47 x)) ?_
    simp only [Nat.reduceLeDiff, Nat.reduceMul, hne, ite_true, ite_false, toF47Pair_γ_pow2162,
      toF47Pair_γ_pow25, toNat47_add, toNat47_pair47, toNat47_zero, toNat47_one]; decide
  · simp only [example5_4_L, hval]
    exact ⟨C ((γ ^ 2)⁻¹), 0, by rw [← map_mul, inv_mul_cancel₀ (F47Sq_pow_ne_zero 2), map_one,
      zero_mul, add_zero]⟩
  · refine isCoprime_F47Sq_of_horner 5 _ (d := 7)
      (by simp only [example5_4_L, hval]; compute_degree!)
      [(17, 2), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (19, 16)] (fun x ↦ ?_)
      (by simp only [hval, toF47Pair_ε_pow5, toNat47_pair47]; decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      example5_4_L, hval, coeffF47Pair_add, coeffF47Pair_C, coeffF47Pair_X_pow_mul,
      coeffF47Pair_X_pow]
    rw [toNat47_poly7]; refine congrArg (fun l ↦ evalHorner47 l (toNat47 x)) ?_
    simp only [Nat.reduceLeDiff, Nat.reduceMul, hne, ite_true, ite_false, toF47Pair_γ_pow2116,
      toF47Pair_γ_pow42, toNat47_add, toNat47_pair47, toNat47_zero, toNat47_one]; decide

private lemma coeffF47Pair_C_mul (a : F47Sq) (P : F47Sq[X]) (n : ℕ) :
    coeffF47Pair (C a * P) n = toF47Pair a * coeffF47Pair P n := by
  dsimp only [coeffF47Pair]; rw [Polynomial.coeff_C_mul, map_mul]
private lemma mapReverse_eq_C_mul_of_natDegree_eq (P : F47Sq[X]) (c : F47Sq) (d : ℕ)
    (hd : P.natDegree = d)
    (hcheck : ∀ i ∈ Finset.range (d + 1),
      toNat47 ((coeffF47Pair P (d - i)) ^ 47) = toNat47 (coeffF47Pair (C c * P) i)) :
    P.mapReverse (frobenius F47Sq 47) = C c * P := by
  ext i
  by_cases hi : i ≤ d
  · apply eq_of_toNat47_toF47Pair
    have h1 : toNat47 (toF47Pair ((P.mapReverse (frobenius F47Sq 47)).coeff i)) =
        toNat47 ((coeffF47Pair P (d - i)) ^ 47) := by
      rw [coeff_mapReverse, hd, ite_eq_left hi, frob_F47Sq_apply, map_pow]; rfl
    rw [h1]; exact hcheck i (Finset.mem_range.mpr (by omega))
  · rw [coeff_mapReverse, hd, ite_eq_right hi, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
private lemma mapReverse_C_frob47 (a c : F47Sq)
    (hac : toNat47 (toF47Pair (a ^ 47)) = toNat47 (toF47Pair (c * a))) :
    (C a).mapReverse (frobenius F47Sq 47) = C c * C a := by
  rw [mapReverse_C, frob_F47Sq_apply, ← C_mul]
  exact congrArg C (eq_of_toNat47_toF47Pair hac)
private lemma C_add_X_pow_ne_zero (a : F47Sq) {m : ℕ} (hm : m ≠ 0) : C a + X ^ m ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun p : F47Sq[X] ↦ p.coeff m) h0
  simp only [coeff_add, coeff_C, coeff_X_pow, hm, ↓reduceIte, zero_add, coeff_zero] at hc
  exact one_ne_zero hc
private lemma mem_cosetPolyClassPos_F47Sq (k : ZMod 6) (t τ : ℕ) (hτ0 : τ ≠ 0)
    (hτ_lt : τ < (47 + 1) / 6) (hτ1 : (47 + 1) / 6 - t ≤ τ) (hτ2 : τ ≤ t) (P Q : F47Sq[X])
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hL : example5_4_L k = P + X ^ ((47 + 1) / 6 - τ) * Q)
    (hPdeg : P.natDegree = t - τ)
    (hPrev : P.mapReverse (frobenius F47Sq 47) = C (example5_4_lam k) * P)
    (hQdeg : Q.natDegree = τ + t - (47 + 1) / 6)
    (hQrev : Q.mapReverse (frobenius F47Sq 47) = C (example5_4_lam k * ε ^ k.val) * Q) :
    example5_4_L k ∈ cosetPolyClass 47 6 ε (frobenius F47Sq 47) k t τ (example5_4_lam k) := by
  refine ⟨hτ_lt, Or.inr ⟨hτ1, hτ2⟩, ?_⟩
  rw [ite_eq_right hτ0]
  exact ⟨example5_4_L_isCoprime k, P, Q, hP0, hQ0, hL, hPdeg, hPrev, hQdeg, hQrev⟩

/-- **Example 5.4 (Coset Class Membership)**: for every $k \in \mathbb{Z} / 6\mathbb{Z}$,
$L_k \in \mathcal{L}_k(t_k, \tau_k; \lambda_k)$. -/
theorem example5_4_L_mem_cosetPolyClass (k : ZMod 6) :
    example5_4_L k ∈
      cosetPolyClass 47 6 ε (frobenius F47Sq 47) k (example5_4_t k) (example5_4_τ k)
        (example5_4_lam k) := by
  have hval := zmod6_val_cases
  have hcop := example5_4_L_isCoprime k
  have hne := nat_ne_small
  induction k using zmod6_cases
  · refine ⟨by decide, Or.inl rfl, ?_⟩
    simp only [example5_4_τ, hval, ↓reduceIte]
    refine ⟨one_ne_zero, by simp [example5_4_L, example5_4_t, hval], ?_, hcop⟩
    simp only [example5_4_L, example5_4_lam, hval, C_1, mul_one]; rw [← C_1, mapReverse_C, map_one]
  · let P : F47Sq[X] := C (γ ^ 2)
    let Q : F47Sq[X] := C (γ ^ (46 * 38)) + X ^ 2
    refine mem_cosetPolyClassPos_F47Sq 1 5 5 (by decide) (by decide) (by decide) (by decide) P Q
      (C_ne_zero.mpr (F47Sq_pow_ne_zero _)) (C_add_X_pow_ne_zero _ (by decide)) rfl (by simp [P])
      (mapReverse_C_frob47 _ _ (by
        dsimp only [example5_4_lam]
        simp only [hval, ← pow_mul, Nat.reduceMul, map_mul, toF47Pair_γ_pow94, toF47Pair_γ_pow92,
          toF47Pair_γ_pow2, toNat47_mul, toNat47_pair47]; decide))
      (by dsimp only [Q]; rw [add_comm]; compute_degree!) ?_
    refine mapReverse_eq_C_mul_of_natDegree_eq Q _ 2
      (by dsimp only [Q]; rw [add_comm]; compute_degree!) fun i hi ↦ ?_
    have hmul47 (a b : F47Sq) : toF47Pair (a * b) = toF47Pair a * toF47Pair b := map_mul _ _ _
    rw [Finset.mem_range] at hi; dsimp only [Q, example5_4_lam]
    interval_cases i <;>
      · simp only [hval, Nat.reduceSub, Nat.reduceMul, hne, ite_true, ite_false,
          coeffF47Pair_C_mul, coeffF47Pair_add, coeffF47Pair_C, coeffF47Pair_X_pow, hmul47,
          toF47Pair_γ_pow1748, toF47Pair_γ_pow92, pow_one, toF47Pair_ε, toNat47_add,
          toNat47_mul, toNat47_pow, toNat47_pair47, toNat47_zero, toNat47_one]; decide
  · refine ⟨by decide, Or.inl rfl, ?_⟩
    simp only [example5_4_τ, hval, ↓reduceIte]
    have hdeg : (example5_4_L 2).natDegree = 2 := by
      simp only [example5_4_L, hval]; rw [add_comm]; compute_degree!
    refine ⟨fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega, hdeg, ?_, hcop⟩
    refine mapReverse_eq_C_mul_of_natDegree_eq _ _ 2 hdeg fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; dsimp only [example5_4_L, example5_4_lam]
    interval_cases i <;>
      · simp only [hval, Nat.reduceSub, Nat.reduceMul, hne, ite_true, ite_false,
          coeffF47Pair_C_mul, coeffF47Pair_add, coeffF47Pair_C, coeffF47Pair_X_pow,
          toF47Pair_γ_pow2162, toF47Pair_γ_pow46, toNat47_add, toNat47_mul, toNat47_pow,
          toNat47_pair47, toNat47_zero, toNat47_one]; decide
  · let P : F47Sq[X] := C (γ ^ (46 * 47)) + X ^ 2
    let Q : F47Sq[X] := C (γ ^ 25)
    have hPdeg : P.natDegree = 2 := by dsimp only [P]; rw [add_comm]; compute_degree!
    refine mem_cosetPolyClassPos_F47Sq 3 5 3 (by decide) (by decide) (by decide) (by decide) P Q
      (C_add_X_pow_ne_zero _ (by decide)) (C_ne_zero.mpr (F47Sq_pow_ne_zero _)) rfl
      hPdeg ?_ (natDegree_C _) (mapReverse_C_frob47 _ _ (by
        dsimp only [example5_4_lam]
        simp only [hval, ← pow_mul, Nat.reduceMul, map_mul, toF47Pair_γ_pow1175,
          toF47Pair_γ_pow25, toF47Pair_γ_pow46, toF47Pair_ε_pow3, toNat47_mul,
          toNat47_pair47]; decide))
    refine mapReverse_eq_C_mul_of_natDegree_eq P _ 2 hPdeg fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; dsimp only [P, example5_4_lam]
    interval_cases i <;>
      · simp only [hval, Nat.reduceSub, Nat.reduceMul, hne, ite_true, ite_false,
          coeffF47Pair_C_mul, coeffF47Pair_add, coeffF47Pair_C, coeffF47Pair_X_pow,
          toF47Pair_γ_pow2162, toF47Pair_γ_pow46, toNat47_add, toNat47_mul, toNat47_pow,
          toNat47_pair47, toNat47_zero, toNat47_one]; decide
  · refine ⟨by decide, Or.inl rfl, ?_⟩
    simp only [example5_4_τ, hval, ↓reduceIte]
    refine ⟨C_ne_zero.mpr (F47Sq_pow_ne_zero _),
      by simp [example5_4_L, example5_4_t, hval], ?_, hcop⟩
    refine mapReverse_C_frob47 _ _ ?_; dsimp only [example5_4_L, example5_4_lam]
    simp only [hval, ← pow_mul, Nat.reduceMul, map_mul, toF47Pair_γ_pow94, toF47Pair_γ_pow92,
      toF47Pair_γ_pow2, toNat47_mul, toNat47_pair47]; decide
  · let P : F47Sq[X] := C (γ ^ (46 * 46)) + X ^ 6
    let Q : F47Sq[X] := C (γ ^ 42)
    have hPdeg : P.natDegree = 6 := by dsimp only [P]; rw [add_comm]; compute_degree!
    refine mem_cosetPolyClassPos_F47Sq 5 7 1 (by decide) (by decide) (by decide) (by decide) P Q
      (C_add_X_pow_ne_zero _ (by decide)) (C_ne_zero.mpr (F47Sq_pow_ne_zero _)) rfl
      hPdeg ?_ (natDegree_C _) (mapReverse_C_frob47 _ _ (by
        dsimp only [example5_4_lam]
        simp only [hval, ← pow_mul, Nat.reduceMul, map_mul, toF47Pair_γ_pow1974,
          toF47Pair_γ_pow92, toF47Pair_γ_pow42, toF47Pair_ε_pow5, toNat47_mul,
          toNat47_pair47]; decide))
    refine mapReverse_eq_C_mul_of_natDegree_eq P _ 6 hPdeg fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; dsimp only [P, example5_4_lam]
    interval_cases i <;>
      · simp only [hval, Nat.reduceSub, Nat.reduceMul, hne, ite_true, ite_false,
          coeffF47Pair_C_mul, coeffF47Pair_add, coeffF47Pair_C, coeffF47Pair_X_pow,
          toF47Pair_γ_pow92, toF47Pair_γ_pow2116, toNat47_add, toNat47_mul, toNat47_pow,
          toNat47_pair47, toNat47_zero, toNat47_one]; decide

/-- The explicit $8 \times 6$ transformed column matrix $[M_{ik}]$ in Example 5.4. -/
noncomputable def example5_4_cosetMatrix : Matrix (Fin 8) (Fin 6) F47Sq :=
  ![![1, 0, 0, γ ^ (46 * 47), 0, γ ^ (46 * 46)], ![0, γ ^ 2, 0, 0, 0, 0],
    ![0, 0, γ ^ (46 * 47), 1, 0, 0], ![0, 0, 0, 0, γ ^ 2, 0],
    ![0, γ ^ (46 * 38), 1, 0, 0, 0], ![0, 0, 0, γ ^ 25, 0, 0],
    ![0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, γ ^ 42]]

/-- The explicit $8 \times 6$ output coefficient matrix $[a_{ij}]$ in Example 5.4. -/
noncomputable def example5_4_algMatrix : Matrix (Fin 8) (Fin 6) F47Sq :=
  ![![11 + 37 * γ, 11 + 25 * γ, 31 + 44 * γ, 5 + 10 * γ, 5 + 22 * γ, 32 + 3 * γ],
    ![37 + 39 * γ, 12 + 32 * γ, 22 + 40 * γ, 10 + 8 * γ, 35 + 15 * γ, 25 + 7 * γ],
    ![3 * γ, 19 + 32 * γ, 36 + 12 * γ, 31 + 3 * γ, 35 + 32 * γ, 20 + 12 * γ],
    ![37 + 39 * γ, 35 + 15 * γ, 22 + 40 * γ, 37 + 39 * γ, 35 + 15 * γ, 22 + 40 * γ],
    ![24 + 6 * γ, 24 + 18 * γ, 9 + 14 * γ, 39 + 41 * γ, 14 + 27 * γ, 31 + 35 * γ],
    ![43 + 36 * γ, 4 + 11 * γ, 43 + 36 * γ, 4 + 11 * γ, 43 + 36 * γ, 4 + 11 * γ],
    ![16, 8, 39, 31, 39, 8],
    ![42 + 16 * γ, 27 + 24 * γ, 32 + 8 * γ, 5 + 31 * γ, 20 + 23 * γ, 15 + 39 * γ]]

private lemma example5_4_colPoly_coeff (k : ZMod 6) (i : Fin 8) :
    (X ^ example5_4_s k * example5_4_L k).coeff i.1 =
      example5_4_cosetMatrix i ⟨k.val, val_lt_of_dvd_add_one (by decide : 6 ∣ 47 + 1) k⟩ := by
  have hval := zmod6_val_cases
  apply toF47Pair_injective
  change coeffF47Pair (X ^ example5_4_s k * example5_4_L k) i.1 =
    toF47Pair (example5_4_cosetMatrix i ⟨k.val, val_lt_of_dvd_add_one (by decide : 6 ∣ 47 + 1) k⟩)
  induction k using zmod6_cases <;> fin_cases i <;>
    simp [-map_pow, example5_4_s, example5_4_L, example5_4_cosetMatrix, hval,
      coeffF47Pair_one, coeffF47Pair_C, coeffF47Pair_X_pow, coeffF47Pair_add,
      coeffF47Pair_X_pow_mul, coeffF47Pair_X_mul, coeffF47Pair_mul_X_pow,
      toF47Pair_γ_pow2162, toF47Pair_γ_pow2116, toF47Pair_γ_pow1748,
      toF47Pair_γ_pow25, toF47Pair_γ_pow42, toF47Pair_γ_pow2]

/-- **Example 5.4 (`[M_{ik}]` Verification)**: the column matrix of $X^{s_k} L_k$ equals the
explicit $8 \times 6$ matrix $[M_{ik}]$ of Example 5.4. -/
theorem cosetCoeffMatrix_example5_4_eq :
    cosetCoeffMatrix 47 6 ε (algCoeffMatrix 47 6 ε example5_4_s example5_4_L) =
      example5_4_cosetMatrix := by
  have hval := zmod6_val_cases
  have hdeg (k : ZMod 6) : (X ^ example5_4_s k * example5_4_L k).natDegree < (47 + 1) / 6 := by
    induction k using zmod6_cases <;>
      · simp only [example5_4_s, example5_4_L, hval]; compute_degree!
  ext i k
  have hk_eq : (⟨(k.1 : ZMod 6).val,
      val_lt_of_dvd_add_one (by decide : 6 ∣ 47 + 1) (k.1 : ZMod 6)⟩ : Fin 6) = k :=
    Fin.ext (ZMod.val_natCast_of_lt k.2)
  have hcol := congrArg (fun p : F47Sq[X] ↦ p.coeff i.1)
    (cosetColPoly_algCoeffMatrix natCard_F47Sq (by decide : 6 ∣ 47 + 1) isPrimitiveRoot_ε_six
      hdeg (k.1 : ZMod 6))
  rw [hk_eq, coeff_cosetColPoly, dite_eq_left i.2] at hcol
  rw [hcol, example5_4_colPoly_coeff, hk_eq]

private lemma ε_zpow_neg_mul (a b : ℕ) :
    ε ^ (-((a : ℤ) * (b : ℤ))) = ε ^ ((5 * (a * b)) % 6) := by
  have h6 : (ε ^ 6) ^ ((5 * (a * b)) / 6) * ε ^ ((5 * (a * b)) % 6) =
      ε ^ ((5 * (a * b)) % 6) := by
    rw [isPrimitiveRoot_ε_six.pow_eq_one, one_pow, one_mul]
  conv_lhs =>
    rw [← Nat.cast_mul, zpow_neg, zpow_natCast, ← inv_pow, ε_inv_eq_pow_five, ← pow_mul,
      ← Nat.div_add_mod (5 * (a * b)) 6, pow_add, pow_mul, h6]

/-- **Example 5.4 (`[a_{ij}]` Verification)**: `algCoeffMatrix 47 6 ε example5_4_s example5_4_L`
equals the explicit $8 \times 6$ matrix $[a_{ij}]$ of Example 5.4. -/
theorem algCoeffMatrix_example5_4_eq :
    algCoeffMatrix 47 6 ε example5_4_s example5_4_L = example5_4_algMatrix := by
  have hval := zmod6_val_cases
  ext i j; rw [algCoeffMatrix_apply]; simp_rw [example5_4_colPoly_coeff, ε_zpow_neg_mul]
  apply eq_of_toNat47_toF47Pair; rw [map_mul, Nat.cast_ofNat, toF47Pair_six_inv, map_sum toF47Pair]
  dsimp only [example5_4_cosetMatrix, example5_4_algMatrix]
  rw [Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    simp [hval, Fin.isValue, map_ofNat, toF47Pair_ε, toF47Pair_ε_pow2, toF47Pair_ε_pow3,
      toF47Pair_ε_pow4, toF47Pair_ε_pow5, toF47Pair_γ_pow2162, toF47Pair_γ_pow2116,
      toF47Pair_γ_pow1748, toF47Pair_γ_pow25, toF47Pair_γ_pow42, toF47Pair_γ_pow2, toF47Pair_γ,
      toNat47_add, toNat47_mul, toNat47_pair47, toNat47_one, toNat47_ofNat, add47, mul47]

/-- **Example 5.4 (Permutation Polynomial)**: $X^3 h(X^{46})$ with
$h = \mathrm{algOutputPoly}\ 47\ 6\ \varepsilon\ s\ L$ permutes $\mathbb{F}_{47^2}$. -/
theorem isPermutation_example5_4 :
    (X ^ 3 * (algOutputPoly 47 6 ε example5_4_s example5_4_L).comp (X ^ 46)).IsPermutation := by
  have hval := zmod6_val_cases
  have hdeg : ∀ k : ZMod 6, example5_4_s k + example5_4_t k < (47 + 1) / 6 := fun k ↦ by
    induction k using zmod6_cases <;> decide
  have hlam_case (a b c d e f : ℕ) (h1 : toF47Pair (γ ^ a) = pair47 b c)
      (h2 : toF47Pair (ε ^ d) = pair47 e f)
      (hpow8 : pow47 (b % 47, c % 47) 8 = (e % 47, f % 47)) :
      (γ ^ a) ^ (47 + 1) = 1 ∧ (γ ^ a) ^ ((47 + 1) / 6) = ε ^ d := by
    have h8 : (γ ^ a) ^ ((47 + 1) / 6) = ε ^ d := eq_of_toNat47_toF47Pair (by
      rw [show (47 + 1) / 6 = 8 by decide, map_pow, h1, toNat47_pow, toNat47_pair47, h2,
        toNat47_pair47, hpow8])
    refine ⟨?_, h8⟩
    rw [show 47 + 1 = ((47 + 1) / 6) * 6 by decide, pow_mul, h8, ← pow_mul, mul_comm, pow_mul,
      isPrimitiveRoot_ε_six.pow_eq_one, one_pow]
  have hlam : ∀ k : ZMod 6, example5_4_lam k ∈ cosetOfUnity (47 + 1) 6 ε (example5_4_π k) := by
    intro k; rw [mem_cosetOfUnity_iff]
    induction k using zmod6_cases <;> simp only [example5_4_lam, example5_4_π, hval, Nat.reduceMul]
    · exact ⟨one_pow _, one_pow _⟩
    · exact hlam_case 92 3 31 2 26 6 toF47Pair_γ_pow92 toF47Pair_ε_pow2 (by decide)
    · exact hlam_case 46 28 29 1 27 6 toF47Pair_γ_pow46 (by rw [pow_one, toF47Pair_ε]) (by decide)
    · exact hlam_case 46 28 29 1 27 6 toF47Pair_γ_pow46 (by rw [pow_one, toF47Pair_ε]) (by decide)
    · exact hlam_case 92 3 31 2 26 6 toF47Pair_γ_pow92 toF47Pair_ε_pow2 (by decide)
    · exact hlam_case 92 3 31 2 26 6 toF47Pair_γ_pow92 toF47Pair_ε_pow2 (by decide)
  have hcop_e : ∀ k : ZMod 6,
      Int.gcd ((3 : ℤ) - 2 * (example5_4_s k : ℤ) - (example5_4_t k : ℤ) +
        (example5_4_τ k : ℤ)) ((47 + 1) / 6) = 1 := fun k ↦ by
    induction k using zmod6_cases <;> decide
  have hbij : Function.Bijective (fun k : ZMod 6 ↦ example5_4_π k +
      (((3 : ℤ) - 2 * (example5_4_s k : ℤ) - (example5_4_t k : ℤ) +
        (example5_4_τ k : ℤ) : ℤ) : ZMod 6) * k) := by
    have : Finite (ZMod 6) := Finite.of_fintype (ZMod 6)
    exact Finite.injective_iff_bijective.mp fun k₁ k₂ h ↦ by
      induction k₁ using zmod6_cases <;> induction k₂ using zmod6_cases <;> revert h <;> decide
  exact (isPermutation_algOutputPoly natCard_F47Sq (by decide : 6 ∣ 47 + 1)
    isPrimitiveRoot_ε_six frob_F47Sq_apply (by decide : 0 < 3) (by decide : Nat.Coprime 3 46)
    hdeg hlam example5_4_L_mem_cosetPolyClass hcop_e hbij).1

end Example54

end Papers.arxiv_2204_01545
