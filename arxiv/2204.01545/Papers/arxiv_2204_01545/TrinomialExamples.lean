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

public import Papers.arxiv_2204_01545.TrinomialClasses
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Non-Emptiness Examples for Classes 1, 2, and 3 (Section 4.3)

Formalization of Section 4.3 of Hou and Pallozzi Lavorante, *A General Construction of
Permutation Polynomials of $\mathbb{F}_{q^2}$*, under standard Lean axioms:

- **Class 1 Example (`exists_class1_example_param`, `isPermutation_class1_example`,
  `isPermutation_class1_concrete_q5`)**: parameter existence for $q \equiv 1 \pmod{4}$ and the
  permutation family $X^r (1 + a X^{(q^2 - 1) / 2} - (1 - a) X^{q - 1})$ with concrete witness at
  $q = 5, r = 3$ over `GaloisField 5 2`.
- **Class 2 Example (`isPermutation_class2_example`, `isPermutation_class2_concrete_q5`)**: the
  family $X^r (1 - X^{(q^2 - 1) / 2} + b X^{i_2 (q - 1)})$ with concrete witness at
  $q = 5, r = 3, i_2 = 2$ over `GaloisField 5 2`.
- **Class 3 Example (`isPermutation_class3_example`, `isPermutation_class3_concrete_q8`)**: the
  family $X^r (1 - X^{(q^2 - 1) / 3} + b X^{i_2 (q - 1)})$ for $q = 2^{2 n + 1}$,
  $n \equiv 1 \pmod{3}$, with concrete witness at $q = 8, r = 3, i_2 = 1$ over `GaloisField 2 6`.
-/

@[expose] public section

namespace Papers.arxiv_2204_01545

open Finset Polynomial FiniteField

section ExamplesSection43

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩

private lemma add_pow_of_natCard_eq_sq {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (x y : E) : (x + y) ^ q = x ^ q + y ^ q := by
  let _ : Fintype E := Fintype.ofFinite E
  have hp : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E (ringChar E)⟩
  obtain ⟨n, hcard⟩ := FiniteField.card E (ringChar E)
  obtain ⟨k, _, hqk⟩ := (Nat.dvd_prime_pow hp.out).mp ⟨q, by
    rw [← sq, ← hq, Nat.card_eq_fintype_card, hcard.2]⟩
  rw [hqk]
  exact add_pow_char_pow x y (ringChar E) k

private lemma add_one_mul_sub_one_eq {q : ℕ} (hq2 : 2 ≤ q) : (q + 1) * (q - 1) = q ^ 2 - 1 := by
  zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring

private lemma exists_primRoot_of_dvd_card_sub_one {E : Type*} [Field E] [Finite E] {m : ℕ}
    (hm0 : m ≠ 0) (hm : m ∣ Nat.card E - 1) : ∃ ζ : E, IsPrimitiveRoot ζ m := by
  let _ : Fintype E := Fintype.ofFinite E
  have hcard_pos : 1 < Nat.card E := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf (g : E) = Nat.card E - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hk_dvd : (Nat.card E - 1) / m ∣ Nat.card E - 1 := Nat.div_dvd_of_dvd hm
  have hk_div : (Nat.card E - 1) / ((Nat.card E - 1) / m) = m := Nat.div_div_self hm (by omega)
  have hk0 : (Nat.card E - 1) / m ≠ 0 := fun h0 ↦ by rw [h0] at hk_div; omega
  refine ⟨(g : E) ^ ((Nat.card E - 1) / m), ?_⟩
  have hpr := (IsPrimitiveRoot.iff_orderOf.mpr hord).pow_of_dvd hk0 hk_dvd
  rwa [hk_div] at hpr

private lemma isPrimitiveRoot_neg_one_two {E : Type*} [CommRing E] (h2 : (2 : E) ≠ 0) :
    IsPrimitiveRoot (-1 : E) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by simp, fun l hl ↦ ?_⟩
  rcases Nat.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m, by ring⟩
  · rw [Odd.neg_one_pow ⟨m, rfl⟩] at hl
    exact absurd hl (fun h ↦ h2 (by linear_combination -h))

private lemma coeff_one_add_C_mul_X_pow_one {E : Type*} [CommRing E] (c : E) (m : ℕ) :
    ((1 + C c * X : E[X]) ^ m).coeff 1 = (m : E) * c := by
  have h0 : ∀ k : ℕ, ((1 + C c * X : E[X]) ^ k).coeff 0 = 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, mul_add, mul_one, ← mul_assoc, coeff_add, ihk, coeff_mul_X_zero, add_zero]
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one, ← mul_assoc, coeff_add, ih, coeff_mul_X, coeff_mul_C, h0 m]
    push_cast; ring

private lemma isCoprime_X_pow_add_one_sub_one_iff {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (P : E[X]) :
    IsCoprime P (X ^ (q + 1) - 1) ↔ ∀ x : E, x ^ (q + 1) = 1 → P.eval x ≠ 0 := by
  have h1 := isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity (h := P)
    (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq) (one_dvd (q + 1))
    IsPrimitiveRoot.one (0 : ZMod 1)
  rw [Nat.div_one, ZMod.val_zero, pow_zero, map_one] at h1
  simp only [h1, mem_cosetOfUnity_iff, Nat.div_one, ZMod.val_zero, pow_zero, and_self]

/-- **Section 4.3, Example 1 (Parameter Existence)**: for $|E| = q^2$ with $q \equiv 1 \pmod 4$,
there exists $a \in E^\times$ such that $a^{q - 1} = -1$ and
$((1 + a)/(1 - a))^{(q + 1)/2} = -1$. -/
theorem exists_class1_example_param {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hq4 : q % 4 = 1) :
    ∃ a : E, a ≠ 0 ∧ a ^ (q - 1) = -1 ∧ ((1 + a) / (1 - a)) ^ ((q + 1) / 2) = -1 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hq5 : 5 ≤ q := by omega
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero_of_odd_card hq ⟨q / 2, by omega⟩
  have h2q1_dvd : 2 * (q - 1) ∣ q ^ 2 - 1 := by
    obtain ⟨m, hm⟩ : ∃ m, q = 4 * m + 1 := ⟨q / 4, by omega⟩
    refine ⟨2 * m + 1, ?_⟩
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; rw [hm]; push_cast; ring
  obtain ⟨a₀, ha₀_pr⟩ := exists_primRoot_of_dvd_card_sub_one (by omega : 2 * (q - 1) ≠ 0)
    (by rwa [hq])
  have ha₀_ne : a₀ ≠ 0 := ha₀_pr.ne_zero (by omega)
  have ha₀_q1 : a₀ ^ (q - 1) = -1 := by
    have h := eps_half_eq_neg_one (by omega : 0 < 2 * (q - 1)) ⟨q - 1, rfl⟩ ha₀_pr
    rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord_g : orderOf (g : E) = q ^ 2 - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hq]
  let tf : Fin (q - 1) → E := fun k ↦ (g : E) ^ ((q + 1) * k.1)
  have htf_inj : Function.Injective tf := by
    intro k₁ k₂ hkk
    suffices hle : ∀ u v : Fin (q - 1), u.1 ≤ v.1 → tf u = tf v → u = v by
      rcases le_total k₁.1 k₂.1 with h12 | h21
      · exact hle k₁ k₂ h12 hkk
      · exact (hle k₂ k₁ h21 hkk.symm).symm
    intro u v huv heq
    have hpow1 : (g : E) ^ ((q + 1) * (v.1 - u.1)) = 1 :=
      mul_right_cancel₀ (pow_ne_zero ((q + 1) * u.1) (Units.ne_zero g)) (by
        rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel huv, one_mul]; exact heq.symm)
    have hdvd_uv : q - 1 ∣ v.1 - u.1 := by
      have hdvd_g : q ^ 2 - 1 ∣ (q + 1) * (v.1 - u.1) := by
        rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one hpow1
      rw [← add_one_mul_sub_one_eq hq2] at hdvd_g
      exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q + 1) hdvd_g
    exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hdvd_uv (by omega); omega)
  have htf_ne (k : Fin (q - 1)) : tf k ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
  have htf_q (k : Fin (q - 1)) : (tf k) ^ q = tf k := by
    dsimp only [tf]
    rw [← pow_mul, show (q + 1) * k.1 * q = (q ^ 2 - 1) * k.1 + (q + 1) * k.1 by
      zify [show 1 ≤ q ^ 2 by nlinarith]; ring,
      pow_add, pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow, one_mul]
  have ha_props (k : Fin (q - 1)) :
      tf k * a₀ ≠ 0 ∧ (tf k * a₀) ^ (q - 1) = -1 ∧ 1 - tf k * a₀ ≠ 0 ∧
      (((1 + tf k * a₀) / (1 - tf k * a₀)) ^ ((q + 1) / 2) = 1 ∨
        ((1 + tf k * a₀) / (1 - tf k * a₀)) ^ ((q + 1) / 2) = -1) := by
    have hne : tf k * a₀ ≠ 0 := mul_ne_zero (htf_ne k) ha₀_ne
    have hq1 : (tf k * a₀) ^ (q - 1) = -1 := by
      rw [mul_pow, ha₀_q1, mul_neg_one, neg_inj]
      exact mul_right_cancel₀ (htf_ne k) (by
        rw [← pow_succ, show q - 1 + 1 = q by omega, one_mul, htf_q k])
    have h1m : 1 - tf k * a₀ ≠ 0 := fun h0 ↦ h2_ne (by
      have heq1 : tf k * a₀ = 1 := (sub_eq_zero.mp h0).symm
      rw [heq1, one_pow] at hq1; linear_combination hq1)
    have h1p : 1 + tf k * a₀ ≠ 0 := fun h0 ↦ h2_ne (by
      have heq1 : tf k * a₀ = -1 := eq_neg_of_add_eq_zero_right h0
      have hq_even : Even (q - 1) := ⟨(q - 1) / 2, by omega⟩
      rw [heq1, hq_even.neg_one_pow] at hq1; linear_combination hq1)
    have haq_neg : (tf k * a₀) ^ q = -(tf k * a₀) := by
      rw [show q = 1 + (q - 1) by omega, pow_add, pow_one, hq1]; ring
    have hpow_q1 : ((1 + tf k * a₀) / (1 - tf k * a₀)) ^ (q + 1) = 1 := by
      rw [pow_succ, div_pow, add_pow_of_natCard_eq_sq hq 1 (tf k * a₀), one_pow,
        show (1 - tf k * a₀) ^ q = 1 - (tf k * a₀) ^ q by
          rw [sub_eq_add_neg, add_pow_of_natCard_eq_sq hq, one_pow,
            Odd.neg_pow ⟨q / 2, by omega⟩, ← sub_eq_add_neg],
        haq_neg, sub_neg_eq_add, ← sub_eq_add_neg]
      field_simp [h1m, h1p]
    have hsq1 : (((1 + tf k * a₀) / (1 - tf k * a₀)) ^ ((q + 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel ⟨(q + 1) / 2, by omega⟩, hpow_q1]
    exact ⟨hne, hq1, h1m, sq_eq_one_iff.mp hsq1⟩
  by_contra hnone; push Not at hnone
  let m := (q + 1) / 2
  let P : E[X] := (1 + C a₀ * X) ^ m - (1 - C a₀ * X) ^ m
  have hP_coeff1 : P.coeff 1 = ((2 * m : ℕ) : E) * a₀ := by
    dsimp only [P]
    rw [coeff_sub, show (1 - C a₀ * X : E[X]) = 1 + C (-a₀) * X by simp [sub_eq_add_neg],
      coeff_one_add_C_mul_X_pow_one, coeff_one_add_C_mul_X_pow_one]
    push_cast; ring
  have h2m_ne : ((2 * m : ℕ) : E) ≠ 0 := by
    have h2m_eq : 2 * m = q + 1 := by dsimp only [m]; omega
    rw [h2m_eq]; intro h0
    have hdvd_char : ringChar E ∣ q + 1 := (CharP.cast_eq_zero_iff E (ringChar E) (q + 1)).mp h0
    have hprime := CharP.char_is_prime E (ringChar E)
    obtain ⟨n, hcard⟩ := FiniteField.card E (ringChar E)
    have hdvd_q : ringChar E ∣ q := hprime.dvd_of_dvd_pow (by
      rw [← hq, Nat.card_eq_fintype_card, hcard.2]; exact dvd_pow_self _ (Nat.ne_of_gt n.pos))
    have hdvd_1 := Nat.dvd_sub hdvd_char hdvd_q
    rw [Nat.add_sub_cancel_left] at hdvd_1
    exact Nat.Prime.not_dvd_one hprime hdvd_1
  have hP_ne : P ≠ 0 := fun h0 ↦ mul_ne_zero h2m_ne ha₀_ne (by rw [← hP_coeff1, h0, coeff_zero])
  have hP_deg : P.natDegree ≤ m := by
    dsimp only [P]; refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans natDegree_pow_le ?_
      have : (1 + C a₀ * X : E[X]).natDegree ≤ 1 := by compute_degree!
      nlinarith
    · refine le_trans natDegree_pow_le ?_
      have : (1 - C a₀ * X : E[X]).natDegree ≤ 1 := by compute_degree!
      nlinarith
  have hmem_roots (k : Fin (q - 1)) : tf k ∈ P.roots := by
    obtain ⟨hne, hq1, h1m, hpm⟩ := ha_props k
    have heq1 : ((1 + tf k * a₀) / (1 - tf k * a₀)) ^ m = 1 :=
      hpm.resolve_right (hnone (tf k * a₀) hne hq1)
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero m h1m)] at heq1
    rw [mem_roots hP_ne, IsRoot, eval_sub, eval_pow, eval_pow, eval_add, eval_sub,
      eval_one, eval_mul, eval_C, eval_X, mul_comm a₀, sub_eq_zero]
    exact heq1
  have hcard_le : q - 1 ≤ P.roots.card := by
    have hsub : Finset.univ.image tf ⊆ P.roots.toFinset := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Multiset.mem_toFinset.mpr (hmem_roots k)
    calc q - 1 = (Finset.univ : Finset (Fin (q - 1))).card := (Fintype.card_fin (q - 1)).symm
      _ = (Finset.univ.image tf).card := (Finset.card_image_of_injective _ htf_inj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
  have := le_trans hcard_le (Polynomial.card_roots' P)
  dsimp only [m] at hP_deg; omega

/-- **Section 4.3, Example 1**: for $|E| = q^2$ with $q \equiv 1 \pmod 4$, $a \in E^\times$
satisfying $a^{q - 1} = -1$ and $((1 + a)/(1 - a))^{(q + 1)/2} = -1$, and $r > 0$ with
$\gcd(r, q - 1) = \gcd(r - 1, (q + 1)/2) = 1$,
$X^r (1 + a X^{(q^2 - 1)/2} - (1 - a) X^{q - 1})$ permutes $E$. -/
theorem isPermutation_class1_example {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hq4 : q % 4 = 1)
    {a : E} (ha : a ≠ 0) (ha_q : a ^ (q - 1) = -1)
    (ha_half : ((1 + a) / (1 - a)) ^ ((q + 1) / 2) = -1)
    {r : ℕ} (hr : 0 < r) (hcop_r : Nat.Coprime r (q - 1))
    (hcop_e : Int.gcd ((r : ℤ) - 1) ((q + 1) / 2) = 1) :
    (X ^ r * (1 + C a * X ^ ((q ^ 2 - 1) / 2) - C (1 - a) * X ^ (q - 1))).IsPermutation := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero_of_odd_card hq ⟨q / 2, by omega⟩
  have h1_sub_ne : 1 - a ≠ 0 := fun h0 ↦ h2_ne (by
    have ha1 : a = 1 := (sub_eq_zero.mp h0).symm
    rw [ha1, one_pow] at ha_q; linear_combination ha_q)
  have hε : IsPrimitiveRoot (-1 : E) 2 := isPrimitiveRoot_neg_one_two h2_ne
  have h1b : ((1 - a) / -(1 - a)) ^ (q + 1) = 1 := by
    rw [div_neg_self h1_sub_ne, Even.neg_one_pow ⟨(q + 1) / 2, by omega⟩]
  have hcop_h : IsCoprime
      (1 + C a * X ^ ((q + 1) / 2) + C (-(1 - a)) * X ^ (1 + 0 * ((q + 1) / 2)) : E[X])
      (X ^ (q + 1) - 1) := by
    rw [isCoprime_X_pow_add_one_sub_one_iff hq]; intro x hx1
    have hx_sq : (x ^ ((q + 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel ⟨(q + 1) / 2, by omega⟩, hx1]
    simp only [zero_mul, add_zero, pow_one, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    rcases sq_eq_one_iff.mp hx_sq with hpos | hneg
    · rw [hpos, mul_one]; intro h0
      have hx_eq : x = (1 + a) / (1 - a) := by rw [eq_div_iff h1_sub_ne]; linear_combination -h0
      have hcontra : (-1 : E) = 1 := by
        calc (-1 : E) = ((1 + a) / (1 - a)) ^ ((q + 1) / 2) := ha_half.symm
          _ = x ^ ((q + 1) / 2) := by rw [← hx_eq]
          _ = 1 := hpos
      exact h2_ne (by linear_combination -hcontra)
    · rw [hneg, mul_neg_one]; intro h0
      have hx_eq : x = 1 := mul_right_cancel₀ h1_sub_ne (by linear_combination -h0)
      rw [hx_eq, one_pow] at hneg; exact h2_ne (by linear_combination hneg)
  have hv : ((1 + a) / (1 - a)) ^ ((q + 1) / 2) = (-1 : E) ^ (1 : ZMod 2).val := by
    rw [ZMod.val_one, pow_one, ha_half]
  have hbij : Function.Bijective
      (fun k : ZMod 2 ↦
        (-((0 : ZMod 2) * (((q + 1) / 2 : ℕ) : ZMod 2)) + ((r : ZMod 2) - (1 : ZMod 2))) * k +
          (if k.val % 2 = 0 then (0 : ZMod 2) else 1) * (1 : ZMod 2)) := by
    have hr_odd : Odd r := by
      rw [← Nat.not_even_iff_odd]; rintro ⟨m, rfl⟩
      have h2g : 2 ∣ Nat.gcd (m + m) (q - 1) := Nat.dvd_gcd ⟨m, by ring⟩ ⟨(q - 1) / 2, by omega⟩
      rw [hcop_r.gcd_eq_one] at h2g; omega
    have hr_mod2 : (r : ZMod 2) = 1 := by
      rcases hr_odd with ⟨m, rfl⟩; push_cast
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul, zero_add]
    convert Function.bijective_id
    rename_i k; simp only [hr_mod2, zero_mul, neg_zero, sub_self, zero_add, mul_one]
    fin_cases k <;> decide
  have hperm := isPermutation_trinomial_class1 hq ⟨(q + 1) / 2, by omega⟩ hε
    (by decide : 0 < 1) (by omega : 1 < (q + 1) / 2) (dvd_refl 2) (by decide : 0 < 2)
    ha (neg_ne_zero.mpr h1_sub_ne) ha_q h1b hcop_h hr hcop_r (by simpa using hcop_e) hv hbij
  convert hperm using 2; simp only [zero_mul, add_zero, mul_one, C_neg, neg_mul, sub_eq_add_neg]

/-- **Section 4.3, Example 1 (Concrete Witness at $q = 5, r = 3$)**: over $\mathbb{F}_{5^2}$
(`GaloisField 5 2`), there exists $a \neq 0$ with $a^4 = -1$ and $((1 + a)/(1 - a))^3 = -1$
such that $X^3 (1 + a X^{12} - (1 - a) X^4)$ permutes $\mathbb{F}_{5^2}$. -/
theorem isPermutation_class1_concrete_q5 :
    ∃ a : GaloisField 5 2,
      a ≠ 0 ∧ a ^ (5 - 1) = -1 ∧ ((1 + a) / (1 - a)) ^ ((5 + 1) / 2) = -1 ∧
      (X ^ 3 * (1 + C a * X ^ ((5 ^ 2 - 1) / 2) - C (1 - a) * X ^ (5 - 1))).IsPermutation := by
  have hq : Nat.card (GaloisField 5 2) = 5 ^ 2 := GaloisField.card 5 2 (by decide)
  obtain ⟨a, ha, ha_q, ha_half⟩ := exists_class1_example_param hq (by decide)
  exact ⟨a, ha, ha_q, ha_half,
    isPermutation_class1_example hq (by decide) ha ha_q ha_half (by decide) (by decide) (by decide)⟩

/-- **Section 4.3, Example 2**: for $|E| = q^2$ with $q \equiv 1 \pmod 4$, even
$0 < i_2 < (q + 1)/2$, $b \in E^\times$ with $(2 / b)^{(q + 1)/2} = 1$, and $r > 0$ with
$\gcd(r, q - 1) = \gcd(r - i_2, (q + 1)/2) = \gcd(r - 2 i_2, (q + 1)/2) = 1$,
$X^r (1 - X^{(q^2 - 1)/2} + b X^{i_2 (q - 1)})$ permutes $E$. -/
theorem isPermutation_class2_example {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hq4 : q % 4 = 1)
    {i₂ : ℕ} (hi₂_pos : 0 < i₂) (hi₂_lt : i₂ < (q + 1) / 2) (hi₂_even : Even i₂)
    {b : E} (hb : b ≠ 0) (hb_half : ((2 : E) / b) ^ ((q + 1) / 2) = 1)
    {r : ℕ} (hr : 0 < r) (hcop_r : Nat.Coprime r (q - 1))
    (hcop_e1 : Int.gcd ((r : ℤ) - (i₂ : ℤ)) ((q + 1) / 2) = 1)
    (hcop_e2 : Int.gcd ((r : ℤ) - 2 * (i₂ : ℤ)) ((q + 1) / 2) = 1) :
    (X ^ r * (1 - X ^ ((q ^ 2 - 1) / 2) + C b * X ^ (i₂ * (q - 1)))).IsPermutation := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero_of_odd_card hq ⟨q / 2, by omega⟩
  have hε : IsPrimitiveRoot (-1 : E) 2 := isPrimitiveRoot_neg_one_two h2_ne
  have hm_odd : Odd ((q + 1) / 2) := ⟨(q - 1) / 4, by omega⟩
  have hθ : ((2 : E) / b) ^ ((q + 1) / 2) = (-1 : E) ^ (0 : ZMod 2).val := by
    rw [ZMod.val_zero, pow_zero, hb_half]
  have hcop_h : IsCoprime
      (1 - X ^ ((q + 1) / 2) + C b * X ^ (i₂ + 0 * ((q + 1) / 2)) : E[X])
      (X ^ (q + 1) - 1) := by
    rw [isCoprime_X_pow_add_one_sub_one_iff hq]; intro x hx1
    have hx_ne : x ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hx1, h0, zero_pow (Nat.succ_ne_zero q)])
    have hx_sq : (x ^ ((q + 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel ⟨(q + 1) / 2, by omega⟩, hx1]
    simp only [zero_mul, add_zero, eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    rcases sq_eq_one_iff.mp hx_sq with hpos | hneg
    · rw [hpos, sub_self, zero_add]; exact mul_ne_zero hb (pow_ne_zero i₂ hx_ne)
    · rw [hneg]; intro h0
      have hxi : x ^ i₂ = -(2 : E) / b := by rw [eq_div_iff hb]; linear_combination h0
      have h1 : (1 : E) = (x ^ i₂) ^ ((q + 1) / 2) := by
        rw [← pow_mul, mul_comm i₂, pow_mul, hneg, hi₂_even.neg_one_pow]
      have h2 : (-(2 : E) / b) ^ ((q + 1) / 2) = -1 := by
        rw [neg_div, hm_odd.neg_pow, hb_half]
      rw [hxi, h2] at h1; exact h2_ne (by linear_combination h1)
  have hbij : Function.Bijective
      (fun k : ZMod 2 ↦
        if k.val % 2 = 0 then
          (-2 * (0 : ZMod 2) * (((q + 1) / 2 : ℕ) : ZMod 2) +
            ((r : ZMod 2) - 2 * (i₂ : ZMod 2))) * k + 2 * (0 : ZMod 2)
        else
          (-((0 : ZMod 2) * (((q + 1) / 2 : ℕ) : ZMod 2)) +
            ((r : ZMod 2) - (i₂ : ZMod 2))) * k + (0 : ZMod 2)) := by
    have hr_odd : Odd r := by
      rw [← Nat.not_even_iff_odd]; rintro ⟨m, rfl⟩
      have h2g : 2 ∣ Nat.gcd (m + m) (q - 1) := Nat.dvd_gcd ⟨m, by ring⟩ ⟨(q - 1) / 2, by omega⟩
      rw [hcop_r.gcd_eq_one] at h2g; omega
    have hr_mod2 : (r : ZMod 2) = 1 := by
      rcases hr_odd with ⟨m, rfl⟩; push_cast
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul, zero_add]
    have hi_mod2 : (i₂ : ZMod 2) = 0 := by
      rcases hi₂_even with ⟨m, hm⟩
      rw [hm, ← two_mul, Nat.cast_mul]; have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    convert Function.bijective_id
    rename_i k; simp only [hr_mod2, hi_mod2, zero_mul, neg_zero, sub_zero, mul_zero, add_zero]
    fin_cases k <;> decide
  have hperm := isPermutation_trinomial_class2 hq ⟨(q + 1) / 2, by omega⟩ hε
    hi₂_pos hi₂_lt (dvd_refl 2) (by decide : 0 < 2) hb hθ hcop_h hr hcop_r
    (by simpa using hcop_e1) (by simpa using hcop_e2) hbij
  simpa [mul_comm (q - 1) i₂] using hperm

/-- **Section 4.3, Example 2 (Concrete Witness at $q = 5, r = 3, i_2 = 2$)**: over
$\mathbb{F}_{5^2}$ (`GaloisField 5 2`), $b = 2 \neq 0$ satisfies $(2 / b)^3 = 1$ and
$X^3 (1 - X^{12} + b X^8)$ permutes $\mathbb{F}_{5^2}$. -/
theorem isPermutation_class2_concrete_q5 :
    ∃ b : GaloisField 5 2,
      b ≠ 0 ∧ ((2 : GaloisField 5 2) / b) ^ ((5 + 1) / 2) = 1 ∧
      (X ^ 3 * (1 - X ^ ((5 ^ 2 - 1) / 2) + C b * X ^ (2 * (5 - 1)))).IsPermutation := by
  have hq : Nat.card (GaloisField 5 2) = 5 ^ 2 := GaloisField.card 5 2 (by decide)
  have hb : (2 : GaloisField 5 2) ≠ 0 := by
    have h5 : (5 : GaloisField 5 2) = 0 := by exact_mod_cast CharP.cast_eq_zero (GaloisField 5 2) 5
    intro h2; rw [show (5 : GaloisField 5 2) = 1 + 2 * 2 by norm_num, h2, mul_zero, add_zero] at h5
    exact one_ne_zero h5
  have hb_half : ((2 : GaloisField 5 2) / 2) ^ ((5 + 1) / 2) = 1 := by rw [div_self hb, one_pow]
  exact ⟨2, hb, hb_half,
    isPermutation_class2_example hq (by decide) (by decide) (by decide) ⟨1, rfl⟩ hb hb_half
      (by decide) (by decide) (by decide) (by decide)⟩

/-- **Section 4.3, Example 3**: for $q = 2^{2 n + 1}$ with $n \equiv 1 \pmod 3$
($9 \mid q + 1$), $|E| = q^2$, $\varepsilon \in E$ a primitive $3$-rd root of unity,
$0 < i_2 < (q + 1) / 3$ with $i_2 \not\equiv 0, r, (q + 1) / 3 \pmod 3$, $b \in E^\times$ with
$((1 - \varepsilon) / b)^{(q + 1) / 3} = 1$, and $r > 0$ with
$\gcd(r, q - 1) = \gcd(r - i_2, (q + 1) / 3) = \gcd(r - 2 i_2, (q + 1) / 3) = 1$,
$X^r (1 - X^{(q^2 - 1) / 3} + b X^{i_2 (q - 1)})$ permutes $E$. -/
theorem isPermutation_class3_example {E : Type*} [Field E] [Finite E] {n : ℕ}
    (hn : n % 3 = 1) (hq : Nat.card E = (2 ^ (2 * n + 1)) ^ 2)
    {ε : E} (hε : IsPrimitiveRoot ε 3)
    {i₂ : ℕ} (hi₂_pos : 0 < i₂) (hi₂_lt : i₂ < (2 ^ (2 * n + 1) + 1) / 3)
    {r : ℕ} (hr : 0 < r)
    (hi₂_mod0 : i₂ % 3 ≠ 0) (hi₂_modr : i₂ % 3 ≠ r % 3)
    (hi₂_modq : i₂ % 3 ≠ ((2 ^ (2 * n + 1) + 1) / 3) % 3)
    {b : E} (hb : b ≠ 0)
    (hb_third : ((1 - ε) / b) ^ ((2 ^ (2 * n + 1) + 1) / 3) = 1)
    (hcop_r : Nat.Coprime r (2 ^ (2 * n + 1) - 1))
    (hcop_e1 : Int.gcd ((r : ℤ) - (i₂ : ℤ)) ((2 ^ (2 * n + 1) + 1) / 3) = 1)
    (hcop_e2 : Int.gcd ((r : ℤ) - 2 * (i₂ : ℤ)) ((2 ^ (2 * n + 1) + 1) / 3) = 1) :
    (X ^ r * (1 - X ^ (((2 ^ (2 * n + 1)) ^ 2 - 1) / 3) +
      C b * X ^ (i₂ * (2 ^ (2 * n + 1) - 1)))).IsPermutation := by
  let q := 2 ^ (2 * n + 1)
  have h3_aux : ∀ k : ℕ, 3 ∣ 2 ^ (2 * k + 1) + 1 := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      rcases ih with ⟨m, hm⟩; refine ⟨4 * m - 1, ?_⟩
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
      omega
  have h3q1 : 3 ∣ q + 1 := h3_aux n
  have h2_zero : (2 : E) = 0 := by
    let _ : Fintype E := Fintype.ofFinite E
    have hp := CharP.char_is_prime E (ringChar E)
    obtain ⟨m, hcard⟩ := FiniteField.card E (ringChar E)
    rw [← Nat.card_eq_fintype_card, hq] at hcard
    have hdvd2 : ringChar E ∣ 2 := hp.dvd_of_dvd_pow (n := (2 * n + 1) * 2) (by
      rw [pow_mul, hcard.2]; exact dvd_pow_self _ (Nat.ne_of_gt m.pos))
    have hchar2 : ringChar E = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp.ne_one
    change ((2 : ℕ) : E) = 0; rw [← hchar2]; exact CharP.cast_eq_zero E (ringChar E)
  have hneg_eq (x : E) : -x = x := by linear_combination -x * h2_zero
  have hε_ne : ε ≠ 0 := hε.ne_zero (by decide)
  have hε_inv : ε ^ 2 = ε⁻¹ :=
    mul_right_cancel₀ hε_ne (by rw [← pow_succ, hε.pow_eq_one, inv_mul_cancel₀ hε_ne])
  have hη : ((1 - ε ^ 1) / b) ^ ((q + 1) / 3) = ε ^ (0 : ZMod 3).val := by
    rw [pow_one, ZMod.val_zero, pow_zero, hb_third]
  have hcop_h : IsCoprime
      (1 - X ^ (1 * ((q + 1) / 3)) + C b * X ^ (i₂ + 0 * ((q + 1) / 3)) : E[X])
      (X ^ (q + 1) - 1) := by
    rw [isCoprime_X_pow_add_one_sub_one_iff hq]; intro x hx1
    have hx_ne : x ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hx1, h0, zero_pow (Nat.succ_ne_zero q)])
    have hx_cube : (x ^ ((q + 1) / 3)) ^ 3 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel h3q1, hx1]
    obtain ⟨m, hm⟩ := exists_eps_pow_of_pow_eq_one (by decide : 0 < 3) hε hx_cube
    simp only [one_mul, zero_mul, add_zero, eval_add, eval_sub, eval_one, eval_mul, eval_C,
      eval_pow, eval_X]
    have hm_lt : m.val < 3 := m.2
    interval_cases hmv : m.val
    · rw [pow_zero] at hm; rw [hm, sub_self, zero_add]; exact mul_ne_zero hb (pow_ne_zero i₂ hx_ne)
    · rw [pow_one] at hm; rw [hm]; intro h0
      have hxi : x ^ i₂ = (1 - ε) / b := by
        have h1 : b * x ^ i₂ = -(1 - ε) := eq_neg_of_add_eq_zero_right h0
        rw [hneg_eq, mul_comm] at h1; exact (eq_div_iff hb).mpr h1
      have h1 : ε ^ i₂ = 1 := by
        calc ε ^ i₂ = (x ^ ((q + 1) / 3)) ^ i₂ := by rw [hm]
          _ = (x ^ i₂) ^ ((q + 1) / 3) := by rw [← pow_mul, mul_comm _ i₂, pow_mul]
          _ = ((1 - ε) / b) ^ ((q + 1) / 3) := by rw [hxi]
          _ = 1 := hb_third
      exact hi₂_mod0 (Nat.mod_eq_zero_of_dvd (hε.dvd_of_pow_eq_one i₂ h1))
    · rw [hε_inv] at hm; rw [hm]; intro h0
      have hxi : x ^ i₂ = ε⁻¹ * ((1 - ε) / b) := by
        have hsub : 1 - ε⁻¹ = ε⁻¹ * (1 - ε) := by
          calc 1 - ε⁻¹ = ε * ε⁻¹ - ε⁻¹ := by rw [mul_inv_cancel₀ hε_ne]
            _ = -(ε⁻¹ * (1 - ε)) := by ring
            _ = ε⁻¹ * (1 - ε) := hneg_eq _
        have h1 : b * x ^ i₂ = -(1 - ε⁻¹) := eq_neg_of_add_eq_zero_right h0
        rw [hneg_eq, hsub, mul_comm] at h1; rw [mul_div_assoc', eq_div_iff hb]; exact h1
      have heq_pow : ε ^ (-((i₂ : ℤ))) = ε ^ (-(((q + 1) / 3 : ℕ) : ℤ)) := by
        calc ε ^ (-((i₂ : ℤ))) = (ε⁻¹) ^ i₂ := by rw [zpow_neg, zpow_natCast, inv_pow]
          _ = (x ^ i₂) ^ ((q + 1) / 3) := by rw [← hm, ← pow_mul, mul_comm _ i₂, pow_mul]
          _ = (ε⁻¹ * ((1 - ε) / b)) ^ ((q + 1) / 3) := by rw [hxi]
          _ = (ε⁻¹) ^ ((q + 1) / 3) * 1 := by rw [mul_pow, hb_third]
          _ = ε ^ (-(((q + 1) / 3 : ℕ) : ℤ)) := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
      have hpow_eq : ε ^ i₂ = ε ^ ((q + 1) / 3) := by
        have := congrArg Inv.inv heq_pow
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_inv, inv_inv] at this; exact this
      have hdvd3 : 3 ∣ (q + 1) / 3 - i₂ := hε.dvd_of_pow_eq_one _ (mul_right_cancel₀
        (pow_ne_zero i₂ hε_ne) (by
          rw [← pow_add, Nat.sub_add_cancel (by dsimp only [q] at *; omega), one_mul]
          exact hpow_eq.symm))
      dsimp only [q] at hdvd3; omega
  have h9_aux : ∀ m : ℕ, 9 ∣ 2 ^ (2 * (3 * m + 1) + 1) + 1 := by
    intro m; induction m with
    | zero => decide
    | succ m ih =>
      rcases ih with ⟨c, hc⟩; refine ⟨64 * c - 7, ?_⟩
      have hpow : 2 ^ (2 * (3 * (m + 1) + 1) + 1) = 64 * 2 ^ (2 * (3 * m + 1) + 1) := by ring
      omega
  have h9_dvd : 9 ∣ q + 1 := by
    obtain ⟨m, hm⟩ : ∃ m, n = 3 * m + 1 := ⟨n / 3, by omega⟩
    dsimp only [q]; rw [hm]; exact h9_aux m
  have hm_mod3 : (((q + 1) / 3 : ℕ) : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff ((q + 1) / 3) 3).mpr (by omega)
  have hq1_mod3 : ((q + 1 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff (q + 1) 3).mpr h3q1
  have hbij : Function.Bijective
      (fun k : ZMod 3 ↦
        if k.val % 3 = 0 then
          (-2 * (0 : ZMod 3) * (((q + 1) / 3 : ℕ) : ZMod 3) +
            ((r : ZMod 3) - 2 * (i₂ : ZMod 3))) * k -
            (1 : ZMod 3) * (((q + 1) / 3 : ℕ) : ZMod 3) +
            (((q + 1) / Nat.gcd 2 3 : ℕ) : ZMod 3) + 2 * (0 : ZMod 3)
        else if k.val % 3 = 1 then
          (-((0 : ZMod 3) * (((q + 1) / 3 : ℕ) : ZMod 3)) +
            ((r : ZMod 3) - (i₂ : ZMod 3))) * k -
            (1 : ZMod 3) * (((q + 1) / 3 : ℕ) : ZMod 3) +
            (((q + 1) / Nat.gcd 2 3 : ℕ) : ZMod 3) + (0 : ZMod 3)
        else
          (-((0 : ZMod 3) * (((q + 1) / 3 : ℕ) : ZMod 3)) +
            ((r : ZMod 3) - (i₂ : ZMod 3))) * k + (0 : ZMod 3)) := by
    have hne0 : (r : ZMod 3) - (i₂ : ZMod 3) ≠ 0 := fun h0 ↦ by
      have hdvd3 : (3 : ℤ) ∣ (r : ℤ) - (i₂ : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((r : ℤ) - (i₂ : ℤ)) 3).mp (by push_cast; exact h0)
      omega
    convert (Units.mk0 ((r : ZMod 3) - (i₂ : ZMod 3)) hne0).mulLeft_bijective
    rename_i k; dsimp only [q] at hm_mod3 hq1_mod3 ⊢
    rcases (by revert k; decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [ite_eq_left (by decide)]
      simp [hm_mod3, show Nat.gcd 2 3 = 1 by decide, hq1_mod3]
    · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      simp [hm_mod3, show Nat.gcd 2 3 = 1 by decide, hq1_mod3, Units.val_mk0]
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]; simp [Units.val_mk0]
  have hperm := isPermutation_trinomial_class3 hq h3q1 hε hi₂_pos hi₂_lt (dvd_refl 3)
    (Or.inl rfl) (by decide : 0 < 3) hb hη hcop_h hr hcop_r
    (by simpa using hcop_e1) (by simpa using hcop_e2) hbij
  simpa [q, mul_comm (2 ^ (2 * n + 1) - 1) i₂] using hperm

/-- **Section 4.3, Example 3 (Concrete Witness at $q = 2^3 = 8, r = 3, i_2 = 1$)**: over
$\mathbb{F}_{8^2} \cong \mathbb{F}_{2^6}$ (`GaloisField 2 6`), for any primitive $3$-rd root of
unity $\varepsilon$, $b = 1 - \varepsilon \neq 0$ satisfies $((1 - \varepsilon) / b)^3 = 1$ and
$X^3 (1 - X^{21} + b X^7)$ permutes $\mathbb{F}_{2^6}$. -/
theorem isPermutation_class3_concrete_q8 :
    ∃ (ε b : GaloisField 2 6),
      IsPrimitiveRoot ε 3 ∧ b ≠ 0 ∧ ((1 - ε) / b) ^ ((8 + 1) / 3) = 1 ∧
      (X ^ 3 * (1 - X ^ ((8 ^ 2 - 1) / 3) + C b * X ^ (1 * (8 - 1)))).IsPermutation := by
  have hq64 : Nat.card (GaloisField 2 6) = 2 ^ 6 := GaloisField.card 2 6 (by decide)
  have hq : Nat.card (GaloisField 2 6) = (2 ^ (2 * 1 + 1)) ^ 2 := by rw [hq64]; decide
  obtain ⟨ε, hε⟩ := exists_primRoot_of_dvd_card_sub_one (by decide : 3 ≠ 0) (by rw [hq64]; decide)
  have hb : 1 - ε ≠ 0 := sub_ne_zero.mpr (hε.ne_one (by decide)).symm
  have hb_third : ((1 - ε) / (1 - ε)) ^ ((8 + 1) / 3) = 1 := by rw [div_self hb, one_pow]
  have hperm := isPermutation_class3_example (n := 1) (by decide) hq hε
    (by decide : 0 < 1) (by decide) (by decide : 0 < 3) (by decide) (by decide) (by decide)
    hb hb_third (by decide) (by decide) (by decide)
  exact ⟨ε, 1 - ε, hε, hb, hb_third, by simpa using hperm⟩

/-- **Section 4.2, Class 4 (Concrete Witness at $q = 5, r = 1$)**: over $\mathbb{F}_{5^2}$
(`GaloisField 5 2`), Row 2 of Table 1 (`IsClass4TableRow`) with $r = 1, a = -1, b = 1$ and
$\gcd(1, (5 + 1)/3) = 1$ yields the permutation trinomial $X (1 - X^{16} + X^{20})$. -/
theorem isPermutation_class4_concrete_q5 :
    Nat.card (GaloisField 5 2) = 5 ^ 2 ∧
    Nat.Coprime 1 ((5 + 1) / 3) ∧
    IsClass4TableRow 5 1 (-1 : GaloisField 5 2) 1
      (1 + C (-1 : GaloisField 5 2) * X ^ (2 * (5 + 1) / 3) +
        C (1 : GaloisField 5 2) * X ^ (5 * (5 + 1) / 6)) ∧
    (X ^ 1 *
      (1 + C (-1 : GaloisField 5 2) * X ^ (2 * (5 + 1) / 3) +
        C (1 : GaloisField 5 2) * X ^ (5 * (5 + 1) / 6)).comp (X ^ (5 - 1))).IsPermutation := by
  have hq : Nat.card (GaloisField 5 2) = 5 ^ 2 := GaloisField.card 5 2 (by decide)
  have hrow : IsClass4TableRow 5 1 (-1 : GaloisField 5 2) 1
      (1 + C (-1 : GaloisField 5 2) * X ^ (2 * (5 + 1) / 3) +
        C (1 : GaloisField 5 2) * X ^ (5 * (5 + 1) / 6)) := by
    refine ⟨by decide, Or.inr (Or.inl ?_)⟩
    exact ⟨by decide, by decide, by norm_num, Or.inl (by norm_num), rfl⟩
  exact ⟨hq, by decide, hrow, isPermutation_trinomial_class4_table hq hrow (by decide)⟩

end ExamplesSection43

end Papers.arxiv_2204_01545
