module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight distribution of irreducible cyclic codes and related consequences", arXiv:2203.11567
   (v1), https://arxiv.org/abs/2203.11567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_11567.CyclicBSymbol
public import Papers.arxiv_2203_11567.Defs
public import Papers.arxiv_2203_11567.GaussianPeriods
public import Papers.arxiv_2203_11567.HammingWeightHierarchy

import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.NumberTheory.GaussSum.QuadraticFiniteField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Generalized Hamming Weight Hierarchy of Irreducible Cyclic Codes (`N₁ = 2`)

Formalization of the `N₁ = 2` Hamming weight formula and generalized Hamming weight hierarchy
(Theorem 23, , `main.tex:922-931`) for irreducible cyclic codes `C(Q, N)` in
`arXiv:2203.11567v1`, proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_11567.hammingWeight_irrCyclicWord_of_n1Param_eq_two`:
  when `N₁ = 2`, `m = [𝔽_Q : 𝔽_q]` is even and nonzero codewords have Hamming weight
  `(q - 1) * (Q ± q^(m / 2)) / (q * N)`.
* `Papers.arxiv_2203_11567.generalizedHammingWeight_irrCyclicCode_of_n1Param_eq_two`:
  piecewise generalized Hamming weights `dd_b(C(Q, N))` for `1 ≤ b ≤ m / 2` and `m / 2 < b ≤ m`
  (Theorem 23, ).

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`, Section 4):
  * Theorem 23 (, L922–931):
    `generalizedHammingWeight_irrCyclicCode_of_n1Param_eq_two`.

## Formalization Notes

None in this module; see companion modules and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_11567

open Finset

/-! ### `N₁ = 2` Case (Theorem 23, ) -/

section N1ParamTwo

private lemma sub_one_dvd_pow_sub_one' (a k : ℕ) : a - 1 ∣ a ^ k - 1 := by
  simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow a 1 k

private lemma sum_pow_odd_mod_two (q m : ℕ) (hq : q % 2 = 1) :
    (∑ i ∈ Finset.range m, q ^ i) % 2 = m % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hq, one_pow]
    omega

private lemma even_finrank_of_n1Param_eq_two {Fq FQ : Type*} [Field Fq] [Fintype Fq] [Field FQ]
    [Fintype FQ] [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    (hN1 : n1Param Fq FQ N = 2) :
    Even (Module.finrank Fq FQ) ∧ Odd (Fintype.card FQ) ∧ Odd (Fintype.card Fq) := by
  obtain ⟨_, hdsub, hdQ1, _⟩ := n1Param_dvd_and_pos Fq FQ hN
  rw [hN1] at hdsub hdQ1
  have hQ_odd : Odd (Fintype.card FQ) := by
    obtain ⟨t, ht⟩ := hdQ1
    have hQ_pos : 0 < Fintype.card FQ := Fintype.card_pos
    exact ⟨t, by omega⟩
  obtain ⟨hcard, hm_pos⟩ := card_eq_pow_finrank Fq FQ
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set m := Module.finrank Fq FQ
  have hq_odd : Odd q := by
    rw [Nat.odd_iff]
    by_contra hne
    have hq2 : 2 ∣ q := by omega
    have hQ2 : 2 ∣ Q := by
      rw [hcard]
      exact dvd_trans hq2 (dvd_pow_self q hm_pos.ne')
    obtain ⟨k, hk⟩ := hQ_odd
    omega
  have hq1_dvd : q - 1 ∣ Q - 1 := by
    rw [hcard]
    exact sub_one_dvd_pow_sub_one' q m
  have hgeom : ((q : ℤ) - 1) * ∑ i ∈ Finset.range m, (q : ℤ) ^ i = (q : ℤ) ^ m - 1 := by
    rw [mul_comm]
    exact geom_sum_mul (q : ℤ) m
  have hq1_pos_le : 1 ≤ q := Fintype.card_pos
  have hQ1_pos_le : 1 ≤ Q := Fintype.card_pos
  have hdivZ : ((q : ℤ) - 1) * (((Q - 1) / (q - 1) : ℕ) : ℤ) = (q : ℤ) ^ m - 1 := by
    have hmul : (q - 1) * ((Q - 1) / (q - 1)) = Q - 1 := Nat.mul_div_cancel' hq1_dvd
    zify [hq1_pos_le, hQ1_pos_le] at hmul ⊢
    rw [hmul, hcard]
    push_cast
    rfl
  have hq_gt_one : 1 < q := Fintype.one_lt_card
  have hsumZ : (((Q - 1) / (q - 1) : ℕ) : ℤ) = ∑ i ∈ Finset.range m, (q : ℤ) ^ i :=
    mul_left_cancel₀ (by omega : (q : ℤ) - 1 ≠ 0) (hdivZ.trans hgeom.symm)
  have hsumN : (Q - 1) / (q - 1) = ∑ i ∈ Finset.range m, q ^ i := by
    exact_mod_cast hsumZ
  have hm_even : Even m := by
    rw [Nat.even_iff, ← sum_pow_odd_mod_two q m (Nat.odd_iff.mp hq_odd), ← hsumN]
    exact Nat.dvd_iff_mod_eq_zero.mp hdsub
  exact ⟨hm_even, hQ_odd, hq_odd⟩

private lemma quadraticChar_primitive_eq_neg_one {FQ : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] (hQ2 : ringChar FQ ≠ 2) {α : FQˣ} (hα : IsPrimitiveElem α) :
    quadraticChar FQ (α : FQ) = -1 := by
  rcases quadraticChar_dichotomy α.ne_zero with h1 | hm1
  · exfalso
    apply quadraticChar_ne_one hQ2
    ext u
    obtain ⟨t, _, ht⟩ := hα.exists_pow_eq u
    rw [← ht, Units.val_pow_eq_pow_val, map_pow, h1, one_pow, ← Units.val_pow_eq_pow_val,
      MulChar.one_apply_coe]
  · exact hm1

private lemma irrCyclicWord_weight_n1Param_eq_two {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N : ℕ}
    {α : FQˣ} (hα : IsPrimitiveElem α) (hN : N ∣ Fintype.card FQ - 1)
    (hN1 : n1Param Fq FQ N = 2) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ β : FQ, β ≠ 0 →
      (Fintype.card Fq * N * hammingNorm (irrCyclicWord Fq FQ N α β) : ℤ) =
        (Fintype.card Fq - 1 : ℤ) * (Fintype.card FQ : ℤ) +
          (Fintype.card Fq - 1 : ℤ) * ε * (quadraticChar FQ β : ℤ) *
            (Fintype.card Fq ^ (Module.finrank Fq FQ / 2) : ℤ) := by
  classical
  obtain ⟨p, hp_char⟩ := CharP.exists Fq
  have _ : CharP Fq p := hp_char
  have hp : p.Prime := CharP.char_is_prime Fq p
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP FQ p := charP_of_injective_algebraMap (algebraMap Fq FQ).injective p
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hm_even, hQ_odd, _⟩ := even_finrank_of_n1Param_eq_two hN hN1
  obtain ⟨hcard, hm_pos⟩ := card_eq_pow_finrank Fq FQ
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set m := Module.finrank Fq FQ
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  let _ : Algebra (ZMod p) FQ := ZMod.algebra FQ p
  have _ : FiniteDimensional (ZMod p) Fq := Module.Finite.of_finite
  have _ : FiniteDimensional (ZMod p) FQ := Module.Finite.of_finite
  have _ : IsScalarTower (ZMod p) Fq FQ :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  set s := Module.finrank (ZMod p) Fq
  set e := s * m
  have he_eq : Module.finrank (ZMod p) FQ = e :=
    (Module.finrank_mul_finrank (ZMod p) Fq FQ).symm
  have hcardQ : Q = p ^ e := by
    rw [← he_eq]
    simpa [ZMod.card] using (FiniteField.pow_finrank_eq_card p FQ).symm
  have hs_pos : 0 < s := Module.finrank_pos
  have he_pos : 0 < e := Nat.mul_pos hs_pos hm_pos
  have he_even : Even e := hm_even.mul_left s
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have hQ2 : 2 ∣ Q := by
      rw [hcardQ]
      exact dvd_pow_self 2 he_pos.ne'
    obtain ⟨t, ht⟩ := hQ_odd
    omega
  have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · exact absurd rfl hp2
    · rcases hodd with ⟨k, rfl⟩
      omega
  have hringQ : ringChar FQ ≠ 2 := by
    rw [ringChar.eq FQ p]
    exact hp2
  have hα_quad : quadraticChar FQ (α : FQ) = -1 := quadraticChar_primitive_eq_neg_one hringQ hα
  set r := q ^ (m / 2)
  have hm_eq : m = 2 * (m / 2) := (Nat.two_mul_div_two_of_even hm_even).symm
  have hr_sq : r ^ 2 = Q := by
    dsimp [r]
    rw [← pow_mul, mul_comm (m / 2) 2, ← hm_eq, hcard]
  have hsqrtQ : (Real.sqrt (Q : ℝ) : ℂ) = (r : ℂ) := by
    have hQ_r : (Q : ℝ) = (r : ℝ) ^ 2 := by exact_mod_cast hr_sq.symm
    rw [hQ_r, Real.sqrt_sq (Nat.cast_nonneg r)]
    rfl
  let ε : ℤ := if p % 4 = 1 then 1 else (-1 : ℤ) ^ (e / 2)
  have hε_pm : ε = 1 ∨ ε = -1 := by
    dsimp [ε]
    split_ifs
    · exact Or.inl rfl
    · exact neg_one_pow_eq_or ℤ (e / 2)
  have h2 : 2 ∣ Q - 1 := by
    have h := (n1Param_dvd_and_pos Fq FQ hN).2.2.1
    rwa [hN1] at h
  have hgp := gaussianPeriod_two p hcardQ hα h2
  have hgp0 : gaussianPeriod p FQ 2 α 0 = (-1 - (ε : ℂ) * (r : ℂ)) / 2 := by
    have he1 : (-1 : ℂ) ^ (e - 1) = -1 := by
      obtain ⟨u, hu⟩ := he_even
      have hu1 : e - 1 = 2 * (u - 1) + 1 := by omega
      rw [hu1, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hIe : Complex.I ^ e = (-1 : ℂ) ^ (e / 2) := by
      have hu2 : e = 2 * (e / 2) := (Nat.two_mul_div_two_of_even he_even).symm
      conv_lhs => rw [hu2, pow_mul, Complex.I_sq]
    rcases hp_mod with hp1 | hp3
    · have h0 := hgp.1 hp1
      rw [h0, he1, hsqrtQ]
      simp only [ε, hp1, ↓reduceIte, Int.cast_one]
      ring
    · have hp_ne1 : p % 4 ≠ 1 := by omega
      have h0 := hgp.2.1 hp3
      rw [h0, he1, hIe, hsqrtQ]
      simp only [ε, hp_ne1, ↓reduceIte]
      push_cast
      ring
  have hgp1 : gaussianPeriod p FQ 2 α 1 = (-1 + (ε : ℂ) * (r : ℂ)) / 2 := by
    rw [hgp.2.2, hgp0]
    ring
  refine ⟨ε, hε_pm, fun β hβ ↦ ?_⟩
  set n := (Q - 1) / N
  set z : ℕ := (Finset.univ.filter fun i : Fin n ↦ irrCyclicWord Fq FQ N α β i = 0).card
  have hsum_eq := mul_card_zero_irrCyclicWord_eq (Fq := Fq) hα hN p β
  rw [hN1] at hsum_eq
  obtain ⟨t, _, ht⟩ := hα.exists_pow_eq (Units.mk0 β hβ)
  have hβ_pow : β = (α : FQ) ^ t := by
    simpa using (congrArg Units.val ht).symm
  have himg : (cyclotomicClass FQ 2 α 0).image (β * ·) = cyclotomicClass FQ 2 α (t % 2) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [mem_cyclotomicClass_iff hα h2] at hx ⊢
      rcases hx with ⟨j, rfl⟩
      refine ⟨t / 2 + j, ?_⟩
      rw [hβ_pow, ← pow_add]
      congr 1
      have hdiv := Nat.div_add_mod t 2
      omega
    · rw [Finset.card_image_of_injective _ (mul_right_injective₀ hβ),
        card_cyclotomicClass hα h2 0, card_cyclotomicClass hα h2 (t % 2)]
  have hsum_shift :
      ∑ x ∈ cyclotomicClass FQ 2 α 0, FiniteField.traceAddChar p FQ (β * x) =
        gaussianPeriod p FQ 2 α (t % 2) := by
    rw [gaussianPeriod_def, ← himg, Finset.sum_image]
    intro x _ y _ hxy
    exact mul_left_cancel₀ hβ hxy
  have hquad_eval :
      gaussianPeriod p FQ 2 α (t % 2) =
        (-1 - (ε : ℂ) * (quadraticChar FQ β : ℂ) * (r : ℂ)) / 2 := by
    rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
    · rw [ht0, hgp0]
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero ht0
      have hqβ : quadraticChar FQ β = 1 := by
        rw [hβ_pow, hk, mul_comm 2 k, pow_mul]
        exact quadraticChar_sq_one' (pow_ne_zero k α.ne_zero)
      rw [hqβ]
      simp
    · rw [ht1, hgp1]
      have hk : t = 2 * (t / 2) + 1 := by omega
      have hqβ : quadraticChar FQ β = -1 := by
        rw [hβ_pow, hk, pow_add, pow_one, mul_comm 2 (t / 2), pow_mul, map_mul,
          quadraticChar_sq_one' (pow_ne_zero (t / 2) α.ne_zero), one_mul, hα_quad]
      rw [hqβ]
      push_cast
      ring
  rw [hsum_shift, hquad_eval] at hsum_eq
  have hQ1 : 1 ≤ Q := Fintype.card_pos
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hQ1_c : ((Q - 1 : ℕ) : ℂ) = (Q : ℂ) - 1 := by rw [Nat.cast_sub hQ1, Nat.cast_one]
  have hq1_c : ((2 * (q - 1) : ℕ) : ℂ) = 2 * ((q : ℂ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_ofNat, Nat.cast_one]
  rw [hQ1_c, hq1_c] at hsum_eq
  have hqNzZ : (q * N * z : ℤ) =
      (Q - 1 : ℤ) - (q - 1 : ℤ) - (q - 1 : ℤ) * ε * (quadraticChar FQ β : ℤ) * (r : ℤ) := by
    apply Int.cast_injective (α := ℂ)
    push_cast
    linear_combination hsum_eq
  have hwt_add_z : hammingNorm (irrCyclicWord Fq FQ N α β) + z = n := by
    rw [hammingNorm]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i ↦ irrCyclicWord Fq FQ N α β i ≠ 0)
    simp only [ne_eq, not_not, Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart
  have hwt_mul : (q * N * hammingNorm (irrCyclicWord Fq FQ N α β) : ℤ) + (q * N * z : ℤ) =
      (q : ℤ) * ((Q : ℤ) - 1) := by
    have hN' : N * n = Q - 1 := Nat.mul_div_cancel' hN
    zify [hQ1] at hN' ⊢
    calc (q : ℤ) * N * hammingNorm (irrCyclicWord Fq FQ N α β) + (q * N * z : ℤ)
        = q * N * ((hammingNorm (irrCyclicWord Fq FQ N α β) : ℤ) + z) := by ring
      _ = q * N * (n : ℤ) := by rw [← Nat.cast_add, hwt_add_z]
      _ = q * ((N : ℤ) * n) := by ring
      _ = q * ((Q : ℤ) - 1) := by rw [hN']
  change (q * N * hammingNorm (irrCyclicWord Fq FQ N α β) : ℤ) =
    (q - 1 : ℤ) * (Q : ℤ) + (q - 1 : ℤ) * ε * (quadraticChar FQ β : ℤ) * (r : ℤ)
  linear_combination hwt_mul - hqNzZ

/-- When `n1Param Fq FQ N = 2` and `N ∣ Fintype.card FQ - 1`, `Module.finrank Fq FQ` is even and
every nonzero codeword `c(β)` in `irrCyclicCode Fq FQ N α` has Hamming weight satisfying either
`q * N * w₁(c(β)) = (q - 1) * (Q - q^(m/2))` or `q * N * w₁(c(β)) = (q - 1) * (Q + q^(m/2))`. -/
theorem hammingWeight_irrCyclicWord_of_n1Param_eq_two {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N : ℕ} {α : FQˣ}
    (hα : IsPrimitiveElem α) (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 2)
    {β : FQ} (hβ : β ≠ 0) :
    Even (Module.finrank Fq FQ) ∧
      (Fintype.card Fq * N * hammingNorm (irrCyclicWord Fq FQ N α β) =
          (Fintype.card Fq - 1) *
            (Fintype.card FQ - Fintype.card Fq ^ (Module.finrank Fq FQ / 2)) ∨
        Fintype.card Fq * N * hammingNorm (irrCyclicWord Fq FQ N α β) =
          (Fintype.card Fq - 1) *
            (Fintype.card FQ + Fintype.card Fq ^ (Module.finrank Fq FQ / 2))) := by
  classical
  obtain ⟨hm_even, _, _⟩ := even_finrank_of_n1Param_eq_two hN hN1
  obtain ⟨ε, hε_pm, hwt⟩ := irrCyclicWord_weight_n1Param_eq_two hα hN hN1
  have hw := hwt β hβ
  have hχ : quadraticChar FQ β = 1 ∨ quadraticChar FQ β = -1 := quadraticChar_dichotomy hβ
  have hr_le : Fintype.card Fq ^ (Module.finrank Fq FQ / 2) ≤ Fintype.card FQ := by
    rw [(card_eq_pow_finrank Fq FQ).1]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.div_le_self _ 2)
  have hq1 : 1 ≤ Fintype.card Fq := Fintype.card_pos
  refine ⟨hm_even, ?_⟩
  rcases hε_pm with rfl | rfl <;> rcases hχ with h1 | hm1
  · right
    rw [h1] at hw
    zify [hq1]
    linear_combination hw
  · left
    rw [hm1] at hw
    zify [hq1, hr_le]
    linear_combination hw
  · left
    rw [h1] at hw
    zify [hq1, hr_le]
    linear_combination hw
  · right
    rw [hm1] at hw
    zify [hq1]
    linear_combination hw

private lemma master_subcodeSupport_n1Param_eq_two {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ}
    {α : FQˣ} (hα : IsPrimitiveElem α) (hN : N ∣ Fintype.card FQ - 1)
    (hN1 : n1Param Fq FQ N = 2) (hb1 : 1 ≤ b) {ε : ℤ}
    (hwt : ∀ β : FQ, β ≠ 0 →
      (Fintype.card Fq * N * hammingNorm (irrCyclicWord Fq FQ N α β) : ℤ) =
        (Fintype.card Fq - 1 : ℤ) * (Fintype.card FQ : ℤ) +
          (Fintype.card Fq - 1 : ℤ) * ε * (quadraticChar FQ β : ℤ) *
            (Fintype.card Fq ^ (Module.finrank Fq FQ / 2) : ℤ))
    (W : Submodule Fq FQ) [Fintype W] (hdimW : Module.finrank Fq W = b) :
    let D := W.map (irrCyclicWord Fq FQ N α)
    D ≤ irrCyclicCode Fq FQ N α ∧ Module.finrank Fq D = b ∧
      (Fintype.card Fq ^ b * N * (TauCeti.subcodeSupport D).ncard : ℤ) =
        ((Fintype.card Fq : ℤ) ^ b - 1) * (Fintype.card FQ : ℤ) +
          ε * (Fintype.card Fq ^ (Module.finrank Fq FQ / 2) : ℤ) *
            ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ) := by
  classical
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set m := Module.finrank Fq FQ
  set D := W.map (irrCyclicWord Fq FQ N α)
  have hk0 : qOrderMod q ((Q - 1) / N) = m :=
    qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by omega)
  have hinj : Function.Injective (irrCyclicWord Fq FQ N α) :=
    irrCyclicWord_injective_of_qOrderMod_eq_finrank hα hN hk0
  have hDC : D ≤ irrCyclicCode Fq FQ N α := by
    intro v hv
    rcases Submodule.mem_map.mp hv with ⟨β, _, rfl⟩
    exact mem_irrCyclicCode_iff.mpr ⟨β, rfl⟩
  let eWD : W ≃ₗ[Fq] D := Submodule.equivMapOfInjective (irrCyclicWord Fq FQ N α) hinj W
  have hdimD : Module.finrank Fq D = b := by
    rw [← eWD.finrank_eq, hdimW]
  have hW_card : Fintype.card W = q ^ b := by
    have hnc := Module.natCard_eq_pow_finrank (K := Fq) (V := W)
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hdimW] at hnc
  have hdc := card_mul_ncard_subcodeSupport_eq_sum_hammingNorm D hdimD hb1
  have hsum_reidx :
      (∑ x ∈ (Finset.univ : Finset D).erase 0,
          ((q * N * hammingNorm (x : Fin ((Q - 1) / N) → Fq) : ℕ) : ℤ)) =
        ∑ β ∈ (Finset.univ : Finset W).erase 0,
          ((q - 1 : ℤ) * (Q : ℤ) +
            (q - 1 : ℤ) * ε * (quadraticChar FQ (β : FQ) : ℤ) * (q ^ (m / 2) : ℤ)) := by
    have he1 :
        (∑ x ∈ (Finset.univ : Finset D).erase 0,
            ((q * N * hammingNorm (x : Fin ((Q - 1) / N) → Fq) : ℕ) : ℤ)) =
          ∑ β ∈ (Finset.univ : Finset W).erase 0,
            ((q * N * hammingNorm (irrCyclicWord Fq FQ N α (β : FQ)) : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun x _ ↦ eWD.symm x)
        (fun x hx ↦ Finset.mem_erase.mpr
          ⟨fun h0 ↦ (Finset.mem_erase.mp hx).1 (by
            have : x = eWD 0 := (eWD.symm_apply_eq.mp h0)
            simpa using this), Finset.mem_univ _⟩)
        (fun x _ y _ hxy ↦ eWD.symm.injective hxy)
        (fun β hβ ↦ ⟨eWD β, Finset.mem_erase.mpr
          ⟨fun h0 ↦ (Finset.mem_erase.mp hβ).1 (by
            have : eWD β = eWD 0 := by simpa using h0
            exact eWD.injective this), Finset.mem_univ _⟩, eWD.symm_apply_apply β⟩)
        (fun x _ ↦ by
          have hx_val : (irrCyclicWord Fq FQ N α ((eWD.symm x : W) : FQ)) =
              (x : Fin ((Q - 1) / N) → Fq) :=
            congrArg Subtype.val (eWD.apply_symm_apply x)
          rw [hx_val])
    rw [he1]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβ0 : (β : FQ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hβ).1 (Subtype.ext h0)
    exact hwt (β : FQ) hβ0
  have hsum_W_eq :
      (∑ β ∈ (Finset.univ : Finset W).erase 0, (quadraticChar FQ (β : FQ) : ℤ)) =
        ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ) := by
    have h0 : (quadraticChar FQ ((0 : W) : FQ) : ℤ) = 0 := by simp
    have hadd := Finset.add_sum_erase (Finset.univ : Finset W)
      (fun β : W ↦ (quadraticChar FQ (β : FQ) : ℤ)) (Finset.mem_univ 0)
    rw [h0, zero_add] at hadd
    exact hadd
  have hsum_rhs :
      (∑ β ∈ (Finset.univ : Finset W).erase 0,
          ((q - 1 : ℤ) * (Q : ℤ) +
            (q - 1 : ℤ) * ε * (quadraticChar FQ (β : FQ) : ℤ) * (q ^ (m / 2) : ℤ))) =
        (q - 1 : ℤ) * (((q : ℤ) ^ b - 1) * (Q : ℤ) +
          ε * (q ^ (m / 2) : ℤ) * ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : W)), Finset.card_univ, hW_card,
      nsmul_eq_mul, ← hsum_W_eq]
    have hfac :
        (∑ β ∈ (Finset.univ : Finset W).erase 0,
            (q - 1 : ℤ) * ε * (quadraticChar FQ (β : FQ) : ℤ) * (q ^ (m / 2) : ℤ)) =
          (q - 1 : ℤ) * (ε * (q ^ (m / 2) : ℤ) *
            ∑ β ∈ (Finset.univ : Finset W).erase 0, (quadraticChar FQ (β : FQ) : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hfac, Nat.cast_sub (Nat.one_le_pow b q Fintype.card_pos), Nat.cast_pow, Nat.cast_one]
    ring
  have hpow_b : q * q ^ (b - 1) = q ^ b := by
    conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
  have hscale :
      ((q - 1 : ℤ) * (q ^ b * N * (TauCeti.subcodeSupport D).ncard : ℤ)) =
        (∑ x ∈ (Finset.univ : Finset D).erase 0,
          ((q * N * hammingNorm (x : Fin ((Q - 1) / N) → Fq) : ℕ) : ℤ)) := by
    have hnat : (q - 1) * (q ^ b * N * (TauCeti.subcodeSupport D).ncard) =
        q * N * (q ^ (b - 1) * (q - 1) * (TauCeti.subcodeSupport D).ncard) := by
      calc (q - 1) * (q ^ b * N * (TauCeti.subcodeSupport D).ncard)
          = (q - 1) * ((q * q ^ (b - 1)) * N * (TauCeti.subcodeSupport D).ncard) := by
            rw [hpow_b]
        _ = q * N * (q ^ (b - 1) * (q - 1) * (TauCeti.subcodeSupport D).ncard) := by ring
    have hnat' : (q - 1) * (q ^ b * N * (TauCeti.subcodeSupport D).ncard) =
        ∑ x ∈ (Finset.univ : Finset D).erase 0,
          q * N * hammingNorm (x : Fin ((Q - 1) / N) → Fq) := by
      rw [hnat, hdc, Finset.mul_sum]
    have hq1 : 1 ≤ q := Fintype.card_pos
    zify [hq1] at hnat'
    exact hnat'
  have hq1_pos : (0 : ℤ) < q - 1 := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  refine ⟨hDC, hdimD, ?_⟩
  exact Int.eq_of_mul_eq_mul_left hq1_pos.ne' (hscale.trans (hsum_reidx.trans hsum_rhs))

private lemma subcode_eq_map_of_le_irrCyclicCode {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hN : N ∣ Fintype.card FQ - 1)
    (D : TauCeti.LinearCode Fq (Fin ((Fintype.card FQ - 1) / N)))
    (hDC : D ≤ irrCyclicCode Fq FQ N α) (hdimD : Module.finrank Fq D = b)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ) :
    let W := D.comap (irrCyclicWord Fq FQ N α)
    W.map (irrCyclicWord Fq FQ N α) = D ∧ Module.finrank Fq W = b := by
  set f := irrCyclicWord Fq FQ N α
  have hinj : Function.Injective f := irrCyclicWord_injective_of_qOrderMod_eq_finrank hα hN hk0
  have hDr : D ≤ LinearMap.range f := fun v hv ↦ by
    obtain ⟨β, hβ⟩ := (mem_irrCyclicCode_iff (Fq := Fq) (FQ := FQ)).mp (hDC hv)
    exact ⟨β, hβ⟩
  have hmap : (D.comap f).map f = D := by
    rw [Submodule.map_comap_eq, inf_eq_right.mpr hDr]
  refine ⟨hmap, ?_⟩
  let e := Submodule.equivMapOfInjective f hinj (D.comap f)
  rw [e.finrank_eq, hmap, hdimD]

private lemma map_mulLeft_finrank_and_sum {Fq FQ : Type*} [Field Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] (hFQ2 : ringChar FQ ≠ 2) {α : FQˣ}
    (hα : IsPrimitiveElem α) (W : Submodule Fq FQ) [Fintype W]
    [Fintype (W.map (LinearMap.mulLeft Fq (α : FQ)))] :
    let W' := W.map (LinearMap.mulLeft Fq (α : FQ))
    Module.finrank Fq W' = Module.finrank Fq W ∧
      (∑ β' : W', (quadraticChar FQ (β' : FQ) : ℤ)) =
        - ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ) := by
  have hinj : Function.Injective (LinearMap.mulLeft Fq (α : FQ)) := fun x y hxy ↦
    mul_left_cancel₀ α.ne_zero hxy
  let e : W ≃ₗ[Fq] W.map (LinearMap.mulLeft Fq (α : FQ)) :=
    Submodule.equivMapOfInjective _ hinj W
  refine ⟨e.finrank_eq.symm, ?_⟩
  have hα_quad : quadraticChar FQ (α : FQ) = -1 := quadraticChar_primitive_eq_neg_one hFQ2 hα
  have hbij :
      (∑ β' : W.map (LinearMap.mulLeft Fq (α : FQ)), (quadraticChar FQ (β' : FQ) : ℤ)) =
        ∑ β : W, (quadraticChar FQ ((α : FQ) * (β : FQ)) : ℤ) := by
    symm
    exact Fintype.sum_equiv e.toEquiv _ _ fun β ↦ rfl
  rw [hbij]
  simp_rw [map_mul, hα_quad, neg_one_mul, Finset.sum_neg_distrib]

private lemma exists_submodule_finrank_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (hd : d ≤ Module.finrank K V) :
    ∃ W : Submodule K V, Module.finrank K W = d := by
  obtain ⟨s, hscard, hsli⟩ := exists_finset_linearIndependent_of_le_finrank hd
  refine ⟨Submodule.span K (s : Set V), ?_⟩
  rw [show (s : Set V) = Set.range (Subtype.val : s → V) from Subtype.range_coe_subtype.symm,
    finrank_span_eq_card hsli, Fintype.card_coe, hscard]

private lemma sum_submodule_eq_sum_filter {Fq FQ : Type*} [Field Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] {M : Type*} [AddCommMonoid M] (W : Submodule Fq FQ) [Fintype W]
    [DecidablePred (· ∈ W)] (f : FQ → M) :
    ∑ β : W, f (β : FQ) = ∑ y : FQ, if y ∈ W then f y else 0 := by
  have heq : (∑ β : W, f (β : FQ)) = ∑ β : (Finset.univ.filter (· ∈ W)), f (β : FQ) :=
    Fintype.sum_equiv
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ fun _ ↦ rfl
  rw [heq, Finset.sum_coe_sort (Finset.univ.filter (· ∈ W)), Finset.sum_filter]

private lemma orthogonalComplement_quadraticChar_bound {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ]
    (hFQ2 : ringChar FQ ≠ 2) (p : ℕ) [Fact p.Prime] [CharP Fq p] [CharP FQ p] {b r : ℕ}
    (hr_sq : r ^ 2 = Fintype.card FQ) (W : Submodule Fq FQ) [Fintype W]
    (hdimW : Module.finrank Fq W = b) (hbm : b ≤ Module.finrank Fq FQ) :
    (Fintype.card Fq ^ (Module.finrank Fq FQ - b) : ℤ) *
        |∑ β : W, (quadraticChar FQ (β : FQ) : ℤ)| ≤
      (r : ℤ) * ((Fintype.card Fq ^ (Module.finrank Fq FQ - b) : ℤ) - 1) := by
  classical
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set m := Module.finrank Fq FQ
  have _ : FiniteDimensional Fq FQ := Module.Finite.of_finite
  have _ : Algebra.IsSeparable Fq FQ := inferInstance
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  let _ : Algebra (ZMod p) FQ := ZMod.algebra FQ p
  have _ : IsScalarTower (ZMod p) Fq FQ :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : Module.Finite (ZMod p) Fq := Module.Finite.of_finite
  let Φ : FQ →ₗ[Fq] (FQ →ₗ[Fq] Fq) := Algebra.traceForm Fq FQ
  have hΦ_ker : LinearMap.ker Φ = ⊥ :=
    LinearMap.BilinForm.Nondegenerate.ker_eq_bot (traceForm_nondegenerate Fq FQ)
  have hΦ_dim : Module.finrank Fq (LinearMap.range Φ) = m := by
    have hr := Φ.finrank_range_add_finrank_ker
    rw [hΦ_ker, finrank_bot, add_zero] at hr
    exact hr
  have hdual_dim : Module.finrank Fq (FQ →ₗ[Fq] Fq) = m := Subspace.dual_finrank_eq
  have hΦ_surj : Function.Surjective Φ :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (hΦ_dim.trans hdual_dim.symm))
  let rest : (FQ →ₗ[Fq] Fq) →ₗ[Fq] (W →ₗ[Fq] Fq) :=
    { toFun := fun f ↦ f.comp W.subtype
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrest_surj : Function.Surjective rest := fun φ ↦ by
    obtain ⟨C, hC⟩ := W.exists_isCompl
    refine ⟨φ.comp (Submodule.projectionOnto W C hC), LinearMap.ext fun w ↦ ?_⟩
    simp [rest, Submodule.projectionOnto_apply_left]
  let T : FQ →ₗ[Fq] (W →ₗ[Fq] Fq) := rest.comp Φ
  have hT_surj : Function.Surjective T := hrest_surj.comp hΦ_surj
  let Wperp : Submodule Fq FQ := LinearMap.ker T
  let _ : Fintype Wperp := Fintype.ofFinite Wperp
  have hWperp_mem : ∀ x, x ∈ Wperp ↔ ∀ w ∈ W, Algebra.trace Fq FQ (x * w) = 0 := by
    intro x
    constructor
    · intro hx w hw
      exact congrArg (fun f : W →ₗ[Fq] Fq ↦ f ⟨w, hw⟩) (LinearMap.mem_ker.mp hx)
    · intro hx
      apply LinearMap.mem_ker.mpr
      ext ⟨w, hw⟩
      exact hx w hw
  have hWperp_dim : Module.finrank Fq Wperp = m - b := by
    have hr := T.finrank_range_add_finrank_ker
    have hdualW : Module.finrank Fq (W →ₗ[Fq] Fq) = b := by
      rw [Subspace.dual_finrank_eq, hdimW]
    rw [LinearMap.range_eq_top.mpr hT_surj, finrank_top, hdualW] at hr
    change _ + Module.finrank Fq Wperp = m at hr
    omega
  have hWperp_card : Fintype.card Wperp = q ^ (m - b) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := Fq) (V := Wperp),
      Nat.card_eq_fintype_card, hWperp_dim]
  have hind : ∀ y : FQ,
      ∑ x : Wperp, FiniteField.traceAddChar p FQ ((x : FQ) * y) =
        if y ∈ W then (q ^ (m - b) : ℂ) else 0 := by
    intro y
    by_cases hy : y ∈ W
    · simp only [hy, ↓reduceIte]
      have h1 : ∀ x : Wperp, FiniteField.traceAddChar p FQ ((x : FQ) * y) = 1 := fun x ↦ by
        rw [FiniteField.traceAddChar_apply,
          ← Algebra.trace_trace (R := ZMod p) (S := Fq) (T := FQ),
          (hWperp_mem (x : FQ)).mp x.2 y hy, map_zero, AddChar.map_zero_eq_one]
      rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_const, Finset.card_univ, hWperp_card,
        nsmul_one]
      push_cast
      rfl
    · simp only [hy, ↓reduceIte]
      obtain ⟨f, hfy, hWf⟩ := Submodule.exists_le_ker_of_notMem hy
      obtain ⟨a₁, ha₁⟩ := FiniteField.trace_zmod_surjective p Fq 1
      let f' : FQ →ₗ[Fq] Fq := (a₁ * (f y)⁻¹) • f
      obtain ⟨x₀, hx₀⟩ := hΦ_surj f'
      have hx₀_mem : x₀ ∈ Wperp := (hWperp_mem x₀).mpr fun w hw ↦ by
        have hfx : Algebra.trace Fq FQ (x₀ * w) = f' w :=
          congrArg (fun g : FQ →ₗ[Fq] Fq ↦ g w) hx₀
        rw [hfx]
        simp [f', LinearMap.mem_ker.mp (hWf hw)]
      have htr_xy : Algebra.trace Fq FQ (x₀ * y) = a₁ := by
        have hfx : Algebra.trace Fq FQ (x₀ * y) = f' y :=
          congrArg (fun g : FQ →ₗ[Fq] Fq ↦ g y) hx₀
        rw [hfx]
        simp [f', mul_assoc, inv_mul_cancel₀ hfy]
      have hψ_ne : FiniteField.traceAddChar p FQ (x₀ * y) ≠ 1 := by
        rw [FiniteField.traceAddChar_apply,
          ← Algebra.trace_trace (R := ZMod p) (S := Fq) (T := FQ), htr_xy, ha₁]
        intro h1
        have hp_prim : (ZMod.stdAddChar (N := p)).IsPrimitive := ZMod.isPrimitive_stdAddChar p
        have hne1 : (1 : ZMod p) ≠ 0 := one_ne_zero
        obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp (hp_prim hne1)
        apply hz
        change ZMod.stdAddChar ((1 : ZMod p) * z) = 1
        rw [one_mul]
        have hzn : z = (z.val : ℕ) • (1 : ZMod p) := by
          rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        rw [hzn, AddChar.map_nsmul_eq_pow, h1, one_pow]
      set S := ∑ x : Wperp, FiniteField.traceAddChar p FQ ((x : FQ) * y)
      have hshift : S * FiniteField.traceAddChar p FQ (x₀ * y) = S := by
        have hterm : ∀ x : Wperp,
            FiniteField.traceAddChar p FQ ((x : FQ) * y) *
                FiniteField.traceAddChar p FQ (x₀ * y) =
              FiniteField.traceAddChar p FQ
                (((x + ⟨x₀, hx₀_mem⟩ : Wperp) : FQ) * y) := fun x ↦ by
          change FiniteField.traceAddChar p FQ ((x : FQ) * y) *
              FiniteField.traceAddChar p FQ (x₀ * y) =
            FiniteField.traceAddChar p FQ (((x : FQ) + x₀) * y)
          rw [add_mul, AddChar.map_add_eq_mul]
        have hsum_eq :
            (∑ x : Wperp, FiniteField.traceAddChar p FQ ((x : FQ) * y) *
                FiniteField.traceAddChar p FQ (x₀ * y)) =
              ∑ x : Wperp, FiniteField.traceAddChar p FQ
                (((x + ⟨x₀, hx₀_mem⟩ : Wperp) : FQ) * y) :=
          Finset.sum_congr rfl fun x _ ↦ hterm x
        change (∑ x : Wperp, FiniteField.traceAddChar p FQ ((x : FQ) * y)) *
              FiniteField.traceAddChar p FQ (x₀ * y) =
            ∑ x : Wperp, FiniteField.traceAddChar p FQ ((x : FQ) * y)
        rw [Finset.sum_mul, hsum_eq]
        exact Equiv.sum_comp (Equiv.addRight (⟨x₀, hx₀_mem⟩ : Wperp))
          (fun x : Wperp ↦ FiniteField.traceAddChar p FQ ((x : FQ) * y))
      have hmul0 : S * (FiniteField.traceAddChar p FQ (x₀ * y) - 1) = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hψ_ne)
  set G : ℂ := gaussSum ((quadraticChar FQ).ringHomComp (Int.castRingHom ℂ))
    (FiniteField.traceAddChar p FQ)
  have hexpand :
      (q ^ (m - b) : ℂ) * ∑ β : W, (quadraticChar FQ (β : FQ) : ℂ) =
        G * ∑ x ∈ (Finset.univ : Finset Wperp).erase 0, (quadraticChar FQ (x : FQ) : ℂ) := by
    have h1 :
        (q ^ (m - b) : ℂ) * ∑ β : W, (quadraticChar FQ (β : FQ) : ℂ) =
          ∑ y : FQ, (quadraticChar FQ y : ℂ) *
            ∑ x : Wperp, FiniteField.traceAddChar p FQ ((x : FQ) * y) := by
      simp_rw [hind, mul_ite, mul_zero]
      rw [sum_submodule_eq_sum_filter W (fun y ↦ (quadraticChar FQ y : ℂ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hy
      · rw [mul_comm]
      · rw [mul_zero]
    rw [h1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsplit0 := Finset.add_sum_erase (Finset.univ : Finset Wperp)
      (fun x : Wperp ↦ ∑ y : FQ,
        (quadraticChar FQ y : ℂ) * FiniteField.traceAddChar p FQ ((x : FQ) * y))
      (Finset.mem_univ (0 : Wperp))
    have hzero_term :
        (∑ y : FQ,
          (quadraticChar FQ y : ℂ) * FiniteField.traceAddChar p FQ (((0 : Wperp) : FQ) * y)) =
          0 := by
      have h0 : ((0 : Wperp) : FQ) = 0 := rfl
      simp_rw [h0, zero_mul, AddChar.map_zero_eq_one, mul_one]
      have hsum_z : ∑ y : FQ, quadraticChar FQ y = 0 :=
        MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one hFQ2)
      exact_mod_cast hsum_z
    rw [← hsplit0, hzero_term, zero_add]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx0 : (x : FQ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
    have hreidx := Equiv.sum_comp (Equiv.mulLeft₀ (x : FQ) hx0)
      (fun u ↦ (quadraticChar FQ ((x : FQ)⁻¹ * u) : ℂ) * FiniteField.traceAddChar p FQ u)
    simp only [Equiv.mulLeft₀_apply] at hreidx
    have hlhs :
        (∑ y : FQ, (quadraticChar FQ y : ℂ) * FiniteField.traceAddChar p FQ ((x : FQ) * y)) =
          ∑ y : FQ, (quadraticChar FQ ((x : FQ)⁻¹ * ((x : FQ) * y)) : ℂ) *
            FiniteField.traceAddChar p FQ ((x : FQ) * y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [inv_mul_cancel_left₀ hx0]
    rw [hlhs, hreidx]
    have hinv_eq : quadraticChar FQ (x : FQ)⁻¹ = quadraticChar FQ (x : FQ) := by
      have hsq : quadraticChar FQ (x : FQ)⁻¹ * quadraticChar FQ (x : FQ) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
      rcases quadraticChar_dichotomy hx0 with h1 | hm1
      · rw [h1, mul_one] at hsq; rw [h1, hsq]
      · rw [hm1] at hsq; rw [hm1]; omega
    simp_rw [map_mul, hinv_eq, Int.cast_mul, mul_assoc, ← Finset.mul_sum]
    rw [mul_comm G]
    congr 1
  have hG_sq : G ^ 2 = (quadraticChar FQ (-1) : ℂ) * (Q : ℂ) :=
    FiniteField.gaussSum_quadraticChar_sq hFQ2 (FiniteField.isPrimitive_traceAddChar p FQ)
  have hG_norm : ‖G‖ = (r : ℝ) := by
    have hnorm_sq : ‖G‖ ^ 2 = (r : ℝ) ^ 2 := by
      rw [← norm_pow, hG_sq, norm_mul]
      have hq1 : ‖(quadraticChar FQ (-1) : ℂ)‖ = 1 := by
        rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : FQ) ≠ 0)) with h1 | hm1
        · rw [h1]; norm_num
        · rw [hm1]; norm_num
      rw [hq1, one_mul, Complex.norm_natCast, ← hr_sq]
      norm_cast
    nlinarith [norm_nonneg G, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hsum_norm_le :
      ‖∑ x ∈ (Finset.univ : Finset Wperp).erase 0, (quadraticChar FQ (x : FQ) : ℂ)‖ ≤
        ((q ^ (m - b) : ℕ) - 1 : ℝ) := by
    calc ‖∑ x ∈ (Finset.univ : Finset Wperp).erase 0, (quadraticChar FQ (x : FQ) : ℂ)‖
        ≤ ∑ x ∈ (Finset.univ : Finset Wperp).erase 0, ‖(quadraticChar FQ (x : FQ) : ℂ)‖ :=
          norm_sum_le _ _
      _ = ∑ _ ∈ (Finset.univ : Finset Wperp).erase 0, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx0 : (x : FQ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
          rcases quadraticChar_dichotomy hx0 with h1 | hm1
          · rw [h1]; norm_num
          · rw [hm1]; norm_num
      _ = ((q ^ (m - b) : ℕ) - 1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Wperp)),
            Finset.card_univ, hWperp_card, nsmul_one,
            Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos), Nat.cast_one]
  have hnorm_eq := congrArg norm hexpand
  rw [norm_mul, norm_mul, hG_norm] at hnorm_eq
  have hlhs_norm :
      ‖(q ^ (m - b) : ℂ) * ∑ β : W, (quadraticChar FQ (β : FQ) : ℂ)‖ =
        (q ^ (m - b) : ℝ) * |(∑ β : W, (quadraticChar FQ (β : FQ) : ℤ) : ℝ)| := by
    have hcast :
        (∑ β : W, (quadraticChar FQ (β : FQ) : ℂ)) =
          ((∑ β : W, (quadraticChar FQ (β : FQ) : ℤ) : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, norm_mul, norm_pow, Complex.norm_natCast, ← Complex.ofReal_intCast,
      Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rfl
  rw [← norm_mul, hlhs_norm] at hnorm_eq
  have hboundR :
      (q ^ (m - b) : ℝ) * |(∑ β : W, (quadraticChar FQ (β : FQ) : ℤ) : ℝ)| ≤
        (r : ℝ) * (((q ^ (m - b) : ℕ) : ℝ) - 1) := by
    rw [hnorm_eq]
    exact mul_le_mul_of_nonneg_left hsum_norm_le (Nat.cast_nonneg r)
  exact_mod_cast hboundR

private lemma sum_quadraticChar_sq_sub_nonsquare {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK2 : ringChar K ≠ 2) {d : K} (hd : ¬ IsSquare d) :
    ∑ y : K, (quadraticChar K (y ^ 2 - d) : ℤ) = -1 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd ⟨0, by ring⟩
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK2
  set S : Finset (K × K) := Finset.univ.filter fun p ↦ p.1 ^ 2 - p.2 ^ 2 = d
  have hsum_sqrts :
      (∑ y : K, (quadraticChar K (y ^ 2 - d) : ℤ)) + (Fintype.card K : ℤ) = (S.card : ℤ) := by
    have hterm : ∀ y : K,
        (quadraticChar K (y ^ 2 - d) : ℤ) + 1 =
          ((Finset.univ.filter fun u : K ↦ y ^ 2 - u ^ 2 = d).card : ℤ) := fun y ↦ by
      rw [← quadraticChar_card_sqrts hK2 (y ^ 2 - d)]
      congr 2
      ext u
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
    have hsum1 :
        ∑ y : K, ((quadraticChar K (y ^ 2 - d) : ℤ) + 1) =
          (∑ y : K, (quadraticChar K (y ^ 2 - d) : ℤ)) + (Fintype.card K : ℤ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← hsum1, Finset.sum_congr rfl fun y _ ↦ hterm y]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Fintype.sum_prod_type']
    simp only [S, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hS_card : S.card = Fintype.card Kˣ := by
    rw [← Fintype.card_coe S]
    symm
    refine Fintype.card_congr
      { toFun := fun s ↦ ⟨(((s : K) + d * (s : K)⁻¹) / 2, ((s : K) - d * (s : K)⁻¹) / 2), by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have hs0 : (s : K) ≠ 0 := s.ne_zero
          field_simp [h2, hs0]
          ring⟩
        invFun := fun p ↦ Units.mk0 (p.1.1 + p.1.2) fun h0 ↦ by
          have hp : p.1.1 ^ 2 - p.1.2 ^ 2 = d := (Finset.mem_filter.mp p.2).2
          have hmul : (p.1.1 - p.1.2) * (p.1.1 + p.1.2) = d := by linear_combination hp
          rw [h0, mul_zero] at hmul
          exact hd0 hmul.symm
        left_inv := fun s ↦ Units.ext (by dsimp; field_simp [h2]; ring)
        right_inv := fun p ↦ Subtype.ext (Prod.ext
          (by
            have hp : p.1.1 ^ 2 - p.1.2 ^ 2 = d := (Finset.mem_filter.mp p.2).2
            have hsum_ne : p.1.1 + p.1.2 ≠ 0 := fun h0 ↦ by
              have hmul : (p.1.1 - p.1.2) * (p.1.1 + p.1.2) = d := by linear_combination hp
              rw [h0, mul_zero] at hmul
              exact hd0 hmul.symm
            dsimp
            field_simp [h2, hsum_ne]
            linear_combination -hp)
          (by
            have hp : p.1.1 ^ 2 - p.1.2 ^ 2 = d := (Finset.mem_filter.mp p.2).2
            have hsum_ne : p.1.1 + p.1.2 ≠ 0 := fun h0 ↦ by
              have hmul : (p.1.1 - p.1.2) * (p.1.1 + p.1.2) = d := by linear_combination hp
              rw [h0, mul_zero] at hmul
              exact hd0 hmul.symm
            dsimp
            field_simp [h2, hsum_ne]
            linear_combination hp)) }
  rw [hS_card, Fintype.card_units] at hsum_sqrts
  have hK1 : 1 ≤ Fintype.card K := Fintype.card_pos
  zify [hK1] at hsum_sqrts
  linear_combination hsum_sqrts

private lemma frobeniusPow_half_quadraticChar_one {Fq FQ : Type*} [Field Fq] [Finite Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] (hFQ2 : ringChar FQ ≠ 2)
    (hm_even : Even (Module.finrank Fq FQ)) (hQ_odd : Odd (Fintype.card FQ))
    {x : FQ} (hxK : x ∈ IntermediateField.frobeniusPow Fq FQ (Module.finrank Fq FQ / 2))
    (hx0 : x ≠ 0) :
    quadraticChar FQ x = 1 := by
  let _ := Fintype.ofFinite Fq
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set m := Module.finrank Fq FQ
  set r := q ^ (m / 2)
  have hm_eq : m = 2 * (m / 2) := (Nat.two_mul_div_two_of_even hm_even).symm
  have hcardQ : Q = q ^ m := (card_eq_pow_finrank Fq FQ).1
  have hr_sq : r ^ 2 = Q := by
    dsimp [r]
    rw [← pow_mul, mul_comm (m / 2) 2, ← hm_eq, hcardQ]
  have hr_pos : 1 ≤ r := Nat.one_le_pow _ _ Fintype.card_pos
  have hr_odd : Odd r := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2 : 2 ∣ r := by omega
    have hQ2 : 2 ∣ Q := by rw [← hr_sq]; exact dvd_trans h2 (dvd_pow_self r two_ne_zero)
    obtain ⟨t, ht⟩ := hQ_odd
    omega
  have hr_fix : x ^ r = x := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card] at hxK
    exact hxK
  have hr1 : x ^ (r - 1) = 1 := by
    apply mul_right_cancel₀ hx0
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hr_pos, hr_fix]
  have hQ_half : Q / 2 = (r - 1) * ((r + 1) / 2) := by
    obtain ⟨k, hk⟩ := hr_odd
    have hQ : Q = (2 * k + 1) ^ 2 := by rw [← hr_sq, hk]
    have hsq_eq : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
    have h1 : Q / 2 = 2 * k ^ 2 + 2 * k := by rw [hQ, hsq_eq]; omega
    have hr1' : r - 1 = 2 * k := by omega
    have hr2' : (r + 1) / 2 = k + 1 := by omega
    rw [h1, hr1', hr2']
    ring
  rw [quadraticChar_eq_pow_of_char_ne_two hFQ2 hx0, hQ_half, pow_mul, hr1, one_pow]
  simp

private lemma exists_submodule_low_dim_achieving {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] (hFQ2 : ringChar FQ ≠ 2)
    (hm_even : Even (Module.finrank Fq FQ)) (hQ_odd : Odd (Fintype.card FQ)) {b : ℕ}
    (hbm2 : b ≤ Module.finrank Fq FQ / 2) :
    ∃ W₀ : Submodule Fq FQ, ∃ _ : Fintype W₀, Module.finrank Fq W₀ = b ∧
      ∑ β : W₀, (quadraticChar FQ (β : FQ) : ℤ) = (Fintype.card Fq ^ b : ℤ) - 1 := by
  classical
  set q := Fintype.card Fq
  set m := Module.finrank Fq FQ
  let K := IntermediateField.frobeniusPow Fq FQ (m / 2)
  have hdvd_m : m / 2 ∣ m :=
    ⟨2, by rw [mul_comm]; exact (Nat.two_mul_div_two_of_even hm_even).symm⟩
  have hK_dim : Module.finrank Fq K.toSubmodule = m / 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd hdvd_m
  obtain ⟨U, hU_dim⟩ :=
    exists_submodule_finrank_eq (K := Fq) (V := K.toSubmodule) (d := b) (hK_dim ▸ hbm2)
  let W₀ : Submodule Fq FQ := U.map K.toSubmodule.subtype
  let _ : Fintype W₀ := Fintype.ofFinite W₀
  let eU : U ≃ₗ[Fq] W₀ :=
    Submodule.equivMapOfInjective K.toSubmodule.subtype Subtype.coe_injective U
  have hW₀_dim : Module.finrank Fq W₀ = b := by rw [← eU.finrank_eq, hU_dim]
  have hW₀_card : Fintype.card W₀ = q ^ b := by
    have hnc := Module.natCard_eq_pow_finrank (K := Fq) (V := W₀)
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hW₀_dim] at hnc
  have hsum : ∑ β : W₀, (quadraticChar FQ (β : FQ) : ℤ) = (q ^ b : ℤ) - 1 := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset W₀)
      (fun β : W₀ ↦ (quadraticChar FQ (β : FQ) : ℤ)) (Finset.mem_univ (0 : W₀))
    have h0 : (quadraticChar FQ ((0 : W₀) : FQ) : ℤ) = 0 := by simp
    rw [h0, zero_add] at hadd
    rw [← hadd]
    have h1 : ∀ β ∈ (Finset.univ : Finset W₀).erase 0, (quadraticChar FQ (β : FQ) : ℤ) = 1 := by
      intro β hβ
      have hβ0 : (β : FQ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hβ).1 (Subtype.ext h)
      have hβK : (β : FQ) ∈ K := by
        obtain ⟨u, _, hu⟩ := Submodule.mem_map.mp β.2
        rw [← hu]
        exact u.2
      rw [frobeniusPow_half_quadraticChar_one hFQ2 hm_even hQ_odd hβK hβ0]
    rw [Finset.sum_congr rfl h1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : W₀)), Finset.card_univ, hW₀_card,
      nsmul_one]
    have h1_le : 1 ≤ q ^ b := Nat.one_le_pow _ _ Fintype.card_pos
    zify [h1_le]
  exact ⟨W₀, inferInstance, hW₀_dim, hsum⟩

private lemma exists_submodule_high_dim_achieving {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] (hFQ2 : ringChar FQ ≠ 2)
    (p : ℕ) [Fact p.Prime] [CharP Fq p] [CharP FQ p] (hm_even : Even (Module.finrank Fq FQ))
    (hQ_odd : Odd (Fintype.card FQ)) {b : ℕ} (hb_gt : Module.finrank Fq FQ / 2 < b)
    (hbm : b ≤ Module.finrank Fq FQ) :
    ∃ W₀ : Submodule Fq FQ, ∃ _ : Fintype W₀, Module.finrank Fq W₀ = b ∧
      ∑ β : W₀, (quadraticChar FQ (β : FQ) : ℤ) =
        (Fintype.card Fq ^ (Module.finrank Fq FQ / 2) : ℤ) -
          (Fintype.card Fq ^ (b - Module.finrank Fq FQ / 2) : ℤ) := by
  classical
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set m := Module.finrank Fq FQ
  set r := q ^ (m / 2)
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  have _ : Module.Finite (ZMod p) Fq := Module.Finite.of_finite
  set s := Module.finrank (ZMod p) Fq
  have hq_pow : q = p ^ s := by
    simpa [ZMod.card] using (FiniteField.pow_finrank_eq_card p Fq).symm
  have hr_pow : r = p ^ (s * (m / 2)) := by
    dsimp [r]
    rw [hq_pow, ← pow_mul]
  let K := IntermediateField.frobeniusPow Fq FQ (m / 2)
  have hdvd_m : m / 2 ∣ m :=
    ⟨2, by rw [mul_comm]; exact (Nat.two_mul_div_two_of_even hm_even).symm⟩
  have hK_dim : Module.finrank Fq K = m / 2 := IntermediateField.finrank_frobeniusPow_of_dvd hdvd_m
  have hK_card : Nat.card K = r := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hdvd_m, Nat.card_eq_fintype_card]
  have _ : Finite K := Subtype.finite
  let _ : Fintype K := Fintype.ofFinite K
  have hK_fintype : Fintype.card K = r := by rw [← Nat.card_eq_fintype_card, hK_card]
  have hK_ringChar : ringChar K ≠ 2 := by
    rw [Algebra.ringChar_eq K FQ]
    exact hFQ2
  have _ : Module.Free Fq K := Module.Free.of_divisionRing Fq K
  have _ : Module.Free K FQ := Module.Free.of_divisionRing K FQ
  have hKFQ_dim : Module.finrank K FQ = 2 := by
    have hmul := Module.finrank_mul_finrank Fq K FQ
    rw [hK_dim] at hmul
    have hm_eq : m = (m / 2) * 2 := by
      have := Nat.two_mul_div_two_of_even hm_even
      omega
    have hm2_pos : 0 < m / 2 := by
      obtain ⟨_, hm_pos⟩ := card_eq_pow_finrank Fq FQ
      omega
    exact Nat.mul_left_cancel hm2_pos (hmul.trans hm_eq)
  have hm_eq : m = 2 * (m / 2) := (Nat.two_mul_div_two_of_even hm_even).symm
  have hr_gt : 1 < r := Nat.one_lt_pow (by
    obtain ⟨_, hm_pos⟩ := card_eq_pow_finrank Fq FQ
    omega) Fintype.one_lt_card
  have hr_sq : r ^ 2 = Q := by
    dsimp [r]
    rw [← pow_mul, mul_comm (m / 2) 2, ← hm_eq]
    exact (card_eq_pow_finrank Fq FQ).1.symm
  let π : FQ →ₗ[Fq] (FQ ⧸ K.toSubmodule) := K.toSubmodule.mkQ
  have hquot_dim : Module.finrank Fq (FQ ⧸ K.toSubmodule) = m / 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank K.toSubmodule
    change Module.finrank Fq (FQ ⧸ K.toSubmodule) + Module.finrank Fq K = m at hadd
    rw [hK_dim] at hadd
    omega
  obtain ⟨U, hU_dim⟩ := exists_submodule_finrank_eq (K := Fq) (V := FQ ⧸ K.toSubmodule)
    (d := b - m / 2) (by omega)
  let W₀ : Submodule Fq FQ := U.comap π
  let _ : Fintype W₀ := Fintype.ofFinite W₀
  let _ : Fintype U := Fintype.ofFinite U
  have hK_le_W₀ : K.toSubmodule ≤ W₀ := fun k hk ↦ by
    change π k ∈ U
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K.toSubmodule).mpr hk]
    exact U.zero_mem
  let π' : W₀ →ₗ[Fq] U :=
    { toFun := fun x ↦ ⟨π x.1, x.2⟩
      map_add' := fun x y ↦ Subtype.ext (π.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (π.map_smul c x.1) }
  have hπ'_surj : Function.Surjective π' := fun u ↦ by
    obtain ⟨w, hw⟩ := Submodule.mkQ_surjective K.toSubmodule u.1
    exact ⟨⟨w, by change π w ∈ U; rw [hw]; exact u.2⟩, Subtype.ext hw⟩
  have hπ'_ker_dim : Module.finrank Fq (LinearMap.ker π') = m / 2 := by
    let eK : K.toSubmodule ≃ₗ[Fq] LinearMap.ker π' :=
      { toFun := fun k ↦
          ⟨⟨k.1, hK_le_W₀ k.2⟩, Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr k.2)⟩
        invFun := fun x ↦ ⟨x.1.1, by
          have hx0 : π x.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
          exact (Submodule.Quotient.mk_eq_zero K.toSubmodule).mp hx0⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [← eK.finrank_eq]
    exact hK_dim
  have hW₀_dim : Module.finrank Fq W₀ = b := by
    have hr := π'.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hπ'_surj, finrank_top, hU_dim, hπ'_ker_dim] at hr
    omega
  have hU_card : Fintype.card U = q ^ (b - m / 2) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := Fq) (V := U),
      Nat.card_eq_fintype_card, hU_dim]
  have hqout : ∀ z : FQ ⧸ K.toSubmodule, Submodule.Quotient.mk (Quotient.out z) = z :=
    fun z ↦ Quotient.out_eq z
  have hfiber_sum :
      (∑ β : W₀, (quadraticChar FQ (β : FQ) : ℤ)) =
        ∑ u : U, ∑ k : K,
          (quadraticChar FQ (Quotient.out (u : FQ ⧸ K.toSubmodule) + (k : FQ)) : ℤ) := by
    let hprod_equiv : W₀ ≃ U × K :=
      { toFun := fun β ↦ ⟨π' β, ⟨(β : FQ) - Quotient.out ((π' β : U) : FQ ⧸ K.toSubmodule), by
          change (β : FQ) - Quotient.out (π (β : FQ)) ∈ K.toSubmodule
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
          change π (β : FQ) - Submodule.Quotient.mk (Quotient.out (π (β : FQ))) = 0
          rw [hqout, sub_self]⟩⟩
        invFun := fun ⟨u, k⟩ ↦ ⟨Quotient.out (u : FQ ⧸ K.toSubmodule) + (k : FQ), by
          change π (Quotient.out (u : FQ ⧸ K.toSubmodule) + (k : FQ)) ∈ U
          dsimp [π]
          rw [hqout, (Submodule.Quotient.mk_eq_zero K.toSubmodule).mpr k.2, add_zero]
          exact u.2⟩
        left_inv := fun β ↦ Subtype.ext (add_sub_cancel _ _)
        right_inv := fun ⟨u, k⟩ ↦ Prod.ext
          (Subtype.ext (by
            change π (Quotient.out (u : FQ ⧸ K.toSubmodule) + (k : FQ)) = u
            dsimp [π]
            rw [hqout, (Submodule.Quotient.mk_eq_zero K.toSubmodule).mpr k.2, add_zero]))
          (Subtype.ext (by
            have hfst : π (Quotient.out (u : FQ ⧸ K.toSubmodule) + (k : FQ)) = u := by
              dsimp [π]
              rw [hqout, (Submodule.Quotient.mk_eq_zero K.toSubmodule).mpr k.2, add_zero]
            change (Quotient.out (u : FQ ⧸ K.toSubmodule) + (k : FQ)) -
                Quotient.out ((π (Quotient.out (u : FQ ⧸ K.toSubmodule) + (k : FQ)) :
                  FQ ⧸ K.toSubmodule)) = (k : FQ)
            rw [hfst, add_sub_cancel_left])) }
    rw [Fintype.sum_equiv hprod_equiv _
        (fun p : U × K ↦
          (quadraticChar FQ (Quotient.out (p.1 : FQ ⧸ K.toSubmodule) + (p.2 : FQ)) : ℤ))
        (fun β ↦ by
          set z := Quotient.out (π (β : FQ))
          change (quadraticChar FQ (β : FQ) : ℤ) =
            (quadraticChar FQ (z + ((β : FQ) - z)) : ℤ)
          rw [add_sub_cancel]),
      Fintype.sum_prod_type]
  have hzero_coset :
      ∑ k : K, (quadraticChar FQ (Quotient.out (0 : FQ ⧸ K.toSubmodule) + (k : FQ)) : ℤ) =
        (r : ℤ) - 1 := by
    set w₀ := Quotient.out (0 : FQ ⧸ K.toSubmodule)
    have hw₀K : w₀ ∈ K := by
      rw [← SetLike.mem_coe, show (K : Set FQ) = (K.toSubmodule : Set FQ) from rfl]
      change w₀ ∈ K.toSubmodule
      rw [← Submodule.Quotient.mk_eq_zero (p := K.toSubmodule)]
      exact Quotient.out_eq (0 : FQ ⧸ K.toSubmodule)
    let kw₀ : K := ⟨w₀, hw₀K⟩
    have hshift : (∑ k : K, (quadraticChar FQ (w₀ + (k : FQ)) : ℤ)) =
        ∑ k : K, (quadraticChar FQ (k : FQ) : ℤ) :=
      Equiv.sum_comp (Equiv.addLeft kw₀) (fun k : K ↦ (quadraticChar FQ (k : FQ) : ℤ))
    rw [hshift]
    have hadd := Finset.add_sum_erase (Finset.univ : Finset K)
      (fun k : K ↦ (quadraticChar FQ (k : FQ) : ℤ)) (Finset.mem_univ 0)
    have h0 : (quadraticChar FQ ((0 : K) : FQ) : ℤ) = 0 := by simp
    rw [h0, zero_add] at hadd
    rw [← hadd]
    have h1 : ∀ k ∈ (Finset.univ : Finset K).erase 0, (quadraticChar FQ (k : FQ) : ℤ) = 1 :=
      fun k hk ↦ by
        have hk0 : (k : FQ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h)
        rw [frobeniusPow_half_quadraticChar_one hFQ2 hm_even hQ_odd k.2 hk0]
    rw [Finset.sum_congr rfl h1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ, hK_fintype,
      nsmul_one]
    have hr1 : 1 ≤ r := by omega
    zify [hr1]
  have hnon_coset : ∀ u : FQ ⧸ K.toSubmodule, u ≠ 0 →
      ∑ k : K, (quadraticChar FQ (Quotient.out u + (k : FQ)) : ℤ) = -1 := by
    intro u hu0
    set w := Quotient.out u
    have hw_notK : w ∉ K := by
      intro hwK
      apply hu0
      rw [← Quotient.out_eq u]
      exact (Submodule.Quotient.mk_eq_zero K.toSubmodule).mpr hwK
    have hnorm_formula : ∀ k : K,
        Algebra.norm K (w + (k : FQ)) =
          k ^ 2 + Algebra.trace K FQ w * k + Algebra.norm K w := by
      intro k
      apply (algebraMap K FQ).injective
      have hdiv_pow : (Nat.card FQ - 1) / (Nat.card K - 1) = r + 1 := by
        rw [Nat.card_eq_fintype_card, hK_card, show Fintype.card FQ = Q from rfl, ← hr_sq]
        have hmul : (r - 1) * (r + 1) = r ^ 2 - 1 := by
          zify [hr_gt.le, Nat.one_le_pow 2 r (by omega)]
          ring
        rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
      have hk_fix : (k : FQ) ^ r = (k : FQ) := by
        have hkK := k.2
        rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card] at hkK
        exact hkK
      have hpow_add : (w + (k : FQ)) ^ r = w ^ r + (k : FQ) := by
        rw [hr_pow, add_pow_char_pow w (k : FQ) p (s * (m / 2)), ← hr_pow, hk_fix]
      have htr_eq : algebraMap K FQ (Algebra.trace K FQ w) = w + w ^ r := by
        rw [FiniteField.algebraMap_trace_eq_sum_pow K FQ w, hKFQ_dim, Finset.sum_range_succ,
          Finset.range_one, Finset.sum_singleton, Nat.card_eq_fintype_card, hK_fintype, pow_zero,
          pow_one, pow_one]
      rw [FiniteField.algebraMap_norm_eq_pow (K := K) (x := w + (k : FQ)), hdiv_pow,
        pow_succ (w + (k : FQ)) r, hpow_add, map_add, map_add, map_pow, map_mul, htr_eq,
        FiniteField.algebraMap_norm_eq_pow (K := K) (x := w), hdiv_pow, pow_succ w r]
      change (w ^ r + (k : FQ)) * (w + (k : FQ)) =
        (k : FQ) ^ 2 + (w + w ^ r) * (k : FQ) + w ^ r * w
      ring
    have hK_two : (2 : K) ≠ 0 := Ring.two_ne_zero hK_ringChar
    set t₂ : K := Algebra.trace K FQ w * 2⁻¹
    set d : K := t₂ ^ 2 - Algebra.norm K w
    have hnorm_sq : ∀ k : K, Algebra.norm K (w + (k : FQ)) = (k + t₂) ^ 2 - d := fun k ↦ by
      rw [hnorm_formula]
      dsimp [d, t₂]
      have h2t : 2 * (Algebra.trace K FQ w * 2⁻¹) = Algebra.trace K FQ w := by
        rw [mul_comm, mul_assoc, inv_mul_cancel₀ hK_two, mul_one]
      calc k ^ 2 + Algebra.trace K FQ w * k + Algebra.norm K w
          = k ^ 2 + 2 * (Algebra.trace K FQ w * 2⁻¹) * k + Algebra.norm K w := by rw [h2t]
        _ = (k + Algebra.trace K FQ w * 2⁻¹) ^ 2 -
              ((Algebra.trace K FQ w * 2⁻¹) ^ 2 - Algebra.norm K w) := by ring
    have hd_nonsq : ¬ IsSquare d := by
      rintro ⟨a, ha⟩
      set k₀ : K := a - t₂
      have hnorm0 : Algebra.norm K (w + (k₀ : FQ)) = 0 := by
        rw [hnorm_sq k₀]
        have hk0 : k₀ + t₂ = a := sub_add_cancel a t₂
        rw [hk0, sq, ← ha, sub_self]
      have hw_add0 : w + (k₀ : FQ) = 0 := Algebra.norm_eq_zero_iff.mp hnorm0
      have hw_eq : w = ((-k₀ : K) : FQ) := eq_neg_of_add_eq_zero_left hw_add0
      exact hw_notK (hw_eq ▸ (-k₀).2)
    have hchar_eq : ∀ k : K,
        (quadraticChar FQ (w + (k : FQ)) : ℤ) =
          (quadraticChar K ((k + t₂) ^ 2 - d) : ℤ) := fun k ↦ by
      rw [← MulChar.normLift_quadraticChar (K := K) (E := FQ), MulChar.normLift_apply, hnorm_sq k]
    simp_rw [hchar_eq]
    have hshift :
        (∑ k : K, (quadraticChar K ((k + t₂) ^ 2 - d) : ℤ)) =
          ∑ y : K, (quadraticChar K (y ^ 2 - d) : ℤ) :=
      Equiv.sum_comp (Equiv.addRight t₂) (fun y : K ↦ (quadraticChar K (y ^ 2 - d) : ℤ))
    rw [hshift]
    exact sum_quadraticChar_sq_sub_nonsquare hK_ringChar hd_nonsq
  refine ⟨W₀, inferInstance, hW₀_dim, ?_⟩
  rw [hfiber_sum, ← Finset.add_sum_erase (Finset.univ : Finset U) _ (Finset.mem_univ (0 : U))]
  have hzero_u :
      (∑ k : K, (quadraticChar FQ (Quotient.out ((0 : U) : FQ ⧸ K.toSubmodule) + (k : FQ)) : ℤ)) =
        (r : ℤ) - 1 := hzero_coset
  have hsum_rest :
      (∑ u ∈ (Finset.univ : Finset U).erase 0,
          ∑ k : K, (quadraticChar FQ (Quotient.out (u : FQ ⧸ K.toSubmodule) + (k : FQ)) : ℤ)) =
        -((q ^ (b - m / 2) : ℤ) - 1) := by
    have hterm : ∀ u ∈ (Finset.univ : Finset U).erase 0,
        (∑ k : K, (quadraticChar FQ (Quotient.out (u : FQ ⧸ K.toSubmodule) + (k : FQ)) : ℤ)) =
          -1 := fun u hu ↦
      hnon_coset (u : FQ ⧸ K.toSubmodule) (fun h0 ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h0))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : U)), Finset.card_univ, hU_card, nsmul_eq_mul]
    have h1 : 1 ≤ q ^ (b - m / 2) := Nat.one_le_pow _ _ Fintype.card_pos
    zify [h1]
    ring
  rw [hzero_u, hsum_rest]
  dsimp [r, q, m]
  ring

private lemma abs_sum_quadraticChar_submodule_le {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {b : ℕ} (W : Submodule Fq FQ)
    [Fintype W] (hdimW : Module.finrank Fq W = b) :
    -(Fintype.card Fq ^ b - 1 : ℤ) ≤ ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ) ∧
      ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ) ≤ (Fintype.card Fq ^ b - 1 : ℤ) := by
  have hW_card : Fintype.card W = Fintype.card Fq ^ b := by
    have hnc := Module.natCard_eq_pow_finrank (K := Fq) (V := W)
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hdimW] at hnc
  have hadd := Finset.add_sum_erase (Finset.univ : Finset W)
    (fun β : W ↦ (quadraticChar FQ (β : FQ) : ℤ)) (Finset.mem_univ (0 : W))
  have h0 : (quadraticChar FQ ((0 : W) : FQ) : ℤ) = 0 := by simp
  rw [h0, zero_add] at hadd
  rw [← hadd]
  have h1 : 1 ≤ Fintype.card Fq ^ b := Nat.one_le_pow _ _ Fintype.card_pos
  have hc : ((Finset.univ : Finset W).erase 0).card = Fintype.card Fq ^ b - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : W)), Finset.card_univ, hW_card]
  constructor
  · have hle : ∑ _ ∈ (Finset.univ : Finset W).erase 0, (-1 : ℤ) ≤
        ∑ β ∈ (Finset.univ : Finset W).erase 0, (quadraticChar FQ (β : FQ) : ℤ) :=
      Finset.sum_le_sum fun β hβ ↦ by
        have hβ0 : (β : FQ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hβ).1 (Subtype.ext h)
        rcases quadraticChar_dichotomy hβ0 with h1' | hm1
        · rw [h1']; omega
        · rw [hm1]
    rw [Finset.sum_const, hc, nsmul_eq_mul] at hle
    zify [h1] at hle
    linarith
  · have hle : ∑ β ∈ (Finset.univ : Finset W).erase 0, (quadraticChar FQ (β : FQ) : ℤ) ≤
        ∑ _ ∈ (Finset.univ : Finset W).erase 0, (1 : ℤ) :=
      Finset.sum_le_sum fun β hβ ↦ by
        have hβ0 : (β : FQ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hβ).1 (Subtype.ext h)
        rcases quadraticChar_dichotomy hβ0 with h1' | hm1
        · rw [h1']
        · rw [hm1]; omega
    rw [Finset.sum_const, hc, nsmul_eq_mul] at hle
    zify [h1] at hle
    linarith

private lemma ghw_eq_of_bounds {Fq : Type*} [Field Fq] {ι : Type*} [Finite ι]
    {C : TauCeti.LinearCode Fq ι} {b k RHS : ℕ} (hk_pos : 0 < k) (hbC : b ≤ Module.finrank Fq C)
    (D₀ : TauCeti.LinearCode Fq ι) (hD₀C : D₀ ≤ C) (hD₀dim : Module.finrank Fq D₀ = b)
    (hD₀eq : k * (TauCeti.subcodeSupport D₀).ncard = RHS)
    (hlow : ∀ D ≤ C, Module.finrank Fq D = b → RHS ≤ k * (TauCeti.subcodeSupport D).ncard) :
    k ∣ RHS ∧ TauCeti.generalizedHammingWeight C b = RHS / k := by
  refine ⟨⟨(TauCeti.subcodeSupport D₀).ncard, hD₀eq.symm⟩, le_antisymm ?_ ?_⟩
  · rw [← hD₀eq, Nat.mul_div_cancel_left _ hk_pos]
    exact TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hD₀C hD₀dim
  · rw [TauCeti.le_generalizedHammingWeight_iff hbC]
    intro D hDC hdimD
    have hle : k * (RHS / k) ≤ k * (TauCeti.subcodeSupport D).ncard := by
      rw [← hD₀eq, Nat.mul_div_cancel_left _ hk_pos, hD₀eq]
      exact hlow D hDC hdimD
    exact Nat.le_of_mul_le_mul_left hle hk_pos

/-- **Theorem 23 (, `main.tex:922-931`)**: when `n1Param Fq FQ N = 2`,
`N ∣ Fintype.card FQ - 1`, and `1 ≤ b ≤ Module.finrank Fq FQ` (covering `2 ≤ b ≤ m - 1`),
`m = Module.finrank Fq FQ` is even, and
- for `1 ≤ b ≤ m / 2`: `N * q^b ∣ (q^b - 1) * (Q - q^(m/2))` and
  `dd_b(C(Q, N)) = (q^b - 1) * (Q - q^(m/2)) / (N * q^b)`;
- for `m / 2 < b ≤ m`: `N * q^b ∣ Q * q^b - 2 * Q + q^b` and
  `dd_b(C(Q, N)) = (Q * q^b - 2 * Q + q^b) / (N * q^b)`. -/
theorem generalizedHammingWeight_irrCyclicCode_of_n1Param_eq_two {Fq FQ : Type*} [Field Fq]
    [Fintype Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ} {α : FQˣ}
    (hα : IsPrimitiveElem α) (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 2)
    (hb1 : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) :
    Even (Module.finrank Fq FQ) ∧
      (b ≤ Module.finrank Fq FQ / 2 →
        N * Fintype.card Fq ^ b ∣
            (Fintype.card Fq ^ b - 1) *
              (Fintype.card FQ - Fintype.card Fq ^ (Module.finrank Fq FQ / 2)) ∧
          TauCeti.generalizedHammingWeight (irrCyclicCode Fq FQ N α) b =
            (Fintype.card Fq ^ b - 1) *
                (Fintype.card FQ - Fintype.card Fq ^ (Module.finrank Fq FQ / 2)) /
              (N * Fintype.card Fq ^ b)) ∧
      (Module.finrank Fq FQ / 2 < b →
        N * Fintype.card Fq ^ b ∣
            (Fintype.card FQ * Fintype.card Fq ^ b - 2 * Fintype.card FQ +
              Fintype.card Fq ^ b) ∧
          TauCeti.generalizedHammingWeight (irrCyclicCode Fq FQ N α) b =
            (Fintype.card FQ * Fintype.card Fq ^ b - 2 * Fintype.card FQ +
                Fintype.card Fq ^ b) /
              (N * Fintype.card Fq ^ b)) := by
  classical
  obtain ⟨p, hp_char⟩ := CharP.exists Fq
  have _ : CharP Fq p := hp_char
  have hp : p.Prime := CharP.char_is_prime Fq p
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP FQ p := charP_of_injective_algebraMap (algebraMap Fq FQ).injective p
  obtain ⟨hm_even, hQ_odd, _⟩ := even_finrank_of_n1Param_eq_two hN hN1
  obtain ⟨ε, hε_pm, hwt⟩ := irrCyclicWord_weight_n1Param_eq_two hα hN hN1
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set m := Module.finrank Fq FQ
  set r := q ^ (m / 2)
  set C := irrCyclicCode Fq FQ N α
  have hcardQ : Q = q ^ m := (card_eq_pow_finrank Fq FQ).1
  have hm_eq : m = 2 * (m / 2) := (Nat.two_mul_div_two_of_even hm_even).symm
  have hr_sq : r ^ 2 = Q := by
    dsimp [r]
    rw [← pow_mul, mul_comm (m / 2) 2, ← hm_eq, hcardQ]
  have hr_le_Q : r ≤ Q := by
    rw [hcardQ]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.div_le_self _ 2)
  have hFQ2 : ringChar FQ ≠ 2 := by
    rw [ringChar.eq FQ p]
    intro hp2
    subst hp2
    have hm_pos : 0 < m := (card_eq_pow_finrank Fq FQ).2
    have hq2 : 2 ∣ q := by
      let _ : Algebra (ZMod 2) Fq := ZMod.algebra Fq 2
      have _ : Module.Finite (ZMod 2) Fq := Module.Finite.of_finite
      have hq := FiniteField.pow_finrank_eq_card 2 Fq
      dsimp [q]
      rw [← hq]
      exact dvd_pow_self 2 Module.finrank_pos.ne'
    have hQ2 : 2 ∣ Q := by rw [hcardQ]; exact dvd_trans hq2 (dvd_pow_self q hm_pos.ne')
    obtain ⟨t, ht⟩ := hQ_odd
    omega
  have hk0 : qOrderMod q ((Q - 1) / N) = m :=
    qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by omega)
  have hdimC : Module.finrank Fq C = m := by
    rw [finrank_irrCyclicCode hα hN, hk0]
  have hden_pos : 0 < N * q ^ b :=
    Nat.mul_pos (pos_of_dvd_card_sub_one hN).1 (pow_pos Fintype.card_pos b)
  have hqb1 : 1 ≤ q ^ b := Nat.one_le_pow _ _ Fintype.card_pos
  have hsub_lb : ∀ W₀ : Submodule Fq FQ, ∀ _ : Fintype W₀, Module.finrank Fq W₀ = b →
      ∃ W : Submodule Fq FQ, ∃ _ : Fintype W, Module.finrank Fq W = b ∧
        ε * ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ) =
          -(∑ β : W₀, (quadraticChar FQ (β : FQ) : ℤ)) := by
    intro W₀ _ hW₀
    rcases hε_pm with rfl | rfl
    · let W' := W₀.map (LinearMap.mulLeft Fq (α : FQ))
      let _ : Fintype W' := Fintype.ofFinite W'
      obtain ⟨hdimW', hsumW'⟩ := map_mulLeft_finrank_and_sum hFQ2 hα W₀
      exact ⟨W', inferInstance, hdimW'.trans hW₀, by rw [hsumW', one_mul]⟩
    · exact ⟨W₀, inferInstance, hW₀, by ring⟩
  refine ⟨hm_even, fun hbm2 ↦ ?_, fun hm2b ↦ ?_⟩
  · have hlow : ∀ D : TauCeti.LinearCode Fq (Fin ((Q - 1) / N)), D ≤ C → Module.finrank Fq D = b →
        (q ^ b - 1) * (Q - r) ≤ N * q ^ b * (TauCeti.subcodeSupport D).ncard := by
      intro D hDC hdimD
      obtain ⟨hmap, hdimW⟩ := subcode_eq_map_of_le_irrCyclicCode hα hN D hDC hdimD hk0
      set W := D.comap (irrCyclicWord Fq FQ N α)
      let _ : Fintype W := Fintype.ofFinite W
      obtain ⟨_, _, hmst⟩ := master_subcodeSupport_n1Param_eq_two hα hN hN1 hb1 hwt W hdimW
      rw [hmap] at hmst
      obtain ⟨hlo, hhi⟩ := abs_sum_quadraticChar_submodule_le W hdimW
      change -((q : ℤ) ^ b - 1) ≤ _ at hlo
      change _ ≤ ((q : ℤ) ^ b - 1) at hhi
      have hneg_le : -((q : ℤ) ^ b - 1) ≤ ε * ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ) := by
        rcases hε_pm with rfl | rfl <;> omega
      have hmst' : (((q ^ b - 1) * (Q - r) : ℕ) : ℤ) ≤
          ((N * q ^ b * (TauCeti.subcodeSupport D).ncard : ℕ) : ℤ) := by
        have hmul_r := mul_le_mul_of_nonneg_left hneg_le (Nat.cast_nonneg r : (0 : ℤ) ≤ r)
        have hmst_eq : (N : ℤ) * (q : ℤ) ^ b * ((TauCeti.subcodeSupport D).ncard : ℤ) =
            ((q : ℤ) ^ b - 1) * (Q : ℤ) +
              (r : ℤ) * (ε * ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ)) := by
          dsimp [r]; push_cast [q, Q, m] at hmst ⊢; linear_combination hmst
        zify [hqb1, hr_le_Q]
        linarith [hmst_eq, hmul_r]
      exact_mod_cast hmst'
    obtain ⟨W₀, _, hW₀_dim, hW₀_sum⟩ :=
      exists_submodule_low_dim_achieving hFQ2 hm_even hQ_odd hbm2
    obtain ⟨W, _, hW_dim, hW_sum⟩ := hsub_lb W₀ inferInstance hW₀_dim
    obtain ⟨hD₀C, hD₀dim, hmst⟩ := master_subcodeSupport_n1Param_eq_two hα hN hN1 hb1 hwt W hW_dim
    have hD₀eq : N * q ^ b * (TauCeti.subcodeSupport (W.map (irrCyclicWord Fq FQ N α))).ncard =
        (q ^ b - 1) * (Q - r) := by
      apply Nat.cast_injective (R := ℤ)
      zify [hqb1, hr_le_Q]
      have hε_eq : ε * ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ) = -((q : ℤ) ^ b - 1) := by
        rw [hW_sum, hW₀_sum]
      have hmst_eq : (N : ℤ) * (q : ℤ) ^ b *
            ((TauCeti.subcodeSupport (W.map (irrCyclicWord Fq FQ N α))).ncard : ℤ) =
          ((q : ℤ) ^ b - 1) * (Q : ℤ) +
            (r : ℤ) * (ε * ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ)) := by
        dsimp [r]; push_cast [q, Q, m] at hmst ⊢; linear_combination hmst
      rw [hmst_eq, hε_eq]
      ring
    exact ghw_eq_of_bounds hden_pos (hdimC ▸ hbm) _ hD₀C hD₀dim hD₀eq hlow
  · have h2Q_le : 2 * Q ≤ Q * q ^ b := by
      have hm2_ge : 1 ≤ m / 2 := by
        obtain ⟨_, hm_pos⟩ := card_eq_pow_finrank Fq FQ
        omega
      have hb2 : 2 ≤ b := by omega
      have hq3 : 2 ≤ q := Fintype.one_lt_card
      have hqb2 : 2 ≤ q ^ b := by
        calc 2 ≤ q := hq3
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ b := Nat.pow_le_pow_right Fintype.card_pos (by omega)
      calc 2 * Q = Q * 2 := by ring
        _ ≤ Q * q ^ b := Nat.mul_le_mul_left Q hqb2
    have hr_factor : q ^ (b - m / 2) * q ^ (m - b) = r := by
      dsimp [r]
      rw [← pow_add]
      congr 1
      omega
    have hlow : ∀ D : TauCeti.LinearCode Fq (Fin ((Q - 1) / N)), D ≤ C → Module.finrank Fq D = b →
        Q * q ^ b - 2 * Q + q ^ b ≤ N * q ^ b * (TauCeti.subcodeSupport D).ncard := by
      intro D hDC hdimD
      obtain ⟨hmap, hdimW⟩ := subcode_eq_map_of_le_irrCyclicCode hα hN D hDC hdimD hk0
      set W := D.comap (irrCyclicWord Fq FQ N α)
      let _ : Fintype W := Fintype.ofFinite W
      obtain ⟨_, _, hmst⟩ := master_subcodeSupport_n1Param_eq_two hα hN hN1 hb1 hwt W hdimW
      rw [hmap] at hmst
      have hbd := orthogonalComplement_quadraticChar_bound hFQ2 p hr_sq W hdimW hbm
      set S := ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ)
      have hS_bound : (r : ℤ) * |S| ≤ (r : ℤ) * ((r : ℤ) - (q : ℤ) ^ (b - m / 2)) := by
        have hmul := mul_le_mul_of_nonneg_left hbd
          (pow_nonneg (Nat.cast_nonneg q : (0 : ℤ) ≤ q) (b - m / 2))
        have hr_f : (q : ℤ) ^ (b - m / 2) * (q : ℤ) ^ (m - b) = (r : ℤ) := by
          exact_mod_cast hr_factor
        have hL : (q : ℤ) ^ (b - m / 2) * ((q : ℤ) ^ (m - b) * |S|) = (r : ℤ) * |S| := by
          rw [← mul_assoc, hr_f]
        have hR : (q : ℤ) ^ (b - m / 2) * ((r : ℤ) * ((q : ℤ) ^ (m - b) - 1)) =
            (r : ℤ) * ((r : ℤ) - (q : ℤ) ^ (b - m / 2)) := by
          linear_combination (r : ℤ) * hr_f
        change (q : ℤ) ^ (b - m / 2) * ((q : ℤ) ^ (m - b) * |S|) ≤
          (q : ℤ) ^ (b - m / 2) * ((r : ℤ) * ((q : ℤ) ^ (m - b) - 1)) at hmul
        rw [hL, hR] at hmul
        exact hmul
      have hεS : -(r : ℤ) * ((r : ℤ) - (q : ℤ) ^ (b - m / 2)) ≤ ε * (r : ℤ) * S := by
        have habs : (r : ℤ) * (-S) ≤ (r : ℤ) * |S| ∧ (r : ℤ) * S ≤ (r : ℤ) * |S| := by
          constructor <;> exact mul_le_mul_of_nonneg_left
            (by first | exact neg_le_abs S | exact le_abs_self S) (Nat.cast_nonneg r)
        rcases hε_pm with rfl | rfl <;> linarith
      have hrQ : (r : ℤ) * (r : ℤ) = (Q : ℤ) := by exact_mod_cast (by simpa [sq] using hr_sq)
      have hrqb : (r : ℤ) * (q : ℤ) ^ (b - m / 2) = (q : ℤ) ^ b := by
        have : r * q ^ (b - m / 2) = q ^ b := by
          dsimp [r]; rw [← pow_add]; congr 1; omega
        exact_mod_cast this
      have hmst' : ((Q * q ^ b - 2 * Q + q ^ b : ℕ) : ℤ) ≤
          ((N * q ^ b * (TauCeti.subcodeSupport D).ncard : ℕ) : ℤ) := by
        have hmst_eq : (N : ℤ) * (q : ℤ) ^ b * ((TauCeti.subcodeSupport D).ncard : ℤ) =
            ((q : ℤ) ^ b - 1) * (Q : ℤ) + ε * (r : ℤ) * S := by
          dsimp [r]; push_cast [q, Q, m] at hmst ⊢; linear_combination hmst
        zify [h2Q_le]
        linarith [hmst_eq, hεS, hrQ, hrqb]
      exact_mod_cast hmst'
    obtain ⟨W₀, _, hW₀_dim, hW₀_sum⟩ :=
      exists_submodule_high_dim_achieving hFQ2 p hm_even hQ_odd hm2b hbm
    obtain ⟨W, _, hW_dim, hW_sum⟩ := hsub_lb W₀ inferInstance hW₀_dim
    obtain ⟨hD₀C, hD₀dim, hmst⟩ := master_subcodeSupport_n1Param_eq_two hα hN hN1 hb1 hwt W hW_dim
    have hrQ : (r : ℤ) * (r : ℤ) = (Q : ℤ) := by exact_mod_cast (by simpa [sq] using hr_sq)
    have hrqb : (r : ℤ) * (q : ℤ) ^ (b - m / 2) = (q : ℤ) ^ b := by
      have : r * q ^ (b - m / 2) = q ^ b := by
        dsimp [r]; rw [← pow_add]; congr 1; omega
      exact_mod_cast this
    have hD₀eq : N * q ^ b * (TauCeti.subcodeSupport (W.map (irrCyclicWord Fq FQ N α))).ncard =
        Q * q ^ b - 2 * Q + q ^ b := by
      apply Nat.cast_injective (R := ℤ)
      zify [h2Q_le]
      have hε_eq : ε * ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ) =
          -((r : ℤ) - (q : ℤ) ^ (b - m / 2)) := by
        rw [hW_sum, hW₀_sum]; dsimp only [q, m, r]; push_cast; ring
      have hmst_eq : (N : ℤ) * (q : ℤ) ^ b *
            ((TauCeti.subcodeSupport (W.map (irrCyclicWord Fq FQ N α))).ncard : ℤ) =
          ((q : ℤ) ^ b - 1) * (Q : ℤ) +
            (r : ℤ) * (ε * ∑ β : W, (quadraticChar FQ (β : FQ) : ℤ)) := by
        dsimp [r]; push_cast [q, Q, m] at hmst ⊢; linear_combination hmst
      rw [hmst_eq, hε_eq]
      linear_combination -hrQ + hrqb
    exact ghw_eq_of_bounds hden_pos (hdimC ▸ hbm) _ hD₀C hD₀dim hD₀eq hlow

end N1ParamTwo

end Papers.arxiv_2203_11567
