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

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases

/-!
# $b$-Symbol Weight Formula for Irreducible Cyclic Codes

Formalization of the Section 3 weight formula from `arXiv:2203.11567v1` (Lemma 6
, Theorem 8 , and Corollary 12 at `L528–542`; see
`WeightEnumeratorLemSix.lean` for Lemma 10 and Example 11 / Table 1, and
`ConstantWeightCirculant.lean` for Theorem 14, `N₁ = 1`, and Conjecture 15).

## Main declarations

* `Papers.arxiv_2203_11567.algebraMap_mem_cyclotomicClass_zero`,
  `Papers.arxiv_2203_11567.pow_mem_cyclotomicClass_zero`,
  `Papers.arxiv_2203_11567.cyclotomicClass_mul_mem`,
  `Papers.arxiv_2203_11567.sum_algebraMap_mul_pow_eq_zero_iff`:
  cyclotomic membership and `Fq`-linear independence lemmas for `{1, θ, ..., θ^{b-1}}` (`b ≤ k₀`).
* `Papers.arxiv_2203_11567.hammingNorm_irrCyclicWord`,
  `Papers.arxiv_2203_11567.hammingNorm_irrCyclicWord_re`,
  `Papers.arxiv_2203_11567.hammingNorm_irrCyclicWord_eq_of_n1Param_eq_one`:
  unconditional Hamming weight formula for `c(β) ∈ C(Q, N)` (Lemma 6) and its `N₁ = 1` value.
* `Papers.arxiv_2203_11567.bSymbolWeight_comp_pow_cyclicShiftPerm`,
  `Papers.arxiv_2203_11567.bSymbolWeight_pow_cyclicShiftEquiv_symm`,
  `Papers.arxiv_2203_11567.bSymbolWeight_pow_cyclicShift`,
  `Papers.arxiv_2203_11567.linearIndependent_irrCyclicWord_shifts`,
  `Papers.arxiv_2203_11567.linearIndependent_irrCyclicWord_shifts_of_qOrderMod_eq_finrank`:
  cyclic-shift invariance of `TauCeti.bSymbolWeight` and linear independence of `{τ^j c(β)}` for
  `1 ≤ b ≤ k₀`.
* `Papers.arxiv_2203_11567.uClassIndex`,
  `Papers.arxiv_2203_11567.uClassIndex_def`,
  `Papers.arxiv_2203_11567.uClassIndex_lt`,
  `Papers.arxiv_2203_11567.sum_algebraMap_mul_pow_mem_cyclotomicClass_uClassIndex`,
  `Papers.arxiv_2203_11567.uClassIndex_eq_iff`,
  `Papers.arxiv_2203_11567.bSymbolWeight_irrCyclicWord`,
  `Papers.arxiv_2203_11567.bSymbolWeight_irrCyclicWord_eq_sum_card_uSet`,
  `Papers.arxiv_2203_11567.cor_l534_literal_counterexample`:
  Theorem 8 (`1 ≤ b ≤ k₀`), the repaired Corollary 12 (`L528–542`), and the literal counterexample
  to the unshifted `L534` index typo.

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`, Section 3):
  * Lemma 6 (, L400–406): `hammingNorm_irrCyclicWord`.
  * Theorem 8 (, L417–427): `bSymbolWeight_irrCyclicWord`,
    `linearIndependent_irrCyclicWord_shifts`.
  * Corollary 12 (L528–542): `bSymbolWeight_irrCyclicWord_eq_sum_card_uSet`,
    `cor_l534_literal_counterexample`.

## Formalization Notes

* Corollary 12 (`L534`) shadows the outer index `i` and omits the shift `i + j` in
  `η_{i+j}^{(N₁, Q)}` (`cor_l534_literal_counterexample`).
-/

public section

namespace Papers.arxiv_2203_11567

open Finset Polynomial

/-! ### Shared Subfield, Cyclotomic, and Linear-Independence Helpers -/

section Helpers

private lemma sub_one_dvd_pow_sub_one' (a k : ℕ) : a - 1 ∣ a ^ k - 1 := by
  simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow a 1 k

private lemma traceAddChar_algebraMap_mul (p : ℕ) [Fact p.Prime]
    {Fq FQ : Type*} [Field Fq] [Finite Fq] [Field FQ] [Finite FQ]
    [Algebra Fq FQ] [CharP Fq p] [CharP FQ p] (a : Fq) (z : FQ) :
    FiniteField.traceAddChar p FQ (algebraMap Fq FQ a * z) =
      FiniteField.traceAddChar p Fq (a * Algebra.trace Fq FQ z) := by
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  let _ : Algebra (ZMod p) FQ := ZMod.algebra FQ p
  have _ : IsScalarTower (ZMod p) Fq FQ :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : FiniteDimensional (ZMod p) Fq := Module.Finite.of_finite
  have _ : FiniteDimensional Fq FQ := Module.Finite.of_finite
  rw [FiniteField.traceAddChar_apply, FiniteField.traceAddChar_apply]
  have htr : Algebra.trace (ZMod p) FQ (algebraMap Fq FQ a * z) =
      Algebra.trace (ZMod p) Fq (a * Algebra.trace Fq FQ z) := by
    rw [← Algebra.smul_def a z, ← Algebra.trace_trace (R := ZMod p) (S := Fq) (T := FQ),
      LinearMap.map_smul, smul_eq_mul]
  have hFq : ZMod.algebra Fq p = ‹Algebra (ZMod p) Fq› := Subsingleton.elim _ _
  have hFQ : ZMod.algebra FQ p = ‹Algebra (ZMod p) FQ› := Subsingleton.elim _ _
  rw [hFq, hFQ, htr]

private lemma units_map_algebraMap_range (Fq FQ : Type*) [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ] {α : FQˣ} (hα : IsPrimitiveElem α) :
    (Units.map (algebraMap Fq FQ).toMonoidHom).range =
      Subgroup.zpowers (α ^ ((Fintype.card FQ - 1) / (Fintype.card Fq - 1))) := by
  classical
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hQ1_pos : 0 < Q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hdvd_q : q - 1 ∣ Q - 1 := by
    obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
    rw [show Q = Fintype.card FQ from rfl, hcard]
    exact sub_one_dvd_pow_sub_one' _ _
  let ι : Fqˣ →* FQˣ := Units.map (algebraMap Fq FQ).toMonoidHom
  have hι_inj : Function.Injective ι := fun u₁ u₂ hu ↦
    Units.ext ((algebraMap Fq FQ).injective (congrArg Units.val hu))
  have hle : ι.range ≤ Subgroup.zpowers (α ^ ((Q - 1) / (q - 1))) := by
    rintro z ⟨u, rfl⟩
    obtain ⟨t, _, ht⟩ := hα.exists_pow_eq (ι u)
    have hpow_u : u ^ (q - 1) = 1 := by
      rw [show q - 1 = Fintype.card Fqˣ from (Fintype.card_units (α := Fq)).symm]
      exact pow_card_eq_one
    have hpow_z : (α ^ t) ^ (q - 1) = 1 := by
      rw [ht, ← map_pow, hpow_u, map_one]
    have hdvd_t : Q - 1 ∣ t * (q - 1) := by
      rw [← hα.orderOf_eq]
      exact orderOf_dvd_of_pow_eq_one (by simpa [pow_mul] using hpow_z)
    have hQ1_eq : Q - 1 = ((Q - 1) / (q - 1)) * (q - 1) := (Nat.div_mul_cancel hdvd_q).symm
    have hdvd_div : (Q - 1) / (q - 1) ∣ t := by
      rw [hQ1_eq] at hdvd_t
      exact Nat.dvd_of_mul_dvd_mul_right hq1_pos hdvd_t
    obtain ⟨s, rfl⟩ := hdvd_div
    rw [← ht, pow_mul]
    exact ⟨(s : ℤ), by simp⟩
  have hcard_range : Nat.card ι.range = q - 1 := by
    have hbij : Function.Bijective ι.rangeRestrict :=
      ⟨fun a b h ↦ hι_inj (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card,
      Fintype.card_units]
  have hcard_zp : Nat.card (Subgroup.zpowers (α ^ ((Q - 1) / (q - 1)))) = q - 1 := by
    rw [Nat.card_zpowers, orderOf_pow, hα.orderOf_eq,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd_q), Nat.div_div_self hdvd_q hQ1_pos.ne']
  exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle (by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    change Nat.card (Subgroup.zpowers (α ^ ((Q - 1) / (q - 1)))) ≤ Nat.card ι.range
    rw [hcard_range, hcard_zp]) (Set.toFinite _))

/-- Every nonzero element of `Fq` lies in `C_0^{(N₁, Q)}` when `N ∣ Q - 1`. -/
theorem algebraMap_mem_cyclotomicClass_zero {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α) {a : Fq} (ha : a ≠ 0) :
    algebraMap Fq FQ a ∈ cyclotomicClass FQ (n1Param Fq FQ N) α 0 := by
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  set ua : Fqˣ := Units.mk0 a ha
  have hua : Units.map (algebraMap Fq FQ).toMonoidHom ua ∈
      Subgroup.zpowers (α ^ ((Fintype.card FQ - 1) / (Fintype.card Fq - 1))) := by
    rw [← units_map_algebraMap_range Fq FQ hα]
    exact ⟨ua, rfl⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hua
  obtain ⟨c, hc⟩ := hN1.2.1
  have hpow_z : α ^ (((Fintype.card FQ - 1) / (Fintype.card Fq - 1) : ℕ) * k : ℤ) =
      (α ^ n1Param Fq FQ N) ^ (c * k : ℤ) := by
    rw [← zpow_natCast, hc]
    push_cast
    rw [mul_assoc, zpow_mul, zpow_natCast]
  have hu_eq : Units.map (algebraMap Fq FQ).toMonoidHom ua =
      (α ^ n1Param Fq FQ N) ^ (c * k : ℤ) := by
    rw [← hk, ← zpow_natCast, ← zpow_mul, hpow_z]
  have hord_pos : 0 < (orderOf (α ^ n1Param Fq FQ N) : ℤ) := Int.natCast_pos.mpr (orderOf_pos _)
  let t : ℕ := ((c * k : ℤ) % (orderOf (α ^ n1Param Fq FQ N) : ℤ)).toNat
  have hu_nat : Units.map (algebraMap Fq FQ).toMonoidHom ua = (α ^ n1Param Fq FQ N) ^ t := by
    rw [hu_eq]
    conv_rhs => rw [← zpow_natCast]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hord_pos.ne'), zpow_mod_orderOf]
  rw [mem_cyclotomicClass_iff hα hN1.2.2.1]
  refine ⟨t, ?_⟩
  have hval := congrArg Units.val hu_nat
  simpa [ua, Units.val_pow_eq_pow_val, pow_mul] using hval

/-- Every power of `θ = α ^ N` lies in `C_0^{(N₁, Q)}` when `N ∣ Q - 1`. -/
theorem pow_mem_cyclotomicClass_zero {Fq FQ : Type*} [Fintype Fq] [Field FQ] [Fintype FQ]
    [DecidableEq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α)
    (r : ℕ) :
    ((α : FQ) ^ N) ^ r ∈ cyclotomicClass FQ (n1Param Fq FQ N) α 0 := by
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  rw [mem_cyclotomicClass_iff hα hN1.2.2.1]
  obtain ⟨d, hd⟩ := hN1.1
  have hexp : n1Param Fq FQ N * (d * r) = N * r := by rw [← mul_assoc, ← hd]
  exact ⟨d * r, by rw [zero_add, ← pow_mul, hexp]⟩

/-- Product closure of cyclotomic classes: `x ∈ C_i` and `y ∈ C_j` implies `x * y ∈ C_{i + j}`. -/
theorem cyclotomicClass_mul_mem {FQ : Type*} [Field FQ] [Fintype FQ] [DecidableEq FQ]
    {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α) (hk : k ∣ Fintype.card FQ - 1)
    {i j : ℕ} {x y : FQ} (hx : x ∈ cyclotomicClass FQ k α i) (hy : y ∈ cyclotomicClass FQ k α j) :
    x * y ∈ cyclotomicClass FQ k α (i + j) := by
  rw [mem_cyclotomicClass_iff hα hk] at hx hy ⊢
  rcases hx with ⟨t₁, rfl⟩
  rcases hy with ⟨t₂, rfl⟩
  exact ⟨t₁ + t₂, by rw [← pow_add]; congr 1; ring⟩

private lemma linearIndependent_pow_le_qOrderMod {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    {α : FQˣ} (hα : IsPrimitiveElem α)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) :
    LinearIndependent Fq (fun j : Fin b ↦ ((α : FQ) ^ N) ^ j.1) := by
  set θ : FQ := (α : FQ) ^ N
  have hint : IsIntegral Fq θ := Algebra.IsIntegral.isIntegral θ
  have hdeg : (minpoly Fq θ).natDegree =
      qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) := by
    rw [← IntermediateField.adjoin.finrank hint, finrank_adjoin_pow_eq_qOrderMod hα hN]
  rw [Fintype.linearIndependent_iff]
  intro u hu
  by_contra hne
  push Not at hne
  let P : Fq[X] := ∑ j : Fin b, C (u j) * X ^ j.1
  have hP_ne : P ≠ 0 := by
    intro h0
    obtain ⟨j₀, hj₀⟩ := hne
    have hc := congrArg (Polynomial.lcoeff Fq j₀.1) h0
    simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j₀] at hc
    · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hc
      exact hj₀ hc
    · intro j _ hj_ne
      have hne' : j₀.1 ≠ j.1 := Fin.val_inj.ne.mpr hj_ne.symm
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hne']
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  have hP_eval : Polynomial.aeval θ P = 0 := by
    simp only [P, map_sum, map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def]
    exact hu
  have hdvd : minpoly Fq θ ∣ P := minpoly.dvd Fq θ hP_eval
  have hdeg_le : (minpoly Fq θ).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hP_ne
  have hP_deg : P.natDegree < b := by
    obtain ⟨j₀, _⟩ := hne
    have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.2
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (by omega)).2 fun j _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (u j) j.1).trans_lt j.2
  omega

/-- For `b ≤ k₀`, `∑ r : Fin b, u_r θ^r = 0` holds if and only if `u = 0`. -/
theorem sum_algebraMap_mul_pow_eq_zero_iff {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    {α : FQˣ} (hα : IsPrimitiveElem α)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) (u : Fin b → Fq) :
    (∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1 = 0) ↔ u = 0 := by
  have hli := linearIndependent_pow_le_qOrderMod (Fq := Fq) hN hα hbk
  constructor
  · intro hsum
    ext r
    have hsum' : ∑ j : Fin b, u j • ((α : FQ) ^ N) ^ j.1 = 0 := by
      simpa only [Algebra.smul_def] using hsum
    exact Fintype.linearIndependent_iff.mp hli u hsum' r
  · rintro rfl
    simp

private lemma linearIndependent_pow_inv_le_qOrderMod {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    {α : FQˣ} (hα : IsPrimitiveElem α) (hb : 1 ≤ b)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) :
    LinearIndependent Fq
      (fun j : Fin b ↦ (((α : FQ) ^ N) ^ ((Fintype.card FQ - 1) / N - 1)) ^ j.1) := by
  set n := (Fintype.card FQ - 1) / N
  set θ : FQ := (α : FQ) ^ N
  have hn_pos : 0 < n := (pos_of_dvd_card_sub_one hN).2
  have hθn : θ ^ n = 1 := (hα.isPrimitiveRoot_pow hN).pow_eq_one
  have hθ_inv : θ ^ (n - 1) * θ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn_pos, hθn]
  rw [Fintype.linearIndependent_iff]
  intro u hu
  have hmul : θ ^ (b - 1) * (∑ j : Fin b, algebraMap Fq FQ (u j) * (θ ^ (n - 1)) ^ j.1) = 0 := by
    have h0 : ∑ j : Fin b, algebraMap Fq FQ (u j) * (θ ^ (n - 1)) ^ j.1 = 0 := by
      simpa only [Algebra.smul_def] using hu
    rw [h0, mul_zero]
  rw [Finset.mul_sum] at hmul
  have hrew : ∀ j : Fin b,
      θ ^ (b - 1) * (algebraMap Fq FQ (u j) * (θ ^ (n - 1)) ^ j.1) =
        algebraMap Fq FQ (u j) * θ ^ (b - 1 - j.1) := fun j ↦ by
    have hj_le : j.1 ≤ b - 1 := by omega
    have hpow : θ ^ (b - 1) * (θ ^ (n - 1)) ^ j.1 = θ ^ (b - 1 - j.1) := by
      calc θ ^ (b - 1) * (θ ^ (n - 1)) ^ j.1
          = θ ^ (b - 1 - j.1) * θ ^ j.1 * (θ ^ (n - 1)) ^ j.1 := by
            rw [← pow_add, Nat.sub_add_cancel hj_le]
        _ = θ ^ (b - 1 - j.1) * (θ ^ (n - 1) * θ) ^ j.1 := by
            rw [mul_assoc, mul_pow, mul_comm (θ ^ j.1)]
        _ = θ ^ (b - 1 - j.1) := by rw [hθ_inv, one_pow, mul_one]
    rw [← mul_assoc, mul_comm (θ ^ (b - 1)) (algebraMap Fq FQ (u j)), mul_assoc, hpow]
  simp_rw [hrew] at hmul
  let v : Fin b → Fq := fun r ↦ u ⟨b - 1 - r.1, by omega⟩
  have hv_sum : ∑ r : Fin b, algebraMap Fq FQ (v r) * θ ^ r.1 = 0 := by
    rw [← hmul]
    refine Finset.sum_bij (fun j _ ↦ ⟨b - 1 - j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by
        have hv := congrArg (Fin.val (n := b)) h
        dsimp only at hv
        omega))
      (fun r _ ↦ ⟨⟨b - 1 - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun j _ ↦ by
        dsimp only [v]
        congr 2
        omega)
  have hv0 : v = 0 := (sum_algebraMap_mul_pow_eq_zero_iff hN hα hbk v).mp hv_sum
  intro j
  have h := congrFun hv0 ⟨b - 1 - j.1, by omega⟩
  simpa only [v, Pi.zero_apply, show b - 1 - (b - 1 - j.1) = j.1 by omega] using h

end Helpers

/-! ### Lemma 6: Hamming Weight of `irrCyclicWord` -/

section LemmaThree

private lemma sum_units_pow_eq_nsmul_sum_fin {FQ M : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [AddCommMonoid M] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ}
    (hα : IsPrimitiveElem α) (f : FQ → M) :
    ∑ x : FQˣ, f ((x : FQ) ^ N) =
      N • ∑ t : Fin ((Fintype.card FQ - 1) / N), f (((α : FQ) ^ N) ^ t.1) := by
  classical
  set n := (Fintype.card FQ - 1) / N
  have hNn : N * n = Fintype.card FQ - 1 := Nat.mul_div_cancel' hN
  have hn_pos : 0 < n := (pos_of_dvd_card_sub_one hN).2
  have hαQ1 : (α : FQ) ^ (Fintype.card FQ - 1) = 1 := by
    rw [← hα.orderOf_eq, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  let g : Fin N × Fin n → FQˣ := fun p ↦ α ^ (p.1.1 * n + p.2.1)
  have hg_inj : Function.Injective g := by
    intro p₁ p₂ h
    have hmod : p₁.1.1 * n + p₁.2.1 ≡ p₂.1.1 * n + p₂.2.1 [MOD orderOf α] :=
      pow_eq_pow_iff_modEq.mp h
    rw [hα.orderOf_eq, ← hNn] at hmod
    have hlt₁ : p₁.1.1 * n + p₁.2.1 < N * n := by nlinarith [p₁.1.2, p₁.2.2]
    have hlt₂ : p₂.1.1 * n + p₂.2.1 < N * n := by nlinarith [p₂.1.2, p₂.2.2]
    have heq := hmod.eq_of_lt_of_lt hlt₁ hlt₂
    have hq : p₁.1.1 = p₂.1.1 := by
      have hdiv := congrArg (· / n) heq
      rw [mul_comm p₁.1.1 n, mul_comm p₂.1.1 n, Nat.mul_add_div hn_pos, Nat.mul_add_div hn_pos,
        Nat.div_eq_of_lt p₁.2.2, Nat.div_eq_of_lt p₂.2.2, add_zero, add_zero] at hdiv
      exact hdiv
    have hr : p₁.2.1 = p₂.2.1 := by
      have hrem := congrArg (· % n) heq
      rwa [mul_comm p₁.1.1 n, mul_comm p₂.1.1 n, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt p₁.2.2, Nat.mod_eq_of_lt p₂.2.2] at hrem
    exact Prod.ext (Fin.ext hq) (Fin.ext hr)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hNn,
        Fintype.card_units]⟩
  rw [← Fintype.sum_bijective g hg_bij (fun p ↦ f ((g p : FQ) ^ N)) (fun x ↦ f ((x : FQ) ^ N))
      (fun _ ↦ rfl)]
  have hterm : ∀ p : Fin N × Fin n,
      f ((g p : FQ) ^ N) = f (((α : FQ) ^ N) ^ p.2.1) := fun p ↦ by
    dsimp [g]
    rw [← pow_mul, show (p.1.1 * n + p.2.1) * N = (N * n) * p.1.1 + N * p.2.1 by ring,
      hNn, pow_add, pow_mul, hαQ1, one_pow, one_mul, pow_mul]
  simp_rw [hterm, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma sum_units_prod_pow_eq {Fq FQ M : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α) (f : FQ → M)
    [AddCommMonoid M] :
    ∑ a : Fqˣ, ∑ x : FQˣ, f (algebraMap Fq FQ (a : Fq) * (x : FQ) ^ N) =
      ((Fintype.card Fq - 1) * n1Param Fq FQ N) •
        ∑ y ∈ cyclotomicClass FQ (n1Param Fq FQ N) α 0, f y := by
  classical
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set N₁ := n1Param Fq FQ N
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  have hord_N1 : orderOf (α ^ N₁) = (Q - 1) / N₁ := by
    rw [orderOf_pow, hα.orderOf_eq, Nat.gcd_eq_right hN1.2.2.1]
  let H : Subgroup FQˣ := Subgroup.zpowers (α ^ N₁)
  let ι : Fqˣ →* FQˣ := Units.map (algebraMap Fq FQ).toMonoidHom
  let φ : Fqˣ × FQˣ →* H :=
    { toFun := fun p ↦ ⟨ι p.1 * p.2 ^ N, by
        have hmem1 : ι p.1 ∈ H := by
          have hmemC := algebraMap_mem_cyclotomicClass_zero hN hα p.1.ne_zero (N := N)
          rw [mem_cyclotomicClass_iff hα hN1.2.2.1] at hmemC
          rcases hmemC with ⟨t, ht⟩
          rw [zero_add] at ht
          have hu : ι p.1 = (α ^ N₁) ^ t := Units.ext (by
            simpa [ι, Units.val_pow_eq_pow_val, pow_mul] using ht)
          exact hu ▸ Subgroup.mem_zpowers_iff.mpr ⟨(t : ℤ), by simp⟩
        have hmem2 : p.2 ^ N ∈ H := by
          obtain ⟨e, _, he⟩ := hα.exists_pow_eq p.2
          obtain ⟨d, hd⟩ := hN1.1
          have hpow : p.2 ^ N = (α ^ N₁) ^ (d * e) := by
            rw [← he, ← pow_mul, ← pow_mul]
            conv_lhs => rw [hd]
            congr 1; ring
          exact hpow ▸ Subgroup.mem_zpowers_iff.mpr ⟨(d * e : ℤ), by norm_cast⟩
        exact H.mul_mem hmem1 hmem2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun p₁ p₂ ↦ Subtype.ext (by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_pow, Subgroup.coe_mul]
        ac_rfl) }
  have hφ_surj : Function.Surjective φ := by
    set d₁ := (Q - 1) / (q - 1)
    have hbez : (N₁ : ℤ) = (d₁ : ℕ) * Nat.gcdA d₁ N + (N : ℕ) * Nat.gcdB d₁ N := by
      simpa [N₁, n1Param_def, d₁] using Nat.gcd_eq_gcd_ab d₁ N
    have hua_mem : (α ^ d₁) ^ Nat.gcdA d₁ N ∈ ι.range := by
      rw [units_map_algebraMap_range Fq FQ hα]
      exact ⟨Nat.gcdA d₁ N, rfl⟩
    obtain ⟨a₀, ha₀⟩ := hua_mem
    let x₀ : FQˣ := α ^ Nat.gcdB d₁ N
    have hφ_gen : (φ (a₀, x₀) : FQˣ) = α ^ N₁ := by
      change ι a₀ * x₀ ^ N = α ^ N₁
      rw [ha₀]
      dsimp [x₀]
      conv_rhs => rw [← zpow_natCast, hbez, zpow_add]
      congr 1
      · rw [← zpow_natCast, ← zpow_mul]
      · rw [← zpow_natCast, ← zpow_mul, mul_comm (Nat.gcdB d₁ N) (N : ℤ)]
    rintro ⟨y, hy⟩
    rw [Subgroup.mem_zpowers_iff] at hy
    rcases hy with ⟨k, rfl⟩
    refine ⟨(a₀ ^ k, x₀ ^ k), Subtype.ext ?_⟩
    have hzk : (a₀ ^ k, x₀ ^ k) = (a₀, x₀) ^ k := Prod.ext rfl rfl
    rw [hzk, map_zpow, Subgroup.coe_zpow, hφ_gen]
  have hker_card : Nat.card φ.ker = (q - 1) * N₁ := by
    have hcard := Subgroup.card_ker_mul_card_range φ
    have hrange : φ.range = ⊤ := MonoidHom.range_eq_top.mpr hφ_surj
    have hcard_range : Nat.card φ.range = (Q - 1) / N₁ := by
      rw [hrange, Subgroup.card_top, Nat.card_zpowers, hord_N1]
    have hcard_dom : Nat.card (Fqˣ × FQˣ) = (q - 1) * (Q - 1) := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units,
        Fintype.card_units]
    rw [hcard_range, hcard_dom] at hcard
    have hd_pos : 0 < (Q - 1) / N₁ := (pos_of_dvd_card_sub_one hN1.2.2.1).2
    have hmul : Nat.card φ.ker * ((Q - 1) / N₁) = ((q - 1) * N₁) * ((Q - 1) / N₁) := by
      calc Nat.card φ.ker * ((Q - 1) / N₁) = (q - 1) * (Q - 1) := hcard
        _ = (q - 1) * (N₁ * ((Q - 1) / N₁)) := by rw [Nat.mul_div_cancel' hN1.2.2.1]
        _ = ((q - 1) * N₁) * ((Q - 1) / N₁) := by ring
    exact Nat.mul_right_cancel hd_pos hmul
  let g : Fqˣ × FQˣ → FQ := fun p ↦ ((φ p : H) : FQˣ)
  have hg_img : (Finset.univ : Finset (Fqˣ × FQˣ)).image g = cyclotomicClass FQ N₁ α 0 := by
    ext y
    rw [Finset.mem_image, mem_cyclotomicClass_iff hα hN1.2.2.1]
    constructor
    · rintro ⟨p, _, rfl⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (φ p).2
      refine ⟨(k % (orderOf (α ^ N₁) : ℤ)).toNat, ?_⟩
      have hord_pos : 0 < (orderOf (α ^ N₁) : ℤ) := Int.natCast_pos.mpr (orderOf_pos _)
      have hu : ((φ p : H) : FQˣ) = (α ^ N₁) ^ ((k % (orderOf (α ^ N₁) : ℤ)).toNat) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hord_pos.ne'),
          zpow_mod_orderOf, hk]
      simpa [g, Units.val_pow_eq_pow_val, pow_mul, zero_add] using congrArg Units.val hu
    · rintro ⟨t, rfl⟩
      obtain ⟨p, hp⟩ := hφ_surj ⟨(α ^ N₁) ^ t, ⟨(t : ℤ), by simp⟩⟩
      refine ⟨p, Finset.mem_univ p, ?_⟩
      have hu := congrArg (fun h : H ↦ ((h : FQˣ) : FQ)) hp
      simpa [g, Units.val_pow_eq_pow_val, pow_mul, zero_add] using hu
  have hfib : ∀ y ∈ cyclotomicClass FQ N₁ α 0,
      ∑ p ∈ (Finset.univ : Finset (Fqˣ × FQˣ)).filter (fun p ↦ g p = y), f (g p) =
        ((q - 1) * N₁) • f y := by
    intro y hy
    rw [← hg_img, Finset.mem_image] at hy
    rcases hy with ⟨p₀, _, rfl⟩
    have hcard_fib : ((Finset.univ : Finset (Fqˣ × FQˣ)).filter (fun p ↦ g p = g p₀)).card =
        (q - 1) * N₁ := by
      rw [← hker_card, ← Fintype.card_subtype, Fintype.card_eq_nat_card]
      refine Nat.card_congr
        { toFun := fun ⟨p, hp⟩ ↦ ⟨p * p₀⁻¹, by
            have hgp : φ p = φ p₀ := Subtype.ext (Units.ext hp)
            rw [MonoidHom.mem_ker, map_mul, map_inv, hgp, mul_inv_cancel]⟩
          invFun := fun ⟨k, hk⟩ ↦ ⟨k * p₀, congrArg (fun h : H ↦ ((h : FQˣ) : FQ))
            (by rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul])⟩
          left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (inv_mul_cancel_right p p₀)
          right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (mul_inv_cancel_right k p₀) }
    have hcongr : ∑ p ∈ (Finset.univ : Finset (Fqˣ × FQˣ)).filter (fun p ↦ g p = g p₀), f (g p) =
        ∑ _ ∈ (Finset.univ : Finset (Fqˣ × FQˣ)).filter (fun p ↦ g p = g p₀), f (g p₀) :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, hcard_fib]
  rw [← Fintype.sum_prod_type']
  have hreidx : ∑ p : Fqˣ × FQˣ, f (algebraMap Fq FQ (p.1 : Fq) * (p.2 : FQ) ^ N) =
      ∑ p : Fqˣ × FQˣ, f (g p) :=
    Finset.sum_congr rfl fun p _ ↦ rfl
  rw [hreidx, ← Finset.sum_fiberwise_of_maps_to (t := cyclotomicClass FQ N₁ α 0) (g := g)
    (fun p _ ↦ by rw [← hg_img]; exact Finset.mem_image_of_mem g (Finset.mem_univ p))]
  rw [Finset.sum_congr rfl hfib, ← Finset.smul_sum]

/-- **Lemma 6 (, `main.tex:400–406`)**: unconditional Hamming weight formula
for any codeword `c(β)` with `β ∈ C_i^{(N₁, Q)}` (`N ∣ Q - 1`). -/
theorem hammingNorm_irrCyclicWord (p : ℕ) [NeZero p] {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] [CharP FQ p]
    {N i : ℕ} (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α) {β : FQ}
    (hβ : β ∈ cyclotomicClass FQ (n1Param Fq FQ N) α i) :
    ((hammingNorm (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
      (((Fintype.card Fq - 1) * (Fintype.card FQ - 1) : ℕ) : ℂ) /
          ((Fintype.card Fq * N : ℕ) : ℂ) -
        ((Fintype.card Fq - 1 : ℕ) : ℂ) * (n1Param Fq FQ N : ℂ) *
          gaussianPeriod p FQ (n1Param Fq FQ N) α i / ((Fintype.card Fq * N : ℕ) : ℂ) := by
  classical
  have hp : Fact p.Prime := ⟨CharP.char_is_prime FQ p⟩
  have hcharFq : CharP Fq p :=
    (RingHom.charP_iff (algebraMap Fq FQ) (algebraMap Fq FQ).injective p).mpr inferInstance
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set n := (Q - 1) / N
  set N₁ := n1Param Fq FQ N
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  have hQ1 : N * n = Q - 1 := Nat.mul_div_cancel' hN
  have hq_pos : 0 < q := Fintype.card_pos
  have hN_pos : 0 < N := (pos_of_dvd_card_sub_one hN).1
  have hqN_ne : ((q * N : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos hq_pos hN_pos).ne'
  have hcnt : n - hammingNorm (irrCyclicWord Fq FQ N α β) =
      (Finset.univ.filter fun t : Fin n ↦ irrCyclicWord Fq FQ N α β t = 0).card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun t ↦ irrCyclicWord Fq FQ N α β t = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hnrm : hammingNorm (irrCyclicWord Fq FQ N α β) =
        (Finset.univ.filter fun t : Fin n ↦ ¬ irrCyclicWord Fq FQ N α β t = 0).card := rfl
    omega
  have hzero : (q : ℂ) * ((n - hammingNorm (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
      (n : ℂ) + ∑ a : Fqˣ, ∑ t : Fin n,
        FiniteField.traceAddChar p FQ
          (β * (algebraMap Fq FQ (a : Fq) * ((α : FQ) ^ N) ^ t.1)) := by
    rw [hcnt, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    have hterm : ∀ t : Fin n,
        (q : ℂ) * ((if irrCyclicWord Fq FQ N α β t = 0 then (1 : ℕ) else 0 : ℕ) : ℂ) =
          1 + ∑ a : Fqˣ, FiniteField.traceAddChar p FQ
            (β * (algebraMap Fq FQ (a : Fq) * ((α : FQ) ^ N) ^ t.1)) := by
      intro t
      have hsum_a : ∑ a : Fq, FiniteField.traceAddChar p Fq (a * irrCyclicWord Fq FQ N α β t) =
          if irrCyclicWord Fq FQ N α β t = 0 then (q : ℂ) else 0 := by
        simpa [mul_comm] using FiniteField.sum_traceAddChar_mul p (irrCyclicWord Fq FQ N α β t)
      have hsplit : ∑ a : Fq, FiniteField.traceAddChar p Fq (a * irrCyclicWord Fq FQ N α β t) =
          1 + ∑ a : Fqˣ, FiniteField.traceAddChar p FQ
            (β * (algebraMap Fq FQ (a : Fq) * ((α : FQ) ^ N) ^ t.1)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fq)), zero_mul,
          AddChar.map_zero_eq_one]
        congr 1
        refine Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
          (fun u _ ↦ ⟨(u : Fq), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩,
            Units.ext rfl⟩)
          (fun a ha ↦ by
            have htr := traceAddChar_algebraMap_mul p a (β * ((α : FQ) ^ N) ^ t.1)
            rw [irrCyclicWord_apply, mul_left_comm β]
            exact htr.symm)
      rw [← hsplit, hsum_a]
      split_ifs <;> simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_one]
    rw [Finset.sum_comm]
  have hmulN := congrArg ((N : ℂ) * ·) hzero
  have hsum_pow : (N : ℂ) * (∑ a : Fqˣ, ∑ t : Fin n,
      FiniteField.traceAddChar p FQ (β * (algebraMap Fq FQ (a : Fq) * ((α : FQ) ^ N) ^ t.1))) =
      (((q - 1) * N₁ : ℕ) : ℂ) *
        ∑ y ∈ cyclotomicClass FQ N₁ α 0, FiniteField.traceAddChar p FQ (β * y) := by
    rw [Finset.mul_sum]
    have hinner : ∑ a : Fqˣ, (N : ℂ) * ∑ t : Fin n,
        FiniteField.traceAddChar p FQ (β * (algebraMap Fq FQ (a : Fq) * ((α : FQ) ^ N) ^ t.1)) =
        ∑ a : Fqˣ, ∑ x : FQˣ,
          FiniteField.traceAddChar p FQ (β * (algebraMap Fq FQ (a : Fq) * (x : FQ) ^ N)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hs := sum_units_pow_eq_nsmul_sum_fin hN hα
        (fun z ↦ FiniteField.traceAddChar p FQ (β * (algebraMap Fq FQ (a : Fq) * z)))
      rw [hs, nsmul_eq_mul]
    rw [hinner, sum_units_prod_pow_eq hN hα (fun y ↦ FiniteField.traceAddChar p FQ (β * y)),
      nsmul_eq_mul]
  have hgp : ∑ y ∈ cyclotomicClass FQ N₁ α 0, FiniteField.traceAddChar p FQ (β * y) =
      gaussianPeriod p FQ N₁ α i := by
    rw [mem_cyclotomicClass_iff hα hN1.2.2.1] at hβ
    rcases hβ with ⟨t₀, rfl⟩
    rw [gaussianPeriod_def]
    refine Finset.sum_bij (fun y _ ↦ (α : FQ) ^ (i + N₁ * t₀) * y) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro y hy
      rw [mem_cyclotomicClass_iff hα hN1.2.2.1] at hy ⊢
      rcases hy with ⟨t₁, rfl⟩
      exact ⟨t₀ + t₁, by rw [zero_add, ← pow_add]; congr 1; ring⟩
    · intro _ _ _ _ h
      exact mul_left_cancel₀ (pow_ne_zero _ α.ne_zero) h
    · intro z hz
      rw [mem_cyclotomicClass_iff hα hN1.2.2.1] at hz
      rcases hz with ⟨t₁, rfl⟩
      set d := (Q - 1) / N₁
      have hd_pos : 0 < d := (pos_of_dvd_card_sub_one hN1.2.2.1).2
      have hQ1_N1 : N₁ * d = Q - 1 := Nat.mul_div_cancel' hN1.2.2.1
      have hpow_α : (α : FQ) ^ (Q - 1) = 1 := by
        rw [← hα.orderOf_eq, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
      let m := t₀ % d
      refine ⟨(α : FQ) ^ (N₁ * (t₁ + d - m)),
        (mem_cyclotomicClass_iff hα hN1.2.2.1).mpr ⟨t₁ + d - m, by rw [zero_add]⟩, ?_⟩
      rw [← pow_add]
      have hexp : i + N₁ * t₀ + N₁ * (t₁ + d - m) = i + N₁ * t₁ + (Q - 1) * (t₀ / d + 1) := by
        have hdm : t₀ = d * (t₀ / d) + m := (Nat.div_add_mod t₀ d).symm
        have hm_lt : m < d := Nat.mod_lt t₀ hd_pos
        have hsub : t₀ + (t₁ + d - m) = t₁ + (d * (t₀ / d) + d) := by omega
        calc i + N₁ * t₀ + N₁ * (t₁ + d - m)
            = i + N₁ * (t₀ + (t₁ + d - m)) := by ring
          _ = i + N₁ * (t₁ + (d * (t₀ / d) + d)) := by rw [hsub]
          _ = i + N₁ * t₁ + (N₁ * d) * (t₀ / d + 1) := by ring
          _ = i + N₁ * t₁ + (Q - 1) * (t₀ / d + 1) := by rw [hQ1_N1]
      rw [hexp, pow_add, pow_mul, hpow_α, one_pow, mul_one]
  rw [mul_add, hsum_pow, hgp] at hmulN
  have hwt_le : hammingNorm (irrCyclicWord Fq FQ N α β) ≤ n := by
    simpa [Fintype.card_fin] using
      hammingNorm_le_card_fintype (x := irrCyclicWord Fq FQ N α β)
  have hsub_c : ((n - hammingNorm (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
      (n : ℂ) - (hammingNorm (irrCyclicWord Fq FQ N α β) : ℂ) :=
    Nat.cast_sub hwt_le
  have hQ1_c : (N : ℂ) * (n : ℂ) = ((Q - 1 : ℕ) : ℂ) := by exact_mod_cast hQ1
  have hprod_c : (((q - 1) * (Q - 1) : ℕ) : ℂ) = ((q - 1 : ℕ) : ℂ) * ((Q - 1 : ℕ) : ℂ) := by
    push_cast; ring
  have hq_c : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by exact_mod_cast Nat.cast_sub hq_pos
  have hqN_c : ((q * N : ℕ) : ℂ) = (q : ℂ) * (N : ℂ) := by push_cast; ring
  rw [hsub_c] at hmulN
  have hcleared : ((q * N : ℕ) : ℂ) * ((hammingNorm (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
      (((q - 1) * (Q - 1) : ℕ) : ℂ) -
        ((q - 1 : ℕ) : ℂ) * (N₁ : ℂ) * gaussianPeriod p FQ N₁ α i := by
    have hqN1_c : (((q - 1) * N₁ : ℕ) : ℂ) = ((q - 1 : ℕ) : ℂ) * (N₁ : ℂ) := by
      push_cast; rfl
    rw [hqN1_c] at hmulN
    rw [hqN_c, hprod_c]
    have hmulN' : (q : ℂ) * ((N : ℂ) * (n : ℂ)) -
        (q : ℂ) * (N : ℂ) * (hammingNorm (irrCyclicWord Fq FQ N α β) : ℂ) =
        (N : ℂ) * (n : ℂ) +
          ((q - 1 : ℕ) : ℂ) * (N₁ : ℂ) * gaussianPeriod p FQ N₁ α i := by
      linear_combination hmulN
    rw [hQ1_c] at hmulN'
    have hq_diff : (q : ℂ) * ((Q - 1 : ℕ) : ℂ) - ((Q - 1 : ℕ) : ℂ) =
        ((q - 1 : ℕ) : ℂ) * ((Q - 1 : ℕ) : ℂ) := by
      rw [hq_c]; ring
    linear_combination -hmulN' + hq_diff
  have hdiv : (((q - 1) * (Q - 1) : ℕ) : ℂ) / ((q * N : ℕ) : ℂ) -
      ((q - 1 : ℕ) : ℂ) * (N₁ : ℂ) * gaussianPeriod p FQ N₁ α i / ((q * N : ℕ) : ℂ) =
      ((((q - 1) * (Q - 1) : ℕ) : ℂ) -
        ((q - 1 : ℕ) : ℂ) * (N₁ : ℂ) * gaussianPeriod p FQ N₁ α i) / ((q * N : ℕ) : ℂ) :=
    div_sub_div_same _ _ _
  change ((hammingNorm (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
    (((q - 1) * (Q - 1) : ℕ) : ℂ) / ((q * N : ℕ) : ℂ) -
      ((q - 1 : ℕ) : ℂ) * (N₁ : ℂ) * gaussianPeriod p FQ N₁ α i / ((q * N : ℕ) : ℂ)
  rw [hdiv, eq_div_iff hqN_ne, mul_comm _ ((q * N : ℕ) : ℂ)]
  exact hcleared

/-- Real-valued form of `hammingNorm_irrCyclicWord` (Lemma 6). -/
theorem hammingNorm_irrCyclicWord_re (p : ℕ) [NeZero p] {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] [CharP FQ p]
    {N i : ℕ} (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α) {β : FQ}
    (hβ : β ∈ cyclotomicClass FQ (n1Param Fq FQ N) α i) :
    ((hammingNorm (irrCyclicWord Fq FQ N α β) : ℕ) : ℝ) =
      (((Fintype.card Fq - 1) * (Fintype.card FQ - 1) : ℕ) : ℝ) /
          ((Fintype.card Fq * N : ℕ) : ℝ) -
        ((Fintype.card Fq - 1 : ℕ) : ℝ) * (n1Param Fq FQ N : ℝ) *
          (gaussianPeriod p FQ (n1Param Fq FQ N) α i).re / ((Fintype.card Fq * N : ℕ) : ℝ) := by
  have hC := congrArg Complex.re (hammingNorm_irrCyclicWord p hN hα hβ)
  simp only [Complex.natCast_re, Complex.sub_re] at hC
  have hre1 : ((((Fintype.card Fq - 1) * (Fintype.card FQ - 1) : ℕ) : ℂ) /
      ((Fintype.card Fq * N : ℕ) : ℂ)).re =
      (((Fintype.card Fq - 1) * (Fintype.card FQ - 1) : ℕ) : ℝ) /
        ((Fintype.card Fq * N : ℕ) : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
      Complex.ofReal_re]
  have hre2 : (((Fintype.card Fq - 1 : ℕ) : ℂ) * (n1Param Fq FQ N : ℂ) *
      gaussianPeriod p FQ (n1Param Fq FQ N) α i / ((Fintype.card Fq * N : ℕ) : ℂ)).re =
      ((Fintype.card Fq - 1 : ℕ) : ℝ) * (n1Param Fq FQ N : ℝ) *
        (gaussianPeriod p FQ (n1Param Fq FQ N) α i).re / ((Fintype.card Fq * N : ℕ) : ℝ) := by
    rw [← Complex.ofReal_natCast (Fintype.card Fq - 1),
      ← Complex.ofReal_natCast (n1Param Fq FQ N), ← Complex.ofReal_mul,
      ← Complex.ofReal_natCast (Fintype.card Fq * N),
      Complex.div_ofReal_re, Complex.re_ofReal_mul]
  rw [hre1, hre2] at hC
  exact hC

/-- Direct `N₁ = 1` specialization of Lemma 6: `(q * N) ∣ (q - 1) * Q` and every nonzero codeword
`c(β)` (`β ≠ 0`) has Hamming weight `(q - 1) * Q / (q * N)`. -/
theorem hammingNorm_irrCyclicWord_eq_of_n1Param_eq_one {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 1) {α : FQˣ}
    (hα : IsPrimitiveElem α) {β : FQ} (hβ : β ≠ 0) :
    Fintype.card Fq * N ∣ (Fintype.card Fq - 1) * Fintype.card FQ ∧
      hammingNorm (irrCyclicWord Fq FQ N α β) =
        (Fintype.card Fq - 1) * Fintype.card FQ / (Fintype.card Fq * N) := by
  classical
  obtain ⟨p, _⟩ := CharP.exists FQ
  have _ : NeZero p := ⟨(CharP.char_is_prime FQ p).ne_zero⟩
  have hN1_dvd : n1Param Fq FQ N ∣ Fintype.card FQ - 1 := by rw [hN1]; exact one_dvd _
  have hβ_mem : β ∈ cyclotomicClass FQ (n1Param Fq FQ N) α 0 := by
    have hbi := biUnion_cyclotomicClass_eq_erase_zero hα hN1_dvd
    rw [hN1, Finset.range_one, Finset.singleton_biUnion] at hbi
    have hmem : β ∈ cyclotomicClass FQ 1 α 0 := by
      rw [hbi]
      exact Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ _⟩
    rwa [hN1]
  have hC := hammingNorm_irrCyclicWord p hN hα hβ_mem
  have hgp : gaussianPeriod p FQ (n1Param Fq FQ N) α 0 = -1 := by
    have hsum := sum_gaussianPeriod p hα hN1_dvd
    rw [hN1, Finset.range_one, Finset.sum_singleton] at hsum
    simpa [hN1] using hsum
  rw [hgp, hN1, Nat.cast_one, mul_one, mul_neg_one] at hC
  have hqN_pos : 0 < Fintype.card Fq * N :=
    Nat.mul_pos Fintype.card_pos (pos_of_dvd_card_sub_one hN).1
  have hqN_ne : ((Fintype.card Fq * N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqN_pos.ne'
  have hmul := congrArg (((Fintype.card Fq * N : ℕ) : ℂ) * ·) hC
  rw [mul_sub, mul_div_cancel₀ _ hqN_ne, mul_div_cancel₀ _ hqN_ne] at hmul
  have hQ_c : ((Fintype.card FQ - 1 : ℕ) : ℂ) + 1 = (Fintype.card FQ : ℂ) := by
    exact_mod_cast Nat.sub_add_cancel (Fintype.card_pos (α := FQ))
  have hnat : Fintype.card Fq * N * hammingNorm (irrCyclicWord Fq FQ N α β) =
      (Fintype.card Fq - 1) * Fintype.card FQ := by
    have hC' : ((Fintype.card Fq * N * hammingNorm (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
        (((Fintype.card Fq - 1) * Fintype.card FQ : ℕ) : ℂ) := by
      push_cast at hmul ⊢
      linear_combination hmul + ((Fintype.card Fq - 1 : ℕ) : ℂ) * hQ_c
    exact Nat.cast_injective hC'
  refine ⟨⟨hammingNorm (irrCyclicWord Fq FQ N α β), hnat.symm⟩, ?_⟩
  rw [← hnat, Nat.mul_div_cancel_left _ hqN_pos]

end LemmaThree

/-! ### Cyclic-Shift Invariance and Linear Independence of `{τ^j c(β)}` -/

section ShiftAndLinearIndependence

private lemma hammingNorm_comp_equiv {ι κ M : Type*} [Fintype ι] [Fintype κ] [Zero M]
    [DecidableEq M] (e : ι ≃ κ) (f : κ → M) :
    hammingNorm (f ∘ e) = hammingNorm f := by
  simp only [hammingNorm, Function.comp_apply]
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i hi; simpa using hi
  · intro k hk; exact ⟨e.symm k, by simpa using hk, e.apply_symm_apply k⟩

private lemma bSymbolWeight_comp_comm {b n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (σ : Equiv.Perm (Fin n)) (hcomm : Commute σ (TauCeti.cyclicShiftPerm n)) (y : Fin n → α) :
    TauCeti.bSymbolWeight b (y ∘ σ) = TauCeti.bSymbolWeight b y := by
  have hpow : ∀ j : ℕ, ((TauCeti.cyclicShiftPerm n) ^ j) ∘ σ =
      σ ∘ ((TauCeti.cyclicShiftPerm n) ^ j) := fun j ↦ by
    funext i
    simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun (hcomm.symm.pow_left j).eq i
  have hread : TauCeti.bSymbolRead b n (y ∘ σ) = (TauCeti.bSymbolRead b n y) ∘ σ := by
    ext i j
    simp only [TauCeti.bSymbolRead_apply, Function.comp_apply]
    rw [← Function.comp_apply (f := ⇑((TauCeti.cyclicShiftPerm n) ^ j.1)) (g := σ), hpow j.1]
    rfl
  rw [TauCeti.bSymbolWeight_def, hread, hammingNorm_comp_equiv, ← TauCeti.bSymbolWeight_def]

/-- Cyclic permutations preserve `TauCeti.bSymbolWeight`. -/
theorem bSymbolWeight_comp_pow_cyclicShiftPerm {b n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (k : ℕ) (y : Fin n → α) :
    TauCeti.bSymbolWeight b (y ∘ ⇑((TauCeti.cyclicShiftPerm n) ^ k)) =
      TauCeti.bSymbolWeight b y :=
  bSymbolWeight_comp_comm _ ((Commute.refl _).pow_left k) y

private lemma cyclicShiftEquiv_symm_pow_eq_comp {R : Type*} [Semiring R] {n : ℕ} (k : ℕ)
    (y : Fin n → R) :
    (((TauCeti.cyclicShiftEquiv R n).symm ^ k) y) =
      y ∘ ⇑((TauCeti.cyclicShiftPerm n) ^ k) := by
  ext i
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, TauCeti.cyclicShiftEquiv_symm_apply, ih,
      Function.comp_apply, Function.comp_apply, ← Equiv.Perm.mul_apply, ← pow_succ]

/-- Iterated inverse cyclic shift `(cyclicShiftEquiv R n).symm ^ k` preserves `bSymbolWeight`. -/
theorem bSymbolWeight_pow_cyclicShiftEquiv_symm {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (b k : ℕ) (y : Fin n → R) :
    TauCeti.bSymbolWeight b (((TauCeti.cyclicShiftEquiv R n).symm ^ k) y) =
      TauCeti.bSymbolWeight b y := by
  rw [cyclicShiftEquiv_symm_pow_eq_comp]
  exact bSymbolWeight_comp_pow_cyclicShiftPerm k y

private lemma cyclicShift_pow_eq_comp {R : Type*} [Semiring R] {n : ℕ} (k : ℕ) (y : Fin n → R) :
    (TauCeti.cyclicShift R n ^ k) y = y ∘ ⇑((TauCeti.cyclicShiftPerm n).symm ^ k) := by
  ext i
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, TauCeti.cyclicShift_apply, ih, Function.comp_apply,
      Function.comp_apply, ← Equiv.Perm.mul_apply, ← pow_succ]

/-- Iterated forward cyclic shift `cyclicShift R n ^ k` preserves `bSymbolWeight`. -/
theorem bSymbolWeight_pow_cyclicShift {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (b k : ℕ) (y : Fin n → R) :
    TauCeti.bSymbolWeight b ((TauCeti.cyclicShift R n ^ k) y) = TauCeti.bSymbolWeight b y := by
  rw [cyclicShift_pow_eq_comp]
  have hcomm : Commute ((TauCeti.cyclicShiftPerm n).symm ^ k) (TauCeti.cyclicShiftPerm n) := by
    rw [← Equiv.Perm.inv_def]
    exact (Commute.refl _).inv_left.pow_left k
  exact bSymbolWeight_comp_comm _ hcomm y

private lemma pow_cyclicShift_irrCyclicWord {Fq FQ : Type*} [Field Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] {N : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hN : N ∣ Fintype.card FQ - 1) (k : ℕ) (β : FQ) :
    (TauCeti.cyclicShift Fq ((Fintype.card FQ - 1) / N) ^ k) (irrCyclicWord Fq FQ N α β) =
      irrCyclicWord Fq FQ N α
        (β * (((α : FQ) ^ N) ^ ((Fintype.card FQ - 1) / N - 1)) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, cyclicShift_irrCyclicWord hα hN, mul_assoc, ← pow_succ]

/-- For `1 ≤ b ≤ k₀` and any nonzero codeword `c(β) ≠ 0`, the `b` cyclic shifts
`{c(β), τ c(β), ..., τ^{b-1} c(β)}` are `Fq`-linearly independent. -/
theorem linearIndependent_irrCyclicWord_shifts {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    {α : FQˣ} (hα : IsPrimitiveElem α) (hb : 1 ≤ b)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) {β : FQ}
    (hc : irrCyclicWord Fq FQ N α β ≠ 0) :
    LinearIndependent Fq (fun j : Fin b ↦
      (TauCeti.cyclicShift Fq ((Fintype.card FQ - 1) / N) ^ j.1)
        (irrCyclicWord Fq FQ N α β)) := by
  set n := (Fintype.card FQ - 1) / N
  set θ : FQ := (α : FQ) ^ N
  set k0 := qOrderMod (Fintype.card Fq) n
  have hn_pos : 0 < n := (pos_of_dvd_card_sub_one hN).2
  have hθn : θ ^ n = 1 := (hα.isPrimitiveRoot_pow hN).pow_eq_one
  rw [Fintype.linearIndependent_iff]
  intro u hu
  let y : FQ := ∑ j : Fin b, algebraMap Fq FQ (u j) * (θ ^ (n - 1)) ^ j.1
  have hy_word : irrCyclicWord Fq FQ N α (β * y) = 0 := by
    rw [← hu]
    simp_rw [pow_cyclicShift_irrCyclicWord hα hN, ← LinearMap.map_smul]
    rw [← map_sum]
    congr 1
    simp only [y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def]
    ring
  let K := IntermediateField.adjoin Fq ({θ} : Set FQ)
  have hθK : θ ∈ K := IntermediateField.subset_adjoin Fq _ rfl
  let θK : K := ⟨θ, hθK⟩
  have hyK_mem : y ∈ K :=
    K.sum_mem fun j _ ↦ K.mul_mem (K.algebraMap_mem _) (pow_mem (pow_mem hθK (n - 1)) j.1)
  let yK : K := ⟨y, hyK_mem⟩
  let _ : Finite K := Subtype.finite
  have _ : FiniteDimensional Fq K := Module.Finite.of_finite
  have _ : FiniteDimensional K FQ := Module.Finite.of_finite
  have _ : Algebra.IsSeparable Fq K := inferInstance
  have htr_zero : ∀ r : ℕ, Algebra.trace Fq K ((yK * Algebra.trace K FQ β) * θK ^ r) = 0 := by
    intro r
    have hmod : θ ^ r = θ ^ (r % n) := by
      conv_lhs => rw [← Nat.div_add_mod r n]
      rw [pow_add, pow_mul, hθn, one_pow, one_mul]
    have h0 : Algebra.trace Fq FQ (β * y * θ ^ r) = 0 := by
      rw [hmod, mul_assoc β y]
      have hcoord := congrFun hy_word ⟨r % n, Nat.mod_lt r hn_pos⟩
      simpa [irrCyclicWord_apply, mul_assoc] using hcoord
    have heq : β * y * θ ^ r = (yK * θK ^ r) • β := by
      rw [Algebra.smul_def]
      change β * y * θ ^ r = (y * θ ^ r) * β
      ring
    rw [heq, ← Algebra.trace_trace (R := Fq) (S := K) (T := FQ), LinearMap.map_smul,
      smul_eq_mul] at h0
    rwa [mul_right_comm yK (Algebra.trace K FQ β) (θK ^ r)]
  have htr_β : Algebra.trace K FQ β ≠ 0 := by
    intro h0
    apply hc
    ext t
    rw [irrCyclicWord_apply, Pi.zero_apply]
    have heq : β * θ ^ t.1 = (θK ^ t.1) • β := by
      rw [Algebra.smul_def]
      change β * θ ^ t.1 = θ ^ t.1 * β
      ring
    rw [heq, ← Algebra.trace_trace (R := Fq) (S := K) (T := FQ), LinearMap.map_smul,
      smul_eq_mul, h0, mul_zero, map_zero]
  have hli_K : LinearIndependent Fq (fun j : Fin k0 ↦ θK ^ j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0
    have hc_FQ : ∑ j : Fin k0, c j • θ ^ j.1 = 0 := by
      have hmap := congrArg (algebraMap K FQ) hc0
      have hθ_map : algebraMap K FQ θK = θ := rfl
      simpa only [Algebra.smul_def, IsScalarTower.algebraMap_apply Fq K FQ, hθ_map,
        map_sum, map_mul, map_pow, map_zero] using hmap
    exact Fintype.linearIndependent_iff.mp (linearIndependent_pow_le_qOrderMod hN hα le_rfl)
      c hc_FQ
  have hspan_K : Submodule.span Fq (Set.range fun j : Fin k0 ↦ θK ^ j.1) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli_K, Fintype.card_fin]
    exact (finrank_adjoin_pow_eq_qOrderMod hα hN).symm
  have htr_all : ∀ x : K, Algebra.trace Fq K ((yK * Algebra.trace K FQ β) * x) = 0 := by
    intro x
    have hx : x ∈ Submodule.span Fq (Set.range fun j : Fin k0 ↦ θK ^ j.1) := by
      rw [hspan_K]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      exact htr_zero j.1
    · simp
    · intro a b _ _ ha hb
      rw [mul_add, map_add, ha, hb, add_zero]
    · intro a b _ hb
      rw [mul_smul_comm, map_smul, hb, smul_zero]
  have hyK0 : yK = 0 := by
    by_contra hy_ne
    have hγ : yK * Algebra.trace K FQ β ≠ 0 := mul_ne_zero hy_ne htr_β
    apply Algebra.trace_ne_zero Fq K
    ext z
    have hz := htr_all ((yK * Algebra.trace K FQ β)⁻¹ * z)
    rwa [← mul_assoc, mul_inv_cancel₀ hγ, one_mul] at hz
  have hy0 : ∑ j : Fin b, u j • (θ ^ (n - 1)) ^ j.1 = 0 := by
    have hval : y = 0 := congrArg Subtype.val hyK0
    simpa only [y, Algebra.smul_def] using hval
  exact Fintype.linearIndependent_iff.mp (linearIndependent_pow_inv_le_qOrderMod hN hα hb hbk)
    u hy0

/-- When `k₀ = m`, `{c(β), τ c(β), ..., τ^{b-1} c(β)}` is `Fq`-linearly independent for every
`β ≠ 0` and `1 ≤ b ≤ k₀`. -/
theorem linearIndependent_irrCyclicWord_shifts_of_qOrderMod_eq_finrank {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ)
    (hb : 1 ≤ b) (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N))
    {β : FQ} (hβ : β ≠ 0) :
    LinearIndependent Fq (fun j : Fin b ↦
      (TauCeti.cyclicShift Fq ((Fintype.card FQ - 1) / N) ^ j.1)
        (irrCyclicWord Fq FQ N α β)) := by
  have hc0 : irrCyclicWord Fq FQ N α β ≠ 0 := fun h0 ↦ by
    apply hβ
    apply irrCyclicWord_injective_of_qOrderMod_eq_finrank hα hN hk0
    rwa [map_zero]
  exact linearIndependent_irrCyclicWord_shifts hN hα hb hbk hc0

end ShiftAndLinearIndependence

/-! ### `uClassIndex`, Theorem 8, and Repaired Corollary 12 (`L528–542`) -/

section TheoremFourAndCorollary

/-- Canonical cyclotomic class index `k_{(u_1, ..., u_b)} < N₁` such that
`∑ r : Fin b, u_r θ^r ∈ C_k^{(N₁, Q)}` (returning `0` when no such `k < N₁` exists). -/
noncomputable def uClassIndex (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [Algebra Fq FQ] (N : ℕ) (α : FQˣ) (b : ℕ) (u : Fin b → Fq) : ℕ :=
  if h : ∃ k < n1Param Fq FQ N,
      (∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1) ∈
        cyclotomicClass FQ (n1Param Fq FQ N) α k
  then Nat.find h else 0

/-- Definitional expansion of `uClassIndex`. -/
theorem uClassIndex_def (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [Algebra Fq FQ] (N : ℕ) (α : FQˣ) (b : ℕ) (u : Fin b → Fq) :
    uClassIndex Fq FQ N α b u =
      if h : ∃ k < n1Param Fq FQ N,
          (∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1) ∈
            cyclotomicClass FQ (n1Param Fq FQ N) α k
      then Nat.find h else 0 := by rfl

/-- `uClassIndex Fq FQ N α b u < n1Param Fq FQ N` whenever `N ∣ Fintype.card FQ - 1`. -/
theorem uClassIndex_lt {Fq FQ : Type*} [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ} (hN : N ∣ Fintype.card FQ - 1) (α : FQˣ)
    (u : Fin b → Fq) :
    uClassIndex Fq FQ N α b u < n1Param Fq FQ N := by
  rw [uClassIndex_def]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact (n1Param_dvd_and_pos Fq FQ hN).2.2.2

/-- When `1 ≤ b ≤ k₀` (or `b = 0`) and `u ≠ 0`, `∑ r, u_r θ^r` belongs to cyclotomic class
`uClassIndex Fq FQ N α b u`. -/
theorem sum_algebraMap_mul_pow_mem_cyclotomicClass_uClassIndex {Fq FQ : Type*} [Field Fq]
    [Fintype Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) {u : Fin b → Fq}
    (hu : u ≠ 0) :
    (∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1) ∈
      cyclotomicClass FQ (n1Param Fq FQ N) α (uClassIndex Fq FQ N α b u) := by
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  set s : FQ := ∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1
  have hs0 : s ≠ 0 := by
    intro h0
    exact hu ((sum_algebraMap_mul_pow_eq_zero_iff hN hα hbk u).mp h0)
  have hs_mem : s ∈ (Finset.range (n1Param Fq FQ N)).biUnion
      (cyclotomicClass FQ (n1Param Fq FQ N) α) := by
    rw [biUnion_cyclotomicClass_eq_erase_zero hα hN1.2.2.1]
    exact Finset.mem_erase.mpr ⟨hs0, Finset.mem_univ _⟩
  obtain ⟨k, hk_lt, hsk⟩ := Finset.mem_biUnion.mp hs_mem
  have hex : ∃ k < n1Param Fq FQ N, s ∈ cyclotomicClass FQ (n1Param Fq FQ N) α k :=
    ⟨k, Finset.mem_range.mp hk_lt, hsk⟩
  rw [uClassIndex_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Nat.find_spec hex).2

/-- Characterization of `uClassIndex Fq FQ N α b u = k` in terms of `uSet`. -/
theorem uClassIndex_eq_iff {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b k : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    {α : FQˣ} (hα : IsPrimitiveElem α)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) {u : Fin b → Fq}
    (hu : u ≠ 0) (hk : k < n1Param Fq FQ N) :
    uClassIndex Fq FQ N α b u = k ↔ u ∈ uSet Fq FQ N α b k (n1Param Fq FQ N) := by
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  rw [mem_uSet_iff]
  constructor
  · rintro rfl
    exact ⟨hu, sum_algebraMap_mul_pow_mem_cyclotomicClass_uClassIndex hN hα hbk hu⟩
  · rintro ⟨_, hmem⟩
    by_contra hne
    have hdisj := disjoint_cyclotomicClass hα hN1.2.2.1 (uClassIndex_lt hN α u) hk hne
    exact Finset.disjoint_left.mp hdisj
      (sum_algebraMap_mul_pow_mem_cyclotomicClass_uClassIndex hN hα hbk hu) hmem

/-- **Theorem 8 (, `main.tex:417–427`)**: for all `1 ≤ b ≤ k₀` (strengthening the
paper's `1 ≤ b ≤ k₀ - 1`) and `β ∈ C_i^{(N₁, Q)}`, gives `w_b(c(β))` in terms of `uClassIndex`
and Gaussian periods `η_{i + k_v}^{(N₁, Q)}`. -/
theorem bSymbolWeight_irrCyclicWord (p : ℕ) [NeZero p] {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] [CharP FQ p]
    {N b i : ℕ} (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α) (hb : 1 ≤ b)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) {β : FQ}
    (hβ : β ∈ cyclotomicClass FQ (n1Param Fq FQ N) α i) :
    ((TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
      (((Fintype.card Fq ^ b - 1) * (Fintype.card FQ - 1) : ℕ) : ℂ) /
          ((Fintype.card Fq ^ b * N : ℕ) : ℂ) -
        (n1Param Fq FQ N : ℂ) / ((Fintype.card Fq ^ b * N : ℕ) : ℂ) *
          ∑ v ∈ Finset.univ.erase (0 : Fin b → Fq),
            gaussianPeriod p FQ (n1Param Fq FQ N) α (i + uClassIndex Fq FQ N α b v) := by
  classical
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set n := (Q - 1) / N
  set N₁ := n1Param Fq FQ N
  set θ : FQ := (α : FQ) ^ N
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  have hn_pos : 0 < n := (pos_of_dvd_card_sub_one hN).2
  have hN_pos : 0 < N := (pos_of_dvd_card_sub_one hN).1
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hθn : θ ^ n = 1 := (hα.isPrimitiveRoot_pow hN).pow_eq_one
  have hθ_inv : θ ^ (n - 1) * θ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn_pos, hθn]
  let rev : (Fin b → Fq) → (Fin b → Fq) := fun u r ↦ u ⟨b - 1 - r.1, by omega⟩
  have hrev_inv : ∀ u : Fin b → Fq, rev (rev u) = u := fun u ↦ by
    ext r
    dsimp [rev]
    congr 1
    ext
    dsimp
    omega
  have hcomb := card_mul_bSymbolWeight_eq_sum_hammingNorm_comb hb (irrCyclicWord Fq FQ N α β)
  have hsplit : ∑ u : Fin b → Fq,
      hammingNorm (∑ j : Fin b, u j • (TauCeti.cyclicShift Fq n ^ j.1)
        (irrCyclicWord Fq FQ N α β)) =
      ∑ u ∈ Finset.univ.erase (0 : Fin b → Fq),
        hammingNorm (∑ j : Fin b, u j • (TauCeti.cyclicShift Fq n ^ j.1)
          (irrCyclicWord Fq FQ N α β)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin b → Fq))]
    simp
  have hrev_sum :
      (∑ u ∈ Finset.univ.erase (0 : Fin b → Fq),
        hammingNorm (∑ j : Fin b, u j • (TauCeti.cyclicShift Fq n ^ j.1)
          (irrCyclicWord Fq FQ N α β))) =
      ∑ v ∈ Finset.univ.erase (0 : Fin b → Fq),
        hammingNorm (irrCyclicWord Fq FQ N α
          (β * (θ ^ ((n - 1) * (b - 1)) *
            ∑ r : Fin b, algebraMap Fq FQ (v r) * θ ^ r.1))) := by
    refine Finset.sum_bij (fun u _ ↦ rev u)
      (fun u hu ↦ Finset.mem_erase.mpr ⟨fun h0 ↦ (Finset.mem_erase.mp hu).1 (by
        rw [← hrev_inv u, h0]; ext r; rfl), Finset.mem_univ _⟩)
      (fun u₁ _ u₂ _ h ↦ by rw [← hrev_inv u₁, ← hrev_inv u₂, h])
      (fun v hv ↦ ⟨rev v, Finset.mem_erase.mpr ⟨fun h0 ↦ (Finset.mem_erase.mp hv).1 (by
        rw [← hrev_inv v, h0]; ext r; rfl), Finset.mem_univ _⟩, hrev_inv v⟩)
      (fun u _ ↦ ?_)
    congr 1
    dsimp only [n, Q, θ]
    simp_rw [pow_cyclicShift_irrCyclicWord hα hN, ← LinearMap.map_smul]
    rw [← map_sum]
    congr 1
    simp only [Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ ⟨b - 1 - j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun r _ ↦ ⟨⟨b - 1 - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun j _ ↦ ?_)
    dsimp [rev]
    have hj_le : j.1 ≤ b - 1 := by omega
    have hidx : b - 1 - (b - 1 - j.1) = j.1 := by omega
    rw [show (⟨b - 1 - (b - 1 - j.1), by omega⟩ : Fin b) = j from Fin.ext hidx]
    have hpow : θ ^ ((n - 1) * (b - 1)) * θ ^ (b - 1 - j.1) = (θ ^ (n - 1)) ^ j.1 := by
      calc θ ^ ((n - 1) * (b - 1)) * θ ^ (b - 1 - j.1)
          = (θ ^ (n - 1)) ^ (j.1 + (b - 1 - j.1)) * θ ^ (b - 1 - j.1) := by
            rw [pow_mul, Nat.add_sub_of_le hj_le]
        _ = (θ ^ (n - 1)) ^ j.1 * (θ ^ (n - 1) * θ) ^ (b - 1 - j.1) := by
            rw [pow_add, mul_assoc, mul_pow]
        _ = (θ ^ (n - 1)) ^ j.1 := by rw [hθ_inv, one_pow, mul_one]
    dsimp only [n, Q, θ] at hpow
    calc algebraMap Fq FQ (u j) *
          (β * (((α : FQ) ^ N) ^ ((Fintype.card FQ - 1) / N - 1)) ^ j.1)
        = β * (algebraMap Fq FQ (u j) *
            (((α : FQ) ^ N) ^ ((Fintype.card FQ - 1) / N - 1)) ^ j.1) := by ring
      _ = β * (algebraMap Fq FQ (u j) *
            (((α : FQ) ^ N) ^ (((Fintype.card FQ - 1) / N - 1) * (b - 1)) *
              ((α : FQ) ^ N) ^ (b - 1 - j.1))) := by rw [hpow]
      _ = β * (((α : FQ) ^ N) ^ (((Fintype.card FQ - 1) / N - 1) * (b - 1)) *
            (algebraMap Fq FQ (u j) * ((α : FQ) ^ N) ^ (b - 1 - j.1))) := by ring
  rw [hsplit, hrev_sum] at hcomb
  have hcomb_C : ((q ^ (b - 1) * (q - 1) *
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
      ∑ v ∈ Finset.univ.erase (0 : Fin b → Fq),
        ((((q - 1) * (Q - 1) : ℕ) : ℂ) / ((q * N : ℕ) : ℂ) -
          ((q - 1 : ℕ) : ℂ) * (N₁ : ℂ) *
            gaussianPeriod p FQ N₁ α (i + uClassIndex Fq FQ N α b v) / ((q * N : ℕ) : ℂ)) := by
    rw [hcomb, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    have hmem0 : θ ^ ((n - 1) * (b - 1)) ∈ cyclotomicClass FQ N₁ α 0 :=
      pow_mem_cyclotomicClass_zero hN hα _
    have hmem_v : ∑ r : Fin b, algebraMap Fq FQ (v r) * θ ^ r.1 ∈
        cyclotomicClass FQ N₁ α (uClassIndex Fq FQ N α b v) :=
      sum_algebraMap_mul_pow_mem_cyclotomicClass_uClassIndex hN hα hbk hv0
    have hmem_prod : θ ^ ((n - 1) * (b - 1)) *
        (∑ r : Fin b, algebraMap Fq FQ (v r) * θ ^ r.1) ∈
        cyclotomicClass FQ N₁ α (uClassIndex Fq FQ N α b v) := by
      simpa only [zero_add] using cyclotomicClass_mul_mem hα hN1.2.2.1 hmem0 hmem_v
    exact hammingNorm_irrCyclicWord p hN hα (cyclotomicClass_mul_mem hα hN1.2.2.1 hβ hmem_prod)
  have hcard_erase : (Finset.univ.erase (0 : Fin b → Fq)).card = q ^ b - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hqb_pos : 1 ≤ q ^ b := Nat.one_le_pow b q Fintype.card_pos
  have hq1_ne : ((q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hqb_eq : (q : ℂ) ^ (b - 1) * (q : ℂ) = (q : ℂ) ^ b := by
    conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
  have hden1 : ((q * N : ℕ) : ℂ) ≠ 0 := by push_cast; exact mul_ne_zero hq_ne hN_ne
  have hden2 : ((q ^ b * N : ℕ) : ℂ) ≠ 0 := by
    push_cast; exact mul_ne_zero (pow_ne_zero b hq_ne) hN_ne
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_erase, nsmul_eq_mul] at hcomb_C
  have hsum_fac : ∑ v ∈ Finset.univ.erase (0 : Fin b → Fq),
      ((q - 1 : ℕ) : ℂ) * (N₁ : ℂ) *
        gaussianPeriod p FQ N₁ α (i + uClassIndex Fq FQ N α b v) / ((q * N : ℕ) : ℂ) =
      (((q - 1 : ℕ) : ℂ) * (N₁ : ℂ) / ((q * N : ℕ) : ℂ)) *
        ∑ v ∈ Finset.univ.erase (0 : Fin b → Fq),
          gaussianPeriod p FQ N₁ α (i + uClassIndex Fq FQ N α b v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsum_fac] at hcomb_C
  have hmul_den : (((q ^ (b - 1) * (q - 1) *
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) * ((q * N : ℕ) : ℂ)) =
      ((q ^ b - 1 : ℕ) : ℂ) * (((q - 1) * (Q - 1) : ℕ) : ℂ) -
        ((q - 1 : ℕ) : ℂ) * (N₁ : ℂ) *
          ∑ v ∈ Finset.univ.erase (0 : Fin b → Fq),
            gaussianPeriod p FQ N₁ α (i + uClassIndex Fq FQ N α b v) := by
    have hmul := congrArg (· * ((q * N : ℕ) : ℂ)) hcomb_C
    rw [sub_mul, mul_assoc ((q ^ b - 1 : ℕ) : ℂ), div_mul_cancel₀ _ hden1,
      mul_right_comm _ _ ((q * N : ℕ) : ℂ), div_mul_cancel₀ _ hden1] at hmul
    exact hmul
  have hcast_lhs : (((q ^ (b - 1) * (q - 1) *
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) * ((q * N : ℕ) : ℂ)) =
      ((q - 1 : ℕ) : ℂ) * ((q ^ b * N : ℕ) : ℂ) *
        ((TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) := by
    push_cast
    linear_combination -((q - 1 : ℕ) : ℂ) * (N : ℂ) *
      ((TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) * hqb_eq.symm
  have hcast_rhs : ((q ^ b - 1 : ℕ) : ℂ) * (((q - 1) * (Q - 1) : ℕ) : ℂ) =
      ((q - 1 : ℕ) : ℂ) * (((q ^ b - 1) * (Q - 1) : ℕ) : ℂ) := by
    push_cast; ring
  rw [hcast_lhs, hcast_rhs] at hmul_den
  have hcancel : ((q ^ b * N : ℕ) : ℂ) *
      ((TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
      (((q ^ b - 1) * (Q - 1) : ℕ) : ℂ) -
        (N₁ : ℂ) * ∑ v ∈ Finset.univ.erase (0 : Fin b → Fq),
          gaussianPeriod p FQ N₁ α (i + uClassIndex Fq FQ N α b v) := by
    apply mul_left_cancel₀ hq1_ne
    linear_combination hmul_den
  rw [eq_sub_iff_add_eq] at hcancel ⊢
  rw [div_mul_eq_mul_div, eq_div_iff hden2, add_mul, div_mul_cancel₀ _ hden2,
    mul_comm _ ((q ^ b * N : ℕ) : ℂ)]
  exact hcancel

/-- **Repaired Corollary 12 (`main.tex:528–542`)**: for `1 ≤ b ≤ k₀` and `β ∈ C_i^{(N₁, Q)}`,
`w_b(c(β)) = (q^b - 1)(Q - 1)/(q^b N) - (N₁ / (q^b N)) ∑_{j=0}^{N₁-1} #U(b, j, N₁) η_{i+j}`.
Repairs `L534` by keeping distinct indices `i` and `j` and restoring the `i + j` shift in `η`. -/
theorem bSymbolWeight_irrCyclicWord_eq_sum_card_uSet (p : ℕ) [NeZero p] {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] [CharP FQ p] {N b i : ℕ} (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ}
    (hα : IsPrimitiveElem α) (hb : 1 ≤ b)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) {β : FQ}
    (hβ : β ∈ cyclotomicClass FQ (n1Param Fq FQ N) α i) :
    ((TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
      (((Fintype.card Fq ^ b - 1) * (Fintype.card FQ - 1) : ℕ) : ℂ) /
          ((Fintype.card Fq ^ b * N : ℕ) : ℂ) -
        (n1Param Fq FQ N : ℂ) / ((Fintype.card Fq ^ b * N : ℕ) : ℂ) *
          ∑ j ∈ Finset.range (n1Param Fq FQ N),
            ((uSet Fq FQ N α b j (n1Param Fq FQ N)).card : ℂ) *
              gaussianPeriod p FQ (n1Param Fq FQ N) α (i + j) := by
  classical
  rw [bSymbolWeight_irrCyclicWord p hN hα hb hbk hβ]
  congr 2
  set N₁ := n1Param Fq FQ N
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range N₁)
    (g := uClassIndex Fq FQ N α b) (fun v _ ↦ Finset.mem_range.mpr (uClassIndex_lt hN α v))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < N₁ := Finset.mem_range.mp hj
  have hfib : (Finset.univ.erase (0 : Fin b → Fq)).filter
      (fun v ↦ uClassIndex Fq FQ N α b v = j) = uSet Fq FQ N α b j N₁ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hv0, hidx⟩
      exact (uClassIndex_eq_iff hN hα hbk hv0 hj_lt).mp hidx
    · intro hv
      have hv0 : v ≠ 0 := (mem_uSet_iff.mp hv).1
      exact ⟨hv0, (uClassIndex_eq_iff hN hα hbk hv0 hj_lt).mpr hv⟩
  have hcongr : ∑ v ∈ (Finset.univ.erase (0 : Fin b → Fq)).filter
      (fun v ↦ uClassIndex Fq FQ N α b v = j),
      gaussianPeriod p FQ N₁ α (i + uClassIndex Fq FQ N α b v) =
      ∑ _ ∈ uSet Fq FQ N α b j N₁, gaussianPeriod p FQ N₁ α (i + j) := by
    rw [hfib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv0 : v ≠ 0 := (mem_uSet_iff.mp hv).1
    rw [(uClassIndex_eq_iff hN hα hbk hv0 hj_lt).mpr hv]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

/-- **Literal counterexample to the Corollary 12 typo (`main.tex:534`)**: over `ZMod 3` and
`GaloisField 3 2` with `N = 2`, `b = 1`, `i = 1` (`N₁ = 2`, `k₀ = 2 ≥ 1`), for any primitive
`α` and `β ∈ C_1^{(2, 9)}`, `w_1(c(β)) = 4`, whereas the unshifted literal `L534` expression
with `η_j` in place of `η_{1 + j}` evaluates to `2 ≠ 4`. -/
theorem cor_l534_literal_counterexample :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ := Fintype.ofFinite (GaloisField 3 2)
    let _ := Classical.decEq (GaloisField 3 2)
    (∃ α : (GaloisField 3 2)ˣ, IsPrimitiveElem α) ∧
      ∀ α : (GaloisField 3 2)ˣ, IsPrimitiveElem α →
        ∀ β ∈ cyclotomicClass (GaloisField 3 2) (n1Param (ZMod 3) (GaloisField 3 2) 2) α 1,
          ((TauCeti.bSymbolWeight 1
            (irrCyclicWord (ZMod 3) (GaloisField 3 2) 2 α β) : ℕ) : ℂ) = 4 ∧
          (((Fintype.card (ZMod 3) ^ 1 - 1) * (Fintype.card (GaloisField 3 2) - 1) : ℕ) : ℂ) /
              ((Fintype.card (ZMod 3) ^ 1 * 2 : ℕ) : ℂ) -
            (n1Param (ZMod 3) (GaloisField 3 2) 2 : ℂ) /
                ((Fintype.card (ZMod 3) ^ 1 * 2 : ℕ) : ℂ) *
              ∑ j ∈ Finset.range (n1Param (ZMod 3) (GaloisField 3 2) 2),
                ((uSet (ZMod 3) (GaloisField 3 2) 2 α 1 j
                  (n1Param (ZMod 3) (GaloisField 3 2) 2)).card : ℂ) *
                  gaussianPeriod 3 (GaloisField 3 2)
                    (n1Param (ZMod 3) (GaloisField 3 2) 2) α j = 2 ∧
          ((TauCeti.bSymbolWeight 1
            (irrCyclicWord (ZMod 3) (GaloisField 3 2) 2 α β) : ℕ) : ℂ) ≠
            (((Fintype.card (ZMod 3) ^ 1 - 1) * (Fintype.card (GaloisField 3 2) - 1) : ℕ) : ℂ) /
                ((Fintype.card (ZMod 3) ^ 1 * 2 : ℕ) : ℂ) -
              (n1Param (ZMod 3) (GaloisField 3 2) 2 : ℂ) /
                  ((Fintype.card (ZMod 3) ^ 1 * 2 : ℕ) : ℂ) *
                ∑ j ∈ Finset.range (n1Param (ZMod 3) (GaloisField 3 2) 2),
                  ((uSet (ZMod 3) (GaloisField 3 2) 2 α 1 j
                    (n1Param (ZMod 3) (GaloisField 3 2) 2)).card : ℂ) *
                    gaussianPeriod 3 (GaloisField 3 2)
                      (n1Param (ZMod 3) (GaloisField 3 2) 2) α j := by
  intro _ _ _
  have hQ : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 two_ne_zero]
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hN1 : n1Param (ZMod 3) (GaloisField 3 2) 2 = 2 := by
    rw [n1Param_def, hQ, hq]; decide
  have hN : 2 ∣ Fintype.card (GaloisField 3 2) - 1 := by rw [hQ]; norm_num
  have h2_Q : 2 ∣ Fintype.card (GaloisField 3 2) - 1 := hN
  refine ⟨?_, fun α hα β hβ ↦ ?_⟩
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 3 2)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · have hgp := gaussianPeriod_two 3 hQ hα h2_Q
    have hsqrt9 : Real.sqrt (Fintype.card (GaloisField 3 2)) = 3 := by
      rw [hQ, Nat.cast_pow, show ((3 : ℕ) : ℝ) ^ 2 = (3 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h0 := hgp.2.1 (by norm_num)
    rw [hsqrt9] at h0
    norm_num [Complex.I_sq] at h0
    have h1 := hgp.2.2
    rw [h0] at h1
    norm_num at h1
    have hbk :
        1 ≤ qOrderMod (Fintype.card (ZMod 3)) ((Fintype.card (GaloisField 3 2) - 1) / 2) :=
      qOrderMod_pos (ZMod 3) (GaloisField 3 2) hN
    have hw_cor := bSymbolWeight_irrCyclicWord_eq_sum_card_uSet 3 hN hα le_rfl hbk hβ
    have hu0 : (uSet (ZMod 3) (GaloisField 3 2) 2 α 1 0 2).card = 2 := by
      have hset : uSet (ZMod 3) (GaloisField 3 2) 2 α 1 0 2 =
          Finset.univ.erase (0 : Fin 1 → ZMod 3) := by
        ext u
        simp only [mem_uSet_iff, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · exact fun ⟨hu, _⟩ ↦ hu
        · intro hu
          refine ⟨hu, ?_⟩
          have hu0' : u 0 ≠ 0 := fun hz ↦ hu (funext fun r ↦ by fin_cases r; exact hz)
          have hmem := algebraMap_mem_cyclotomicClass_zero (Fq := ZMod 3) (FQ := GaloisField 3 2)
            hN hα hu0'
          rw [hN1] at hmem
          simpa using hmem
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, hq]
      norm_num
    have hu1 : (uSet (ZMod 3) (GaloisField 3 2) 2 α 1 1 2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨hu0, hmem⟩ := mem_uSet_iff.mp hu
      have hu0' : u 0 ≠ 0 := fun hz ↦ hu0 (funext fun r ↦ by fin_cases r; exact hz)
      have hmem0 := algebraMap_mem_cyclotomicClass_zero (Fq := ZMod 3) (FQ := GaloisField 3 2)
        hN hα hu0'
      rw [hN1] at hmem0
      have hmem0' : ∑ r : Fin 1, algebraMap (ZMod 3) (GaloisField 3 2) (u r) *
          ((α : GaloisField 3 2) ^ 2) ^ r.1 ∈ cyclotomicClass (GaloisField 3 2) 2 α 0 := by
        simpa using hmem0
      exact Finset.disjoint_left.mp (disjoint_cyclotomicClass hα h2_Q (by decide) (by decide)
        (by decide)) hmem0' hmem
    have hnum : (((Fintype.card (ZMod 3) ^ 1 - 1) *
        (Fintype.card (GaloisField 3 2) - 1) : ℕ) : ℂ) = 16 := by
      rw [hQ, hq]; norm_num
    have hden : ((Fintype.card (ZMod 3) ^ 1 * 2 : ℕ) : ℂ) = 6 := by
      rw [hq]; norm_num
    rw [hN1, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hu0, hu1, hnum, hden]
      at hw_cor ⊢
    have hw4 :
        ((TauCeti.bSymbolWeight 1 (irrCyclicWord (ZMod 3) (GaloisField 3 2) 2 α β) : ℕ) : ℂ) =
          4 := by
      rw [hw_cor, add_zero, h1]
      norm_num
    refine ⟨hw4, ?_, ?_⟩
    · rw [h0]; norm_num
    · rw [hw4, h0]; norm_num

end TheoremFourAndCorollary

end Papers.arxiv_2203_11567

