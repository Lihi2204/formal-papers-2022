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

public import PaperLib.InformationTheory.Coding.BSymbol
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum

import PaperLib.InformationTheory.Coding.IrreducibleCyclic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Definitions and Core API for Irreducible Cyclic Codes and Cyclotomy

Shared finite-field setup, irreducible cyclic codes `C(Q, N)` via `TauCeti.cyclicEvalCode`,
cyclotomic classes `C_i^{(k, Q)}`, Gaussian periods `η_i^{(k, Q)}`, linear-combination sets
`U(b, i, N₁)`, and $b$-symbol coordinate support `I_b(x)` for `arXiv:2203.11567v1`.

## Main declarations

* `Papers.arxiv_2203_11567.n1Param`, `Papers.arxiv_2203_11567.qOrderMod`:
  the auxiliary divisor `N₁ = gcd((Q - 1) / (q - 1), N)` and multiplicative order `k₀ = ord_n(q)`.
* `Papers.arxiv_2203_11567.IsPrimitiveElem`, `Papers.arxiv_2203_11567.irrCyclicWord`,
  `Papers.arxiv_2203_11567.irrCyclicCode`:
  primitive element predicate, trace evaluation map `c(β)`, and irreducible cyclic code `C(Q, N)`.
* `Papers.arxiv_2203_11567.cyclotomicClass`, `Papers.arxiv_2203_11567.gaussianPeriod`:
  cyclotomic cosets `C_i^{(k, Q)}` and Gaussian periods `η_i^{(k, Q)}`.
* `Papers.arxiv_2203_11567.uSet`: the nonzero $b$-tuple class `U(b, i, k)`.
* `Papers.arxiv_2203_11567.bSymbolSupport`: the $b$-symbol coordinate support `I_b(x)`.

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`):
  * Section 2 (Preliminaries, L208–292): `irrCyclicWord`, `irrCyclicCode`, `qOrderMod`,
    `cyclotomicClass`, `gaussianPeriod`.
  * Section 3 (L415, , , L453–460): `n1Param`, `uSet`.
  * Section 5 (Definition L1063–1068): `bSymbolSupport`.

## Formalization Notes

None in definitions; see companion proof modules and `README.md#formalization-notes` for claim-level
notes.
-/

public section

namespace Papers.arxiv_2203_11567

open Finset Polynomial

/-! ### Auxiliary parameters `N₁` and `k₀` -/

section Parameters

/-- The parameter `N₁ = Nat.gcd ((Q - 1) / (q - 1)) N` associated to fields `Fq ⊆ FQ` and
divisor `N ∣ Q - 1`. -/
def n1Param (Fq FQ : Type*) [Fintype Fq] [Fintype FQ] (N : ℕ) : ℕ :=
  Nat.gcd ((Fintype.card FQ - 1) / (Fintype.card Fq - 1)) N

/-- Definitional expansion of `n1Param`. -/
theorem n1Param_def (Fq FQ : Type*) [Fintype Fq] [Fintype FQ] (N : ℕ) :
    n1Param Fq FQ N = Nat.gcd ((Fintype.card FQ - 1) / (Fintype.card Fq - 1)) N := by rfl

/-- Multiplicative order `k₀` of `q` modulo `n` (returning `0` when not coprime). -/
noncomputable def qOrderMod (q n : ℕ) : ℕ :=
  if h : Nat.Coprime q n then orderOf (ZMod.unitOfCoprime q h) else 0

/-- Definitional expansion of `qOrderMod`. -/
theorem qOrderMod_def (q n : ℕ) :
    qOrderMod q n = if h : Nat.Coprime q n then orderOf (ZMod.unitOfCoprime q h) else 0 := by rfl

/-- Evaluation of `qOrderMod q n` under `Nat.Coprime q n`. -/
theorem qOrderMod_eq_orderOf {q n : ℕ} (h : Nat.Coprime q n) :
    qOrderMod q n = orderOf (ZMod.unitOfCoprime q h) := by
  rw [qOrderMod_def, dite_eq_left_of_eq_true (eq_true h)]

/-- When `FQ` is a finite field and `N ∣ Fintype.card FQ - 1`, both `N` and
`(Fintype.card FQ - 1) / N` are strictly positive. -/
theorem pos_of_dvd_card_sub_one {FQ : Type*} [Field FQ] [Fintype FQ] {N : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) :
    0 < N ∧ 0 < (Fintype.card FQ - 1) / N := by
  have hQ : 1 < Fintype.card FQ := Fintype.one_lt_card
  have hQ1 : 0 < Fintype.card FQ - 1 := Nat.sub_pos_of_lt hQ
  have hNpos : 0 < N := Nat.pos_of_dvd_of_pos hN hQ1
  exact ⟨hNpos, Nat.div_pos (Nat.le_of_dvd hQ1 hN) hNpos⟩

/-- In a finite-field extension `Fq ⊆ FQ` with `m = Module.finrank Fq FQ`,
`Fintype.card FQ = Fintype.card Fq ^ m` and `0 < m`. -/
theorem card_eq_pow_finrank (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] :
    Fintype.card FQ = Fintype.card Fq ^ Module.finrank Fq FQ ∧ 0 < Module.finrank Fq FQ := by
  have : FiniteDimensional Fq FQ := Module.Finite.of_finite
  have hcard : Nat.card FQ = Nat.card Fq ^ Module.finrank Fq FQ :=
    Module.natCard_eq_pow_finrank (K := Fq) (V := FQ)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact ⟨hcard, Module.finrank_pos⟩

/-- Under `N ∣ Fintype.card FQ - 1`, `Fintype.card Fq` is coprime to
`(Fintype.card FQ - 1) / N`. -/
theorem coprime_card_irrLen (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1) :
    Nat.Coprime (Fintype.card Fq) ((Fintype.card FQ - 1) / N) := by
  obtain ⟨hcard, hm⟩ := card_eq_pow_finrank Fq FQ
  have hdvd : (Fintype.card FQ - 1) / N ∣ Fintype.card Fq ^ Module.finrank Fq FQ - 1 := by
    rw [← hcard]
    exact Nat.div_dvd_of_dvd hN
  refine Nat.coprime_of_dvd fun p hp hpd1 hpd2 ↦ ?_
  have hpm : p ∣ Fintype.card Fq ^ Module.finrank Fq FQ := dvd_trans hpd1 (dvd_pow_self _ hm.ne')
  have hpsub : p ∣ Fintype.card Fq ^ Module.finrank Fq FQ - 1 := dvd_trans hpd2 hdvd
  have hpos : 1 ≤ Fintype.card Fq ^ Module.finrank Fq FQ :=
    Nat.one_le_pow _ _ Fintype.card_pos
  have hp1 : p ∣ 1 := by
    have hdiff := Nat.dvd_sub hpm hpsub
    rwa [Nat.sub_sub_self hpos] at hdiff
  exact hp.not_dvd_one hp1

/-- `q ^ qOrderMod q n ≡ 1 [MOD n]` whenever `Nat.Coprime q n`. -/
theorem pow_qOrderMod_modEq_one {q n : ℕ} (h : Nat.Coprime q n) :
    q ^ qOrderMod q n ≡ 1 [MOD n] := by
  rw [qOrderMod_eq_orderOf h]
  have hpow : (ZMod.unitOfCoprime q h) ^ orderOf (ZMod.unitOfCoprime q h) = 1 :=
    pow_orderOf_eq_one _
  have hval := congrArg (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) hpow
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow]
    at hval
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa using hval

/-- `qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)` divides `Module.finrank Fq FQ`. -/
theorem qOrderMod_dvd_finrank (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1) :
    qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) ∣ Module.finrank Fq FQ := by
  have hcop := coprime_card_irrLen Fq FQ hN
  rw [qOrderMod_eq_orderOf hcop]
  refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow]
  have hmod : Fintype.card Fq ^ Module.finrank Fq FQ ≡ 1 [MOD (Fintype.card FQ - 1) / N] := by
    obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
    rw [← hcard, Nat.ModEq]
    have hdvd : (Fintype.card FQ - 1) / N ∣ Fintype.card FQ - 1 := Nat.div_dvd_of_dvd hN
    rcases eq_or_ne ((Fintype.card FQ - 1) / N) 1 with hn1 | _
    · rw [hn1]; simp only [Nat.mod_one]
    · have hQ := Fintype.one_lt_card (α := FQ)
      calc
        Fintype.card FQ % ((Fintype.card FQ - 1) / N)
            = ((Fintype.card FQ - 1) + 1) % ((Fintype.card FQ - 1) / N) := by
              congr 1; omega
        _ = ((Fintype.card FQ - 1) % ((Fintype.card FQ - 1) / N) + 1 %
              ((Fintype.card FQ - 1) / N)) % ((Fintype.card FQ - 1) / N) := Nat.add_mod _ _ _
        _ = (0 + 1 % ((Fintype.card FQ - 1) / N)) % ((Fintype.card FQ - 1) / N) := by
              rw [Nat.dvd_iff_mod_eq_zero.mp hdvd]
        _ = 1 % ((Fintype.card FQ - 1) / N) := by rw [Nat.zero_add, Nat.mod_mod]
  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

/-- `0 < qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)` when `N ∣ Fintype.card FQ - 1`.
-/
theorem qOrderMod_pos (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1) :
    0 < qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) := by
  have hcop := coprime_card_irrLen Fq FQ hN
  rw [qOrderMod_eq_orderOf hcop]
  exact orderOf_pos _

/-- `n1Param Fq FQ N` divides `N`, `(Fintype.card FQ - 1) / (Fintype.card Fq - 1)`, and
`Fintype.card FQ - 1`, and is positive whenever `N ∣ Fintype.card FQ - 1`. -/
theorem n1Param_dvd_and_pos (Fq FQ : Type*) [Fintype Fq] [Field FQ] [Fintype FQ]
    {N : ℕ} (hN : N ∣ Fintype.card FQ - 1) :
    n1Param Fq FQ N ∣ N ∧
      n1Param Fq FQ N ∣ (Fintype.card FQ - 1) / (Fintype.card Fq - 1) ∧
      n1Param Fq FQ N ∣ Fintype.card FQ - 1 ∧
      0 < n1Param Fq FQ N := by
  have hNpos : 0 < N := (pos_of_dvd_card_sub_one hN).1
  have h1 : n1Param Fq FQ N ∣ (Fintype.card FQ - 1) / (Fintype.card Fq - 1) := by
    rw [n1Param_def]; exact Nat.gcd_dvd_left _ _
  have h2 : n1Param Fq FQ N ∣ N := by rw [n1Param_def]; exact Nat.gcd_dvd_right _ _
  have h3 : n1Param Fq FQ N ∣ Fintype.card FQ - 1 := dvd_trans h2 hN
  have hpos : 0 < n1Param Fq FQ N := by rw [n1Param_def]; exact Nat.gcd_pos_of_pos_right _ hNpos
  exact ⟨h2, h1, h3, hpos⟩

private lemma sub_one_dvd_pow_sub_one (a k : ℕ) : a - 1 ∣ a ^ k - 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · cases k <;> simp
  · induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨a ^ k + c, ?_⟩
      have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha
      have h1' : 1 ≤ a ^ (k + 1) := Nat.one_le_pow (k + 1) a ha
      have hpow : (a : ℤ) ^ k - 1 = ((a : ℤ) - 1) * c := by
        zify [ha, h1] at hc
        exact hc
      zify [ha, h1']
      rw [pow_succ']
      linear_combination hpow

/-- `(Fintype.card FQ - 1) / (Fintype.card Fq ^ k₀ - 1)` divides `n1Param Fq FQ N` where
`k₀ = qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)`. -/
theorem geom_div_dvd_n1Param (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1) :
    (Fintype.card FQ - 1) / (Fintype.card Fq ^
        qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) - 1) ∣
      n1Param Fq FQ N := by
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set k0 := qOrderMod q ((Q - 1) / N)
  obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
  have hq : 1 < q := Fintype.one_lt_card
  have hk0_pos : 0 < k0 := qOrderMod_pos Fq FQ hN
  have hk0_dvd : k0 ∣ Module.finrank Fq FQ := qOrderMod_dvd_finrank Fq FQ hN
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq
  have hqk0_gt : 1 < q ^ k0 := Nat.one_lt_pow hk0_pos.ne' hq
  have hqk0_pos : 0 < q ^ k0 - 1 := Nat.sub_pos_of_lt hqk0_gt
  have hdvd_qk0 : q - 1 ∣ q ^ k0 - 1 := sub_one_dvd_pow_sub_one q k0
  have hdvd_Q : q ^ k0 - 1 ∣ Q - 1 := by
    change q ^ k0 - 1 ∣ Fintype.card FQ - 1
    rw [hcard]
    obtain ⟨t, ht⟩ := hk0_dvd
    rw [ht, pow_mul]
    exact sub_one_dvd_pow_sub_one (q ^ k0) t
  have hdvd_sub : (Q - 1) / (q ^ k0 - 1) ∣ (Q - 1) / (q - 1) := by
    obtain ⟨c, hc⟩ := hdvd_Q
    obtain ⟨d, hd⟩ := hdvd_qk0
    have hc' : (Q - 1) / (q ^ k0 - 1) = c := by
      rw [hc, Nat.mul_div_cancel_left _ hqk0_pos]
    have hd' : (Q - 1) / (q - 1) = c * d := by
      have hmul : Q - 1 = (q - 1) * (c * d) := by rw [hc, hd]; ring
      rw [hmul, Nat.mul_div_cancel_left _ hq1_pos]
    rw [hc', hd']
    exact dvd_mul_right c d
  have hn_dvd : (Q - 1) / N ∣ q ^ k0 - 1 := by
    have hcop := coprime_card_irrLen Fq FQ hN
    have hmod := pow_qOrderMod_modEq_one hcop
    change q ^ k0 ≡ 1 [MOD (Q - 1) / N] at hmod
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow k0 q (by omega))).mp hmod.symm
  have hdvd_N : (Q - 1) / (q ^ k0 - 1) ∣ N := by
    obtain ⟨b, hb⟩ := hn_dvd
    have hQ1 : Q - 1 = N * ((Q - 1) / N) := (Nat.mul_div_cancel' hN).symm
    have hmul : (Q - 1) / (q ^ k0 - 1) * b = N := by
      apply Nat.eq_of_mul_eq_mul_left hqk0_pos
      calc
        (q ^ k0 - 1) * ((Q - 1) / (q ^ k0 - 1) * b)
            = ((q ^ k0 - 1) * ((Q - 1) / (q ^ k0 - 1))) * b := by ring
        _ = (Q - 1) * b := by rw [Nat.mul_div_cancel' hdvd_Q]
        _ = (N * ((Q - 1) / N)) * b := by congr 1
        _ = N * (((Q - 1) / N) * b) := by ring
        _ = N * (q ^ k0 - 1) := by rw [← hb]
        _ = (q ^ k0 - 1) * N := mul_comm _ _
    exact ⟨b, hmul.symm⟩
  rw [n1Param_def]
  exact Nat.dvd_gcd hdvd_sub hdvd_N

/-- If `qOrderMod < m`, then `Fintype.card FQ < n1Param Fq FQ N ^ 2`. -/
theorem sqrt_lt_n1Param_of_qOrderMod_lt_finrank (Fq FQ : Type*) [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    (hlt : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) < Module.finrank Fq FQ) :
    Fintype.card FQ < n1Param Fq FQ N ^ 2 := by
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
  set m := Module.finrank Fq FQ
  have hcard' : Q = q ^ m := hcard
  set k0 := qOrderMod q ((Q - 1) / N)
  have hk0_dvd : k0 ∣ m := qOrderMod_dvd_finrank Fq FQ hN
  have hk0_pos : 0 < k0 := qOrderMod_pos Fq FQ hN
  obtain ⟨t, ht⟩ := hk0_dvd
  have ht_ge : 2 ≤ t := by
    rcases Nat.lt_trichotomy t 2 with hlt' | rfl | hgt
    · have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl
      · simp at ht; omega
      · simp at ht; omega
    · omega
    · exact le_of_lt hgt
  have hQeq : Q - 1 = (q ^ k0) ^ t - 1 := by
    rw [hcard', ht, pow_mul]
  have hqk0_gt : 1 < q ^ k0 := Nat.one_lt_pow hk0_pos.ne' Fintype.one_lt_card
  have hdiv_ge_top : (q ^ k0) ^ (t - 1) + 1 ≤ (Q - 1) / (q ^ k0 - 1) := by
    rw [hQeq, Nat.le_div_iff_mul_le (by omega)]
    set a := (q ^ k0) ^ (t - 1)
    have h1 : 1 ≤ q ^ k0 := by omega
    have hpow_le : q ^ k0 ≤ a := Nat.le_self_pow (by omega : t - 1 ≠ 0) (q ^ k0)
    have hpow_eq : a * q ^ k0 = (q ^ k0) ^ t := by
      dsimp [a]
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hqt1 : 1 ≤ (q ^ k0) ^ t := Nat.one_le_pow t (q ^ k0) (by omega)
    zify [h1, hqt1]
    nlinarith
  have hdvd : (Q - 1) / (q ^ k0 - 1) ∣ n1Param Fq FQ N := geom_div_dvd_n1Param Fq FQ hN
  have hle : (Q - 1) / (q ^ k0 - 1) ≤ n1Param Fq FQ N :=
    Nat.le_of_dvd (n1Param_dvd_and_pos Fq FQ hN).2.2.2 hdvd
  have htop_le : (q ^ k0) ^ (t - 1) + 1 ≤ n1Param Fq FQ N := hdiv_ge_top.trans hle
  have hsq_gt : Q < ((q ^ k0) ^ (t - 1) + 1) ^ 2 := by
    rw [hcard', ht, pow_mul]
    have h2t : t ≤ 2 * (t - 1) := by omega
    have hpow_le : (q ^ k0) ^ t ≤ ((q ^ k0) ^ (t - 1)) ^ 2 := by
      rw [← pow_mul (q ^ k0)]
      exact Nat.pow_le_pow_right (Nat.one_le_pow k0 q Fintype.card_pos) (by omega)
    nlinarith [Nat.one_le_pow (t - 1) (q ^ k0) (by omega)]
  exact lt_of_lt_of_le hsq_gt (Nat.pow_le_pow_left htop_le 2)

/-- Whenever `n1Param Fq FQ N ^ 2 ≤ Fintype.card FQ`, automatically
`qOrderMod = Module.finrank Fq FQ`. -/
theorem qOrderMod_eq_finrank_of_n1Param_sq_le (Fq FQ : Type*) [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    (hN1 : n1Param Fq FQ N ^ 2 ≤ Fintype.card FQ) :
    qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ := by
  by_contra hne
  have hk0_lt : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) < Module.finrank Fq FQ :=
    lt_of_le_of_ne
      (Nat.le_of_dvd (card_eq_pow_finrank Fq FQ).2 (qOrderMod_dvd_finrank Fq FQ hN)) hne
  exact absurd (sqrt_lt_n1Param_of_qOrderMod_lt_finrank Fq FQ hN hk0_lt) (not_lt.mpr hN1)

/-- Whenever `n1Param Fq FQ N ≤ 2`, automatically `qOrderMod = Module.finrank Fq FQ`. -/
theorem qOrderMod_eq_finrank_of_n1Param_le_two (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ]
    [Fintype FQ] [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    (hN1 : n1Param Fq FQ N ≤ 2) :
    qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ := by
  apply qOrderMod_eq_finrank_of_n1Param_sq_le Fq FQ hN
  obtain ⟨hcard, hm_pos⟩ := card_eq_pow_finrank Fq FQ
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  by_cases hm : Module.finrank Fq FQ = 1
  · rw [hm, pow_one] at hcard
    have hdvd : n1Param Fq FQ N ∣ 1 := by
      have h := (n1Param_dvd_and_pos Fq FQ hN).2.1
      rw [hcard, Nat.div_self (by omega)] at h
      exact h
    rw [Nat.dvd_one.mp hdvd, one_pow]
    omega
  · have hm2 : 2 ≤ Module.finrank Fq FQ := by omega
    have h4 : 4 ≤ Fintype.card Fq ^ 2 := by nlinarith
    have hQ4 : 4 ≤ Fintype.card FQ := by
      rw [hcard]
      exact h4.trans (Nat.pow_le_pow_right (by omega) hm2)
    nlinarith

end Parameters

/-! ### Irreducible cyclic code `C(Q, N)` -/

section IrreducibleCyclicCode

/-- A unit `α : FQˣ` is primitive if its powers generate all of `FQˣ`. -/
def IsPrimitiveElem {FQ : Type*} [Field FQ] (α : FQˣ) : Prop :=
  Subgroup.zpowers α = ⊤

/-- Characterization of `IsPrimitiveElem`. -/
@[simp, grind =]
theorem isPrimitiveElem_iff {FQ : Type*} [Field FQ] (α : FQˣ) :
    IsPrimitiveElem α ↔ Subgroup.zpowers α = ⊤ := by rfl

section CyclicCodeDefs

/-- The trace evaluation codeword map `c(β) = (Tr_{Q/q}(β θ^0), ..., Tr_{Q/q}(β θ^{n-1}))`
associated to `C(Q, N)` (`n = (Q - 1) / N`, `θ = α ^ N`). -/
noncomputable def irrCyclicWord (Fq FQ : Type*) [Field Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] (N : ℕ) (α : FQˣ) :
    FQ →ₗ[Fq] (Fin ((Fintype.card FQ - 1) / N) → Fq) :=
  TauCeti.cyclicEvalMap ((Fintype.card FQ - 1) / N) ((α : FQ) ^ N) (Algebra.trace Fq FQ)

/-- Definitional expansion of `irrCyclicWord`. -/
theorem irrCyclicWord_def (Fq FQ : Type*) [Field Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] (N : ℕ) (α : FQˣ) :
    irrCyclicWord Fq FQ N α =
      TauCeti.cyclicEvalMap ((Fintype.card FQ - 1) / N) ((α : FQ) ^ N) (Algebra.trace Fq FQ) := by
  rfl

/-- The irreducible cyclic code `C(Q, N) ≤ (Fin ((Q - 1) / N) → Fq)` generated as the range of
`irrCyclicWord`. -/
noncomputable def irrCyclicCode (Fq FQ : Type*) [Field Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] (N : ℕ) (α : FQˣ) :
    TauCeti.LinearCode Fq (Fin ((Fintype.card FQ - 1) / N)) :=
  TauCeti.cyclicEvalCode ((Fintype.card FQ - 1) / N) ((α : FQ) ^ N) (Algebra.trace Fq FQ)

/-- Definitional expansion of `irrCyclicCode`. -/
theorem irrCyclicCode_def (Fq FQ : Type*) [Field Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] (N : ℕ) (α : FQˣ) :
    irrCyclicCode Fq FQ N α =
      TauCeti.cyclicEvalCode ((Fintype.card FQ - 1) / N) ((α : FQ) ^ N) (Algebra.trace Fq FQ) := by
  rfl

section CyclicCodeImplicit

variable {Fq FQ : Type*} [Field Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ]

/-- Order of a primitive element `α : FQˣ` is `Fintype.card FQ - 1`. -/
theorem IsPrimitiveElem.orderOf_eq {α : FQˣ} (hα : IsPrimitiveElem α) :
    orderOf α = Fintype.card FQ - 1 := by
  classical
  rw [← Fintype.card_units (α := FQ), ← Nat.card_eq_fintype_card, ← Nat.card_zpowers,
    (isPrimitiveElem_iff α).mp hα]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

/-- A primitive element `α` generates every unit `x : FQˣ` as a natural power `α ^ t`
with `t < Fintype.card FQ - 1`. -/
theorem IsPrimitiveElem.exists_pow_eq {α : FQˣ} (hα : IsPrimitiveElem α) (x : FQˣ) :
    ∃ t : ℕ, t < Fintype.card FQ - 1 ∧ α ^ t = x := by
  have hx : x ∈ Subgroup.zpowers α := (isPrimitiveElem_iff α).mp hα ▸ Subgroup.mem_top x
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hpos : (0 : ℤ) < (Fintype.card FQ - 1 : ℕ) := by
    have := Fintype.one_lt_card (α := FQ)
    omega
  have hnn := Int.emod_nonneg k hpos.ne'
  refine ⟨(k % ((Fintype.card FQ - 1 : ℕ) : ℤ)).toNat, ?_, ?_⟩
  · have hlt := Int.emod_lt_of_pos k hpos
    omega
  · rw [← zpow_natCast, Int.toNat_of_nonneg hnn, ← hα.orderOf_eq, zpow_mod_orderOf]
    exact hk

/-- `((α : FQ) ^ N)` has exact multiplicative order `(Fintype.card FQ - 1) / N` in `FQ` when
`α` is primitive and `N ∣ Fintype.card FQ - 1`. -/
theorem IsPrimitiveElem.isPrimitiveRoot_pow {α : FQˣ} (hα : IsPrimitiveElem α) {N : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) :
    IsPrimitiveRoot ((α : FQ) ^ N) ((Fintype.card FQ - 1) / N) := by
  have hord_u : orderOf (α ^ N) = (Fintype.card FQ - 1) / N := by
    rw [orderOf_pow, hα.orderOf_eq, Nat.gcd_eq_right hN]
  have hord_FQ : orderOf ((α : FQ) ^ N) = (Fintype.card FQ - 1) / N := by
    rw [← Units.val_pow_eq_pow_val, orderOf_units]
    exact hord_u
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [← hord_FQ, pow_orderOf_eq_one]
  · rw [← hord_FQ]
    exact orderOf_dvd_of_pow_eq_one hl

/-- Coordinate evaluation of `irrCyclicWord`. -/
@[simp, grind =]
theorem irrCyclicWord_apply (N : ℕ) (α : FQˣ) (β : FQ)
    (i : Fin ((Fintype.card FQ - 1) / N)) :
    irrCyclicWord Fq FQ N α β i = Algebra.trace Fq FQ (β * ((α : FQ) ^ N) ^ i.1) := by
  rw [irrCyclicWord_def, TauCeti.cyclicEvalMap_apply]

/-- Cyclic shift identity on `irrCyclicWord`: when `N ∣ Fintype.card FQ - 1`,
`cyclicShift (irrCyclicWord ... β) = irrCyclicWord ... (β * θ^(n - 1))`. -/
theorem cyclicShift_irrCyclicWord {N : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hN : N ∣ Fintype.card FQ - 1) (β : FQ) :
    TauCeti.cyclicShift Fq ((Fintype.card FQ - 1) / N) (irrCyclicWord Fq FQ N α β) =
      irrCyclicWord Fq FQ N α (β * ((α : FQ) ^ N) ^ ((Fintype.card FQ - 1) / N - 1)) := by
  have hn : NeZero ((Fintype.card FQ - 1) / N) := ⟨(pos_of_dvd_card_sub_one hN).2.ne'⟩
  have hpow : ((α : FQ) ^ N) ^ ((Fintype.card FQ - 1) / N) = 1 :=
    (hα.isPrimitiveRoot_pow hN).pow_eq_one
  rw [irrCyclicWord_def]
  exact TauCeti.cyclicShift_cyclicEvalMap hpow (Algebra.trace Fq FQ) β

/-- Inverse cyclic shift identity on `irrCyclicWord`: shifting backwards multiplies `β` by `θ`. -/
theorem cyclicShiftEquiv_symm_irrCyclicWord {N : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hN : N ∣ Fintype.card FQ - 1) (β : FQ) :
    (TauCeti.cyclicShiftEquiv Fq ((Fintype.card FQ - 1) / N)).symm (irrCyclicWord Fq FQ N α β) =
      irrCyclicWord Fq FQ N α (β * ((α : FQ) ^ N)) := by
  have hn : NeZero ((Fintype.card FQ - 1) / N) := ⟨(pos_of_dvd_card_sub_one hN).2.ne'⟩
  have hpow : ((α : FQ) ^ N) ^ ((Fintype.card FQ - 1) / N) = 1 :=
    (hα.isPrimitiveRoot_pow hN).pow_eq_one
  ext i
  rw [TauCeti.cyclicShiftEquiv_symm_apply, irrCyclicWord_apply, irrCyclicWord_apply,
    TauCeti.cyclicShiftPerm_apply_val]
  have hmod : ((α : FQ) ^ N) ^ (((i : ℕ) + 1) % ((Fintype.card FQ - 1) / N)) =
      ((α : FQ) ^ N) ^ ((i : ℕ) + 1) := by
    conv_rhs => rw [← Nat.div_add_mod ((i : ℕ) + 1) ((Fintype.card FQ - 1) / N)]
    rw [pow_add, pow_mul, hpow, one_pow, one_mul]
  rw [hmod, pow_succ', mul_assoc]

/-- Membership characterization for `irrCyclicCode`. -/
@[simp, grind =]
theorem mem_irrCyclicCode_iff {N : ℕ} {α : FQˣ}
    {v : Fin ((Fintype.card FQ - 1) / N) → Fq} :
    v ∈ irrCyclicCode Fq FQ N α ↔ ∃ β : FQ, irrCyclicWord Fq FQ N α β = v := by
  rw [irrCyclicCode_def, TauCeti.mem_cyclicEvalCode_iff, irrCyclicWord_def]

/-- `irrCyclicCode Fq FQ N α` is a cyclic code when `N ∣ Fintype.card FQ - 1`. -/
theorem isCyclicCode_irrCyclicCode {N : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hN : N ∣ Fintype.card FQ - 1) :
    TauCeti.IsCyclicCode (irrCyclicCode Fq FQ N α) := by
  have hn : NeZero ((Fintype.card FQ - 1) / N) := ⟨(pos_of_dvd_card_sub_one hN).2.ne'⟩
  have hpow : ((α : FQ) ^ N) ^ ((Fintype.card FQ - 1) / N) = 1 :=
    (hα.isPrimitiveRoot_pow hN).pow_eq_one
  rw [irrCyclicCode_def]
  exact TauCeti.isCyclicCode_cyclicEvalCode hpow (Algebra.trace Fq FQ)

section WithFintypeFq

variable [Fintype Fq]

/-- The intermediate field `Fq(θ)` has degree `k₀ = qOrderMod q n` over `Fq`. -/
theorem finrank_adjoin_pow_eq_qOrderMod {N : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hN : N ∣ Fintype.card FQ - 1) :
    Module.finrank Fq (IntermediateField.adjoin Fq ({((α : FQ) ^ N)} : Set FQ)) =
      qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) := by
  classical
  set n := (Fintype.card FQ - 1) / N
  set θ : FQ := (α : FQ) ^ N
  set K := IntermediateField.adjoin Fq ({θ} : Set FQ)
  have hprim : IsPrimitiveRoot θ n := hα.isPrimitiveRoot_pow hN
  have hpow : θ ^ n = 1 := hprim.pow_eq_one
  have hcop : Nat.Coprime (Fintype.card Fq) n := coprime_card_irrLen Fq FQ hN
  set k0 := qOrderMod (Fintype.card Fq) n
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hk0_pos : 0 < k0 := qOrderMod_pos Fq FQ hN
  let instFintypeK : Fintype K := Fintype.ofFinite K
  have : FiniteDimensional Fq K := Module.Finite.of_finite
  obtain ⟨hcardK, hd_pos⟩ := card_eq_pow_finrank Fq K
  set d := Module.finrank Fq K
  have hθK : θ ∈ K := IntermediateField.subset_adjoin Fq _ rfl
  let θK : K := ⟨θ, hθK⟩
  have hθK_pow : θK ^ (Fintype.card K - 1) = 1 := by
    apply FiniteField.pow_card_sub_one_eq_one
    intro h0
    have : θ = 0 := congrArg Subtype.val h0
    have hpow0 := hpow
    rw [this, zero_pow (pos_of_dvd_card_sub_one hN).2.ne'] at hpow0
    exact zero_ne_one hpow0
  have hθ_pow_K : θ ^ (Fintype.card Fq ^ d - 1) = 1 := by
    rw [← hcardK]
    exact congrArg Subtype.val hθK_pow
  have hn_dvd_d : n ∣ Fintype.card Fq ^ d - 1 := hprim.dvd_of_pow_eq_one _ hθ_pow_K
  have hk0_dvd_d : k0 ∣ d := by
    change qOrderMod (Fintype.card Fq) n ∣ d
    rw [qOrderMod_eq_orderOf hcop]
    refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow]
    have hmod : Fintype.card Fq ^ d ≡ 1 [MOD n] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow d _ (by omega))).mpr hn_dvd_d).symm
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have hmod_k0 : Fintype.card Fq ^ k0 ≡ 1 [MOD n] := pow_qOrderMod_modEq_one hcop
  have hn_dvd_k0 : n ∣ Fintype.card Fq ^ k0 - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow k0 _ (by omega))).mp hmod_k0.symm
  have hθ_fix : θ ^ (Fintype.card Fq ^ k0) = θ := by
    have hk0_pow : Fintype.card Fq ^ k0 = (Fintype.card Fq ^ k0 - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.one_le_pow k0 _ (by omega))).symm
    rw [hk0_pow, pow_succ, (hprim.pow_eq_one_iff_dvd _).mpr hn_dvd_k0, one_mul]
  obtain ⟨p, _⟩ := CharP.exists Fq
  have : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  have : CharP FQ p := charP_of_injective_algebraMap (algebraMap Fq FQ).injective p
  let instAlgZMod : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  have : FiniteDimensional (ZMod p) Fq := Module.Finite.of_finite
  set s := Module.finrank (ZMod p) Fq
  have hs : Fintype.card Fq = p ^ s := by
    simpa [ZMod.card] using (FiniteField.pow_finrank_eq_card p Fq).symm
  have hr_fix : ∀ m : ℕ, ∀ r : Fq, r ^ (Fintype.card Fq ^ m) = r := by
    intro m r
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
  have hq_ge : 2 ≤ Fintype.card Fq ^ k0 := Nat.one_lt_pow hk0_pos.ne' hq
  let L : IntermediateField Fq FQ :=
    { carrier := {x : FQ | x ^ (Fintype.card Fq ^ k0) = x}
      mul_mem' := fun {x y} hx hy ↦ by dsimp at hx hy ⊢; rw [mul_pow, hx, hy]
      add_mem' := fun {x y} hx hy ↦ by
        dsimp at hx hy ⊢
        rw [hs, ← pow_mul, add_pow_char_pow, pow_mul, ← hs, hx, hy]
      zero_mem' := by dsimp; exact zero_pow (by omega)
      one_mem' := by dsimp; exact one_pow _
      inv_mem' := fun {x} hx ↦ by dsimp at hx ⊢; rw [inv_pow, hx]
      algebraMap_mem' := fun r ↦ by
        dsimp
        rw [← map_pow, hr_fix k0 r] }
  have hKL : K ≤ L := IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hθ_fix
  have hK_fix : ∀ x : K, x ^ (Fintype.card Fq ^ k0) = x := fun x ↦ Subtype.ext (hKL x.2)
  let poly : K[X] := Polynomial.X ^ (Fintype.card Fq ^ k0) - Polynomial.X
  have hpoly_deg : poly.natDegree = Fintype.card Fq ^ k0 := by
    dsimp [poly]
    have hlt : (Polynomial.X : K[X]).natDegree <
        (Polynomial.X ^ (Fintype.card Fq ^ k0) : K[X]).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [hpoly_deg, Polynomial.natDegree_zero] at hdeg
    omega
  have hroots : (Finset.univ : Finset K) ⊆ poly.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
    simp [poly, hK_fix x]
  have hcard_le : Fintype.card K ≤ Fintype.card Fq ^ k0 := by
    calc
      Fintype.card K = (Finset.univ : Finset K).card := (Finset.card_univ).symm
      _ ≤ poly.roots.toFinset.card := Finset.card_le_card hroots
      _ ≤ poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ poly.natDegree := Polynomial.card_roots' poly
      _ = Fintype.card Fq ^ k0 := hpoly_deg
  rw [hcardK] at hcard_le
  have hd_le_k0 : d ≤ k0 := (Nat.pow_le_pow_iff_right hq).mp hcard_le
  have hk0_le_d : k0 ≤ d := Nat.le_of_dvd hd_pos hk0_dvd_d
  exact le_antisymm hd_le_k0 hk0_le_d

/-- The dimension of `irrCyclicCode Fq FQ N α` over `Fq` equals `k₀ = qOrderMod q n`. -/
theorem finrank_irrCyclicCode {N : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hN : N ∣ Fintype.card FQ - 1) :
    Module.finrank Fq (irrCyclicCode Fq FQ N α) =
      qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) := by
  have hn : NeZero ((Fintype.card FQ - 1) / N) := ⟨(pos_of_dvd_card_sub_one hN).2.ne'⟩
  have hpow : ((α : FQ) ^ N) ^ ((Fintype.card FQ - 1) / N) = 1 :=
    (hα.isPrimitiveRoot_pow hN).pow_eq_one
  have : FiniteDimensional Fq FQ := Module.Finite.of_finite
  have : Algebra.IsSeparable Fq FQ := inferInstance
  rw [irrCyclicCode_def, TauCeti.finrank_cyclicEvalCode hpow (Algebra.trace_ne_zero Fq FQ),
    ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ((α : FQ) ^ N)),
    finrank_adjoin_pow_eq_qOrderMod hα hN]

/-- When `qOrderMod = Module.finrank Fq FQ`, `irrCyclicWord Fq FQ N α` is injective. -/
theorem irrCyclicWord_injective_of_qOrderMod_eq_finrank {N : ℕ} {α : FQˣ}
    (hα : IsPrimitiveElem α) (hN : N ∣ Fintype.card FQ - 1)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ) :
    Function.Injective (irrCyclicWord Fq FQ N α) := by
  have : FiniteDimensional Fq FQ := Module.Finite.of_finite
  have : Algebra.IsSeparable Fq FQ := inferInstance
  have hn : NeZero ((Fintype.card FQ - 1) / N) := ⟨(pos_of_dvd_card_sub_one hN).2.ne'⟩
  have hpow : ((α : FQ) ^ N) ^ ((Fintype.card FQ - 1) / N) = 1 :=
    (hα.isPrimitiveRoot_pow hN).pow_eq_one
  have hadj : IntermediateField.adjoin Fq ({((α : FQ) ^ N)} : Set FQ) = ⊤ := by
    have : FiniteDimensional Fq (IntermediateField.adjoin Fq ({((α : FQ) ^ N)} : Set FQ)) :=
      Module.Finite.of_finite
    have hsub : (IntermediateField.adjoin Fq ({((α : FQ) ^ N)} : Set FQ)).toSubmodule = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      change Module.finrank Fq (IntermediateField.adjoin Fq ({((α : FQ) ^ N)} : Set FQ)) =
        Module.finrank Fq FQ
      rw [finrank_adjoin_pow_eq_qOrderMod hα hN, hk0]
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    exact (Submodule.eq_top_iff'.mp hsub x : _)
  rw [irrCyclicWord_def]
  exact TauCeti.cyclicEvalMap_trace_injective hpow hadj

end WithFintypeFq

end CyclicCodeImplicit

end CyclicCodeDefs

end IrreducibleCyclicCode

/-! ### Cyclotomic classes `C_i^{(k, Q)}` and Gaussian periods `η_i^{(k, Q)}` -/

section CyclotomicAndPeriods

/-- The `i`-th cyclotomic class `C_i^{(k, Q)} = α^i ⟨α^k⟩` in `FQ` as a `Finset FQ`. -/
def cyclotomicClass (FQ : Type*) [Field FQ] [Fintype FQ] [DecidableEq FQ]
    (k : ℕ) (α : FQˣ) (i : ℕ) : Finset FQ :=
  (Finset.range ((Fintype.card FQ - 1) / k)).image fun t ↦ (α : FQ) ^ (i + k * t)

/-- Gaussian period `η_i^{(k, Q)} = ∑ x ∈ C_i^{(k, Q)}, χ_1(x)` where `χ_1 = traceAddChar p FQ`. -/
noncomputable def gaussianPeriod (p : ℕ) [NeZero p] (FQ : Type*) [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] (k : ℕ) (α : FQˣ) (i : ℕ) : ℂ :=
  ∑ x ∈ cyclotomicClass FQ k α i, FiniteField.traceAddChar p FQ x

/-- Definitional expansion of `gaussianPeriod`. -/
theorem gaussianPeriod_def (p : ℕ) [NeZero p] (FQ : Type*) [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] (k : ℕ) (α : FQˣ) (i : ℕ) :
    gaussianPeriod p FQ k α i =
      ∑ x ∈ cyclotomicClass FQ k α i, FiniteField.traceAddChar p FQ x := by rfl

section CyclotomicImplicit

variable {FQ : Type*} [Field FQ] [Fintype FQ] [DecidableEq FQ]

/-- Definitional expansion of `cyclotomicClass`. -/
theorem cyclotomicClass_def (k : ℕ) (α : FQˣ) (i : ℕ) :
    cyclotomicClass FQ k α i =
      (Finset.range ((Fintype.card FQ - 1) / k)).image fun t ↦ (α : FQ) ^ (i + k * t) := by rfl

/-- Membership characterization for `cyclotomicClass` when `α` is primitive and
`k ∣ Fintype.card FQ - 1`. -/
theorem mem_cyclotomicClass_iff {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk : k ∣ Fintype.card FQ - 1) {i : ℕ} {x : FQ} :
    x ∈ cyclotomicClass FQ k α i ↔ ∃ t : ℕ, x = (α : FQ) ^ (i + k * t) := by
  have hdpos : 0 < (Fintype.card FQ - 1) / k := (pos_of_dvd_card_sub_one hk).2
  have hQ1 : k * ((Fintype.card FQ - 1) / k) = Fintype.card FQ - 1 := Nat.mul_div_cancel' hk
  have hpow : (α : FQ) ^ (Fintype.card FQ - 1) = 1 := by
    rw [← hα.orderOf_eq, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  rw [cyclotomicClass_def, Finset.mem_image]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    set d := (Fintype.card FQ - 1) / k
    refine ⟨t % d, Finset.mem_range.mpr (Nat.mod_lt _ hdpos), ?_⟩
    have hexp : i + k * t = (i + k * (t % d)) + (k * d) * (t / d) := by
      calc
        i + k * t = i + k * (d * (t / d) + t % d) := by rw [Nat.div_add_mod]
        _ = (i + k * (t % d)) + (k * d) * (t / d) := by ring
    conv_rhs => rw [hexp, pow_add, pow_mul, hQ1, hpow, one_pow, mul_one]

/-- Shifting the index of `cyclotomicClass` by a multiple of `k` preserves it when
`α` is primitive and `k ∣ Fintype.card FQ - 1`. -/
theorem cyclotomicClass_mod {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk : k ∣ Fintype.card FQ - 1) (i : ℕ) :
    cyclotomicClass FQ k α (i % k) = cyclotomicClass FQ k α i := by
  have hdpos : 0 < (Fintype.card FQ - 1) / k := (pos_of_dvd_card_sub_one hk).2
  have hQ1 : k * ((Fintype.card FQ - 1) / k) = Fintype.card FQ - 1 := Nat.mul_div_cancel' hk
  have hpow : (α : FQ) ^ (Fintype.card FQ - 1) = 1 := by
    rw [← hα.orderOf_eq, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  set d := (Fintype.card FQ - 1) / k
  ext x
  simp only [mem_cyclotomicClass_iff hα hk]
  constructor
  · rintro ⟨t, rfl⟩
    let m := (i / k) % d
    have hm : (i / k) % d < d := Nat.mod_lt _ hdpos
    refine ⟨t + (d - m), ?_⟩
    have hdm : i / k + (d - m) = d * (i / k / d + 1) := by
      have hdiv := Nat.div_add_mod (i / k) d
      dsimp [m] at *
      rw [Nat.mul_add_one]
      omega
    have hexp : i + k * (t + (d - m)) =
        (i % k + k * t) + (k * d) * (i / k / d + 1) := by
      calc
        i + k * (t + (d - m)) = (k * (i / k) + i % k) + k * (t + (d - m)) := by
          rw [Nat.div_add_mod]
        _ = (i % k + k * t) + k * (i / k + (d - m)) := by ring
        _ = (i % k + k * t) + k * (d * (i / k / d + 1)) := by rw [hdm]
        _ = (i % k + k * t) + (k * d) * (i / k / d + 1) := by ring
    conv_rhs => rw [hexp, pow_add, pow_mul, hQ1, hpow, one_pow, mul_one]
  · rintro ⟨t, rfl⟩
    refine ⟨i / k + t, ?_⟩
    have hexp : i % k + k * (i / k + t) = i + k * t := by
      calc
        i % k + k * (i / k + t) = (k * (i / k) + i % k) + k * t := by ring
        _ = i + k * t := by rw [Nat.div_add_mod]
    rw [hexp]

/-- Cardinality of `cyclotomicClass FQ k α i` is `(Fintype.card FQ - 1) / k`. -/
theorem card_cyclotomicClass {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk : k ∣ Fintype.card FQ - 1) (i : ℕ) :
    (cyclotomicClass FQ k α i).card = (Fintype.card FQ - 1) / k := by
  rw [cyclotomicClass_def, Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
  have hpow_u : α ^ (i + k * t₁) = α ^ (i + k * t₂) := Units.ext (by simpa using heq)
  have hcancel : α ^ (k * t₁) = α ^ (k * t₂) := by
    rw [pow_add, pow_add] at hpow_u
    exact mul_left_cancel hpow_u
  have hord : orderOf (α ^ k) = (Fintype.card FQ - 1) / k := by
    rw [orderOf_pow, hα.orderOf_eq, Nat.gcd_eq_right hk]
  rw [pow_mul, pow_mul] at hcancel
  have hmod : t₁ ≡ t₂ [MOD orderOf (α ^ k)] := pow_eq_pow_iff_modEq.mp hcancel
  rw [hord] at hmod
  exact hmod.eq_of_lt_of_lt ht₁ ht₂

/-- Two cyclotomic classes `i, j < k` are disjoint whenever `i ≠ j`. -/
theorem disjoint_cyclotomicClass {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk : k ∣ Fintype.card FQ - 1) {i j : ℕ} (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    Disjoint (cyclotomicClass FQ k α i) (cyclotomicClass FQ k α j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_cyclotomicClass_iff hα hk] at hxi hxj
  rcases hxi with ⟨t₁, rfl⟩
  rcases hxj with ⟨t₂, heq⟩
  have hpow_u : α ^ (i + k * t₁) = α ^ (j + k * t₂) := Units.ext (by simpa using heq)
  have hmod : i + k * t₁ ≡ j + k * t₂ [MOD orderOf α] := pow_eq_pow_iff_modEq.mp hpow_u
  rw [hα.orderOf_eq] at hmod
  have hmod_k : i + k * t₁ ≡ j + k * t₂ [MOD k] := hmod.of_dvd hk
  have hi' : (i + k * t₁) % k = i := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have hj' : (j + k * t₂) % k = j := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  rw [Nat.ModEq, hi', hj'] at hmod_k
  exact hne hmod_k

/-- Partition of `FQ \ {0}` into the `k` cyclotomic classes `C_i^{(k, Q)}`. -/
theorem biUnion_cyclotomicClass_eq_erase_zero {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk : k ∣ Fintype.card FQ - 1) :
    (Finset.range k).biUnion (cyclotomicClass FQ k α) = Finset.univ.erase 0 := by
  have hkpos : 0 < k := (pos_of_dvd_card_sub_one hk).1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨i, _, hxi⟩
    rw [mem_cyclotomicClass_iff hα hk] at hxi
    rcases hxi with ⟨t, rfl⟩
    exact pow_ne_zero _ α.ne_zero
  · intro hx0
    let ux : FQˣ := Units.mk0 x hx0
    obtain ⟨e, _, he⟩ := hα.exists_pow_eq ux
    refine ⟨e % k, Nat.mod_lt e hkpos, ?_⟩
    rw [mem_cyclotomicClass_iff hα hk]
    refine ⟨e / k, ?_⟩
    have hx : (ux : FQ) = x := rfl
    rw [← hx, ← he, Units.val_pow_eq_pow_val, Nat.mod_add_div]

/-- Periodicity of `gaussianPeriod` modulo `k`. -/
theorem gaussianPeriod_mod (p : ℕ) [NeZero p] [CharP FQ p] {k : ℕ} {α : FQˣ}
    (hα : IsPrimitiveElem α) (hk : k ∣ Fintype.card FQ - 1) (i : ℕ) :
    gaussianPeriod p FQ k α (i % k) = gaussianPeriod p FQ k α i := by
  rw [gaussianPeriod_def, gaussianPeriod_def, cyclotomicClass_mod hα hk]

end CyclotomicImplicit

end CyclotomicAndPeriods

/-! ### Nonzero linear combination classes `U(b, i, N₁)` and $b$-symbol support `I_b(x)` -/

section USetAndSupport

/-- The set `U(b, i, k)` of nonzero tuples `(u_1, ..., u_b) ∈ Fq^b \ {0}` whose linear
combination `∑ u_r θ^{r-1}` (`θ = α ^ N`) lies in `C_i^{(k, Q)}`. -/
def uSet (Fq FQ : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [Algebra Fq FQ] (N : ℕ) (α : FQˣ) (b i k : ℕ) : Finset (Fin b → Fq) :=
  Finset.univ.filter fun u ↦
    u ≠ 0 ∧ (∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1) ∈
      cyclotomicClass FQ k α i

/-- Definitional expansion of `uSet`. -/
theorem uSet_def (Fq FQ : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] (N : ℕ) (α : FQˣ) (b i k : ℕ) :
    uSet Fq FQ N α b i k = Finset.univ.filter fun u ↦
      u ≠ 0 ∧ (∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1) ∈
        cyclotomicClass FQ k α i := by rfl

/-- Membership characterization for `uSet`. -/
@[simp, grind =]
theorem mem_uSet_iff {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N : ℕ} {α : FQˣ} {b i k : ℕ}
    {u : Fin b → Fq} :
    u ∈ uSet Fq FQ N α b i k ↔
      u ≠ 0 ∧ (∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1) ∈
        cyclotomicClass FQ k α i := by
  rw [uSet_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- The $b$-symbol coordinate support `I_b(x) = ⋃_{j=0}^{b-1} supp(τ^j(x))` of a word
`x : Fin n → α`. -/
def bSymbolSupport (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (x : Fin n → α) :
    Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    ∃ j : Fin b, x (((TauCeti.cyclicShiftPerm n).symm ^ j.1) i) ≠ 0

/-- Definitional expansion of `bSymbolSupport`. -/
theorem bSymbolSupport_def (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (x : Fin n → α) :
    bSymbolSupport b x = Finset.univ.filter fun i : Fin n ↦
      ∃ j : Fin b, x (((TauCeti.cyclicShiftPerm n).symm ^ j.1) i) ≠ 0 := by rfl

/-- Membership characterization for `bSymbolSupport`. -/
@[simp, grind =]
theorem mem_bSymbolSupport {b n : ℕ} {α : Type*} [Zero α] [DecidableEq α] {x : Fin n → α}
    {i : Fin n} :
    i ∈ bSymbolSupport b x ↔
      ∃ j : Fin b, x (((TauCeti.cyclicShiftPerm n).symm ^ j.1) i) ≠ 0 := by
  rw [bSymbolSupport_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Over a semiring `R`, `i ∈ bSymbolSupport b x ↔ ∃ j : Fin b, ((cyclicShift R n) ^ j.1) x i ≠ 0`.
-/
theorem mem_bSymbolSupport_iff_cyclicShift {b n : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    {x : Fin n → R} {i : Fin n} :
    i ∈ bSymbolSupport b x ↔
      ∃ j : Fin b, ((TauCeti.cyclicShift R n) ^ j.1) x i ≠ 0 := by
  rw [mem_bSymbolSupport]
  refine exists_congr fun j ↦ ?_
  have hpow : ((TauCeti.cyclicShift R n) ^ j.1) x i =
      x (((TauCeti.cyclicShiftPerm n).symm ^ j.1) i) := by
    induction j.1 generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, TauCeti.cyclicShift_apply, ih,
        ← Equiv.Perm.mul_apply, ← pow_succ]
  rw [hpow]

/-- The cardinality of `bSymbolSupport b x` equals `TauCeti.bSymbolWeight b x`. -/
theorem card_bSymbolSupport_eq_bSymbolWeight (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin n → α) :
    (bSymbolSupport b x).card = TauCeti.bSymbolWeight b x := by
  rw [TauCeti.bSymbolWeight_def, hammingNorm]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have h1 : bSymbolSupport 0 x = ∅ := by
      ext i; simp [mem_bSymbolSupport]
    have h2 : (Finset.univ.filter fun i : Fin n ↦ TauCeti.bSymbolRead 0 n x i ≠ 0) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.notMem_empty,
        iff_false, not_not]
      ext j
      exact Fin.elim0 j
    rw [h1, h2]
  · let σ : Fin n ≃ Fin n := (TauCeti.cyclicShiftPerm n) ^ (b - 1)
    have hsymmPow : ∀ m : ℕ, ((TauCeti.cyclicShiftPerm n).symm ^ m : Equiv.Perm (Fin n)) =
        (TauCeti.cyclicShiftPerm n) ^ (-(m : ℤ)) := fun m ↦ by
      rw [← Equiv.Perm.inv_def, inv_pow, ← zpow_natCast, ← zpow_neg]
    refine Finset.card_bij (fun i _ ↦ (σ.symm i)) ?_ (fun _ _ _ _ h ↦ σ.symm.injective h) ?_
    · intro i hi
      rw [mem_bSymbolSupport] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      intro hread
      rcases hi with ⟨j, hj⟩
      have hidx : ((TauCeti.cyclicShiftPerm n) ^ (b - 1 - j.1)) (σ.symm i) =
          ((TauCeti.cyclicShiftPerm n).symm ^ j.1) i := by
        dsimp [σ]
        rw [← Equiv.Perm.inv_def, hsymmPow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
          ← Equiv.Perm.mul_apply, ← zpow_add]
        congr 2
        omega
      have hcoord := congrFun hread ⟨b - 1 - j.1, by omega⟩
      rw [TauCeti.bSymbolRead_apply, hidx] at hcoord
      exact hj hcoord
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hk
      refine ⟨σ k, ?_, Equiv.symm_apply_apply σ k⟩
      rw [mem_bSymbolSupport]
      by_contra hnone
      push Not at hnone
      apply hk
      ext j
      rw [TauCeti.bSymbolRead_apply, Pi.zero_apply]
      have hidx : ((TauCeti.cyclicShiftPerm n) ^ j.1) k =
          ((TauCeti.cyclicShiftPerm n).symm ^ (b - 1 - j.1)) (σ k) := by
        dsimp [σ]
        rw [hsymmPow, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
        congr 2
        omega
      rw [hidx]
      exact hnone ⟨b - 1 - j.1, by omega⟩

end USetAndSupport

end Papers.arxiv_2203_11567
