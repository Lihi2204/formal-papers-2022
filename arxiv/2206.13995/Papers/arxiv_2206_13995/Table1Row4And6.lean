module

public import Papers.arxiv_2206_13995.EAQECC
public import Papers.arxiv_2206_13995.BallVilarCodes

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Table 1 MDS EAQEC Code Constructions (Rows 4, 6, and 9)

This module formalizes Rows 4, 6, and 9 of Table 1 in Hao Chen, "New MDS Entanglement-Assisted
Quantum Codes from MDS Hermitian Self-Orthogonal Codes" (`arXiv:2206.13995v1`), under standard
Lean axioms:

1. **Table 1, Row 4** (`table1_row4`, `table1_row4_exact`, `main.tex:252`): truncated GRS codes
   of length `n = q ^ 2 - s` (`s ≤ q - 2`, `1 ≤ k ≤ q - s - 1`, `h ≤ k`, and the verbatim parameter
   subrange `s ≤ q / 2 - 1`, `q / 2 ≤ k ≤ q - s - 1`).
2. **Table 1, Row 6** (`table1_row6`, `main.tex:254`): GRS codes of length `n = 2 * t * (q - 1)`
   (`8 ∣ q + 1`, `Odd t`, `t ∣ q + 1`, `1 ≤ k ≤ 6 * t - 2`, `h ≤ k`).
3. **Table 1, Row 9** (`table1_row9`, `main.tex:258`): arbitrary-length MDS codes `C` (`1 ≤ k`,
   `2 * k ≤ n`, `l ≤ hermitianHullDim q hq C`) yielding `[[n, n - k - l, k + 1, k - l]]_q` MDS
   EAQEC codes (extending Corollary 3.7 from GRS codes to any MDS linear code, including length
   `q ^ 2 + 1`).

## Source correspondence

* `main.tex`:
  * Section 3, Table 1, Row 4 (line 252) -> `table1_row4`, `table1_row4_exact`.
  * Section 3, Table 1, Row 6 (line 254) -> `table1_row6`.
  * Section 3, Table 1, Row 9 (line 258) -> `table1_row9`.
-/

namespace Papers.arxiv_2206_13995

public section

noncomputable section

open Polynomial
open scoped Matrix

/-! ### 1. Shared finite-field and GRS-to-EAQEC helpers -/

section Helpers

private lemma sq_sub_one_eq {q : ℕ} (hq : 1 ≤ q) : q ^ 2 - 1 = (q + 1) * (q - 1) := by
  zify [hq, show 1 ≤ q ^ 2 by nlinarith]; ring

private lemma eaqecc_of_hermitianSO_mds {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {q n k h : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) {code : TauCeti.LinearCode F (Fin n)}
    (hso : code.IsHermitianSelfOrthogonal q hq) (hmds : TauCeti.IsMDS code)
    (hfin : Module.finrank F code = k) (hk_lt : k < n) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin n → fixedSubfield q hq) × (Fin n → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = n - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h := by
  have hbot : code ≠ ⊥ := ((TauCeti.isMDS_def code).mp hmds).1
  have htop : code ≠ ⊤ := fun h1 ↦ by
    have := hfin; rw [h1, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  have hdual_dist : ((code.hermitianDual q hq : Set (Fin n → F))).hammingMinDist = k + 1 := by
    rw [hammingMinDist_hermitianDual,
      ((TauCeti.isMDS_iff_isMDS_euclideanDual hbot htop).mp hmds).hammingMinDist_eq,
      Fintype.card_fin]
    have := Submodule.finrank_add_finrank_euclideanDual code; rw [hfin, Fintype.card_fin] at this
    omega
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ :=
    corollary_3_1_mds hq hq3 hso hmds htop (h := h) (by rw [hfin]; exact hh)
  refine ⟨S, hS1, ?_, ?_, ?_⟩ <;> [rwa [Fintype.card_fin, hfin] at hS2;
    rwa [hdual_dist] at hS3; rwa [hfin] at hS4]

private lemma grs_eaqecc_mds {F : Type*} [Field F] [Finite F] [DecidableEq F] {q n k h : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) {α : Fin n → F} (hα : Function.Injective α)
    (v : Fin n → Fˣ) (hk1 : 1 ≤ k) (hk_lt : k < n) (hh : h ≤ k)
    (hso : (TauCeti.grsCode α v k).IsHermitianSelfOrthogonal q hq) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin n → fixedSubfield q hq) × (Fin n → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = n - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h :=
  have hk_le : k ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  eaqecc_of_hermitianSO_mds hq hq3 hso (TauCeti.isMDS_grsCode hα v hk1 hk_le)
    (TauCeti.finrank_grsCode hα v hk_le) hk_lt hh

private lemma exists_unit_orderOf_eq {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd : d ∣ Nat.card Fˣ) : ∃ β : Fˣ, orderOf β = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ); obtain ⟨k, hk⟩ := hd
  have hcard_pos : 0 < Nat.card Fˣ := Nat.card_pos
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk; omega
  exact ⟨g ^ k, by rw [orderOf_pow' g hk0, hg, hk, Nat.gcd_eq_right (dvd_mul_left k d),
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]⟩

private lemma sum_fin_pow_eq_zero {F : Type*} [Field F] {γ : F} {n : ℕ}
    (hγn : γ ^ n = 1) (hγ1 : γ ≠ 1) : ∑ i : Fin n, γ ^ i.1 = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := geom_sum_mul γ n; rw [hγn, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hγ1)

end Helpers

/-! ### 2. Table 1, Row 4 -/

section Table1Row4

/-- **Table 1, Row 4** (generalized range): for a finite field `F` of cardinality `q ^ 2` (`q ≥ 3`),
any `s ≤ q - 2`, `1 ≤ k ≤ q - s - 1`, and `h ≤ k`, there exists an MDS EAQEC
`[[q ^ 2 - s, q ^ 2 - s - k - h, k + 1, k - h]]_q` code over `fixedSubfield q hq`.
This strictly generalizes Table 1 Row 4 (`main.tex:252`, `0 ≤ s ≤ q / 2 - 1`,
`q / 2 ≤ k ≤ q - s - 1`). -/
theorem table1_row4 {F : Type*} [Field F] [Finite F] [DecidableEq F] {q s k h : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) (hs : s ≤ q - 2) (hk1 : 1 ≤ k)
    (hkq : k ≤ q - s - 1) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin (q ^ 2 - s) → fixedSubfield q hq) × (Fin (q ^ 2 - s) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = q ^ 2 - s - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = q ^ 2 := (Nat.card_eq_fintype_card (α := F)).symm.trans hq
  have hs_q : s ≤ q := by omega
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (n := s) (s := (Finset.univ : Finset F))
    (by rw [Finset.card_univ, hcard]; nlinarith)
  let Sset : Finset F := Finset.univ \ T; let n : ℕ := q ^ 2 - s
  let e : Sset ≃ Fin n := Fintype.equivFinOfCardEq <| by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
      hcard, hT]
  let α : Fin n → F := fun i ↦ (e.symm i : F)
  have hα : Function.Injective α := Subtype.coe_injective.comp e.symm.injective
  let v : Fin n → Fˣ := fun i ↦ Units.mk0 (∏ a ∈ T, (α i - a)) <|
    Finset.prod_ne_zero_iff.mpr fun a ha hsub ↦ (Finset.mem_sdiff.mp (e.symm i).2).2
      (sub_eq_zero.mp (show (e.symm i : F) - a = 0 from hsub) ▸ ha)
  let P : F[X] := ∏ a ∈ T, (X - C a) ^ (q + 1)
  have hP_eval : ∀ x : F, P.eval x = ∏ a ∈ T, (x - a) ^ (q + 1) := fun x ↦ by
    simp [P, Polynomial.eval_prod]
  have hP_deg : P.natDegree ≤ s * (q + 1) := (Polynomial.natDegree_prod_le T _).trans <|
    (Finset.sum_le_sum fun _ _ ↦ (Polynomial.natDegree_pow_le).trans
      (by rw [Polynomial.natDegree_X_sub_C, mul_one])).trans
      (by rw [Finset.sum_const, hT, smul_eq_mul])
  have hso : (TauCeti.grsCode α v k).IsHermitianSelfOrthogonal q hq := by
    rw [grsCode_isHermitianSelfOrthogonal_iff]
    intro a b ha hb
    let R : F[X] := P * X ^ (b * q + a)
    have hR_deg : R.natDegree < q ^ 2 - 1 := by
      have h1 : R.natDegree ≤ s * (q + 1) + (b * q + a) :=
        (Polynomial.natDegree_mul_le).trans (add_le_add hP_deg (by simp))
      have h2 : b * q + a ≤ (q - s - 2) * (q + 1) := by
        have := add_le_add (Nat.mul_le_mul_right q (by omega : b ≤ q - s - 2))
          (by omega : a ≤ q - s - 2); linarith
      have h3 : (q - 2) * (q + 1) < q ^ 2 - 1 := by
        zify [show 2 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; nlinarith
      have h4 : s * (q + 1) + (q - s - 2) * (q + 1) = (q - 2) * (q + 1) := by
        rw [← add_mul, show s + (q - s - 2) = q - 2 by omega]
      omega
    have hsum : ∑ i : Fin n, (v i : F) ^ (q + 1) * α i ^ (b * q + a) = ∑ x : F, R.eval x := by
      have h1 : ∑ i : Fin n, (v i : F) ^ (q + 1) * α i ^ (b * q + a) =
          ∑ x ∈ Sset, P.eval x * x ^ (b * q + a) := by
        rw [← Finset.sum_coe_sort Sset]
        exact Fintype.sum_equiv e.symm _ _ fun i ↦ by simp [v, α, hP_eval, Finset.prod_pow]
      have hT0 : ∑ x ∈ T, R.eval x = 0 := Finset.sum_eq_zero fun x hx ↦ by
        have hPx : P.eval x = 0 := by rw [hP_eval]; exact Finset.prod_eq_zero hx (by simp)
        simp [R, hPx]
      rw [h1, ← Finset.sum_sdiff (Finset.subset_univ T), hT0, add_zero]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [R]
    rw [hsum]
    simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_rfl : R.natDegree ≤ _))]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← Finset.mul_sum,
      sum_pow_eq_zero_of_lt hq (by have := Finset.mem_range.mp hj; omega), mul_zero]
  have hk_lt : k < n := by
    have : 3 * q ≤ q ^ 2 := by nlinarith
    dsimp [n]; omega
  exact grs_eaqecc_mds hq hq3 hα v hk1 hk_lt hh hso

/-- **Table 1, Row 4** (`main.tex:252`, verbatim parameter range): for a finite field `F` of
cardinality `q ^ 2` (`q ≥ 3`), `s ≤ q / 2 - 1`, `q / 2 ≤ k ≤ q - s - 1`, and `h ≤ k`, there exists
an MDS EAQEC `[[q ^ 2 - s, q ^ 2 - s - k - h, k + 1, k - h]]_q` code over `fixedSubfield q hq`. -/
theorem table1_row4_exact {F : Type*} [Field F] [Finite F] [DecidableEq F] {q s k h : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) (hs : s ≤ q / 2 - 1) (hk_lo : q / 2 ≤ k)
    (hk_hi : k ≤ q - s - 1) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin (q ^ 2 - s) → fixedSubfield q hq) × (Fin (q ^ 2 - s) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = q ^ 2 - s - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h :=
  table1_row4 hq hq3 (Nat.le_trans hs (by omega)) (by omega) hk_hi hh

end Table1Row4

/-! ### 3. Table 1, Row 6 -/

section Table1Row6

private lemma not_dvd_row6_exp {q t k₀ a b : ℕ} (hk₀ : 1 ≤ k₀) (ht1 : 1 ≤ t)
    (hq_eq : q + 1 = 8 * k₀ * t) (ha : a ≤ 6 * t - 3) (hb : b ≤ 6 * t - 3) :
    ¬ (2 * t * (q - 1) ∣ 4 * t + a + (2 * t + b) * q) := by
  intro hdvd
  have hq7 : 7 ≤ q := by nlinarith
  have hdvd_z : (2 * (t : ℤ) * (q - 1)) ∣ (4 * t + a + (2 * t + b) * q : ℤ) := by
    have h1 := Int.ofNat_dvd.mpr hdvd; push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at h1; exact h1
  have hq_z : (q : ℤ) = 8 * k₀ * t - 1 := by zify at hq_eq; linarith
  have h2t_dvd : (2 * (t : ℤ)) ∣ (4 * t + a + (2 * t + b) * q : ℤ) :=
    dvd_trans (dvd_mul_right _ _) hdvd_z
  rw [show (4 * t + a + (2 * t + b) * q : ℤ) = 2 * t * (2 + q + 4 * k₀ * b) + (a - b) by
    rw [hq_z]; ring] at h2t_dvd
  obtain ⟨d, hd⟩ := (Int.dvd_add_right (dvd_mul_right _ _)).mp h2t_dvd
  have ha_z : (a : ℤ) ≤ 6 * t - 3 := by zify [show 3 ≤ 6 * t by omega] at ha; exact ha
  have hb_z : (b : ℤ) ≤ 6 * t - 3 := by zify [show 3 ≤ 6 * t by omega] at hb; exact hb
  have ht_z : (1 : ℤ) ≤ t := by exact_mod_cast ht1
  have hk0_z : (1 : ℤ) ≤ k₀ := by exact_mod_cast hk₀
  have hd_bd : -2 ≤ d ∧ d ≤ 2 := by
    have : -(6 * (t : ℤ) - 3) ≤ 2 * t * d := by linarith
    have : 2 * (t : ℤ) * d ≤ 6 * t - 3 := by linarith
    refine ⟨?_, ?_⟩ <;> nlinarith
  have hE_eq : (4 * t + a + (2 * t + b) * q : ℤ) =
      2 * (t : ℤ) * ((q - 1) + (4 * k₀ * b + 3 + d)) := by
    have hq_sub : (q : ℤ) + 1 = 2 * t * (4 * k₀) := by rw [hq_z]; ring
    linear_combination hd + b * hq_sub
  rw [hE_eq] at hdvd_z
  have hdvd_q1 : ((q : ℤ) - 1) ∣ 4 * (k₀ : ℤ) * b + 3 + d :=
    (Int.dvd_add_right dvd_rfl).mp
      ((mul_dvd_mul_iff_left (show (2 * (t : ℤ)) ≠ 0 by positivity)).mp hdvd_z)
  set m : ℤ := 4 * k₀ * t - 1
  have hm_pos : 0 < m := by dsimp [m]; nlinarith
  have hq1_even : (q : ℤ) - 1 = 2 * m := by rw [hq_z]; dsimp [m]; ring
  have hmod2 : ∀ k : ℤ, ¬ ((2 : ℤ) ∣ 2 * k + 1) := fun k ⟨c, hc⟩ ↦ by omega
  rcases show d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 by omega with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c, hc⟩ := hdvd_q1; exact hmod2 (2 * k₀ * b) ⟨m * c, by rw [hq1_even] at hc; linarith⟩
  · rw [hq1_even, show 4 * (k₀ : ℤ) * b + 3 + -1 = 2 * (2 * k₀ * b + 1) by ring] at hdvd_q1
    obtain ⟨c, hc⟩ := (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd_q1
    have hb_ge : 2 * (t : ℤ) ≤ b := by linarith
    have hlb : m < 2 * k₀ * b + 1 := by dsimp [m]; nlinarith
    have hub : 2 * k₀ * b + 1 < 3 * m := by dsimp [m]; nlinarith
    have hc_eq : c = 2 := by
      by_contra; rcases show c ≤ 1 ∨ 3 ≤ c by omega with h | h <;>
        [have := Int.mul_le_mul_of_nonneg_left h hm_pos.le;
         have := Int.mul_le_mul_of_nonneg_left h hm_pos.le] <;> linarith
    exact hmod2 (k₀ * b) ⟨m, by rw [hc_eq] at hc; linarith⟩
  · obtain ⟨c, hc⟩ := hdvd_q1
    exact hmod2 (2 * k₀ * b + 1) ⟨m * c, by rw [hq1_even] at hc; linarith⟩
  · rw [hq1_even, show 4 * (k₀ : ℤ) * b + 3 + 1 = 2 * (2 * k₀ * b + 2) by ring] at hdvd_q1
    obtain ⟨c, hc⟩ := (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd_q1
    have hb_le : (b : ℤ) ≤ 4 * t - 3 := by linarith
    have hpos : 0 < 2 * (k₀ : ℤ) * b + 2 := by nlinarith
    have hub : 2 * (k₀ : ℤ) * b + 2 < 2 * m := by dsimp [m]; nlinarith
    have hc_eq : c = 1 := by
      by_contra; rcases show c ≤ 0 ∨ 2 ≤ c by omega with h | h <;>
        [have := Int.mul_nonpos_of_nonneg_of_nonpos hm_pos.le h;
         have := Int.mul_le_mul_of_nonneg_left h hm_pos.le] <;> linarith
    rw [hc_eq, mul_one] at hc
    exact hmod2 (2 * k₀ * t - 1) ⟨k₀ * b + 1, by dsimp [m] at hc; linarith⟩
  · obtain ⟨c, hc⟩ := hdvd_q1
    exact hmod2 (2 * k₀ * b + 2) ⟨m * c, by rw [hq1_even] at hc; linarith⟩

/-- **Table 1, Row 6** (`main.tex:254`): for a finite field `F` of cardinality `q ^ 2` with
`8 ∣ q + 1`, odd `t ∣ q + 1`, `1 ≤ k ≤ 6 * t - 2`, and `h ≤ k`, there exists an MDS EAQEC
`[[2 * t * (q - 1), 2 * t * (q - 1) - k - h, k + 1, k - h]]_q` code over `fixedSubfield q hq`. -/
theorem table1_row6 {F : Type*} [Field F] [Finite F] [DecidableEq F] {q t k h : ℕ}
    (hq : Nat.card F = q ^ 2) (hq8 : 8 ∣ q + 1) (ht_odd : Odd t) (ht_dvd : t ∣ q + 1)
    (hk1 : 1 ≤ k) (hk6 : k ≤ 6 * t - 2) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin (2 * t * (q - 1)) → fixedSubfield q hq) ×
          (Fin (2 * t * (q - 1)) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = 2 * t * (q - 1) - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h := by
  have hq1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ht_odd
  have hq7 : 7 ≤ q := by obtain ⟨m, hm⟩ := hq8; omega
  obtain ⟨k₀, hk₀_eq⟩ :=
    (Nat.Coprime.pow_left 3 ht_odd.coprime_two_right.symm).mul_dvd_of_dvd_of_dvd hq8 ht_dvd
  have hk₀ : 1 ≤ k₀ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk₀_eq
  have hq_eq : q + 1 = 8 * k₀ * t := by rw [hk₀_eq]; ring
  let r : ℕ := 4 * k₀; let n : ℕ := 2 * t * (q - 1)
  have hr_pos : 0 < r := by omega
  have hq1_eq : 2 * t * r = q + 1 := by dsimp [r]; linarith
  have hrn_eq : r * n = q ^ 2 - 1 := by
    calc r * n = (2 * t * r) * (q - 1) := by dsimp [n]; ring
      _ = (q + 1) * (q - 1) := by rw [hq1_eq]
      _ = q ^ 2 - 1 := (sq_sub_one_eq hq1.le).symm
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf ω = r * n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_units, hq, hrn_eq]
  let α : Fin n → F := fun i ↦ ((ω ^ (r * i.1) : Fˣ) : F)
  let v : Fin n → Fˣ := fun i ↦ ω ^ ((q + 2) * i.1)
  have hα_le : ∀ i j : Fin n, i.1 ≤ j.1 → α i = α j → i = j := fun i j hle hij ↦ by
    have h1 : ω ^ (r * (j.1 - i.1)) = 1 := by
      rw [← mul_left_inj (ω ^ (r * i.1)), one_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hle]
      exact Units.ext hij.symm
    have hndvd : n ∣ j.1 - i.1 :=
      (Nat.mul_dvd_mul_iff_left hr_pos).mp (hord ▸ orderOf_dvd_of_pow_eq_one h1)
    exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hndvd (by omega); omega)
  have hα : Function.Injective α := fun i j hij ↦
    (le_total i.1 j.1).elim (fun h ↦ hα_le i j h hij) (fun h ↦ (hα_le j i h hij.symm).symm)
  have hso : (TauCeti.grsCode α v k).IsHermitianSelfOrthogonal q hq := by
    rw [grsCode_isHermitianSelfOrthogonal_iff]
    intro a b ha hb
    let E : ℕ := 4 * t + a + (2 * t + b) * q
    let γ : Fˣ := ω ^ (r * E)
    have hγn : (γ : F) ^ n = 1 := by
      have h1 : γ ^ n = (ω ^ (r * n)) ^ E := by
        dsimp [γ]; rw [← pow_mul, ← pow_mul, mul_right_comm]
      rw [← hord, pow_orderOf_eq_one, one_pow] at h1
      simpa using congrArg Units.val h1
    have hγ1 : (γ : F) ≠ 1 := fun h1 ↦
      not_dvd_row6_exp hk₀ ht1 hq_eq (by omega) (by omega)
        ((Nat.mul_dvd_mul_iff_left hr_pos).mp (hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext h1)))
    have hsum_eq : ∑ i : Fin n, (v i : F) ^ (q + 1) * α i ^ (b * q + a) =
        ∑ i : Fin n, (γ : F) ^ i.1 := Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [α, v, γ, E]; push_cast
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]; congr 1
      calc (q + 2) * i.1 * (q + 1) + r * i.1 * (b * q + a)
          = (q + 2) * (2 * t * r) * i.1 + r * (b * q + a) * i.1 := by rw [hq1_eq]; ring
        _ = r * (4 * t + a + (2 * t + b) * q) * i.1 := by ring
    rw [hsum_eq, sum_fin_pow_eq_zero hγn hγ1]
  have hk_lt : k < n := by
    have : 12 * t ≤ n := by
      dsimp [n]; rw [show 12 * t = 2 * t * 6 by ring]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  exact grs_eaqecc_mds hq (by omega) hα v hk1 hk_lt hh hso

end Table1Row6

/-! ### 4. Table 1, Row 9 -/

section Table1Row9

/-- **Table 1, Row 9** (`main.tex:258`, generalized beyond GRS codes and without assuming
`n ≤ q ^ 2 + 1`): for any prime power `q ≥ 3` (`Nat.card F = q ^ 2`) and any classical MDS code
`C : TauCeti.LinearCode F ι` of dimension `k = Module.finrank F C` satisfying `1 ≤ k` and
`2 * k ≤ Fintype.card ι` (equivalently `d⊥ = k + 1 ≤ (n + 2) / 2`) and Hermitian hull dimension
`h = hermitianHullDim q hq C`, every `0 ≤ l ≤ h` yields an MDS EAQEC
`[[n, n - k - l, k + 1, k - l]]_q` code over `fixedSubfield q hq`. -/
theorem table1_row9 {F ι : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {q : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    (C : TauCeti.LinearCode F ι) (hmds : TauCeti.IsMDS C)
    (hk1 : 1 ≤ Module.finrank F C) (h2k : 2 * Module.finrank F C ≤ Fintype.card ι)
    {l : ℕ} (hl : l ≤ hermitianHullDim q hq C) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((ι → fixedSubfield q hq) × (ι → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = Fintype.card ι - Module.finrank F C - l ∧
        TauCeti.eaqeccMinDist S = Module.finrank F C + 1 ∧
        TauCeti.eaqeccEbits S = Module.finrank F C - l := by
  classical
  have hbot : C ≠ ⊥ := ((TauCeti.isMDS_def C).mp hmds).1
  have htop : C ≠ ⊤ := fun hCtop ↦ by
    have hfin := congrArg (fun M : Submodule F (ι → F) ↦ Module.finrank F M) hCtop
    rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hfin
    omega
  have hdual_mds : TauCeti.IsMDS (C.hermitianDual q hq) :=
    (isMDS_hermitianDual_iff hq hbot htop).mpr hmds
  have hdual_fin : Module.finrank F (C.hermitianDual q hq) =
      Fintype.card ι - Module.finrank F C := by
    have := Submodule.finrank_add_finrank_hermitianDual hq C
    omega
  have hdual_dist : ((C.hermitianDual q hq : Set (ι → F))).hammingMinDist =
      Module.finrank F C + 1 := by
    have hd := hdual_mds.hammingMinDist_eq
    rw [hdual_fin] at hd
    omega
  obtain ⟨D, hequiv, _, hlog, hdist, hebits⟩ := corollary_2_2_eaqecc hq hq3 C hl
  have hD_mds : TauCeti.IsMDS D := (hequiv.isMDS_iff).mp hmds
  have hD_bot : D ≠ ⊥ := ((TauCeti.isMDS_def D).mp hD_mds).1
  have hD_top : D ≠ ⊤ := fun hDtop ↦ by
    apply htop
    have hfin := hequiv.finrank_eq
    rw [hDtop, finrank_top, Module.finrank_fintype_fun_eq_card] at hfin
    exact Submodule.eq_top_of_finrank_eq
      (hfin.trans (Module.finrank_fintype_fun_eq_card F).symm)
  have hDdual_mds : TauCeti.IsMDS (D.hermitianDual q hq) :=
    (isMDS_hermitianDual_iff hq hD_bot hD_top).mpr hD_mds
  refine ⟨hermitianEAQECC hq (D.hermitianDual q hq),
    isEAQECCMDS_hermitianEAQECC_of_isMDS hq hDdual_mds, hlog, ?_, hebits⟩
  rwa [hdual_dist] at hdist

end Table1Row9

end
end
end Papers.arxiv_2206_13995
