module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2202_07961.SelbergBounds

/-!
# Pointwise Gaussian Prime Kernel Bound in Arithmetic Progressions (`arXiv:2202.07961`)

This module proves `exists_kernel_sum_ap_le`, the Brun–Titchmarsh shell estimate for the Gaussian
prime kernel sum over `q ≡ p [MOD n]` used in Gallagher's prime hybrid large sieve
(`GallagherLargeSieve.lean`).

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Filter Topology Real
open scoped BigOperators

namespace Papers.arxiv_2202_07961

/-- Elementary telescoping bound `∑_{k=1}^R 1 / k ^ 2 ≤ 2`. -/
private lemma sum_inv_sq_Icc_le_two (R : ℕ) :
    ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  induction R with
  | zero => simp
  | succ m ih =>
      cases m with
      | zero => simp
      | succ r =>
          have hIcc : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : r + 2 ∉ Finset.Icc 1 (r + 1) := by simp
          -- Directly prove the stronger bound `∑_{k=1}^{m+1} 1 / k^2 ≤ 2 - 1 / (m + 1)`.
          have hstrong : ∀ N : ℕ, 1 ≤ N →
              ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ 2)⁻¹ ≤ 2 - (N : ℝ)⁻¹ := by
            intro N hN
            induction N, hN using Nat.le_induction with
            | base => norm_num
            | succ M hM ihM =>
                have hI : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnm : M + 1 ∉ Finset.Icc 1 M := by simp
                rw [hI, Finset.sum_insert hnm]
                have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
                have hstep : (((M + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ - ((M + 1 : ℕ) : ℝ)⁻¹ := by
                  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
                  have hdiff : (M : ℝ)⁻¹ - ((M + 1 : ℕ) : ℝ)⁻¹ =
                      ((M : ℝ) * ((M + 1 : ℕ) : ℝ))⁻¹ := by
                    push_cast; field_simp [hM_pos.ne', hM1_pos.ne']; ring
                  rw [hdiff]
                  refine inv_anti₀ (mul_pos hM_pos hM1_pos) ?_
                  push_cast; nlinarith
                linarith
          have h := hstrong (r + 2) (by omega)
          have hnn : (0 : ℝ) ≤ ((r + 2 : ℕ) : ℝ)⁻¹ := by positivity
          linarith

/-- Elementary Gaussian decay bound: for `x > 0`, `Real.exp (-x) ≤ x⁻¹`. -/
private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])


/-- Subadditivity of a nonnegative sum over a `Finset.biUnion`. -/
private lemma sum_biUnion_le_sum_sum {α : Type*} {f : ℕ → ℝ}
    (hf : ∀ q, 0 ≤ f q) (I : Finset α) (g : α → Finset ℕ) :
    ∑ q ∈ I.biUnion g, f q ≤ ∑ k ∈ I, ∑ q ∈ g k, f q := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 := Finset.sum_union_inter (s₁ := g a) (s₂ := I.biUnion g) (f := f)
      have hnn : 0 ≤ ∑ q ∈ g a ∩ I.biUnion g, f q := Finset.sum_nonneg fun q _ => hf q
      linarith

/-- Dyadic upper tail (`q > 2 * p`) for the Gaussian prime kernel sum. -/
private lemma kernel_far_hi_le {C_BT : ℝ} (hCBT_pos : 0 < C_BT) {n : ℕ} [NeZero n]
    {T X₁ : ℝ} (hT : 2 ≤ T) (hX₁ : ((n : ℝ) * T) ^ 3 ≤ X₁)
    {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime ∧ X₁ ≤ (q : ℝ) ∧ Nat.Coprime q n)
    {p : ℕ} (hp : p ∈ S)
    (hBT_shell : ∀ {A Y : ℝ}, 0 ≤ A → ((n : ℝ) * T) ^ 2 * (n : ℝ) ≤ Y →
      (((Finset.Ioc ⌊A⌋₊ ⌊A + Y⌋₊).filter (fun q => q.Prime ∧ q ≡ p [MOD n])).card : ℝ) ≤
        C_BT * Y / (2 * (n.totient : ℝ) * Real.log ((n : ℝ) * T))) :
    let Sp : Finset ℕ := S.filter (fun q => q ≡ p [MOD n])
    let S_far_hi : Finset ℕ := Sp.filter (fun q : ℕ => 2 * (p : ℝ) < (q : ℝ))
    let term : ℕ → ℝ := fun q => (q : ℝ)⁻¹ * Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2)
    T * (n.totient : ℝ) * ∑ q ∈ S_far_hi, term q ≤
      2 * C_BT / Real.log ((n : ℝ) * T) := by
  classical
  intro Sp S_far_hi term
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hT_pos : 0 < T := by linarith
  have hnT_ge2 : (2 : ℝ) ≤ (n : ℝ) * T := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1; nlinarith
  have hlog_nT_pos : 0 < Real.log ((n : ℝ) * T) := Real.log_pos (by linarith)
  have hX₁_pos : 0 < X₁ := by
    have h8 : (8 : ℝ) ≤ ((n : ℝ) * T) ^ 3 :=
      (by norm_num : (8 : ℝ) = (2 : ℝ) ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hnT_ge2 3)
    linarith
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn1)
  have hp_ge : X₁ ≤ (p : ℝ) := (hS p hp).2.1
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hX₁_pos hp_ge
  have hterm_nn : ∀ q : ℕ, 0 ≤ term q := fun q => by dsimp only [term]; positivity
  have hbiUnion_le : ∀ (I : Finset ℕ) (f : ℕ → Finset ℕ),
      ∑ q ∈ I.biUnion f, term q ≤ ∑ k ∈ I, ∑ q ∈ f k, term q := sum_biUnion_le_sum_sum hterm_nn
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set Qmax : ℕ := S_far_hi.sup id + 1
  set R : ℕ := Qmax + 1
  let sh : ℕ → Finset ℕ := fun j =>
    (Finset.Ioc ⌊(2 : ℝ) ^ j * (p : ℝ)⌋₊ ⌊(2 : ℝ) ^ j * (p : ℝ) + (2 : ℝ) ^ j * (p : ℝ)⌋₊).filter
      (fun q => q.Prime ∧ q ≡ p [MOD n])
  have hcov : S_far_hi ⊆ (Finset.Icc 1 R).biUnion sh := by
    intro q hq
    obtain ⟨hqSp, hqgt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hqmod⟩ := Finset.mem_filter.mp hqSp
    have hqp := (hS q hqS).1
    have hq_le_Q : q ≤ Qmax := Nat.le_succ_of_le (Finset.le_sup (f := id) hq)
    have hex : ∃ m : ℕ, q ≤ ⌊(2 : ℝ) ^ m * (p : ℝ)⌋₊ := by
      refine ⟨R, Nat.le_floor ?_⟩
      have h1 : (q : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (by omega)
      have h2 : (R : ℝ) ≤ (2 : ℝ) ^ R := by
        exact_mod_cast (Nat.lt_two_pow_self (n := R)).le
      have h3 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).1.one_le
      nlinarith
    set m := Nat.find hex
    have hm_le : q ≤ ⌊(2 : ℝ) ^ m * (p : ℝ)⌋₊ := Nat.find_spec hex
    have hm_le_R : m ≤ R := Nat.find_min' hex (by
      refine Nat.le_floor ?_
      have h1 : (q : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (by omega)
      have h2 : (R : ℝ) ≤ (2 : ℝ) ^ R := by
        exact_mod_cast (Nat.lt_two_pow_self (n := R)).le
      have h3 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).1.one_le
      nlinarith)
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m ≤ 1 := by omega
      have hpow : (2 : ℝ) ^ m ≤ 2 := by
        interval_cases m <;> norm_num
      have hqle2p : (q : ℝ) ≤ 2 * (p : ℝ) :=
        (Nat.cast_le.mpr hm_le).trans ((Nat.floor_le (by positivity)).trans (by nlinarith))
      linarith
    have hlt_prev : ⌊(2 : ℝ) ^ (m - 1) * (p : ℝ)⌋₊ < q := by
      by_contra hge; push Not at hge
      exact Nat.find_min hex (by omega : m - 1 < m) hge
    refine Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt_prev, ?_⟩, hqp, hqmod⟩⟩
    have hsum_eq : (2 : ℝ) ^ (m - 1) * (p : ℝ) + (2 : ℝ) ^ (m - 1) * (p : ℝ) =
        (2 : ℝ) ^ m * (p : ℝ) := by
      have hm' : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm', pow_succ]
      ring
    rwa [hsum_eq]
  have hsh_bd : ∀ j ∈ Finset.Icc 1 R,
      T * (n.totient : ℝ) * ∑ q ∈ sh j, term q ≤
        (C_BT / Real.log ((n : ℝ) * T)) * ((j : ℝ) ^ 2)⁻¹ := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    set Yj : ℝ := (2 : ℝ) ^ j * (p : ℝ)
    have hYj_pos : 0 < Yj := by positivity
    have hYj_big : ((n : ℝ) * T) ^ 2 * (n : ℝ) ≤ Yj := by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      dsimp only [Yj]
      calc ((n : ℝ) * T) ^ 2 * (n : ℝ) ≤ ((n : ℝ) * T) ^ 3 := by
            have h1 : (1 : ℝ) ≤ T := by linarith
            have : ((n : ℝ) * T) ^ 2 * (n : ℝ) * 1 ≤ ((n : ℝ) * T) ^ 2 * (n : ℝ) * T :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            linarith [show ((n : ℝ) * T) ^ 2 * (n : ℝ) * T = ((n : ℝ) * T) ^ 3 by ring]
        _ ≤ X₁ := hX₁
        _ ≤ (p : ℝ) := hp_ge
        _ ≤ (2 : ℝ) ^ j * (p : ℝ) := by nlinarith
    have hterm_le : ∀ q ∈ sh j,
        term q ≤ Yj⁻¹ * Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4) := by
      intro q hq
      have hqgt : ⌊Yj⌋₊ < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hq_gt_Yj : Yj < (q : ℝ) := (Nat.floor_lt hYj_pos.le).mp hqgt
      have hinv : (q : ℝ)⁻¹ ≤ Yj⁻¹ := inv_anti₀ hYj_pos hq_gt_Yj.le
      have hratio_ge : (2 : ℝ) ^ j ≤ (q : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]; dsimp only [Yj] at hq_gt_Yj; linarith
      have hlog_ge : (j : ℝ) / 2 ≤ Real.log ((q : ℝ) / (p : ℝ)) := by
        have h1 := Real.log_le_log (by positivity) hratio_ge
        rw [Real.log_pow] at h1
        nlinarith
      have hexp_le : Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) ≤
          Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq := pow_le_pow_left₀ (by positivity) hlog_ge 2
        have h3 := mul_le_mul_of_nonneg_left hsq (sq_nonneg T)
        linarith [show T ^ 2 * ((j : ℝ) / 2) ^ 2 = T ^ 2 * (j : ℝ) ^ 2 / 4 by ring]
      dsimp only [term]
      exact mul_le_mul hinv hexp_le (Real.exp_pos _).le (inv_nonneg.mpr hYj_pos.le)
    have hcard := hBT_shell (A := Yj) (Y := Yj) hYj_pos.le hYj_big
    have hTexp : T * Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4) ≤ 2 * ((j : ℝ) ^ 2)⁻¹ := by
      have harg : (0 : ℝ) < T ^ 2 * (j : ℝ) ^ 2 / 4 := by positivity
      have hexp := exp_neg_le_inv harg
      have hneg : -(T ^ 2 * (j : ℝ) ^ 2 / 4) = -T ^ 2 * (j : ℝ) ^ 2 / 4 := by ring
      rw [hneg] at hexp
      calc T * Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4)
          ≤ T * (T ^ 2 * (j : ℝ) ^ 2 / 4)⁻¹ := mul_le_mul_of_nonneg_left hexp hT_pos.le
        _ = (4 / T) * ((j : ℝ) ^ 2)⁻¹ := by field_simp [hT_pos.ne', hj_pos.ne']
        _ ≤ 2 * ((j : ℝ) ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ hT_pos]; linarith
    calc T * (n.totient : ℝ) * ∑ q ∈ sh j, term q
        ≤ T * (n.totient : ℝ) * (((sh j).card : ℝ) *
            (Yj⁻¹ * Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum hterm_le).trans_eq (by simp)
      _ ≤ T * (n.totient : ℝ) *
            ((C_BT * Yj / (2 * (n.totient : ℝ) * Real.log ((n : ℝ) * T))) *
              (Yj⁻¹ * Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
            (by positivity)
      _ = (C_BT / (2 * Real.log ((n : ℝ) * T))) * (T * Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4)) := by
          field_simp [htot_pos.ne', hYj_pos.ne', hlog_nT_pos.ne']
      _ ≤ (C_BT / (2 * Real.log ((n : ℝ) * T))) * (2 * ((j : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hTexp (by positivity)
      _ = (C_BT / Real.log ((n : ℝ) * T)) * ((j : ℝ) ^ 2)⁻¹ := by ring
  calc T * (n.totient : ℝ) * ∑ q ∈ S_far_hi, term q
      ≤ T * (n.totient : ℝ) * ∑ j ∈ Finset.Icc 1 R, ∑ q ∈ sh j, term q :=
        mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg hcov fun q _ _ => hterm_nn q).trans
            (hbiUnion_le _ _)) (by positivity)
    _ = ∑ j ∈ Finset.Icc 1 R, T * (n.totient : ℝ) * ∑ q ∈ sh j, term q := by
        rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.Icc 1 R, (C_BT / Real.log ((n : ℝ) * T)) * ((j : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum hsh_bd
    _ = (C_BT / Real.log ((n : ℝ) * T)) * ∑ j ∈ Finset.Icc 1 R, ((j : ℝ) ^ 2)⁻¹ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C_BT / Real.log ((n : ℝ) * T)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two R) (by positivity)
    _ = 2 * C_BT / Real.log ((n : ℝ) * T) := by ring

/-- Dyadic lower tail (`X₁ ≤ q < p / 2`) for the Gaussian prime kernel sum. -/
private lemma kernel_far_lo_le {C_BT : ℝ} (hCBT_pos : 0 < C_BT) {n : ℕ} [NeZero n]
    {T X₁ : ℝ} (hT : 2 ≤ T) (hX₁ : ((n : ℝ) * T) ^ 3 ≤ X₁)
    {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime ∧ X₁ ≤ (q : ℝ) ∧ Nat.Coprime q n)
    {p : ℕ} (hp : p ∈ S)
    (hBT_shell : ∀ {A Y : ℝ}, 0 ≤ A → ((n : ℝ) * T) ^ 2 * (n : ℝ) ≤ Y →
      (((Finset.Ioc ⌊A⌋₊ ⌊A + Y⌋₊).filter (fun q => q.Prime ∧ q ≡ p [MOD n])).card : ℝ) ≤
        C_BT * Y / (2 * (n.totient : ℝ) * Real.log ((n : ℝ) * T))) :
    let Sp : Finset ℕ := S.filter (fun q => q ≡ p [MOD n])
    let S_far_lo : Finset ℕ := Sp.filter (fun q : ℕ => (q : ℝ) < (p : ℝ) / 2)
    let term : ℕ → ℝ := fun q => (q : ℝ)⁻¹ * Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2)
    T * (n.totient : ℝ) * ∑ q ∈ S_far_lo, term q ≤
      2 * C_BT / Real.log ((n : ℝ) * T) := by
  classical
  intro Sp S_far_lo term
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hT_pos : 0 < T := by linarith
  have hnT_ge2 : (2 : ℝ) ≤ (n : ℝ) * T := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1; nlinarith
  have hlog_nT_pos : 0 < Real.log ((n : ℝ) * T) := Real.log_pos (by linarith)
  have hX₁_pos : 0 < X₁ := by
    have h8 : (8 : ℝ) ≤ ((n : ℝ) * T) ^ 3 :=
      (by norm_num : (8 : ℝ) = (2 : ℝ) ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hnT_ge2 3)
    linarith
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn1)
  have hp_ge : X₁ ≤ (p : ℝ) := (hS p hp).2.1
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hX₁_pos hp_ge
  have hterm_nn : ∀ q : ℕ, 0 ≤ term q := fun q => by dsimp only [term]; positivity
  have hbiUnion_le : ∀ (I : Finset ℕ) (f : ℕ → Finset ℕ),
      ∑ q ∈ I.biUnion f, term q ≤ ∑ k ∈ I, ∑ q ∈ f k, term q := sum_biUnion_le_sum_sum hterm_nn
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set R : ℕ := p + 1
  set Jgood : Finset ℕ :=
    (Finset.Icc 1 R).filter fun j => ((n : ℝ) * T) ^ 2 * (n : ℝ) ≤ (p : ℝ) / (2 : ℝ) ^ (j + 1)
  let sh : ℕ → Finset ℕ := fun j =>
    (Finset.Ioc ⌊(p : ℝ) / (2 : ℝ) ^ (j + 1)⌋₊
      ⌊(p : ℝ) / (2 : ℝ) ^ (j + 1) + (p : ℝ) / (2 : ℝ) ^ (j + 1)⌋₊).filter
      (fun q => q.Prime ∧ q ≡ p [MOD n])
  have hcov : S_far_lo ⊆ Jgood.biUnion sh := by
    intro q hq
    obtain ⟨hqSp, hqlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hqmod⟩ := Finset.mem_filter.mp hqSp
    obtain ⟨hqp, hq_ge_X1, _⟩ := hS q hqS
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hX₁_pos hq_ge_X1
    have hex : ∃ j : ℕ, (p : ℝ) / (2 : ℝ) ^ (j + 1) < (q : ℝ) := by
      refine ⟨p, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hp_lt : (p : ℝ) < (2 : ℝ) ^ (p + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := p)).trans
          (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self p))
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.one_le
      nlinarith
    set j := Nat.find hex
    have hj_lt : (p : ℝ) / (2 : ℝ) ^ (j + 1) < (q : ℝ) := Nat.find_spec hex
    have hj_le_p : j ≤ p := Nat.find_min' hex (by
      rw [div_lt_iff₀ (by positivity)]
      have hp_lt : (p : ℝ) < (2 : ℝ) ^ (p + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := p)).trans
          (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self p))
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.one_le
      nlinarith)
    have hj1 : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, zero_add, pow_one] at hj_lt
      linarith
    have hq_le_prev : (q : ℝ) ≤ (p : ℝ) / (2 : ℝ) ^ j := by
      by_contra hgt; push Not at hgt
      have hj' : j - 1 + 1 = j := by omega
      exact Nat.find_min hex (by omega : j - 1 < j) (by rwa [hj'])
    have hYj_big : ((n : ℝ) * T) ^ 2 * (n : ℝ) ≤ (p : ℝ) / (2 : ℝ) ^ (j + 1) := by
      have hhalf : X₁ / 2 ≤ (p : ℝ) / (2 : ℝ) ^ (j + 1) := by
        have h1 : (p : ℝ) / (2 : ℝ) ^ (j + 1) = ((p : ℝ) / (2 : ℝ) ^ j) / 2 := by
          rw [pow_succ, div_div]
        rw [h1]
        exact div_le_div_of_nonneg_right (hq_ge_X1.trans hq_le_prev) (by norm_num)
      have h2 : ((n : ℝ) * T) ^ 2 * (n : ℝ) ≤ X₁ / 2 := by
        have : ((n : ℝ) * T) ^ 2 * (n : ℝ) * 2 ≤ ((n : ℝ) * T) ^ 2 * (n : ℝ) * T :=
          mul_le_mul_of_nonneg_left hT (by positivity)
        linarith [show ((n : ℝ) * T) ^ 2 * (n : ℝ) * T = ((n : ℝ) * T) ^ 3 by ring]
      exact h2.trans hhalf
    have hsum_eq : (p : ℝ) / (2 : ℝ) ^ (j + 1) + (p : ℝ) / (2 : ℝ) ^ (j + 1) =
        (p : ℝ) / (2 : ℝ) ^ j := by
      rw [pow_succ]; ring
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hYj_big⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨(Nat.floor_lt (by positivity)).mpr hj_lt, Nat.le_floor (by rwa [hsum_eq])⟩,
        hqp, hqmod⟩⟩
  have hsh_bd : ∀ j ∈ Jgood,
      T * (n.totient : ℝ) * ∑ q ∈ sh j, term q ≤
        (C_BT / Real.log ((n : ℝ) * T)) * ((j : ℝ) ^ 2)⁻¹ := by
    intro j hj
    obtain ⟨hjIcc, hYj_big⟩ := Finset.mem_filter.mp hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjIcc).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    set Yj : ℝ := (p : ℝ) / (2 : ℝ) ^ (j + 1)
    have hYj_pos : 0 < Yj := by positivity
    have hterm_le : ∀ q ∈ sh j,
        term q ≤ Yj⁻¹ * Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4) := by
      intro q hq
      obtain ⟨hqIoc, _, _⟩ := Finset.mem_filter.mp hq
      have hq_gt_Yj : Yj < (q : ℝ) := (Nat.floor_lt hYj_pos.le).mp (Finset.mem_Ioc.mp hqIoc).1
      have hq_le_hi : (q : ℝ) ≤ (p : ℝ) / (2 : ℝ) ^ j := by
        have hsum_eq : Yj + Yj = (p : ℝ) / (2 : ℝ) ^ j := by
          dsimp only [Yj]; rw [pow_succ]; ring
        exact (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqIoc).2).trans
          ((Nat.floor_le (by positivity)).trans_eq hsum_eq)
      have hq_pos : (0 : ℝ) < (q : ℝ) := hYj_pos.trans hq_gt_Yj
      have hinv : (q : ℝ)⁻¹ ≤ Yj⁻¹ := inv_anti₀ hYj_pos hq_gt_Yj.le
      have hratio_ge : (2 : ℝ) ^ j ≤ (p : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)).mp hq_le_hi
        linarith
      have hlog_ge : (j : ℝ) / 2 ≤ -Real.log ((q : ℝ) / (p : ℝ)) := by
        have h1 := Real.log_le_log (by positivity) hratio_ge
        rw [Real.log_pow, Real.log_div hp_pos.ne' hq_pos.ne'] at h1
        rw [Real.log_div hq_pos.ne' hp_pos.ne']
        nlinarith
      have hexp_le : Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) ≤
          Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq := pow_le_pow_left₀ (by positivity) hlog_ge 2
        rw [neg_sq] at hsq
        have h3 := mul_le_mul_of_nonneg_left hsq (sq_nonneg T)
        linarith [show T ^ 2 * ((j : ℝ) / 2) ^ 2 = T ^ 2 * (j : ℝ) ^ 2 / 4 by ring]
      dsimp only [term]
      exact mul_le_mul hinv hexp_le (Real.exp_pos _).le (inv_nonneg.mpr hYj_pos.le)
    have hcard := hBT_shell (A := Yj) (Y := Yj) hYj_pos.le hYj_big
    have hTexp : T * Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4) ≤ 2 * ((j : ℝ) ^ 2)⁻¹ := by
      have harg : (0 : ℝ) < T ^ 2 * (j : ℝ) ^ 2 / 4 := by positivity
      have hexp := exp_neg_le_inv harg
      have hneg : -(T ^ 2 * (j : ℝ) ^ 2 / 4) = -T ^ 2 * (j : ℝ) ^ 2 / 4 := by ring
      rw [hneg] at hexp
      calc T * Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4)
          ≤ T * (T ^ 2 * (j : ℝ) ^ 2 / 4)⁻¹ := mul_le_mul_of_nonneg_left hexp hT_pos.le
        _ = (4 / T) * ((j : ℝ) ^ 2)⁻¹ := by field_simp [hT_pos.ne', hj_pos.ne']
        _ ≤ 2 * ((j : ℝ) ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ hT_pos]; linarith
    calc T * (n.totient : ℝ) * ∑ q ∈ sh j, term q
        ≤ T * (n.totient : ℝ) * (((sh j).card : ℝ) *
            (Yj⁻¹ * Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum hterm_le).trans_eq (by simp)
      _ ≤ T * (n.totient : ℝ) *
            ((C_BT * Yj / (2 * (n.totient : ℝ) * Real.log ((n : ℝ) * T))) *
              (Yj⁻¹ * Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
            (by positivity)
      _ = (C_BT / (2 * Real.log ((n : ℝ) * T))) * (T * Real.exp (-T ^ 2 * (j : ℝ) ^ 2 / 4)) := by
          field_simp [htot_pos.ne', hYj_pos.ne', hlog_nT_pos.ne']
      _ ≤ (C_BT / (2 * Real.log ((n : ℝ) * T))) * (2 * ((j : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hTexp (by positivity)
      _ = (C_BT / Real.log ((n : ℝ) * T)) * ((j : ℝ) ^ 2)⁻¹ := by ring
  calc T * (n.totient : ℝ) * ∑ q ∈ S_far_lo, term q
      ≤ T * (n.totient : ℝ) * ∑ j ∈ Jgood, ∑ q ∈ sh j, term q :=
        mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg hcov fun q _ _ => hterm_nn q).trans
            (hbiUnion_le _ _)) (by positivity)
    _ = ∑ j ∈ Jgood, T * (n.totient : ℝ) * ∑ q ∈ sh j, term q := by
        rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Jgood, (C_BT / Real.log ((n : ℝ) * T)) * ((j : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum hsh_bd
    _ = (C_BT / Real.log ((n : ℝ) * T)) * ∑ j ∈ Jgood, ((j : ℝ) ^ 2)⁻¹ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C_BT / Real.log ((n : ℝ) * T)) * ∑ j ∈ Finset.Icc 1 R, ((j : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => by positivity) (by positivity)
    _ ≤ (C_BT / Real.log ((n : ℝ) * T)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two R) (by positivity)
    _ = 2 * C_BT / Real.log ((n : ℝ) * T) := by ring

/-- Pointwise kernel bound for the Gaussian prime sum over `q ≡ p [MOD n]`:
with `X₁ ≥ (n * T) ^ 3` (`T ≥ 2`), `S` a finite set of primes `≥ X₁` coprime to `n`,
`T * φ(n) * ∑_{q ∈ S, q ≡ p [MOD n]} q⁻¹ * exp(-T^2 * (log(q / p))^2) ≤
  C_K * (1 / log(n * T) + n * T / X₁)`. -/
theorem exists_kernel_sum_ap_le :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {n : ℕ} [NeZero n] {T X₁ : ℝ}, 2 ≤ T → ((n : ℝ) * T) ^ 3 ≤ X₁ →
        ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ X₁ ≤ (q : ℝ) ∧ Nat.Coprime q n) →
          ∀ p ∈ S,
            T * (n.totient : ℝ) *
              ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
                (q : ℝ)⁻¹ * Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) ≤
              C_K * (1 / Real.log ((n : ℝ) * T) + (n : ℝ) * T / X₁) := by
  classical
  obtain ⟨C_BT, hCBT_pos, hBT⟩ := exists_brun_titchmarsh_ap
  refine ⟨max 1 (40 * C_BT), by positivity, fun {n} _ {T X₁} hT hX₁ S hS p hp => ?_⟩
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hT_pos : 0 < T := by linarith
  have hnT_ge2 : (2 : ℝ) ≤ (n : ℝ) * T := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    nlinarith
  have hlog_nT_pos : 0 < Real.log ((n : ℝ) * T) := Real.log_pos (by linarith)
  have hX₁_pos : 0 < X₁ := by
    have h8 : (8 : ℝ) ≤ ((n : ℝ) * T) ^ 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ ((n : ℝ) * T) ^ 3 := pow_le_pow_left₀ (by norm_num) hnT_ge2 3
    linarith
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn1)
  have htot_le : (n.totient : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.totient_le n)
  obtain ⟨_, hp_ge, hp_cop⟩ := hS p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hX₁_pos hp_ge
  set Sp : Finset ℕ := S.filter (fun q => q ≡ p [MOD n])
  let term : ℕ → ℝ := fun q =>
    (q : ℝ)⁻¹ * Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2)
  have hterm_nn : ∀ q : ℕ, 0 ≤ term q := fun q => by dsimp only [term]; positivity
  -- Partition `Sp` into four disjoint subsets: `{p}`, `(p, 2p]`, `[p/2, p)`, `(2p, ∞)`, `[X₁,
  -- p/2)`.
  set S_eq : Finset ℕ := Sp.filter (fun q => q = p)
  set S_near_hi : Finset ℕ := Sp.filter (fun q => p < q ∧ (q : ℝ) ≤ 2 * (p : ℝ))
  set S_near_lo : Finset ℕ := Sp.filter (fun q => (p : ℝ) / 2 ≤ (q : ℝ) ∧ q < p)
  set S_far_hi : Finset ℕ := Sp.filter (fun q => 2 * (p : ℝ) < (q : ℝ))
  set S_far_lo : Finset ℕ := Sp.filter (fun q => (q : ℝ) < (p : ℝ) / 2)
  have hpart_sub : Sp ⊆ S_eq ∪ S_near_hi ∪ S_near_lo ∪ S_far_hi ∪ S_far_lo := by
    intro q hq
    by_cases h1 : q = p
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1⟩))))
    by_cases h2 : p < q
    · by_cases h3 : (q : ℝ) ≤ 2 * (p : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h2, h3⟩))))
      · push Not at h3
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h3⟩))
    · have hlt : q < p := by omega
      by_cases h4 : (p : ℝ) / 2 ≤ (q : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h4, hlt⟩)))
      · push Not at h4
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h4⟩)
  have hsum_split : ∑ q ∈ Sp, term q ≤
      (∑ q ∈ S_eq, term q) + (∑ q ∈ S_near_hi, term q) + (∑ q ∈ S_near_lo, term q) +
        (∑ q ∈ S_far_hi, term q) + (∑ q ∈ S_far_lo, term q) := by
    have hun : ∀ A B : Finset ℕ, ∑ q ∈ A ∪ B, term q ≤ (∑ q ∈ A, term q) + ∑ q ∈ B, term q := by
      intro A B
      have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := term)
      have hnn : 0 ≤ ∑ q ∈ A ∩ B, term q := Finset.sum_nonneg fun q _ => hterm_nn q
      linarith
    calc ∑ q ∈ Sp, term q
        ≤ ∑ q ∈ S_eq ∪ S_near_hi ∪ S_near_lo ∪ S_far_hi ∪ S_far_lo, term q :=
          Finset.sum_le_sum_of_subset_of_nonneg hpart_sub fun q _ _ => hterm_nn q
      _ ≤ _ := by
          have h1 := hun (S_eq ∪ S_near_hi ∪ S_near_lo ∪ S_far_hi) S_far_lo
          have h2 := hun (S_eq ∪ S_near_hi ∪ S_near_lo) S_far_hi
          have h3 := hun (S_eq ∪ S_near_hi) S_near_lo
          have h4 := hun S_eq S_near_hi
          linarith
  -- Helper: Brun–Titchmarsh on any interval `(A, A + Y]` with `A ≥ 0`, `Y ≥ ((n * T) ^ 2) * n`.
  have hBT_shell : ∀ {A Y : ℝ}, 0 ≤ A → ((n : ℝ) * T) ^ 2 * (n : ℝ) ≤ Y →
      (((Finset.Ioc ⌊A⌋₊ ⌊A + Y⌋₊).filter (fun q => q.Prime ∧ q ≡ p [MOD n])).card : ℝ) ≤
        C_BT * Y / (2 * (n.totient : ℝ) * Real.log ((n : ℝ) * T)) := by
    intro A Y hA hY_big
    have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_big
    have hY_ge2n : 2 * (n : ℝ) ≤ Y := by
      have : (4 : ℝ) ≤ ((n : ℝ) * T) ^ 2 := by nlinarith
      nlinarith
    have h1 := hBT n p A Y hn1 hp_cop hA hY_ge2n
    have hlog_ge : 2 * Real.log ((n : ℝ) * T) ≤ Real.log (Y / (n : ℝ)) := by
      have hdiv_ge : ((n : ℝ) * T) ^ 2 ≤ Y / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hY_big
      have h2 := Real.log_le_log (by positivity) hdiv_ge
      rwa [Real.log_pow, Nat.cast_ofNat] at h2
    refine h1.trans ?_
    have hden_eq : 2 * (n.totient : ℝ) * Real.log ((n : ℝ) * T) =
        (n.totient : ℝ) * (2 * Real.log ((n : ℝ) * T)) := by ring
    rw [hden_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hlog_ge htot_pos.le)
  -- Helper: shell sum `∑_{k < R} exp (-k^2 / 4) ≤ 9`.
  have hsum_exp_k : ∀ R : ℕ, ∑ k ∈ Finset.range R, Real.exp (-((k : ℝ) ^ 2) / 4) ≤ 9 := by
    intro R
    cases R with
    | zero => simp
    | succ M =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero]
        have htail : ∑ k ∈ Finset.range M, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / 4) ≤ 8 := by
          have h1 : ∑ k ∈ Finset.range M, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / 4) ≤
              ∑ k ∈ Finset.range M, 4 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hpos : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) ^ 2) / 4 := by positivity
            have h := exp_neg_le_inv hpos
            rw [← neg_div] at h
            calc Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / 4)
                ≤ ((((k + 1 : ℕ) : ℝ) ^ 2) / 4)⁻¹ := h
              _ = 4 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp
          have hshift : ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
              ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2)⁻¹ := by
            refine Finset.sum_bij (fun k _ => k + 1)
              (fun k hk => Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
              (fun _ _ _ _ h => Nat.succ.inj h)
              (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
                by have := Finset.mem_Icc.mp hk; omega⟩)
              (fun _ _ => rfl)
          rw [← Finset.mul_sum, hshift] at h1
          linarith [sum_inv_sq_Icc_le_two M]
        linarith
  -- Piece 0: `q = p`.
  have hb0 : T * (n.totient : ℝ) * ∑ q ∈ S_eq, term q ≤ (n : ℝ) * T / X₁ := by
    have hsub : S_eq ⊆ {p} := fun q hq => Finset.mem_singleton.mpr (Finset.mem_filter.mp hq).2
    have hle : ∑ q ∈ S_eq, term q ≤ term p :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hterm_nn q).trans_eq
        (Finset.sum_singleton _ _)
    have htp : term p = (p : ℝ)⁻¹ := by
      dsimp only [term]; rw [div_self hp_pos.ne', Real.log_one]; simp
    have hinv : (p : ℝ)⁻¹ ≤ X₁⁻¹ := inv_anti₀ hX₁_pos hp_ge
    calc T * (n.totient : ℝ) * ∑ q ∈ S_eq, term q
        ≤ T * (n.totient : ℝ) * X₁⁻¹ :=
          mul_le_mul_of_nonneg_left (hle.trans (htp ▸ hinv)) (by positivity)
      _ ≤ T * (n : ℝ) * X₁⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htot_le hT_pos.le)
            (inv_nonneg.mpr hX₁_pos.le)
      _ = (n : ℝ) * T / X₁ := by rw [div_eq_mul_inv]; ring
  -- Helper: biUnion sum inequality for nonnegative `term`.
  have hbiUnion_le : ∀ (I : Finset ℕ) (f : ℕ → Finset ℕ),
      ∑ q ∈ I.biUnion f, term q ≤ ∑ k ∈ I, ∑ q ∈ f k, term q := by
    intro I f
    induction I using Finset.induction_on with
    | empty => simp
    | insert a I ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have h1 := Finset.sum_union_inter (s₁ := f a) (s₂ := I.biUnion f) (f := term)
        have hnn : 0 ≤ ∑ q ∈ f a ∩ I.biUnion f, term q := Finset.sum_nonneg fun q _ => hterm_nn q
        linarith
  -- Piece 1: `p < q ≤ 2 * p` using shells of width `H = p / T`.
  set H : ℝ := (p : ℝ) / T
  have hH_big : ((n : ℝ) * T) ^ 2 * (n : ℝ) ≤ H := by
    dsimp only [H]
    rw [le_div_iff₀ hT_pos]
    calc ((n : ℝ) * T) ^ 2 * (n : ℝ) * T = ((n : ℝ) * T) ^ 3 := by ring
      _ ≤ X₁ := hX₁
      _ ≤ (p : ℝ) := hp_ge
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hH_big
  have hb1 : T * (n.totient : ℝ) * ∑ q ∈ S_near_hi, term q ≤
      (9 / 2 : ℝ) * C_BT / Real.log ((n : ℝ) * T) := by
    set R : ℕ := ⌈T⌉₊
    let sh : ℕ → Finset ℕ := fun k =>
      (Finset.Ioc ⌊(p : ℝ) + (k : ℝ) * H⌋₊ ⌊(p : ℝ) + (k : ℝ) * H + H⌋₊).filter
        (fun q => q.Prime ∧ q ≡ p [MOD n])
    have hcov : S_near_hi ⊆ (Finset.range R).biUnion sh := by
      intro q hq
      obtain ⟨hqSp, hpgt, hq2p⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqS, hqmod⟩ := Finset.mem_filter.mp hqSp
      have hqp := (hS q hqS).1
      have hqp_pos : (0 : ℝ) < ((q : ℝ) - (p : ℝ)) / H :=
        div_pos (sub_pos.mpr (Nat.cast_lt.mpr hpgt)) hH_pos
      have hceil_pos : 1 ≤ ⌈((q : ℝ) - (p : ℝ)) / H⌉₊ := Nat.ceil_pos.mpr hqp_pos
      set k : ℕ := ⌈((q : ℝ) - (p : ℝ)) / H⌉₊ - 1
      have hk1 : k + 1 = ⌈((q : ℝ) - (p : ℝ)) / H⌉₊ := by omega
      have hk_lt_R : k < R := by
        have hdiff_le : ((q : ℝ) - (p : ℝ)) / H ≤ T := by
          rw [div_le_iff₀ hH_pos]
          dsimp only [H]; rw [mul_div_cancel₀ _ hT_pos.ne']; linarith
        have hcle : ⌈((q : ℝ) - (p : ℝ)) / H⌉₊ ≤ ⌈T⌉₊ := Nat.ceil_mono hdiff_le
        dsimp only [R]; omega
      have hk_lt_div : (k : ℝ) < ((q : ℝ) - (p : ℝ)) / H := by
        by_contra hge; push Not at hge
        have h2 : ⌈((q : ℝ) - (p : ℝ)) / H⌉₊ ≤ k := Nat.ceil_le.mpr hge
        omega
      have hlo : ⌊(p : ℝ) + (k : ℝ) * H⌋₊ < q := by
        rw [Nat.floor_lt (by positivity)]
        have := (lt_div_iff₀ hH_pos).mp hk_lt_div
        linarith
      have hhi : q ≤ ⌊(p : ℝ) + (k : ℝ) * H + H⌋₊ := by
        refine Nat.le_floor ?_
        have h1 : ((q : ℝ) - (p : ℝ)) / H ≤ ((k + 1 : ℕ) : ℝ) := by
          rw [hk1]; exact Nat.le_ceil _
        have h2 := (div_le_iff₀ hH_pos).mp h1
        push_cast at h2; linarith
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_R,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hqp, hqmod⟩⟩
    have hsh_bd : ∀ k ∈ Finset.range R,
        T * (n.totient : ℝ) * ∑ q ∈ sh k, term q ≤
          (C_BT / (2 * Real.log ((n : ℝ) * T))) * Real.exp (-((k : ℝ) ^ 2) / 4) := by
      intro k hk
      have hk_lt_T : (k : ℝ) < T := by
        have h1 : k < ⌈T⌉₊ := Finset.mem_range.mp hk
        by_contra hge; push Not at hge
        have h2 : ⌈T⌉₊ ≤ k := Nat.ceil_le.mpr hge
        omega
      have hterm_le : ∀ q ∈ sh k, term q ≤ (p : ℝ)⁻¹ * Real.exp (-((k : ℝ) ^ 2) / 4) := by
        intro q hq
        have hqgt : ⌊(p : ℝ) + (k : ℝ) * H⌋₊ < q :=
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
        have hq_gt_r : (p : ℝ) + (k : ℝ) * H < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hqgt
        have hq_gt_p : (p : ℝ) < (q : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) k, hH_pos]
        have hinv : (q : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ := inv_anti₀ hp_pos hq_gt_p.le
        have hu_le1 : (k : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr hk_lt_T.le
        have hratio_ge : 1 + (k : ℝ) / T ≤ (q : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]
          have : (1 + (k : ℝ) / T) * (p : ℝ) = (p : ℝ) + (k : ℝ) * H := by
            dsimp only [H]; field_simp [hT_pos.ne']
          linarith
        have hlog_ge : (k : ℝ) / (2 * T) ≤ Real.log ((q : ℝ) / (p : ℝ)) := by
          have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + (k : ℝ) / T)
          have h2 : 1 - (1 + (k : ℝ) / T)⁻¹ = ((k : ℝ) / T) / (1 + (k : ℝ) / T) := by
            have hne : (1 + (k : ℝ) / T) ≠ 0 := by positivity
            field_simp [hne]; ring
          have h3 : (k : ℝ) / (2 * T) ≤ ((k : ℝ) / T) / (1 + (k : ℝ) / T) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hT_eq : (k : ℝ) * (1 + (k : ℝ) / T) = (k : ℝ) + (k : ℝ) ^ 2 / T := by ring
            have hR_eq : (k : ℝ) / T * (2 * T) = 2 * (k : ℝ) := by field_simp [hT_pos.ne']
            have hsq_le : (k : ℝ) ^ 2 / T ≤ (k : ℝ) := by
              rw [div_le_iff₀ hT_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
            linarith
          have h4 := Real.log_le_log (by positivity) hratio_ge
          linarith
        have hexp_le : Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) ≤
            Real.exp (-((k : ℝ) ^ 2) / 4) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq := pow_le_pow_left₀ (by positivity) hlog_ge 2
          have hmul : T ^ 2 * ((k : ℝ) / (2 * T)) ^ 2 = (k : ℝ) ^ 2 / 4 := by
            field_simp [hT_pos.ne']; ring
          have h3 := mul_le_mul_of_nonneg_left hsq (sq_nonneg T)
          linarith
        dsimp only [term]
        exact mul_le_mul hinv hexp_le (Real.exp_pos _).le (inv_nonneg.mpr hp_pos.le)
      have hcard := hBT_shell (A := (p : ℝ) + (k : ℝ) * H) (Y := H) (by positivity) hH_big
      calc T * (n.totient : ℝ) * ∑ q ∈ sh k, term q
          ≤ T * (n.totient : ℝ) * (((sh k).card : ℝ) *
              ((p : ℝ)⁻¹ * Real.exp (-((k : ℝ) ^ 2) / 4))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (Finset.sum_le_sum hterm_le).trans_eq (by simp)
        _ ≤ T * (n.totient : ℝ) *
              ((C_BT * H / (2 * (n.totient : ℝ) * Real.log ((n : ℝ) * T))) *
                ((p : ℝ)⁻¹ * Real.exp (-((k : ℝ) ^ 2) / 4))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
              (by positivity)
        _ = (C_BT / (2 * Real.log ((n : ℝ) * T))) * Real.exp (-((k : ℝ) ^ 2) / 4) := by
            dsimp only [H]
            field_simp [hT_pos.ne', htot_pos.ne', hp_pos.ne', hlog_nT_pos.ne']
    calc T * (n.totient : ℝ) * ∑ q ∈ S_near_hi, term q
        ≤ T * (n.totient : ℝ) * ∑ k ∈ Finset.range R, ∑ q ∈ sh k, term q :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg hcov fun q _ _ => hterm_nn q).trans
              (hbiUnion_le _ _)) (by positivity)
      _ = ∑ k ∈ Finset.range R, T * (n.totient : ℝ) * ∑ q ∈ sh k, term q := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range R,
            (C_BT / (2 * Real.log ((n : ℝ) * T))) * Real.exp (-((k : ℝ) ^ 2) / 4) :=
          Finset.sum_le_sum hsh_bd
      _ = (C_BT / (2 * Real.log ((n : ℝ) * T))) *
            ∑ k ∈ Finset.range R, Real.exp (-((k : ℝ) ^ 2) / 4) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_BT / (2 * Real.log ((n : ℝ) * T))) * 9 :=
          mul_le_mul_of_nonneg_left (hsum_exp_k R) (by positivity)
      _ = (9 / 2 : ℝ) * C_BT / Real.log ((n : ℝ) * T) := by ring
  -- Piece 2: `p / 2 ≤ q < p` using downward shells `(p - (k + 1) * H, p - k * H]`.
  have hb2 : T * (n.totient : ℝ) * ∑ q ∈ S_near_lo, term q ≤
      9 * C_BT / Real.log ((n : ℝ) * T) := by
    set R : ℕ := ⌊T / 2⌋₊ + 1
    let sh : ℕ → Finset ℕ := fun k =>
      ((Finset.Ioc ⌊(p : ℝ) - ((k + 1 : ℕ) : ℝ) * H⌋₊ ⌊(p : ℝ) - (k : ℝ) * H⌋₊).filter
        (fun q => q.Prime ∧ q ≡ p [MOD n])).filter (fun q => (p : ℝ) / 2 ≤ (q : ℝ))
    have hcov : S_near_lo ⊆ (Finset.range R).biUnion sh := by
      intro q hq
      obtain ⟨hqSp, hqhalf, hqlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqS, hqmod⟩ := Finset.mem_filter.mp hqSp
      have hqp := (hS q hqS).1
      set k : ℕ := ⌊((p : ℝ) - (q : ℝ)) / H⌋₊
      have hdiff_nn : 0 ≤ ((p : ℝ) - (q : ℝ)) / H :=
        div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hqlt.le)) hH_pos.le
      have hk_lt_R : k < R := by
        have hdiff_le : ((p : ℝ) - (q : ℝ)) / H ≤ T / 2 := by
          rw [div_le_iff₀ hH_pos]
          dsimp only [H]; field_simp [hT_pos.ne']; linarith
        have hkle : k ≤ ⌊T / 2⌋₊ := Nat.floor_mono hdiff_le
        dsimp only [R]; omega
      have hA_nn : 0 ≤ (p : ℝ) - ((k + 1 : ℕ) : ℝ) * H := by
        have hkH : (k : ℝ) * H ≤ (p : ℝ) / 2 := by
          have := (le_div_iff₀ hH_pos).mp (Nat.floor_le hdiff_nn)
          linarith
        have hH_le : H ≤ (p : ℝ) / 2 := by
          dsimp only [H]
          exact div_le_div_of_nonneg_left hp_pos.le (by norm_num) hT
        push_cast; linarith
      have hlo : ⌊(p : ℝ) - ((k + 1 : ℕ) : ℝ) * H⌋₊ < q := by
        rw [Nat.floor_lt hA_nn]
        have h1 : ((p : ℝ) - (q : ℝ)) / H < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 := (div_lt_iff₀ hH_pos).mp h1
        push_cast; linarith
      have hhi : q ≤ ⌊(p : ℝ) - (k : ℝ) * H⌋₊ := by
        refine Nat.le_floor ?_
        have h1 := (le_div_iff₀ hH_pos).mp (Nat.floor_le hdiff_nn)
        linarith
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_R,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hqp, hqmod⟩, hqhalf⟩⟩
    have hsh_bd : ∀ k ∈ Finset.range R,
        T * (n.totient : ℝ) * ∑ q ∈ sh k, term q ≤
          (C_BT / Real.log ((n : ℝ) * T)) * Real.exp (-((k : ℝ) ^ 2) / 4) := by
      intro k hk
      have hk_le_halfT : (k : ℝ) ≤ T / 2 := by
        have hk1 : k ≤ ⌊T / 2⌋₊ := by dsimp only [R] at hk; have := Finset.mem_range.mp hk; omega
        exact (Nat.cast_le.mpr hk1).trans (Nat.floor_le (by linarith))
      have hA_nn : 0 ≤ (p : ℝ) - ((k + 1 : ℕ) : ℝ) * H := by
        have hkH : (k : ℝ) * H ≤ (p : ℝ) / 2 := by
          dsimp only [H]
          calc (k : ℝ) * ((p : ℝ) / T) ≤ (T / 2) * ((p : ℝ) / T) :=
                mul_le_mul_of_nonneg_right hk_le_halfT (by positivity)
            _ = (p : ℝ) / 2 := by field_simp [hT_pos.ne']
        have hH_le : H ≤ (p : ℝ) / 2 := by
          dsimp only [H]; exact div_le_div_of_nonneg_left hp_pos.le (by norm_num) hT
        push_cast; linarith
      have hterm_le : ∀ q ∈ sh k, term q ≤ (2 * (p : ℝ)⁻¹) * Real.exp (-((k : ℝ) ^ 2) / 4) := by
        intro q hq
        obtain ⟨hq1, hqhalf⟩ := Finset.mem_filter.mp hq
        have hq_le_fl : q ≤ ⌊(p : ℝ) - (k : ℝ) * H⌋₊ :=
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).2
        have hq_le_r : (q : ℝ) ≤ (p : ℝ) - (k : ℝ) * H :=
          (Nat.cast_le.mpr hq_le_fl).trans (Nat.floor_le (by push_cast at hA_nn; linarith))
        have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
        have hinv : (q : ℝ)⁻¹ ≤ 2 * (p : ℝ)⁻¹ := by
          calc (q : ℝ)⁻¹ ≤ ((p : ℝ) / 2)⁻¹ := inv_anti₀ (by linarith) hqhalf
            _ = 2 * (p : ℝ)⁻¹ := by field_simp [hp_pos.ne']
        have hratio_le : (q : ℝ) / (p : ℝ) ≤ 1 - (k : ℝ) / T := by
          rw [div_le_iff₀ hp_pos]
          have : (1 - (k : ℝ) / T) * (p : ℝ) = (p : ℝ) - (k : ℝ) * H := by
            dsimp only [H]; field_simp [hT_pos.ne']
          linarith
        have hlog_le : Real.log ((q : ℝ) / (p : ℝ)) ≤ -((k : ℝ) / T) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
          linarith
        have hlog_sq : ((k : ℝ) / T) ^ 2 ≤ (Real.log ((q : ℝ) / (p : ℝ))) ^ 2 := by
          have h1 : (k : ℝ) / T ≤ -Real.log ((q : ℝ) / (p : ℝ)) := by linarith
          have h2 := pow_le_pow_left₀ (by positivity) h1 2
          simpa using h2
        have hexp_le : Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) ≤
            Real.exp (-((k : ℝ) ^ 2) / 4) := by
          refine Real.exp_le_exp.mpr ?_
          have hmul : T ^ 2 * ((k : ℝ) / T) ^ 2 = (k : ℝ) ^ 2 := by
            field_simp [hT_pos.ne']
          have h3 := mul_le_mul_of_nonneg_left hlog_sq (sq_nonneg T)
          nlinarith [sq_nonneg (k : ℝ)]
        dsimp only [term]
        exact mul_le_mul hinv hexp_le (Real.exp_pos _).le (by positivity)
      have hcard_le : ((sh k).card : ℝ) ≤
          C_BT * H / (2 * (n.totient : ℝ) * Real.log ((n : ℝ) * T)) := by
        have hsub : sh k ⊆ (Finset.Ioc ⌊(p : ℝ) - ((k + 1 : ℕ) : ℝ) * H⌋₊
            ⌊(p : ℝ) - ((k + 1 : ℕ) : ℝ) * H + H⌋₊).filter (fun q => q.Prime ∧ q ≡ p [MOD n]) := by
          have heq : (p : ℝ) - ((k + 1 : ℕ) : ℝ) * H + H = (p : ℝ) - (k : ℝ) * H := by
            push_cast; ring
          rw [heq]
          exact Finset.filter_subset _ _
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hBT_shell hA_nn hH_big)
      calc T * (n.totient : ℝ) * ∑ q ∈ sh k, term q
          ≤ T * (n.totient : ℝ) * (((sh k).card : ℝ) *
              ((2 * (p : ℝ)⁻¹) * Real.exp (-((k : ℝ) ^ 2) / 4))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (Finset.sum_le_sum hterm_le).trans_eq (by simp)
        _ ≤ T * (n.totient : ℝ) *
              ((C_BT * H / (2 * (n.totient : ℝ) * Real.log ((n : ℝ) * T))) *
                ((2 * (p : ℝ)⁻¹) * Real.exp (-((k : ℝ) ^ 2) / 4))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (by positivity))
              (by positivity)
        _ = (C_BT / Real.log ((n : ℝ) * T)) * Real.exp (-((k : ℝ) ^ 2) / 4) := by
            dsimp only [H]
            field_simp [hT_pos.ne', htot_pos.ne', hp_pos.ne', hlog_nT_pos.ne']
    calc T * (n.totient : ℝ) * ∑ q ∈ S_near_lo, term q
        ≤ T * (n.totient : ℝ) * ∑ k ∈ Finset.range R, ∑ q ∈ sh k, term q :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg hcov fun q _ _ => hterm_nn q).trans
              (hbiUnion_le _ _)) (by positivity)
      _ = ∑ k ∈ Finset.range R, T * (n.totient : ℝ) * ∑ q ∈ sh k, term q := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range R,
            (C_BT / Real.log ((n : ℝ) * T)) * Real.exp (-((k : ℝ) ^ 2) / 4) :=
          Finset.sum_le_sum hsh_bd
      _ = (C_BT / Real.log ((n : ℝ) * T)) *
            ∑ k ∈ Finset.range R, Real.exp (-((k : ℝ) ^ 2) / 4) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_BT / Real.log ((n : ℝ) * T)) * 9 :=
          mul_le_mul_of_nonneg_left (hsum_exp_k R) (by positivity)
      _ = 9 * C_BT / Real.log ((n : ℝ) * T) := by ring
  have hb3 : T * (n.totient : ℝ) * ∑ q ∈ S_far_hi, term q ≤
      2 * C_BT / Real.log ((n : ℝ) * T) :=
    kernel_far_hi_le hCBT_pos hT hX₁ hS hp hBT_shell
  have hb4 : T * (n.totient : ℝ) * ∑ q ∈ S_far_lo, term q ≤
      2 * C_BT / Real.log ((n : ℝ) * T) :=
    kernel_far_lo_le hCBT_pos hT hX₁ hS hp hBT_shell
  -- Combine all five pieces.
  have hcomb : T * (n.totient : ℝ) * ∑ q ∈ Sp, term q ≤
      (n : ℝ) * T / X₁ + (35 / 2 : ℝ) * C_BT / Real.log ((n : ℝ) * T) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_split (by positivity : 0 ≤ T * (n.totient : ℝ))
    have hadd : (9 / 2 : ℝ) * C_BT / Real.log ((n : ℝ) * T) +
          9 * C_BT / Real.log ((n : ℝ) * T) +
          2 * C_BT / Real.log ((n : ℝ) * T) +
          2 * C_BT / Real.log ((n : ℝ) * T) =
        (35 / 2 : ℝ) * C_BT / Real.log ((n : ℝ) * T) := by ring
    linarith
  have hc1 : 1 ≤ max 1 (40 * C_BT) := le_max_left _ _
  have hc2 : (35 / 2 : ℝ) * C_BT ≤ max 1 (40 * C_BT) :=
    (by linarith : (35 / 2 : ℝ) * C_BT ≤ 40 * C_BT).trans (le_max_right _ _)
  have h1 : (n : ℝ) * T / X₁ ≤ max 1 (40 * C_BT) * ((n : ℝ) * T / X₁) :=
    le_mul_of_one_le_left (by positivity) hc1
  have h2 : (35 / 2 : ℝ) * C_BT / Real.log ((n : ℝ) * T) ≤
      max 1 (40 * C_BT) * (1 / Real.log ((n : ℝ) * T)) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hc2 hlog_nT_pos.le
  linarith


end Papers.arxiv_2202_07961

end
