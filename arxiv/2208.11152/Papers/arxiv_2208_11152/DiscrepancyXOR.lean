module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_11152.Main
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shaltiel's XOR Lemma for Discrepancy and Non-Vacuity Witnesses (`proof_disc.tex`)

This module formalizes Appendix A (`proof_disc.tex:1-30`) of Huacheng Yu, *Strong XOR Lemma for
Communication with Bounded Rounds* (`arXiv:2208.11152`), deriving Shaltiel's XOR lemma for
uniform-distribution discrepancy from `thm_main` at `r = 2`, together with Lindsey's lemma for
the mod-2 inner product function and unconditional non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Appendix A: Shaltiel's XOR Lemma for Discrepancy (`proof_disc.tex:1-30`) -/

section ShaltielXOR

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- Explicit multiplicative constant `C_disc = 2 ^ (64 * cMain ^ 2 + 4)` for Shaltiel's XOR
lemma (`proof_disc.tex:10`). -/
@[expose] noncomputable def shaltielConst : ℝ := (2 : ℝ) ^ (64 * cMain ^ 2 + 4)

/-- Explicit exponent constant `c_disc = 2⁻¹² / (32 * cMain)` for Shaltiel's XOR lemma
(`proof_disc.tex:10`). -/
@[expose] noncomputable def shaltielExp : ℝ := (2 : ℝ) ^ (-12 : ℤ) / (32 * cMain)

/-- `discrepancy` under any `PMF` is at most `1`. -/
private theorem discrepancy_le_one {A B : Type*} [Finite A] [Finite B]
    (ν : PMF (A × B)) (g : A → B → Bool) :
    Cslib.Communication.discrepancy ν g ≤ 1 := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  obtain ⟨S, T, hST⟩ := Cslib.Communication.exists_abs_sum_eq_discrepancy ν g
  rw [← hST]
  calc
    |∑ x ∈ S, ∑ y ∈ T, (ν (x, y)).toReal * Cslib.BitString.signVal (g x y)|
      ≤ ∑ x ∈ S, |∑ y ∈ T, (ν (x, y)).toReal * Cslib.BitString.signVal (g x y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S, ∑ y ∈ T, |(ν (x, y)).toReal * Cslib.BitString.signVal (g x y)| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ S, ∑ y ∈ T, (ν (x, y)).toReal := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, Cslib.BitString.abs_signVal, mul_one]
    _ ≤ ∑ x : A, ∑ y : B, (ν (x, y)).toReal := by
        refine Finset.sum_le_univ_sum_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ =>
          ENNReal.toReal_nonneg) |>.trans' (Finset.sum_le_sum fun x _ =>
            Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg)
    _ = 1 := by
        rw [← Fintype.sum_prod_type (fun q : A × B => (ν q).toReal),
          Cslib.Probability.PMF.sum_toReal]

/-- Appendix A (`proof_disc.tex:1-30`): Shaltiel's XOR lemma for uniform-distribution discrepancy
follows from `thm_main` at `r = 2`, `abs_two_mul_sucProb_sub_one_le_discrepancy`, and
`half_add_discrepancy_div_two_le_maxSuccessProb`. -/
theorem shaltiel_xor_lemma {n : ℕ} (hn : 2 ≤ n) (f : X → Y → Bool) :
    let μ := PMF.uniformOfFintype (X × Y)
    Cslib.Communication.discrepancy (prodDist μ n) (xorFun f n) ≤
      (shaltielConst * Cslib.Communication.discrepancy μ f) ^ (shaltielExp * (n : ℝ)) := by
  intro μ
  set d : ℝ := Cslib.Communication.discrepancy μ f
  set dn : ℝ := Cslib.Communication.discrepancy (prodDist μ n) (xorFun f n)
  have hd_nn : 0 ≤ d := Cslib.Communication.discrepancy_nonneg
  have hdn_nn : 0 ≤ dn := Cslib.Communication.discrepancy_nonneg
  have hdn_le1 : dn ≤ 1 := discrepancy_le_one (prodDist μ n) (xorFun f n)
  have hC_pos : 0 < shaltielConst := Real.rpow_pos_of_pos two_pos _
  have hc_pos : 0 < shaltielExp := by unfold shaltielExp; rw [cMain_eq]; positivity
  by_cases hd0 : d = 0
  · -- Degenerate case `d = 0`: `thm_main` for arbitrarily small `α > 0` forces `dn = 0`.
    have hdn0 : dn = 0 := by
      by_contra hne
      have hdn_pos : 0 < dn := lt_of_le_of_ne hdn_nn (Ne.symm hne)
      set α : ℝ := min ((2 : ℝ) ^ (-(cMain * 2 + 1)))
        ((dn / 2) ^ ((2 : ℝ) ^ (12 : ℕ) / (n : ℝ)))
      have hα0 : 0 < α := lt_min (Real.rpow_pos_of_pos two_pos _)
        (Real.rpow_pos_of_pos (by linarith) _)
      have hα_ub : α < (2 : ℝ) ^ (-(cMain * (2 : ℕ))) := by
        calc
          α ≤ (2 : ℝ) ^ (-(cMain * 2 + 1)) := min_le_left ..
          _ < (2 : ℝ) ^ (-(cMain * (2 : ℕ))) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
      set C : ℝ := 2 * cMain * Real.logb 2 ((2 : ℝ) / α)
      have hC_nn : 0 ≤ C := by
        have hα1 : α < 1 := cMain_alpha_lt_one (r := 2) le_rfl hα_ub
        have h2α : 1 ≤ (2 : ℝ) / α := by rw [one_le_div hα0]; linarith
        exact mul_nonneg (by rw [cMain_eq]; norm_num) (Real.logb_nonneg (by norm_num) h2α)
      have hsuc : maxSuccessProb μ f C C 2 ≤ 1 / 2 + α / 2 := by
        rw [maxSuccessProb_le_iff hC_nn hC_nn]
        intro p hp
        have habs := abs_two_mul_sucProb_sub_one_le_discrepancy p μ f hC_nn hC_nn hp
        have h0 : |2 * p.sucProb μ f - 1| ≤ 0 := by simpa [d, hd0] using habs
        linarith [(abs_le.mp h0).2]
      have hmain := thm_main_ge_two (r := 2) le_rfl hn hα0 hα_ub le_rfl le_rfl μ f hsuc
      have h1_le :
          (1 : ℝ) ≤ (2 : ℝ) ^ (-8 : ℤ) * ((2 : ℕ) : ℝ)⁻¹ * (n : ℝ) * C := by
        have hlog_gt := cMain_log_alpha_gt_const (r := 2) le_rfl hα0 hα_ub
        have hlog_ge := (cMain_log_r_div_alpha_bounds (r := 2) le_rfl hα0 hα_ub).1
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [C]; rw [cMain_eq] at *; push_cast; norm_num; nlinarith
      have hdisc_le :=
        (half_add_discrepancy_div_two_le_maxSuccessProb (prodDist μ n) (xorFun f n)).trans
          ((maxSuccessProb_mono zero_le_one zero_le_one h1_le h1_le).trans hmain)
      have hα_pow : α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) ≤ dn / 2 := by
        calc
          α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ))
            ≤ ((dn / 2) ^ ((2 : ℝ) ^ (12 : ℕ) / (n : ℝ))) ^
                ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) :=
              Real.rpow_le_rpow hα0.le (min_le_right ..) (by positivity)
          _ = (dn / 2) ^ (((2 : ℝ) ^ (12 : ℕ) / (n : ℝ)) *
                ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ))) :=
              (Real.rpow_mul (by linarith) _ _).symm
          _ = dn / 2 := by
              have hexp :
                  ((2 : ℝ) ^ (12 : ℕ) / (n : ℝ)) *
                    ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) = 1 := by
                have hn0 : (n : ℝ) ≠ 0 := by positivity
                have h212 : (2 : ℝ) ^ (12 : ℕ) * (2 : ℝ) ^ (-12 : ℤ) = 1 := by norm_num
                calc
                  _ = ((2 : ℝ) ^ (12 : ℕ) * (2 : ℝ) ^ (-12 : ℤ)) *
                        ((n : ℝ) / (n : ℝ)) := by ring
                  _ = 1 := by rw [h212, div_self hn0, mul_one]
              rw [hexp, Real.rpow_one]
      change 1 / 2 + dn / 2 ≤ 1 / 2 + α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) / 2 at hdisc_le
      linarith
    rw [hdn0, hd0, mul_zero, Real.zero_rpow (by positivity)]
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
    by_cases hsmall : d < (2 : ℝ) ^ (-(64 * cMain ^ 2 + 4))
    · -- Small discrepancy regime (`proof_disc.tex:21-30`): apply `thm_main` at `r = 2`.
      have hd1 : d < 1 := lt_trans hsmall
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [cMain_eq]; norm_num))
      set C : ℝ := (1 / 4 : ℝ) * Real.logb 2 (1 / d)
      set α : ℝ := d ^ ((1 : ℝ) / (32 * cMain))
      have hα0 : 0 < α := Real.rpow_pos_of_pos hd_pos _
      have hlogd_gt : 64 * cMain ^ 2 + 4 < Real.logb 2 (1 / d) := by
        have h1 : (2 : ℝ) ^ (64 * cMain ^ 2 + 4) < 1 / d := by
          rw [lt_div_iff₀ hd_pos]
          have hmul := mul_lt_mul_of_pos_right hsmall
            (Real.rpow_pos_of_pos two_pos (64 * cMain ^ 2 + 4))
          rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero] at hmul
          linarith
        have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
          (Real.rpow_pos_of_pos two_pos _) h1
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
      have hC_nn : 0 ≤ C := by dsimp only [C]; rw [cMain_eq] at hlogd_gt; linarith
      have hα_ub : α < (2 : ℝ) ^ (-(cMain * (2 : ℕ))) := by
        dsimp only [α]
        calc
          d ^ ((1 : ℝ) / (32 * cMain))
            < ((2 : ℝ) ^ (-(64 * cMain ^ 2 + 4))) ^ ((1 : ℝ) / (32 * cMain)) :=
              Real.rpow_lt_rpow hd_pos.le hsmall (by rw [cMain_eq]; positivity)
          _ = (2 : ℝ) ^ (-(64 * cMain ^ 2 + 4) * ((1 : ℝ) / (32 * cMain))) :=
              (Real.rpow_mul two_pos.le _ _).symm
          _ < (2 : ℝ) ^ (-(cMain * (2 : ℕ))) :=
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by rw [cMain_eq]; push_cast; norm_num)
      have hC_ge : 2 * cMain * Real.logb 2 (((2 : ℕ) : ℝ) / α) ≤ C := by
        have hlog2α : Real.logb 2 (((2 : ℕ) : ℝ) / α) =
            1 + (1 / (32 * cMain)) * Real.logb 2 (1 / d) := by
          push_cast
          rw [show (2 : ℝ) / α = 2 * (1 / α) by ring,
            Real.logb_mul (by norm_num) (one_div_pos.mpr hα0).ne',
            Real.logb_self_eq_one (by norm_num)]
          congr 1
          dsimp only [α]
          rw [Real.logb_div one_ne_zero (Real.rpow_pos_of_pos hd_pos _).ne',
            Real.logb_div one_ne_zero hd_pos.ne', Real.logb_one, zero_sub, zero_sub,
            Real.logb_rpow_eq_mul_logb_of_pos hd_pos]
          ring
        rw [hlog2α]
        dsimp only [C]
        rw [cMain_eq] at hlogd_gt ⊢
        linarith
      -- Single-copy 2-round bound: `maxSuccessProb μ f C C 2 ≤ 1/2 + d^(1/2)/2 ≤ 1/2 + α/2`.
      have hsuc : maxSuccessProb μ f C C 2 ≤ 1 / 2 + α / 2 := by
        rw [maxSuccessProb_le_iff hC_nn hC_nn]
        intro p hp
        have habs := abs_two_mul_sucProb_sub_one_le_discrepancy p μ f hC_nn hC_nn hp
        have h2pow : (2 : ℝ) ^ (((2 + 1) / 2 : ℕ) * C + (2 / 2 : ℕ) * C) * d =
            d ^ ((1 / 2 : ℝ)) := by
          have hexp : (((2 + 1) / 2 : ℕ) : ℝ) * C + ((2 / 2 : ℕ) : ℝ) * C =
              Real.logb 2 (1 / d) * (1 / 2 : ℝ) := by
            dsimp only [C]; norm_num; ring
          calc
            (2 : ℝ) ^ ((((2 + 1) / 2 : ℕ) : ℝ) * C + ((2 / 2 : ℕ) : ℝ) * C) * d
              = ((2 : ℝ) ^ Real.logb 2 (1 / d)) ^ (1 / 2 : ℝ) * d := by
                rw [hexp, Real.rpow_mul two_pos.le]
            _ = d ^ (-(1 / 2 : ℝ)) * d ^ (1 : ℝ) := by
                rw [Real.rpow_logb two_pos (by norm_num) (one_div_pos.mpr hd_pos),
                  one_div, Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le, Real.rpow_one]
            _ = d ^ ((1 / 2 : ℝ)) := by
                rw [← Real.rpow_add hd_pos]; congr 1; norm_num
        have hd_half_le_α : d ^ ((1 / 2 : ℝ)) ≤ α :=
          Real.rpow_le_rpow_of_exponent_ge hd_pos hd1.le (by rw [cMain_eq]; norm_num)
        have h1 : 2 * p.sucProb μ f - 1 ≤ α :=
          ((le_abs_self _).trans habs).trans (by rw [h2pow]; exact hd_half_le_α)
        linarith
      have hmain := thm_main_ge_two (r := 2) le_rfl hn hα0 hα_ub hC_ge hC_ge μ f hsuc
      have h1_le :
          (1 : ℝ) ≤ (2 : ℝ) ^ (-8 : ℤ) * ((2 : ℕ) : ℝ)⁻¹ * (n : ℝ) * C := by
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hC_big : (1024 : ℝ) ≤ C := by
          dsimp only [C]; rw [cMain_eq] at hlogd_gt; linarith only [hlogd_gt]
        have h28 : (2 : ℝ) ^ (-8 : ℤ) * ((2 : ℕ) : ℝ)⁻¹ = 1 / 512 := by norm_num
        rw [h28]; nlinarith only [hnR, hC_big]
      have hdisc_le :=
        (half_add_discrepancy_div_two_le_maxSuccessProb (prodDist μ n) (xorFun f n)).trans
          ((maxSuccessProb_mono zero_le_one zero_le_one h1_le h1_le).trans hmain)
      change 1 / 2 + dn / 2 ≤ 1 / 2 + α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) / 2 at hdisc_le
      have hdn_le_α : dn ≤ α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) := by
        have h := hdisc_le
        generalize α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) = A at h ⊢
        linarith only [h]
      have hα_eq : α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) = d ^ (shaltielExp * (n : ℝ)) := by
        dsimp only [α, shaltielExp]
        rw [← Real.rpow_mul hd_pos.le]
        congr 1; ring
      have hC_ge1 : (1 : ℝ) ≤ shaltielConst :=
        Real.one_le_rpow (by norm_num) (by rw [cMain_eq]; positivity)
      calc
        dn ≤ d ^ (shaltielExp * (n : ℝ)) := by rwa [← hα_eq]
        _ ≤ (shaltielConst * d) ^ (shaltielExp * (n : ℝ)) :=
          Real.rpow_le_rpow hd_pos.le (by nlinarith) (by positivity)
    · -- Large discrepancy regime: `shaltielConst * d ≥ 1`, so RHS `≥ 1 ≥ dn`.
      push Not at hsmall
      have hge1 : 1 ≤ shaltielConst * d := by
        dsimp only [shaltielConst]
        have hmul := mul_le_mul_of_nonneg_left hsmall
          (Real.rpow_nonneg two_pos.le (64 * cMain ^ 2 + 4))
        rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero] at hmul
        exact hmul
      exact hdn_le1.trans (Real.one_le_rpow hge1 (by positivity))

end ShaltielXOR

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses (Lindsey's Lemma) -/

section NonVacuityWitnesses

/-- Inner product modulo 2 on `Fin m → Bool`. -/
@[expose] def innerProdMod2 (m : ℕ) (x y : Fin m → Bool) : Bool :=
  Fin.foldl m (fun acc i => xor acc (x i && y i)) false

/-- Sign factorization of `innerProdMod2`. -/
private theorem signVal_innerProdMod2 :
    ∀ (m : ℕ) (x y : Fin m → Bool),
      Cslib.BitString.signVal (innerProdMod2 m x y) =
        ∏ i : Fin m, Cslib.BitString.signVal (x i && y i)
  | 0, _, _ => by simp [innerProdMod2, Cslib.BitString.signVal]
  | m + 1, x, y => by
    unfold innerProdMod2
    rw [Fin.foldl_succ_last, Fin.prod_univ_castSucc]
    have hxor : ∀ a b : Bool,
        Cslib.BitString.signVal (xor a b) =
          Cslib.BitString.signVal a * Cslib.BitString.signVal b := by
      intro a b; cases a <;> cases b <;> simp [Cslib.BitString.signVal]
    rw [hxor]
    exact congrArg (· * _)
      (signVal_innerProdMod2 m (fun i => x i.castSucc) (fun i => y i.castSucc))

/-- Lindsey's lemma: the uniform-distribution discrepancy of `innerProdMod2 m` is at most
`2 ^ (-(m : ℝ) / 2)`. -/
theorem discrepancy_innerProdMod2_le (m : ℕ) :
    Cslib.Communication.discrepancy (PMF.uniformOfFintype ((Fin m → Bool) × (Fin m → Bool)))
      (innerProdMod2 m) ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) := by
  classical
  let V := Fin m → Bool
  have hcardV : (Fintype.card V : ℝ) = (2 : ℝ) ^ m := by
    simp [V, Fintype.card_pi, Fintype.card_bool]
  have hunif : ∀ q : V × V,
      (PMF.uniformOfFintype (V × V) q).toReal = ((2 : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ := by
    intro q
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Nat.cast_mul, hcardV]
  -- Character orthogonality on `V`.
  have horth : ∀ y₁ y₂ : V,
      (∑ x : V, Cslib.BitString.signVal (innerProdMod2 m x y₁) *
        Cslib.BitString.signVal (innerProdMod2 m x y₂)) =
        if y₁ = y₂ then (2 : ℝ) ^ m else 0 := by
    intro y₁ y₂
    have hrew : ∀ x : V,
        Cslib.BitString.signVal (innerProdMod2 m x y₁) *
          Cslib.BitString.signVal (innerProdMod2 m x y₂) =
        ∏ i : Fin m, (Cslib.BitString.signVal (x i && y₁ i) *
          Cslib.BitString.signVal (x i && y₂ i)) := fun x => by
      rw [signVal_innerProdMod2, signVal_innerProdMod2, Finset.prod_mul_distrib]
    simp_rw [hrew]
    rw [← Fintype.prod_sum fun (i : Fin m) (b : Bool) =>
      Cslib.BitString.signVal (b && y₁ i) * Cslib.BitString.signVal (b && y₂ i)]
    have hcoord : ∀ i : Fin m,
        (∑ b : Bool, Cslib.BitString.signVal (b && y₁ i) *
          Cslib.BitString.signVal (b && y₂ i)) = if y₁ i = y₂ i then (2 : ℝ) else 0 := by
      intro i; rw [Fintype.sum_bool]
      cases y₁ i <;> cases y₂ i <;> simp [Cslib.BitString.signVal] <;> norm_num
    simp_rw [hcoord]
    by_cases h : y₁ = y₂
    · subst h; simp
    · rw [ite_eq_right h]
      have hex : ∃ i : Fin m, y₁ i ≠ y₂ i := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  obtain ⟨A, B, hAB⟩ := Cslib.Communication.exists_abs_sum_eq_discrepancy
    (PMF.uniformOfFintype (V × V)) (innerProdMod2 m)
  rw [← hAB]
  set S : ℝ := ∑ x ∈ A, ∑ y ∈ B, Cslib.BitString.signVal (innerProdMod2 m x y)
  have hS_eq : (∑ x ∈ A, ∑ y ∈ B,
      (PMF.uniformOfFintype (V × V) (x, y)).toReal *
        Cslib.BitString.signVal (innerProdMod2 m x y)) =
      ((2 : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ * S := by
    simp_rw [hunif, ← Finset.mul_sum]; rfl
  have hS_sq : S ^ 2 ≤ (2 : ℝ) ^ (3 * m) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ))
      (fun x => ∑ y ∈ B, Cslib.BitString.signVal (innerProdMod2 m x y))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum_all :
        (∑ x ∈ A, (∑ y ∈ B, Cslib.BitString.signVal (innerProdMod2 m x y)) ^ 2) ≤
        ∑ x : V, (∑ y ∈ B, Cslib.BitString.signVal (innerProdMod2 m x y)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hparseval : (∑ x : V, (∑ y ∈ B, Cslib.BitString.signVal (innerProdMod2 m x y)) ^ 2) =
        (B.card : ℝ) * (2 : ℝ) ^ m := by
      have hsq : ∀ x : V, (∑ y ∈ B, Cslib.BitString.signVal (innerProdMod2 m x y)) ^ 2 =
          ∑ y₁ ∈ B, ∑ y₂ ∈ B,
            Cslib.BitString.signVal (innerProdMod2 m x y₁) *
              Cslib.BitString.signVal (innerProdMod2 m x y₂) := fun x => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ => Finset.mul_sum ..
      simp_rw [hsq]
      rw [Finset.sum_comm]
      trans ∑ y₁ ∈ B, ∑ y₂ ∈ B,
          ∑ x : V, Cslib.BitString.signVal (innerProdMod2 m x y₁) *
            Cslib.BitString.signVal (innerProdMod2 m x y₂)
      · refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
      · simp_rw [horth]
        have hinner : ∀ y₁ ∈ B,
            (∑ y₂ ∈ B, if y₁ = y₂ then (2 : ℝ) ^ m else 0) = (2 : ℝ) ^ m := by
          intro y₁ hy₁
          rw [Finset.sum_eq_single y₁]
          · simp
          · intro y₂ _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd hy₁ hnot
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hA_le : (A.card : ℝ) ≤ (2 : ℝ) ^ m := by
      rw [← hcardV]; exact_mod_cast Finset.card_le_univ A
    have hB_le : (B.card : ℝ) ≤ (2 : ℝ) ^ m := by
      rw [← hcardV]; exact_mod_cast Finset.card_le_univ B
    calc
      S ^ 2 ≤ (A.card : ℝ) * ((B.card : ℝ) * (2 : ℝ) ^ m) :=
        hcs.trans (mul_le_mul_of_nonneg_left (hsum_all.trans_eq hparseval) (Nat.cast_nonneg _))
      _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) :=
        mul_le_mul hA_le (mul_le_mul_of_nonneg_right hB_le (by positivity))
          (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (3 * m) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have habs_S : |S| ≤ (2 : ℝ) ^ ((3 : ℝ) * (m : ℝ) / 2) := by
    have h1 : |S| ^ 2 ≤ ((2 : ℝ) ^ ((3 : ℝ) * (m : ℝ) / 2)) ^ 2 := by
      rw [sq_abs, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
      have hexp : (3 : ℝ) * (m : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 * m : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
      exact hS_sq
    nlinarith [abs_nonneg S, Real.rpow_nonneg two_pos.le ((3 : ℝ) * (m : ℝ) / 2)]
  rw [hS_eq, abs_mul, abs_of_nonneg (by positivity)]
  calc
    ((2 : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ * |S|
      ≤ ((2 : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ ((3 : ℝ) * (m : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left habs_S (by positivity)
    _ = (2 : ℝ) ^ (-(m : ℝ) / 2) := by
        rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le,
          ← Real.rpow_add two_pos]
        congr 1; push_cast; ring

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_main` (at `r = 2`, `n = 2`)
using `innerProdMod2` on a nontrivial finite domain `Fin m → Bool` (`m ≥ 2`). -/
theorem thm_main_nonvacuity_witness :
    ∃ (m : ℕ) (_ : 2 ≤ m) (C_A C_B α : ℝ),
      0 < α ∧
      α < ((max 2 2 : ℕ) : ℝ) ^ (-(cMain * (2 : ℝ))) ∧
      2 * cMain * Real.logb 2 (((max 2 2 : ℕ) : ℝ) / α) ≤ C_A ∧
      2 * cMain * Real.logb 2 (((max 2 2 : ℕ) : ℝ) / α) ≤ C_B ∧
      maxSuccessProb (PMF.uniformOfFintype ((Fin m → Bool) × (Fin m → Bool)))
        (innerProdMod2 m) C_A C_B 2 ≤ 1 / 2 + α / 2 := by
  let α : ℝ := (2 : ℝ) ^ (-(2 * cMain + 1))
  let C : ℝ := 2 * cMain * Real.logb 2 ((2 : ℝ) / α)
  have hα0 : 0 < α := Real.rpow_pos_of_pos two_pos _
  have hα_ub : α < ((max 2 2 : ℕ) : ℝ) ^ (-(cMain * (2 : ℝ))) := by
    have hmax : ((max 2 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hmax]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hC_nn : 0 ≤ C := by
    have hα1 : α < 1 := cMain_alpha_lt_one (r := 2) le_rfl (by simpa using hα_ub)
    have h2α : 1 ≤ (2 : ℝ) / α := by rw [one_le_div hα0]; linarith
    exact mul_nonneg (by rw [cMain_eq]; norm_num) (Real.logb_nonneg (by norm_num) h2α)
  let m : ℕ := max 2 (Nat.ceil (4 * C + 2 * Real.logb 2 (1 / α)))
  refine ⟨m, le_max_left .., C, C, α, hα0, hα_ub, le_rfl, le_rfl, ?_⟩
  rw [maxSuccessProb_le_iff hC_nn hC_nn]
  intro p hp
  have habs := abs_two_mul_sucProb_sub_one_le_discrepancy p
    (PMF.uniformOfFintype ((Fin m → Bool) × (Fin m → Bool))) (innerProdMod2 m) hC_nn hC_nn hp
  have hdisc := discrepancy_innerProdMod2_le m
  have hm_ge : 4 * C + 2 * Real.logb 2 (1 / α) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have h2_le_α : (2 : ℝ) ^ (((2 + 1) / 2 : ℕ) * C + (2 / 2 : ℕ) * C) *
      (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ α := by
    rw [← Real.rpow_add two_pos]
    have hexp : (((2 + 1) / 2 : ℕ) : ℝ) * C + ((2 / 2 : ℕ) : ℝ) * C + -(m : ℝ) / 2 ≤
        Real.logb 2 α := by
      have hlog : Real.logb 2 (1 / α) = -Real.logb 2 α := by
        rw [Real.logb_div one_ne_zero hα0.ne', Real.logb_one, zero_sub]
      norm_num at *; linarith
    calc
      (2 : ℝ) ^ ((((2 + 1) / 2 : ℕ) : ℝ) * C + ((2 / 2 : ℕ) : ℝ) * C + -(m : ℝ) / 2)
        ≤ (2 : ℝ) ^ Real.logb 2 α :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = α := Real.rpow_logb two_pos (by norm_num) hα0
  have h1 : 2 * p.sucProb (PMF.uniformOfFintype _) (innerProdMod2 m) - 1 ≤ α :=
    ((le_abs_self _).trans habs).trans
      ((mul_le_mul_of_nonneg_left hdisc (by positivity)).trans h2_le_α)
  linarith

/-- Unconditional non-degenerate witness showing `thm_main_nondist` and `shaltiel_xor_lemma` apply
to the Boolean AND function on `Bool × Bool` with `r = 2`, `n = 2`. -/
theorem headline_bool_witness :
    ((2 : ℕ∞) * commComplexity 2 (2 / 3) (fun x y : Bool => x && y) ≤
      (((max 2 2) ^ (5 * 8192 * 2) : ℕ) : ℕ∞) *
        (commComplexity 2 (1 / 2 + (2 : ℝ) ^ (-(2 : ℤ)))
          (xorFun (fun x y : Bool => x && y) 2) + (2 : ℕ∞))) ∧
    Cslib.Communication.discrepancy
      (prodDist (PMF.uniformOfFintype (Bool × Bool)) 2)
      (xorFun (fun x y : Bool => x && y) 2) ≤
      (shaltielConst * Cslib.Communication.discrepancy
        (PMF.uniformOfFintype (Bool × Bool)) (fun x y : Bool => x && y)) ^
        (shaltielExp * (2 : ℝ)) :=
  ⟨thm_main_nondist (r := 2) (n := 2) (by omega) le_rfl (fun x y => x && y),
   shaltiel_xor_lemma (n := 2) le_rfl (fun x y => x && y)⟩

end NonVacuityWitnesses

end Papers.arxiv_2208_11152
