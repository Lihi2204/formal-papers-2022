module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2210_15642.CounterMachines
public import Mathlib.NumberTheory.Dioph

import Papers.arxiv_2210_15642.DiophantineDigits
import Papers.arxiv_2210_15642.DiophantineCM3Pack
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Diophantine halting of 3-counter machines (MRDP for `ℕ`)

This module proves the backward soundness of the Jones–Matiyasevich encoding (`cm3_pack_to_halts`),
deduces that the halting set of every finite-state 3-counter machine `CM3 (Fin nQ)` is Diophantine
(`cm3_halts_dioph`), and concludes MRDP for unary RE predicates on `ℕ` (`rePred_nat_dioph`) and
the existence of an undecidable Diophantine subset of `ℕ` (`exists_undecidable_dioph`).
-/

public section

namespace Papers.arxiv_2210_15642

/-- Backward direction of the Jones–Matiyasevich encoding: any valid digit-packed witness decodes
into a halting `CM3.exec` trace. -/
private theorem cm3_pack_to_halts {nQ : ℕ} (M : CM3 (Fin nQ)) (n : ℕ) :
    (∃ w : CM3Pack nQ, CM3Valid M n w) → M.Halts n := by
  classical
  rintro ⟨w, hw⟩
  rw [cm3Valid_iff] at hw
  rcases hw with ⟨hq'1, h2q'_gt, hMQ, hS_bm, hDE_bm, hC_bm, hP_bm, hA_bm, hcf_le, hS_sum, hS_halt,
    hAP, hCP, hDE, hCupd, hSupd⟩
  set Q : ℕ := 2 ^ (w.q' + 1)
  set H : ℕ := 2 ^ w.q' - 1
  have hQpos : 0 < Q := Nat.two_pow_pos (w.q' + 1)
  have hQ2 : 2 ≤ Q := by
    dsimp only [Q]; rw [pow_succ]; have := Nat.two_pow_pos w.q'; omega
  have h2H_lt_Q : 2 * H + 2 = Q := by
    dsimp only [Q, H]; rw [pow_succ]; have := Nat.two_pow_pos w.q'; omega
  have hMQ_eq : w.MQ = geomSum Q w.T := geomSum_unique hQ2 hMQ
  rw [hMQ_eq] at hS_bm hDE_bm hC_bm hP_bm hA_bm hS_sum hDE
  have hS_dig : ∀ p t, digit Q (w.S p) t ≤ if t ≤ w.T then 1 else 0 := fun p =>
    bitMask_geomSum_iff.mp (hS_bm p)
  have hD_dig : ∀ p t, digit Q (w.D p) t ≤ if t ≤ w.T then 1 else 0 := fun p =>
    bitMask_geomSum_iff.mp (hDE_bm p).1
  have hE_dig : ∀ p t, digit Q (w.E p) t ≤ if t ≤ w.T then 1 else 0 := fun p =>
    bitMask_geomSum_iff.mp (hDE_bm p).2
  have hP_dig : ∀ r t, digit Q (w.P r) t ≤ if t ≤ w.T then 1 else 0 := fun r =>
    bitMask_geomSum_iff.mp (hP_bm r)
  have hBM_MQ : BitMask (geomSum Q w.T) (geomSum Q w.T) := bitMask_refl _
  have hC_dig : ∀ r t, digit Q (w.C r) t ≤ if t ≤ w.T then H else 0 := fun r t => by
    have h := (bitMask_halfMask_mul_iff hBM_MQ).mp (hC_bm r) t
    change digit Q (w.C r) t ≤ H * digit Q (geomSum Q w.T) t at h
    rw [digit_geomSum (by omega) w.T t] at h
    split_ifs at h ⊢ <;> omega
  have hA_dig : ∀ r t, digit Q (w.A r) t ≤ if t ≤ w.T then H else 0 := fun r t => by
    have h := (bitMask_halfMask_mul_iff hBM_MQ).mp (hA_bm r) t
    change digit Q (w.A r) t ≤ H * digit Q (geomSum Q w.T) t at h
    rw [digit_geomSum (by omega) w.T t] at h
    split_ifs at h ⊢ <;> omega
  have hS_sum_dig : ∀ t, ∑ p : Fin nQ, digit Q (w.S p) t = if t ≤ w.T then 1 else 0 := by
    intro t
    have hnc : ∀ u, ∑ p : Fin nQ, digit Q (w.S p) u < Q := fun u => by
      have hle : ∑ p : Fin nQ, digit Q (w.S p) u ≤ ∑ _p : Fin nQ, 1 :=
        Finset.sum_le_sum fun p _ => by have := hS_dig p u; split_ifs at this <;> omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        at hle
      omega
    have h := congrArg (fun x => digit Q x t) hS_sum
    rw [digit_sum_eq hQpos _ _ hnc t, digit_geomSum (by omega) w.T t] at h
    exact h
  -- Unique active state `q t` at every step `t ≤ w.T`.
  have hex_q : ∀ t, t ≤ w.T → ∃ q : Fin nQ, digit Q (w.S q) t = 1 ∧
      ∀ p : Fin nQ, p ≠ q → digit Q (w.S p) t = 0 := by
    intro t ht
    have hsum1 : ∑ p : Fin nQ, digit Q (w.S p) t = 1 := by simpa [ht] using hS_sum_dig t
    have hex : ∃ q : Fin nQ, digit Q (w.S q) t ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ p : Fin nQ, digit Q (w.S p) t = 0 := Finset.sum_eq_zero fun p _ => hall p
      omega
    obtain ⟨q, hq⟩ := hex
    have hq1 : digit Q (w.S q) t = 1 := by have := hS_dig q t; simp [ht] at this; omega
    refine ⟨q, hq1, fun p hp => ?_⟩
    by_contra hp0
    have hp1 : digit Q (w.S p) t = 1 := by have := hS_dig p t; simp [ht] at this; omega
    have hge2 : 2 ≤ ∑ x : Fin nQ, digit Q (w.S x) t := by
      have hpair : ({q, p} : Finset (Fin nQ)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun x => digit Q (w.S x) t) hpair
      rw [Finset.sum_pair hp.symm, hq1, hp1] at hle
      exact hle
    omega
  let qOf : (t : ℕ) → t ≤ w.T → Fin nQ := fun t ht => (hex_q t ht).choose
  have hqOf_one : ∀ t (ht : t ≤ w.T), digit Q (w.S (qOf t ht)) t = 1 := fun t ht =>
    (hex_q t ht).choose_spec.1
  have hqOf_zero : ∀ t (ht : t ≤ w.T) (p : Fin nQ), p ≠ qOf t ht → digit Q (w.S p) t = 0 :=
    fun t ht => (hex_q t ht).choose_spec.2
  have hqOf_iff : ∀ t (ht : t ≤ w.T) (p : Fin nQ),
      digit Q (w.S p) t = if p = qOf t ht then 1 else 0 := by
    intro t ht p
    by_cases hp : p = qOf t ht
    · subst hp; simp [hqOf_one t ht]
    · simp [hp, hqOf_zero t ht p hp]
  -- Positivity flag `digit Q (w.P r) t = 1 ↔ 0 < digit Q (w.C r) t` for `t ≤ w.T`.
  have hP_iff : ∀ r t, t ≤ w.T →
      digit Q (w.P r) t = if 0 < digit Q (w.C r) t then 1 else 0 := by
    intro r t ht
    have hnc : ∀ u, digit Q (w.A r) u + digit Q (w.P r) u < Q := fun u => by
      have h1 := hA_dig r u; have h2 := hP_dig r u
      split_ifs at h1 h2 <;> omega
    have hadd := congrArg (fun x => digit Q x t) (hAP r)
    rw [digit_add_eq hQpos hnc t] at hadd
    have hmul := (bitMask_halfMask_mul_iff (hP_bm r)).mp (hCP r) t
    change digit Q (w.C r) t ≤ H * digit Q (w.P r) t at hmul
    have hP01 : digit Q (w.P r) t ≤ 1 := by have := hP_dig r t; simp [ht] at this; omega
    have h01 : digit Q (w.P r) t = 0 ∨ digit Q (w.P r) t = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0, mul_zero] at hmul
      rw [h0] at hadd ⊢
      split_ifs with hpos <;> omega
    · rw [h1, mul_one] at hmul
      rw [h1] at hadd ⊢
      split_ifs with hpos <;> omega
  -- `dec` branch indicators match `qOf t ht = p` and positivity of counter `r`.
  have hDE_iff : ∀ p r qp qz, M.prog p = .dec r qp qz → ∀ t (ht : t ≤ w.T),
      digit Q (w.D p) t = (if p = qOf t ht ∧ 0 < digit Q (w.C r) t then 1 else 0) ∧
      digit Q (w.E p) t = (if p = qOf t ht ∧ digit Q (w.C r) t = 0 then 1 else 0) := by
    intro p r qp qz hp t ht
    obtain ⟨hsumDE, hDP, hEP⟩ := hDE p r qp qz hp
    have hnc1 : ∀ u, digit Q (w.D p) u + digit Q (w.E p) u < Q := fun u => by
      have h1 := hD_dig p u; have h2 := hE_dig p u; split_ifs at h1 h2 <;> omega
    have hadd := congrArg (fun x => digit Q x t) hsumDE
    rw [digit_add_eq hQpos hnc1 t, hqOf_iff t ht p] at hadd
    have hD_le_P : digit Q (w.D p) t ≤ digit Q (w.P r) t := by
      have hbm := (bitMask_iff_forall_digit (Nat.succ_pos w.q') _ _).mp hDP t
      have hP01 : digit Q (w.P r) t ≤ 1 := by have := hP_dig r t; simp [ht] at this; omega
      have h01 : digit Q (w.P r) t = 0 ∨ digit Q (w.P r) t = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0] at hbm ⊢; rw [(bitMask_zero_iff _).mp hbm]
      · rw [h1] at hbm ⊢; exact (bitMask_one_iff _).mp hbm
    have hnc2 : ∀ u, digit Q (w.E p) u + digit Q (w.P r) u < Q := fun u => by
      have h1 := hE_dig p u; have h2 := hP_dig r u; split_ifs at h1 h2 <;> omega
    have hEP1 : digit Q (w.E p) t + digit Q (w.P r) t ≤ 1 := by
      have h := bitMask_geomSum_iff.mp hEP t
      rw [digit_add_eq hQpos hnc2 t] at h
      simpa [ht] using h
    rw [hP_iff r t ht] at hD_le_P hEP1
    by_cases hqp' : p = qOf t ht
    · by_cases hpos : 0 < digit Q (w.C r) t
      · have hne : digit Q (w.C r) t ≠ 0 := by omega
        simp only [hqp', hpos, hne, and_self, and_false, ite_true, ite_false] at hadd hD_le_P hEP1 ⊢
        omega
      · have hze : digit Q (w.C r) t = 0 := by omega
        simp only [hqp', hpos, ite_true, ite_false] at hadd hD_le_P hEP1
        rw [hqp', hze]
        simp only [Nat.lt_irrefl, and_false, and_true, ite_true, ite_false]
        omega
    · simp only [hqp', false_and, ite_false] at hadd ⊢
      omega
  -- Initial state `qOf 0 = M.init` and halting condition at `t = w.T` (and non-halting for `t <
  -- w.T`).
  have hq0 : qOf 0 (Nat.zero_le w.T) = M.init := by
    have h := congrArg (fun x => digit Q x 0) (hSupd M.init)
    simp only [↓reduceIte] at h
    have hadd_Q : ∀ X : ℕ, digit Q (1 + Q * X) 0 = 1 := fun X => by
      have hnc : ∀ u, digit Q (1 : ℕ) u + digit Q (Q * X) u < Q := by
        intro u
        rw [digit_const_lt (by omega) (by omega) u, digit_mul_Q hQpos]
        cases u with
        | zero => simp; omega
        | succ u' =>
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add]
          exact digit_lt hQpos _ u'
      rw [digit_add_eq hQpos hnc 0, digit_const_lt (by omega) (by omega) 0, digit_mul_Q hQpos]
      simp
    rw [hadd_Q, hqOf_iff 0 (Nat.zero_le w.T) M.init] at h
    by_contra hne
    simp [Ne.symm hne] at h
  have hc0 : (fun r : Fin 3 => digit Q (w.C r) 0) = ![n, 0, 0] := by
    funext r
    have hinit_lt : (if r = 0 then n else 0) < Q := by split_ifs <;> omega
    have hpow_mul : ∀ (c : ℕ), Q ^ (w.T + 1) * c = Q * (Q ^ w.T * c) := fun c => by
      rw [pow_succ', mul_assoc]
    have hCupd0 := hCupd r
    rw [hpow_mul, add_assoc, ← mul_add] at hCupd0
    have hmod : ∀ (a b : ℕ), a < Q → digit Q (a + Q * b) 0 = a := fun a b ha => by
      have hnc : ∀ u, digit Q a u + digit Q (Q * b) u < Q := fun u => by
        rw [digit_const_lt (by omega) ha u, digit_mul_Q hQpos]
        cases u with
        | zero => dsimp only; simp [ha]
        | succ u' =>
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add]
          exact digit_lt hQpos _ u'
      rw [digit_add_eq hQpos hnc 0, digit_const_lt (by omega) ha 0, digit_mul_Q hQpos]
      simp
    have hLmod : ∀ (x b : ℕ), digit Q (x + Q * b) 0 = digit Q x 0 := fun x b => by
      have hx_eq : x + Q * b = digit Q x 0 + Q * (x / Q + b) := by
        have h1 : digit Q x 0 = x % Q := by
          have hdiv := Nat.div_add_mod x Q
          have hxm : x = x % Q + Q * (x / Q) := by omega
          conv_lhs => rw [hxm]
          exact hmod (x % Q) (x / Q) (Nat.mod_lt x hQpos)
        rw [h1]
        have := Nat.div_add_mod x Q
        linarith
      rw [hx_eq, hmod _ _ (digit_lt hQpos x 0)]
    have h0 := congrArg (fun x => digit Q x 0) hCupd0
    rw [hLmod, hmod _ _ hinit_lt] at h0
    rw [h0]; fin_cases r <;> simp
  have hhalt_dig : ∀ t, ∑ p ∈ Finset.univ.filter (fun p : Fin nQ => M.prog p = .halt),
      digit Q (w.S p) t = if t = w.T then 1 else 0 := by
    intro t
    have hnc : ∀ u, ∑ p ∈ Finset.univ.filter (fun p : Fin nQ => M.prog p = .halt),
        digit Q (w.S p) u < Q := fun u => by
      have hle : ∑ p ∈ Finset.univ.filter (fun p : Fin nQ => M.prog p = .halt),
          digit Q (w.S p) u ≤ ∑ _p : Fin nQ, 1 := by
        refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
        exact Finset.sum_le_sum fun p _ => by have := hS_dig p u; split_ifs at this <;> omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        at hle; omega
    have h := congrArg (fun x => digit Q x t) hS_halt
    rw [digit_sum_eq hQpos _ _ hnc t,
      show digit Q (Q ^ w.T) t = if t = w.T then 1 else 0 by
        simpa only [mul_one] using digit_pow_mul_lt hQpos (by omega : 1 < Q) w.T t] at h
    exact h
  have hqT_halt : M.prog (qOf w.T le_rfl) = .halt := by
    have h := hhalt_dig w.T
    simp only [↓reduceIte] at h
    have hsum : ∑ p ∈ Finset.univ.filter (fun p : Fin nQ => M.prog p = .halt),
        digit Q (w.S p) w.T =
          if M.prog (qOf w.T le_rfl) = .halt then 1 else 0 := by
      simp_rw [hqOf_iff w.T le_rfl]
      rw [Finset.sum_ite_eq']
      simp
    rw [hsum] at h
    by_contra hne
    simp [hne] at h
  have hqt_nonhalt : ∀ t (ht : t < w.T), M.prog (qOf t (le_of_lt ht)) ≠ .halt := by
    intro t ht hh
    have h := hhalt_dig t
    simp only [ne_of_lt ht, ↓reduceIte] at h
    have hsum : ∑ p ∈ Finset.univ.filter (fun p : Fin nQ => M.prog p = .halt),
        digit Q (w.S p) t = 1 := by
      simp_rw [hqOf_iff t (le_of_lt ht)]
      rw [Finset.sum_ite_eq']
      simp [hh]
    omega
  -- Step-by-step soundness: `M.exec t (M.init, ![n, 0, 0]) = some (qOf t, fun r => digit Q (w.C
  -- r) t)`.
  have hexec_t : ∀ t (ht : t ≤ w.T),
      M.exec t (M.init, ![n, 0, 0]) = some (qOf t ht, fun r : Fin 3 => digit Q (w.C r) t) := by
    intro t
    induction t with
    | zero =>
      intro ht
      simp [hq0, hc0]
    | succ t ih =>
      intro ht
      have ht_lt : t < w.T := by omega
      have ht_le : t ≤ w.T := le_of_lt ht_lt
      rw [CM3.exec_add, ih ht_le, Option.bind_some, CM3.exec_succ]
      -- Extract `digit Q (w.C r) (t + 1)` and `qOf (t + 1) ht` from `hCupd` and `hSupd`.
      have hstep_c : ∀ r : Fin 3,
          digit Q (w.C r) (t + 1) +
            (match M.prog (qOf t ht_le) with
            | .dec r' _ _ => if r' = r ∧ 0 < digit Q (w.C r) t then 1 else 0
            | _ => 0) =
          digit Q (w.C r) t +
            (match M.prog (qOf t ht_le) with
            | .inc r' _ => if r' = r then 1 else 0
            | _ => 0) := by
        intro r
        let decSet := Finset.univ.filter fun p : Fin nQ =>
          match M.prog p with | .dec r' _ _ => r' = r | _ => False
        let incSet := Finset.univ.filter fun p : Fin nQ =>
          match M.prog p with | .inc r' _ => r' = r | _ => False
        have hncD : ∀ v, ∑ p ∈ decSet, digit Q (w.D p) v < Q := fun v => by
          have hle : ∑ p ∈ decSet, digit Q (w.D p) v ≤ ∑ _p : Fin nQ, 1 := by
            refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
            exact Finset.sum_le_sum fun p _ => by
              have := hD_dig p v; split_ifs at this <;> omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] at hle; omega
        have hncI : ∀ v, ∑ p ∈ incSet, digit Q (w.S p) v < Q := fun v => by
          have hle : ∑ p ∈ incSet, digit Q (w.S p) v ≤ ∑ _p : Fin nQ, 1 := by
            refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
            exact Finset.sum_le_sum fun p _ => by
              have := hS_dig p v; split_ifs at this <;> omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] at hle; omega
        have hD_le_nQ : ∀ v, digit Q (∑ p ∈ decSet, w.D p) v ≤ nQ := fun v => by
          rw [digit_sum_eq hQpos _ _ hncD v]
          have hle : ∑ p ∈ decSet, digit Q (w.D p) v ≤ ∑ _p : Fin nQ, 1 := by
            refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
            exact Finset.sum_le_sum fun p _ => by
              have := hD_dig p v; split_ifs at this <;> omega
          simpa using hle
        have hI_le_nQ : ∀ v, digit Q (∑ p ∈ incSet, w.S p) v ≤ nQ := fun v => by
          rw [digit_sum_eq hQpos _ _ hncI v]
          have hle : ∑ p ∈ incSet, digit Q (w.S p) v ≤ ∑ _p : Fin nQ, 1 := by
            refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
            exact Finset.sum_le_sum fun p _ => by
              have := hS_dig p v; split_ifs at this <;> omega
          simpa using hle
        have hcf_lt : w.cf r < Q := by have := hcf_le r; omega
        have hinit_lt : (if r = 0 then n else 0) < Q := by split_ifs <;> omega
        have hncL1 : ∀ u, digit Q (w.C r) u + digit Q (Q * ∑ p ∈ decSet, w.D p) u < Q := by
          intro u; rw [digit_mul_Q hQpos]
          cases u with
          | zero => dsimp only; have := hC_dig r 0; split_ifs at this <;> omega
          | succ u' =>
            dsimp only
            have h1 := hC_dig r (u' + 1); have h2 := hD_le_nQ u'; split_ifs at h1 <;> omega
        have hncL2 : ∀ u, digit Q (w.C r + Q * ∑ p ∈ decSet, w.D p) u +
            digit Q (Q ^ (w.T + 1) * w.cf r) u < Q := by
          intro u
          rw [digit_add_eq hQpos hncL1 u, digit_pow_mul_lt hQpos hcf_lt (w.T + 1) u]
          by_cases hu : u = w.T + 1
          · subst hu
            have hC0 : digit Q (w.C r) (w.T + 1) = 0 := by
              simpa using hC_dig r (w.T + 1)
            rw [hC0, zero_add, digit_mul_Q hQpos]
            simp only [↓reduceIte]
            have := hD_le_nQ w.T; have := hcf_le r; omega
          · simp only [hu, ite_false, add_zero]; exact hncL1 u
        have hncR1 : ∀ u, digit Q (w.C r) u + digit Q (∑ p ∈ incSet, w.S p) u < Q := fun u => by
          have h1 := hC_dig r u; have h2 := hI_le_nQ u; split_ifs at h1 <;> omega
        have hncR2 : ∀ u, digit Q (if r = 0 then n else 0) u +
            digit Q (Q * (w.C r + ∑ p ∈ incSet, w.S p)) u < Q := by
          intro u
          rw [digit_const_lt (by omega) hinit_lt u, digit_mul_Q hQpos]
          cases u with
          | zero => simp; omega
          | succ u' =>
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add]
            rw [digit_add_eq hQpos hncR1 u']; exact hncR1 u'
        have hCupd_r : w.C r + Q * (∑ p ∈ decSet, w.D p) + Q ^ (w.T + 1) * w.cf r =
            (if r = 0 then n else 0) + Q * (w.C r + ∑ p ∈ incSet, w.S p) := by
          refine Eq.trans ?_ (Eq.trans (hCupd r) ?_) <;> congr 4
        have h := congrArg (fun x => digit Q x (t + 1)) hCupd_r
        rw [digit_add_eq hQpos hncL2 (t + 1), digit_add_eq hQpos hncL1 (t + 1),
          digit_add_eq hQpos hncR2 (t + 1), digit_const_lt (by omega) hinit_lt (t + 1),
          digit_pow_mul_lt hQpos hcf_lt (w.T + 1) (t + 1), digit_mul_Q hQpos,
          digit_mul_Q hQpos] at h
        dsimp only at h
        rw [digit_add_eq hQpos hncR1 t,
          digit_sum_eq hQpos _ _ hncD t, digit_sum_eq hQpos _ _ hncI t] at h
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add,
          show t + 1 ≠ w.T + 1 by omega, add_zero] at h
        -- Evaluate the two sums at step `t`.
        have hDec_val : ∑ p ∈ decSet, digit Q (w.D p) t =
            match M.prog (qOf t ht_le) with
            | .dec r' _ _ => if r' = r ∧ 0 < digit Q (w.C r) t then 1 else 0
            | _ => 0 := by
          have hterm : ∀ p ∈ decSet, digit Q (w.D p) t =
              if p = qOf t ht_le ∧ 0 < digit Q (w.C r) t then 1 else 0 := by
            intro p hp
            have hmem := (Finset.mem_filter.mp hp).2
            cases hpp : M.prog p with
            | halt => rw [hpp] at hmem; exact False.elim hmem
            | inc _ _ => rw [hpp] at hmem; exact False.elim hmem
            | dec r' qp qz =>
              rw [hpp] at hmem; subst hmem
              exact (hDE_iff p r' qp qz hpp t ht_le).1
          rw [Finset.sum_congr rfl hterm]
          by_cases hmem : qOf t ht_le ∈ decSet
          · rw [Finset.sum_eq_single (qOf t ht_le)]
            · have hm := (Finset.mem_filter.mp hmem).2
              cases hpp : M.prog (qOf t ht_le) with
              | halt => rw [hpp] at hm; exact False.elim hm
              | inc _ _ => rw [hpp] at hm; exact False.elim hm
              | dec r' qp qz => rw [hpp] at hm; simp [hm]
            · intro p _ hpne; simp [hpne]
            · intro hnot; exact absurd hmem hnot
          · rw [Finset.sum_eq_zero]
            · dsimp only [decSet] at hmem
              cases hpp : M.prog (qOf t ht_le) with
              | halt => rfl
              | inc _ _ => rfl
              | dec r' qp qz =>
                have hne : r' ≠ r := fun heq => hmem (by simp [hpp, heq])
                simp [hne]
            · intro p hp
              have hpne : p ≠ qOf t ht_le := fun heq => hmem (heq ▸ hp)
              simp [hpne]
        have hInc_val : ∑ p ∈ incSet, digit Q (w.S p) t =
            match M.prog (qOf t ht_le) with
            | .inc r' _ => if r' = r then 1 else 0
            | _ => 0 := by
          simp_rw [hqOf_iff t ht_le]
          rw [Finset.sum_ite_eq']
          dsimp only [incSet]
          cases hpp : M.prog (qOf t ht_le) <;> simp [hpp]
        rw [hDec_val, hInc_val] at h
        exact h
      have hstep_q : ∀ p' : Fin nQ,
          (if p' = qOf (t + 1) ht then 1 else 0) =
            match M.prog (qOf t ht_le) with
            | .inc _ q' => if q' = p' then 1 else 0
            | .dec r qp qz =>
              if digit Q (w.C r) t = 0 then (if qz = p' then 1 else 0)
              else (if qp = p' then 1 else 0)
            | .halt => 0 := by
        intro p'
        let sInc := Finset.univ.filter fun p : Fin nQ =>
          match M.prog p with | .inc _ q' => q' = p' | _ => False
        let sDecP := Finset.univ.filter fun p : Fin nQ =>
          match M.prog p with | .dec _ qp _ => qp = p' | _ => False
        let sDecZ := Finset.univ.filter fun p : Fin nQ =>
          match M.prog p with | .dec _ _ qz => qz = p' | _ => False
        have hnc1 : ∀ v, ∑ p ∈ sInc, digit Q (w.S p) v < Q := fun v => by
          have hle : ∑ p ∈ sInc, digit Q (w.S p) v ≤ ∑ _p : Fin nQ, 1 := by
            refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
            exact Finset.sum_le_sum fun p _ => by
              have := hS_dig p v; split_ifs at this <;> omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] at hle; omega
        have hnc2 : ∀ v, ∑ p ∈ sDecP, digit Q (w.D p) v < Q := fun v => by
          have hle : ∑ p ∈ sDecP, digit Q (w.D p) v ≤ ∑ _p : Fin nQ, 1 := by
            refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
            exact Finset.sum_le_sum fun p _ => by
              have := hD_dig p v; split_ifs at this <;> omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] at hle; omega
        have hnc3 : ∀ v, ∑ p ∈ sDecZ, digit Q (w.E p) v < Q := fun v => by
          have hle : ∑ p ∈ sDecZ, digit Q (w.E p) v ≤ ∑ _p : Fin nQ, 1 := by
            refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
            exact Finset.sum_le_sum fun p _ => by
              have := hE_dig p v; split_ifs at this <;> omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] at hle; omega
        have hle1 : ∀ v, digit Q (∑ p ∈ sInc, w.S p) v ≤ 1 := fun v => by
          rw [digit_sum_eq hQpos _ _ hnc1 v]
          have hle := Finset.sum_le_sum_of_subset (f := fun p => digit Q (w.S p) v)
            (Finset.subset_univ sInc)
          rw [hS_sum_dig v] at hle; split_ifs at hle <;> omega
        have hle2 : ∀ v, digit Q (∑ p ∈ sDecP, w.D p) v ≤ 1 := fun v => by
          rw [digit_sum_eq hQpos _ _ hnc2 v]
          have hle : ∑ p ∈ sDecP, digit Q (w.D p) v ≤ ∑ p : Fin nQ, digit Q (w.S p) v := by
            refine le_trans (Finset.sum_le_sum fun p hp => ?_)
              (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
            have hmem := (Finset.mem_filter.mp hp).2
            cases hmp : M.prog p with
            | halt => rw [hmp] at hmem; exact False.elim hmem
            | inc _ _ => rw [hmp] at hmem; exact False.elim hmem
            | dec r qp qz =>
              obtain ⟨hsumDE, _, _⟩ := hDE p r qp qz hmp
              have hncDE : ∀ u, digit Q (w.D p) u + digit Q (w.E p) u < Q := fun u => by
                have h1 := hD_dig p u; have h2 := hE_dig p u; split_ifs at h1 h2 <;> omega
              have hdig := congrArg (fun x => digit Q x v) hsumDE
              rw [digit_add_eq hQpos hncDE v] at hdig; omega
          rw [hS_sum_dig v] at hle; split_ifs at hle <;> omega
        have hle3 : ∀ v, digit Q (∑ p ∈ sDecZ, w.E p) v ≤ 1 := fun v => by
          rw [digit_sum_eq hQpos _ _ hnc3 v]
          have hle : ∑ p ∈ sDecZ, digit Q (w.E p) v ≤ ∑ p : Fin nQ, digit Q (w.S p) v := by
            refine le_trans (Finset.sum_le_sum fun p hp => ?_)
              (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
            have hmem := (Finset.mem_filter.mp hp).2
            cases hmp : M.prog p with
            | halt => rw [hmp] at hmem; exact False.elim hmem
            | inc _ _ => rw [hmp] at hmem; exact False.elim hmem
            | dec r qp qz =>
              obtain ⟨hsumDE, _, _⟩ := hDE p r qp qz hmp
              have hncDE : ∀ u, digit Q (w.D p) u + digit Q (w.E p) u < Q := fun u => by
                have h1 := hD_dig p u; have h2 := hE_dig p u; split_ifs at h1 h2 <;> omega
              have hdig := congrArg (fun x => digit Q x v) hsumDE
              rw [digit_add_eq hQpos hncDE v] at hdig; omega
          rw [hS_sum_dig v] at hle; split_ifs at hle <;> omega
        have hncA : ∀ v, digit Q (∑ p ∈ sInc, w.S p) v + digit Q (∑ p ∈ sDecP, w.D p) v < Q :=
          fun v => by have := hle1 v; have := hle2 v; omega
        have hncB : ∀ v, digit Q ((∑ p ∈ sInc, w.S p) + ∑ p ∈ sDecP, w.D p) v +
            digit Q (∑ p ∈ sDecZ, w.E p) v < Q := fun v => by
          rw [digit_add_eq hQpos hncA v]
          have := hle1 v; have := hle2 v; have := hle3 v; omega
        have hncC : ∀ v, digit Q (if p' = M.init then 1 else 0) v +
            digit Q (Q * ((∑ p ∈ sInc, w.S p) + (∑ p ∈ sDecP, w.D p) +
              (∑ p ∈ sDecZ, w.E p))) v < Q := by
          intro v
          rw [digit_const_lt (by omega) (by split_ifs <;> omega) v, digit_mul_Q hQpos]
          cases v with
          | zero => simp; split_ifs <;> omega
          | succ v' =>
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add]
            exact digit_lt hQpos _ v'
        have hSupd_p' : w.S p' = (if p' = M.init then 1 else 0) +
            Q * ((∑ p ∈ sInc, w.S p) + (∑ p ∈ sDecP, w.D p) + (∑ p ∈ sDecZ, w.E p)) := by
          refine Eq.trans (hSupd p') ?_
          congr 2
        have h := congrArg (fun x => digit Q x (t + 1)) hSupd_p'
        rw [hqOf_iff (t + 1) ht p', digit_add_eq hQpos hncC (t + 1),
          digit_const_lt (by omega) (by split_ifs <;> omega) (t + 1),
          digit_mul_Q hQpos] at h
        dsimp only at h
        rw [digit_add_eq hQpos hncB t, digit_add_eq hQpos hncA t,
          digit_sum_eq hQpos _ _ hnc1 t, digit_sum_eq hQpos _ _ hnc2 t,
          digit_sum_eq hQpos _ _ hnc3 t] at h
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add] at h
        have hv1 : ∑ p ∈ sInc, digit Q (w.S p) t =
            match M.prog (qOf t ht_le) with | .inc _ q' => if q' = p' then 1 else 0 | _ => 0 := by
          simp_rw [hqOf_iff t ht_le]
          rw [Finset.sum_ite_eq']
          dsimp only [sInc]
          cases hpp : M.prog (qOf t ht_le) <;> simp [hpp]
        have hv2 : ∑ p ∈ sDecP, digit Q (w.D p) t =
            match M.prog (qOf t ht_le) with
            | .dec r qp _ => if qp = p' ∧ 0 < digit Q (w.C r) t then 1 else 0
            | _ => 0 := by
          have hterm : ∀ p ∈ sDecP, digit Q (w.D p) t =
              match M.prog p with
              | .dec r _ _ => if p = qOf t ht_le ∧ 0 < digit Q (w.C r) t then 1 else 0
              | _ => 0 := by
            intro p hp
            have hm := (Finset.mem_filter.mp hp).2
            cases hpp : M.prog p with
            | halt => rw [hpp] at hm; exact False.elim hm
            | inc _ _ => rw [hpp] at hm; exact False.elim hm
            | dec r qp qz => exact (hDE_iff p r qp qz hpp t ht_le).1
          rw [Finset.sum_congr rfl hterm]
          by_cases hmem : qOf t ht_le ∈ sDecP
          · rw [Finset.sum_eq_single (qOf t ht_le)]
            · have hm := (Finset.mem_filter.mp hmem).2
              cases hpp : M.prog (qOf t ht_le) with
              | halt => rfl
              | inc _ _ => rfl
              | dec r qp qz => rw [hpp] at hm; simp [hm]
            · intro p _ hpne; cases M.prog p <;> simp [hpne]
            · intro hnot; exact absurd hmem hnot
          · rw [Finset.sum_eq_zero]
            · dsimp only [sDecP] at hmem
              cases hpp : M.prog (qOf t ht_le) with
              | halt => rfl
              | inc _ _ => rfl
              | dec r qp qz =>
                have hne : qp ≠ p' := fun heq => hmem (by simp [hpp, heq])
                simp [hne]
            · intro p hp
              have hpne : p ≠ qOf t ht_le := fun heq => hmem (heq ▸ hp)
              cases M.prog p <;> simp [hpne]
        have hv3 : ∑ p ∈ sDecZ, digit Q (w.E p) t =
            match M.prog (qOf t ht_le) with
            | .dec r _ qz => if qz = p' ∧ digit Q (w.C r) t = 0 then 1 else 0
            | _ => 0 := by
          have hterm : ∀ p ∈ sDecZ, digit Q (w.E p) t =
              match M.prog p with
              | .dec r _ _ => if p = qOf t ht_le ∧ digit Q (w.C r) t = 0 then 1 else 0
              | _ => 0 := by
            intro p hp
            have hm := (Finset.mem_filter.mp hp).2
            cases hpp : M.prog p with
            | halt => rw [hpp] at hm; exact False.elim hm
            | inc _ _ => rw [hpp] at hm; exact False.elim hm
            | dec r qp qz => exact (hDE_iff p r qp qz hpp t ht_le).2
          rw [Finset.sum_congr rfl hterm]
          by_cases hmem : qOf t ht_le ∈ sDecZ
          · rw [Finset.sum_eq_single (qOf t ht_le)]
            · have hm := (Finset.mem_filter.mp hmem).2
              cases hpp : M.prog (qOf t ht_le) with
              | halt => rfl
              | inc _ _ => rfl
              | dec r qp qz => rw [hpp] at hm; simp [hm]
            · intro p _ hpne; cases M.prog p <;> simp [hpne]
            · intro hnot; exact absurd hmem hnot
          · rw [Finset.sum_eq_zero]
            · dsimp only [sDecZ] at hmem
              cases hpp : M.prog (qOf t ht_le) with
              | halt => rfl
              | inc _ _ => rfl
              | dec r qp qz =>
                have hne : qz ≠ p' := fun heq => hmem (by simp [hpp, heq])
                simp [hne]
            · intro p hp
              have hpne : p ≠ qOf t ht_le := fun heq => hmem (heq ▸ hp)
              cases M.prog p <;> simp [hpne]
        rw [hv1, hv2, hv3] at h
        rw [h]
        cases M.prog (qOf t ht_le) with
        | halt => simp
        | inc _ _ => simp
        | dec r qp qz =>
          by_cases hz : digit Q (w.C r) t = 0
          · simp [hz]
          · have hpos : 0 < digit Q (w.C r) t := Nat.pos_of_ne_zero hz
            simp [hz, hpos]
      -- Conclude the single step matches `M.step`.
      cases hp : M.prog (qOf t ht_le) with
      | halt => exact absurd hp (hqt_nonhalt t ht_lt)
      | inc r' q' =>
        rw [CM3.step_inc M hp, Option.bind_some, CM3.exec_zero]
        congr 1
        refine Prod.ext ?_ ?_
        · have hq := hstep_q q'
          rw [hp] at hq
          simp only [↓reduceIte] at hq
          by_contra hne
          simp [hne] at hq
        · funext r
          have hc := hstep_c r
          rw [hp] at hc
          by_cases hrr : r = r'
          · subst hrr; simp at hc; simp [Function.update, hc]
          · simp [Ne.symm hrr] at hc; simp [Function.update, hrr, hc]
      | dec r' qp qz =>
        by_cases hz : digit Q (w.C r') t = 0
        · rw [CM3.step_dec_zero M hp hz, Option.bind_some, CM3.exec_zero]
          congr 1
          refine Prod.ext ?_ ?_
          · have hq := hstep_q qz
            rw [hp] at hq
            simp only [hz, ↓reduceIte] at hq
            by_contra hne
            simp [hne] at hq
          · funext r
            have hc := hstep_c r
            rw [hp] at hc
            by_cases hrr : r' = r
            · subst hrr; simp [hz] at hc; exact hz.trans hc.symm
            · simp [hrr] at hc; exact hc.symm
        · rw [CM3.step_dec_pos M hp hz, Option.bind_some, CM3.exec_zero]
          congr 1
          refine Prod.ext ?_ ?_
          · have hq := hstep_q qp
            rw [hp] at hq
            simp only [hz, ↓reduceIte] at hq
            by_contra hne
            simp [hne] at hq
          · funext r
            have hc := hstep_c r
            rw [hp] at hc
            by_cases hrr : r = r'
            · subst hrr
              have hpos : 0 < digit Q (w.C r) t := Nat.pos_of_ne_zero hz
              simp only [hpos, and_self, ↓reduceIte, add_zero] at hc
              simp only [Function.update_self]
              omega
            · simp [Ne.symm hrr] at hc
              simp [Function.update, hrr, hc]
  exact (M.halts_iff n).mpr
    ((M.haltsFrom_iff _).mpr
      ⟨w.T, qOf w.T le_rfl, fun r => digit Q (w.C r) w.T, hexec_t w.T le_rfl, hqT_halt⟩)


private theorem cm3_halts_iff_exists_pack {nQ : ℕ} (M : CM3 (Fin nQ)) (n : ℕ) :
    M.Halts n ↔ ∃ w : CM3Pack nQ, CM3Valid M n w :=
  ⟨cm3_halts_to_pack M n, cm3_pack_to_halts M n⟩

/-- Packing `CM3Pack nQ` into a flat dummy tuple `(Fin 3 ⊕ Fin 3 × Fin nQ ⊕ Fin 4 × Fin 3) → ℕ`. -/
private abbrev CM3Dummy (nQ : ℕ) := Fin 3 ⊕ (Fin 3 × Fin nQ) ⊕ (Fin 4 × Fin 3)

private def unpackCM3 {nQ : ℕ} (t : CM3Dummy nQ → ℕ) : CM3Pack nQ where
  T := t (Sum.inl 0)
  q' := t (Sum.inl 1)
  MQ := t (Sum.inl 2)
  S := fun p => t (Sum.inr (Sum.inl (0, p)))
  D := fun p => t (Sum.inr (Sum.inl (1, p)))
  E := fun p => t (Sum.inr (Sum.inl (2, p)))
  C := fun r => t (Sum.inr (Sum.inr (0, r)))
  P := fun r => t (Sum.inr (Sum.inr (1, r)))
  A := fun r => t (Sum.inr (Sum.inr (2, r)))
  cf := fun r => t (Sum.inr (Sum.inr (3, r)))

private def packCM3 {nQ : ℕ} (w : CM3Pack nQ) : CM3Dummy nQ → ℕ
  | Sum.inl 0 => w.T
  | Sum.inl 1 => w.q'
  | Sum.inl 2 => w.MQ
  | Sum.inr (Sum.inl (0, p)) => w.S p
  | Sum.inr (Sum.inl (1, p)) => w.D p
  | Sum.inr (Sum.inl (2, p)) => w.E p
  | Sum.inr (Sum.inr (0, r)) => w.C r
  | Sum.inr (Sum.inr (1, r)) => w.P r
  | Sum.inr (Sum.inr (2, r)) => w.A r
  | Sum.inr (Sum.inr (3, r)) => w.cf r

private theorem unpack_packCM3 {nQ : ℕ} (w : CM3Pack nQ) : unpackCM3 (packCM3 w) = w := by
  cases w
  simp only [unpackCM3, packCM3]

/-- The halting set of any finite-state 3-counter machine `CM3 (Fin nQ)` is Diophantine. -/
theorem cm3_halts_dioph {nQ : ℕ} (M : CM3 (Fin nQ)) :
    Dioph {v : Fin 1 → ℕ | M.Halts (v 0)} := by
  classical
  let α := Fin 1 ⊕ CM3Dummy nQ
  let fn : (α → ℕ) → ℕ := fun u => u (Sum.inl 0)
  let fT : (α → ℕ) → ℕ := fun u => u (Sum.inr (Sum.inl 0))
  let fq' : (α → ℕ) → ℕ := fun u => u (Sum.inr (Sum.inl 1))
  let fMQ : (α → ℕ) → ℕ := fun u => u (Sum.inr (Sum.inl 2))
  let fS : Fin nQ → (α → ℕ) → ℕ := fun p u => u (Sum.inr (Sum.inr (Sum.inl (0, p))))
  let fD : Fin nQ → (α → ℕ) → ℕ := fun p u => u (Sum.inr (Sum.inr (Sum.inl (1, p))))
  let fE : Fin nQ → (α → ℕ) → ℕ := fun p u => u (Sum.inr (Sum.inr (Sum.inl (2, p))))
  let fC : Fin 3 → (α → ℕ) → ℕ := fun r u => u (Sum.inr (Sum.inr (Sum.inr (0, r))))
  let fP : Fin 3 → (α → ℕ) → ℕ := fun r u => u (Sum.inr (Sum.inr (Sum.inr (1, r))))
  let fA : Fin 3 → (α → ℕ) → ℕ := fun r u => u (Sum.inr (Sum.inr (Sum.inr (2, r))))
  let fcf : Fin 3 → (α → ℕ) → ℕ := fun r u => u (Sum.inr (Sum.inr (Sum.inr (3, r))))
  have dn : Dioph.DiophFn fn := Dioph.proj_dioph _
  have dT : Dioph.DiophFn fT := Dioph.proj_dioph _
  have dq' : Dioph.DiophFn fq' := Dioph.proj_dioph _
  have dMQ : Dioph.DiophFn fMQ := Dioph.proj_dioph _
  have dS : ∀ p, Dioph.DiophFn (fS p) := fun _ => Dioph.proj_dioph _
  have dD : ∀ p, Dioph.DiophFn (fD p) := fun _ => Dioph.proj_dioph _
  have dE : ∀ p, Dioph.DiophFn (fE p) := fun _ => Dioph.proj_dioph _
  have dC : ∀ r, Dioph.DiophFn (fC r) := fun _ => Dioph.proj_dioph _
  have dP : ∀ r, Dioph.DiophFn (fP r) := fun _ => Dioph.proj_dioph _
  have dA : ∀ r, Dioph.DiophFn (fA r) := fun _ => Dioph.proj_dioph _
  have dcf : ∀ r, Dioph.DiophFn (fcf r) := fun _ => Dioph.proj_dioph _
  let f2q' : (α → ℕ) → ℕ := fun u => 2 ^ fq' u
  let fQ : (α → ℕ) → ℕ := fun u => 2 ^ (fq' u + 1)
  let fH : (α → ℕ) → ℕ := fun u => 2 ^ fq' u - 1
  have d2q' : Dioph.DiophFn f2q' := Dioph.pow_dioph (Dioph.const_dioph 2) dq'
  have dQ : Dioph.DiophFn fQ :=
    Dioph.pow_dioph (Dioph.const_dioph 2) (Dioph.add_dioph dq' (Dioph.const_dioph 1))
  have dH : Dioph.DiophFn fH := Dioph.sub_dioph d2q' (Dioph.const_dioph 1)
  have h1 : Dioph {u : α → ℕ | 1 ≤ fq' u} := Dioph.le_dioph (Dioph.const_dioph 1) dq'
  have h2 : Dioph {u : α → ℕ | fn u + fT u + nQ + 2 < f2q' u} :=
    Dioph.lt_dioph
      (Dioph.add_dioph
        (Dioph.add_dioph (Dioph.add_dioph dn dT) (Dioph.const_dioph nQ))
        (Dioph.const_dioph 2))
      d2q'
  have h3 : Dioph {u : α → ℕ | fMQ u * (fQ u - 1) + 1 = fQ u ^ (fT u + 1)} :=
    Dioph.eq_dioph
      (Dioph.add_dioph
        (Dioph.mul_dioph dMQ (Dioph.sub_dioph dQ (Dioph.const_dioph 1)))
        (Dioph.const_dioph 1))
      (Dioph.pow_dioph dQ (Dioph.add_dioph dT (Dioph.const_dioph 1)))
  have h4 : Dioph {u : α → ℕ | ∀ p : Fin nQ, BitMask (fS p u) (fMQ u)} :=
    Dioph.ext (dioph_finset_all Finset.univ fun p _ => bitMask_dioph (dS p) dMQ) fun _ => by simp
  have h5 : Dioph {u : α → ℕ | ∀ p : Fin nQ,
      BitMask (fD p u) (fMQ u) ∧ BitMask (fE p u) (fMQ u)} :=
    Dioph.ext (dioph_finset_all Finset.univ fun p _ =>
      Dioph.inter (bitMask_dioph (dD p) dMQ) (bitMask_dioph (dE p) dMQ)) fun _ => by simp
  have h6 : Dioph {u : α → ℕ | ∀ r : Fin 3, BitMask (fC r u) (fH u * fMQ u)} :=
    Dioph.ext (dioph_finset_all Finset.univ fun r _ =>
      bitMask_dioph (dC r) (Dioph.mul_dioph dH dMQ)) fun _ => by simp
  have h7 : Dioph {u : α → ℕ | ∀ r : Fin 3, BitMask (fP r u) (fMQ u)} :=
    Dioph.ext (dioph_finset_all Finset.univ fun r _ => bitMask_dioph (dP r) dMQ) fun _ => by simp
  have h8 : Dioph {u : α → ℕ | ∀ r : Fin 3, BitMask (fA r u) (fH u * fMQ u)} :=
    Dioph.ext (dioph_finset_all Finset.univ fun r _ =>
      bitMask_dioph (dA r) (Dioph.mul_dioph dH dMQ)) fun _ => by simp
  have h9 : Dioph {u : α → ℕ | ∀ r : Fin 3, fcf r u ≤ fH u} :=
    Dioph.ext (dioph_finset_all Finset.univ fun r _ => Dioph.le_dioph (dcf r) dH) fun _ => by simp
  have h10 : Dioph {u : α → ℕ | ∑ p : Fin nQ, fS p u = fMQ u} :=
    Dioph.eq_dioph (diophFn_finset_sum Finset.univ fS fun p _ => dS p) dMQ
  have h11 : Dioph {u : α → ℕ |
      ∑ p ∈ (Finset.univ.filter fun p : Fin nQ => M.prog p = .halt), fS p u = fQ u ^ fT u} :=
    Dioph.eq_dioph
      (diophFn_finset_sum _ fS fun p _ => dS p)
      (Dioph.pow_dioph dQ dT)
  have h12 : Dioph {u : α → ℕ | ∀ r : Fin 3, fA r u + fP r u = fC r u} :=
    Dioph.ext (dioph_finset_all Finset.univ fun r _ =>
      Dioph.eq_dioph (Dioph.add_dioph (dA r) (dP r)) (dC r)) fun _ => by simp
  have h13 : Dioph {u : α → ℕ | ∀ r : Fin 3, BitMask (fC r u) (fH u * fP r u)} :=
    Dioph.ext (dioph_finset_all Finset.univ fun r _ =>
      bitMask_dioph (dC r) (Dioph.mul_dioph dH (dP r))) fun _ => by simp
  have h14 : Dioph {u : α → ℕ | ∀ p : Fin nQ, ∀ r qp qz, M.prog p = .dec r qp qz →
      fD p u + fE p u = fS p u ∧ BitMask (fD p u) (fP r u) ∧
        BitMask (fE p u + fP r u) (fMQ u)} := by
    have hOne : ∀ p : Fin nQ, Dioph {u : α → ℕ | ∀ r qp qz, M.prog p = .dec r qp qz →
        fD p u + fE p u = fS p u ∧ BitMask (fD p u) (fP r u) ∧
          BitMask (fE p u + fP r u) (fMQ u)} := by
      intro p
      cases hp : M.prog p with
      | halt =>
        exact Dioph.ext (Dioph.eq_dioph (Dioph.const_dioph 0) (Dioph.const_dioph 0)) fun _ => by
          simp
      | inc _ _ =>
        exact Dioph.ext (Dioph.eq_dioph (Dioph.const_dioph 0) (Dioph.const_dioph 0)) fun _ => by
          simp
      | dec r qp qz =>
        refine Dioph.ext (Dioph.inter
          (Dioph.eq_dioph (Dioph.add_dioph (dD p) (dE p)) (dS p))
          (Dioph.inter (bitMask_dioph (dD p) (dP r))
            (bitMask_dioph (Dioph.add_dioph (dE p) (dP r)) dMQ))) fun u => ?_
        simp
    exact Dioph.ext (dioph_finset_all Finset.univ fun p _ => hOne p) fun _ => by simp
  have h15 : Dioph {u : α → ℕ | ∀ r : Fin 3,
      fC r u + fQ u * (∑ p ∈ (Finset.univ.filter fun p : Fin nQ =>
          match M.prog p with | .dec r' _ _ => r' = r | _ => False), fD p u) +
        fQ u ^ (fT u + 1) * fcf r u =
      (if r = 0 then fn u else 0) +
        fQ u * (fC r u + ∑ p ∈ (Finset.univ.filter fun p : Fin nQ =>
          match M.prog p with | .inc r' _ => r' = r | _ => False), fS p u)} := by
    have hOne : ∀ r : Fin 3, Dioph {u : α → ℕ |
        fC r u + fQ u * (∑ p ∈ (Finset.univ.filter fun p : Fin nQ =>
            match M.prog p with | .dec r' _ _ => r' = r | _ => False), fD p u) +
          fQ u ^ (fT u + 1) * fcf r u =
        (if r = 0 then fn u else 0) +
          fQ u * (fC r u + ∑ p ∈ (Finset.univ.filter fun p : Fin nQ =>
            match M.prog p with | .inc r' _ => r' = r | _ => False), fS p u)} := by
      intro r
      have dInit : Dioph.DiophFn fun u : α → ℕ => if r = 0 then fn u else 0 := by
        by_cases hr : r = 0
        · simpa [hr] using dn
        · have heq : (fun u : α → ℕ => if r = 0 then fn u else 0) = Function.const (α → ℕ) 0 :=
            funext fun _ => by simp [hr]
          rw [heq]
          exact Dioph.const_dioph 0
      exact Dioph.eq_dioph
        (Dioph.add_dioph
          (Dioph.add_dioph (dC r)
            (Dioph.mul_dioph dQ (diophFn_finset_sum _ fD fun p _ => dD p)))
          (Dioph.mul_dioph (Dioph.pow_dioph dQ (Dioph.add_dioph dT (Dioph.const_dioph 1))) (dcf r)))
        (Dioph.add_dioph dInit
          (Dioph.mul_dioph dQ
            (Dioph.add_dioph (dC r) (diophFn_finset_sum _ fS fun p _ => dS p))))
    exact Dioph.ext (dioph_finset_all Finset.univ fun r _ => hOne r) fun _ => by simp
  have h16 : Dioph {u : α → ℕ | ∀ p' : Fin nQ,
      fS p' u = (if p' = M.init then 1 else 0) +
        fQ u * ((∑ p ∈ (Finset.univ.filter fun p : Fin nQ =>
              match M.prog p with | .inc _ q' => q' = p' | _ => False), fS p u) +
            (∑ p ∈ (Finset.univ.filter fun p : Fin nQ =>
              match M.prog p with | .dec _ qp _ => qp = p' | _ => False), fD p u) +
            (∑ p ∈ (Finset.univ.filter fun p : Fin nQ =>
              match M.prog p with | .dec _ _ qz => qz = p' | _ => False), fE p u))} := by
    have hOne : ∀ p' : Fin nQ, Dioph {u : α → ℕ |
        fS p' u = (if p' = M.init then 1 else 0) +
          fQ u * ((∑ p ∈ (Finset.univ.filter fun p : Fin nQ =>
                match M.prog p with | .inc _ q' => q' = p' | _ => False), fS p u) +
              (∑ p ∈ (Finset.univ.filter fun p : Fin nQ =>
                match M.prog p with | .dec _ qp _ => qp = p' | _ => False), fD p u) +
              (∑ p ∈ (Finset.univ.filter fun p : Fin nQ =>
                match M.prog p with | .dec _ _ qz => qz = p' | _ => False), fE p u))} := by
      intro p'
      exact Dioph.eq_dioph (dS p')
        (Dioph.add_dioph (Dioph.const_dioph (if p' = M.init then 1 else 0))
          (Dioph.mul_dioph dQ
            (Dioph.add_dioph
              (Dioph.add_dioph
                (diophFn_finset_sum _ fS fun p _ => dS p)
                (diophFn_finset_sum _ fD fun p _ => dD p))
              (diophFn_finset_sum _ fE fun p _ => dE p))))
    exact Dioph.ext (dioph_finset_all Finset.univ fun p' _ => hOne p') fun _ => by simp
  have hAll : Dioph {u : α → ℕ | CM3Valid M (u (Sum.inl 0)) (unpackCM3 (u ∘ Sum.inr))} := by
    have hJoint := Dioph.inter h1 (Dioph.inter h2 (Dioph.inter h3 (Dioph.inter h4
      (Dioph.inter h5 (Dioph.inter h6 (Dioph.inter h7 (Dioph.inter h8
      (Dioph.inter h9 (Dioph.inter h10 (Dioph.inter h11 (Dioph.inter h12
      (Dioph.inter h13 (Dioph.inter h14 (Dioph.inter h15 h16))))))))))))))
    exact Dioph.ext hJoint fun u => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, cm3Valid_iff]
      rfl
  refine Dioph.ext (Dioph.ex_dioph hAll) fun v => ?_
  simp only [Set.mem_ofPred_eq, cm3_halts_iff_exists_pack]
  constructor
  · rintro ⟨t, ht⟩
    change CM3Valid M (Sum.elim v t (Sum.inl 0))
      (unpackCM3 (Sum.elim v t ∘ Sum.inr)) at ht
    have h1 : Sum.elim v t (Sum.inl 0) = v 0 := rfl
    have h2 : Sum.elim v t ∘ Sum.inr = t := funext fun _ => rfl
    rw [h1, h2] at ht
    exact ⟨unpackCM3 t, ht⟩
  · rintro ⟨w, hw⟩
    refine ⟨packCM3 w, ?_⟩
    have h1 : Sum.elim v (packCM3 w) (Sum.inl 0) = v 0 := rfl
    have h2 : Sum.elim v (packCM3 w) ∘ Sum.inr = packCM3 w := funext fun _ => rfl
    change CM3Valid M (Sum.elim v (packCM3 w) (Sum.inl 0))
      (unpackCM3 (Sum.elim v (packCM3 w) ∘ Sum.inr))
    rwa [h1, h2, unpack_packCM3]

/-- MRDP theorem for unary predicates on `ℕ`: every recursively enumerable predicate on `ℕ` is
Diophantine. -/
theorem rePred_nat_dioph {p : ℕ → Prop} (hp : REPred p) :
    Dioph {v : Fin 1 → ℕ | p (v 0)} := by
  obtain ⟨nQ, C, hC⟩ := exists_cm3_of_rePred_nat hp
  exact Dioph.ext (cm3_halts_dioph C) fun v => by simp [hC (v 0)]

/-- There exists an undecidable Diophantine subset `K ⊆ ℕ`. -/
theorem exists_undecidable_dioph :
    ∃ K : ℕ → Prop, Dioph {v : Fin 1 → ℕ | K (v 0)} ∧ ¬ ComputablePred K := by
  obtain ⟨nQ, C, hC⟩ := exists_cm3_universal
  refine ⟨C.Halts, cm3_halts_dioph C, fun hcomp => ?_⟩
  have hcode : ComputablePred fun c : Nat.Partrec.Code => (c.eval 0).Dom := by
    obtain ⟨inst, hf⟩ := hcomp
    let _ : DecidablePred fun c : Nat.Partrec.Code => C.Halts (Encodable.encode c) :=
      fun c => inst (Encodable.encode c)
    have h1 : ComputablePred fun c : Nat.Partrec.Code => C.Halts (Encodable.encode c) :=
      ⟨inferInstance, hf.comp Primrec.encode.to_comp⟩
    refine h1.of_eq fun c => ?_
    rw [← hC (Encodable.encode c), Denumerable.ofNat_encode]
  exact ComputablePred.halting_problem 0 hcode


end Papers.arxiv_2210_15642
