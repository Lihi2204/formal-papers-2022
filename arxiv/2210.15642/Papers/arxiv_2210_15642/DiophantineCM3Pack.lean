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
public import Papers.arxiv_2210_15642.DiophantineDigits

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Digit-packed witness structure for 3-counter machine halting (forward packing)

This module defines the Jones–Matiyasevich base-`Q = 2 ^ (q' + 1)` witness pack `CM3Pack`,
its Diophantine validity predicate `CM3Valid`, and proves the forward direction
`cm3_halts_to_pack`: every halting computation of a finite-state 3-counter machine `CM3 (Fin nQ)`
admits a valid base-`Q` digit-packed witness.
-/

public section

namespace Papers.arxiv_2210_15642

/-- Digit-packed witness structure for a halting `CM3 (Fin nQ)` computation. -/
structure CM3Pack (nQ : ℕ) where
  /-- Number of execution steps `T` until halting. -/
  T : ℕ
  /-- Bit-width parameter `q'` setting the packing base `Q = 2 ^ (q' + 1)`. -/
  q' : ℕ
  /-- Base-`Q` geometric mask `∑_{t=0}^T Q^t`. -/
  MQ : ℕ
  /-- State indicator registers `S p = ∑_t [q_t = p] Q^t`. -/
  S : Fin nQ → ℕ
  /-- Positive-decrement transition indicators `D p`. -/
  D : Fin nQ → ℕ
  /-- Zero-decrement transition indicators `E p`. -/
  E : Fin nQ → ℕ
  /-- Packed counter-value registers `C r = ∑_t c_t(r) Q^t`. -/
  C : Fin 3 → ℕ
  /-- Counter-positivity indicator registers `P r = ∑_t [c_t(r) > 0] Q^t`. -/
  P : Fin 3 → ℕ
  /-- Decremented counter registers `A r = C r - P r`. -/
  A : Fin 3 → ℕ
  /-- Final counter values `cf r = c_T(r)` at the halting step. -/
  cf : Fin 3 → ℕ

/-- The Jones–Matiyasevich Diophantine system characterizing halting of `M` on input `n`. -/
def CM3Valid {nQ : ℕ} (M : CM3 (Fin nQ)) (n : ℕ) (w : CM3Pack nQ) : Prop :=
  let Q := 2 ^ (w.q' + 1)
  let H := 2 ^ w.q' - 1
  1 ≤ w.q' ∧
  n + w.T + nQ + 2 < 2 ^ w.q' ∧
  w.MQ * (Q - 1) + 1 = Q ^ (w.T + 1) ∧
  (∀ p : Fin nQ, BitMask (w.S p) w.MQ) ∧
  (∀ p : Fin nQ, BitMask (w.D p) w.MQ ∧ BitMask (w.E p) w.MQ) ∧
  (∀ r : Fin 3, BitMask (w.C r) (H * w.MQ)) ∧
  (∀ r : Fin 3, BitMask (w.P r) w.MQ) ∧
  (∀ r : Fin 3, BitMask (w.A r) (H * w.MQ)) ∧
  (∀ r : Fin 3, w.cf r ≤ H) ∧
  (∑ p : Fin nQ, w.S p = w.MQ) ∧
  (∑ p ∈ (@Finset.filter _ (fun p : Fin nQ => M.prog p = .halt)
      (fun _ => Classical.propDecidable _) Finset.univ), w.S p = Q ^ w.T) ∧
  (∀ r : Fin 3, w.A r + w.P r = w.C r) ∧
  (∀ r : Fin 3, BitMask (w.C r) (H * w.P r)) ∧
  (∀ p : Fin nQ, ∀ r qp qz, M.prog p = .dec r qp qz →
    w.D p + w.E p = w.S p ∧ BitMask (w.D p) (w.P r) ∧ BitMask (w.E p + w.P r) w.MQ) ∧
  (∀ r : Fin 3,
    w.C r + Q * (∑ p ∈ (@Finset.filter _ (fun p : Fin nQ =>
        match M.prog p with | .dec r' _ _ => r' = r | _ => False)
        (fun _ => Classical.propDecidable _) Finset.univ), w.D p) +
      Q ^ (w.T + 1) * w.cf r =
    (if r = 0 then n else 0) +
      Q * (w.C r + ∑ p ∈ (@Finset.filter _ (fun p : Fin nQ =>
        match M.prog p with | .inc r' _ => r' = r | _ => False)
        (fun _ => Classical.propDecidable _) Finset.univ), w.S p)) ∧
  (∀ p' : Fin nQ,
    w.S p' = (if p' = M.init then 1 else 0) +
      Q * ((∑ p ∈ (@Finset.filter _ (fun p : Fin nQ =>
            match M.prog p with | .inc _ q' => q' = p' | _ => False)
            (fun _ => Classical.propDecidable _) Finset.univ), w.S p) +
          (∑ p ∈ (@Finset.filter _ (fun p : Fin nQ =>
            match M.prog p with | .dec _ qp _ => qp = p' | _ => False)
            (fun _ => Classical.propDecidable _) Finset.univ), w.D p) +
          (∑ p ∈ (@Finset.filter _ (fun p : Fin nQ =>
            match M.prog p with | .dec _ _ qz => qz = p' | _ => False)
            (fun _ => Classical.propDecidable _) Finset.univ), w.E p)))

/-- Unfolding lemma for `CM3Valid` across module boundaries. -/
theorem cm3Valid_iff {nQ : ℕ} (M : CM3 (Fin nQ)) (n : ℕ) (w : CM3Pack nQ) :
    CM3Valid M n w ↔
      let Q := 2 ^ (w.q' + 1)
      let H := 2 ^ w.q' - 1
      1 ≤ w.q' ∧
      n + w.T + nQ + 2 < 2 ^ w.q' ∧
      w.MQ * (Q - 1) + 1 = Q ^ (w.T + 1) ∧
      (∀ p : Fin nQ, BitMask (w.S p) w.MQ) ∧
      (∀ p : Fin nQ, BitMask (w.D p) w.MQ ∧ BitMask (w.E p) w.MQ) ∧
      (∀ r : Fin 3, BitMask (w.C r) (H * w.MQ)) ∧
      (∀ r : Fin 3, BitMask (w.P r) w.MQ) ∧
      (∀ r : Fin 3, BitMask (w.A r) (H * w.MQ)) ∧
      (∀ r : Fin 3, w.cf r ≤ H) ∧
      (∑ p : Fin nQ, w.S p = w.MQ) ∧
      (∑ p ∈ (@Finset.filter _ (fun p : Fin nQ => M.prog p = .halt)
          (fun _ => Classical.propDecidable _) Finset.univ), w.S p = Q ^ w.T) ∧
      (∀ r : Fin 3, w.A r + w.P r = w.C r) ∧
      (∀ r : Fin 3, BitMask (w.C r) (H * w.P r)) ∧
      (∀ p : Fin nQ, ∀ r qp qz, M.prog p = .dec r qp qz →
        w.D p + w.E p = w.S p ∧ BitMask (w.D p) (w.P r) ∧ BitMask (w.E p + w.P r) w.MQ) ∧
      (∀ r : Fin 3,
        w.C r + Q * (∑ p ∈ (@Finset.filter _ (fun p : Fin nQ =>
            match M.prog p with | .dec r' _ _ => r' = r | _ => False)
            (fun _ => Classical.propDecidable _) Finset.univ), w.D p) +
          Q ^ (w.T + 1) * w.cf r =
        (if r = 0 then n else 0) +
          Q * (w.C r + ∑ p ∈ (@Finset.filter _ (fun p : Fin nQ =>
            match M.prog p with | .inc r' _ => r' = r | _ => False)
            (fun _ => Classical.propDecidable _) Finset.univ), w.S p)) ∧
      (∀ p' : Fin nQ,
        w.S p' = (if p' = M.init then 1 else 0) +
          Q * ((∑ p ∈ (@Finset.filter _ (fun p : Fin nQ =>
                match M.prog p with | .inc _ q' => q' = p' | _ => False)
                (fun _ => Classical.propDecidable _) Finset.univ), w.S p) +
              (∑ p ∈ (@Finset.filter _ (fun p : Fin nQ =>
                match M.prog p with | .dec _ qp _ => qp = p' | _ => False)
                (fun _ => Classical.propDecidable _) Finset.univ), w.D p) +
              (∑ p ∈ (@Finset.filter _ (fun p : Fin nQ =>
                match M.prog p with | .dec _ _ qz => qz = p' | _ => False)
                (fun _ => Classical.propDecidable _) Finset.univ), w.E p))) :=
  Iff.rfl


/-- Forward direction of the Jones–Matiyasevich encoding: every halting computation of `M` on
input `n` admits a valid base-`Q` digit-packed witness. -/
theorem cm3_halts_to_pack {nQ : ℕ} (M : CM3 (Fin nQ)) (n : ℕ) (h : M.Halts n) :
    ∃ w : CM3Pack nQ, CM3Valid M n w := by
  classical
  rw [CM3.halts_iff, CM3.haltsFrom_iff] at h
  rcases h with ⟨T, qf, cf_end, hexec, hhalt⟩
  -- Take the earliest halting step `T₀ ≤ T` so intermediate states are non-halting.
  have hex_min : ∃ T₀ qf₀ cf₀, M.exec T₀ (M.init, ![n, 0, 0]) = some (qf₀, cf₀) ∧
      M.prog qf₀ = .halt := ⟨T, qf, cf_end, hexec, hhalt⟩
  let T₀ := Nat.find hex_min
  obtain ⟨qf₀, cf₀, hexec₀, hhalt₀⟩ := Nat.find_spec hex_min
  -- Extract the sequence of configurations `(q t, c t)` for `t ≤ T₀`.
  have hcfg_ex : ∀ t : ℕ, t ≤ T₀ →
      ∃ cfg : Fin nQ × (Fin 3 → ℕ), M.exec t (M.init, ![n, 0, 0]) = some cfg := by
    intro t ht
    have hadd : M.exec (t + (T₀ - t)) (M.init, ![n, 0, 0]) = some (qf₀, cf₀) := by
      rwa [Nat.add_sub_of_le ht]
    rw [CM3.exec_add] at hadd
    cases h : M.exec t (M.init, ![n, 0, 0]) with
    | none => simp [h] at hadd
    | some cfg => exact ⟨cfg, rfl⟩
  let cfgOf : ℕ → Fin nQ × (Fin 3 → ℕ) := fun t =>
    if h : t ≤ T₀ then (hcfg_ex t h).choose else (M.init, ![0, 0, 0])
  have hcfg_eq : ∀ t (ht : t ≤ T₀), M.exec t (M.init, ![n, 0, 0]) = some (cfgOf t) := by
    intro t ht
    simp only [cfgOf, ht, dite_true]
    exact (hcfg_ex t ht).choose_spec
  have hcfg0 : cfgOf 0 = (M.init, ![n, 0, 0]) := by
    have h := hcfg_eq 0 (Nat.zero_le T₀)
    simpa using h.symm
  have hcfgT : cfgOf T₀ = (qf₀, cf₀) := by
    have h := hcfg_eq T₀ le_rfl
    rw [hexec₀] at h
    exact Option.some.inj h.symm
  have hstep : ∀ t, t < T₀ → M.step (cfgOf t) = some (cfgOf (t + 1)) := by
    intro t ht
    have h1 := hcfg_eq (t + 1) (by omega)
    rw [show t + 1 = t + 1 from rfl, CM3.exec_add, hcfg_eq t (by omega), Option.bind_some,
      CM3.exec_succ] at h1
    cases hs : M.step (cfgOf t) with
    | none => simp [hs] at h1
    | some cfg' =>
      simp only [hs, Option.bind_some, CM3.exec_zero, Option.some.injEq] at h1
      rw [h1]
  have hnonhalt : ∀ t, t < T₀ → M.prog (cfgOf t).1 ≠ .halt := by
    intro t ht hh
    exact Nat.find_min hex_min ht ⟨(cfgOf t).1, (cfgOf t).2, hcfg_eq t (by omega), hh⟩
  have hc_le : ∀ t, t ≤ T₀ → ∀ r : Fin 3, (cfgOf t).2 r ≤ n + t := by
    intro t
    induction t with
    | zero =>
      intro _ r; rw [hcfg0]; fin_cases r <;> simp
    | succ t ih =>
      intro ht r
      have hst := hstep t (by omega)
      have ih' := ih (by omega)
      cases hp : M.prog (cfgOf t).1 with
      | halt => exact absurd hp (hnonhalt t (by omega))
      | inc r' q' =>
        have hst' : M.step ((cfgOf t).1, (cfgOf t).2) = some (cfgOf (t + 1)) := hst
        rw [CM3.step_inc M hp] at hst'
        have h2 := congrArg Prod.snd (Option.some.inj hst')
        rw [← h2]
        by_cases hrr : r = r'
        · subst hrr; simp only [Function.update_self]; have := ih' r; omega
        · simp only [Function.update_of_ne hrr]; have := ih' r; omega
      | dec r' qp qz =>
        by_cases hz : (cfgOf t).2 r' = 0
        · rw [CM3.step_dec_zero M hp hz] at hst
          have h2 := congrArg Prod.snd (Option.some.inj hst)
          rw [← h2]; dsimp only; have := ih' r; omega
        · rw [CM3.step_dec_pos M hp hz] at hst
          have h2 := congrArg Prod.snd (Option.some.inj hst)
          rw [← h2]
          by_cases hrr : r = r'
          · subst hrr; simp only [Function.update_self]; have := ih' r; omega
          · simp only [Function.update_of_ne hrr]; have := ih' r; omega
  let q' : ℕ := n + T₀ + nQ + 3
  have hq'1 : 1 ≤ q' := by omega
  have h2q'_gt : n + T₀ + nQ + 2 < 2 ^ q' := by
    have hlin := Nat.lt_two_pow_self (n := q')
    omega
  let Q : ℕ := 2 ^ (q' + 1)
  let H : ℕ := 2 ^ q' - 1
  have hQpos : 0 < Q := Nat.two_pow_pos (q' + 1)
  have hQ2 : 2 ≤ Q := by
    dsimp only [Q]; rw [pow_succ (2 : ℕ) q']; have := Nat.two_pow_pos q'; omega
  have hH_ge : n + T₀ + nQ + 2 ≤ H := by omega
  have h2H_lt_Q : 2 * H + 2 = Q := by
    dsimp only [Q, H]; rw [pow_succ (2 : ℕ) q']; have := Nat.two_pow_pos q'; omega
  let pack : (ℕ → ℕ) → ℕ := fun d => ∑ t ∈ Finset.range (T₀ + 1), Q ^ t * d t
  have hdigit_pack : ∀ (d : ℕ → ℕ), (∀ t ≤ T₀, d t < Q) →
      ∀ t : ℕ, digit Q (pack d) t = if t ≤ T₀ then d t else 0 := by
    intro d hd t
    have hterm : ∀ k ∈ Finset.range (T₀ + 1), ∀ u : ℕ,
        digit Q (Q ^ k * d k) u = if u = k then d k else 0 := fun k hk u =>
      digit_pow_mul_lt hQpos (hd k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) k u
    have hnc : ∀ u : ℕ, ∑ k ∈ Finset.range (T₀ + 1), digit Q (Q ^ k * d k) u < Q := by
      intro u
      have hsum : ∑ k ∈ Finset.range (T₀ + 1), digit Q (Q ^ k * d k) u =
          if u ≤ T₀ then d u else 0 := by
        rw [Finset.sum_congr rfl fun k hk => hterm k hk u]
        by_cases hu : u ≤ T₀
        · simp only [hu, ↓reduceIte]
          rw [Finset.sum_ite_eq]
          simp [Finset.mem_range, Nat.lt_succ_of_le hu]
        · simp only [hu, ↓reduceIte]
          refine Finset.sum_eq_zero fun k hk => ?_
          have : u ≠ k := by have := Finset.mem_range.mp hk; omega
          simp [this]
      rw [hsum]
      split_ifs with hu
      · exact hd u hu
      · exact hQpos
    dsimp only [pack]
    rw [digit_sum_eq hQpos _ _ hnc t]
    rw [Finset.sum_congr rfl fun k hk => hterm k hk t]
    by_cases ht : t ≤ T₀
    · simp only [ht, ↓reduceIte]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range, Nat.lt_succ_of_le ht]
    · simp only [ht, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk => ?_
      have : t ≠ k := by have := Finset.mem_range.mp hk; omega
      simp [this]
  let dS : Fin nQ → ℕ → ℕ := fun p t => if (cfgOf t).1 = p then 1 else 0
  let dC : Fin 3 → ℕ → ℕ := fun r t => (cfgOf t).2 r
  let dP : Fin 3 → ℕ → ℕ := fun r t => if 0 < (cfgOf t).2 r then 1 else 0
  let dA : Fin 3 → ℕ → ℕ := fun r t => (cfgOf t).2 r - dP r t
  let dD : Fin nQ → ℕ → ℕ := fun p t =>
    match M.prog p with
    | .dec r _ _ => if (cfgOf t).1 = p ∧ 0 < (cfgOf t).2 r then 1 else 0
    | _ => 0
  let dE : Fin nQ → ℕ → ℕ := fun p t =>
    match M.prog p with
    | .dec r _ _ => if (cfgOf t).1 = p ∧ (cfgOf t).2 r = 0 then 1 else 0
    | _ => 0
  let w : CM3Pack nQ :=
    { T := T₀
      q' := q'
      MQ := geomSum Q T₀
      S := fun p => pack (dS p)
      D := fun p => pack (dD p)
      E := fun p => pack (dE p)
      C := fun r => pack (dC r)
      P := fun r => pack (dP r)
      A := fun r => pack (dA r)
      cf := fun r => (cfgOf T₀).2 r }
  have hdigS : ∀ p t, digit Q (w.S p) t = if t ≤ T₀ then dS p t else 0 := fun p =>
    hdigit_pack (dS p) fun t _ => by dsimp only [dS]; split_ifs <;> omega
  have hdigD : ∀ p t, digit Q (w.D p) t = if t ≤ T₀ then dD p t else 0 := fun p =>
    hdigit_pack (dD p) fun t _ => by
      dsimp only [dD]; cases M.prog p <;> dsimp only <;> (try split_ifs) <;> omega
  have hdigE : ∀ p t, digit Q (w.E p) t = if t ≤ T₀ then dE p t else 0 := fun p =>
    hdigit_pack (dE p) fun t _ => by
      dsimp only [dE]; cases M.prog p <;> dsimp only <;> (try split_ifs) <;> omega
  have hdigC : ∀ r t, digit Q (w.C r) t = if t ≤ T₀ then dC r t else 0 := fun r =>
    hdigit_pack (dC r) fun t ht => by
      have := hc_le t ht r; dsimp only [dC]; omega
  have hdigP : ∀ r t, digit Q (w.P r) t = if t ≤ T₀ then dP r t else 0 := fun r =>
    hdigit_pack (dP r) fun t _ => by dsimp only [dP]; split_ifs <;> omega
  have hdigA : ∀ r t, digit Q (w.A r) t = if t ≤ T₀ then dA r t else 0 := fun r =>
    hdigit_pack (dA r) fun t ht => by
      have := hc_le t ht r; dsimp only [dA, dP]; omega
  have hBM_MQ : BitMask w.MQ (geomSum Q T₀) := bitMask_refl _
  have hBM_P : ∀ r : Fin 3, BitMask (w.P r) (geomSum Q T₀) := fun r =>
    bitMask_geomSum_iff.mpr fun t => by
      rw [hdigP r t]; dsimp only [dP]; split_ifs <;> omega
  refine ⟨w, hq'1, h2q'_gt, geomSum_mul_add_one (by omega) T₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact bitMask_geomSum_iff.mpr fun t => by
      rw [hdigS p t]; dsimp only [dS]; split_ifs <;> omega
  · intro p
    refine ⟨bitMask_geomSum_iff.mpr fun t => ?_, bitMask_geomSum_iff.mpr fun t => ?_⟩
    · rw [hdigD p t]; dsimp only [dD]
      cases M.prog p <;> dsimp only <;> split_ifs <;> omega
    · rw [hdigE p t]; dsimp only [dE]
      cases M.prog p <;> dsimp only <;> split_ifs <;> omega
  · intro r
    exact (bitMask_halfMask_mul_iff hBM_MQ).mpr fun t => by
      rw [hdigC r t, digit_geomSum (by omega) T₀ t]
      split_ifs with ht
      · have := hc_le t ht r; dsimp only [dC]; omega
      · omega
  · exact hBM_P
  · intro r
    exact (bitMask_halfMask_mul_iff hBM_MQ).mpr fun t => by
      rw [hdigA r t, digit_geomSum (by omega) T₀ t]
      split_ifs with ht
      · have := hc_le t ht r; dsimp only [dA, dP]; omega
      · omega
  · intro r
    dsimp only [w]; have := hc_le T₀ le_rfl r; omega
  · -- `∑ p, w.S p = w.MQ`
    refine eq_of_forall_digit_eq (Nat.succ_pos q') fun t => ?_
    have hnc : ∀ u, ∑ p : Fin nQ, digit Q (w.S p) u < Q := fun u => by
      have hle : ∑ p : Fin nQ, digit Q (w.S p) u ≤ ∑ _p : Fin nQ, 1 :=
        Finset.sum_le_sum fun p _ => by
          rw [hdigS p u]; dsimp only [dS]; split_ifs <;> omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        at hle
      omega
    rw [digit_sum_eq hQpos _ _ hnc t, digit_geomSum (by omega) T₀ t]
    simp_rw [hdigS]
    by_cases ht : t ≤ T₀
    · simp only [ht, ↓reduceIte, dS]
      rw [Finset.sum_ite_eq]
      simp
    · simp [ht]
  · -- `∑_{p ∈ halt} w.S p = Q ^ T₀`
    refine eq_of_forall_digit_eq (Nat.succ_pos q') fun t => ?_
    have hnc : ∀ u, ∑ p ∈ Finset.univ.filter (fun p : Fin nQ => M.prog p = .halt),
        digit Q (w.S p) u < Q := fun u => by
      have hle : ∑ p ∈ Finset.univ.filter (fun p : Fin nQ => M.prog p = .halt),
          digit Q (w.S p) u ≤ ∑ _p : Fin nQ, 1 := by
        refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
        exact Finset.sum_le_sum fun p _ => by
          rw [hdigS p u]; dsimp only [dS]; split_ifs <;> omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        at hle
      omega
    rw [digit_sum_eq hQpos _ _ hnc t,
      show digit Q (Q ^ T₀) t = if t = T₀ then 1 else 0 by
        simpa only [mul_one] using digit_pow_mul_lt hQpos (by omega : 1 < Q) T₀ t]
    simp_rw [hdigS]
    by_cases ht : t = T₀
    · subst ht
      simp only [le_rfl, ↓reduceIte, dS]
      rw [Finset.sum_ite_eq]
      simp [hcfgT, hhalt₀]
    · simp only [ht, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hph : M.prog p = .halt := (Finset.mem_filter.mp hp).2
      split_ifs with hle
      · dsimp only [dS]
        have hne : (cfgOf t).1 ≠ p := fun heq => hnonhalt t (by omega) (heq ▸ hph)
        simp [hne]
      · rfl
  · -- `w.A r + w.P r = w.C r`
    intro r
    refine eq_of_forall_digit_eq (Nat.succ_pos q') fun t => ?_
    have hnc : ∀ u, digit Q (w.A r) u + digit Q (w.P r) u < Q := fun u => by
      rw [hdigA r u, hdigP r u]
      split_ifs with hu
      · have := hc_le u hu r; dsimp only [dA, dP]; split_ifs <;> omega
      · omega
    rw [digit_add_eq hQpos hnc t, hdigA r t, hdigP r t, hdigC r t]
    split_ifs with ht
    · dsimp only [dA, dP, dC]; split_ifs <;> omega
    · rfl
  · -- `BitMask (w.C r) (H * w.P r)`
    intro r
    exact (bitMask_halfMask_mul_iff (hBM_P r)).mpr fun t => by
      rw [hdigC r t, hdigP r t]
      split_ifs with ht
      · have := hc_le t ht r; dsimp only [dC, dP]; split_ifs <;> omega
      · omega
  · -- `dec` branch indicators
    intro p r qp qz hp
    refine ⟨?_, ?_, ?_⟩
    · refine eq_of_forall_digit_eq (Nat.succ_pos q') fun t => ?_
      have hnc : ∀ u, digit Q (w.D p) u + digit Q (w.E p) u < Q := fun u => by
        rw [hdigD p u, hdigE p u]
        dsimp only [dD, dE]; simp only [hp]; split_ifs <;> omega
      rw [digit_add_eq hQpos hnc t, hdigD p t, hdigE p t, hdigS p t]
      split_ifs with ht
      · dsimp only [dD, dE, dS]; simp only [hp]; by_cases h1 : (cfgOf t).1 = p <;>
          by_cases h2 : (cfgOf t).2 r = 0 <;> simp [h1, h2, Nat.pos_iff_ne_zero]
      · rfl
    · rw [bitMask_iff_forall_digit (Nat.succ_pos q')]
      intro t
      rw [hdigD p t, hdigP r t]
      split_ifs with ht
      · dsimp only [dD, dP]; simp only [hp]
        by_cases h2 : 0 < (cfgOf t).2 r
        · simp [h2, bitMask_one_iff]; split_ifs <;> omega
        · simp [h2, bitMask_zero_iff]
      · simp [bitMask_zero_iff]
    · refine bitMask_geomSum_iff.mpr fun t => ?_
      have hnc : ∀ u, digit Q (w.E p) u + digit Q (w.P r) u < Q := fun u => by
        rw [hdigE p u, hdigP r u]
        dsimp only [dE, dP]; simp only [hp]; split_ifs <;> omega
      rw [digit_add_eq hQpos hnc t, hdigE p t, hdigP r t]
      split_ifs with ht
      · dsimp only [dE, dP]; simp only [hp]; split_ifs <;> omega
      · omega
  · -- Counter update equation
    intro r
    let decSet := Finset.univ.filter fun p : Fin nQ =>
      match M.prog p with | .dec r' _ _ => r' = r | _ => False
    let incSet := Finset.univ.filter fun p : Fin nQ =>
      match M.prog p with | .inc r' _ => r' = r | _ => False
    have hdigDec : ∀ u, digit Q (∑ p ∈ decSet, w.D p) u =
        if u < T₀ then
          match M.prog (cfgOf u).1 with
          | .dec r' _ _ => if r' = r ∧ 0 < (cfgOf u).2 r then 1 else 0
          | _ => 0
        else 0 := by
      intro u
      have hnc : ∀ v, ∑ p ∈ decSet, digit Q (w.D p) v < Q := fun v => by
        have hle : ∑ p ∈ decSet, digit Q (w.D p) v ≤ ∑ _p : Fin nQ, 1 := by
          refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
          exact Finset.sum_le_sum fun p _ => by
            rw [hdigD p v]; dsimp only [dD]
            cases M.prog p <;> dsimp only <;> split_ifs <;> omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          at hle
        omega
      rw [digit_sum_eq hQpos _ _ hnc u]
      simp_rw [hdigD]
      by_cases hu : u < T₀
      · have hle : u ≤ T₀ := le_of_lt hu
        simp only [hu, hle, ↓reduceIte]
        have hsum_single : ∑ p ∈ decSet, dD p u =
            if (cfgOf u).1 ∈ decSet then dD (cfgOf u).1 u else 0 := by
          by_cases hmem : (cfgOf u).1 ∈ decSet
          · simp only [hmem, ite_true]
            rw [Finset.sum_eq_single (cfgOf u).1]
            · intro p _ hpne
              dsimp only [dD]; cases M.prog p <;> simp [Ne.symm hpne]
            · intro hnot; exact absurd hmem hnot
          · simp only [hmem, ite_false]
            refine Finset.sum_eq_zero fun p hp => ?_
            have hpne : (cfgOf u).1 ≠ p := fun heq => hmem (heq ▸ hp)
            dsimp only [dD]; cases M.prog p <;> simp [hpne]
        rw [hsum_single]
        dsimp only [decSet, dD]
        cases hp : M.prog (cfgOf u).1 with
        | halt => simp [hp]
        | inc _ _ => simp [hp]
        | dec r' qp qz =>
          by_cases hrr : r' = r
          · subst hrr; simp [hp]
          · simp [hp, hrr]
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_eq_zero fun p hp => ?_
        by_cases hle : u ≤ T₀
        · have huT : u = T₀ := by omega
          subst huT
          simp only [le_rfl, ↓reduceIte, dD]
          have hne : (cfgOf T₀).1 ≠ p := by
            intro heq
            have hmem := (Finset.mem_filter.mp hp).2
            rw [← heq, hcfgT, hhalt₀] at hmem
            exact hmem
          cases M.prog p <;> simp [hne]
        · simp [hle]
    have hdigInc : ∀ u, digit Q (∑ p ∈ incSet, w.S p) u =
        if u < T₀ then
          match M.prog (cfgOf u).1 with
          | .inc r' _ => if r' = r then 1 else 0
          | _ => 0
        else 0 := by
      intro u
      have hnc : ∀ v, ∑ p ∈ incSet, digit Q (w.S p) v < Q := fun v => by
        have hle : ∑ p ∈ incSet, digit Q (w.S p) v ≤ ∑ _p : Fin nQ, 1 := by
          refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
          exact Finset.sum_le_sum fun p _ => by
            rw [hdigS p v]; dsimp only [dS]; split_ifs <;> omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          at hle
        omega
      rw [digit_sum_eq hQpos _ _ hnc u]
      simp_rw [hdigS]
      by_cases hu : u < T₀
      · have hle : u ≤ T₀ := le_of_lt hu
        simp only [hu, hle, ↓reduceIte]
        have hsum_single : ∑ p ∈ incSet, dS p u =
            if (cfgOf u).1 ∈ incSet then 1 else 0 := by
          dsimp only [dS]; rw [Finset.sum_ite_eq]
        rw [hsum_single]
        dsimp only [incSet]
        cases hp : M.prog (cfgOf u).1 <;> simp [hp]
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_eq_zero fun p hp => ?_
        by_cases hle : u ≤ T₀
        · have huT : u = T₀ := by omega
          subst huT
          simp only [le_rfl, ↓reduceIte, dS]
          have hne : (cfgOf T₀).1 ≠ p := by
            intro heq
            have hmem := (Finset.mem_filter.mp hp).2
            rw [← heq, hcfgT, hhalt₀] at hmem
            exact hmem
          simp [hne]
        · simp [hle]
    have hDec_le : ∀ u, digit Q (∑ p ∈ decSet, w.D p) u ≤ 1 := fun u => by
      rw [hdigDec u]; cases M.prog (cfgOf u).1 <;> dsimp only <;> split_ifs <;> omega
    have hInc_le : ∀ u, digit Q (∑ p ∈ incSet, w.S p) u ≤ 1 := fun u => by
      rw [hdigInc u]; cases M.prog (cfgOf u).1 <;> dsimp only <;> split_ifs <;> omega
    have hC_le_H : ∀ u, digit Q (w.C r) u ≤ H := fun u => by
      rw [hdigC r u]; split_ifs with hu
      · have := hc_le u hu r; dsimp only [dC]; omega
      · omega
    have hcf_lt : w.cf r < Q := by dsimp only [w]; have := hc_le T₀ le_rfl r; omega
    have hinit_lt : (if r = 0 then n else 0) < Q := by split_ifs <;> omega
    refine eq_of_forall_digit_eq (Nat.succ_pos q') fun t => ?_
    have hncL1 : ∀ u, digit Q (w.C r) u + digit Q (Q * ∑ p ∈ decSet, w.D p) u < Q := by
      intro u; rw [digit_mul_Q hQpos]
      cases u with
      | zero => dsimp only; have := hC_le_H 0; omega
      | succ u' => dsimp only; have := hC_le_H (u' + 1); have := hDec_le u'; omega
    have hncL2 : ∀ u, digit Q (w.C r + Q * ∑ p ∈ decSet, w.D p) u +
        digit Q (Q ^ (T₀ + 1) * w.cf r) u < Q := by
      intro u
      rw [digit_add_eq hQpos hncL1 u, digit_pow_mul_lt hQpos hcf_lt (T₀ + 1) u, digit_mul_Q hQpos]
      by_cases hu : u = T₀ + 1
      · subst hu
        dsimp only
        rw [hdigC r (T₀ + 1), hdigDec T₀]
        simp only [show ¬ (T₀ + 1 ≤ T₀) by omega, show ¬ (T₀ < T₀) by omega, ite_false, ite_true]
        omega
      · simp only [hu, ite_false]; cases u with
        | zero => dsimp only; have := hC_le_H 0; omega
        | succ u' => dsimp only; have := hC_le_H (u' + 1); have := hDec_le u'; omega
    have hncR1 : ∀ u, digit Q (w.C r) u + digit Q (∑ p ∈ incSet, w.S p) u < Q := fun u => by
      have := hC_le_H u; have := hInc_le u; omega
    have hncR2 : ∀ u, digit Q (if r = 0 then n else 0) u +
        digit Q (Q * (w.C r + ∑ p ∈ incSet, w.S p)) u < Q := by
      intro u
      rw [digit_const_lt (by omega) hinit_lt u, digit_mul_Q hQpos]
      cases u with
      | zero => simp; omega
      | succ u' =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add]
        rw [digit_add_eq hQpos hncR1 u']; exact hncR1 u'
    rw [digit_add_eq hQpos hncL2 t, digit_add_eq hQpos hncL1 t, digit_add_eq hQpos hncR2 t,
      digit_const_lt (by omega) hinit_lt t, digit_pow_mul_lt hQpos hcf_lt (T₀ + 1) t,
      digit_mul_Q hQpos, digit_mul_Q hQpos]
    cases t with
    | zero =>
      simp only [↓reduceIte, Nat.zero_ne_add_one, add_zero, hdigC r 0, Nat.zero_le, dC, hcfg0]
      fin_cases r <;> simp
    | succ t' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add]
      rw [digit_add_eq hQpos hncR1 t']
      by_cases ht : t' < T₀
      · have hne : t' + 1 ≠ T₀ + 1 := by omega
        rw [hdigC r (t' + 1), hdigC r t', hdigDec t', hdigInc t']
        simp only [hne, ht, show t' + 1 ≤ T₀ by omega, show t' ≤ T₀ by omega,
          ite_true, ite_false, add_zero]
        dsimp only [dC]
        have hst := hstep t' ht
        cases hp : M.prog (cfgOf t').1 with
        | halt => exact absurd hp (hnonhalt t' ht)
        | inc r' q' =>
          have hst' : M.step ((cfgOf t').1, (cfgOf t').2) = some (cfgOf (t' + 1)) := hst
          rw [CM3.step_inc M hp] at hst'
          have h2 := congrArg Prod.snd (Option.some.inj hst')
          rw [← h2]
          by_cases hrr : r' = r
          · subst hrr; simp [Function.update]
          · simp [Function.update, hrr, Ne.symm hrr]
        | dec r' qp qz =>
          by_cases hz : (cfgOf t').2 r' = 0
          · rw [CM3.step_dec_zero M hp hz] at hst
            have h2 := congrArg Prod.snd (Option.some.inj hst)
            rw [← h2]
            by_cases hrr : r' = r
            · subst hrr; simp [hz]
            · simp [hrr]
          · rw [CM3.step_dec_pos M hp hz] at hst
            have h2 := congrArg Prod.snd (Option.some.inj hst)
            rw [← h2]
            by_cases hrr : r' = r
            · subst hrr
              have hpos : 0 < (cfgOf t').2 r' := Nat.pos_of_ne_zero hz
              simp only [Function.update_self, hpos, and_self, ↓reduceIte, add_zero]
              omega
            · simp [Function.update, hrr, Ne.symm hrr]
      · by_cases heq : t' = T₀
        · subst heq
          rw [hdigC r (T₀ + 1), hdigC r T₀, hdigDec T₀, hdigInc T₀]
          simp [w, dC]
        · rw [hdigC r (t' + 1), hdigC r t', hdigDec t', hdigInc t']
          simp [heq, show ¬ (t' + 1 ≤ T₀) by omega, show ¬ (t' ≤ T₀) by omega, ht]
  · -- State update equation
    intro p'
    let sInc := Finset.univ.filter fun p : Fin nQ =>
      match M.prog p with | .inc _ q' => q' = p' | _ => False
    let sDecP := Finset.univ.filter fun p : Fin nQ =>
      match M.prog p with | .dec _ qp _ => qp = p' | _ => False
    let sDecZ := Finset.univ.filter fun p : Fin nQ =>
      match M.prog p with | .dec _ _ qz => qz = p' | _ => False
    have hdigT : ∀ u,
        digit Q ((∑ p ∈ sInc, w.S p) + (∑ p ∈ sDecP, w.D p) + (∑ p ∈ sDecZ, w.E p)) u =
          if u < T₀ then if (cfgOf (u + 1)).1 = p' then 1 else 0 else 0 := by
      intro u
      have hnc1 : ∀ v, ∑ p ∈ sInc, digit Q (w.S p) v < Q := fun v => by
        have hle : ∑ p ∈ sInc, digit Q (w.S p) v ≤ ∑ _p : Fin nQ, 1 := by
          refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
          exact Finset.sum_le_sum fun p _ => by
            rw [hdigS p v]; dsimp only [dS]; split_ifs <;> omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          at hle; omega
      have hnc2 : ∀ v, ∑ p ∈ sDecP, digit Q (w.D p) v < Q := fun v => by
        have hle : ∑ p ∈ sDecP, digit Q (w.D p) v ≤ ∑ _p : Fin nQ, 1 := by
          refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
          exact Finset.sum_le_sum fun p _ => by
            rw [hdigD p v]; dsimp only [dD]
            cases M.prog p <;> dsimp only <;> split_ifs <;> omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          at hle; omega
      have hnc3 : ∀ v, ∑ p ∈ sDecZ, digit Q (w.E p) v < Q := fun v => by
        have hle : ∑ p ∈ sDecZ, digit Q (w.E p) v ≤ ∑ _p : Fin nQ, 1 := by
          refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
          exact Finset.sum_le_sum fun p _ => by
            rw [hdigE p v]; dsimp only [dE]
            cases M.prog p <;> dsimp only <;> split_ifs <;> omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          at hle; omega
      have hval1 : ∀ v, digit Q (∑ p ∈ sInc, w.S p) v =
          if v < T₀ then
            match M.prog (cfgOf v).1 with | .inc _ q' => if q' = p' then 1 else 0 | _ => 0
          else 0 := by
        intro v
        rw [digit_sum_eq hQpos _ _ hnc1 v]
        simp_rw [hdigS]
        by_cases hv : v < T₀
        · simp only [hv, le_of_lt hv, ↓reduceIte, dS]
          rw [Finset.sum_ite_eq]
          dsimp only [sInc]; cases hp : M.prog (cfgOf v).1 <;> simp [hp]
        · simp only [hv, ↓reduceIte]
          refine Finset.sum_eq_zero fun p hp => ?_
          by_cases hle : v ≤ T₀
          · have hvT : v = T₀ := by omega
            subst hvT; simp only [le_rfl, ↓reduceIte, dS]
            have hne : (cfgOf T₀).1 ≠ p := fun heq => by
              have hmem := (Finset.mem_filter.mp hp).2
              rw [← heq, hcfgT, hhalt₀] at hmem; exact hmem
            simp [hne]
          · simp [hle]
      have hval2 : ∀ v, digit Q (∑ p ∈ sDecP, w.D p) v =
          if v < T₀ then
            match M.prog (cfgOf v).1 with
            | .dec r qp _ => if qp = p' ∧ 0 < (cfgOf v).2 r then 1 else 0
            | _ => 0
          else 0 := by
        intro v
        rw [digit_sum_eq hQpos _ _ hnc2 v]
        simp_rw [hdigD]
        by_cases hv : v < T₀
        · simp only [hv, le_of_lt hv, ↓reduceIte]
          have hsing : ∑ p ∈ sDecP, dD p v =
              if (cfgOf v).1 ∈ sDecP then dD (cfgOf v).1 v else 0 := by
            by_cases hmem : (cfgOf v).1 ∈ sDecP
            · simp only [hmem, ite_true]
              rw [Finset.sum_eq_single (cfgOf v).1]
              · intro p _ hpne; dsimp only [dD]; cases M.prog p <;> simp [Ne.symm hpne]
              · intro hnot; exact absurd hmem hnot
            · simp only [hmem, ite_false]
              refine Finset.sum_eq_zero fun p hp => ?_
              have hpne : (cfgOf v).1 ≠ p := fun heq => hmem (heq ▸ hp)
              dsimp only [dD]; cases M.prog p <;> simp [hpne]
          rw [hsing]; dsimp only [sDecP, dD]
          cases hp : M.prog (cfgOf v).1 with
          | halt => simp [hp]
          | inc _ _ => simp [hp]
          | dec r qp qz =>
            by_cases hqp : qp = p' <;> simp [hp, hqp]
        · simp only [hv, ↓reduceIte]
          refine Finset.sum_eq_zero fun p hp => ?_
          by_cases hle : v ≤ T₀
          · have hvT : v = T₀ := by omega
            subst hvT; simp only [le_rfl, ↓reduceIte, dD]
            have hne : (cfgOf T₀).1 ≠ p := fun heq => by
              have hmem := (Finset.mem_filter.mp hp).2
              rw [← heq, hcfgT, hhalt₀] at hmem; exact hmem
            cases M.prog p <;> simp [hne]
          · simp [hle]
      have hval3 : ∀ v, digit Q (∑ p ∈ sDecZ, w.E p) v =
          if v < T₀ then
            match M.prog (cfgOf v).1 with
            | .dec r _ qz => if qz = p' ∧ (cfgOf v).2 r = 0 then 1 else 0
            | _ => 0
          else 0 := by
        intro v
        rw [digit_sum_eq hQpos _ _ hnc3 v]
        simp_rw [hdigE]
        by_cases hv : v < T₀
        · simp only [hv, le_of_lt hv, ↓reduceIte]
          have hsing : ∑ p ∈ sDecZ, dE p v =
              if (cfgOf v).1 ∈ sDecZ then dE (cfgOf v).1 v else 0 := by
            by_cases hmem : (cfgOf v).1 ∈ sDecZ
            · simp only [hmem, ite_true]
              rw [Finset.sum_eq_single (cfgOf v).1]
              · intro p _ hpne; dsimp only [dE]; cases M.prog p <;> simp [Ne.symm hpne]
              · intro hnot; exact absurd hmem hnot
            · simp only [hmem, ite_false]
              refine Finset.sum_eq_zero fun p hp => ?_
              have hpne : (cfgOf v).1 ≠ p := fun heq => hmem (heq ▸ hp)
              dsimp only [dE]; cases M.prog p <;> simp [hpne]
          rw [hsing]; dsimp only [sDecZ, dE]
          cases hp : M.prog (cfgOf v).1 with
          | halt => simp [hp]
          | inc _ _ => simp [hp]
          | dec r qp qz =>
            by_cases hqz : qz = p' <;> simp [hp, hqz]
        · simp only [hv, ↓reduceIte]
          refine Finset.sum_eq_zero fun p hp => ?_
          by_cases hle : v ≤ T₀
          · have hvT : v = T₀ := by omega
            subst hvT; simp only [le_rfl, ↓reduceIte, dE]
            have hne : (cfgOf T₀).1 ≠ p := fun heq => by
              have hmem := (Finset.mem_filter.mp hp).2
              rw [← heq, hcfgT, hhalt₀] at hmem; exact hmem
            cases M.prog p <;> simp [hne]
          · simp [hle]
      have hsum_le1 : ∀ v, digit Q (∑ p ∈ sInc, w.S p) v + digit Q (∑ p ∈ sDecP, w.D p) v +
          digit Q (∑ p ∈ sDecZ, w.E p) v ≤ 1 := fun v => by
        rw [hval1 v, hval2 v, hval3 v]
        split_ifs with hv
        · cases M.prog (cfgOf v).1 with
          | halt => simp
          | inc _ _ => simp; split_ifs <;> omega
          | dec r _ _ =>
            by_cases hz : (cfgOf v).2 r = 0
            · simp [hz]; split_ifs <;> omega
            · have hpos : 0 < (cfgOf v).2 r := Nat.pos_of_ne_zero hz
              simp [hz, hpos]; split_ifs <;> omega
        · omega
      have hncA : ∀ v, digit Q (∑ p ∈ sInc, w.S p) v + digit Q (∑ p ∈ sDecP, w.D p) v < Q :=
        fun v => by have := hsum_le1 v; omega
      have hncB : ∀ v, digit Q ((∑ p ∈ sInc, w.S p) + ∑ p ∈ sDecP, w.D p) v +
          digit Q (∑ p ∈ sDecZ, w.E p) v < Q := fun v => by
        rw [digit_add_eq hQpos hncA v]; have := hsum_le1 v; omega
      rw [digit_add_eq hQpos hncB u, digit_add_eq hQpos hncA u, hval1 u, hval2 u, hval3 u]
      by_cases hu : u < T₀
      · simp only [hu, ↓reduceIte]
        have hst := hstep u hu
        cases hp : M.prog (cfgOf u).1 with
        | halt => exact absurd hp (hnonhalt u hu)
        | inc r q' =>
          rw [CM3.step_inc M hp] at hst
          have h1 := congrArg Prod.fst (Option.some.inj hst)
          rw [← h1]; simp
        | dec r qp qz =>
          by_cases hz : (cfgOf u).2 r = 0
          · rw [CM3.step_dec_zero M hp hz] at hst
            have h1 := congrArg Prod.fst (Option.some.inj hst)
            rw [← h1]; simp [hz]
          · rw [CM3.step_dec_pos M hp hz] at hst
            have h1 := congrArg Prod.fst (Option.some.inj hst)
            have hpos : 0 < (cfgOf u).2 r := Nat.pos_of_ne_zero hz
            rw [← h1]; simp [hz, hpos]
      · simp [hu]
    refine eq_of_forall_digit_eq (Nat.succ_pos q') fun t => ?_
    have hnc : ∀ u, digit Q (if p' = M.init then 1 else 0) u +
        digit Q (Q * ((∑ p ∈ sInc, w.S p) + (∑ p ∈ sDecP, w.D p) + (∑ p ∈ sDecZ, w.E p))) u <
          Q := by
      intro u
      rw [digit_const_lt (by omega) (by split_ifs <;> omega) u, digit_mul_Q hQpos]
      cases u with
      | zero => simp; split_ifs <;> omega
      | succ u' =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add]
        rw [hdigT u']; split_ifs <;> omega
    rw [digit_add_eq hQpos hnc t,
      digit_const_lt (c := if p' = M.init then 1 else 0) (by omega) (by split_ifs <;> omega) t,
      digit_mul_Q hQpos, hdigS p' t]
    cases t with
    | zero =>
      simp only [Nat.zero_le, ↓reduceIte, dS, hcfg0, add_zero, eq_comm]
    | succ t' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, zero_add]
      rw [hdigT t']
      by_cases ht : t' < T₀
      · simp [ht, show t' + 1 ≤ T₀ by omega, dS]
      · simp [ht, show ¬ (t' + 1 ≤ T₀) by omega]

end Papers.arxiv_2210_15642
