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

public import Mathlib.NumberTheory.Dioph

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Ring

/-!
# Diophantine binomial coefficients, bitwise masking, and base-`Q` digit arithmetic

This module builds the Jones–Matiyasevich Diophantine primitives needed to encode 3-counter
machine computations:

* `choose_dioph`: binomial coefficients `(n, m) ↦ n.choose m` are Diophantine (via
  `Mathlib.NumberTheory.Dioph.pow_dioph`).
* `BitMask`, `bitMask_iff_choose_odd`, `bitMask_dioph`: bitwise masking `x ≼₂ y` is
  characterized by Lucas's theorem mod 2 and is therefore Diophantine.
* `digit`, `geomSum`: base-`Q` digit extraction, carry-free addition/scaling/summation lemmas,
  and geometric-sum / half-mask bitwise characterizations.
* `dioph_finset_all`, `diophFn_finset_sum`: finite conjunction and summation combinators for
  `Dioph` and `Dioph.DiophFn`.
-/

public section

namespace Papers.arxiv_2210_15642

/-- Base-`Q` digit at position `t`: `(x / Q ^ t) % Q`. -/
def digit (Q x t : ℕ) : ℕ :=
  (x / Q ^ t) % Q

/-- Geometric sum `∑_{t=0}^T Q^t`. -/
def geomSum (Q T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (T + 1), Q ^ t

/-- Bitwise masking order `x ≼₂ y`: every 1-bit of `x` is also a 1-bit of `y`. -/
def BitMask (x y : ℕ) : Prop :=
  ∀ k : ℕ, x.testBit k = true → y.testBit k = true

theorem bitMask_refl (x : ℕ) : BitMask x x :=
  fun _ h => h

private theorem choose_eq_div_mod (n m : ℕ) :
    Nat.choose n m = ((2 ^ (n + 1) + 1) ^ n / (2 ^ (n + 1)) ^ m) % 2 ^ (n + 1) := by
  set B : ℕ := 2 ^ (n + 1)
  have hBpos : 0 < B := Nat.two_pow_pos (n + 1)
  have hsum_choose : ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := Nat.sum_range_choose n
  have h2n_lt_B : 2 ^ n < B := by
    dsimp only [B]; rw [pow_succ]; have := Nat.two_pow_pos n; omega
  by_cases hmn : m ≤ n
  · have hexp : (B + 1) ^ n = ∑ k ∈ Finset.range (n + 1), n.choose k * B ^ k := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [one_pow, mul_one, Nat.cast_id]
      ring
    let L : ℕ := ∑ k ∈ Finset.range m, n.choose k * B ^ k
    let H : ℕ := ∑ k ∈ Finset.Ico (m + 1) (n + 1), n.choose k * B ^ (k - (m + 1))
    have hsplit : (B + 1) ^ n = L + B ^ m * (n.choose m + B * H) := by
      rw [hexp]
      have h1 : Finset.range (n + 1) = Finset.range (m + 1) ∪ Finset.Ico (m + 1) (n + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (n + 1)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
      rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
      have hhi : ∑ k ∈ Finset.Ico (m + 1) (n + 1), n.choose k * B ^ k = B ^ m * (B * H) := by
        dsimp only [H]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hpow : B ^ k = B ^ m * (B * B ^ (k - (m + 1))) := by
          rw [← pow_succ', ← pow_add, show m + (k - (m + 1) + 1) = k by omega]
        rw [hpow]; ring
      rw [hhi]
      dsimp only [L]
      ring
    have hL_lt : L < B ^ m := by
      cases m with
      | zero => simp [L]
      | succ m' =>
        have hle1 : L ≤ (∑ k ∈ Finset.range (m' + 1), n.choose k) * B ^ m' := by
          dsimp only [L]
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk => ?_
          have hkm' : k ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBpos hkm')
        have hle2 : ∑ k ∈ Finset.range (m' + 1), n.choose k ≤ 2 ^ n := by
          rw [← hsum_choose]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        have hlt3 : 2 ^ n * B ^ m' < B * B ^ m' :=
          Nat.mul_lt_mul_of_pos_right h2n_lt_B (Nat.pow_pos hBpos)
        calc L ≤ (∑ k ∈ Finset.range (m' + 1), n.choose k) * B ^ m' := hle1
          _ ≤ 2 ^ n * B ^ m' := Nat.mul_le_mul_right _ hle2
          _ < B * B ^ m' := hlt3
          _ = B ^ (m' + 1) := by rw [pow_succ']
    have hcm_lt : n.choose m < B := by
      have hle : n.choose m ≤ 2 ^ n := by
        rw [← hsum_choose]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      omega
    rw [hsplit, Nat.add_mul_div_left _ _ (Nat.pow_pos hBpos), Nat.div_eq_of_lt hL_lt,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcm_lt]
  · have hlt : n < m := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    have hB1_le : B + 1 ≤ 2 * B := by omega
    have hpow_lt : (B + 1) ^ n < B ^ m := by
      calc (B + 1) ^ n ≤ (2 * B) ^ n := Nat.pow_le_pow_left hB1_le n
        _ = 2 ^ n * B ^ n := mul_pow 2 B n
        _ < B * B ^ n := Nat.mul_lt_mul_of_pos_right h2n_lt_B (Nat.pow_pos hBpos)
        _ = B ^ (n + 1) := by rw [pow_succ']
        _ ≤ B ^ m := Nat.pow_le_pow_right hBpos (by omega)
    rw [Nat.div_eq_of_lt hpow_lt, Nat.zero_mod]

/-- Binomial coefficients `(n, m) ↦ n.choose m` are Diophantine. -/
theorem choose_dioph {α : Type} {f g : (α → ℕ) → ℕ}
    (df : Dioph.DiophFn f) (dg : Dioph.DiophFn g) :
    Dioph.DiophFn fun v => Nat.choose (f v) (g v) := by
  have hB : Dioph.DiophFn fun v => 2 ^ (f v + 1) :=
    Dioph.pow_dioph (Dioph.const_dioph 2) (Dioph.add_dioph df (Dioph.const_dioph 1))
  have hnum : Dioph.DiophFn fun v => (2 ^ (f v + 1) + 1) ^ f v :=
    Dioph.pow_dioph (Dioph.add_dioph hB (Dioph.const_dioph 1)) df
  have hden : Dioph.DiophFn fun v => (2 ^ (f v + 1)) ^ g v :=
    Dioph.pow_dioph hB dg
  have hres : Dioph.DiophFn fun v =>
      ((2 ^ (f v + 1) + 1) ^ f v / (2 ^ (f v + 1)) ^ g v) % 2 ^ (f v + 1) :=
    Dioph.mod_dioph (Dioph.div_dioph hnum hden) hB
  have heq : (fun v => Nat.choose (f v) (g v)) =
      fun v => ((2 ^ (f v + 1) + 1) ^ f v / (2 ^ (f v + 1)) ^ g v) % 2 ^ (f v + 1) :=
    funext fun v => choose_eq_div_mod (f v) (g v)
  rwa [heq]

/-- Lucas's theorem mod 2 characterizes bitwise masking `BitMask x y ↔ y.choose x % 2 = 1`. -/
theorem bitMask_iff_choose_odd (x y : ℕ) : BitMask x y ↔ Nat.choose y x % 2 = 1 := by
  suffices ∀ s x y : ℕ, x + y = s → (BitMask x y ↔ Nat.choose y x % 2 = 1) from
    this (x + y) x y rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x y hxy
    by_cases h0 : s = 0
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx; subst hy
      simp [BitMask]
    · have hlt : x / 2 + y / 2 < s := by omega
      have hih := ih (x / 2 + y / 2) hlt (x / 2) (y / 2) rfl
      have hluc : Nat.choose y x % 2 =
          (Nat.choose (y % 2) (x % 2) * Nat.choose (y / 2) (x / 2)) % 2 := by
        let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := y) (k := x)
      have hmul_odd : ∀ a b : ℕ, (a * b) % 2 = 1 ↔ a % 2 = 1 ∧ b % 2 = 1 := by
        intro a b
        rw [Nat.mul_mod]
        have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
      have hbit0 : (x.testBit 0 = true → y.testBit 0 = true) ↔
          Nat.choose (y % 2) (x % 2) % 2 = 1 := by
        rw [Nat.testBit_zero, Nat.testBit_zero]
        have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> simp [hx2, hy2]
      have hbits : BitMask x y ↔
          (x.testBit 0 = true → y.testBit 0 = true) ∧ BitMask (x / 2) (y / 2) := by
        constructor
        · intro h
          refine ⟨h 0, fun k hk => ?_⟩
          have h1 := h (k + 1)
          rw [Nat.testBit_succ, Nat.testBit_succ] at h1
          exact h1 hk
        · rintro ⟨h0', hrest⟩ k hk
          cases k with
          | zero => exact h0' hk
          | succ k' =>
            rw [Nat.testBit_succ] at hk ⊢
            exact hrest k' hk
      rw [hbits, hluc, hmul_odd, hbit0, hih]

/-- Bitwise masking `BitMask (f v) (g v)` is Diophantine. -/
theorem bitMask_dioph {α : Type} {f g : (α → ℕ) → ℕ}
    (df : Dioph.DiophFn f) (dg : Dioph.DiophFn g) :
    Dioph {v | BitMask (f v) (g v)} := by
  have h : Dioph {v | Nat.choose (g v) (f v) % 2 = 1} :=
    Dioph.eq_dioph (Dioph.mod_dioph (choose_dioph dg df) (Dioph.const_dioph 2))
      (Dioph.const_dioph 1)
  exact Dioph.ext h fun v => by simp [bitMask_iff_choose_odd]

theorem testBit_eq_digit_testBit {q : ℕ} (x t b : ℕ) (hb : b < q) :
    x.testBit (q * t + b) = (digit (2 ^ q) x t).testBit b := by
  dsimp only [digit]
  rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and, ← pow_mul]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.div_div_eq_div_mul, ← pow_add]

theorem digit_lt {Q : ℕ} (hQ : 0 < Q) (x t : ℕ) : digit Q x t < Q :=
  Nat.mod_lt _ hQ

theorem bitMask_iff_forall_digit {q : ℕ} (hq : 0 < q) (x y : ℕ) :
    BitMask x y ↔ ∀ t : ℕ, BitMask (digit (2 ^ q) x t) (digit (2 ^ q) y t) := by
  constructor
  · intro h t b hb
    by_cases hbq : b < q
    · rw [← testBit_eq_digit_testBit y t b hbq]
      exact h (q * t + b) (by rwa [testBit_eq_digit_testBit x t b hbq])
    · exfalso
      have hge : 2 ^ q ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt : digit (2 ^ q) x t < 2 ^ b :=
        lt_of_lt_of_le (digit_lt (Nat.two_pow_pos q) x t) hge
      have hfalse := Nat.testBit_lt_two_pow hlt
      rw [hb] at hfalse
      exact Bool.noConfusion hfalse
  · intro h k hk
    have hmod : k % q < q := Nat.mod_lt k hq
    have hk_eq : q * (k / q) + k % q = k := Nat.div_add_mod k q
    rw [← hk_eq, testBit_eq_digit_testBit y (k / q) (k % q) hmod]
    exact h (k / q) (k % q) (by rwa [← testBit_eq_digit_testBit x (k / q) (k % q) hmod, hk_eq])

theorem eq_of_forall_digit_eq {q : ℕ} (hq : 0 < q) {x y : ℕ}
    (h : ∀ t : ℕ, digit (2 ^ q) x t = digit (2 ^ q) y t) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hmod : k % q < q := Nat.mod_lt k hq
  have hk_eq : q * (k / q) + k % q = k := Nat.div_add_mod k q
  rw [← hk_eq, testBit_eq_digit_testBit x (k / q) (k % q) hmod,
    testBit_eq_digit_testBit y (k / q) (k % q) hmod, h (k / q)]

theorem digit_zero_val {Q : ℕ} (t : ℕ) : digit Q 0 t = 0 := by
  simp [digit]

theorem digit_const_lt {Q c : ℕ} (hQ : 1 < Q) (hc : c < Q) (t : ℕ) :
    digit Q c t = if t = 0 then c else 0 := by
  cases t with
  | zero => simp [digit, Nat.mod_eq_of_lt hc]
  | succ t' =>
    have hlt : c < Q ^ (t' + 1) :=
      lt_of_lt_of_le hc (le_self_pow₀ (by omega) (Nat.succ_ne_zero t'))
    simp [digit, Nat.div_eq_of_lt hlt]

theorem digit_succ (Q x t : ℕ) : digit Q x (t + 1) = digit Q (x / Q) t := by
  simp [digit, pow_succ', Nat.div_div_eq_div_mul]

theorem digit_add_eq {Q : ℕ} (hQ : 0 < Q) {x y : ℕ}
    (hnc : ∀ t : ℕ, digit Q x t + digit Q y t < Q) :
    ∀ t : ℕ, digit Q (x + y) t = digit Q x t + digit Q y t := by
  intro t
  induction t generalizing x y with
  | zero =>
    have h0 := hnc 0
    simp only [digit, pow_zero, Nat.div_one] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ t ih =>
    have h0 := hnc 0
    simp only [digit, pow_zero, Nat.div_one] at h0
    have hdiv : (x + y) / Q = x / Q + y / Q := by
      have hx : x = x % Q + Q * (x / Q) := by linarith [Nat.div_add_mod x Q]
      have hy : y = y % Q + Q * (y / Q) := by linarith [Nat.div_add_mod y Q]
      calc (x + y) / Q = ((x % Q + y % Q) + Q * (x / Q + y / Q)) / Q := by
            congr 1; linarith
        _ = (x % Q + y % Q) / Q + (x / Q + y / Q) := Nat.add_mul_div_left _ _ hQ
        _ = x / Q + y / Q := by rw [Nat.div_eq_of_lt h0, Nat.zero_add]
    rw [digit_succ, digit_succ, digit_succ, hdiv]
    exact ih fun s => by simpa only [← digit_succ] using hnc (s + 1)

theorem digit_const_mul_eq {Q c : ℕ} (hQ : 0 < Q) {x : ℕ}
    (hnc : ∀ t : ℕ, c * digit Q x t < Q) :
    ∀ t : ℕ, digit Q (c * x) t = c * digit Q x t := by
  intro t
  induction t generalizing x with
  | zero =>
    have h0 := hnc 0
    simp only [digit, pow_zero, Nat.div_one] at h0 ⊢
    calc (c * x) % Q = ((c % Q) * (x % Q)) % Q := Nat.mul_mod c x Q
      _ = ((c % Q) * ((x % Q) % Q)) % Q := by rw [Nat.mod_mod]
      _ = (c * (x % Q)) % Q := (Nat.mul_mod c (x % Q) Q).symm
      _ = c * (x % Q) := Nat.mod_eq_of_lt h0
  | succ t ih =>
    have h0 := hnc 0
    simp only [digit, pow_zero, Nat.div_one] at h0
    have hx : x = x % Q + Q * (x / Q) := by linarith [Nat.div_add_mod x Q]
    have hmul_eq : c * x = c * (x % Q) + Q * (c * (x / Q)) := by
      conv_lhs => rw [hx]
      ring
    have hdiv : (c * x) / Q = c * (x / Q) := by
      rw [hmul_eq, Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt h0, Nat.zero_add]
    rw [digit_succ, digit_succ, hdiv]
    exact ih fun s => by simpa only [← digit_succ] using hnc (s + 1)

theorem digit_sum_eq {ι : Type*} {Q : ℕ} (hQ : 0 < Q) (s : Finset ι) (f : ι → ℕ)
    (hnc : ∀ t : ℕ, ∑ i ∈ s, digit Q (f i) t < Q) :
    ∀ t : ℕ, digit Q (∑ i ∈ s, f i) t = ∑ i ∈ s, digit Q (f i) t := by
  classical
  induction s using Finset.induction with
  | empty => intro t; simp [digit]
  | @insert a s ha ih =>
    have hsub : ∀ t : ℕ, ∑ i ∈ s, digit Q (f i) t < Q := fun t => by
      have h := hnc t
      rw [Finset.sum_insert ha] at h
      omega
    have hih := ih hsub
    intro t
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← hih t]
    exact digit_add_eq hQ (fun u => by rw [hih u]; simpa [Finset.sum_insert ha] using hnc u) t

theorem digit_mul_Q {Q : ℕ} (hQ : 0 < Q) (x t : ℕ) :
    digit Q (Q * x) t = match t with | 0 => 0 | t' + 1 => digit Q x t' := by
  cases t with
  | zero => simp [digit]
  | succ t' =>
    rw [digit_succ, Nat.mul_div_right x hQ]

theorem digit_pow_mul_lt {Q c : ℕ} (hQ : 0 < Q) (hc : c < Q) (k t : ℕ) :
    digit Q (Q ^ k * c) t = if t = k then c else 0 := by
  by_cases htk : t = k
  · subst htk
    simp only [digit, ↓reduceIte]
    rw [Nat.mul_div_right c (Nat.pow_pos hQ), Nat.mod_eq_of_lt hc]
  · simp only [digit, htk, ↓reduceIte]
    rcases lt_or_gt_of_ne htk with hlt | hgt
    · have hk : k = t + (k - t - 1 + 1) := by omega
      rw [hk, pow_add, mul_assoc, Nat.mul_div_right _ (Nat.pow_pos hQ), pow_succ', mul_assoc,
        Nat.mul_mod_right]
    · have hle : Q ^ (k + 1) ≤ Q ^ t := Nat.pow_le_pow_right hQ (by omega)
      have hlt' : Q ^ k * c < Q ^ t := by
        calc Q ^ k * c < Q ^ k * Q := Nat.mul_lt_mul_of_pos_left hc (Nat.pow_pos hQ)
          _ = Q ^ (k + 1) := by rw [pow_succ]
          _ ≤ Q ^ t := hle
      rw [Nat.div_eq_of_lt hlt', Nat.zero_mod]

theorem digit_geomSum {Q : ℕ} (hQ : 1 < Q) (T t : ℕ) :
    digit Q (geomSum Q T) t = if t ≤ T then 1 else 0 := by
  have hQpos : 0 < Q := by omega
  have hpow : ∀ k : ℕ, digit Q (Q ^ k) t = if t = k then 1 else 0 := fun k => by
    simpa only [mul_one] using digit_pow_mul_lt hQpos hQ k t
  have hnc : ∀ u : ℕ, ∑ k ∈ Finset.range (T + 1), digit Q (Q ^ k) u < Q := by
    intro u
    have hsum : ∑ k ∈ Finset.range (T + 1), digit Q (Q ^ k) u = if u ≤ T then 1 else 0 := by
      have heq : ∀ k : ℕ, digit Q (Q ^ k) u = if u = k then 1 else 0 := fun k => by
        simpa only [mul_one] using digit_pow_mul_lt hQpos hQ k u
      simp_rw [heq]
      by_cases hu : u ≤ T
      · simp only [hu, ↓reduceIte]
        rw [Finset.sum_ite_eq (Finset.range (T + 1)) u]
        simp [Finset.mem_range, Nat.lt_succ_of_le hu]
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hku : u ≠ k := by have := Finset.mem_range.mp hk; omega
        simp [hku]
    rw [hsum]; split_ifs <;> omega
  dsimp only [geomSum]
  rw [digit_sum_eq hQpos _ _ hnc t]
  simp_rw [hpow]
  by_cases ht : t ≤ T
  · simp only [ht, ↓reduceIte]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, Nat.lt_succ_of_le ht]
  · simp only [ht, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkt : t ≠ k := by have := Finset.mem_range.mp hk; omega
    simp [hkt]

theorem geomSum_mul_add_one {Q : ℕ} (hQ : 1 ≤ Q) (T : ℕ) :
    geomSum Q T * (Q - 1) + 1 = Q ^ (T + 1) := by
  induction T with
  | zero =>
    simp [geomSum]; omega
  | succ T ih =>
    dsimp only [geomSum] at ih ⊢
    rw [Finset.sum_range_succ, add_mul, add_assoc, add_comm (Q ^ (T + 1) * (Q - 1)) 1, ← add_assoc,
      ih]
    have h1 : Q ^ (T + 1) + Q ^ (T + 1) * (Q - 1) = Q ^ (T + 1) * (1 + (Q - 1)) := by ring
    rw [h1, show 1 + (Q - 1) = Q by omega, ← pow_succ]

theorem geomSum_unique {Q T M : ℕ} (hQ : 2 ≤ Q)
    (hM : M * (Q - 1) + 1 = Q ^ (T + 1)) : M = geomSum Q T := by
  have h1 := geomSum_mul_add_one (by omega : 1 ≤ Q) T
  have h2 : M * (Q - 1) = geomSum Q T * (Q - 1) := by omega
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < Q - 1) h2

theorem bitMask_one_iff (d : ℕ) : BitMask d 1 ↔ d ≤ 1 := by
  constructor
  · intro h
    by_contra hgt
    have hdiv : 0 < d / 2 := by omega
    obtain ⟨k, hk⟩ : ∃ k, (d / 2).testBit k = true := by
      have hne : d / 2 ≠ 0 := by omega
      by_contra hall
      push Not at hall
      have : d / 2 = 0 := Nat.eq_of_testBit_eq fun k => by
        simp [Bool.eq_false_iff.mpr (hall k)]
      exact hne this
    have hd : d.testBit (k + 1) = true := by rwa [Nat.testBit_succ]
    have h1 := h (k + 1) hd
    simp [Nat.testBit_succ] at h1
  · intro hle k hk
    have hd : d = 0 ∨ d = 1 := by omega
    rcases hd with rfl | rfl
    · simp at hk
    · exact hk

theorem bitMask_zero_iff (d : ℕ) : BitMask d 0 ↔ d = 0 := by
  constructor
  · intro h
    exact Nat.eq_of_testBit_eq fun k => by
      cases hk : d.testBit k
      · simp
      · exfalso; have := h k hk; simp at this
  · rintro rfl k hk; simp at hk

theorem bitMask_two_pow_sub_one_iff (q' d : ℕ) :
    BitMask d (2 ^ q' - 1) ↔ d < 2 ^ q' := by
  constructor
  · intro h
    by_contra hge
    have hdiv : 0 < d / 2 ^ q' := Nat.div_pos (by omega) (Nat.two_pow_pos q')
    obtain ⟨k, hk⟩ : ∃ k, (d / 2 ^ q').testBit k = true := by
      by_contra hall
      push Not at hall
      have : d / 2 ^ q' = 0 := Nat.eq_of_testBit_eq fun k => by
        simp [Bool.eq_false_iff.mpr (hall k)]
      omega
    have hd : d.testBit (q' + k) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
      simpa [Nat.testBit_eq_decide_div_mod_eq] using hk
    have h1 := h (q' + k) hd
    rw [Nat.testBit_two_pow_sub_one] at h1
    simp at h1
  · intro hlt k hk
    rw [Nat.testBit_two_pow_sub_one]
    by_contra hge
    have hle : 2 ^ q' ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by simpa using hge)
    have hfalse := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hle)
    rw [hk] at hfalse
    exact Bool.noConfusion hfalse

theorem bitMask_geomSum_iff {q' T x : ℕ} :
    BitMask x (geomSum (2 ^ (q' + 1)) T) ↔
      ∀ t : ℕ, digit (2 ^ (q' + 1)) x t ≤ if t ≤ T then 1 else 0 := by
  have hQ : 1 < 2 ^ (q' + 1) := by
    have := Nat.two_pow_pos q'; rw [pow_succ]; omega
  rw [bitMask_iff_forall_digit (Nat.succ_pos q')]
  refine forall_congr' fun t => ?_
  rw [digit_geomSum hQ T t]
  split_ifs
  · exact bitMask_one_iff _
  · simp [bitMask_zero_iff]

theorem bitMask_halfMask_mul_iff {q' T P x : ℕ}
    (hP : BitMask P (geomSum (2 ^ (q' + 1)) T)) :
    BitMask x ((2 ^ q' - 1) * P) ↔
      ∀ t : ℕ, digit (2 ^ (q' + 1)) x t ≤ (2 ^ q' - 1) * digit (2 ^ (q' + 1)) P t := by
  have hQpos : 0 < 2 ^ (q' + 1) := Nat.two_pow_pos (q' + 1)
  have h2q : 2 ^ q' < 2 ^ (q' + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos q'; omega
  have hPdig := bitMask_geomSum_iff.mp hP
  have hnc : ∀ t : ℕ, (2 ^ q' - 1) * digit (2 ^ (q' + 1)) P t < 2 ^ (q' + 1) := by
    intro t
    have h1 := hPdig t
    have hle : digit (2 ^ (q' + 1)) P t ≤ 1 := by split_ifs at h1 <;> omega
    have hmul : (2 ^ q' - 1) * digit (2 ^ (q' + 1)) P t ≤ 2 ^ q' - 1 := by
      simpa using Nat.mul_le_mul_left (2 ^ q' - 1) hle
    omega
  rw [bitMask_iff_forall_digit (Nat.succ_pos q')]
  refine forall_congr' fun t => ?_
  rw [digit_const_mul_eq hQpos hnc t]
  have h1 := hPdig t
  have h01 : digit (2 ^ (q' + 1)) P t = 0 ∨ digit (2 ^ (q' + 1)) P t = 1 := by
    split_ifs at h1 <;> omega
  rcases h01 with h0 | h1
  · simp [h0, bitMask_zero_iff]
  · simp only [h1, mul_one, bitMask_two_pow_sub_one_iff, Nat.succ_eq_add_one]
    have := Nat.two_pow_pos q'
    omega

/-- Finite conjunction closure for `Dioph`. -/
theorem dioph_finset_all {α : Type} {ι : Type*} (s : Finset ι) {P : ι → Set (α → ℕ)}
    (h : ∀ i ∈ s, Dioph (P i)) :
    Dioph {v : α → ℕ | ∀ i ∈ s, v ∈ P i} := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact Dioph.ext (Dioph.eq_dioph (Dioph.const_dioph (α := α) 0)
      (Dioph.const_dioph (α := α) 0)) fun _ => by simp
  | @insert a t ha ih =>
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    exact Dioph.ext (Dioph.inter h1 h2) fun v => by simp

/-- Finite summation closure for `Dioph.DiophFn`. -/
theorem diophFn_finset_sum {α : Type} {ι : Type*} (s : Finset ι) (f : ι → (α → ℕ) → ℕ)
    (h : ∀ i ∈ s, Dioph.DiophFn (f i)) :
    Dioph.DiophFn (fun v : α → ℕ => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have heq : (fun v : α → ℕ => ∑ i ∈ (∅ : Finset ι), f i v) = Function.const (α → ℕ) 0 :=
      funext fun _ => by simp
    rw [heq]
    exact Dioph.const_dioph 0
  | @insert a t ha ih =>
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    have heq : (fun v : α → ℕ => ∑ i ∈ insert a t, f i v) = fun v => f a v + ∑ i ∈ t, f i v :=
      funext fun _ => Finset.sum_insert ha
    rw [heq]
    exact Dioph.add_dioph h1 h2

end Papers.arxiv_2210_15642
