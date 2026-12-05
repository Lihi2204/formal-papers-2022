module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Bisection of
   Trapezoids in Elamite Mathematics", arXiv:2211.11139 (v1), https://arxiv.org/abs/2211.11139.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_2211_11139.TransversalStrips

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Complete Classification of Integer Party-Wall Strip Bisections

This module formalizes the exhaustive integer search and classification for the party-wall
quadratic equation `intPartyWallQuad r n k₀ = 0` from Section 4 of Heydari and Muroi
(arXiv:2211.11139 v1):

- **Table 1 range (`2 ≤ r ≤ 20`, `3 ≤ n ≤ 1000`, `1 < k₀ < n`)**: complete classification showing
  that among the `18962` pairs `(r, n)` in this range, exactly `14` triples `(r, n, k₀)` solve the
  party-wall quadratic (`table1Solutions`, `table1_case_count`, `table1_complete_classification`).
- **Extended range (`2 ≤ r ≤ 211`, `3 ≤ n ≤ 1000`, `1 < k₀ < n`) and refutation of the stated count
  32**: complete classification showing that among the `209580` pairs `(r, n)` in this range,
  exactly `37` triples `(r, n, k₀)` solve the party-wall quadratic (`table211Solutions`,
  `table211_case_count`, `table211_complete_classification`, `table211_card_eq_37`,
  `table211_card_ne_32`), refuting the paper's claim of `32` solutions.
- **Concrete trapezoid witnesses**: explicit non-degenerate trapezoids realizing the solutions
  `(17, 8, 3)` (`samplePartyWallTrapezoid`) and `(46, 15, 5)` (`samplePartyWallTrapezoid46`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_11139

open Finset

/-- The 14 integer triples `(r, n, k₀)` with `2 ≤ r ≤ 20`, `3 ≤ n ≤ 1000`, and `1 < k₀ < n` for
which the party-wall strip `Λ_{k₀}` bisects the trapezoid area. -/
@[expose] def table1Solutions : List (ℕ × ℕ × ℕ) :=
  [(2, 37, 16), (3, 17, 7), (3, 305, 117), (4, 65, 24), (5, 10, 4), (6, 25, 9),
   (8, 35, 12), (9, 20, 7), (12, 11, 4), (13, 246, 78), (15, 511, 160), (17, 8, 3),
   (17, 505, 157), (18, 89, 28)]

/-- Every triple `(r, n, k₀)` listed in `table1Solutions` lies in the range `2 ≤ r ≤ 20`,
`3 ≤ n ≤ 1000`, `1 < k₀ < n` and satisfies `intPartyWallQuad r n k₀ = 0`. -/
theorem mem_table1Solutions_valid :
    ∀ t ∈ table1Solutions,
      2 ≤ t.1 ∧ t.1 ≤ 20 ∧ 3 ≤ t.2.1 ∧ t.2.1 ≤ 1000 ∧
        1 < t.2.2 ∧ t.2.2 < t.2.1 ∧ intPartyWallQuad t.1 t.2.1 t.2.2 = 0 := by
  decide

/-- `table1Solutions` contains 14 entries. -/
theorem table1Solutions_length : table1Solutions.length = 14 := by
  decide

/-- All entries of `table1Solutions` are pairwise distinct. -/
theorem table1Solutions_nodup : table1Solutions.Nodup := by
  decide

/-- The search grid `2 ≤ r ≤ 20`, `3 ≤ n ≤ 1000` contains `18962` pairs `(r, n)`. -/
theorem table1_case_count : ((Finset.Icc 2 20) ×ˢ (Finset.Icc 3 1000)).card = 18962 := by
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]

/-- The 37 integer triples `(r, n, k₀)` with `2 ≤ r ≤ 211`, `3 ≤ n ≤ 1000`, and `1 < k₀ < n` for
which the party-wall strip `Λ_{k₀}` bisects the trapezoid area. -/
@[expose] def table211Solutions : List (ℕ × ℕ × ℕ) :=
  [(2, 37, 16), (3, 17, 7), (3, 305, 117), (4, 65, 24), (5, 10, 4), (6, 25, 9),
   (8, 35, 12), (9, 20, 7), (12, 11, 4), (13, 246, 78), (15, 511, 160), (17, 8, 3),
   (17, 505, 157), (18, 89, 28), (21, 194, 60), (28, 183, 56), (37, 261, 79),
   (39, 551, 166), (43, 609, 183), (45, 319, 96), (46, 15, 5), (57, 52, 16),
   (70, 69, 21), (76, 123, 37), (78, 595, 177), (81, 1000, 297), (93, 782, 232),
   (98, 485, 144), (99, 49, 15), (105, 509, 151), (127, 791, 234), (133, 22, 7),
   (148, 273, 81), (157, 39, 12), (172, 555, 164), (173, 314, 93), (211, 175, 52)]

/-- Every triple `(r, n, k₀)` listed in `table211Solutions` lies in the range `2 ≤ r ≤ 211`,
`3 ≤ n ≤ 1000`, `1 < k₀ < n` and satisfies `intPartyWallQuad r n k₀ = 0`. -/
theorem mem_table211Solutions_valid :
    ∀ t ∈ table211Solutions,
      2 ≤ t.1 ∧ t.1 ≤ 211 ∧ 3 ≤ t.2.1 ∧ t.2.1 ≤ 1000 ∧
        1 < t.2.2 ∧ t.2.2 < t.2.1 ∧ intPartyWallQuad t.1 t.2.1 t.2.2 = 0 := by
  decide

/-- `table211Solutions` contains 37 entries. -/
theorem table211Solutions_length : table211Solutions.length = 37 := by
  decide

/-- All entries of `table211Solutions` are pairwise distinct. -/
theorem table211Solutions_nodup : table211Solutions.Nodup := by
  decide

/-- The extended search grid `2 ≤ r ≤ 211`, `3 ≤ n ≤ 1000` contains `209580` pairs `(r, n)`. -/
theorem table211_case_count : ((Finset.Icc 2 211) ×ˢ (Finset.Icc 3 1000)).card = 209580 := by
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]

private def natSqrtAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    match Nat.ble hi (Nat.add lo 1) with
    | true => lo
    | false =>
      let mid := Nat.div (Nat.add lo hi) 2
      match Nat.ble (Nat.mul mid mid) m with
      | true => natSqrtAux m fuel mid hi
      | false => natSqrtAux m fuel lo mid

private def natSqrt38 (m : ℕ) : ℕ :=
  natSqrtAux m 19 0 524288

private theorem sqrt_eq_of_sq_bounds {m lo : ℕ} (hlo : lo * lo ≤ m)
    (hhi : m < (lo + 1) * (lo + 1)) :
    Nat.sqrt m = lo := by
  have h1 : lo ≤ Nat.sqrt m := by
    rw [← Nat.sqrt_eq lo]
    exact Nat.sqrt_le_sqrt hlo
  have h2 : Nat.sqrt m < lo + 1 := by
    by_contra hge
    have hle : lo + 1 ≤ Nat.sqrt m := by omega
    have hsq : (lo + 1) * (lo + 1) ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_self_le_mul_self hle
    have hsqrt_le : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
    omega
  omega

private theorem natSqrtAux_spec (m : ℕ) :
    ∀ fuel lo hi : ℕ, lo < hi → lo * lo ≤ m → m < hi * hi → hi - lo ≤ 2 ^ fuel →
      natSqrtAux m fuel lo hi = Nat.sqrt m
  | 0, lo, hi, _, hlo, hhi, hbound => by
    simp only [natSqrtAux]
    have heq : hi = lo + 1 := by simp at hbound; omega
    subst heq
    exact (sqrt_eq_of_sq_bounds hlo hhi).symm
  | fuel + 1, lo, hi, _, hlo, hhi, hbound => by
    simp only [natSqrtAux]
    cases hle : Nat.ble hi (Nat.add lo 1)
    · have hgt : ¬ hi ≤ lo + 1 := fun h =>
        Bool.false_ne_true (hle.symm.trans (Nat.ble_eq.mpr h))
      have hmid_gt : lo < (lo + hi) / 2 := by omega
      have hmid_lt : (lo + hi) / 2 < hi := by omega
      have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by
        rw [Nat.pow_succ]
        omega
      dsimp only
      cases hsq : Nat.ble (Nat.mul (Nat.div (Nat.add lo hi) 2) (Nat.div (Nat.add lo hi) 2)) m
      · have hnot : ¬ ((lo + hi) / 2) * ((lo + hi) / 2) ≤ m := fun h =>
          Bool.false_ne_true (hsq.symm.trans (Nat.ble_eq.mpr h))
        exact natSqrtAux_spec m fuel lo ((lo + hi) / 2) hmid_gt hlo (by omega) (by omega)
      · have hmid_sq : ((lo + hi) / 2) * ((lo + hi) / 2) ≤ m := Nat.ble_eq.mp hsq
        exact natSqrtAux_spec m fuel ((lo + hi) / 2) hi hmid_lt hmid_sq hhi (by omega)
    · have hle' : hi ≤ lo + 1 := Nat.ble_eq.mp hle
      have heq : hi = lo + 1 := by omega
      subst heq
      exact (sqrt_eq_of_sq_bounds hlo hhi).symm

private theorem natSqrt38_eq_sqrt {m : ℕ} (hm : m < 2 ^ 38) : natSqrt38 m = Nat.sqrt m := by
  apply natSqrtAux_spec m 19 0 524288 (by decide) (Nat.zero_le m)
  · exact lt_of_lt_of_le hm (by decide)
  · decide

private def deltaCoreNat (r n : ℕ) : ℕ :=
  (2 * n ^ 2 - 1) * (r ^ 2 + 1) + 2 * r

private def isSqMod16 : ℕ → Bool
  | 0 | 1 | 4 | 9 => true
  | _ => false

private def isSqMod9 : ℕ → Bool
  | 0 | 1 | 4 | 7 => true
  | _ => false

private def isSqMod5 : ℕ → Bool
  | 0 | 1 | 4 => true
  | _ => false

private def isSqMod7 : ℕ → Bool
  | 0 | 1 | 2 | 4 => true
  | _ => false

private def isSqMod11 : ℕ → Bool
  | 0 | 1 | 3 | 4 | 5 | 9 => true
  | _ => false

private def isSqMod13 : ℕ → Bool
  | 0 | 1 | 3 | 4 | 9 | 10 | 12 => true
  | _ => false

private def isPossibleSquare (m : ℕ) : Bool :=
  match Nat.ble (Nat.mod m 4) 1 with
  | false => false
  | true =>
    match Nat.ble (Nat.mod m 3) 1 with
    | false => false
    | true =>
      match isSqMod16 (Nat.mod m 16) with
      | false => false
      | true =>
        match isSqMod9 (Nat.mod m 9) with
        | false => false
        | true =>
          match isSqMod5 (Nat.mod m 5) with
          | false => false
          | true =>
            match isSqMod7 (Nat.mod m 7) with
            | false => false
            | true =>
              match isSqMod11 (Nat.mod m 11) with
              | false => false
              | true => isSqMod13 (Nat.mod m 13)

private theorem mod4_sq (s : ℕ) : Nat.ble (Nat.mod (s * s) 4) 1 = true := by
  change Nat.ble ((s * s) % 4) 1 = true
  rw [Nat.mul_mod]
  have hlt : s % 4 < 4 := Nat.mod_lt s (by decide)
  generalize s % 4 = x at hlt ⊢
  interval_cases x <;> decide

private theorem mod3_sq (s : ℕ) : Nat.ble (Nat.mod (s * s) 3) 1 = true := by
  change Nat.ble ((s * s) % 3) 1 = true
  rw [Nat.mul_mod]
  have hlt : s % 3 < 3 := Nat.mod_lt s (by decide)
  generalize s % 3 = x at hlt ⊢
  interval_cases x <;> decide

private theorem mod16_sq (s : ℕ) : isSqMod16 (Nat.mod (s * s) 16) = true := by
  change isSqMod16 ((s * s) % 16) = true
  rw [Nat.mul_mod]
  have hlt : s % 16 < 16 := Nat.mod_lt s (by decide)
  generalize s % 16 = x at hlt ⊢
  interval_cases x <;> decide

private theorem mod9_sq (s : ℕ) : isSqMod9 (Nat.mod (s * s) 9) = true := by
  change isSqMod9 ((s * s) % 9) = true
  rw [Nat.mul_mod]
  have hlt : s % 9 < 9 := Nat.mod_lt s (by decide)
  generalize s % 9 = x at hlt ⊢
  interval_cases x <;> decide

private theorem mod5_sq (s : ℕ) : isSqMod5 (Nat.mod (s * s) 5) = true := by
  change isSqMod5 ((s * s) % 5) = true
  rw [Nat.mul_mod]
  have hlt : s % 5 < 5 := Nat.mod_lt s (by decide)
  generalize s % 5 = x at hlt ⊢
  interval_cases x <;> decide

private theorem mod7_sq (s : ℕ) : isSqMod7 (Nat.mod (s * s) 7) = true := by
  change isSqMod7 ((s * s) % 7) = true
  rw [Nat.mul_mod]
  have hlt : s % 7 < 7 := Nat.mod_lt s (by decide)
  generalize s % 7 = x at hlt ⊢
  interval_cases x <;> decide

private theorem mod11_sq (s : ℕ) : isSqMod11 (Nat.mod (s * s) 11) = true := by
  change isSqMod11 ((s * s) % 11) = true
  rw [Nat.mul_mod]
  have hlt : s % 11 < 11 := Nat.mod_lt s (by decide)
  generalize s % 11 = x at hlt ⊢
  interval_cases x <;> decide

private theorem mod13_sq (s : ℕ) : isSqMod13 (Nat.mod (s * s) 13) = true := by
  change isSqMod13 ((s * s) % 13) = true
  rw [Nat.mul_mod]
  have hlt : s % 13 < 13 := Nat.mod_lt s (by decide)
  generalize s % 13 = x at hlt ⊢
  interval_cases x <;> decide

private theorem isPossibleSquare_of_sq (s : ℕ) : isPossibleSquare (s * s) = true := by
  dsimp only [isPossibleSquare]
  rw [mod4_sq s, mod3_sq s, mod16_sq s, mod9_sq s, mod5_sq s, mod7_sq s, mod11_sq s, mod13_sq s]

private def pair211Ok (r r2p1 twoR twoRm1 n : ℕ) : Bool :=
  let d := Nat.add (Nat.mul (Nat.sub (Nat.mul 2 (Nat.mul n n)) 1) r2p1) twoR
  match isPossibleSquare d with
  | false => true
  | true =>
    let s := natSqrt38 d
    match Nat.beq (Nat.mul s s) d with
    | false => true
    | true =>
      let num := Nat.sub (Nat.sub (Nat.mul (Nat.add (Nat.mul 2 n) 1) r) 1) s
      match Nat.beq (Nat.mod num twoRm1) 0 with
      | false => true
      | true =>
        let k₀ := Nat.div num twoRm1
        match Nat.blt 1 k₀ with
        | false => true
        | true =>
          match Nat.blt k₀ n with
          | false => true
          | true => table211Solutions.contains (r, n, k₀)

private def allInRangePow (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | k + 1, lo =>
    match allInRangePow f k lo with
    | false => false
    | true => allInRangePow f k (Nat.add lo (Nat.pow 2 k))

private theorem allInRangePow_spec (f : ℕ → Bool) :
    ∀ k lo x : ℕ, allInRangePow f k lo = true → lo ≤ x → x < lo + 2 ^ k → f x = true
  | 0, lo, x, hall, hlo, hlt => by
    have hx : x = lo := by omega
    subst hx
    exact hall
  | k + 1, lo, x, hall, hlo, hlt => by
    simp only [allInRangePow] at hall
    cases h1 : allInRangePow f k lo
    · rw [h1] at hall
      cases hall
    · rw [h1] at hall
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ]
        omega
      by_cases hx : x < lo + 2 ^ k
      · exact allInRangePow_spec f k lo x h1 hlo hx
      · exact allInRangePow_spec f k (lo + 2 ^ k) x hall (by omega) (by omega)

private def blockSearch211Pow (rLo k : ℕ) : Bool :=
  allInRangePow (fun r =>
    let r2p1 := Nat.add (Nat.mul r r) 1
    let twoR := Nat.mul 2 r
    let twoRm1 := Nat.mul 2 (Nat.sub r 1)
    allInRangePow (fun n =>
      match Nat.ble n 1000 with
      | false => true
      | true => pair211Ok r r2p1 twoR twoRm1 n) 10 3) k rLo

private theorem mem_table211_of_pair211Ok {r n k₀ : ℕ} (hr2 : 2 ≤ r) (hr211 : r ≤ 211)
    (hn3 : 3 ≤ n) (hn1000 : n ≤ 1000) (hk01 : 1 < k₀) (hk0n : k₀ < n)
    (hquad : intPartyWallQuad (r : ℤ) (n : ℤ) (k₀ : ℤ) = 0)
    (hp : pair211Ok r (Nat.add (Nat.mul r r) 1) (Nat.mul 2 r) (Nat.mul 2 (Nat.sub r 1)) n = true) :
    (r, n, k₀) ∈ table211Solutions := by
  have hr1 : 1 ≤ r := by omega
  have h2r_pos : 0 < 2 * (r - 1) := by omega
  have h2n2 : 1 ≤ 2 * n ^ 2 := by nlinarith
  have hd_eq :
      Nat.add (Nat.mul (Nat.sub (Nat.mul 2 (Nat.mul n n)) 1) (Nat.add (Nat.mul r r) 1))
        (Nat.mul 2 r) = deltaCoreNat r n := by
    change (2 * (n * n) - 1) * (r * r + 1) + 2 * r = deltaCoreNat r n
    have h2n : n * n = n ^ 2 := (sq n).symm
    have hr2' : r * r = r ^ 2 := (sq r).symm
    simp only [deltaCoreNat, h2n, hr2']
  have hcore_lt : deltaCoreNat r n < 2 ^ 38 := by
    simp only [deltaCoreNat]
    have hn2 : n ^ 2 ≤ 1000 ^ 2 := Nat.pow_le_pow_left hn1000 2
    have hr2' : r ^ 2 ≤ 211 ^ 2 := Nat.pow_le_pow_left hr211 2
    have hsub : 2 * n ^ 2 - 1 ≤ 2 * 1000 ^ 2 := by omega
    calc
      (2 * n ^ 2 - 1) * (r ^ 2 + 1) + 2 * r
          ≤ (2 * 1000 ^ 2) * (211 ^ 2 + 1) + 2 * 211 := by gcongr
      _ < 2 ^ 38 := by norm_num
  have hcore_cast :
      (deltaCoreNat r n : ℤ) =
        (2 * (n : ℤ) ^ 2 - 1) * ((r : ℤ) ^ 2 + 1) + 2 * (r : ℤ) := by
    simp only [deltaCoreNat]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2n2]
    push_cast
    ring
  have hsq_int :
      (((2 * (n : ℤ) + 1) * (r : ℤ) - 1) - 2 * ((r : ℤ) - 1) * (k₀ : ℤ)) ^ 2 =
        (deltaCoreNat r n : ℤ) := by
    rw [hcore_cast]
    have hsq := intPartyWallQuad_complete_square (r : ℤ) (n : ℤ) (k₀ : ℤ)
    rw [hquad, mul_zero, sub_eq_zero] at hsq
    exact hsq
  have hbound : 2 * (r - 1) * k₀ ≤ (2 * n + 1) * r - 1 := by
    have hk_le : k₀ ≤ n := Nat.le_of_lt hk0n
    have hmul : 2 * (r - 1) * k₀ ≤ 2 * (r - 1) * n := Nat.mul_le_mul_left _ hk_le
    have hstep : 2 * (r - 1) * n + 1 ≤ (2 * n + 1) * r := by
      zify [hr1]
      nlinarith
    omega
  let m : ℕ := ((2 * n + 1) * r - 1) - 2 * (r - 1) * k₀
  have hm_cast :
      (m : ℤ) = ((2 * (n : ℤ) + 1) * (r : ℤ) - 1) - 2 * ((r : ℤ) - 1) * (k₀ : ℤ) := by
    dsimp [m]
    rw [Nat.cast_sub hbound]
    have h1 : 1 ≤ (2 * n + 1) * r := by nlinarith
    rw [Nat.cast_sub h1]
    zify [hr1]
  have hm_sq : m * m = deltaCoreNat r n := by
    have hz : ((m * m : ℕ) : ℤ) = (deltaCoreNat r n : ℤ) := by
      rw [Nat.cast_mul, hm_cast, ← sq, hsq_int]
    exact Int.ofNat.inj hz
  have hposs : isPossibleSquare (deltaCoreNat r n) = true := by
    rw [← hm_sq]
    exact isPossibleSquare_of_sq m
  have hsqrt : natSqrt38 (deltaCoreNat r n) = m := by
    rw [natSqrt38_eq_sqrt hcore_lt, ← hm_sq, Nat.sqrt_eq]
  have hss : Nat.beq (Nat.mul m m) (deltaCoreNat r n) = true := by
    change (m * m == deltaCoreNat r n) = true
    rw [beq_iff_eq]
    exact hm_sq
  have hnum :
      Nat.sub (Nat.sub (Nat.mul (Nat.add (Nat.mul 2 n) 1) r) 1) m =
        2 * (r - 1) * k₀ := by
    change (2 * n + 1) * r - 1 - m = 2 * (r - 1) * k₀
    dsimp [m]
    omega
  have hmod : Nat.beq (Nat.mod (2 * (r - 1) * k₀) (Nat.mul 2 (Nat.sub r 1))) 0 = true := by
    change ((2 * (r - 1) * k₀) % (2 * (r - 1)) == 0) = true
    rw [beq_iff_eq]
    exact Nat.mul_mod_right (2 * (r - 1)) k₀
  have hdiv : Nat.div (2 * (r - 1) * k₀) (Nat.mul 2 (Nat.sub r 1)) = k₀ :=
    Nat.mul_div_cancel_left k₀ h2r_pos
  have hlt1 : Nat.blt 1 k₀ = true := Nat.blt_eq.mpr hk01
  have hltn : Nat.blt k₀ n = true := Nat.blt_eq.mpr hk0n
  dsimp only [pair211Ok] at hp
  rw [hd_eq, hposs] at hp
  dsimp only at hp
  rw [hsqrt, hss] at hp
  dsimp only at hp
  rw [hnum, hmod] at hp
  dsimp only at hp
  rw [hdiv, hlt1, hltn] at hp
  dsimp only at hp
  exact List.contains_iff_mem.mp hp

private theorem range211_block_ok (rLo k : ℕ) (h : blockSearch211Pow rLo k = true)
    {r n k₀ : ℕ} (hr2 : 2 ≤ r) (hr211 : r ≤ 211) (hlo : rLo ≤ r) (hhi : r < rLo + 2 ^ k)
    (hn3 : 3 ≤ n) (hn1000 : n ≤ 1000) (hk01 : 1 < k₀) (hk0n : k₀ < n)
    (hquad : intPartyWallQuad (r : ℤ) (n : ℤ) (k₀ : ℤ) = 0) :
    (r, n, k₀) ∈ table211Solutions := by
  have hr_ok := allInRangePow_spec _ k rLo r h hlo hhi
  have hp_raw := allInRangePow_spec _ 10 3 n hr_ok hn3 (by omega)
  have hble : Nat.ble n 1000 = true := Nat.ble_eq.mpr hn1000
  rw [hble] at hp_raw
  exact mem_table211_of_pair211Ok hr2 hr211 hn3 hn1000 hk01 hk0n hquad hp_raw

private theorem block211_2 : blockSearch211Pow 2 4 = true := by decide
private theorem block211_18 : blockSearch211Pow 18 4 = true := by decide
private theorem block211_34 : blockSearch211Pow 34 4 = true := by decide
private theorem block211_50 : blockSearch211Pow 50 4 = true := by decide
private theorem block211_66 : blockSearch211Pow 66 4 = true := by decide
private theorem block211_82 : blockSearch211Pow 82 4 = true := by decide
private theorem block211_98 : blockSearch211Pow 98 4 = true := by decide
private theorem block211_114 : blockSearch211Pow 114 4 = true := by decide
private theorem block211_130 : blockSearch211Pow 130 4 = true := by decide
private theorem block211_146 : blockSearch211Pow 146 4 = true := by decide
private theorem block211_162 : blockSearch211Pow 162 4 = true := by decide
private theorem block211_178 : blockSearch211Pow 178 4 = true := by decide
private theorem block211_194 : blockSearch211Pow 194 4 = true := by decide
private theorem block211_210 : blockSearch211Pow 210 1 = true := by decide

/-- Complete classification of integer solutions `(r, n, k₀)` with `2 ≤ r ≤ 211`, `3 ≤ n ≤ 1000`,
and `1 < k₀ < n`: `intPartyWallQuad r n k₀ = 0` holds if and only if `(r, n, k₀)` is one of the 37
entries of `table211Solutions`. -/
theorem table211_complete_classification (r n k₀ : ℕ) :
    (2 ≤ r ∧ r ≤ 211 ∧ 3 ≤ n ∧ n ≤ 1000 ∧ 1 < k₀ ∧ k₀ < n ∧
        intPartyWallQuad (r : ℤ) (n : ℤ) (k₀ : ℤ) = 0) ↔
      (r, n, k₀) ∈ table211Solutions := by
  constructor
  · rintro ⟨hr2, hr211, hn3, hn1000, hk01, hk0n, hquad⟩
    by_cases h1 : r < 18
    · exact range211_block_ok 2 4 block211_2 hr2 hr211 hr2 h1 hn3 hn1000 hk01 hk0n hquad
    · by_cases h2 : r < 34
      · exact range211_block_ok 18 4 block211_18 hr2 hr211 (by omega) h2
          hn3 hn1000 hk01 hk0n hquad
      · by_cases h3 : r < 50
        · exact range211_block_ok 34 4 block211_34 hr2 hr211 (by omega) h3
            hn3 hn1000 hk01 hk0n hquad
        · by_cases h4 : r < 66
          · exact range211_block_ok 50 4 block211_50 hr2 hr211 (by omega) h4
              hn3 hn1000 hk01 hk0n hquad
          · by_cases h5 : r < 82
            · exact range211_block_ok 66 4 block211_66 hr2 hr211 (by omega) h5
                hn3 hn1000 hk01 hk0n hquad
            · by_cases h6 : r < 98
              · exact range211_block_ok 82 4 block211_82 hr2 hr211 (by omega) h6
                  hn3 hn1000 hk01 hk0n hquad
              · by_cases h7 : r < 114
                · exact range211_block_ok 98 4 block211_98 hr2 hr211 (by omega) h7
                    hn3 hn1000 hk01 hk0n hquad
                · by_cases h8 : r < 130
                  · exact range211_block_ok 114 4 block211_114 hr2 hr211 (by omega) h8
                      hn3 hn1000 hk01 hk0n hquad
                  · by_cases h9 : r < 146
                    · exact range211_block_ok 130 4 block211_130 hr2 hr211 (by omega) h9
                        hn3 hn1000 hk01 hk0n hquad
                    · by_cases h10 : r < 162
                      · exact range211_block_ok 146 4 block211_146 hr2 hr211 (by omega) h10
                          hn3 hn1000 hk01 hk0n hquad
                      · by_cases h11 : r < 178
                        · exact range211_block_ok 162 4 block211_162 hr2 hr211 (by omega) h11
                            hn3 hn1000 hk01 hk0n hquad
                        · by_cases h12 : r < 194
                          · exact range211_block_ok 178 4 block211_178 hr2 hr211 (by omega) h12
                              hn3 hn1000 hk01 hk0n hquad
                          · by_cases h13 : r < 210
                            · exact range211_block_ok 194 4 block211_194 hr2 hr211 (by omega) h13
                                hn3 hn1000 hk01 hk0n hquad
                            · exact range211_block_ok 210 1 block211_210 hr2 hr211 (by omega)
                                (by omega) hn3 hn1000 hk01 hk0n hquad
  · intro hmem
    exact mem_table211Solutions_valid (r, n, k₀) hmem

private theorem table211_le20_mem_table1 :
    ∀ t ∈ table211Solutions, t.1 ≤ 20 → t ∈ table1Solutions := by
  decide

/-- Complete classification of integer solutions `(r, n, k₀)` with `2 ≤ r ≤ 20`, `3 ≤ n ≤ 1000`,
and `1 < k₀ < n`: `intPartyWallQuad r n k₀ = 0` holds if and only if `(r, n, k₀)` is one of the 14
entries of `table1Solutions`. -/
theorem table1_complete_classification (r n k₀ : ℕ) :
    (2 ≤ r ∧ r ≤ 20 ∧ 3 ≤ n ∧ n ≤ 1000 ∧ 1 < k₀ ∧ k₀ < n ∧
        intPartyWallQuad (r : ℤ) (n : ℤ) (k₀ : ℤ) = 0) ↔
      (r, n, k₀) ∈ table1Solutions := by
  constructor
  · rintro ⟨hr2, hr20, hn3, hn1000, hk01, hk0n, hquad⟩
    have hmem211 : (r, n, k₀) ∈ table211Solutions :=
      (table211_complete_classification r n k₀).mp
        ⟨hr2, by omega, hn3, hn1000, hk01, hk0n, hquad⟩
    exact table211_le20_mem_table1 (r, n, k₀) hmem211 hr20
  · intro hmem
    exact mem_table1Solutions_valid (r, n, k₀) hmem

/-- Finite set of all integer party-wall solutions `(r, n, k₀)` in the extended range
`2 ≤ r ≤ 211`, `3 ≤ n ≤ 1000`, `1 < k₀ < n`. -/
@[expose] def table211SolutionFinset : Finset (ℕ × ℕ × ℕ) :=
  table211Solutions.toFinset

/-- Membership characterization of `table211SolutionFinset` as the exact solution set of
`intPartyWallQuad r n k₀ = 0` on `2 ≤ r ≤ 211`, `3 ≤ n ≤ 1000`, `1 < k₀ < n`. -/
theorem mem_table211SolutionFinset_iff (t : ℕ × ℕ × ℕ) :
    t ∈ table211SolutionFinset ↔
      (2 ≤ t.1 ∧ t.1 ≤ 211 ∧ 3 ≤ t.2.1 ∧ t.2.1 ≤ 1000 ∧
        1 < t.2.2 ∧ t.2.2 < t.2.1 ∧ intPartyWallQuad (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ) = 0) := by
  rcases t with ⟨r, n, k₀⟩
  simp only [table211SolutionFinset, List.mem_toFinset]
  exact (table211_complete_classification r n k₀).symm

/-- There are exactly 37 integer party-wall solutions in `2 ≤ r ≤ 211`, `3 ≤ n ≤ 1000`. -/
theorem table211_card_eq_37 : table211SolutionFinset.card = 37 := by
  rw [table211SolutionFinset, List.toFinset_card_of_nodup table211Solutions_nodup,
    table211Solutions_length]

/-- Refutation of the paper's claim that the range `2 ≤ r ≤ 211`, `3 ≤ n ≤ 1000` yields only 32
solutions: the exact cardinality is 37, not 32. -/
theorem table211_card_ne_32 : table211SolutionFinset.card ≠ 32 := by
  rw [table211_card_eq_37]
  decide

/-- Concrete non-degenerate trapezoid (`a = 17`, `b = 1`, `h = 8`) divided into `n = 8` strips,
where the third strip `Λ_3` acts as an exact equal-area party wall (`S_2 = S'_3 = 27`). -/
@[expose] def samplePartyWallTrapezoid : EuclideanTrapezoid where
  baseLeft := 17
  baseRight := 1
  height := 8
  yA := 0
  yB := 0
  baseLeft_pos := by norm_num
  baseRight_pos := by norm_num
  height_pos := by norm_num

/-- Verification that the third strip `Λ_3` bisects `samplePartyWallTrapezoid` into equal areas. -/
theorem samplePartyWallTrapezoid_bisection :
    samplePartyWallTrapezoid.leftStripSumArea 8 2 =
      samplePartyWallTrapezoid.rightStripSumArea 8 3 := by
  have hquad : partyWallQuadPoly samplePartyWallTrapezoid.baseLeft
      samplePartyWallTrapezoid.baseRight (8 : ℝ) (3 : ℝ) = 0 := by
    simp only [samplePartyWallTrapezoid]
    have h17 : (17 : ℝ) = 1 * ((17 : ℕ) : ℝ) := by norm_num
    have h8 : (8 : ℝ) = ((8 : ℕ) : ℝ) := by norm_num
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h17, h8, h3, partyWallQuadPoly_ratio_iff_int (by norm_num : (0 : ℝ) < 1) 17 8 3]
    decide
  exact (samplePartyWallTrapezoid.partyWallBisection_iff_quadratic
    (by decide : 2 < 8) (by decide : 1 < 3) (by decide : 3 < 8)).mpr hquad

/-- Concrete non-degenerate trapezoid (`a = 46`, `b = 1`, `h = 15`) outside the Table 1 range,
divided into `n = 15` strips, where the fifth strip `Λ_5` acts as an exact equal-area party wall
(`S_4 = S'_5 = 160`). -/
@[expose] def samplePartyWallTrapezoid46 : EuclideanTrapezoid where
  baseLeft := 46
  baseRight := 1
  height := 15
  yA := 0
  yB := 0
  baseLeft_pos := by norm_num
  baseRight_pos := by norm_num
  height_pos := by norm_num

/-- Verification that the fifth strip `Λ_5` bisects `samplePartyWallTrapezoid46` into equal
areas. -/
theorem samplePartyWallTrapezoid46_bisection :
    samplePartyWallTrapezoid46.leftStripSumArea 15 4 =
      samplePartyWallTrapezoid46.rightStripSumArea 15 5 := by
  have hquad : partyWallQuadPoly samplePartyWallTrapezoid46.baseLeft
      samplePartyWallTrapezoid46.baseRight (15 : ℝ) (5 : ℝ) = 0 := by
    simp only [samplePartyWallTrapezoid46]
    have h46 : (46 : ℝ) = 1 * ((46 : ℕ) : ℝ) := by norm_num
    have h15 : (15 : ℝ) = ((15 : ℕ) : ℝ) := by norm_num
    have h5 : (5 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
    rw [h46, h15, h5, partyWallQuadPoly_ratio_iff_int (by norm_num : (0 : ℝ) < 1) 46 15 5]
    decide
  exact (samplePartyWallTrapezoid46.partyWallBisection_iff_quadratic
    (by decide : 2 < 15) (by decide : 1 < 5) (by decide : 5 < 15)).mpr hquad

end Papers.arxiv_2211_11139
