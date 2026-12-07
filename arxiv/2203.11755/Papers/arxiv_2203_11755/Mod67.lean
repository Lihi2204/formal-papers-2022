module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérsica Freitas, Jean Lelis, Elaine Silva,
   "A Jacobi Symbol Criterion Involving k-Fibonacci and k-Lucas numbers and Integer Points on
   Elliptic Curves", arXiv:2203.11755 (v2), https://arxiv.org/abs/2203.11755v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Modulo-67 Fibonacci–Lucas Residue Tables and Jacobi Symbol Evaluations

For the Fibonacci sequence `(Nat.fib n)_{n ∈ ℕ}` and companion Lucas sequence
`(Nat.lucas n)_{n ∈ ℕ}`, both sequences are periodic modulo `67` with period `136 = 2 ^ 3 * 17`.
Because `2 ^ 8 ≡ 1 (mod 17)`, the dyadic index family `2 ^ w * t` is periodic modulo `136` with
exponent period `8` across `w ≥ 3`. Consequently, for any multiplier `t ∈ ℕ`, the residues
`Nat.fib (2 ^ w * t) % 67` and `Nat.lucas (2 ^ w * t) % 67` for `w ≥ 3` depend only on `w % 8`.

This module establishes the period-`136` modulo-`67` periodicity of `Nat.fib` and `Nat.lucas`,
proves the exponent-period-`8` reduction for `2 ^ w * t` (`w ≥ 3`), evaluates all eight modulo-`67`
residue tables (`2 ^ w`, `2 ^ w * 7`, `2 ^ w * 5 ^ 2`, and `2 ^ w * 5 ^ 2 * 7` for `Nat.fib` and
`Nat.lucas`), and deduces the modulo-`67` and `w = 3` modulo-`469` Jacobi symbol evaluations
`jacobiSym (±8 * Nat.fib k + 9 * Nat.lucas k) m = 1` used to rule out nontrivial integer points on
`y ^ 2 = 5 * x ^ 2 * (x + 3) ^ 2 + 4 * (-1) ^ n`.

## Main declarations

* `Nat.fib_add_136_mod_67`, `Nat.lucas_add_136_mod_67`, `Nat.fib_mod_67_eq_mod_136`,
  `Nat.lucas_mod_67_eq_mod_136`: period-`136` periodicity of `Nat.fib` and `Nat.lucas` modulo `67`.
* `Nat.two_pow_add_eight_mul_mod_136`, `Nat.two_pow_mul_mod_136_eq`,
  `Nat.fib_two_pow_add_eight_mul_mod_67`, `Nat.lucas_two_pow_add_eight_mul_mod_67`,
  `Nat.fib_two_pow_mul_mod_67_eq`, `Nat.lucas_two_pow_mul_mod_67_eq`: exponent-period-`8`
  invariance of `2 ^ w * t` modulo `136` and of `Nat.fib (2 ^ w * t)` and `Nat.lucas (2 ^ w * t)`
  modulo `67` for `3 ≤ w`.
* `Nat.fib_two_pow_mod_67`, `Nat.lucas_two_pow_mod_67`,
  `Nat.fib_two_pow_mul_seven_mod_67`, `Nat.lucas_two_pow_mul_seven_mod_67`,
  `Nat.fib_two_pow_mul_sq_five_mod_67`, `Nat.lucas_two_pow_mul_sq_five_mod_67`,
  `Nat.fib_two_pow_mul_sq_five_mul_seven_mod_67`,
  `Nat.lucas_two_pow_mul_sq_five_mul_seven_mod_67`: complete `8`-residue modulo-`67` tables across
  `w % 8 ∈ {0, …, 7}` for `3 ≤ w`.
* `Nat.jacobiSym_neg_eight_fib_add_nine_lucas_two_pow_67`,
  `Nat.jacobiSym_eight_fib_add_nine_lucas_two_pow_mul_175_67`,
  `Nat.jacobiSym_eight_fib_add_nine_lucas_two_pow_67`,
  `Nat.jacobiSym_neg_eight_fib_add_nine_lucas_two_pow_mul_175_67`: modulo-`67` Jacobi symbol
  evaluations for `3 ≤ w`.
* `Nat.jacobiSym_eight_fib_add_nine_lucas_56_469`,
  `Nat.jacobiSym_eight_fib_add_nine_lucas_200_469`,
  `Nat.jacobiSym_neg_eight_fib_add_nine_lucas_8_469`,
  `Nat.jacobiSym_eight_fib_add_nine_lucas_8_469`: modulo-`469` Jacobi symbol evaluations at
  `k = 56 = 2 ^ 3 * 7`, `k = 200 = 2 ^ 3 * 5 ^ 2`, and `k = 8 = 2 ^ 3` for the `w = 3` boundary
  subcases.

## Source correspondence

* Section 3, Lemma 4 (`\label{lema4}`, lines 374–394 of `arXiv:2203.11755v2`):
  * Periodicity arguments in the proof of Lemma 4 (lines 392–394) —
    `Nat.fib_add_136_mod_67`, `Nat.lucas_add_136_mod_67`, `Nat.fib_mod_67_eq_mod_136`,
    `Nat.lucas_mod_67_eq_mod_136`, `Nat.two_pow_add_eight_mul_mod_136`,
    `Nat.two_pow_mul_mod_136_eq`, `Nat.fib_two_pow_add_eight_mul_mod_67`,
    `Nat.lucas_two_pow_add_eight_mul_mod_67`, `Nat.fib_two_pow_mul_mod_67_eq`,
    `Nat.lucas_two_pow_mul_mod_67_eq`
  * Eight modulo-`67` residue sequences of Lemma 4 (`\label{lema4}`, lines 374–389) —
    `Nat.fib_two_pow_mod_67`, `Nat.lucas_two_pow_mod_67`,
    `Nat.fib_two_pow_mul_seven_mod_67`, `Nat.lucas_two_pow_mul_seven_mod_67`,
    `Nat.fib_two_pow_mul_sq_five_mod_67`, `Nat.lucas_two_pow_mul_sq_five_mod_67`,
    `Nat.fib_two_pow_mul_sq_five_mul_seven_mod_67`,
    `Nat.lucas_two_pow_mul_sq_five_mul_seven_mod_67`
* Section 3, proof of Theorem 2 (`\label{theo2}`, Case 1 and Case 2, lines 417–453 of
  `arXiv:2203.11755v2`):
  * Modulo-`67` Jacobi symbol evaluations —
    `Nat.jacobiSym_neg_eight_fib_add_nine_lucas_two_pow_67`,
    `Nat.jacobiSym_eight_fib_add_nine_lucas_two_pow_mul_175_67`,
    `Nat.jacobiSym_eight_fib_add_nine_lucas_two_pow_67`,
    `Nat.jacobiSym_neg_eight_fib_add_nine_lucas_two_pow_mul_175_67`
  * Boundary `w = 3` (`k = 56`, `k = 200`, and `k = 8`) modulo-`469` Jacobi symbol evaluations —
    `Nat.jacobiSym_eight_fib_add_nine_lucas_56_469`,
    `Nat.jacobiSym_eight_fib_add_nine_lucas_200_469`,
    `Nat.jacobiSym_neg_eight_fib_add_nine_lucas_8_469`,
    `Nat.jacobiSym_eight_fib_add_nine_lucas_8_469`
-/

public section

namespace Papers.arxiv_2203_11755

namespace Nat

open _root_.Nat

/-! ### Private modular fast-doubling evaluator for `(fib n % m, fib (n + 1) % m)` -/

private def fibPairModAux (m : ℤ) : ℕ → ℕ → ℤ × ℤ
  | 0, _ => (0, 1 % m)
  | fuel + 1, n =>
    if n = 0 then (0, 1 % m)
    else
      let p := fibPairModAux m fuel (n / 2)
      let c := p.1 * (2 * p.2 - p.1) % m
      let d := (p.2 ^ 2 + p.1 ^ 2) % m
      if n % 2 = 0 then (c, d) else (d, (c + d) % m)

private lemma emod_eq_of_exists_add_mul {x y m : ℤ} (h : ∃ q, y = x + m * q) :
    y % m = x % m := by
  rcases h with ⟨q, rfl⟩
  exact Int.add_mul_emod_self_left x m q

private lemma fibPairModAux_eq (m : ℤ) :
    ∀ (fuel n : ℕ), n < 2 ^ fuel →
      fibPairModAux m fuel n = ((fib n : ℤ) % m, (fib (n + 1) : ℤ) % m)
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    simp [fibPairModAux]
  | fuel + 1, n, hn => by
    by_cases hn0 : n = 0
    · subst hn0
      simp [fibPairModAux]
    · have hk_lt : n / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hn
        omega
      have ih := fibPairModAux_eq m fuel (n / 2) hk_lt
      set k := n / 2
      have hle : fib k ≤ 2 * fib (k + 1) := by
        have hstep := fib_le_fib_succ (n := k)
        omega
      have hf2k : (fib (2 * k) : ℤ) = (fib k : ℤ) * (2 * (fib (k + 1) : ℤ) - (fib k : ℤ)) := by
        have h := congrArg (Nat.cast (R := ℤ)) (fib_two_mul k)
        rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat] at h
        exact h
      have hf2k1 : (fib (2 * k + 1) : ℤ) = (fib (k + 1) : ℤ) ^ 2 + (fib k : ℤ) ^ 2 := by
        exact_mod_cast fib_two_mul_add_one k
      have hc :
          ((fib k : ℤ) % m) * (2 * ((fib (k + 1) : ℤ) % m) - (fib k : ℤ) % m) % m =
            (fib (2 * k) : ℤ) % m := by
        symm
        rw [hf2k]
        refine emod_eq_of_exists_add_mul ?_
        set a : ℤ := (fib k : ℤ)
        set b : ℤ := (fib (k + 1) : ℤ)
        have ha : a = a % m + m * (a / m) := (Int.emod_add_mul_ediv a m).symm
        have hb : b = b % m + m * (b / m) := (Int.emod_add_mul_ediv b m).symm
        refine ⟨(a / m) * (2 * (b % m) - a % m) +
          (a % m + m * (a / m)) * (2 * (b / m) - a / m), ?_⟩
        conv_lhs => rw [ha, hb]
        ring
      have hd :
          (((fib (k + 1) : ℤ) % m) ^ 2 + ((fib k : ℤ) % m) ^ 2) % m =
            (fib (2 * k + 1) : ℤ) % m := by
        symm
        rw [hf2k1]
        refine emod_eq_of_exists_add_mul ?_
        set a : ℤ := (fib k : ℤ)
        set b : ℤ := (fib (k + 1) : ℤ)
        have ha : a = a % m + m * (a / m) := (Int.emod_add_mul_ediv a m).symm
        have hb : b = b % m + m * (b / m) := (Int.emod_add_mul_ediv b m).symm
        refine ⟨(b / m) * (2 * (b % m) + m * (b / m)) +
          (a / m) * (2 * (a % m) + m * (a / m)), ?_⟩
        conv_lhs => rw [ha, hb]
        ring
      rw [fibPairModAux, ite_eq_right hn0]
      dsimp only
      rw [show n / 2 = k from rfl, ih, hc, hd]
      by_cases hpar : n % 2 = 0
      · have hn_eq : n = 2 * k := by omega
        rw [ite_eq_left hpar, ← hn_eq]
      · have hn_eq : n = 2 * k + 1 := by omega
        have hn1_eq : n + 1 = 2 * k + 2 := by omega
        have hf2k2 : (fib (2 * k + 2) : ℤ) = (fib (2 * k) : ℤ) + (fib (2 * k + 1) : ℤ) := by
          exact_mod_cast fib_add_two (n := 2 * k)
        rw [ite_eq_right hpar, hn1_eq, hn_eq, hf2k2, ← Int.add_emod]

private def fibPairMod (m : ℕ) (n : ℕ) : ℤ × ℤ :=
  fibPairModAux m 8 n

private lemma fib_mod_intCast_eq_fibPairMod {m n : ℕ} (hn : n < 256) :
    ((fib n % m : ℕ) : ℤ) = (fibPairMod m n).1 := by
  have h := congrArg Prod.fst (fibPairModAux_eq m 8 n (by omega))
  simpa [fibPairMod, Int.natCast_emod] using h.symm

private lemma lucas_intCast_eq (n : ℕ) :
    (lucas n : ℤ) = 2 * (fib (n + 1) : ℤ) - (fib n : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (two_mul_fib_succ n)
  push_cast at h
  omega

private lemma lucas_mod_intCast_eq_fibPairMod {m n : ℕ} (hn : n < 256) :
    ((lucas n % m : ℕ) : ℤ) = (2 * (fibPairMod m n).2 - (fibPairMod m n).1) % m := by
  have hpair := fibPairModAux_eq m 8 n (by omega)
  have h1 : (fibPairMod m n).1 = (fib n : ℤ) % m := congrArg Prod.fst hpair
  have h2 : (fibPairMod m n).2 = (fib (n + 1) : ℤ) % m := congrArg Prod.snd hpair
  rw [Int.natCast_emod, lucas_intCast_eq, h1, h2]
  refine emod_eq_of_exists_add_mul ?_
  set a : ℤ := (fib n : ℤ)
  set b : ℤ := (fib (n + 1) : ℤ)
  have ha : a = a % m + m * (a / m) := (Int.emod_add_mul_ediv a m).symm
  have hb : b = b % m + m * (b / m) := (Int.emod_add_mul_ediv b m).symm
  refine ⟨2 * (b / m) - a / m, ?_⟩
  conv_lhs => rw [ha, hb]
  ring

/-! ### Modulo-67 periodicity (`136`) and exponent periodicity (`8`) for `3 ≤ w` -/

private lemma fib_135_mod_67 : fib 135 % 67 = 1 := by
  have h := fib_mod_intCast_eq_fibPairMod (m := 67) (n := 135) (by decide)
  have hval : (fibPairMod 67 135).1 = 1 := by decide
  exact Int.ofNat.inj (h.trans hval)

private lemma fib_136_mod_67 : fib 136 % 67 = 0 := by
  have h := fib_mod_intCast_eq_fibPairMod (m := 67) (n := 136) (by decide)
  have hval : (fibPairMod 67 136).1 = 0 := by decide
  exact Int.ofNat.inj (h.trans hval)

/-- The Fibonacci sequence is periodic modulo `67` with period `136`. -/
theorem fib_add_136_mod_67 (n : ℕ) : fib (n + 136) % 67 = fib n % 67 := by
  have hadd : fib (n + 136) = fib 135 * fib n + fib 136 * fib (n + 1) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using fib_add 135 n
  rw [hadd, Nat.add_mod, Nat.mul_mod (fib 135), Nat.mul_mod (fib 136),
    fib_135_mod_67, fib_136_mod_67]
  simp

/-- The companion Lucas sequence is periodic modulo `67` with period `136`. -/
theorem lucas_add_136_mod_67 (n : ℕ) : lucas (n + 136) % 67 = lucas n % 67 := by
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_emod, Int.natCast_emod, Nat.cast_ofNat, lucas_intCast_eq, lucas_intCast_eq]
  have hf0 : (fib (n + 136) : ℤ) % 67 = (fib n : ℤ) % 67 := by
    simpa [Int.natCast_emod] using congrArg (Nat.cast (R := ℤ)) (fib_add_136_mod_67 n)
  have hf1 : (fib (n + 136 + 1) : ℤ) % 67 = (fib (n + 1) : ℤ) % 67 := by
    rw [show n + 136 + 1 = (n + 1) + 136 by omega]
    simpa [Int.natCast_emod] using congrArg (Nat.cast (R := ℤ)) (fib_add_136_mod_67 (n + 1))
  rw [Int.sub_emod, Int.mul_emod 2, hf0, hf1, ← Int.mul_emod 2, ← Int.sub_emod]

private lemma periodic_136_mod (f : ℕ → ℕ) (hf : ∀ n, f (n + 136) = f n) (n : ℕ) :
    f n = f (n % 136) := by
  have hmul : ∀ k r, f (r + 136 * k) = f r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro r
      rw [Nat.mul_succ, ← Nat.add_assoc, hf, ih]
  conv_lhs => rw [← Nat.mod_add_div n 136]
  exact hmul (n / 136) (n % 136)

/-- `Nat.fib n % 67` depends only on the residue of `n` modulo `136`. -/
theorem fib_mod_67_eq_mod_136 (n : ℕ) : fib n % 67 = fib (n % 136) % 67 :=
  periodic_136_mod (fun k ↦ fib k % 67) fib_add_136_mod_67 n

/-- `Nat.lucas n % 67` depends only on the residue of `n` modulo `136`. -/
theorem lucas_mod_67_eq_mod_136 (n : ℕ) : lucas n % 67 = lucas (n % 136) % 67 :=
  periodic_136_mod (fun k ↦ lucas k % 67) lucas_add_136_mod_67 n

/-- For `3 ≤ w` and every `t : ℕ`, `2 ^ w * t` modulo `136` is invariant under shifting `w` by
`8`. -/
theorem two_pow_add_eight_mul_mod_136 {w : ℕ} (hw : 3 ≤ w) (t : ℕ) :
    (2 ^ (w + 8) * t) % 136 = (2 ^ w * t) % 136 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hw
  have hstep : 2 ^ (3 + u + 8) * t = 2 ^ (3 + u) * t + 136 * (15 * 2 ^ u * t) := by
    rw [Nat.pow_add, Nat.pow_add]
    ring
  rw [hstep, Nat.add_mul_mod_self_left]

/-- For `3 ≤ w` and every `t : ℕ`, `(2 ^ w * t) % 136` reduces to the canonical exponent
`(w - 3) % 8 + 3 ∈ {3, …, 10}`. -/
theorem two_pow_mul_mod_136_eq {w : ℕ} (hw : 3 ≤ w) (t : ℕ) :
    (2 ^ w * t) % 136 = (2 ^ ((w - 3) % 8 + 3) * t) % 136 := by
  have hmul : ∀ q r, (2 ^ (r + 3 + 8 * q) * t) % 136 = (2 ^ (r + 3) * t) % 136 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro r
      rw [show r + 3 + 8 * (q + 1) = (r + 3 + 8 * q) + 8 by omega,
        two_pow_add_eight_mul_mod_136 (by omega), ih]
  have hw_eq : w = (w - 3) % 8 + 3 + 8 * ((w - 3) / 8) := by omega
  conv_lhs => rw [hw_eq]
  exact hmul ((w - 3) / 8) ((w - 3) % 8)

/-- For `3 ≤ w` and every `t : ℕ`, `Nat.fib (2 ^ w * t) % 67` has period `8` in `w`. -/
theorem fib_two_pow_add_eight_mul_mod_67 {w : ℕ} (hw : 3 ≤ w) (t : ℕ) :
    fib (2 ^ (w + 8) * t) % 67 = fib (2 ^ w * t) % 67 := by
  rw [fib_mod_67_eq_mod_136, two_pow_add_eight_mul_mod_136 hw, ← fib_mod_67_eq_mod_136]

/-- For `3 ≤ w` and every `t : ℕ`, `Nat.lucas (2 ^ w * t) % 67` has period `8` in `w`. -/
theorem lucas_two_pow_add_eight_mul_mod_67 {w : ℕ} (hw : 3 ≤ w) (t : ℕ) :
    lucas (2 ^ (w + 8) * t) % 67 = lucas (2 ^ w * t) % 67 := by
  rw [lucas_mod_67_eq_mod_136, two_pow_add_eight_mul_mod_136 hw, ← lucas_mod_67_eq_mod_136]

/-- For `3 ≤ w` and every `t : ℕ`, `Nat.fib (2 ^ w * t) % 67` equals its value at the canonical
representative `(w - 3) % 8 + 3`. -/
theorem fib_two_pow_mul_mod_67_eq {w : ℕ} (hw : 3 ≤ w) (t : ℕ) :
    fib (2 ^ w * t) % 67 = fib (2 ^ ((w - 3) % 8 + 3) * t) % 67 := by
  rw [fib_mod_67_eq_mod_136, two_pow_mul_mod_136_eq hw, ← fib_mod_67_eq_mod_136]

/-- For `3 ≤ w` and every `t : ℕ`, `Nat.lucas (2 ^ w * t) % 67` equals its value at the canonical
representative `(w - 3) % 8 + 3`. -/
theorem lucas_two_pow_mul_mod_67_eq {w : ℕ} (hw : 3 ≤ w) (t : ℕ) :
    lucas (2 ^ w * t) % 67 = lucas (2 ^ ((w - 3) % 8 + 3) * t) % 67 := by
  rw [lucas_mod_67_eq_mod_136, two_pow_mul_mod_136_eq hw, ← lucas_mod_67_eq_mod_136]

/-! ### Complete 8-residue tables modulo 67 for `3 ≤ w` -/

private lemma fib_two_pow_mul_mod_67_of_fin8 {t : ℕ} {v : Fin 8 → ℕ}
    (hv : ∀ u : Fin 8,
      (fibPairMod 67 ((2 ^ (u.1 + 3) * t) % 136)).1 =
        (v ⟨(u.1 + 3) % 8, Nat.mod_lt _ (by decide)⟩ : ℤ))
    {w : ℕ} (hw : 3 ≤ w) :
    fib (2 ^ w * t) % 67 = v ⟨w % 8, Nat.mod_lt w (by decide)⟩ := by
  let u : Fin 8 := ⟨(w - 3) % 8, Nat.mod_lt _ (by decide)⟩
  rw [fib_two_pow_mul_mod_67_eq hw, fib_mod_67_eq_mod_136]
  have hlt : (2 ^ (u.1 + 3) * t) % 136 < 256 :=
    lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hcast := (fib_mod_intCast_eq_fibPairMod (m := 67) hlt).trans (hv u)
  have heq : fib ((2 ^ (u.1 + 3) * t) % 136) % 67 =
      v ⟨(u.1 + 3) % 8, Nat.mod_lt _ (by decide)⟩ :=
    Int.ofNat.inj hcast
  have hfin : (⟨(u.1 + 3) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) =
      ⟨w % 8, Nat.mod_lt w (by decide)⟩ := by
    ext
    dsimp [u]
    omega
  rw [hfin] at heq
  exact heq

private lemma lucas_two_pow_mul_mod_67_of_fin8 {t : ℕ} {v : Fin 8 → ℕ}
    (hv : ∀ u : Fin 8,
      (2 * (fibPairMod 67 ((2 ^ (u.1 + 3) * t) % 136)).2 -
          (fibPairMod 67 ((2 ^ (u.1 + 3) * t) % 136)).1) % 67 =
        (v ⟨(u.1 + 3) % 8, Nat.mod_lt _ (by decide)⟩ : ℤ))
    {w : ℕ} (hw : 3 ≤ w) :
    lucas (2 ^ w * t) % 67 = v ⟨w % 8, Nat.mod_lt w (by decide)⟩ := by
  let u : Fin 8 := ⟨(w - 3) % 8, Nat.mod_lt _ (by decide)⟩
  rw [lucas_two_pow_mul_mod_67_eq hw, lucas_mod_67_eq_mod_136]
  have hlt : (2 ^ (u.1 + 3) * t) % 136 < 256 :=
    lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hcast := (lucas_mod_intCast_eq_fibPairMod (m := 67) hlt).trans (hv u)
  have heq : lucas ((2 ^ (u.1 + 3) * t) % 136) % 67 =
      v ⟨(u.1 + 3) % 8, Nat.mod_lt _ (by decide)⟩ :=
    Int.ofNat.inj hcast
  have hfin : (⟨(u.1 + 3) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) =
      ⟨w % 8, Nat.mod_lt w (by decide)⟩ := by
    ext
    dsimp [u]
    omega
  rw [hfin] at heq
  exact heq

/-- For `3 ≤ w`, `Nat.fib (2 ^ w) % 67` takes the periodic residue table
`[18, 62, 64, 21, 49, 5, 3, 46]` indexed by `w % 8`. -/
theorem fib_two_pow_mod_67 {w : ℕ} (hw : 3 ≤ w) :
    fib (2 ^ w) % 67 =
      ![18, 62, 64, 21, 49, 5, 3, 46] ⟨w % 8, Nat.mod_lt w (by decide)⟩ := by
  simpa using fib_two_pow_mul_mod_67_of_fin8 (t := 1)
    (v := ![18, 62, 64, 21, 49, 5, 3, 46]) (by decide) hw

/-- For `3 ≤ w`, `Nat.lucas (2 ^ w) % 67` takes the periodic residue table
`[63, 14, 60, 47, 63, 14, 60, 47]` indexed by `w % 8`. -/
theorem lucas_two_pow_mod_67 {w : ℕ} (hw : 3 ≤ w) :
    lucas (2 ^ w) % 67 =
      ![63, 14, 60, 47, 63, 14, 60, 47] ⟨w % 8, Nat.mod_lt w (by decide)⟩ := by
  simpa using lucas_two_pow_mul_mod_67_of_fin8 (t := 1)
    (v := ![63, 14, 60, 47, 63, 14, 60, 47]) (by decide) hw

/-- For `3 ≤ w`, `Nat.fib (2 ^ w * 7) % 67` takes the periodic residue table
`[4, 65, 37, 10, 63, 2, 30, 57]` indexed by `w % 8`. -/
theorem fib_two_pow_mul_seven_mod_67 {w : ℕ} (hw : 3 ≤ w) :
    fib (2 ^ w * 7) % 67 =
      ![4, 65, 37, 10, 63, 2, 30, 57] ⟨w % 8, Nat.mod_lt w (by decide)⟩ :=
  fib_two_pow_mul_mod_67_of_fin8 (t := 7)
    (v := ![4, 65, 37, 10, 63, 2, 30, 57]) (by decide) hw

/-- For `3 ≤ w`, `Nat.lucas (2 ^ w * 7) % 67` takes the periodic residue table
`[33, 15, 22, 13, 33, 15, 22, 13]` indexed by `w % 8`. -/
theorem lucas_two_pow_mul_seven_mod_67 {w : ℕ} (hw : 3 ≤ w) :
    lucas (2 ^ w * 7) % 67 =
      ![33, 15, 22, 13, 33, 15, 22, 13] ⟨w % 8, Nat.mod_lt w (by decide)⟩ :=
  lucas_two_pow_mul_mod_67_of_fin8 (t := 7)
    (v := ![33, 15, 22, 13, 33, 15, 22, 13]) (by decide) hw

/-- For `3 ≤ w`, `Nat.fib (2 ^ w * 5 ^ 2) % 67` takes the periodic residue table
`[21, 49, 5, 3, 46, 18, 62, 64]` indexed by `w % 8`. -/
theorem fib_two_pow_mul_sq_five_mod_67 {w : ℕ} (hw : 3 ≤ w) :
    fib (2 ^ w * 5 ^ 2) % 67 =
      ![21, 49, 5, 3, 46, 18, 62, 64] ⟨w % 8, Nat.mod_lt w (by decide)⟩ :=
  fib_two_pow_mul_mod_67_of_fin8 (t := 5 ^ 2)
    (v := ![21, 49, 5, 3, 46, 18, 62, 64]) (by decide) hw

/-- For `3 ≤ w`, `Nat.lucas (2 ^ w * 5 ^ 2) % 67` takes the periodic residue table
`[47, 63, 14, 60, 47, 63, 14, 60]` indexed by `w % 8`. -/
theorem lucas_two_pow_mul_sq_five_mod_67 {w : ℕ} (hw : 3 ≤ w) :
    lucas (2 ^ w * 5 ^ 2) % 67 =
      ![47, 63, 14, 60, 47, 63, 14, 60] ⟨w % 8, Nat.mod_lt w (by decide)⟩ :=
  lucas_two_pow_mul_mod_67_of_fin8 (t := 5 ^ 2)
    (v := ![47, 63, 14, 60, 47, 63, 14, 60]) (by decide) hw

/-- For `3 ≤ w`, `Nat.fib (2 ^ w * 5 ^ 2 * 7) % 67` takes the periodic residue table
`[10, 63, 2, 30, 57, 4, 65, 37]` indexed by `w % 8`. -/
theorem fib_two_pow_mul_sq_five_mul_seven_mod_67 {w : ℕ} (hw : 3 ≤ w) :
    fib (2 ^ w * 5 ^ 2 * 7) % 67 =
      ![10, 63, 2, 30, 57, 4, 65, 37] ⟨w % 8, Nat.mod_lt w (by decide)⟩ := by
  simpa only [Nat.mul_assoc] using fib_two_pow_mul_mod_67_of_fin8 (t := 5 ^ 2 * 7)
    (v := ![10, 63, 2, 30, 57, 4, 65, 37]) (by decide) hw

/-- For `3 ≤ w`, `Nat.lucas (2 ^ w * 5 ^ 2 * 7) % 67` takes the periodic residue table
`[13, 33, 15, 22, 13, 33, 15, 22]` indexed by `w % 8`. -/
theorem lucas_two_pow_mul_sq_five_mul_seven_mod_67 {w : ℕ} (hw : 3 ≤ w) :
    lucas (2 ^ w * 5 ^ 2 * 7) % 67 =
      ![13, 33, 15, 22, 13, 33, 15, 22] ⟨w % 8, Nat.mod_lt w (by decide)⟩ := by
  simpa only [Nat.mul_assoc] using lucas_two_pow_mul_mod_67_of_fin8 (t := 5 ^ 2 * 7)
    (v := ![13, 33, 15, 22, 13, 33, 15, 22]) (by decide) hw

/-! ### Modulo-67 and modulo-469 Jacobi symbol evaluations -/

private lemma jacobiSym_linear_fib_lucas_mod (c d : ℤ) (n m : ℕ) :
    jacobiSym (c * (fib n : ℤ) + d * (lucas n : ℤ)) m =
      jacobiSym (c * (fib n % m : ℕ) + d * (lucas n % m : ℕ)) m := by
  refine jacobiSym.mod_left' ?_
  rw [Int.natCast_emod, Int.natCast_emod]
  refine emod_eq_of_exists_add_mul ?_
  set a : ℤ := (fib n : ℤ)
  set b : ℤ := (lucas n : ℤ)
  have ha : a = a % m + m * (a / m) := (Int.emod_add_mul_ediv a m).symm
  have hb : b = b % m + m * (b / m) := (Int.emod_add_mul_ediv b m).symm
  refine ⟨c * (a / m) + d * (b / m), ?_⟩
  conv_lhs => rw [ha, hb]
  ring

private lemma fin8_mod_eq {w r : ℕ} (h : w % 8 = r) (hr : r < 8 := by decide) :
    (⟨w % 8, Nat.mod_lt w (by decide)⟩ : Fin 8) = ⟨r, hr⟩ :=
  Fin.ext h

/-- For `3 ≤ w` and `w % 8 ∈ {0, 3, 5, 6, 7}`, the Jacobi symbol
`jacobiSym (-8 * Nat.fib (2 ^ w) + 9 * Nat.lucas (2 ^ w)) 67` equals `1`. -/
theorem jacobiSym_neg_eight_fib_add_nine_lucas_two_pow_67 {w : ℕ} (hw : 3 ≤ w)
    (hr : w % 8 = 0 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 6 ∨ w % 8 = 7) :
    jacobiSym (-8 * (fib (2 ^ w) : ℤ) + 9 * (lucas (2 ^ w) : ℤ)) 67 = 1 := by
  rw [jacobiSym_linear_fib_lucas_mod, fib_two_pow_mod_67 hw, lucas_two_pow_mod_67 hw]
  rcases hr with h | h | h | h | h <;>
    · rw [fin8_mod_eq h]; norm_num

/-- For `3 ≤ w` and `w % 8 ∈ {1, 2, 4}`, the Jacobi symbol
`jacobiSym (8 * Nat.fib (2 ^ w * 5 ^ 2 * 7) + 9 * Nat.lucas (2 ^ w * 5 ^ 2 * 7)) 67`
equals `1`. -/
theorem jacobiSym_eight_fib_add_nine_lucas_two_pow_mul_175_67 {w : ℕ} (hw : 3 ≤ w)
    (hr : w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 4) :
    jacobiSym (8 * (fib (2 ^ w * 5 ^ 2 * 7) : ℤ) +
      9 * (lucas (2 ^ w * 5 ^ 2 * 7) : ℤ)) 67 = 1 := by
  rw [jacobiSym_linear_fib_lucas_mod, fib_two_pow_mul_sq_five_mul_seven_mod_67 hw,
    lucas_two_pow_mul_sq_five_mul_seven_mod_67 hw]
  rcases hr with h | h | h <;>
    · rw [fin8_mod_eq h]; norm_num

/-- For `3 ≤ w` and `w % 8 ∈ {1, 2, 3, 4, 7}`, the Jacobi symbol
`jacobiSym (8 * Nat.fib (2 ^ w) + 9 * Nat.lucas (2 ^ w)) 67` equals `1`. -/
theorem jacobiSym_eight_fib_add_nine_lucas_two_pow_67 {w : ℕ} (hw : 3 ≤ w)
    (hr : w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 3 ∨ w % 8 = 4 ∨ w % 8 = 7) :
    jacobiSym (8 * (fib (2 ^ w) : ℤ) + 9 * (lucas (2 ^ w) : ℤ)) 67 = 1 := by
  rw [jacobiSym_linear_fib_lucas_mod, fib_two_pow_mod_67 hw, lucas_two_pow_mod_67 hw]
  rcases hr with h | h | h | h | h <;>
    · rw [fin8_mod_eq h]; norm_num

/-- For `3 ≤ w` and `w % 8 ∈ {0, 5, 6}`, the Jacobi symbol
`jacobiSym (-8 * Nat.fib (2 ^ w * 5 ^ 2 * 7) + 9 * Nat.lucas (2 ^ w * 5 ^ 2 * 7)) 67`
equals `1`. -/
theorem jacobiSym_neg_eight_fib_add_nine_lucas_two_pow_mul_175_67 {w : ℕ} (hw : 3 ≤ w)
    (hr : w % 8 = 0 ∨ w % 8 = 5 ∨ w % 8 = 6) :
    jacobiSym (-8 * (fib (2 ^ w * 5 ^ 2 * 7) : ℤ) +
      9 * (lucas (2 ^ w * 5 ^ 2 * 7) : ℤ)) 67 = 1 := by
  rw [jacobiSym_linear_fib_lucas_mod, fib_two_pow_mul_sq_five_mul_seven_mod_67 hw,
    lucas_two_pow_mul_sq_five_mul_seven_mod_67 hw]
  rcases hr with h | h | h <;>
    · rw [fin8_mod_eq h]; norm_num

/-- Modulo-`469` Jacobi symbol evaluation at `k = 56 = 2 ^ 3 * 7`:
`jacobiSym (8 * Nat.fib 56 + 9 * Nat.lucas 56) 469 = 1`. -/
theorem jacobiSym_eight_fib_add_nine_lucas_56_469 :
    jacobiSym (8 * (fib 56 : ℤ) + 9 * (lucas 56 : ℤ)) 469 = 1 := by
  rw [jacobiSym_linear_fib_lucas_mod,
    fib_mod_intCast_eq_fibPairMod (by decide),
    lucas_mod_intCast_eq_fibPairMod (by decide)]
  have h56 : fibPairMod 469 56 = (77, 447) := by decide
  rw [h56]
  norm_num

/-- Modulo-`469` Jacobi symbol evaluation at `k = 200 = 2 ^ 3 * 5 ^ 2`:
`jacobiSym (8 * Nat.fib 200 + 9 * Nat.lucas 200) 469 = 1`. -/
theorem jacobiSym_eight_fib_add_nine_lucas_200_469 :
    jacobiSym (8 * (fib 200 : ℤ) + 9 * (lucas 200 : ℤ)) 469 = 1 := by
  rw [jacobiSym_linear_fib_lucas_mod,
    fib_mod_intCast_eq_fibPairMod (by decide),
    lucas_mod_intCast_eq_fibPairMod (by decide)]
  have h200 : fibPairMod 469 200 = (70, 132) := by decide
  rw [h200]
  norm_num

/-- Modulo-`469` Jacobi symbol evaluation at `k = 8 = 2 ^ 3`:
`jacobiSym (-8 * Nat.fib 8 + 9 * Nat.lucas 8) 469 = -1`. -/
theorem jacobiSym_neg_eight_fib_add_nine_lucas_8_469 :
    jacobiSym (-8 * (fib 8 : ℤ) + 9 * (lucas 8 : ℤ)) 469 = -1 := by
  rw [jacobiSym_linear_fib_lucas_mod,
    fib_mod_intCast_eq_fibPairMod (by decide),
    lucas_mod_intCast_eq_fibPairMod (by decide)]
  have h8 : fibPairMod 469 8 = (21, 34) := by decide
  rw [h8]
  norm_num

/-- Modulo-`469` Jacobi symbol evaluation at `k = 8 = 2 ^ 3`:
`jacobiSym (8 * Nat.fib 8 + 9 * Nat.lucas 8) 469 = -1`. -/
theorem jacobiSym_eight_fib_add_nine_lucas_8_469 :
    jacobiSym (8 * (fib 8 : ℤ) + 9 * (lucas 8 : ℤ)) 469 = -1 := by
  rw [jacobiSym_linear_fib_lucas_mod,
    fib_mod_intCast_eq_fibPairMod (by decide),
    lucas_mod_intCast_eq_fibPairMod (by decide)]
  have h8 : fibPairMod 469 8 = (21, 34) := by decide
  rw [h8]
  norm_num

end Nat

end Papers.arxiv_2203_11755
