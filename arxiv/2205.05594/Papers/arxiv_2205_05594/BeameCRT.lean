module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Maffei, A. W. Roscoe, "Delay Encryption
   by Cubing", arXiv:2205.05594, https://arxiv.org/abs/2205.05594. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2205_05594.BarrettCircuit
public import Papers.arxiv_2205_05594.CRTReconCircuit
public import Papers.arxiv_2205_05594.CircuitArithmetic
public import Papers.arxiv_2205_05594.CircuitCombinators
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.NumberTheory.FiniteField.GeneratorProducts
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delay Encryption by Cubing: Beame et al. Iterated Multiplication & Okabe Powering

This module formalizes Theorem `\label{th:itsq}` (Beame–Cook–Hoover iterated multiplication in
depth `O(log n + log k)`) of Section 4.5 of Ivo Maffei and A. W. Roscoe, *Delay Encryption by
Cubing* (`arXiv:2205.05594`, `main.tex`, lines 800–802), together
with the `O(log(n * E))`-depth, `O((n * E)^2)`-size Okabe fixed-exponent powering circuit
`okabePowCircuit` used to prove Hamano et al..

Both constructions are proved unconditionally under standard Lean axioms by combining
`CslibFrontier`'s primitive-root discrete logarithm (`ZMod.generatorLogSum_spec`), Chebyshev
prime-counting bounds, and exact pure-`ℕ` CRT reconstruction (`CRTReconCircuit`).

## Main definitions

* `Papers.arxiv_2205_05594.beameIteratedMulCircuit`: fan-in-2 Boolean circuit computing
  `∏ i : Fin k, x_i` for `k` `n`-bit integers in depth `O(log n + log k)`.
* `Papers.arxiv_2205_05594.okabePowCircuit`: fan-in-2 Boolean circuit computing `x ^ E`
  in `n * E` bits for a hardwired exponent `E ≥ 1` in depth `O(log(n * E))` and size `O((n * E)^2)`.

## Main results

* `Papers.arxiv_2205_05594.theorem_beame_iterated_mul`: Section 4.5 Theorem (`\label{th:itsq}`,
  `main.tex:800-802`), proving `∃ C > 0`, for all `n, k ≥ 1`, there is a fan-in-2 circuit computing
  `∏ i : Fin k, x_i` with depth `≤ C * (Real.logb 2 n + Real.logb 2 k)`.
-/

public section

namespace Papers.arxiv_2205_05594

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Part 1: Beame et al. Iterated Multiplication (`\label{th:itsq}`, `main.tex:800-802`) -/

/-- Zero-test circuit on a `b`-bit word: outputs `decide (bsVal r = 0)` in depth
`≤ 2 + clog 2 b`. -/
private def isZeroWordCircuit (b : ℕ) : Circuit signature b 1 :=
  (Circuit.oneGate Op.not (fun _ => (0 : Fin 1))).comp
    (balancedOr b ((List.finRange b).map fun j => sliceCircuit b j.val 1 (by omega)))

private lemma eval_isZeroWordCircuit (b : ℕ) (r : BitString b) :
    (isZeroWordCircuit b).eval interpretation r 0 = decide (bsVal r = 0) := by
  unfold isZeroWordCircuit
  rw [Circuit.eval_comp, Circuit.eval_oneGate]
  simp only [interpretation_not]
  rw [eval_balancedOr]
  have hany : (((List.finRange b).map fun j => sliceCircuit b j.val 1 (by omega)).any
      fun C => C.eval interpretation r 0) = decide (bsVal r ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨C, hC, htrue⟩
      rw [List.mem_map] at hC
      rcases hC with ⟨j, _, rfl⟩
      rw [eval_sliceCircuit] at htrue
      have hrj : r j = true := by simpa using htrue
      intro h0
      have htb := testBit_bsVal r j
      rw [h0, Nat.zero_testBit, hrj] at htb
      exact Bool.false_ne_true htb
    · intro hne
      have hex : ∃ j : Fin b, r j = true := by
        by_contra hall
        push Not at hall
        have hr0 : r = fun _ => false := by
          funext j
          cases hj : r j
          · rfl
          · exact False.elim (hall j hj)
        apply hne
        rw [hr0]
        exact bsVal_false b
      rcases hex with ⟨j, hrj⟩
      refine ⟨sliceCircuit b j.val 1 (by omega), List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
      rw [eval_sliceCircuit]
      simpa using hrj
  rw [hany]
  by_cases h0 : bsVal r = 0 <;> simp [h0]

private lemma depth_isZeroWordCircuit_le (b : ℕ) :
    (isZeroWordCircuit b).depth ≤ 2 + Nat.clog 2 b := by
  unfold isZeroWordCircuit
  set l := (List.finRange b).map fun j => sliceCircuit b j.val 1 (by omega)
  have hD : ∀ C ∈ l, C.depth ≤ 0 := by
    intro C hC
    rw [List.mem_map] at hC
    rcases hC with ⟨j, _, rfl⟩
    exact (depth_sliceCircuit (by omega)).le
  have hb := depth_balancedOr_le l hD
  have hlen : l.length = b := by simp [l]
  rw [hlen] at hb
  refine (depth_comp_le_add
    (by simp : (Circuit.oneGate Op.not (fun _ => (0 : Fin 1)) : Circuit signature 1 1).depth ≤ 1)
    hb).trans (by omega)

/-- Per-prime CRT factor circuit for Beame et al.: given `k` packed `n`-bit inputs `xs`, computes
the CRT pair `(c_i, d_i)` corresponding to `(∏ j : Fin k, bsVal (xs j)) % primeAt B i` using
discrete logarithms over `(ZMod p)ˣ` (`ZMod.generatorLogSum`). -/
noncomputable def beamePrimeCircuit (k n B : ℕ) (_hB : 4 ≤ B) (i : Fin (primeList B).length) :
    Circuit signature (k * n) (Nat.clog 2 (B + 1) + Nat.clog 2 ((primeList B).length + 1)) :=
  let p := primeAt B i
  let hp : p.Prime := primeAt_prime B i
  let _ : Fact p.Prime := ⟨hp⟩
  let γ : ZMod p := (ZMod.primitiveRoots_nonempty (p := p)).choose
  let b := Nat.clog 2 (p + 1)
  let h := (primeList B).length
  let bMax := Nat.clog 2 (B + 1)
  let t := Nat.clog 2 (h + 1)
  let M := primorial B
  let resCirc : Fin k → Circuit signature (k * n) b := fun j =>
    (modPrimeCircuit n p).comp (sliceCircuit (k * n) (j.val * n) n (by
      have : (j.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n j.isLt
      linarith))
  let anyZero : Circuit signature (k * n) 1 :=
    balancedOr (k * n) ((List.finRange k).map fun j => (isZeroWordCircuit b).comp (resCirc j))
  let logCirc : Fin k → Circuit signature (k * n) b := fun j =>
    (lutCircuit b b fun r => natToBits b (ZMod.generatorLogSum p γ (bsVal r : ZMod p))).comp
      (resCirc j)
  let expMod : Circuit signature (k * n) b :=
    (barrettConstCircuit (b + Nat.clog 2 k) b (p - 1)).comp
      ((iteratedAddCircuit k b).comp (concatCircuits k logCirc))
  let outLut : Circuit signature (1 + b) (bMax + t) :=
    lutCircuit (1 + b) (bMax + t) fun inp =>
      let y := if inp (Fin.castAdd b (0 : Fin 1)) then 0
        else (γ ^ bsVal (fun s : Fin b => inp (Fin.natAdd 1 s))).val
      let c := crtCoeff M p y
      let d := crtFrac t p c
      Fin.append (natToBits bMax c) (natToBits t d)
  outLut.comp (anyZero.append expMod)

theorem eval_beamePrimeCircuit {k n B : ℕ} (hk : 1 ≤ k) (hB : 4 ≤ B)
    (i : Fin (primeList B).length) (xs : Fin k → BitString n) :
    let M := primorial B
    let p := primeAt B i
    let bMax := Nat.clog 2 (B + 1)
    let t := Nat.clog 2 ((primeList B).length + 1)
    let y := (∏ j : Fin k, bsVal (xs j)) % p
    let c := crtCoeff M p y
    let d := crtFrac t p c
    (beamePrimeCircuit k n B hB i).eval interpretation (packWords xs) =
      Fin.append (natToBits bMax c) (natToBits t d) := by
  dsimp only
  set p := primeAt B i
  have hp : p.Prime := primeAt_prime B i
  have hp2 : 2 ≤ p := hp.two_le
  have : Fact p.Prime := ⟨hp⟩
  set γ : ZMod p := (ZMod.primitiveRoots_nonempty (p := p)).choose
  have hγ : IsPrimitiveRoot γ (p - 1) :=
    (mem_primitiveRoots (by omega : 0 < p - 1)).mp
      (ZMod.primitiveRoots_nonempty (p := p)).choose_spec
  set b := Nat.clog 2 (p + 1)
  have hp_lt_pow : p < 2 ^ b := by
    have h1 : p + 1 ≤ 2 ^ b := Nat.le_pow_clog (by omega : 1 < 2) (p + 1)
    omega
  set resCirc : Fin k → Circuit signature (k * n) b := fun j =>
    (modPrimeCircuit n p).comp (sliceCircuit (k * n) (j.val * n) n (by
      have : (j.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n j.isLt
      linarith))
  have hres : ∀ j : Fin k,
      bsVal ((resCirc j).eval interpretation (packWords xs)) = bsVal (xs j) % p := by
    intro j
    simp only [resCirc, Circuit.eval_comp, eval_slice_packWords, bsVal_eval_modPrimeCircuit hp2]
  set anyZero : Circuit signature (k * n) 1 :=
    balancedOr (k * n) ((List.finRange k).map fun j => (isZeroWordCircuit b).comp (resCirc j))
  have hanyZero : anyZero.eval interpretation (packWords xs) 0 =
      decide (∃ j : Fin k, bsVal (xs j) % p = 0) := by
    simp only [anyZero, eval_balancedOr]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨C, hC, htrue⟩
      rw [List.mem_map] at hC
      rcases hC with ⟨j, _, rfl⟩
      rw [Circuit.eval_comp, eval_isZeroWordCircuit, hres j, decide_eq_true_eq] at htrue
      exact ⟨j, htrue⟩
    · rintro ⟨j, hj⟩
      refine ⟨(isZeroWordCircuit b).comp (resCirc j),
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
      rw [Circuit.eval_comp, eval_isZeroWordCircuit, hres j, decide_eq_true_eq]
      exact hj
  set logCirc : Fin k → Circuit signature (k * n) b := fun j =>
    (lutCircuit b b fun r => natToBits b (ZMod.generatorLogSum p γ (bsVal r : ZMod p))).comp
      (resCirc j)
  set expMod : Circuit signature (k * n) b :=
    (barrettConstCircuit (b + Nat.clog 2 k) b (p - 1)).comp
      ((iteratedAddCircuit k b).comp (concatCircuits k logCirc))
  have hlog_val : ∀ j : Fin k, bsVal (xs j) % p ≠ 0 →
      bsVal ((logCirc j).eval interpretation (packWords xs)) =
        ZMod.generatorLogSum p γ (bsVal (xs j) : ZMod p) := by
    intro j hne
    simp only [logCirc, Circuit.eval_comp, eval_lutCircuit, hres j, ZMod.natCast_mod]
    have hcast_ne : (bsVal (xs j) : ZMod p) ≠ 0 := by
      intro h0
      exact hne (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0))
    have hlt := (ZMod.generatorLogSum_spec (p := p) hγ hcast_ne).1
    exact bsVal_natToBits_of_lt (by omega)
  have hprod_eq : (if anyZero.eval interpretation (packWords xs) 0 then 0
      else (γ ^ bsVal (expMod.eval interpretation (packWords xs))).val) =
      (∏ j : Fin k, bsVal (xs j)) % p := by
    rw [hanyZero]
    by_cases hz : ∃ j : Fin k, bsVal (xs j) % p = 0
    · simp only [hz, decide_true, ↓reduceIte]
      rcases hz with ⟨j₀, hj₀⟩
      have hdvd : p ∣ bsVal (xs j₀) := Nat.dvd_of_mod_eq_zero hj₀
      have hprod_dvd : p ∣ ∏ j : Fin k, bsVal (xs j) :=
        dvd_trans hdvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j₀))
      exact (Nat.mod_eq_zero_of_dvd hprod_dvd).symm
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      push Not at hz
      have hexp : bsVal (expMod.eval interpretation (packWords xs)) =
          (∑ j : Fin k, ZMod.generatorLogSum p γ (bsVal (xs j) : ZMod p)) % (p - 1) := by
        simp only [expMod, Circuit.eval_comp, eval_concatCircuits,
          bsVal_eval_barrettConstCircuit (by omega : 0 < p - 1) (by omega : p - 1 < 2 ^ b),
          bsVal_eval_iteratedAddCircuit hk]
        congr 1
        refine Finset.sum_congr rfl fun j _ => hlog_val j (hz j)
      rw [hexp]
      set E := ∑ j : Fin k, ZMod.generatorLogSum p γ (bsVal (xs j) : ZMod p)
      have hpow_mod : γ ^ (E % (p - 1)) = γ ^ E := by
        have hdm := Nat.div_add_mod E (p - 1)
        conv_rhs => rw [← hdm, pow_add, pow_mul, hγ.pow_eq_one, one_pow, one_mul]
      have hprod_zmod : γ ^ E = ((∏ j : Fin k, bsVal (xs j) : ℕ) : ZMod p) := by
        rw [Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hne : (bsVal (xs j) : ZMod p) ≠ 0 := by
          intro h0
          exact hz j (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0))
        exact (ZMod.generatorLogSum_spec (p := p) hγ hne).2
      rw [hpow_mod, hprod_zmod, ZMod.val_natCast]
  unfold beamePrimeCircuit
  dsimp only
  rw [Circuit.eval_comp, Circuit.eval_append, eval_lutCircuit]
  have h1 : Fin.append (anyZero.eval interpretation (packWords xs))
      (expMod.eval interpretation (packWords xs)) (Fin.castAdd b (0 : Fin 1)) =
      anyZero.eval interpretation (packWords xs) 0 := Fin.append_left _ _ _
  have h2 : (fun s : Fin b => Fin.append (anyZero.eval interpretation (packWords xs))
      (expMod.eval interpretation (packWords xs)) (Fin.natAdd 1 s)) =
      expMod.eval interpretation (packWords xs) := by
    funext s; exact Fin.append_right _ _ _
  rw [h1, h2, hprod_eq]

theorem depth_beamePrimeCircuit_le (k n B : ℕ) (hB : 4 ≤ B) (i : Fin (primeList B).length) :
    (beamePrimeCircuit k n B hB i).depth ≤
      125 + 88 * Nat.clog 2 (2 * (Nat.clog 2 (B + 1) + Nat.clog 2 n + Nat.clog 2 k) + 5) +
      6 * Nat.clog 2 (B + 1) + 13 * Nat.clog 2 n + 13 * Nat.clog 2 k := by
  unfold beamePrimeCircuit
  dsimp only
  set p := primeAt B i
  set b := Nat.clog 2 (p + 1)
  set bMax := Nat.clog 2 (B + 1)
  have hb_le : b ≤ bMax := Nat.clog_mono_right 2 (by have := primeAt_le B i; omega)
  set C := Nat.clog 2 (2 * (bMax + Nat.clog 2 n + Nat.clog 2 k) + 5)
  have hC_mod : Nat.clog 2 (2 * (b + Nat.clog 2 n) + 5) ≤ C := Nat.clog_mono_right 2 (by omega)
  have hC_bar1 : Nat.clog 2 (2 * (b + Nat.clog 2 k) + 5) ≤ C := Nat.clog_mono_right 2 (by omega)
  have hC_bar2 : Nat.clog 2 (b + 2) ≤ C := Nat.clog_mono_right 2 (by omega)
  have hC_it : Nat.clog 2 (b + Nat.clog 2 k + 1) ≤ C := Nat.clog_mono_right 2 (by omega)
  have hC_zb : Nat.clog 2 b ≤ C := Nat.clog_mono_right 2 (by omega)
  have hds {a lo len : ℕ} {h : lo + len ≤ a} : (sliceCircuit a lo len h).depth ≤ 0 :=
    (depth_sliceCircuit h).le
  have hmod : (modPrimeCircuit n p).depth ≤ 54 + 34 * C + 13 * Nat.clog 2 n := by
    have hm := depth_modPrimeCircuit_le n p
    change (modPrimeCircuit n p).depth ≤ 54 + 34 * Nat.clog 2 (2 * (b + Nat.clog 2 n) + 5) +
      13 * Nat.clog 2 n at hm
    omega
  set resCirc : Fin k → Circuit signature (k * n) b := fun j =>
    (modPrimeCircuit n p).comp (sliceCircuit (k * n) (j.val * n) n (by
      have : (j.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n j.isLt; linarith))
  have hres_d : ∀ j : Fin k, (resCirc j).depth ≤ 54 + 34 * C + 13 * Nat.clog 2 n := fun j =>
    (depth_comp_le_add hmod hds).trans (by omega)
  set anyZero : Circuit signature (k * n) 1 :=
    balancedOr (k * n) ((List.finRange k).map fun j => (isZeroWordCircuit b).comp (resCirc j))
  have hany_d : anyZero.depth ≤ 56 + 35 * C + 13 * Nat.clog 2 n + Nat.clog 2 k := by
    set l := (List.finRange k).map fun j : Fin k => (isZeroWordCircuit b).comp (resCirc j)
    have hD : ∀ D ∈ l, D.depth ≤ 56 + 35 * C + 13 * Nat.clog 2 n := by
      intro D hD
      rw [List.mem_map] at hD
      rcases hD with ⟨j, _, rfl⟩
      exact (depth_comp_le_add (depth_isZeroWordCircuit_le b) (hres_d j)).trans (by omega)
    have hb := depth_balancedOr_le l hD
    have hlen : l.length = k := by simp [l]
    rw [hlen] at hb
    exact hb.trans (by omega)
  have hlog_cat : ∀ f : BitString b → BitString b,
      (concatCircuits k fun j : Fin k => (lutCircuit b b f).comp (resCirc j)).depth ≤
      56 + 34 * C + 3 * bMax + 13 * Nat.clog 2 n := fun f =>
    depth_concatCircuits_le k _ fun j =>
      (depth_comp_le_add (depth_lutCircuit_le b b f) (hres_d j)).trans (by omega)
  have hit_d : (iteratedAddCircuit k b).depth ≤ 9 + 2 * C + 13 * Nat.clog 2 k := by
    have h := depth_iteratedAddCircuit_le (k := k) (n := b)
    split_ifs at h <;> omega
  have hbar_d : (barrettConstCircuit (b + Nat.clog 2 k) b (p - 1)).depth ≤ 43 + 32 * C :=
    (depth_barrettConstCircuit_le (b + Nat.clog 2 k) b (p - 1)).trans (by omega)
  have hlut_d : ∀ g : BitString (1 + b) → BitString (bMax + Nat.clog 2 ((primeList B).length + 1)),
      (lutCircuit (1 + b) (bMax + Nat.clog 2 ((primeList B).length + 1)) g).depth ≤ 5 + 3 * bMax :=
    fun g => (depth_lutCircuit_le (1 + b) _ g).trans (by omega)
  refine (depth_comp_le_add (hlut_d _)
    (depth_append_le_max hany_d
      (depth_comp_le_add hbar_d (depth_comp_le_add hit_d (hlog_cat _))))).trans (by omega)

/-- Beame–Cook–Hoover fan-in-2 iterated multiplication circuit: computes
`∏ i : Fin k, x_i` of `k` `n`-bit numbers into `n * k` bits in depth `O(log n + log k)`.
For `k = 1`, returns a pure wiring of depth `0`. -/
noncomputable def beameIteratedMulCircuit (k n : ℕ) : Circuit signature (k * n) (n * k) :=
  if hk : k = 1 then
    Circuit.wiring signature fun i : Fin (n * k) =>
      ⟨i.val, by subst hk; simpa [mul_comm] using i.isLt⟩
  else
    let B := primeCutoff (n * k)
    let hB : 4 ≤ B := four_le_primeCutoff (n * k)
    (crtReconstructCircuit B (n * k) hB).comp
      (concatCircuits (primeList B).length (beamePrimeCircuit k n B hB))

/-- Exact correctness of `beameIteratedMulCircuit k n` for `k ≥ 1`. -/
theorem bsVal_eval_beameIteratedMulCircuit {k n : ℕ} (hk : 1 ≤ k) (xs : Fin k → BitString n) :
    bsVal ((beameIteratedMulCircuit k n).eval interpretation (packWords xs)) =
      ∏ i : Fin k, bsVal (xs i) := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [beameIteratedMulCircuit, ↓reduceDIte, Circuit.eval_wiring, Fin.prod_univ_one]
    have hfun : (packWords xs ∘ fun i : Fin (n * 1) =>
        (⟨i.val, by simpa [mul_comm] using i.isLt⟩ : Fin (1 * n))) =
        fun i : Fin (n * 1) => xs 0 ⟨i.val, by simpa using i.isLt⟩ := by
      funext i
      have hilt : i.val < n := by simpa using i.isLt
      have hn : 0 < n := by omega
      simp only [Function.comp_apply]
      rw [packWords_apply xs _ hn]
      congr 1
      · exact Fin.ext (Nat.div_eq_of_lt hilt)
      · exact Fin.ext (Nat.mod_eq_of_lt hilt)
    rw [hfun]
    simp only [bsVal_eq_sum]
    refine Finset.sum_bij (fun i _ => (⟨i.val, by simpa using i.isLt⟩ : Fin n))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · simp only [beameIteratedMulCircuit, hk1, ↓reduceDIte, Circuit.eval_comp, eval_concatCircuits]
    set B := primeCutoff (n * k)
    have hB : 4 ≤ B := four_le_primeCutoff (n * k)
    have hprod_lt : (∏ i : Fin k, bsVal (xs i)) < 2 ^ (n * k) := by
      have haux : ∀ {m : ℕ}, 1 ≤ m → ∀ ys : Fin m → BitString n,
          (∏ i : Fin m, bsVal (ys i)) < 2 ^ (n * m) := by
        intro m hm ys
        induction m with
        | zero => omega
        | succ m ihm =>
          rw [Fin.prod_univ_succ, Nat.mul_succ, pow_add, mul_comm (2 ^ (n * m))]
          by_cases hm0 : m = 0
          · subst hm0
            simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.mul_zero, pow_zero]
            exact (BitString.equivFin n (ys 0)).isLt
          · exact Nat.mul_lt_mul'' (BitString.equivFin n (ys 0)).isLt (ihm (by omega) _)
      exact haux hk xs
    have hprod_M : (∏ i : Fin k, bsVal (xs i)) < primorial B :=
      hprod_lt.trans (two_pow_lt_primorial_primeCutoff (n * k))
    have hpack : packWords (fun i : Fin (primeList B).length =>
        (beamePrimeCircuit k n B hB i).eval interpretation (packWords xs)) =
        packWords (fun i : Fin (primeList B).length =>
          let c := crtCoeff (primorial B) (primeAt B i) ((∏ j : Fin k, bsVal (xs j)) % primeAt B i)
          let d := crtFrac (Nat.clog 2 ((primeList B).length + 1)) (primeAt B i) c
          Fin.append (natToBits (Nat.clog 2 (B + 1)) c)
            (natToBits (Nat.clog 2 ((primeList B).length + 1)) d)) := by
      congr 1; funext i; exact eval_beamePrimeCircuit hk hB i xs
    rw [hpack]
    exact bsVal_eval_crtReconstructCircuit hB hprod_M hprod_lt

/-- **Section 4.5 Theorem (`\label{th:itsq}`, Beame et al., `main.tex:800-802`)**:
There is an absolute constant `C > 0` such that for all `n ≥ 1` and `k ≥ 1`, there exists a
fan-in-2 Boolean circuit computing `∏ i : Fin k, x_i` of `k` `n`-bit numbers with depth at most
`C * (Real.logb 2 n + Real.logb 2 k)`. -/
theorem theorem_beame_iterated_mul :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ∃ circ : Circuit signature (k * n) (n * k),
        circ.FanInAtMost 2 ∧
        (∀ xs : Fin k → BitString n,
          bsVal (circ.eval interpretation (packWords xs)) = ∏ i : Fin k, bsVal (xs i)) ∧
        (circ.depth : ℝ) ≤ C * (Real.logb 2 n + Real.logb 2 k) := by
  refine ⟨4000, by norm_num, fun n k hn hk => ?_⟩
  refine ⟨beameIteratedMulCircuit k n, Circuit.fanInAtMost_two _,
    bsVal_eval_beameIteratedMulCircuit hk, ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    have hd : (beameIteratedMulCircuit 1 n).depth = 0 := by
      simp [beameIteratedMulCircuit]
    rw [hd]
    have hlogn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    simp only [Nat.cast_zero, Nat.cast_one, Real.logb_one, add_zero]
    linarith
  · have hk2 : 2 ≤ k := by omega
    have hnk2 : 2 ≤ n * k := by nlinarith
    have h1k : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
      have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
        (show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2)
      rwa [Real.logb_self_eq_one (by norm_num)] at hmono
    have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    set B := primeCutoff (n * k)
    have hB : 4 ≤ B := four_le_primeCutoff (n * k)
    have hB_def : B = 2 * (n * k) + 600000 := primeCutoff_eq (n * k)
    have hd : (beameIteratedMulCircuit k n).depth ≤
        187 + 128 * Nat.clog 2 (26 * B + 4) + 13 * Nat.clog 2 n + 13 * Nat.clog 2 k := by
      simp only [beameIteratedMulCircuit, hk1, ↓reduceDIte]
      have hcrt := depth_crtReconstructCircuit_le B (n * k) hB
      have hcat := depth_concatCircuits_le (primeList B).length (beamePrimeCircuit k n B hB)
        (fun i => depth_beamePrimeCircuit_le k n B hB i)
      have hclog_le1 : Nat.clog 2 (B + 1) ≤ Nat.clog 2 (26 * B + 4) :=
        Nat.clog_mono_right 2 (by omega)
      have hclog_le2 : Nat.clog 2 (2 * (Nat.clog 2 (B + 1) + Nat.clog 2 n + Nat.clog 2 k) + 5) ≤
          Nat.clog 2 (26 * B + 4) := by
        have h1 : Nat.clog 2 (B + 1) ≤ B + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
        have h2 : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
        have h3 : Nat.clog 2 k ≤ k := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
        have h4 : n ≤ n * k := Nat.le_mul_of_pos_right n (by omega)
        have h5 : k ≤ n * k := Nat.le_mul_of_pos_left k hn
        have h6 : n * k ≤ B := by omega
        exact Nat.clog_mono_right 2 (by omega)
      exact (depth_comp_le_add hcrt hcat).trans (by omega)
    have hclog_B : (Nat.clog 2 (26 * B + 4) : ℝ) ≤
        26 + 2 * (Real.logb 2 (n : ℝ) + Real.logb 2 (k : ℝ)) := by
      have hB_le : 26 * B + 4 ≤ 2 ^ 25 * (n * k) := by
        have : 2 ^ 25 = 33554432 := by norm_num
        omega
      have h1 : Nat.clog 2 (26 * B + 4) ≤ 25 + Nat.clog 2 (n * k) := by
        refine (Nat.clog_mono_right 2 hB_le).trans (Nat.clog_le_of_le_pow ?_)
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by omega) (n * k))
      have h2 : (Nat.clog 2 (n * k) : ℝ) ≤ 2 * Real.logb 2 ((n * k : ℕ) : ℝ) := by
        have hle : Nat.clog 2 (n * k) ≤ Nat.clog 2 (n * k + 1) :=
          Nat.clog_mono_right 2 (Nat.le_succ _)
        exact (by exact_mod_cast hle : (Nat.clog 2 (n * k) : ℝ) ≤ _).trans
          (clog_add_one_le_two_logb hnk2)
      have hmul : Real.logb 2 ((n * k : ℕ) : ℝ) = Real.logb 2 (n : ℝ) + Real.logb 2 (k : ℝ) := by
        rw [Nat.cast_mul, Real.logb_mul (by exact_mod_cast (by omega : n ≠ 0))
          (by exact_mod_cast (by omega : k ≠ 0))]
      have hcast : (Nat.clog 2 (26 * B + 4) : ℝ) ≤ 25 + (Nat.clog 2 (n * k) : ℝ) := by
        exact_mod_cast h1
      linarith
    have hclog_n : (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
      by_cases hn1 : n = 1
      · subst hn1; simp
      · have hle : Nat.clog 2 n ≤ Nat.clog 2 (n + 1) := Nat.clog_mono_right 2 (Nat.le_succ n)
        exact (by exact_mod_cast hle : (Nat.clog 2 n : ℝ) ≤ _).trans
          (clog_add_one_le_two_logb (by omega))
    have hclog_k : (Nat.clog 2 k : ℝ) ≤ 2 * Real.logb 2 (k : ℝ) := by
      have hle : Nat.clog 2 k ≤ Nat.clog 2 (k + 1) := Nat.clog_mono_right 2 (Nat.le_succ k)
      exact (by exact_mod_cast hle : (Nat.clog 2 k : ℝ) ≤ _).trans (clog_add_one_le_two_logb hk2)
    have hdR : ((beameIteratedMulCircuit k n).depth : ℝ) ≤
        187 + 128 * (Nat.clog 2 (26 * B + 4) : ℝ) + 13 * (Nat.clog 2 n : ℝ) +
        13 * (Nat.clog 2 k : ℝ) := by
      exact_mod_cast hd
    linarith

/-! ### Part 2: Okabe Fixed-Exponent Powering Circuit -/

/-- Fan-in-2 Okabe fixed-exponent powering circuit: for fixed `n, E ≥ 1`, computes `bsVal x ^ E`
into `n * E` bits in depth `O(log(n * E))` and size `O((n * E)^2)`. -/
def okabePowCircuit (n E : ℕ) : Circuit signature n (n * E) :=
  let L := n * E
  let B := primeCutoff L
  let hB : 4 ≤ B := four_le_primeCutoff L
  let h := (primeList B).length
  let M := primorial B
  let bMax := Nat.clog 2 (B + 1)
  let t := Nat.clog 2 (h + 1)
  let primePow : Fin h → Circuit signature n (bMax + t) := fun i =>
    let p := primeAt B i
    let b := Nat.clog 2 (p + 1)
    let lut := lutCircuit b (bMax + t) fun r =>
      let y := (bsVal r ^ E) % p
      let c := crtCoeff M p y
      let d := crtFrac t p c
      Fin.append (natToBits bMax c) (natToBits t d)
    lut.comp (modPrimeCircuit n p)
  (crtReconstructCircuit B L hB).comp (concatCircuits h primePow)

/-- Exact correctness of `okabePowCircuit n E`: computes `bsVal x ^ E` for all `x : BitString n`
and `1 ≤ E`. -/
theorem bsVal_eval_okabePowCircuit {n E : ℕ} (hE : 1 ≤ E) (x : BitString n) :
    bsVal ((okabePowCircuit n E).eval interpretation x) = bsVal x ^ E := by
  unfold okabePowCircuit
  dsimp only
  set L := n * E
  set B := primeCutoff L
  have hB : 4 ≤ B := four_le_primeCutoff L
  have hpow_lt : bsVal x ^ E < 2 ^ L := by
    calc bsVal x ^ E < (2 ^ n) ^ E :=
          Nat.pow_lt_pow_left (BitString.equivFin n x).isLt (by omega)
      _ = 2 ^ (n * E) := (pow_mul 2 n E).symm
  have hpow_M : bsVal x ^ E < primorial B := hpow_lt.trans (two_pow_lt_primorial_primeCutoff L)
  rw [Circuit.eval_comp, eval_concatCircuits]
  have hpack : packWords (fun i : Fin (primeList B).length =>
      ((lutCircuit (Nat.clog 2 (primeAt B i + 1))
        (Nat.clog 2 (B + 1) + Nat.clog 2 ((primeList B).length + 1)) fun r =>
          let y := (bsVal r ^ E) % primeAt B i
          let c := crtCoeff (primorial B) (primeAt B i) y
          let d := crtFrac (Nat.clog 2 ((primeList B).length + 1)) (primeAt B i) c
          Fin.append (natToBits (Nat.clog 2 (B + 1)) c)
            (natToBits (Nat.clog 2 ((primeList B).length + 1)) d)).comp
        (modPrimeCircuit n (primeAt B i))).eval interpretation x) =
      packWords (fun i : Fin (primeList B).length =>
        let c := crtCoeff (primorial B) (primeAt B i) ((bsVal x ^ E) % primeAt B i)
        let d := crtFrac (Nat.clog 2 ((primeList B).length + 1)) (primeAt B i) c
        Fin.append (natToBits (Nat.clog 2 (B + 1)) c)
          (natToBits (Nat.clog 2 ((primeList B).length + 1)) d)) := by
    congr 1; funext i
    rw [Circuit.eval_comp, eval_lutCircuit, bsVal_eval_modPrimeCircuit (primeAt_two_le B i),
      ← Nat.pow_mod]
  rw [hpack]
  exact bsVal_eval_crtReconstructCircuit hB hpow_M hpow_lt

/-- Quadratic size bound `O(B^2)` for `okabePowCircuit n E` when `1 ≤ E`. -/
theorem size_okabePowCircuit_le {n E : ℕ} (hE : 1 ≤ E) :
    (okabePowCircuit n E).size ≤ 150000 * (primeCutoff (n * E)) ^ 2 := by
  unfold okabePowCircuit
  dsimp only
  set L := n * E
  set B := primeCutoff L
  have hB : 4 ≤ B := four_le_primeCutoff L
  have hB_def : B = 2 * L + 600000 := primeCutoff_eq L
  set h := (primeList B).length
  set bMax := Nat.clog 2 (B + 1)
  set t := Nat.clog 2 (h + 1)
  have hh_le : h ≤ B := primeList_length_le B
  have ht_le : t ≤ bMax := Nat.clog_mono_right 2 (by omega)
  have hbMax_ge : 3 ≤ bMax := by
    by_contra hlt
    have hle : bMax ≤ 2 := by omega
    have h1 : B + 1 ≤ 2 ^ bMax := Nat.le_pow_clog (by omega) (B + 1)
    have h2 : 2 ^ bMax ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
    omega
  have hbMax_le_B : bMax ≤ B := by
    have h1 : B + 1 ≤ 2 ^ B := by
      have : ∀ m : ℕ, 4 ≤ m → m + 1 ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm4 : m < 4
          · have : m = 3 := by omega
            subst this; norm_num
          · have := ih (by omega); rw [pow_succ']; omega
      exact this B hB
    exact Nat.clog_le_of_le_pow h1
  have hhb_le : h * bMax ≤ 24 * B := by
    have := card_primesLE_mul_clog_le hB
    rwa [← primeList_length B] at this
  have hn_le_B : n ≤ B := by
    have : n ≤ n * E := Nat.le_mul_of_pos_right n hE
    omega
  have hclogn_le : Nat.clog 2 n ≤ bMax := Nat.clog_mono_right 2 (by omega)
  set primePow : Fin h → Circuit signature n (bMax + t) := fun i =>
    let p := primeAt B i
    let b := Nat.clog 2 (p + 1)
    let lut := lutCircuit b (bMax + t) fun r =>
      let y := (bsVal r ^ E) % p
      let c := crtCoeff (primorial B) p y
      let d := crtFrac t p c
      Fin.append (natToBits bMax c) (natToBits t d)
    lut.comp (modPrimeCircuit n p)
  change ((crtReconstructCircuit B L hB).comp (concatCircuits h primePow)).size ≤ 150000 * B ^ 2
  rw [Circuit.size_comp, size_concatCircuits]
  have hcrt := size_crtReconstructCircuit_le B L hB
  have hterm : ∀ i : Fin h, (primePow i).size ≤ 4500 * bMax * B + 20 * B := by
    intro i
    dsimp only [primePow]
    rw [Circuit.size_comp]
    set p := primeAt B i
    set b := Nat.clog 2 (p + 1)
    have hp2 : 2 ≤ p := primeAt_two_le B i
    have hpB : p ≤ B := primeAt_le B i
    have hb_le : b ≤ bMax := Nat.clog_mono_right 2 (by omega)
    have h2b : 2 ^ b ≤ 4 * B := by
      have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (by
        intro h0; have := Nat.le_pow_clog (by omega : 1 < 2) (p + 1)
        change p + 1 ≤ 2 ^ b at this; rw [h0] at this; omega)
      have hpred : 2 ^ (b - 1) < p + 1 := by
        by_contra hle
        have hclog : b ≤ b - 1 := Nat.clog_le_of_le_pow (Nat.le_of_not_lt hle)
        omega
      have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hb1, pow_succ']
      omega
    have hlut := size_lutCircuit_le b (bMax + t) (fun r =>
      let y := (bsVal r ^ E) % p
      let c := crtCoeff (primorial B) p y
      let d := crtFrac t p c
      Fin.append (natToBits bMax c) (natToBits t d))
    have hmod := size_modPrimeCircuit_le (n := n) hp2
    have hlut_le : (bMax + t + 4) * 2 ^ b + (bMax + t) ≤ 10 * bMax * B + 16 * B := by
      have h1 : bMax + t + 4 ≤ 2 * bMax + 4 := by omega
      have h2 : (bMax + t + 4) * 2 ^ b ≤ (2 * bMax + 4) * (4 * B) :=
        Nat.mul_le_mul h1 h2b
      have h3 : (2 * bMax + 4) * (4 * B) = 8 * bMax * B + 16 * B := by ring
      have h4 : bMax + t ≤ 2 * bMax := by omega
      have h5 : 2 * bMax ≤ 2 * bMax * B := Nat.le_mul_of_pos_right _ (by omega)
      linarith
    have hmod_le : (modPrimeCircuit n p).size ≤ 4490 * bMax * B + 4 * B := by
      have hbn : b * n ≤ bMax * B := Nat.mul_le_mul hb_le hn_le_B
      have hbsq : b ^ 2 ≤ bMax * B := by
        rw [sq]; exact Nat.mul_le_mul hb_le (hb_le.trans hbMax_le_B)
      have hsum_sq : (b + Nat.clog 2 n + 3) ^ 2 ≤ 9 * (bMax * B) := by
        have h1 : b + Nat.clog 2 n + 3 ≤ 3 * bMax := by omega
        calc (b + Nat.clog 2 n + 3) ^ 2 ≤ (3 * bMax) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 9 * (bMax * bMax) := by ring
          _ ≤ 9 * (bMax * B) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left bMax hbMax_le_B)
      have h6 : 6 ≤ 4 * B := by omega
      nlinarith
    have hlut_sz := hlut.trans hlut_le
    dsimp only at hlut_sz ⊢
    linarith
  have hsum_le : (∑ i : Fin h, (primePow i).size) ≤ 108020 * B ^ 2 := by
    calc _ ≤ ∑ _i : Fin h, (4500 * bMax * B + 20 * B) := Finset.sum_le_sum fun i _ => hterm i
      _ = h * (4500 * bMax * B + 20 * B) := by simp
      _ = 4500 * (h * bMax) * B + 20 * h * B := by ring
      _ ≤ 4500 * (24 * B) * B + 20 * B * B := by
        have h1 : 4500 * (h * bMax) * B ≤ 4500 * (24 * B) * B :=
          Nat.mul_le_mul_right B (Nat.mul_le_mul_left 4500 hhb_le)
        have h2 : 20 * h * B ≤ 20 * B * B :=
          Nat.mul_le_mul_right B (Nat.mul_le_mul_left 20 hh_le)
        omega
      _ = 108020 * B ^ 2 := by ring
  omega

/-- Logarithmic depth bound `O(log B)` for `okabePowCircuit n E` when `1 ≤ E`. -/
theorem depth_okabePowCircuit_le {n E : ℕ} (hE : 1 ≤ E) :
    (okabePowCircuit n E).depth ≤ 120 + 84 * Nat.clog 2 (26 * primeCutoff (n * E) + 4) := by
  unfold okabePowCircuit
  dsimp only
  set L := n * E
  set B := primeCutoff L
  have hB : 4 ≤ B := four_le_primeCutoff L
  have hB_def : B = 2 * L + 600000 := primeCutoff_eq L
  set C := Nat.clog 2 (26 * B + 4)
  have hn_le_B : n ≤ B := by
    have : n ≤ n * E := Nat.le_mul_of_pos_right n hE
    omega
  have hclogB_le : Nat.clog 2 (B + 1) ≤ C := Nat.clog_mono_right 2 (by omega)
  have hclogn_le : Nat.clog 2 n ≤ C := Nat.clog_mono_right 2 (by omega)
  have hcrt := depth_crtReconstructCircuit_le B L hB
  set primePow : Fin (primeList B).length →
      Circuit signature n (Nat.clog 2 (B + 1) + Nat.clog 2 ((primeList B).length + 1)) := fun i =>
    let p := primeAt B i
    let b := Nat.clog 2 (p + 1)
    let lut := lutCircuit b (Nat.clog 2 (B + 1) + Nat.clog 2 ((primeList B).length + 1)) fun r =>
      let y := (bsVal r ^ E) % p
      let c := crtCoeff (primorial B) p y
      let d := crtFrac (Nat.clog 2 ((primeList B).length + 1)) p c
      Fin.append (natToBits (Nat.clog 2 (B + 1)) c)
        (natToBits (Nat.clog 2 ((primeList B).length + 1)) d)
    lut.comp (modPrimeCircuit n p)
  have hcat : (concatCircuits (primeList B).length primePow).depth ≤ 56 + 50 * C := by
    refine depth_concatCircuits_le _ _ fun i => ?_
    dsimp only [primePow]
    set p := primeAt B i
    have hpB : p ≤ B := primeAt_le B i
    have hb_le : Nat.clog 2 (p + 1) ≤ Nat.clog 2 (B + 1) := Nat.clog_mono_right 2 (by omega)
    have hclog_inner : Nat.clog 2 (2 * (Nat.clog 2 (p + 1) + Nat.clog 2 n) + 5) ≤ C := by
      have h1 : Nat.clog 2 (p + 1) ≤ B + 1 :=
        hb_le.trans (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
      have h2 : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
      exact Nat.clog_mono_right 2 (by omega)
    have hlut := depth_lutCircuit_le (Nat.clog 2 (p + 1))
      (Nat.clog 2 (B + 1) + Nat.clog 2 ((primeList B).length + 1))
      (fun r =>
        let y := (bsVal r ^ E) % p
        let c := crtCoeff (primorial B) p y
        let d := crtFrac (Nat.clog 2 ((primeList B).length + 1)) p c
        Fin.append (natToBits (Nat.clog 2 (B + 1)) c)
          (natToBits (Nat.clog 2 ((primeList B).length + 1)) d))
    have hmod := depth_modPrimeCircuit_le n p
    exact (depth_comp_le_add hlut hmod).trans (by omega)
  change ((crtReconstructCircuit B L hB).comp
    (concatCircuits (primeList B).length primePow)).depth ≤ 120 + 84 * C
  exact (depth_comp_le_add hcrt hcat).trans (by omega)

end Papers.arxiv_2205_05594
