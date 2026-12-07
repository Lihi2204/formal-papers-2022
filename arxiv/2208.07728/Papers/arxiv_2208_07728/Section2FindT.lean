module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhwan Choi, Hanpil Kang, Dongjae Lim,
   "Simple deterministic O(n log n) algorithm finding a solution of Erd\H{o}s-Ginzburg-Ziv
   theorem", arXiv:2208.07728 (v2), https://arxiv.org/abs/2208.07728. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07728.Section1PrimeAndComposite
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Procedure `Find_t`, Extended Euclidean Inversion, and $\mathcal{O}(\log p)$ Complexity

This module formalizes the binary-search boundary subroutine `Find_t` (Procedure 1) and its
correctness and $\mathcal{O}(\log p)$ time complexity (Theorem 4) from Subsection 2.1 of
Seokhwan Choi, Hanpil Kang, and Dongjae Lim, *"Simple deterministic $\mathcal{O}(n \log n)$
algorithm finding a solution of Erdős-Ginzburg-Ziv theorem"* (`arXiv:2208.07728v2`,
`egz.tex`, lines 190–241).

## Main declarations

- `Papers.«arxiv-2208.07728».insert_step_subset_prefixRemainderSet`
- `Papers.«arxiv-2208.07728».exists_boundary_in_Ico`,
  `Papers.«arxiv-2208.07728».midpoint_search_dichotomy`
- `Papers.«arxiv-2208.07728».extGcd`, `Papers.«arxiv-2208.07728».extGcd_bezout`,
  `Papers.«arxiv-2208.07728».euclidSteps`, `Papers.«arxiv-2208.07728».euclidSteps_le_two_mul_log`,
  `Papers.«arxiv-2208.07728».modInv`, `Papers.«arxiv-2208.07728».modInv_eq_inv`
- `Papers.«arxiv-2208.07728».findTInitL`, `Papers.«arxiv-2208.07728».findTInitH`,
  `Papers.«arxiv-2208.07728».findTInit_bounds`
- `Papers.«arxiv-2208.07728».findTLoop`, `Papers.«arxiv-2208.07728».findT`,
  `Papers.«arxiv-2208.07728».findTSteps`, `Papers.«arxiv-2208.07728».findTTimeCost`
- `Papers.«arxiv-2208.07728».findTLoop_spec`,
  `Papers.«arxiv-2208.07728».findTLoop_steps_le_of_le_two_pow`,
  `Papers.«arxiv-2208.07728».findTLoop_steps_le_clog`
- `Papers.«arxiv-2208.07728».findT_correct`, `Papers.«arxiv-2208.07728».findTSteps_le_clog`,
  `Papers.«arxiv-2208.07728».findTSteps_le_log`, `Papers.«arxiv-2208.07728».findTTimeCost_le`,
  `Papers.«arxiv-2208.07728».nat_log_two_le_real_log_div`,
  `Papers.«arxiv-2208.07728».findTTimeCost_le_mul_log`
- `Papers.«arxiv-2208.07728».findTWorstCaseTime`,
  `Papers.«arxiv-2208.07728».findTWorstCaseTime_nonneg`,
  `Papers.«arxiv-2208.07728».findTWorstCaseTime_le`,
  `Papers.«arxiv-2208.07728».findTWorstCaseTime_isBigO`
- `Papers.«arxiv-2208.07728».findT_witness_prime_five`

## Source correspondence

- `egz.tex`, lines 190–197 ($T_i$ chain and binary search
  invariant): `insert_step_subset_prefixRemainderSet`, `exists_boundary_in_Ico`,
  `midpoint_search_dichotomy`.
- `egz.tex`, line 235 (extended Euclidean algorithm for
  $d^{-1} \bmod p$): `extGcd`, `extGcd_bezout`, `euclidSteps`, `euclidSteps_le_two_mul_log`,
  `modInv`, `modInv_eq_inv`.
- `egz.tex`, lines 200–227 (Procedure 1 `Find_t`):
  `findTInitL`, `findTInitH`, `findTLoop`, `findT`, `findTSteps`, `findTTimeCost`.
- `egz.tex`, lines 231–240 (Theorem 4):
  `findTInit_bounds`, `findTLoop_spec`, `findTLoop_steps_le_of_le_two_pow`,
  `findTLoop_steps_le_clog`, `findT_correct`, `findTSteps_le_clog`, `findTSteps_le_log`,
  `findTTimeCost_le`, `nat_log_two_le_real_log_div`, `findTTimeCost_le_mul_log`,
  `findTWorstCaseTime`, `findTWorstCaseTime_nonneg`, `findTWorstCaseTime_le`,
  `findTWorstCaseTime_isBigO`.

## Formalization notes

None. All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2208_07728

open Finset
open scoped BigOperators Pointwise

/-! ### 1. Incremental Subset Chain `T_i ⊆ S_i` and Binary Search Invariant -/

/-- If $T \subseteq S_{i-1}$ with $|T| = i - 1$ ($2 \le i \le p$) and $t \in \mathbb{Z}/p\mathbb{Z}$
satisfies $t - d_{i-1} \in T$ and $t \notin T$, then $T' = T \cup \{t\}$ satisfies
$T \subsetneq T'$, $|T'| = i$, and $T' \subseteq S_i$. -/
theorem insert_step_subset_prefixRemainderSet {p : ℕ} (b : Fin (2 * p - 1) → ℤ)
    {i : ℕ} (hi2 : 2 ≤ i) (hip : i ≤ p) {T : Finset (ZMod p)}
    (hTS : T ⊆ prefixRemainderSet p b (i - 1)) (hcard : #T = i - 1)
    {t : ZMod p} (ht_sub : t - (pairDiff p b (i - 2) : ZMod p) ∈ T) (ht_notMem : t ∉ T) :
    T ⊂ insert t T ∧ #(insert t T) = i ∧ insert t T ⊆ prefixRemainderSet p b i := by
  refine ⟨ssubset_insert ht_notMem, ?_, ?_⟩
  · rw [card_insert_of_notMem ht_notMem, hcard]
    omega
  · rw [prefixRemainderSet_succ b hi2 hip]
    intro x hx
    rcases mem_insert.mp hx with rfl | hxT
    · rw [mem_modSumset]
      refine ⟨x - (pairDiff p b (i - 2) : ZMod p), hTS ht_sub,
        (pairDiff p b (i - 2) : ZMod p), by simp, sub_add_cancel _ _⟩
    · exact subset_modSumset_pair _ _ (hTS hxT)

/-- Discrete intermediate-value property for the modified binary search: for integers $l < h$
with $(l d \bmod p) \in T$ and $(h d \bmod p) \notin T$, there exists $x \in [l, h)$ such that
$(x d \bmod p) \in T$ and $((x + 1) d \bmod p) \notin T$. -/
theorem exists_boundary_in_Ico {p : ℕ} (T : Finset (ZMod p)) (d : ZMod p) {l h : ℕ}
    (hlh : l < h) (hl : (l : ZMod p) * d ∈ T) (hh : (h : ZMod p) * d ∉ T) :
    ∃ x ∈ Finset.Ico l h, (x : ZMod p) * d ∈ T ∧ ((x + 1 : ℕ) : ZMod p) * d ∉ T := by
  obtain ⟨k, rfl⟩ : ∃ k, h = l + k := Nat.exists_eq_add_of_le hlh.le
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨l, by simp, hl, by simpa using hh⟩
    · by_cases hmid : ((l + k : ℕ) : ZMod p) * d ∈ T
      · refine ⟨l + k, mem_Ico.mpr ⟨by omega, by omega⟩, hmid, by simpa [add_assoc] using hh⟩
      · rcases ih (by omega) hmid with ⟨x, hx, hx1, hx2⟩
        refine ⟨x, mem_Ico.mpr ⟨(mem_Ico.mp hx).1, by have := (mem_Ico.mp hx).2; omega⟩, hx1, hx2⟩

/-- Midpoint reduction dichotomy for the modified binary search: for any $m \in [l, h)$ with
$(l d \bmod p) \in T$ and $(h d \bmod p) \notin T$, if $(m d \bmod p) \in T$ then $[m, h)$
contains a boundary point $x$, whereas if $(m d \bmod p) \notin T$ then $[l, m)$ contains a
boundary point $x$. -/
theorem midpoint_search_dichotomy {p : ℕ} (T : Finset (ZMod p)) (d : ZMod p) {l m h : ℕ}
    (hlm : l ≤ m) (hmh : m < h) (hl : (l : ZMod p) * d ∈ T) (hh : (h : ZMod p) * d ∉ T) :
    ((m : ZMod p) * d ∈ T →
      ∃ x ∈ Finset.Ico m h, (x : ZMod p) * d ∈ T ∧ ((x + 1 : ℕ) : ZMod p) * d ∉ T) ∧
    ((m : ZMod p) * d ∉ T →
      ∃ x ∈ Finset.Ico l m, (x : ZMod p) * d ∈ T ∧ ((x + 1 : ℕ) : ZMod p) * d ∉ T) :=
  ⟨fun hm ↦ exists_boundary_in_Ico T d hmh hm hh,
   fun hm ↦ exists_boundary_in_Ico T d (lt_of_le_of_ne hlm (fun heq ↦ hm (heq ▸ hl))) hl hm⟩

/-! ### 2. Extended Euclidean Algorithm for $d^{-1} \bmod p$ -/

/-- Extended Euclidean algorithm on `(a, b)`, returning Bézout coefficients `(x, y)` together with
the number of recursive division steps performed, so that `a * x + b * y = gcd a b`. -/
def extGcd : ℕ → ℕ → ℤ × ℤ × ℕ
  | _, 0 => (1, 0, 0)
  | a, b + 1 =>
      let r := extGcd (b + 1) (a % (b + 1))
      (r.2.1, r.1 - ((a / (b + 1) : ℕ) : ℤ) * r.2.1, r.2.2 + 1)
termination_by _ b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b)

/-- Number of recursive division steps performed by `extGcd` on `(a, b)`. -/
def euclidSteps (a b : ℕ) : ℕ :=
  (extGcd a b).2.2

private theorem extGcd_steps_of_ne_zero {a b : ℕ} (hb : b ≠ 0) :
    (extGcd a b).2.2 = (extGcd b (a % b)).2.2 + 1 := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
  rw [extGcd]

/-- The extended Euclidean algorithm `extGcd` on `(a, b)` terminates in at most
$2 \lfloor \log_2 b \rfloor + 2$ recursive steps: every two steps halve the second argument. -/
theorem euclidSteps_le_two_mul_log (a b : ℕ) :
    euclidSteps a b ≤ 2 * Nat.log 2 b + 2 := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rw [euclidSteps]
    by_cases hb : b = 0
    · subst hb
      simp [extGcd]
    · rw [extGcd_steps_of_ne_zero hb]
      set r := a % b
      have hr_lt : r < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      by_cases hr : r = 0
      · rw [hr, extGcd]
        dsimp
        omega
      · rw [extGcd_steps_of_ne_zero hr]
        set r' := b % r
        have hr'_lt : r' < r := Nat.mod_lt b (Nat.pos_of_ne_zero hr)
        by_cases hr' : r' = 0
        · rw [hr', extGcd]
          dsimp
          omega
        · have hdiv_pos : 1 ≤ b / r := Nat.div_pos (by omega) (Nat.pos_of_ne_zero hr)
          have hdiv_mod : r * (b / r) + r' = b := Nat.div_add_mod b r
          have hmul_ge : r ≤ r * (b / r) := Nat.le_mul_of_pos_right r (by omega)
          have h2r'_le : 2 * r' ≤ b := by omega
          have hpow : 2 ^ (Nat.log 2 r' + 1) ≤ b := by
            have hle := Nat.pow_log_le_self 2 hr'
            rw [pow_succ']
            omega
          have hlog : Nat.log 2 r' + 1 ≤ Nat.log 2 b :=
            Nat.le_log_of_pow_le (by decide) hpow
          have hih := ih r' (by omega) r
          rw [euclidSteps] at hih
          omega

/-- Bézout identity for `extGcd`: for all natural numbers `a` and `b`,
`a * (extGcd a b).1 + b * (extGcd a b).2.1 = gcd a b`. -/
theorem extGcd_bezout (a b : ℕ) :
    (a : ℤ) * (extGcd a b).1 + (b : ℤ) * (extGcd a b).2.1 = (Nat.gcd a b : ℤ) := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    cases b with
    | zero =>
      simp [extGcd]
    | succ b' =>
      have hr_lt : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
      have hih := ih (a % (b' + 1)) hr_lt (b' + 1)
      have hdiv_mod : (b' + 1) * (a / (b' + 1)) + a % (b' + 1) = a :=
        Nat.div_add_mod a (b' + 1)
      have ha_int : (a : ℤ) =
          ((b' + 1 : ℕ) : ℤ) * ((a / (b' + 1) : ℕ) : ℤ) + ((a % (b' + 1) : ℕ) : ℤ) := by
        exact_mod_cast hdiv_mod.symm
      rw [extGcd]
      dsimp only
      calc
        (a : ℤ) * (extGcd (b' + 1) (a % (b' + 1))).2.1 +
            ((b' + 1 : ℕ) : ℤ) *
              ((extGcd (b' + 1) (a % (b' + 1))).1 -
                ((a / (b' + 1) : ℕ) : ℤ) * (extGcd (b' + 1) (a % (b' + 1))).2.1)
          = ((b' + 1 : ℕ) : ℤ) * (extGcd (b' + 1) (a % (b' + 1))).1 +
              ((a % (b' + 1) : ℕ) : ℤ) * (extGcd (b' + 1) (a % (b' + 1))).2.1 := by
            rw [ha_int]
            ring
        _ = (Nat.gcd (b' + 1) (a % (b' + 1)) : ℤ) := hih
        _ = (Nat.gcd (a % (b' + 1)) (b' + 1) : ℤ) := by rw [Nat.gcd_comm]
        _ = (Nat.gcd (b' + 1) a : ℤ) := by rw [← Nat.gcd_rec (b' + 1) a]
        _ = (Nat.gcd a (b' + 1) : ℤ) := by rw [Nat.gcd_comm]

/-- Modular inverse of $d \in \mathbb{Z}/p\mathbb{Z}$ computed via Bézout's coefficient from
`extGcd d.val p`. -/
def modInv (p : ℕ) (d : ZMod p) : ZMod p :=
  ((extGcd d.val p).1 : ZMod p)

/-- For a prime $p$ and nonzero $d \in \mathbb{Z}/p\mathbb{Z}$, the extended Euclidean modular
inverse `modInv p d` equals $d^{-1}$ in the field $\mathbb{Z}/p\mathbb{Z}$. -/
theorem modInv_eq_inv {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) :
    modInv p d = d⁻¹ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hval_lt : d.val < p := ZMod.val_lt d
  have hval_ne : d.val ≠ 0 := by
    intro h0
    apply hd
    rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero]
  have hndvd : ¬ p ∣ d.val := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hval_ne) hval_lt
  have hcop : Nat.Coprime d.val p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hbez := extGcd_bezout d.val p
  have hbez_mod := congrArg (Int.cast : ℤ → ZMod p) hbez
  rw [hcop.gcd_eq_one] at hbez_mod
  simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, CharP.cast_eq_zero, zero_mul, add_zero] at hbez_mod
  have hmul : d * modInv p d = 1 := hbez_mod
  calc
    modInv p d = (d⁻¹ * d) * modInv p d := by rw [inv_mul_cancel₀ hd, one_mul]
    _ = d⁻¹ * (d * modInv p d) := by rw [mul_assoc]
    _ = d⁻¹ := by rw [hmul, mul_one]

/-! ### 3. Procedure `Find_t` -/

/-- Initial lower index $l = (u \cdot d^{-1}) \bmod p$ of `Find_t`, using the extended Euclidean
inverse `modInv p d`. -/
def findTInitL (p : ℕ) (d u : ZMod p) : ℕ :=
  (u * modInv p d).val

/-- Initial upper index $h = p + ((v \cdot d^{-1}) \bmod p)$ of `Find_t`, using the extended
Euclidean inverse `modInv p d`. -/
def findTInitH (p : ℕ) (d v : ZMod p) : ℕ :=
  p + (v * modInv p d).val

/-- Initialization invariant of `Find_t`: $0 \le l < p \le h < 2p$, $l d \bmod p = u$, and
$h d \bmod p = v$. -/
theorem findTInit_bounds {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) (u v : ZMod p) :
    findTInitL p d u < p ∧
      p ≤ findTInitH p d v ∧
      findTInitH p d v < 2 * p ∧
      (findTInitL p d u : ZMod p) * d = u ∧
      (findTInitH p d v : ZMod p) * d = v := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hl : findTInitL p d u < p := ZMod.val_lt (u * modInv p d)
  have hv : (v * modInv p d).val < p := ZMod.val_lt (v * modInv p d)
  refine ⟨hl, Nat.le_add_right p _, by dsimp [findTInitH]; omega, ?_, ?_⟩
  · dsimp [findTInitL]
    rw [ZMod.natCast_zmod_val, modInv_eq_inv hd, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  · dsimp [findTInitH]
    rw [Nat.cast_add, CharP.cast_eq_zero, zero_add, ZMod.natCast_zmod_val, modInv_eq_inv hd,
      mul_assoc, inv_mul_cancel₀ hd, mul_one]

/-- The binary search while-loop of `Find_t`, returning the final pair `(l, h)` together with the
number of loop iterations executed. -/
def findTLoop (p : ℕ) (T : Finset (ZMod p)) (d : ZMod p) (l h : ℕ) : ℕ × ℕ × ℕ :=
  if _ : h ≤ l + 1 then
    (l, h, 0)
  else
    let m := (l + h) / 2
    if ((m : ZMod p) * d) ∈ T then
      let res := findTLoop p T d m h
      (res.1, res.2.1, res.2.2 + 1)
    else
      let res := findTLoop p T d l m
      (res.1, res.2.1, res.2.2 + 1)
termination_by h - l
decreasing_by
  · omega
  · omega

/-- Procedure `Find_t`: given prime $p$, subset $T \subseteq \mathbb{Z}/p\mathbb{Z}$, nonzero
step $d \in \mathbb{Z}/p\mathbb{Z}$, and elements $u \in T$, $v \notin T$, performs modified
binary search to return $t \in \mathbb{Z}/p\mathbb{Z}$ with $t - d \in T$ and $t \notin T$. -/
def findT (p : ℕ) (T : Finset (ZMod p)) (d u v : ZMod p) : ZMod p :=
  (((findTLoop p T d (findTInitL p d u) (findTInitH p d v)).2.1 : ℕ) : ZMod p) * d

/-- Number of while-loop iterations executed by `Find_t`. -/
def findTSteps (p : ℕ) (T : Finset (ZMod p)) (d u v : ZMod p) : ℕ :=
  (findTLoop p T d (findTInitL p d u) (findTInitH p d v)).2.2

/-- Total operation count of `Find_t`, combining the extended Euclidean steps for $d^{-1} \bmod p$,
the binary-search loop iterations, and the constant initialization/return overhead. -/
def findTTimeCost (p : ℕ) (T : Finset (ZMod p)) (d u v : ZMod p) : ℕ :=
  euclidSteps d.val p + findTSteps p T d u v + 1

/-! ### 4. Correctness and $\mathcal{O}(\log p)$ Complexity of `Find_t` -/

/-- Loop invariant and postcondition of the while loop in `Find_t`: if $l < h$,
$(l d \bmod p) \in T$, and $(h d \bmod p) \notin T$, then upon termination $l' + 1 = h'$,
$(l' d \bmod p) \in T$, and $(h' d \bmod p) \notin T$. -/
theorem findTLoop_spec {p : ℕ} (T : Finset (ZMod p)) (d : ZMod p) (l h : ℕ)
    (hlh : l < h) (hl : (l : ZMod p) * d ∈ T) (hh : (h : ZMod p) * d ∉ T) :
    (findTLoop p T d l h).1 + 1 = (findTLoop p T d l h).2.1 ∧
      (((findTLoop p T d l h).1 : ℕ) : ZMod p) * d ∈ T ∧
      (((findTLoop p T d l h).2.1 : ℕ) : ZMod p) * d ∉ T := by
  induction h_diff : h - l using Nat.strong_induction_on generalizing l h with
  | ind k ih =>
    rw [findTLoop]
    by_cases hle : h ≤ l + 1
    · have heq : l + 1 = h := by omega
      simp only [hle, ↓reduceDIte]
      exact ⟨heq, hl, hh⟩
    · simp only [hle, ↓reduceDIte]
      set m := (l + h) / 2
      have hlm : l < m := by omega
      have hmh : m < h := by omega
      by_cases hm : ((m : ZMod p) * d) ∈ T
      · simp only [hm, ↓reduceIte]
        exact ih (h - m) (by omega) m h hmh hm hh rfl
      · simp only [hm, ↓reduceIte]
        exact ih (m - l) (by omega) l m hlm hl hm rfl

/-- Interval-halving step bound for `findTLoop`: if $0 < h - l \le 2^k$, then the while loop
terminates in at most $k$ iterations. -/
theorem findTLoop_steps_le_of_le_two_pow {p : ℕ} (T : Finset (ZMod p)) (d : ZMod p) :
    ∀ (k l h : ℕ), l < h → h - l ≤ 2 ^ k → (findTLoop p T d l h).2.2 ≤ k
  | 0, l, h, hlh, hpow => by
    rw [findTLoop]
    have hle : h ≤ l + 1 := by
      rw [pow_zero] at hpow
      omega
    simp [hle]
  | k + 1, l, h, hlh, hpow => by
    rw [findTLoop]
    by_cases hle : h ≤ l + 1
    · simp [hle]
    · simp only [hle, ↓reduceDIte]
      set m := (l + h) / 2
      have hlm : l < m := by omega
      have hmh : m < h := by omega
      have hpow_succ : h - l ≤ 2 * 2 ^ k := by
        simpa [pow_succ'] using hpow
      have h_right : h - m ≤ 2 ^ k := by omega
      have h_left : m - l ≤ 2 ^ k := by omega
      by_cases hm : ((m : ZMod p) * d) ∈ T
      · simp only [hm, ↓reduceIte]
        have hrec := findTLoop_steps_le_of_le_two_pow T d k m h hmh h_right
        omega
      · simp only [hm, ↓reduceIte]
        have hrec := findTLoop_steps_le_of_le_two_pow T d k l m hlm h_left
        omega

/-- The while loop of `Find_t` terminates in at most $\lceil \log_2(h - l) \rceil$ steps. -/
theorem findTLoop_steps_le_clog {p : ℕ} (T : Finset (ZMod p)) (d : ZMod p) (l h : ℕ)
    (hlh : l < h) :
    (findTLoop p T d l h).2.2 ≤ Nat.clog 2 (h - l) :=
  findTLoop_steps_le_of_le_two_pow T d (Nat.clog 2 (h - l)) l h hlh
    (Nat.le_pow_clog (by decide) (h - l))

/-- Correctness and loop-count bound of `Find_t`: for prime $p$, subset
$T \subseteq \mathbb{Z}/p\mathbb{Z}$, nonzero $d \in \mathbb{Z}/p\mathbb{Z}$, $u \in T$, and
$v \notin T$, `findT p T d u v` satisfies `findT p T d u v - d ∈ T` and `findT p T d u v ∉ T`
in at most $\lceil \log_2(2p) \rceil$ loop iterations. -/
theorem findT_correct {p : ℕ} [Fact p.Prime] (T : Finset (ZMod p)) {d u v : ZMod p}
    (hd : d ≠ 0) (hu : u ∈ T) (hv : v ∉ T) :
    findT p T d u v - d ∈ T ∧
      findT p T d u v ∉ T ∧
      findTSteps p T d u v ≤ Nat.clog 2 (2 * p) := by
  rcases findTInit_bounds hd u v with ⟨hl_lt, hp_le, hh_lt, hl_eq, hh_eq⟩
  have hlh : findTInitL p d u < findTInitH p d v := lt_of_lt_of_le hl_lt hp_le
  have hlT : (findTInitL p d u : ZMod p) * d ∈ T := hl_eq.symm ▸ hu
  have hhT : (findTInitH p d v : ZMod p) * d ∉ T := hh_eq.symm ▸ hv
  rcases findTLoop_spec T d (findTInitL p d u) (findTInitH p d v) hlh hlT hhT with
    ⟨hstep, hl_out, hh_out⟩
  refine ⟨?_, hh_out, ?_⟩
  · dsimp [findT]
    rw [← hstep, Nat.cast_add, Nat.cast_one]
    have hring :
        ((((findTLoop p T d (findTInitL p d u) (findTInitH p d v)).1 : ℕ) : ZMod p) + 1) * d - d =
          (((findTLoop p T d (findTInitL p d u) (findTInitH p d v)).1 : ℕ) : ZMod p) * d := by
      ring
    rw [hring]
    exact hl_out
  · dsimp [findTSteps]
    calc
      (findTLoop p T d (findTInitL p d u) (findTInitH p d v)).2.2
        ≤ Nat.clog 2 (findTInitH p d v - findTInitL p d u) :=
          findTLoop_steps_le_clog T d _ _ hlh
      _ ≤ Nat.clog 2 (2 * p) :=
          Nat.clog_mono_right 2 (by omega)

/-- The binary-search loop of `Find_t` executes at most $\lceil \log_2(2p) \rceil$ iterations. -/
theorem findTSteps_le_clog {p : ℕ} [Fact p.Prime] (T : Finset (ZMod p)) {d u v : ZMod p}
    (hd : d ≠ 0) (hu : u ∈ T) (hv : v ∉ T) :
    findTSteps p T d u v ≤ Nat.clog 2 (2 * p) :=
  (findT_correct T hd hu hv).2.2

/-- The binary-search loop of `Find_t` executes at most $\lfloor \log_2 p \rfloor + 2$
iterations. -/
theorem findTSteps_le_log {p : ℕ} [Fact p.Prime] (T : Finset (ZMod p)) {d : ZMod p}
    (hd : d ≠ 0) (u v : ZMod p) :
    findTSteps p T d u v ≤ Nat.log 2 p + 2 := by
  rcases findTInit_bounds hd u v with ⟨hl_lt, hp_le, hh_lt, _⟩
  have hlh : findTInitL p d u < findTInitH p d v := lt_of_lt_of_le hl_lt hp_le
  have h2p : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hdiff_le : findTInitH p d v - findTInitL p d u ≤ 2 ^ (Nat.log 2 p + 2) := by
    have : 2 ^ (Nat.log 2 p + 2) = 2 * 2 ^ (Nat.log 2 p + 1) := by ring
    omega
  exact findTLoop_steps_le_of_le_two_pow T d (Nat.log 2 p + 2) _ _ hlh hdiff_le

/-- Total operation bound for `Find_t`: extended Euclidean inversion plus binary search uses at
most $3 \lfloor \log_2 p \rfloor + 5$ elementary steps. -/
theorem findTTimeCost_le {p : ℕ} [Fact p.Prime] (T : Finset (ZMod p)) {d : ZMod p}
    (hd : d ≠ 0) (u v : ZMod p) :
    findTTimeCost p T d u v ≤ 3 * Nat.log 2 p + 5 := by
  have heuc : euclidSteps d.val p ≤ 2 * Nat.log 2 p + 2 := euclidSteps_le_two_mul_log d.val p
  have hloop : findTSteps p T d u v ≤ Nat.log 2 p + 2 := findTSteps_le_log T hd u v
  dsimp [findTTimeCost]
  omega

/-- For every positive natural number $n \ge 1$, the integer base-$2$ logarithm satisfies
$\lfloor \log_2 n \rfloor \le \ln n / \ln 2$. -/
theorem nat_log_two_le_real_log_div {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2_pos]
  have hpow_nat : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow_real : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow_nat
  have hlog_le : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow_real
  rwa [Real.log_pow] at hlog_le

/-- Real-valued logarithmic bound on the total running time of `Find_t`: for every prime $p$ and
nonzero $d \in \mathbb{Z}/p\mathbb{Z}$, `findTTimeCost p T d u v ≤ (8 / Real.log 2) * Real.log p`.
-/
theorem findTTimeCost_le_mul_log {p : ℕ} [Fact p.Prime] (T : Finset (ZMod p)) {d : ZMod p}
    (hd : d ≠ 0) (u v : ZMod p) :
    (findTTimeCost p T d u v : ℝ) ≤ (8 / Real.log 2) * Real.log (p : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlog_ge : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by simpa using hp2)
  have hcost_nat : findTTimeCost p T d u v ≤ 8 * Nat.log 2 p := by
    have hle := findTTimeCost_le T hd u v
    omega
  have hcost_real : (findTTimeCost p T d u v : ℝ) ≤ 8 * (Nat.log 2 p : ℝ) := by
    exact_mod_cast hcost_nat
  have hlog_real : (Nat.log 2 p : ℝ) ≤ Real.log (p : ℝ) / Real.log 2 :=
    nat_log_two_le_real_log_div (by omega)
  calc
    (findTTimeCost p T d u v : ℝ) ≤ 8 * (Nat.log 2 p : ℝ) := hcost_real
    _ ≤ 8 * (Real.log (p : ℝ) / Real.log 2) := by linarith
    _ = (8 / Real.log 2) * Real.log (p : ℝ) := by ring

/-- Worst-case running time of `Find_t` over all valid prime-modulus inputs $(T, d, u, v)$ with
$d \ne 0$, $u \in T$, and $v \notin T$, set to $0$ on non-prime inputs. -/
noncomputable def findTWorstCaseTime (p : ℕ) : ℝ :=
  if p.Prime then
    sSup { c : ℝ | ∃ (T : Finset (ZMod p)) (d u v : ZMod p),
      d ≠ 0 ∧ u ∈ T ∧ v ∉ T ∧ c = (findTTimeCost p T d u v : ℝ) }
  else 0

/-- The worst-case running time of `Find_t` is nonnegative for every $p \in \mathbb{N}$. -/
theorem findTWorstCaseTime_nonneg (p : ℕ) : 0 ≤ findTWorstCaseTime p := by
  dsimp [findTWorstCaseTime]
  split_ifs with hp
  · apply Real.sSup_nonneg
    rintro c ⟨T, d, u, v, -, -, -, rfl⟩
    exact Nat.cast_nonneg _
  · exact le_rfl

/-- Explicit $\mathcal{O}(\log p)$ upper bound on the worst-case running time of `Find_t` for
every prime $p$. -/
theorem findTWorstCaseTime_le {p : ℕ} (hp : p.Prime) :
    findTWorstCaseTime p ≤ (8 / Real.log 2) * Real.log (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp [findTWorstCaseTime]
  simp only [hp, ↓reduceIte]
  apply csSup_le
  · have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
    refine ⟨(findTTimeCost p {0} 1 0 1 : ℝ), {0}, 1, 0, 1,
      h10, by simp, by simp, rfl⟩
  · rintro c ⟨T, d, u, v, hd, -, -, rfl⟩
    exact findTTimeCost_le_mul_log T hd u v

/-- Asymptotic $\mathcal{O}(\log p)$ time complexity of `Find_t`. -/
theorem findTWorstCaseTime_isBigO :
    findTWorstCaseTime =O[Filter.atTop] (fun p : ℕ ↦ Real.log (p : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (8 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with p hp2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ p)
  rw [Real.norm_of_nonneg (findTWorstCaseTime_nonneg p), Real.norm_of_nonneg hlogp_nonneg]
  by_cases hp : p.Prime
  · exact findTWorstCaseTime_le hp
  · dsimp [findTWorstCaseTime]
    simp only [hp, ↓reduceIte]
    positivity

/-- Concrete non-vacuity witness for `Find_t` on $p = 5$, $T = \{1\}$, $d = 3$, $u = 1$, $v = 0$.
-/
theorem findT_witness_prime_five :
    findT 5 {1} 3 1 0 = 4 ∧
      (4 : ZMod 5) - 3 ∈ ({1} : Finset (ZMod 5)) ∧
      (4 : ZMod 5) ∉ ({1} : Finset (ZMod 5)) := by
  decide +kernel

end Papers.arxiv_2208_07728
