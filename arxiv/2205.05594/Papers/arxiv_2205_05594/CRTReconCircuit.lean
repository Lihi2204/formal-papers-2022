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
public import CslibFrontier.Computability.Circuit.Boolean.Modular.Multiply
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.NumberTheory.Primorial
public import Papers.arxiv_2205_05594.BarrettCircuit
public import Papers.arxiv_2205_05594.CircuitArithmetic
public import Papers.arxiv_2205_05594.CircuitCombinators
import CslibFrontier.Computability.Circuit.Boolean.Simps
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delay Encryption by Cubing: Chebyshev Prime Cutoff, Residue Reduction, and CRT Reconstruction

Low-depth fan-in-2 Boolean circuits for residue reduction modulo fixed primes (`modPrimeCircuit`)
and exact pure-`ℕ` Chinese Remainder Theorem reconstruction (`crtReconstructCircuit`), backed by
unconditional Chebyshev prime-counting bounds (`Mathlib.NumberTheory.Chebyshev`). These power
both Beame et al.'s `O(log n + log k)`-depth iterated multiplication and
Okabe/Hamano powering in Section 4.5 of Ivo Maffei and A. W. Roscoe,
*Delay Encryption by Cubing* (`arXiv:2205.05594`, `main.tex`,
lines 797–805).

## Main definitions

* `Papers.arxiv_2205_05594.concatCircuits`: zero-overhead concatenation of `k` `w`-bit circuits
  matching `packWords`.
* `Papers.arxiv_2205_05594.primeCutoff`: explicit linear prime bound `B = 2 * L + 600000`
  satisfying `2 ^ L < primorial B < 2 ^ (2 * B)`.
* `Papers.arxiv_2205_05594.crtReconstructCircuit`: exact `O(log B)`-depth, `O(B^2)`-size
  integer CRT reconstruction circuit from pre-scaled residues `(c_i, d_i)`.
* `Papers.arxiv_2205_05594.modPrimeCircuit`: `O(log n + log p)`-depth reduction modulo a fixed
  prime `p`.
-/

public section

namespace Papers.arxiv_2205_05594

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Parallel Concatenation Combinator Matching `packWords` -/

/-- Concatenate `k` circuits of common input width `n` and output width `w` into a single circuit
of output width `k * w` whose evaluation is `packWords (fun i => (cs i).eval ...)`, with exact
additive size and zero depth overhead. -/
def concatCircuits {n w : ℕ} : (k : ℕ) → (Fin k → Circuit signature n w) →
    Circuit signature n (k * w)
  | 0, _ => Circuit.wiring signature fun i => Fin.elim0 (by simpa using i)
  | k + 1, cs =>
    (Circuit.wiring signature fun j : Fin ((k + 1) * w) =>
        if hj : j.val < k * w then Fin.castAdd w ⟨j.val, hj⟩
        else Fin.natAdd (k * w) ⟨j.val - k * w, by
          have hlt : j.val < k * w + w := by simpa [Nat.succ_mul] using j.isLt
          omega⟩).comp
      ((concatCircuits k (fun i => cs i.castSucc)).append (cs (Fin.last k)))

theorem eval_concatCircuits {n w : ℕ} (k : ℕ) (cs : Fin k → Circuit signature n w)
    (x : BitString n) :
    (concatCircuits k cs).eval interpretation x =
      packWords (fun i => (cs i).eval interpretation x) := by
  induction k with
  | zero =>
    funext j
    exact Fin.elim0 (by simpa using j)
  | succ k ih =>
    funext j
    have hw : 0 < w := Nat.pos_of_ne_zero (by
      intro h0; subst h0; exact absurd j.isLt (by simp))
    change ((Circuit.wiring signature fun j : Fin ((k + 1) * w) =>
        if hj : j.val < k * w then Fin.castAdd w ⟨j.val, hj⟩
        else Fin.natAdd (k * w) ⟨j.val - k * w, by
          have hlt : j.val < k * w + w := by simpa [Nat.succ_mul] using j.isLt
          omega⟩).comp
      ((concatCircuits k (fun i => cs i.castSucc)).append (cs (Fin.last k)))).eval
      interpretation x j = packWords (fun i => (cs i).eval interpretation x) j
    rw [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, Circuit.eval_append, ih]
    by_cases hj : j.val < k * w
    · simp only [hj, ↓reduceDIte, Fin.append_left]
      rw [packWords_apply _ _ hw, packWords_apply _ _ hw]
      rfl
    · simp only [hj, ↓reduceDIte, Fin.append_right]
      have hlt : j.val < (k + 1) * w := j.isLt
      have hdiv : j.val / w = k := by
        have h1 : k ≤ j.val / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
        have h2 : j.val / w < k + 1 := (Nat.div_lt_iff_lt_mul hw).mpr hlt
        omega
      have hmod : j.val % w = j.val - k * w := by
        have hdm := Nat.div_add_mod j.val w
        rw [hdiv, mul_comm] at hdm
        omega
      rw [packWords_apply _ _ hw]
      have hidx : (⟨j.val / w, (Nat.div_lt_iff_lt_mul hw).mpr j.isLt⟩ : Fin (k + 1)) =
          Fin.last k := Fin.ext hdiv
      have hkw : (k + 1) * w = k * w + w := by ring
      have hbit : (⟨j.val % w, Nat.mod_lt _ hw⟩ : Fin w) =
          ⟨j.val - k * w, by omega⟩ := Fin.ext hmod
      rw [hidx, hbit]

theorem size_concatCircuits {n w : ℕ} (k : ℕ) (cs : Fin k → Circuit signature n w) :
    (concatCircuits k cs).size = ∑ i : Fin k, (cs i).size := by
  induction k with
  | zero => simp [concatCircuits]
  | succ k ih =>
    change ((Circuit.wiring signature _).comp
      ((concatCircuits k (fun i => cs i.castSucc)).append (cs (Fin.last k)))).size = _
    rw [Circuit.size_comp, Circuit.size_wiring, Nat.add_zero, Circuit.size_append, ih,
      Fin.sum_univ_castSucc]

theorem depth_concatCircuits_le {n w D : ℕ} (k : ℕ) (cs : Fin k → Circuit signature n w)
    (hD : ∀ i, (cs i).depth ≤ D) :
    (concatCircuits k cs).depth ≤ D := by
  induction k with
  | zero => simp [concatCircuits]
  | succ k ih =>
    have hih := ih (fun i => cs i.castSucc) (fun i => hD _)
    have hlast := hD (Fin.last k)
    change ((Circuit.wiring signature _).comp
      ((concatCircuits k (fun i => cs i.castSucc)).append (cs (Fin.last k)))).depth ≤ D
    refine (depth_comp_le_add (Circuit.depth_wiring _).le
      (depth_append_le_max hih hlast)).trans (by omega)

/-! ### Chebyshev Prime Cutoff and Prime-Counting Bounds -/

/-- Explicit linear prime cutoff `B = 2 * L + 600000` guaranteeing `2 ^ L < primorial B`
unconditionally via `Mathlib.NumberTheory.Chebyshev`. -/
def primeCutoff (L : ℕ) : ℕ :=
  2 * L + 600000

theorem primeCutoff_eq (L : ℕ) : primeCutoff L = 2 * L + 600000 := by
  unfold primeCutoff; rfl

theorem four_le_primeCutoff (L : ℕ) : 4 ≤ primeCutoff L := by
  rw [primeCutoff_eq]; omega

/-- For every `L`, `2 ^ L < primorial (primeCutoff L)`. -/
theorem two_pow_lt_primorial_primeCutoff (L : ℕ) :
    2 ^ L < primorial (primeCutoff L) := by
  set B := primeCutoff L
  have hB_ge : 600000 ≤ B := by simp only [B, primeCutoff]; omega
  have hB_geR : (600000 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have htheta := Chebyshev.theta_ge B
  rw [Chebyshev.theta_eq_log_primorial (B : ℝ), Nat.floor_natCast] at htheta
  set u := Real.sqrt (Real.sqrt (B : ℝ))
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = Real.sqrt (B : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu_fourth : u ^ 4 = (B : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (B : ℝ)) ^ 2 := by rw [hu_sq]
      _ = (B : ℝ) := Real.sq_sqrt hB_pos.le
  have hu_ge : (27 : ℝ) ≤ u := by
    have h1 : (729 : ℝ) ≤ Real.sqrt (B : ℝ) := by
      have h531 : (729 : ℝ) ^ 2 ≤ (B : ℝ) := by linarith
      calc (729 : ℝ) = Real.sqrt ((729 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (B : ℝ) := Real.sqrt_le_sqrt h531
    calc (27 : ℝ) = Real.sqrt ((27 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (Real.sqrt (B : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have hu_pos : 0 < u := by linarith
  have hlogB : Real.log (B : ℝ) ≤ 4 * u := by
    have h1 : Real.log (B : ℝ) = 4 * Real.log u := by
      rw [← hu_fourth, Real.log_pow]
      norm_num
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hlogB1 : Real.log ((B : ℝ) + 1) ≤ 1 + 4 * u := by
    have hle : (B : ℝ) + 1 ≤ 2 * (B : ℝ) := by linarith
    have h1 : Real.log ((B : ℝ) + 1) ≤ Real.log (2 * (B : ℝ)) :=
      Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) hB_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    linarith
  have herr : Real.log ((B : ℝ) + 1) + 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) ≤
      (1 / 3 : ℝ) * (B : ℝ) := by
    have hterm : 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) ≤ 8 * u ^ 3 := by
      calc 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ)
          = 2 * u ^ 2 * Real.log (B : ℝ) := by rw [hu_sq]
        _ ≤ 2 * u ^ 2 * (4 * u) := mul_le_mul_of_nonneg_left hlogB (by positivity)
        _ = 8 * u ^ 3 := by ring
    have h4u : 4 * u + 1 ≤ u ^ 3 := by
      have hsq : (27 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu_ge 2
      have hcube : 27 ^ 2 * u ≤ u ^ 3 := by
        calc 27 ^ 2 * u ≤ u ^ 2 * u := mul_le_mul_of_nonneg_right hsq hu_nn
          _ = u ^ 3 := by ring
      linarith
    have h9 : 8 * u ^ 3 + 4 * u + 1 ≤ 9 * u ^ 3 := by linarith
    have hdiv : 9 * u ^ 3 ≤ (1 / 3 : ℝ) * u ^ 4 := by
      have h27 : 27 * u ^ 3 ≤ u ^ 4 := by
        calc 27 * u ^ 3 ≤ u * u ^ 3 := mul_le_mul_of_nonneg_right hu_ge (pow_nonneg hu_nn 3)
          _ = u ^ 4 := by ring
      linarith
    calc Real.log ((B : ℝ) + 1) + 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ)
        ≤ (1 + 4 * u) + 8 * u ^ 3 := add_le_add hlogB1 hterm
      _ ≤ 9 * u ^ 3 := by linarith
      _ ≤ (1 / 3 : ℝ) * u ^ 4 := hdiv
      _ = (1 / 3 : ℝ) * (B : ℝ) := by rw [hu_fourth]
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hL_lt : (L : ℝ) * Real.log 2 < Real.log ((primorial B : ℕ) : ℝ) := by
    have hB_half : (L : ℝ) + 1 ≤ (B : ℝ) / 2 := by
      have : 2 * (L + 1) ≤ B := by simp only [B, primeCutoff]; omega
      have hcast : (2 * (L + 1) : ℝ) ≤ (B : ℝ) := by exact_mod_cast this
      linarith
    have hcoef : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 := by linarith
    have hB_mul : (1 / 3 : ℝ) * (B : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 * (B : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef hB_pos.le
    have h1 : (B : ℝ) / 2 * Real.log 2 ≤ Real.log ((primorial B : ℕ) : ℝ) := by linarith
    have h2 : ((L : ℝ) + 1) * Real.log 2 ≤ (B : ℝ) / 2 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hB_half hlog2_pos.le
    linarith
  have hlog_pow : Real.log (((2 ^ L : ℕ) : ℝ)) = (L : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  rw [← hlog_pow] at hL_lt
  have hlt_real : ((2 ^ L : ℕ) : ℝ) < ((primorial B : ℕ) : ℝ) := by
    by_contra hge
    push Not at hge
    have hmono := Real.log_le_log (by exact_mod_cast (primorial_pos B)) hge
    linarith
  exact_mod_cast hlt_real

/-- Upper bound `primorial B < 2 ^ (2 * B)` for `B ≥ 1`. -/
theorem primorial_lt_two_pow_two_mul {B : ℕ} (hB : 1 ≤ B) :
    primorial B < 2 ^ (2 * B) := by
  have h1 := primorial_lt_four_pow B (by omega)
  have h4 : 4 ^ B = 2 ^ (2 * B) := by rw [pow_mul]; norm_num
  rwa [h4] at h1

/-- Unconditional Chebyshev prime-counting product bound:
`(Nat.primesLE B).card * Nat.clog 2 (B + 1) ≤ 24 * B` for every `B ≥ 4`. -/
theorem card_primesLE_mul_clog_le {B : ℕ} (hB : 4 ≤ B) :
    (Nat.primesLE B).card * Nat.clog 2 (B + 1) ≤ 24 * B := by
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hpi := Chebyshev.pi_le_log4_mul_div hB1
  rw [Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting B] at hpi
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos hB1
  have hsqrt_pos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hB_pos
  have hlog_sqrt : Real.log (Real.sqrt (B : ℝ)) = Real.log (B : ℝ) / 2 :=
    Real.log_sqrt hB_pos.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hpi_mul : ((Nat.primesLE B).card : ℝ) * Real.log (B : ℝ) ≤ 6 * (B : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hpi hlogB_pos.le
    have hterm1 : Real.log 4 * (B : ℝ) / Real.log (Real.sqrt (B : ℝ)) * Real.log (B : ℝ) =
        4 * Real.log 2 * (B : ℝ) := by
      rw [hlog_sqrt, hlog4]
      field_simp [hlogB_pos.ne']
      ring
    have hterm2 : Real.sqrt (B : ℝ) * Real.log (B : ℝ) ≤ 2 * (B : ℝ) := by
      have h1 : Real.log (Real.sqrt (B : ℝ)) ≤ Real.sqrt (B : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsqrt_pos
      have h2 : Real.log (B : ℝ) ≤ 2 * Real.sqrt (B : ℝ) := by linarith
      calc Real.sqrt (B : ℝ) * Real.log (B : ℝ)
          ≤ Real.sqrt (B : ℝ) * (2 * Real.sqrt (B : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hsqrt_pos.le
        _ = 2 * (Real.sqrt (B : ℝ)) ^ 2 := by ring
        _ = 2 * (B : ℝ) := by rw [Real.sq_sqrt hB_pos.le]
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h4log2 : 4 * Real.log 2 * (B : ℝ) ≤ 4 * (B : ℝ) := by
      have : 4 * Real.log 2 ≤ 4 := by linarith
      exact mul_le_mul_of_nonneg_right this hB_pos.le
    rw [add_mul, hterm1] at hmul
    linarith
  have hclog : (Nat.clog 2 (B + 1) : ℝ) ≤ 4 * Real.log (B : ℝ) := by
    have h1 := clog_add_one_le_two_logb (by omega : 2 ≤ B)
    rw [Real.logb] at h1
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hdiv : 2 * (Real.log (B : ℝ) / Real.log 2) ≤ 4 * Real.log (B : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      have : 2 * Real.log (B : ℝ) ≤ 4 * Real.log (B : ℝ) * Real.log 2 := by
        calc 2 * Real.log (B : ℝ) = 4 * Real.log (B : ℝ) * (1 / 2) := by ring
          _ ≤ 4 * Real.log (B : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hlog2_gt.le (by positivity)
      linarith
    linarith
  have hprod : ((Nat.primesLE B).card : ℝ) * (Nat.clog 2 (B + 1) : ℝ) ≤ 24 * (B : ℝ) := by
    calc ((Nat.primesLE B).card : ℝ) * (Nat.clog 2 (B + 1) : ℝ)
        ≤ ((Nat.primesLE B).card : ℝ) * (4 * Real.log (B : ℝ)) :=
          mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg _)
      _ = 4 * (((Nat.primesLE B).card : ℝ) * Real.log (B : ℝ)) := by ring
      _ ≤ 4 * (6 * (B : ℝ)) := mul_le_mul_of_nonneg_left hpi_mul (by norm_num)
      _ = 24 * (B : ℝ) := by ring
  exact_mod_cast hprod

/-! ### Ordered Prime List and Pure-`ℕ` CRT Reconstruction -/

/-- Sorted list of all primes `≤ B`. -/
def primeList (B : ℕ) : List ℕ :=
  (Nat.primesLE B).sort (· ≤ ·)

theorem primeList_length (B : ℕ) : (primeList B).length = (Nat.primesLE B).card := by
  simp [primeList]

/-- The `i`-th prime `≤ B` in ascending order. -/
def primeAt (B : ℕ) (i : Fin (primeList B).length) : ℕ :=
  (primeList B)[i]

theorem primeAt_mem (B : ℕ) (i : Fin (primeList B).length) :
    primeAt B i ∈ Nat.primesLE B := by
  have hmem : primeAt B i ∈ primeList B := List.getElem_mem i.isLt
  exact (Finset.mem_sort (· ≤ ·)).mp hmem

theorem primeAt_prime (B : ℕ) (i : Fin (primeList B).length) : (primeAt B i).Prime :=
  Nat.prime_of_mem_primesLE (primeAt_mem B i)

theorem primeAt_le (B : ℕ) (i : Fin (primeList B).length) : primeAt B i ≤ B :=
  Nat.le_of_mem_primesLE (primeAt_mem B i)

theorem primeAt_two_le (B : ℕ) (i : Fin (primeList B).length) : 2 ≤ primeAt B i :=
  (primeAt_prime B i).two_le

theorem primeAt_injective (B : ℕ) : Function.Injective (primeAt B) := by
  intro i j hij
  have hnd : (primeList B).Nodup := Finset.sort_nodup _ _
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)

theorem primeAt_coprime {B : ℕ} {i j : Fin (primeList B).length} (hij : i ≠ j) :
    Nat.Coprime (primeAt B i) (primeAt B j) :=
  (Nat.coprime_primes (primeAt_prime B i) (primeAt_prime B j)).mpr
    (fun h => hij (primeAt_injective B h))

theorem prod_primeAt (B : ℕ) :
    (∏ i : Fin (primeList B).length, primeAt B i) = primorial B := by
  rw [primorial_eq_prod_primesLE]
  refine Finset.prod_bij (fun i _ => primeAt B i) (fun i _ => primeAt_mem B i)
    (fun _ _ _ _ h => primeAt_injective B h) ?_ (fun _ _ => rfl)
  intro p hp
  have hmem : p ∈ primeList B := (Finset.mem_sort (· ≤ ·)).mpr hp
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, rfl⟩
  exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩

theorem two_le_primeList_length {B : ℕ} (hB : 4 ≤ B) : 2 ≤ (primeList B).length := by
  rw [primeList_length]
  have hsub : ({2, 3} : Finset ℕ) ⊆ Nat.primesLE B := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
    · exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_three⟩
  have hcard := Finset.card_le_card hsub
  simpa using hcard

theorem primeList_length_le (B : ℕ) : (primeList B).length ≤ B := by
  rw [primeList_length]
  have hsub : Nat.primesLE B ⊆ Finset.Icc 1 B := by
    intro p hp
    have h1 := Nat.two_le_of_mem_primesLE hp
    have h2 := Nat.le_of_mem_primesLE hp
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  simpa using Finset.card_le_card hsub

/-- CRT scaling coefficient `c_i = (y * (M / p)⁻¹) % p`. -/
def crtCoeff (M p y : ℕ) : ℕ :=
  (y * ((M / p : ZMod p)⁻¹).val) % p

/-- CRT quotient-estimation numerator `d_i = ⌊2 ^ t * c_i / p⌋`. -/
def crtFrac (t p c : ℕ) : ℕ :=
  (2 ^ t * c) / p

theorem crtCoeff_lt {M p y : ℕ} (hp : 0 < p) : crtCoeff M p y < p := by
  unfold crtCoeff
  exact Nat.mod_lt _ hp

theorem crtFrac_lt {t p c : ℕ} (hp : 0 < p) (hc : c < p) : crtFrac t p c < 2 ^ t := by
  unfold crtFrac
  rw [Nat.div_lt_iff_lt_mul hp]
  exact Nat.mul_lt_mul_of_pos_left hc (Nat.two_pow_pos t)

/-- Exact pure-`ℕ` CRT reconstruction theorem: for `B ≥ 4` and `Y < primorial B`, computing
`S = ∑ i, c_i * (M / p_i)` and `q̂ = (∑ i, ⌊2^t * c_i / p_i⌋) / 2^t` (with `2^t ≥ h`) yields
`q̂ * M ≤ S < (q̂ + 2) * M` and `if M ≤ S - q̂ * M then S - q̂ * M - M else S - q̂ * M = Y`. -/
theorem crt_reconstruct_exact {B Y : ℕ} (hB : 4 ≤ B) (hY : Y < primorial B) :
    let h := (primeList B).length
    let M := primorial B
    let t := Nat.clog 2 (h + 1)
    let c := fun i : Fin h => crtCoeff M (primeAt B i) (Y % primeAt B i)
    let d := fun i : Fin h => crtFrac t (primeAt B i) (c i)
    let S := ∑ i : Fin h, c i * (M / primeAt B i)
    let qhat := (∑ i : Fin h, d i) / 2 ^ t
    qhat * M ≤ S ∧
    S - qhat * M < 2 * M ∧
    (if M ≤ S - qhat * M then S - qhat * M - M else S - qhat * M) = Y ∧
    qhat < h := by
  dsimp only
  set h := (primeList B).length
  set M := primorial B
  set t := Nat.clog 2 (h + 1)
  set c := fun i : Fin h => crtCoeff M (primeAt B i) (Y % primeAt B i)
  set d := fun i : Fin h => crtFrac t (primeAt B i) (c i)
  set S := ∑ i : Fin h, c i * (M / primeAt B i)
  set qhat := (∑ i : Fin h, d i) / 2 ^ t
  have hM_pos : 0 < M := primorial_pos B
  have hh_ge : 2 ≤ h := two_le_primeList_length hB
  have hdiv_M : ∀ i : Fin h, primeAt B i ∣ M := fun i =>
    (primeAt_prime B i).dvd_primorial_iff.mpr (primeAt_le B i)
  have hmul_M : ∀ i : Fin h, primeAt B i * (M / primeAt B i) = M := fun i =>
    Nat.mul_div_cancel' (hdiv_M i)
  have hcop_Mi : ∀ i : Fin h, Nat.Coprime (M / primeAt B i) (primeAt B i) := by
    intro i
    have hprod_erase : M / primeAt B i =
        ∏ j ∈ Finset.univ.erase i, primeAt B j := by
      have hp_pos : 0 < primeAt B i := (primeAt_prime B i).pos
      apply Nat.eq_of_mul_eq_mul_left hp_pos
      rw [hmul_M i]
      calc M = ∏ j : Fin h, primeAt B j := (prod_primeAt B).symm
        _ = primeAt B i * ∏ j ∈ Finset.univ.erase i, primeAt B j :=
          (Finset.mul_prod_erase Finset.univ (fun j => primeAt B j) (Finset.mem_univ i)).symm
    rw [hprod_erase]
    exact Nat.Coprime.prod_left fun j hj =>
      primeAt_coprime (Finset.ne_of_mem_erase hj)
  have hmod_each : ∀ j : Fin h, S ≡ Y [MOD primeAt B j] := by
    intro j
    have hp := primeAt_prime B j
    have : Fact (primeAt B j).Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [S, Nat.cast_sum, Nat.cast_mul]
    rw [Finset.sum_eq_single j]
    · have hMi_ne : ((M / primeAt B j : ℕ) : ZMod (primeAt B j)) ≠ 0 := by
        intro h0
        have hdvd : primeAt B j ∣ M / primeAt B j := (ZMod.natCast_eq_zero_iff _ _).mp h0
        have h1 : primeAt B j ∣ Nat.gcd (M / primeAt B j) (primeAt B j) :=
          Nat.dvd_gcd hdvd dvd_rfl
        rw [(hcop_Mi j).gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      have hc_cast : (c j : ZMod (primeAt B j)) =
          (Y : ZMod (primeAt B j)) * ((M / primeAt B j : ℕ) : ZMod (primeAt B j))⁻¹ := by
        simp only [c, crtCoeff, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [hc_cast, mul_assoc, inv_mul_cancel₀ hMi_ne, mul_one]
    · intro i _ hij
      have hdiv_j : primeAt B j ∣ M / primeAt B i := by
        have h1 : primeAt B j ∣ primeAt B i * (M / primeAt B i) := by
          rw [hmul_M i]; exact hdiv_M j
        exact (primeAt_coprime hij.symm).dvd_of_dvd_mul_left h1
      have h0 : ((M / primeAt B i : ℕ) : ZMod (primeAt B j)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdiv_j
      rw [h0, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  have hmod_M : S ≡ Y [MOD M] := by
    have hM_prod : M = ∏ i : Fin h, primeAt B i := (prod_primeAt B).symm
    rw [hM_prod]
    have hdvd_diff : ∀ i ∈ (Finset.univ : Finset (Fin h)),
        ((primeAt B i : ℤ)) ∣ ((S : ℤ) - (Y : ℤ)) := fun i _ =>
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hmod_each i).symm)
    have hcopZ : Set.Pairwise (↑(Finset.univ : Finset (Fin h)))
        (fun i j => IsCoprime (primeAt B i : ℤ) (primeAt B j : ℤ)) := fun i _ j _ hij =>
      (Nat.isCoprime_iff_coprime.mpr (primeAt_coprime hij))
    have hprod_dvd : (∏ i : Fin h, (primeAt B i : ℤ)) ∣ ((S : ℤ) - (Y : ℤ)) :=
      Finset.prod_dvd_of_coprime hcopZ hdvd_diff
    rw [← Nat.cast_prod] at hprod_dvd
    exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hprod_dvd)).symm
  have hS_mod : S % M = Y := by
    change S % M = Y % M at hmod_M
    rwa [Nat.mod_eq_of_lt hY] at hmod_M
  set q := S / M
  have hS_eq : S = q * M + Y := by
    have hdm := Nat.div_add_mod S M
    rw [hS_mod, mul_comm] at hdm
    exact hdm.symm
  have hq_lt_h : q < h := by
    have hS_lt : S < h * M := by
      calc S = ∑ i : Fin h, c i * (M / primeAt B i) := rfl
        _ < ∑ _i : Fin h, M := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
            (Fin.pos_iff_nonempty.mp (by omega))) fun i _ => ?_
          have hc_lt : c i < primeAt B i := crtCoeff_lt (primeAt_prime B i).pos
          have hMi_pos : 0 < M / primeAt B i := Nat.div_pos
            (Nat.le_of_dvd hM_pos (hdiv_M i)) (primeAt_prime B i).pos
          calc c i * (M / primeAt B i) < primeAt B i * (M / primeAt B i) :=
                Nat.mul_lt_mul_of_pos_right hc_lt hMi_pos
            _ = M := hmul_M i
        _ = h * M := by simp
    exact (Nat.div_lt_iff_lt_mul hM_pos).mpr hS_lt
  have hbound_lo : M * ∑ i : Fin h, d i ≤ 2 ^ t * S := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : primeAt B i * d i ≤ 2 ^ t * c i := Nat.mul_div_le (2 ^ t * c i) (primeAt B i)
    calc M * d i = (M / primeAt B i) * (primeAt B i * d i) := by
          rw [← mul_assoc, mul_comm (M / _) _, hmul_M i]
      _ ≤ (M / primeAt B i) * (2 ^ t * c i) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ t * (c i * (M / primeAt B i)) := by ring
  have hbound_hi : 2 ^ t * S < M * ∑ i : Fin h, d i + h * M := by
    have hterm : ∀ i : Fin h, 2 ^ t * (c i * (M / primeAt B i)) < M * d i + M := by
      intro i
      have hp_pos : 0 < primeAt B i := (primeAt_prime B i).pos
      have hdm : primeAt B i * d i + (2 ^ t * c i) % primeAt B i = 2 ^ t * c i :=
        Nat.div_add_mod (2 ^ t * c i) (primeAt B i)
      have hmod_lt : (2 ^ t * c i) % primeAt B i < primeAt B i := Nat.mod_lt _ hp_pos
      have h1 : 2 ^ t * c i < primeAt B i * d i + primeAt B i := by omega
      have hMi_pos : 0 < M / primeAt B i := Nat.div_pos
        (Nat.le_of_dvd hM_pos (hdiv_M i)) hp_pos
      calc 2 ^ t * (c i * (M / primeAt B i))
          = (2 ^ t * c i) * (M / primeAt B i) := by ring
        _ < (primeAt B i * d i + primeAt B i) * (M / primeAt B i) :=
          Nat.mul_lt_mul_of_pos_right h1 hMi_pos
        _ = (primeAt B i * (M / primeAt B i)) * d i + primeAt B i * (M / primeAt B i) := by ring
        _ = M * d i + M := by rw [hmul_M i]
    calc 2 ^ t * S = ∑ i : Fin h, 2 ^ t * (c i * (M / primeAt B i)) := Finset.mul_sum _ _ _
      _ < ∑ i : Fin h, (M * d i + M) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
          (Fin.pos_iff_nonempty.mp (by omega))) (fun i _ => hterm i)
      _ = (∑ i : Fin h, M * d i) + ∑ _i : Fin h, M := Finset.sum_add_distrib
      _ = M * (∑ i : Fin h, d i) + h * M := by rw [← Finset.mul_sum]; simp
  have h2t_ge : h ≤ 2 ^ t := (Nat.le_succ h).trans (Nat.le_pow_clog (by omega) (h + 1))
  have hqhat_le_q : qhat ≤ q := by
    have hsum_lt : ∑ i : Fin h, d i < 2 ^ t * (q + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := M)
      calc M * ∑ i : Fin h, d i ≤ 2 ^ t * S := hbound_lo
        _ = 2 ^ t * (q * M + Y) := by rw [hS_eq]
        _ < 2 ^ t * (q * M + M) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos t)
        _ = M * (2 ^ t * (q + 1)) := by ring
    have hlt : qhat < q + 1 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mpr (by linarith)
    omega
  have hq_le_qhat1 : q ≤ qhat + 1 := by
    have hlt1 : 2 ^ t * q < (∑ i : Fin h, d i) + 2 ^ t := by
      apply Nat.lt_of_mul_lt_mul_left (a := M)
      calc M * (2 ^ t * q) = 2 ^ t * (q * M) := by ring
        _ ≤ 2 ^ t * S := Nat.mul_le_mul_left _ (by omega)
        _ < M * ∑ i : Fin h, d i + h * M := hbound_hi
        _ ≤ M * ∑ i : Fin h, d i + 2 ^ t * M := by
          have := Nat.mul_le_mul_right M h2t_ge; omega
        _ = M * ((∑ i : Fin h, d i) + 2 ^ t) := by ring
    have hdm : 2 ^ t * qhat + (∑ i : Fin h, d i) % 2 ^ t = ∑ i : Fin h, d i :=
      Nat.div_add_mod (∑ i : Fin h, d i) (2 ^ t)
    have hrem_lt : (∑ i : Fin h, d i) % 2 ^ t < 2 ^ t := Nat.mod_lt _ (Nat.two_pow_pos t)
    have hlt2 : 2 ^ t * q < 2 ^ t * (qhat + 2) := by
      have : 2 ^ t * (qhat + 2) = 2 ^ t * qhat + 2 ^ t + 2 ^ t := by ring
      omega
    have hlt3 : q < qhat + 2 := Nat.lt_of_mul_lt_mul_left hlt2
    omega
  have hle_S : qhat * M ≤ S := by
    calc qhat * M ≤ q * M := Nat.mul_le_mul_right M hqhat_le_q
      _ ≤ S := by omega
  have hcases : q = qhat ∨ q = qhat + 1 := by omega
  rcases hcases with hEq | hEq
  · have hdiff : S - qhat * M = Y := by rw [hS_eq, hEq]; omega
    refine ⟨hle_S, by omega, ?_, by omega⟩
    rw [hdiff]
    simp only [not_le.mpr hY, ↓reduceIte]
  · have hdiff : S - qhat * M = M + Y := by
      rw [hS_eq, hEq]
      have : (qhat + 1) * M = qhat * M + M := by ring
      omega
    refine ⟨hle_S, by omega, ?_, by omega⟩
    rw [hdiff]
    simp only [show M ≤ M + Y by omega, ↓reduceIte]
    omega

/-! ### Fan-In-2 CRT Reconstruction Circuit -/

/-- Exact `O(log B)`-depth, `O(B^2)`-size fan-in-2 CRT reconstruction circuit: given packed
`(c_i : BitString (clog 2 (B+1)), d_i : BitString (clog 2 (h+1)))` for all `i : Fin h`
(`h = (primesLE B).card`), outputs `Y` in `L` bits whenever `Y < primorial B` and `Y < 2 ^ L`. -/
def crtReconstructCircuit (B L : ℕ) (hB : 4 ≤ B) :
    Circuit signature ((primeList B).length *
      (Nat.clog 2 (B + 1) + Nat.clog 2 ((primeList B).length + 1))) L :=
  let h := (primeList B).length
  let M := primorial B
  let bMax := Nat.clog 2 (B + 1)
  let t := Nat.clog 2 (h + 1)
  let W := 2 * B
  let inW := h * (bMax + t)
  have hbMax_pos : 0 < bMax := Nat.pos_of_ne_zero (by
    intro h0
    have hpow : B + 1 ≤ 2 ^ bMax := Nat.le_pow_clog (by omega) (B + 1)
    rw [h0] at hpow; omega)
  let sTerms : Fin (h * bMax) → Circuit signature inW (W + 1) := fun u =>
    let i : Fin h := ⟨u.val / bMax, (Nat.div_lt_iff_lt_mul hbMax_pos).mpr u.isLt⟩
    let s : Fin bMax := ⟨u.val % bMax, Nat.mod_lt _ hbMax_pos⟩
    let bitIdx : Fin inW := ⟨i.val * (bMax + t) + s.val, by
      have h1 : (i.val + 1) * (bMax + t) ≤ h * (bMax + t) := Nat.mul_le_mul_right _ i.isLt
      have h2 := s.isLt
      have h3 : (i.val + 1) * (bMax + t) = i.val * (bMax + t) + bMax + t := by ring
      change i.val * (bMax + t) + s.val < h * (bMax + t)
      omega⟩
    scaleBitByConstCircuit inW (W + 1) bitIdx (((M / primeAt B i) * 2 ^ s.val) % 2 ^ (W + 1))
  let sLow : Circuit signature inW (W + 1) :=
    (sliceCircuit ((W + 1) + Nat.clog 2 (h * bMax)) 0 (W + 1) (by omega)).comp
      ((iteratedAddCircuit (h * bMax) (W + 1)).comp (concatCircuits (h * bMax) sTerms))
  let dSlices : Fin h → Circuit signature inW t := fun i =>
    sliceCircuit inW (i.val * (bMax + t) + bMax) t (by
      have h1 : (i.val + 1) * (bMax + t) ≤ h * (bMax + t) := Nat.mul_le_mul_right _ i.isLt
      have h3 : (i.val + 1) * (bMax + t) = i.val * (bMax + t) + bMax + t := by ring
      change i.val * (bMax + t) + bMax + t ≤ h * (bMax + t)
      omega)
  let qhatCirc : Circuit signature inW (Nat.clog 2 h) :=
    (sliceCircuit (t + Nat.clog 2 h) t (Nat.clog 2 h) (by omega)).comp
      ((iteratedAddCircuit h t).comp (concatCircuits h dSlices))
  let qMCirc : Circuit signature inW (W + 1) :=
    (Modular.multiply (W + 1)).comp
      (((zeroExtendCircuit (Nat.clog 2 h) (W + 1)).comp qhatCirc).append
        (wordConstCircuit inW (natToBits (W + 1) M)))
  let r0Circ : Circuit signature inW (W + 1) :=
    (sliceCircuit (W + 2) 0 (W + 1) (by omega)).comp
      ((subCmpCircuit (W + 1)).comp (sLow.append qMCirc))
  let yExt : Circuit signature inW (W + 1) :=
    (condSubCircuit (W + 1)).comp (r0Circ.append (wordConstCircuit inW (natToBits (W + 1) M)))
  (zeroExtendCircuit (W + 1) L).comp yExt

/-- Correctness of `crtReconstructCircuit B L`: recovers exact `Y` whenever `Y < primorial B`
and `Y < 2 ^ L`. -/
theorem bsVal_eval_crtReconstructCircuit {B L Y : ℕ} (hB : 4 ≤ B)
    (hY_M : Y < primorial B) (hY_L : Y < 2 ^ L) :
    let h := (primeList B).length
    let M := primorial B
    let bMax := Nat.clog 2 (B + 1)
    let t := Nat.clog 2 (h + 1)
    let inp : BitString (h * (bMax + t)) := packWords fun i : Fin h =>
      let c := crtCoeff M (primeAt B i) (Y % primeAt B i)
      let d := crtFrac t (primeAt B i) c
      Fin.append (natToBits bMax c) (natToBits t d)
    bsVal ((crtReconstructCircuit B L hB).eval interpretation inp) = Y := by
  dsimp only
  set h := (primeList B).length
  set M := primorial B
  set bMax := Nat.clog 2 (B + 1)
  set t := Nat.clog 2 (h + 1)
  set W := 2 * B
  set inW := h * (bMax + t)
  set c := fun i : Fin h => crtCoeff M (primeAt B i) (Y % primeAt B i)
  set d := fun i : Fin h => crtFrac t (primeAt B i) (c i)
  set words : Fin h → BitString (bMax + t) := fun i =>
    Fin.append (natToBits bMax (c i)) (natToBits t (d i))
  set inp : BitString inW := packWords words
  have hbMax_pos : 0 < bMax := Nat.pos_of_ne_zero (by
    intro h0
    have hpow : B + 1 ≤ 2 ^ bMax := Nat.le_pow_clog (by omega) (B + 1)
    rw [h0] at hpow; omega)
  have hh_ge : 2 ≤ h := two_le_primeList_length hB
  have hM_lt : M < 2 ^ W := primorial_lt_two_pow_two_mul (by omega)
  have hM_lt1 : M < 2 ^ (W + 1) := hM_lt.trans (Nat.pow_lt_pow_right (by omega) (by omega))
  have hcrt := crt_reconstruct_exact hB hY_M
  dsimp only at hcrt
  set S := ∑ i : Fin h, c i * (M / primeAt B i)
  set qhat := (∑ i : Fin h, d i) / 2 ^ t
  have hle_S : qhat * M ≤ S := hcrt.1
  have hR_lt : S - qhat * M < 2 * M := hcrt.2.1
  have hcond_eq : (if M ≤ S - qhat * M then S - qhat * M - M else S - qhat * M) = Y := hcrt.2.2.1
  have hqhat_lt_h : qhat < h := hcrt.2.2.2
  have hinp_c : ∀ (i : Fin h) (s : Fin bMax) (hidx : i.val * (bMax + t) + s.val < inW),
      inp ⟨i.val * (bMax + t) + s.val, hidx⟩ = (c i).testBit s.val := by
    intro i s hidx
    have hadd := packWords_apply_add words i (Fin.castAdd t s) hidx
    rw [show inp ⟨i.val * (bMax + t) + s.val, hidx⟩ =
      packWords words ⟨i.val * (bMax + t) + (Fin.castAdd t s).val, hidx⟩ from rfl, hadd]
    simp only [words, Fin.append_left, natToBits_apply]
  set sTerms : Fin (h * bMax) → Circuit signature inW (W + 1) := fun u =>
    let i : Fin h := ⟨u.val / bMax, (Nat.div_lt_iff_lt_mul hbMax_pos).mpr u.isLt⟩
    let s : Fin bMax := ⟨u.val % bMax, Nat.mod_lt _ hbMax_pos⟩
    let bitIdx : Fin inW := ⟨i.val * (bMax + t) + s.val, by
      have h1 : (i.val + 1) * (bMax + t) ≤ h * (bMax + t) := Nat.mul_le_mul_right _ i.isLt
      have h2 := s.isLt
      have h3 : (i.val + 1) * (bMax + t) = i.val * (bMax + t) + bMax + t := by ring
      change i.val * (bMax + t) + s.val < h * (bMax + t)
      omega⟩
    scaleBitByConstCircuit inW (W + 1) bitIdx (((M / primeAt B i) * 2 ^ s.val) % 2 ^ (W + 1))
  set sLow : Circuit signature inW (W + 1) :=
    (sliceCircuit ((W + 1) + Nat.clog 2 (h * bMax)) 0 (W + 1) (by omega)).comp
      ((iteratedAddCircuit (h * bMax) (W + 1)).comp (concatCircuits (h * bMax) sTerms))
  have hsLow_val : bsVal (sLow.eval interpretation inp) = S % 2 ^ (W + 1) := by
    have hhb : 1 ≤ h * bMax := Nat.mul_pos (by omega) hbMax_pos
    simp only [sLow, Circuit.eval_comp, eval_concatCircuits, bsVal_eval_sliceCircuit,
      pow_zero, Nat.div_one, bsVal_eval_iteratedAddCircuit hhb]
    have hsum_mod : (∑ u : Fin (h * bMax), bsVal ((sTerms u).eval interpretation inp)) ≡
        S [MOD 2 ^ (W + 1)] := by
      have hpair : ∑ u : Fin (h * bMax), bsVal ((sTerms u).eval interpretation inp) =
          ∑ i : Fin h, ∑ s : Fin bMax,
            ((c i).testBit s.val).toNat * (((M / primeAt B i) * 2 ^ s.val) % 2 ^ (W + 1)) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij
          (fun u _ => (⟨u.val / bMax, (Nat.div_lt_iff_lt_mul hbMax_pos).mpr u.isLt⟩,
            ⟨u.val % bMax, Nat.mod_lt _ hbMax_pos⟩))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro u₁ _ u₂ _ heq
          have h1 : u₁.val / bMax = u₂.val / bMax := congrArg (fun p => p.1.val) heq
          have h2 : u₁.val % bMax = u₂.val % bMax := congrArg (fun p => p.2.val) heq
          have hd1 := Nat.div_add_mod u₁.val bMax
          have hd2 := Nat.div_add_mod u₂.val bMax
          rw [h1, h2] at hd1
          exact Fin.ext (by omega)
        · rintro ⟨i, s⟩ _
          have hlt : i.val * bMax + s.val < h * bMax := by
            have h1 : (i.val + 1) * bMax ≤ h * bMax := Nat.mul_le_mul_right _ i.isLt
            have h2 := s.isLt
            have h3 : (i.val + 1) * bMax = i.val * bMax + bMax := by ring
            omega
          refine ⟨⟨i.val * bMax + s.val, hlt⟩, Finset.mem_univ _, ?_⟩
          have hdiv : (i.val * bMax + s.val) / bMax = i.val := by
            rw [Nat.mul_comm i.val bMax, Nat.mul_add_div hbMax_pos, Nat.div_eq_of_lt s.isLt,
              Nat.add_zero]
          have hmod : (i.val * bMax + s.val) % bMax = s.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.isLt]
          exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
        · intro u _
          simp only [sTerms, bsVal_eval_scaleBitByConstCircuit]
          set i : Fin h := ⟨u.val / bMax, (Nat.div_lt_iff_lt_mul hbMax_pos).mpr u.isLt⟩
          set s : Fin bMax := ⟨u.val % bMax, Nat.mod_lt _ hbMax_pos⟩
          have hbit := hinp_c i s (by
            have h1 : (i.val + 1) * (bMax + t) ≤ h * (bMax + t) := Nat.mul_le_mul_right _ i.isLt
            have h2 := s.isLt
            have h3 : (i.val + 1) * (bMax + t) = i.val * (bMax + t) + bMax + t := by ring
            change i.val * (bMax + t) + s.val < h * (bMax + t)
            omega)
          rw [hbit]
          cases (c i).testBit s.val
          · simp
          · simp
      rw [hpair]
      rw [← ZMod.natCast_eq_natCast_iff]
      simp only [S, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_mod]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc_lt : c i < 2 ^ bMax := by
        have h1 : c i < primeAt B i := crtCoeff_lt (primeAt_prime B i).pos
        have h2 : primeAt B i ≤ B := primeAt_le B i
        have h3 : B + 1 ≤ 2 ^ bMax := Nat.le_pow_clog (by omega) (B + 1)
        omega
      have hc_sum : c i = ∑ s : Fin bMax, ((c i).testBit s.val).toNat * 2 ^ s.val := by
        have h1 := bsVal_natToBits_of_lt hc_lt
        simp only [bsVal_eq_sum, natToBits_apply] at h1
        exact h1.symm
      conv_rhs => rw [hc_sum]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    exact hsum_mod
  set dSlices : Fin h → Circuit signature inW t := fun i =>
    sliceCircuit inW (i.val * (bMax + t) + bMax) t (by
      have h1 : (i.val + 1) * (bMax + t) ≤ h * (bMax + t) := Nat.mul_le_mul_right _ i.isLt
      have h3 : (i.val + 1) * (bMax + t) = i.val * (bMax + t) + bMax + t := by ring
      change i.val * (bMax + t) + bMax + t ≤ h * (bMax + t)
      omega)
  have hdSlice_eval : ∀ i : Fin h, (dSlices i).eval interpretation inp = natToBits t (d i) := by
    intro i
    funext j
    simp only [dSlices, eval_sliceCircuit]
    have hidx : i.val * (bMax + t) + (Fin.natAdd bMax j).val < h * (bMax + t) := by
      have h1 : (i.val + 1) * (bMax + t) ≤ h * (bMax + t) := Nat.mul_le_mul_right _ i.isLt
      have h2 := j.isLt
      have h3 : (i.val + 1) * (bMax + t) = i.val * (bMax + t) + bMax + t := by ring
      simp only [Fin.val_natAdd]
      omega
    have hadd := packWords_apply_add words i (Fin.natAdd bMax j) hidx
    have heq_idx : (⟨i.val * (bMax + t) + bMax + j.val, by
        have h1 : (i.val + 1) * (bMax + t) ≤ h * (bMax + t) := Nat.mul_le_mul_right _ i.isLt
        have h2 := j.isLt
        have h3 : (i.val + 1) * (bMax + t) = i.val * (bMax + t) + bMax + t := by ring
        change i.val * (bMax + t) + bMax + j.val < h * (bMax + t)
        omega⟩ : Fin inW) =
        ⟨i.val * (bMax + t) + (Fin.natAdd bMax j).val, hidx⟩ :=
      Fin.ext (by simp [Nat.add_assoc])
    rw [heq_idx]
    change packWords words ⟨i.val * (bMax + t) + (Fin.natAdd bMax j).val, hidx⟩ = _
    rw [hadd]
    simp only [words, Fin.append_right]
  set qhatCirc : Circuit signature inW (Nat.clog 2 h) :=
    (sliceCircuit (t + Nat.clog 2 h) t (Nat.clog 2 h) (by omega)).comp
      ((iteratedAddCircuit h t).comp (concatCircuits h dSlices))
  have hqhat_val : bsVal (qhatCirc.eval interpretation inp) = qhat := by
    simp only [qhatCirc, Circuit.eval_comp, eval_concatCircuits, bsVal_eval_sliceCircuit,
      bsVal_eval_iteratedAddCircuit (by omega : 1 ≤ h)]
    have hsum_d : (∑ i : Fin h, bsVal ((dSlices i).eval interpretation inp)) =
        ∑ i : Fin h, d i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdSlice_eval i, bsVal_natToBits_of_lt (crtFrac_lt (primeAt_prime B i).pos
        (crtCoeff_lt (primeAt_prime B i).pos))]
    rw [hsum_d]
    have hlt : qhat < 2 ^ Nat.clog 2 h := hqhat_lt_h.trans_le (Nat.le_pow_clog (by omega) h)
    exact Nat.mod_eq_of_lt hlt
  set qMCirc : Circuit signature inW (W + 1) :=
    (Modular.multiply (W + 1)).comp
      (((zeroExtendCircuit (Nat.clog 2 h) (W + 1)).comp qhatCirc).append
        (wordConstCircuit inW (natToBits (W + 1) M)))
  have hqM_val : bsVal (qMCirc.eval interpretation inp) = (qhat * M) % 2 ^ (W + 1) := by
    simp only [qMCirc, Circuit.eval_comp, Circuit.eval_append, eval_wordConstCircuit]
    rw [bsVal_eq, Modular.val_eval_multiply]
    have hclog_le : Nat.clog 2 h ≤ W + 1 := by
      have h1 : Nat.clog 2 h ≤ h := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
      have h2 : h ≤ B := primeList_length_le B
      omega
    have hz := bsVal_eval_zeroExtendCircuit hclog_le (qhatCirc.eval interpretation inp)
    have hM_bits := bsVal_natToBits_of_lt hM_lt1
    simp only [bsVal_eq] at hz hM_bits hqhat_val ⊢
    rw [hz, hqhat_val, hM_bits]
  set r0Circ : Circuit signature inW (W + 1) :=
    (sliceCircuit (W + 2) 0 (W + 1) (by omega)).comp
      ((subCmpCircuit (W + 1)).comp (sLow.append qMCirc))
  have hr0_val : bsVal (r0Circ.eval interpretation inp) = S - qhat * M := by
    simp only [r0Circ, Circuit.eval_comp, Circuit.eval_append, bsVal_eval_sliceCircuit,
      pow_zero, Nat.div_one, bsVal_eval_subCmpCircuit, hsLow_val, hqM_val]
    set P := 2 ^ (W + 1)
    set R := S - qhat * M
    have hR_ltP : R < P := by
      have hP : P = 2 * 2 ^ W := pow_succ' 2 W
      omega
    have hS_split : S = qhat * M + R := by omega
    have hS_mod : S % P = ((qhat * M) % P + R) % P := by
      rw [hS_split, Nat.add_mod, Nat.mod_eq_of_lt hR_ltP]
    have hqM_ltP : (qhat * M) % P < P := Nat.mod_lt _ (Nat.two_pow_pos (W + 1))
    by_cases hsum : (qhat * M) % P + R < P
    · rw [Nat.mod_eq_of_lt hsum] at hS_mod
      rw [hS_mod]
      have : P + ((qhat * M) % P + R) - (qhat * M) % P = P + R := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hR_ltP]
    · have hmod_sub : ((qhat * M) % P + R) % P = (qhat * M) % P + R - P := by
        rw [Nat.mod_eq_sub_mod (by omega : P ≤ (qhat * M) % P + R)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod_sub] at hS_mod
      rw [hS_mod]
      have : P + ((qhat * M) % P + R - P) - (qhat * M) % P = R := by omega
      rw [this, Nat.mod_eq_of_lt hR_ltP]
  have hcirc : crtReconstructCircuit B L hB =
      (zeroExtendCircuit (W + 1) L).comp
        ((condSubCircuit (W + 1)).comp
          (r0Circ.append (wordConstCircuit inW (natToBits (W + 1) M)))) := rfl
  rw [hcirc, Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_append,
    bsVal_eval_zeroExtendCircuit_mod, bsVal_eval_condSubCircuit, hr0_val,
    eval_wordConstCircuit, bsVal_natToBits_of_lt hM_lt1, hcond_eq]
  exact Nat.mod_eq_of_lt hY_L

theorem size_crtReconstructCircuit_le (B L : ℕ) (hB : 4 ≤ B) :
    (crtReconstructCircuit B L hB).size ≤ 35000 * B ^ 2 := by
  unfold crtReconstructCircuit
  dsimp only
  set h := (primeList B).length
  set bMax := Nat.clog 2 (B + 1)
  set t := Nat.clog 2 (h + 1)
  set W := 2 * B
  have hh_ge : 2 ≤ h := two_le_primeList_length hB
  have hh_le : h ≤ B := primeList_length_le B
  have hbMax_pos : 0 < bMax := Nat.pos_of_ne_zero (by
    intro h0
    have hpow : B + 1 ≤ 2 ^ bMax := Nat.le_pow_clog (by omega) (B + 1)
    rw [h0] at hpow; omega)
  have ht_pos : 0 < t := Nat.pos_of_ne_zero (by
    intro h0
    have hpow : h + 1 ≤ 2 ^ t := Nat.le_pow_clog (by omega) (h + 1)
    rw [h0] at hpow; omega)
  have hhb_le : h * bMax ≤ 24 * B := by
    have := card_primesLE_mul_clog_le hB
    rwa [← primeList_length B] at this
  have ht_le_bMax : t ≤ bMax := Nat.clog_mono_right 2 (by omega)
  have hht_le : h * t ≤ 24 * B := (Nat.mul_le_mul_left h ht_le_bMax).trans hhb_le
  have hbMax_le : bMax ≤ B := by
    have hpow_ge : ∀ m : ℕ, 4 ≤ m → m + 1 ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm4 : m < 4
        · have : m = 3 := by omega
          subst this; norm_num
        · have := ih (by omega); rw [pow_succ']; omega
    exact Nat.clog_le_of_le_pow (hpow_ge B hB)
  simp only [Circuit.size_comp, Circuit.size_append, size_sliceCircuit, size_zeroExtendCircuit,
    size_wordConstCircuit, size_concatCircuits, size_scaleBitByConstCircuit,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero]
  have hitS := size_iteratedAddCircuit_le (k := h * bMax) (n := W + 1)
    (Nat.mul_pos (by omega) hbMax_pos) (by omega)
  have hitD := size_iteratedAddCircuit_le (k := h) (n := t) (by omega) ht_pos
  have hmul := Modular.size_multiply_le (W + 1)
  have hsub := size_subCmpCircuit_le (W + 1)
  have hcsub := size_condSubCircuit_le (W + 1)
  have hW_eq : W = 2 * B := rfl
  have h1 : (W + 1) * (h * bMax) + (W + 1) ^ 2 ≤ 61 * B ^ 2 := by
    have hW2 : (W + 1) ^ 2 ≤ 6 * B ^ 2 := by
      rw [hW_eq]
      have : (2 * B + 1) ^ 2 = 4 * B ^ 2 + 4 * B + 1 := by ring
      nlinarith
    have hprod : (W + 1) * (h * bMax) ≤ (2 * B + 1) * (24 * B) := by
      rw [hW_eq]; exact Nat.mul_le_mul_left _ hhb_le
    have : (2 * B + 1) * (24 * B) = 48 * B ^ 2 + 24 * B := by ring
    nlinarith
  have h2 : t * h + t ^ 2 ≤ 7 * B ^ 2 := by
    have : t * h ≤ 24 * B := by rw [mul_comm]; exact hht_le
    have : t ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (ht_le_bMax.trans hbMax_le) 2
    have : 24 * B ≤ 6 * B ^ 2 := by nlinarith
    omega
  have h3 : (W + 2) ^ 2 ≤ 7 * B ^ 2 := by
    rw [hW_eq]
    have : (2 * B + 2) ^ 2 = 4 * B ^ 2 + 8 * B + 4 := by ring
    nlinarith
  have hB_sq : B ≤ B ^ 2 := by nlinarith
  have h1_sq : 1 ≤ B ^ 2 := by nlinarith
  have hW_sq : W ≤ 2 * B ^ 2 := by omega
  nlinarith

theorem depth_crtReconstructCircuit_le (B L : ℕ) (hB : 4 ≤ B) :
    (crtReconstructCircuit B L hB).depth ≤ 62 + 34 * Nat.clog 2 (26 * B + 4) := by
  unfold crtReconstructCircuit
  dsimp only
  set h := (primeList B).length
  set bMax := Nat.clog 2 (B + 1)
  set t := Nat.clog 2 (h + 1)
  set W := 2 * B
  have hh_ge : 2 ≤ h := two_le_primeList_length hB
  have hh_le : h ≤ B := primeList_length_le B
  have hbMax_pos : 0 < bMax := Nat.pos_of_ne_zero (by
    intro h0
    have hpow : B + 1 ≤ 2 ^ bMax := Nat.le_pow_clog (by omega) (B + 1)
    rw [h0] at hpow; omega)
  have hhb_le : h * bMax ≤ 24 * B := by
    have := card_primesLE_mul_clog_le hB
    rwa [← primeList_length B] at this
  set C := Nat.clog 2 (26 * B + 4)
  have hC1 : Nat.clog 2 (h * bMax) ≤ C := Nat.clog_mono_right 2 (by omega)
  have hC2 : Nat.clog 2 (W + 1 + Nat.clog 2 (h * bMax) + 1) ≤ C := by
    have h1 : Nat.clog 2 (h * bMax) ≤ h * bMax := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    exact Nat.clog_mono_right 2 (by omega)
  have hC3 : Nat.clog 2 h ≤ C := Nat.clog_mono_right 2 (by omega)
  have hC4 : Nat.clog 2 (t + Nat.clog 2 h + 1) ≤ C := by
    have ht_le : t ≤ B + 1 := (Nat.clog_mono_right 2 (by omega : h + 1 ≤ B + 1)).trans
      (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
    have hch_le : Nat.clog 2 h ≤ h := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    exact Nat.clog_mono_right 2 (by omega)
  have hC5 : Nat.clog 2 (W + 1 + 1) ≤ C := Nat.clog_mono_right 2 (by omega)
  have hds {a lo len : ℕ} {h : lo + len ≤ a} : (sliceCircuit a lo len h).depth ≤ 0 :=
    (depth_sliceCircuit h).le
  have hitS : (iteratedAddCircuit (h * bMax) (W + 1)).depth ≤ 9 + 15 * C := by
    have h1 := depth_iteratedAddCircuit_le (k := h * bMax) (n := W + 1)
    split_ifs at h1 <;> omega
  have hitD : (iteratedAddCircuit h t).depth ≤ 9 + 15 * C := by
    have h1 := depth_iteratedAddCircuit_le (k := h) (n := t)
    split_ifs at h1 <;> omega
  have hmul : (Modular.multiply (W + 1)).depth ≤ 9 + 14 * C :=
    (Modular.depth_multiply_le (W + 1)).trans (by omega)
  have hsub : (subCmpCircuit (W + 1)).depth ≤ 8 + 2 * C :=
    (depth_subCmpCircuit_le (W + 1)).trans (by omega)
  have hcsub : (condSubCircuit (W + 1)).depth ≤ 11 + 2 * C :=
    (depth_condSubCircuit_le (W + 1)).trans (by omega)
  change _ ≤ 62 + 34 * C
  refine (depth_comp_le_add (depth_zeroExtendCircuit_le (W + 1) L)
    (depth_comp_le_add hcsub
      (depth_append_le_max
        (depth_comp_le_add hds
          (depth_comp_le_add hsub
            (depth_append_le_max
              (depth_comp_le_add hds
                (depth_comp_le_add hitS
                  (depth_concatCircuits_le _ _ fun _ => depth_scaleBitByConstCircuit_le _ _ _ _)))
              (depth_comp_le_add hmul
                (depth_append_le_max
                  (depth_comp_le_add (depth_zeroExtendCircuit_le (Nat.clog 2 h) (W + 1))
                    (depth_comp_le_add hds
                      (depth_comp_le_add hitD (depth_concatCircuits_le _ _ fun _ => hds))))
                  (depth_wordConstCircuit_le _ _))))))
        (depth_wordConstCircuit_le _ _)))).trans (by omega)

/-! ### Low-Depth Reduction Modulo a Fixed Prime `p` -/

/-- Fan-in-2 Boolean circuit reducing an `n`-bit input `x` modulo a hardwired integer `p ≥ 2`,
producing `x % p` in `Nat.clog 2 (p + 1)` bits in depth `O(log n + log p)` and size
`O(n log p + (log p + log n)^2)`. -/
def modPrimeCircuit (n p : ℕ) : Circuit signature n (Nat.clog 2 (p + 1)) :=
  let b := Nat.clog 2 (p + 1)
  if n = 0 then
    wordConstCircuit n (fun _ => false)
  else
    (barrettConstCircuit (b + Nat.clog 2 n) b p).comp
      ((iteratedAddCircuit n b).comp
        (concatCircuits n fun j : Fin n => scaleBitByConstCircuit n b j (2 ^ j.val % p)))

theorem bsVal_eval_modPrimeCircuit {n p : ℕ} (hp : 2 ≤ p) (x : BitString n) :
    bsVal ((modPrimeCircuit n p).eval interpretation x) = bsVal x % p := by
  set b := Nat.clog 2 (p + 1)
  have hp_lt : p < 2 ^ b := by
    have hpow : p + 1 ≤ 2 ^ b := Nat.le_pow_clog (by omega) (p + 1)
    omega
  unfold modPrimeCircuit
  dsimp only
  by_cases hn : n = 0
  · subst hn
    have hx0 : bsVal x = 0 := Nat.lt_one_iff.mp (BitString.equivFin 0 x).isLt
    simp only [↓reduceIte, eval_wordConstCircuit, hx0, Nat.zero_mod, bsVal_false]
  · simp only [hn, ↓reduceIte]
    rw [Circuit.eval_comp, Circuit.eval_comp, eval_concatCircuits,
      bsVal_eval_barrettConstCircuit (by omega : 0 < p) hp_lt,
      bsVal_eval_iteratedAddCircuit (by omega : 1 ≤ n)]
    have hmod : (∑ j : Fin n, bsVal ((scaleBitByConstCircuit n b j (2 ^ j.val % p)).eval
        interpretation x)) ≡ bsVal x [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have hsum_x : bsVal x = ∑ j : Fin n, (x j).toNat * 2 ^ j.val :=
        BitString.val_equivFin_eq_sum x
      rw [hsum_x, Nat.cast_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bsVal_eval_scaleBitByConstCircuit]
      have hlt : 2 ^ j.val % p < 2 ^ b := (Nat.mod_lt _ (by omega)).trans hp_lt
      rw [Nat.mod_eq_of_lt hlt]
      cases x j <;> simp [ZMod.natCast_mod]
    exact hmod

theorem size_modPrimeCircuit_le {n p : ℕ} (hp : 2 ≤ p) :
    (modPrimeCircuit n p).size ≤
      501 * (Nat.clog 2 (p + 1) * n + (Nat.clog 2 (p + 1)) ^ 2) +
      380 * (Nat.clog 2 (p + 1) + Nat.clog 2 n + 3) ^ 2 + 6 := by
  set b := Nat.clog 2 (p + 1)
  have hb_pos : 0 < b := Nat.pos_of_ne_zero (by
    intro h0
    have hpow : p + 1 ≤ 2 ^ b := Nat.le_pow_clog (by omega) (p + 1)
    rw [h0] at hpow; omega)
  unfold modPrimeCircuit
  dsimp only
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, size_wordConstCircuit]
    omega
  · simp only [hn, ↓reduceIte, Circuit.size_comp, size_concatCircuits,
      size_scaleBitByConstCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    have h1 := size_barrettConstCircuit_le (b + Nat.clog 2 n) b p
    have h2 := size_iteratedAddCircuit_le (k := n) (n := b) (by omega) hb_pos
    have hbn : n ≤ b * n := Nat.le_mul_of_pos_left n hb_pos
    have hsq : (b + 2) ^ 2 ≤ (b + Nat.clog 2 n + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

theorem depth_modPrimeCircuit_le (n p : ℕ) :
    (modPrimeCircuit n p).depth ≤
      54 + 34 * Nat.clog 2 (2 * (Nat.clog 2 (p + 1) + Nat.clog 2 n) + 5) + 13 * Nat.clog 2 n := by
  set b := Nat.clog 2 (p + 1)
  unfold modPrimeCircuit
  dsimp only
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte]
    exact (depth_wordConstCircuit_le 0 _).trans (by omega)
  · simp only [hn, ↓reduceIte]
    set C := Nat.clog 2 (2 * (b + Nat.clog 2 n) + 5)
    have hC1 : Nat.clog 2 (b + Nat.clog 2 n + 1) ≤ C := Nat.clog_mono_right 2 (by omega)
    have hC2 : Nat.clog 2 (b + 2) ≤ C := Nat.clog_mono_right 2 (by omega)
    have hbar := depth_barrettConstCircuit_le (b + Nat.clog 2 n) b p
    have hit : (iteratedAddCircuit n b).depth ≤ 9 + 2 * C + 13 * Nat.clog 2 n := by
      have h := depth_iteratedAddCircuit_le (k := n) (n := b)
      split_ifs at h <;> omega
    have hcat : (concatCircuits n fun j : Fin n =>
        scaleBitByConstCircuit n b j (2 ^ j.val % p)).depth ≤ 1 :=
      depth_concatCircuits_le _ _ fun _ => depth_scaleBitByConstCircuit_le _ _ _ _
    change _ ≤ 54 + 34 * C + 13 * Nat.clog 2 n
    refine (depth_comp_le_add hbar (depth_comp_le_add hit hcat)).trans (by omega)

end Papers.arxiv_2205_05594
