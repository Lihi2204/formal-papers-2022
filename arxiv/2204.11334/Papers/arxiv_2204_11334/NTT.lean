module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehong Wang, Dennis Sylvester, Hun-Seok
   Kim, David Blaauw, "Hardware Acceleration for Third-Generation FHE and PSI Based on It",
   arXiv:2204.11334, https://arxiv.org/abs/2204.11334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Foundations.Algebra.DFT
public import CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negacyclic NTT / INTT Algorithms, Barrett Reduction, and Pipeline Analysis

Formalization of Section 2.2.3 (NTT and INTT), Section 4.1 (Barrett reduction), Section 4.4
(Asymmetric vs. Symmetric INTT/NTT Compute Pipeline Analysis), Appendix D (`alg:alg1`, INTT),
and Appendix E (`alg:alg2`, NTT) of
*Hardware Acceleration for Third-Generation FHE and PSI Based on It* (`arXiv:2204.11334`).

## Main definitions

* `bitRev`, `bitRevEquiv`, `twiddleTable`: `k`-bit reversal permutation and bit-reversed
  twiddle factor table `TF[idx] = ψ^(bitRev k idx)`.
* `ctStage`, `nttAux`, `ntt`: Cooley–Tukey iterative negacyclic NTT (`alg:alg2`, repaired loop
  initialization `m ← 1`).
* `nttLiteral`: literal `alg:alg2` from `main.tex:651` with `m ← N` (`m < N` executes 0 times).
* `gsStage`, `inttAux`, `intt`: Gentleman–Sande iterative negacyclic INTT (`alg:alg1`,
  `main.tex:616-642`).
* `barrettReduce`: standard Barrett modular reduction (`main.tex:322`).
* `PipelineConfig`, `oneNTTLatency`, `symTFMemory`, `asymTFMemory`, `symPolyBuffers`,
  `asymPolyBuffers`, `symPolyMultUnits`, `asymPolyMultUnits`, `symRuntimeUtilization`:
  Section 4.4 compute pipeline analysis.

## Main results

* `nttLiteral_eq_id`, `nttLiteral_counterexample`: Formalization Note proving that the literal
  loop initialization `m ← N; m < N` in `alg:alg2` (`main.tex:651`) yields the identity map and
  fails negacyclic NTT evaluation and convolution.
* `ntt_spec`, `ntt_eq_dft_twist`: exact evaluation formula
  `ntt k ψ a j = ∑ i, a[i] · ψ^((2 · bitRev k j + 1) · i)` and bridge to `Cslib.dft` and
  `IsPrincipalRoot`.
* `intt_ntt`, `ntt_intt`: exact left and right inversion between Algorithm 1 (`intt`) and
  repaired Algorithm 2 (`ntt`).
* `ntt_negacyclicMul`, `intt_ntt_mul`: **Negacyclic Convolution Theorem** over any commutative
  ring with `ψ^(2^k) = -1` and invertible `2^k`.
* `exists_negacyclic_root_zmod`: existence of a primitive `2N`-th root `ψ` with `ψ^N = -1` and
  `N⁻¹` in `ZMod Q` for every prime `Q ≡ 1 (mod 2N)`.
* `barrettReduce_eq_mod`: exact correctness of Barrett reduction.
* `asym_tfMemory_reduction`, `asym_polyBuffers_half`, `asym_polyMult_reduction`,
  `symRuntimeUtilization_lt_one`: exact Section 4.4 resource and utilization comparisons.
-/

public section

namespace Papers.arxiv_2204_11334

open Cslib

/-! ### Bit reversal and twiddle factor tables -/

/-- `k`-bit reversal of the low `k` bits of `n`. -/
def bitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (n % 2) * 2 ^ k + bitRev k (n / 2)

/-- `bitRev k n < 2 ^ k` for all `k, n`. -/
theorem bitRev_lt (k n : ℕ) : bitRev k n < 2 ^ k := by
  induction k generalizing n with
  | zero => simp [bitRev]
  | succ k ih =>
    rw [bitRev, pow_succ, mul_two]
    have hmod : n % 2 ≤ 1 := by omega
    have hmul : (n % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hmod
    have hrec := ih (n / 2)
    omega

/-- Bit reversal of an even number `2 * n` drops the zero LSB. -/
theorem bitRev_two_mul (k n : ℕ) : bitRev (k + 1) (2 * n) = bitRev k n := by
  simp [bitRev]

/-- Bit reversal of an odd number `2 * n + 1` places the LSB `1` in position `k`. -/
theorem bitRev_two_mul_add_one (k n : ℕ) : bitRev (k + 1) (2 * n + 1) = 2 ^ k + bitRev k n := by
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [bitRev, hmod, hdiv]

/-- Zero-padding a `k`-bit number `x < 2^k` to `k + 1` bits doubles its bit reversal. -/
theorem bitRev_succ_of_lt (k x : ℕ) (hx : x < 2 ^ k) : bitRev (k + 1) x = 2 * bitRev k x := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0
    rfl
  | succ k ih =>
    conv_lhs => rw [bitRev]
    conv_rhs => rw [bitRev]
    rw [ih (x / 2) (by rw [pow_succ'] at hx; omega), pow_succ]
    ring

/-- Setting bit `k` of a `k`-bit number `n < 2 ^ k` sets bit `0` of its `(k + 1)`-bit reversal. -/
theorem bitRev_add_two_pow (k n : ℕ) (hn : n < 2 ^ k) :
    bitRev (k + 1) (2 ^ k + n) = 2 * bitRev k n + 1 := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | succ k ih =>
    have hmod : (2 ^ (k + 1) + n) % 2 = n % 2 := by
      rw [pow_succ', Nat.mul_add_mod]
    have hdiv : (2 ^ (k + 1) + n) / 2 = 2 ^ k + n / 2 := by
      rw [pow_succ', Nat.mul_add_div (by omega)]
    conv_lhs => rw [bitRev]
    conv_rhs => rw [bitRev]
    rw [hmod, hdiv, ih (n / 2) (by rw [pow_succ'] at hn; omega), pow_succ]
    ring

/-- Key twiddle-index identity for Cooley–Tukey / Gentleman–Sande NTT stages (`s < k`, `i < 2^s`):
`bitRev k (2^s + i) = 2^(k - s - 1) * (2 * bitRev s i + 1)`. -/
theorem bitRev_stage_twiddle {k s i : ℕ} (hs : s < k) (hi : i < 2 ^ s) :
    bitRev k (2 ^ s + i) = 2 ^ (k - s - 1) * (2 * bitRev s i + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = (s + 1) + d := ⟨k - s - 1, by omega⟩
  have hsub : s + 1 + d - s - 1 = d := by omega
  rw [hsub]
  clear hs hsub
  induction d with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul]
    exact bitRev_add_two_pow s i hi
  | succ d ih =>
    have hlt : 2 ^ s + i < 2 ^ (s + 1 + d) := by
      have h1 : 2 ^ s + i < 2 ^ (s + 1) := by rw [pow_succ, mul_two]; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [show s + 1 + (d + 1) = (s + 1 + d) + 1 by omega,
      bitRev_succ_of_lt _ _ hlt, ih, pow_succ']
    ring

/-- `bitRev k` is an involution on `[0, 2^k)`. -/
theorem bitRev_bitRev (k n : ℕ) (hn : n < 2 ^ k) : bitRev k (bitRev k n) = n := by
  induction k generalizing n with
  | zero => simp [bitRev]; omega
  | succ k ih =>
    conv_lhs => arg 2; rw [bitRev]
    by_cases hpar : n % 2 = 0
    · rw [hpar, zero_mul, zero_add, bitRev_succ_of_lt k _ (bitRev_lt k (n / 2)),
        ih (n / 2) (by rw [pow_succ'] at hn; omega)]
      omega
    · have hpar1 : n % 2 = 1 := by omega
      rw [hpar1, one_mul, bitRev_add_two_pow k _ (bitRev_lt k (n / 2)),
        ih (n / 2) (by rw [pow_succ'] at hn; omega)]
      omega

/-- The `k`-bit reversal equivalence on `Fin (2^k)`. -/
def bitRevEquiv (k : ℕ) : Fin (2 ^ k) ≃ Fin (2 ^ k) where
  toFun j := ⟨bitRev k j.val, bitRev_lt k j.val⟩
  invFun j := ⟨bitRev k j.val, bitRev_lt k j.val⟩
  left_inv j := Fin.ext (bitRev_bitRev k j.val j.isLt)
  right_inv j := Fin.ext (bitRev_bitRev k j.val j.isLt)

@[simp]
theorem bitRevEquiv_apply_val (k : ℕ) (j : Fin (2 ^ k)) :
    (bitRevEquiv k j).val = bitRev k j.val := by
  rfl

/-- Bit-reversed twiddle factor table `TF[idx] = ψ^(bitRev k idx)` (`alg:alg1`, `alg:alg2`). -/
def twiddleTable {R : Type*} [Monoid R] (k : ℕ) (ψ : R) (idx : Fin (2 ^ k)) : R :=
  ψ ^ (bitRev k idx.val)

@[simp]
theorem twiddleTable_apply {R : Type*} [Monoid R] (k : ℕ) (ψ : R) (idx : Fin (2 ^ k)) :
    twiddleTable k ψ idx = ψ ^ (bitRev k idx.val) := by
  rfl

/-! ### Cooley–Tukey NTT (Algorithm 2) and Gentleman–Sande INTT (Algorithm 1) -/

private theorem stage_mul_eq {k s : ℕ} (hs : s < k) :
    2 ^ s * (2 * 2 ^ (k - s - 1)) = 2 ^ k := by
  rw [show 2 * 2 ^ (k - s - 1) = 2 ^ (k - s) by
    rw [← pow_succ', show k - s - 1 + 1 = k - s by omega], ← pow_add,
    Nat.add_sub_cancel' (Nat.le_of_lt hs)]

private theorem stage_div_lt {k s : ℕ} (hs : s < k) (idx : Fin (2 ^ k)) :
    idx.val / (2 * 2 ^ (k - s - 1)) < 2 ^ s := by
  have hlt : idx.val < 2 ^ s * (2 * 2 ^ (k - s - 1)) :=
    lt_of_lt_of_eq idx.isLt (stage_mul_eq hs).symm
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hlt

private theorem stage_twiddle_lt {k s : ℕ} (hs : s < k) (idx : Fin (2 ^ k)) :
    2 ^ s + idx.val / (2 * 2 ^ (k - s - 1)) < 2 ^ k := by
  have hi := stage_div_lt hs idx
  have h1 : 2 ^ s + idx.val / (2 * 2 ^ (k - s - 1)) < 2 ^ (s + 1) := by
    rw [pow_succ, mul_two]; omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hs)

private theorem stage_partner_add_lt {k s : ℕ} (hs : s < k) (idx : Fin (2 ^ k))
    (hoff : idx.val % (2 * 2 ^ (k - s - 1)) < 2 ^ (k - s - 1)) :
    idx.val + 2 ^ (k - s - 1) < 2 ^ k := by
  set t := 2 ^ (k - s - 1)
  have ht2 : 2 ^ s * (2 * t) = 2 ^ k := stage_mul_eq hs
  have hi : idx.val / (2 * t) + 1 ≤ 2 ^ s := stage_div_lt hs idx
  have hdiv := Nat.div_add_mod idx.val (2 * t)
  calc idx.val + t
      = 2 * t * (idx.val / (2 * t)) + idx.val % (2 * t) + t := by omega
    _ < 2 * t * (idx.val / (2 * t)) + 2 * t := by omega
    _ = (idx.val / (2 * t) + 1) * (2 * t) := by ring
    _ ≤ 2 ^ s * (2 * t) := Nat.mul_le_mul_right _ hi
    _ = 2 ^ k := ht2

/-- One outer-loop stage `s < k` (`m = 2^s`, `t = 2^(k - s - 1)`) of the Cooley–Tukey negacyclic
NTT (`alg:alg2`, `main.tex:653-664`). -/
def ctStage {R : Type*} [Ring R] (k s : ℕ) (hs : s < k) (TF : Fin (2 ^ k) → R)
    (a : Fin (2 ^ k) → R) (idx : Fin (2 ^ k)) : R :=
  let t := 2 ^ (k - s - 1)
  let S := TF ⟨2 ^ s + idx.val / (2 * t), stage_twiddle_lt hs idx⟩
  if h : idx.val % (2 * t) < t then
    a idx + a ⟨idx.val + t, stage_partner_add_lt hs idx h⟩ * S
  else
    a ⟨idx.val - t, lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩ - a idx * S

/-- First `s` stages (`0, ..., s - 1`) of Cooley–Tukey NTT. -/
def nttAux {R : Type*} [Ring R] (k : ℕ) (TF : Fin (2 ^ k) → R) :
    ∀ (s : ℕ), s ≤ k → (Fin (2 ^ k) → R) → (Fin (2 ^ k) → R)
  | 0, _, a => a
  | s + 1, hs, a => ctStage k s hs TF (nttAux k TF s (Nat.le_of_succ_le hs) a)

/-- Repaired Algorithm 2 (`alg:alg2`, `main.tex:646-667`, with loop initialization `m ← 1`):
iterative Cooley–Tukey negacyclic NTT outputting in bit-reversed order. -/
def ntt {R : Type*} [Ring R] (k : ℕ) (ψ : R) (a : Fin (2 ^ k) → R) : Fin (2 ^ k) → R :=
  nttAux k (twiddleTable k ψ) k le_rfl a

/-- Literal Algorithm 2 (`alg:alg2`, `main.tex:651`): initializes `m ← N` with loop condition
`m < N`, so the loop guard is immediately false and the procedure returns `a` unchanged. -/
def nttLiteral {R : Type*} [Ring R] (k : ℕ) (_ψ : R) (a : Fin (2 ^ k) → R) : Fin (2 ^ k) → R :=
  if 2 ^ k < 2 ^ k then ntt k _ψ a else a

/-- Formalization Note (`main.tex:651`): literal Algorithm 2 (`for m ← N; m < N; m ← 2m`) executes
zero iterations and is identically the identity function. -/
theorem nttLiteral_eq_id {R : Type*} [Ring R] (k : ℕ) (ψ : R) (a : Fin (2 ^ k) → R) :
    nttLiteral k ψ a = a := by
  simp [nttLiteral]

/-- One outer-loop stage `s < k` (`h = 2^s`, `t = 2^(k - s - 1)`) of the Gentleman–Sande
negacyclic INTT (`alg:alg1`, `main.tex:624-635`). -/
def gsStage {R : Type*} [Ring R] (k s : ℕ) (hs : s < k) (TFInv : Fin (2 ^ k) → R)
    (a : Fin (2 ^ k) → R) (idx : Fin (2 ^ k)) : R :=
  let t := 2 ^ (k - s - 1)
  let S := TFInv ⟨2 ^ s + idx.val / (2 * t), stage_twiddle_lt hs idx⟩
  if h : idx.val % (2 * t) < t then
    a idx + a ⟨idx.val + t, stage_partner_add_lt hs idx h⟩
  else
    (a ⟨idx.val - t, lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩ - a idx) * S

/-- Unscaled Gentleman–Sande INTT executing stages `s - 1, s - 2, ..., 0` (`alg:alg1`). -/
def inttAux {R : Type*} [Ring R] (k : ℕ) (TFInv : Fin (2 ^ k) → R) :
    ∀ (s : ℕ), s ≤ k → (Fin (2 ^ k) → R) → (Fin (2 ^ k) → R)
  | 0, _, a => a
  | s + 1, hs, a => inttAux k TFInv s (Nat.le_of_succ_le hs) (gsStage k s hs TFInv a)

/-- Algorithm 1 (`alg:alg1`, `main.tex:616-642`): iterative Gentleman–Sande negacyclic INTT with
final scaling by `invN = N⁻¹`. -/
def intt {R : Type*} [Ring R] (k : ℕ) (ψInv invN : R) (a : Fin (2 ^ k) → R) : Fin (2 ^ k) → R :=
  fun j => inttAux k (twiddleTable k ψInv) k le_rfl a j * invN

/-! ### Stage-by-stage duality and exact inversion (`intt_ntt`, `ntt_intt`) -/

private theorem ctStage_smul {R : Type*} [CommRing R] (k s : ℕ) (hs : s < k)
    (TF : Fin (2 ^ k) → R) (c : R) (a : Fin (2 ^ k) → R) :
    ctStage k s hs TF (fun j => c * a j) = fun j => c * ctStage k s hs TF a j := by
  funext idx
  simp only [ctStage]
  split_ifs <;> ring

private theorem gsStage_smul {R : Type*} [CommRing R] (k s : ℕ) (hs : s < k)
    (TFInv : Fin (2 ^ k) → R) (c : R) (a : Fin (2 ^ k) → R) :
    gsStage k s hs TFInv (fun j => c * a j) = fun j => c * gsStage k s hs TFInv a j := by
  funext idx
  simp only [gsStage]
  split_ifs <;> ring

private theorem gsStage_ctStage {R : Type*} [CommRing R] (k s : ℕ) (hs : s < k)
    (TF TFInv : Fin (2 ^ k) → R) (hinv : ∀ r, TF r * TFInv r = 1) (a : Fin (2 ^ k) → R) :
    gsStage k s hs TFInv (ctStage k s hs TF a) = fun j => (2 : R) * a j := by
  funext idx
  set t := 2 ^ (k - s - 1)
  have htpos : 0 < t := Nat.two_pow_pos _
  simp only [gsStage, ctStage]
  by_cases h : idx.val % (2 * t) < t
  · have hdiv := Nat.div_add_mod idx.val (2 * t)
    have hEq : idx.val + t = (idx.val % (2 * t) + t) + (2 * t) * (idx.val / (2 * t)) := by omega
    have hpartner_div : (idx.val + t) / (2 * t) = idx.val / (2 * t) := by
      rw [hEq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have hpartner_mod : (idx.val + t) % (2 * t) = idx.val % (2 * t) + t := by
      rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hnot : ¬(idx.val + t) % (2 * t) < t := by omega
    have hsub_eq : (⟨idx.val + t - t, lt_of_le_of_lt (Nat.sub_le _ _)
        (stage_partner_add_lt hs idx h)⟩ : Fin (2 ^ k)) = idx := Fin.ext (by dsimp; omega)
    have htf_eq : (⟨2 ^ s + (idx.val + t) / (2 * t),
        stage_twiddle_lt hs ⟨idx.val + t, stage_partner_add_lt hs idx h⟩⟩ : Fin (2 ^ k)) =
        ⟨2 ^ s + idx.val / (2 * t), stage_twiddle_lt hs idx⟩ := by
      ext; dsimp; rw [hpartner_div]
    rw [dite_eq_left h, dite_eq_left h, dite_eq_right hnot, hsub_eq, htf_eq]
    ring
  · have hdiv := Nat.div_add_mod idx.val (2 * t)
    have hmod_lt : idx.val % (2 * t) < 2 * t := Nat.mod_lt _ (by omega)
    have hge : t ≤ idx.val := by omega
    have hEq : idx.val - t = (idx.val % (2 * t) - t) + (2 * t) * (idx.val / (2 * t)) := by omega
    have hpartner_div : (idx.val - t) / (2 * t) = idx.val / (2 * t) := by
      rw [hEq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have hpartner_mod : (idx.val - t) % (2 * t) = idx.val % (2 * t) - t := by
      rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hlt' : (idx.val - t) % (2 * t) < t := by omega
    have hadd_eq : (⟨idx.val - t + t, stage_partner_add_lt hs
        ⟨idx.val - t, lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩ hlt'⟩ : Fin (2 ^ k)) = idx :=
      Fin.ext (by dsimp; omega)
    have htf_eq : (⟨2 ^ s + (idx.val - t) / (2 * t),
        stage_twiddle_lt hs ⟨idx.val - t, lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩⟩ :
          Fin (2 ^ k)) =
        ⟨2 ^ s + idx.val / (2 * t), stage_twiddle_lt hs idx⟩ := by
      ext; dsimp; rw [hpartner_div]
    rw [dite_eq_right h, dite_eq_left hlt', dite_eq_right h, hadd_eq, htf_eq]
    have hS := hinv ⟨2 ^ s + idx.val / (2 * t), stage_twiddle_lt hs idx⟩
    calc (a ⟨idx.val - t, _⟩ + a idx * TF _ - (a ⟨idx.val - t, _⟩ - a idx * TF _)) * TFInv _
        = (2 : R) * a idx * (TF _ * TFInv _) := by ring
      _ = (2 : R) * a idx * 1 := by rw [hS]
      _ = (2 : R) * a idx := mul_one _

private theorem ctStage_gsStage {R : Type*} [CommRing R] (k s : ℕ) (hs : s < k)
    (TF TFInv : Fin (2 ^ k) → R) (hinv : ∀ r, TF r * TFInv r = 1) (a : Fin (2 ^ k) → R) :
    ctStage k s hs TF (gsStage k s hs TFInv a) = fun j => (2 : R) * a j := by
  funext idx
  set t := 2 ^ (k - s - 1)
  have htpos : 0 < t := Nat.two_pow_pos _
  simp only [ctStage, gsStage]
  by_cases h : idx.val % (2 * t) < t
  · have hdiv := Nat.div_add_mod idx.val (2 * t)
    have hEq : idx.val + t = (idx.val % (2 * t) + t) + (2 * t) * (idx.val / (2 * t)) := by omega
    have hpartner_div : (idx.val + t) / (2 * t) = idx.val / (2 * t) := by
      rw [hEq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have hpartner_mod : (idx.val + t) % (2 * t) = idx.val % (2 * t) + t := by
      rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hnot : ¬(idx.val + t) % (2 * t) < t := by omega
    have hsub_eq : (⟨idx.val + t - t, lt_of_le_of_lt (Nat.sub_le _ _)
        (stage_partner_add_lt hs idx h)⟩ : Fin (2 ^ k)) = idx := Fin.ext (by dsimp; omega)
    have htf_eq : (⟨2 ^ s + (idx.val + t) / (2 * t),
        stage_twiddle_lt hs ⟨idx.val + t, stage_partner_add_lt hs idx h⟩⟩ : Fin (2 ^ k)) =
        ⟨2 ^ s + idx.val / (2 * t), stage_twiddle_lt hs idx⟩ := by
      ext; dsimp; rw [hpartner_div]
    rw [dite_eq_left h, dite_eq_left h, dite_eq_right hnot, hsub_eq, htf_eq]
    have hS := hinv ⟨2 ^ s + idx.val / (2 * t), stage_twiddle_lt hs idx⟩
    calc a idx + a ⟨idx.val + t, _⟩ + (a idx - a ⟨idx.val + t, _⟩) * TFInv _ * TF _
        = a idx + a ⟨idx.val + t, _⟩ + (a idx - a ⟨idx.val + t, _⟩) * (TF _ * TFInv _) := by ring
      _ = a idx + a ⟨idx.val + t, _⟩ + (a idx - a ⟨idx.val + t, _⟩) * 1 := by rw [hS]
      _ = (2 : R) * a idx := by ring
  · have hdiv := Nat.div_add_mod idx.val (2 * t)
    have hmod_lt : idx.val % (2 * t) < 2 * t := Nat.mod_lt _ (by omega)
    have hge : t ≤ idx.val := by omega
    have hEq : idx.val - t = (idx.val % (2 * t) - t) + (2 * t) * (idx.val / (2 * t)) := by omega
    have hpartner_div : (idx.val - t) / (2 * t) = idx.val / (2 * t) := by
      rw [hEq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have hpartner_mod : (idx.val - t) % (2 * t) = idx.val % (2 * t) - t := by
      rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hlt' : (idx.val - t) % (2 * t) < t := by omega
    have hadd_eq : (⟨idx.val - t + t, stage_partner_add_lt hs
        ⟨idx.val - t, lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩ hlt'⟩ : Fin (2 ^ k)) = idx :=
      Fin.ext (by dsimp; omega)
    rw [dite_eq_right h, dite_eq_left hlt', dite_eq_right h, hadd_eq]
    have hS := hinv ⟨2 ^ s + idx.val / (2 * t), stage_twiddle_lt hs idx⟩
    calc a ⟨idx.val - t, _⟩ + a idx - (a ⟨idx.val - t, _⟩ - a idx) * TFInv _ * TF _
        = a ⟨idx.val - t, _⟩ + a idx - (a ⟨idx.val - t, _⟩ - a idx) * (TF _ * TFInv _) := by ring
      _ = a ⟨idx.val - t, _⟩ + a idx - (a ⟨idx.val - t, _⟩ - a idx) * 1 := by rw [hS]
      _ = (2 : R) * a idx := by ring

private theorem inttAux_smul {R : Type*} [CommRing R] (k : ℕ) (TFInv : Fin (2 ^ k) → R)
    (s : ℕ) (hs : s ≤ k) (c : R) (a : Fin (2 ^ k) → R) :
    inttAux k TFInv s hs (fun j => c * a j) = fun j => c * inttAux k TFInv s hs a j := by
  induction s generalizing a with
  | zero => rfl
  | succ s ih =>
    simp only [inttAux]
    rw [gsStage_smul, ih]

private theorem nttAux_smul {R : Type*} [CommRing R] (k : ℕ) (TF : Fin (2 ^ k) → R)
    (s : ℕ) (hs : s ≤ k) (c : R) (a : Fin (2 ^ k) → R) :
    nttAux k TF s hs (fun j => c * a j) = fun j => c * nttAux k TF s hs a j := by
  induction s generalizing a with
  | zero => rfl
  | succ s ih =>
    simp only [nttAux]
    rw [ih, ctStage_smul]

private theorem inttAux_nttAux {R : Type*} [CommRing R] (k : ℕ)
    (TF TFInv : Fin (2 ^ k) → R) (hinv : ∀ r, TF r * TFInv r = 1)
    (s : ℕ) (hs : s ≤ k) (a : Fin (2 ^ k) → R) :
    inttAux k TFInv s hs (nttAux k TF s hs a) = fun j => ((2 ^ s : ℕ) : R) * a j := by
  induction s with
  | zero => simp [inttAux, nttAux]
  | succ s ih =>
    simp only [inttAux, nttAux]
    rw [gsStage_ctStage k s hs TF TFInv hinv, inttAux_smul, ih]
    funext j
    simp only [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    ring

private theorem nttAux_inttAux {R : Type*} [CommRing R] (k : ℕ)
    (TF TFInv : Fin (2 ^ k) → R) (hinv : ∀ r, TF r * TFInv r = 1)
    (s : ℕ) (hs : s ≤ k) (a : Fin (2 ^ k) → R) :
    nttAux k TF s hs (inttAux k TFInv s hs a) = fun j => ((2 ^ s : ℕ) : R) * a j := by
  induction s generalizing a with
  | zero => simp [inttAux, nttAux]
  | succ s ih =>
    simp only [inttAux, nttAux]
    rw [ih, ctStage_smul, ctStage_gsStage k s hs TF TFInv hinv]
    funext j
    simp only [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- **Algorithm 1 inverts Algorithm 2** (`alg:alg1`, `alg:alg2`): `INTT(NTT(a)) = a` whenever
`ψ · ψInv = 1` and `2^k · invN = 1`. -/
theorem intt_ntt {R : Type*} [CommRing R] (k : ℕ) {ψ ψInv invN : R}
    (hψ : ψ * ψInv = 1) (hN : ((2 ^ k : ℕ) : R) * invN = 1) (a : Fin (2 ^ k) → R) :
    intt k ψInv invN (ntt k ψ a) = a := by
  have hTF : ∀ r : Fin (2 ^ k), twiddleTable k ψ r * twiddleTable k ψInv r = 1 := fun r => by
    simp only [twiddleTable_apply, ← mul_pow, hψ, one_pow]
  funext j
  simp only [intt, ntt, inttAux_nttAux k _ _ hTF k le_rfl a]
  rw [mul_right_comm, hN, one_mul]

/-- **Algorithm 2 inverts Algorithm 1** (`alg:alg1`, `alg:alg2`): `NTT(INTT(y)) = y` whenever
`ψ · ψInv = 1` and `2^k · invN = 1`. -/
theorem ntt_intt {R : Type*} [CommRing R] (k : ℕ) {ψ ψInv invN : R}
    (hψ : ψ * ψInv = 1) (hN : ((2 ^ k : ℕ) : R) * invN = 1) (y : Fin (2 ^ k) → R) :
    ntt k ψ (intt k ψInv invN y) = y := by
  have hTF : ∀ r : Fin (2 ^ k), twiddleTable k ψ r * twiddleTable k ψInv r = 1 := fun r => by
    simp only [twiddleTable_apply, ← mul_pow, hψ, one_pow]
  have hsmul : intt k ψInv invN y =
      fun j => invN * inttAux k (twiddleTable k ψInv) k le_rfl y j := by
    funext j; simp only [intt, mul_comm]
  rw [ntt, hsmul, nttAux_smul, nttAux_inttAux k _ _ hTF k le_rfl y]
  funext j
  rw [← mul_assoc, mul_comm invN, hN, one_mul]

/-! ### Exact NTT Evaluation Specification and Negacyclic Convolution Theorem -/

private theorem sum_fin_two_mul_ntt {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ j : Fin (2 * n), f j =
      (∑ j : Fin n, f ⟨2 * j.val, by omega⟩) + (∑ j : Fin n, f ⟨2 * j.val + 1, by omega⟩) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := fun x => match x with
        | Sum.inl j => ⟨2 * j.val, by omega⟩
        | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
      invFun := fun j =>
        if h : j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩
        else Sum.inr ⟨j.val / 2, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl j => simp
        | inr j => simp [show (2 * j.val + 1) / 2 = j.val by omega]
      right_inv := fun j => by
        by_cases h : j.val % 2 = 0
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  rfl

private theorem block_idx_lt {k s : ℕ} (hs : s ≤ k) {i r : ℕ} (hi : i < 2 ^ s)
    (hr : r < 2 ^ (k - s)) :
    i * 2 ^ (k - s) + r < 2 ^ k := by
  have hpow : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by rw [← pow_add, Nat.add_sub_cancel' hs]
  have hi1 : i + 1 ≤ 2 ^ s := hi
  calc i * 2 ^ (k - s) + r
      < i * 2 ^ (k - s) + 2 ^ (k - s) := Nat.add_lt_add_left hr _
    _ = (i + 1) * 2 ^ (k - s) := by ring
    _ ≤ 2 ^ s * 2 ^ (k - s) := Nat.mul_le_mul_right _ hi1
    _ = 2 ^ k := hpow

/-- Loop invariant after `s ≤ k` stages of Cooley–Tukey NTT (`alg:alg2`). -/
private theorem nttAux_spec {R : Type*} [CommRing R] (k : ℕ) {ψ : R} (hψ : ψ ^ (2 ^ k) = -1)
    (a : Fin (2 ^ k) → R) (s : ℕ) (hs : s ≤ k) (i : Fin (2 ^ s)) (r : Fin (2 ^ (k - s))) :
    nttAux k (twiddleTable k ψ) s hs a ⟨i.val * 2 ^ (k - s) + r.val,
        block_idx_lt hs i.isLt r.isLt⟩ =
      ∑ q : Fin (2 ^ s),
        a ⟨q.val * 2 ^ (k - s) + r.val, block_idx_lt hs q.isLt r.isLt⟩ *
        (ψ ^ ((2 * bitRev s i.val + 1) * 2 ^ (k - s))) ^ q.val := by
  induction s with
  | zero =>
    have hi0 : i.val = 0 := by omega
    rw [Fintype.sum_eq_single (⟨0, by simp⟩ : Fin (2 ^ 0))]
    · simp only [nttAux, hi0, zero_mul, zero_add, pow_zero, mul_one]
    · intro q hq
      exact absurd (Fin.ext (by omega)) hq
  | succ s ih =>
    have hsLt : s < k := hs
    set t := 2 ^ (k - s - 1)
    have ht_eq : 2 ^ (k - (s + 1)) = t := rfl
    have h2t : 2 * t = 2 ^ (k - s) := by
      dsimp [t]
      rw [← pow_succ', show k - s - 1 + 1 = k - s by omega]
    have htpos : 0 < t := Nat.two_pow_pos _
    have hi_lt : i.val < 2 * 2 ^ s := lt_of_lt_of_eq i.isLt (pow_succ' 2 s)
    let i0 : Fin (2 ^ s) := ⟨i.val / 2, by omega⟩
    have hr_lt : r.val < t := lt_of_lt_of_eq r.isLt ht_eq
    let rLo : Fin (2 ^ (k - s)) := ⟨r.val, by rw [← h2t]; omega⟩
    let rHi : Fin (2 ^ (k - s)) := ⟨r.val + t, by rw [← h2t]; omega⟩
    let idxCur : Fin (2 ^ k) := ⟨i.val * 2 ^ (k - (s + 1)) + r.val, block_idx_lt hs i.isLt r.isLt⟩
    have hmi : 2 ^ s + i0.val < 2 ^ k := by
      have h1 : 2 ^ s + i0.val < 2 ^ (s + 1) := by rw [pow_succ, mul_two]; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hsLt)
    have hS : twiddleTable k ψ ⟨2 ^ s + i0.val, hmi⟩ =
        ψ ^ ((2 * bitRev s i0.val + 1) * t) := by
      rw [twiddleTable_apply, bitRev_stage_twiddle hsLt i0.isLt, mul_comm]
    set ζ : R := ψ ^ ((2 * bitRev s i0.val + 1) * t)
    have hζsq : ζ ^ 2 = ψ ^ ((2 * bitRev s i0.val + 1) * 2 ^ (k - s)) := by
      dsimp [ζ]
      rw [← pow_mul, ← h2t]
      congr 1
      ring
    have hU := ih (Nat.le_of_lt hsLt) i0 rLo
    have hV := ih (Nat.le_of_lt hsLt) i0 rHi
    have hsplit : ∀ c : R,
        (∑ q : Fin (2 ^ s),
          a ⟨q.val * 2 ^ (k - s) + rLo.val, block_idx_lt (Nat.le_of_lt hsLt) q.isLt rLo.isLt⟩ *
            (c ^ 2) ^ q.val) +
        (∑ q : Fin (2 ^ s),
          a ⟨q.val * 2 ^ (k - s) + rHi.val, block_idx_lt (Nat.le_of_lt hsLt) q.isLt rHi.isLt⟩ *
            (c ^ 2) ^ q.val) * c =
        ∑ q : Fin (2 ^ (s + 1)),
          a ⟨q.val * 2 ^ (k - (s + 1)) + r.val, block_idx_lt hs q.isLt r.isLt⟩ * c ^ q.val := by
      intro c
      let e : Fin (2 ^ (s + 1)) ≃ Fin (2 * 2 ^ s) := finCongr (pow_succ' 2 s)
      rw [← e.symm.sum_comp, sum_fin_two_mul_ntt, Finset.sum_mul]
      dsimp only [e, finCongr_symm, Equiv.coe_fn_mk, Fin.cast_mk]
      congr 1
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [← pow_mul]
        congr 1
        congr 1; ext; dsimp [rLo]
        change q.val * 2 ^ (k - s) + r.val = 2 * q.val * t + r.val
        rw [← h2t]; ring
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [mul_assoc, ← pow_mul, ← pow_succ]
        congr 1
        congr 1; ext; dsimp [rHi]
        change q.val * 2 ^ (k - s) + (r.val + t) = (2 * q.val + 1) * t + r.val
        rw [← h2t]; ring
    change ctStage k s hsLt (twiddleTable k ψ)
      (nttAux k (twiddleTable k ψ) s (Nat.le_of_lt hsLt) a) idxCur = _
    simp only [ctStage]
    by_cases hpar : i.val % 2 = 0
    · have hi_eq : i.val = 2 * i0.val := by dsimp [i0]; omega
      have hidx_val : idxCur.val = i0.val * (2 * t) + r.val := by
        change i.val * t + r.val = i0.val * (2 * t) + r.val
        rw [hi_eq]; ring
      have hdiv : idxCur.val / (2 * t) = i0.val := by
        rw [hidx_val, mul_comm i0.val (2 * t), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : idxCur.val % (2 * t) = r.val := by
        rw [hidx_val, mul_comm i0.val (2 * t), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hlt_cond : idxCur.val % (2 * t) < t := by rw [hmod]; exact hr_lt
      rw [dite_eq_left hlt_cond]
      have hidx1 : idxCur =
          ⟨i0.val * 2 ^ (k - s) + rLo.val,
            block_idx_lt (Nat.le_of_lt hsLt) i0.isLt rLo.isLt⟩ := by
        ext; dsimp [rLo]; rw [← h2t]; exact hidx_val
      have hidx2 : (⟨idxCur.val + t, stage_partner_add_lt hsLt idxCur hlt_cond⟩ : Fin (2 ^ k)) =
          ⟨i0.val * 2 ^ (k - s) + rHi.val,
            block_idx_lt (Nat.le_of_lt hsLt) i0.isLt rHi.isLt⟩ := by
        ext; dsimp [rHi]; rw [← h2t]; omega
      have htf_idx : (⟨2 ^ s + idxCur.val / (2 * t),
            stage_twiddle_lt hsLt idxCur⟩ : Fin (2 ^ k)) = ⟨2 ^ s + i0.val, hmi⟩ := by
        ext; dsimp; rw [hdiv]
      rw [hidx2, htf_idx, hidx1, hU, hV, hS, ← hζsq]
      have hbr : bitRev (s + 1) i.val = bitRev s i0.val := by rw [hi_eq, bitRev_two_mul]
      have hroot : ψ ^ ((2 * bitRev (s + 1) i.val + 1) * 2 ^ (k - (s + 1))) = ζ := by
        rw [hbr]; rfl
      simp_rw [hroot]
      exact hsplit ζ
    · have hi_eq : i.val = 2 * i0.val + 1 := by dsimp [i0]; omega
      have hidx_val : idxCur.val = i0.val * (2 * t) + (r.val + t) := by
        change i.val * t + r.val = i0.val * (2 * t) + (r.val + t)
        rw [hi_eq]; ring
      have hdiv : idxCur.val / (2 * t) = i0.val := by
        rw [hidx_val, mul_comm i0.val (2 * t), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : idxCur.val % (2 * t) = r.val + t := by
        rw [hidx_val, mul_comm i0.val (2 * t), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hnot_cond : ¬idxCur.val % (2 * t) < t := by rw [hmod]; omega
      rw [dite_eq_right hnot_cond]
      have hidx1 : (⟨idxCur.val - t, lt_of_le_of_lt (Nat.sub_le _ _) idxCur.isLt⟩ : Fin (2 ^ k)) =
          ⟨i0.val * 2 ^ (k - s) + rLo.val,
            block_idx_lt (Nat.le_of_lt hsLt) i0.isLt rLo.isLt⟩ := by
        ext; dsimp [rLo]; rw [← h2t]; omega
      have hidx2 : idxCur =
          ⟨i0.val * 2 ^ (k - s) + rHi.val,
            block_idx_lt (Nat.le_of_lt hsLt) i0.isLt rHi.isLt⟩ := by
        ext; dsimp [rHi]; rw [← h2t]; exact hidx_val
      have htf_idx : (⟨2 ^ s + idxCur.val / (2 * t),
            stage_twiddle_lt hsLt idxCur⟩ : Fin (2 ^ k)) = ⟨2 ^ s + i0.val, hmi⟩ := by
        ext; dsimp; rw [hdiv]
      rw [hidx1, htf_idx, hidx2, hU, hV, hS, ← hζsq]
      have hbr : bitRev (s + 1) i.val = 2 ^ s + bitRev s i0.val := by
        rw [hi_eq, bitRev_two_mul_add_one]
      have hroot : ψ ^ ((2 * bitRev (s + 1) i.val + 1) * 2 ^ (k - (s + 1))) = -ζ := by
        rw [hbr]
        have hpow : 2 ^ s * (2 * t) = 2 ^ k := stage_mul_eq hsLt
        have hexp : (2 * (2 ^ s + bitRev s i0.val) + 1) * t =
            2 ^ k + (2 * bitRev s i0.val + 1) * t := by
          calc (2 * (2 ^ s + bitRev s i0.val) + 1) * t
              = 2 ^ s * (2 * t) + (2 * bitRev s i0.val + 1) * t := by ring
            _ = 2 ^ k + (2 * bitRev s i0.val + 1) * t := by rw [hpow]
        change ψ ^ ((2 * (2 ^ s + bitRev s i0.val) + 1) * t) = -ζ
        rw [hexp, pow_add, hψ, neg_one_mul]
      simp_rw [hroot]
      have hstep := hsplit (-ζ)
      rw [neg_sq] at hstep
      calc (∑ q : Fin (2 ^ s),
              a ⟨q.val * 2 ^ (k - s) + rLo.val, _⟩ * (ζ ^ 2) ^ q.val) -
            (∑ q : Fin (2 ^ s),
              a ⟨q.val * 2 ^ (k - s) + rHi.val, _⟩ * (ζ ^ 2) ^ q.val) * ζ
          = (∑ q : Fin (2 ^ s),
              a ⟨q.val * 2 ^ (k - s) + rLo.val, _⟩ * (ζ ^ 2) ^ q.val) +
            (∑ q : Fin (2 ^ s),
              a ⟨q.val * 2 ^ (k - s) + rHi.val, _⟩ * (ζ ^ 2) ^ q.val) * (-ζ) := by ring
        _ = _ := hstep

/-- **Exact specification of repaired Algorithm 2 (`alg:alg2`)**: for `ψ^(2^k) = -1`,
`ntt k ψ a j = ∑ i, a[i] · ψ^((2 · bitRev k j + 1) · i)`. -/
theorem ntt_spec {R : Type*} [CommRing R] (k : ℕ) {ψ : R} (hψ : ψ ^ (2 ^ k) = -1)
    (a : Fin (2 ^ k) → R) (j : Fin (2 ^ k)) :
    ntt k ψ a j = ∑ i : Fin (2 ^ k), a i * ψ ^ ((2 * bitRev k j.val + 1) * i.val) := by
  have h := nttAux_spec k hψ a k le_rfl j ⟨0, by simp⟩
  simpa only [ntt, Nat.sub_self, pow_zero, mul_one, add_zero, Fin.eta, ← pow_mul] using h

/-- Bridge to `Cslib.dft` (`CslibFrontier.Foundations.Algebra.DFT`): negacyclic `ntt` is the
bit-reversed DFT with root `ω = ψ^2` applied to the twisted vector `i ↦ a[i] · ψ^i`. -/
theorem ntt_eq_dft_twist {R : Type*} [CommRing R] (k : ℕ) {ψ : R} (hψ : ψ ^ (2 ^ k) = -1)
    (a : Fin (2 ^ k) → R) (j : Fin (2 ^ k)) :
    ntt k ψ a j = Cslib.dft (ψ ^ 2) (fun i => a i * ψ ^ i.val) (bitRevEquiv k j) := by
  rw [ntt_spec k hψ, Cslib.dft]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bitRevEquiv_apply_val, mul_assoc, ← pow_mul, ← pow_add]
  congr 2
  ring

/-- For `k ≥ 1` and `ψ^(2^k) = -1`, `ω = ψ^2` is a principal `2^k`-th root of unity via
`IsPrincipalRoot.of_pow_two_pow_eq_neg_one`. -/
theorem isPrincipalRoot_sq_of_negacyclic {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) {ψ : R}
    (hψ : ψ ^ (2 ^ k) = -1) :
    IsPrincipalRoot (ψ ^ 2) (2 ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  apply IsPrincipalRoot.of_pow_two_pow_eq_neg_one
  rw [← pow_mul, ← pow_succ']
  exact hψ

private theorem eval_negacyclicMul {R : Type*} [CommRing R] {N : ℕ} {ζ : R} (hζ : ζ ^ N = -1)
    (a b : Fin N → R) :
    (∑ k : Fin N, negacyclicMul a b k * ζ ^ k.val) =
      (∑ i : Fin N, a i * ζ ^ i.val) * (∑ j : Fin N, b j * ζ ^ j.val) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  have hLHS : ∑ k : Fin N, negacyclicMul a b k * ζ ^ k.val =
      ∑ j : Fin N, ∑ k : Fin N, rotMatrix a k j * b j * ζ ^ k.val := by
    calc ∑ k : Fin N, negacyclicMul a b k * ζ ^ k.val
        = ∑ k : Fin N, (∑ j : Fin N, rotMatrix a k j * b j) * ζ ^ k.val := rfl
      _ = ∑ k : Fin N, ∑ j : Fin N, rotMatrix a k j * b j * ζ ^ k.val :=
          Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      _ = ∑ j : Fin N, ∑ k : Fin N, rotMatrix a k j * b j * ζ ^ k.val := Finset.sum_comm
  rw [hLHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine (Fintype.sum_equiv (Equiv.addRight j) _ _ fun i => ?_).symm
  simp only [Equiv.coe_addRight, rotMatrix, Matrix.of_apply]
  by_cases h : N ≤ i.val + j.val
  · have hval : (i + j).val = i.val + j.val - N := by simp only [Fin.val_add_eq_ite, ite_eq_left h]
    have hnot : ¬j.val ≤ (i + j).val := by omega
    have hi : (⟨N + (i + j).val - j.val, by omega⟩ : Fin N) = i := by ext; dsimp; omega
    rw [dite_eq_right hnot, hi]
    have hpow : ζ ^ (i.val + j.val) = -ζ ^ (i + j).val := by
      rw [show i.val + j.val = N + (i + j).val by omega, pow_add, hζ, neg_one_mul]
    calc a i * ζ ^ i.val * (b j * ζ ^ j.val)
        = a i * b j * ζ ^ (i.val + j.val) := by rw [pow_add]; ring
      _ = a i * b j * (-ζ ^ (i + j).val) := by rw [hpow]
      _ = -a i * b j * ζ ^ (i + j).val := by ring
  · have hval : (i + j).val = i.val + j.val := by simp only [Fin.val_add_eq_ite, ite_eq_right h]
    have hle : j.val ≤ (i + j).val := by omega
    have hi : (⟨(i + j).val - j.val, by omega⟩ : Fin N) = i := by ext; dsimp; omega
    rw [dite_eq_left hle, hi, hval, pow_add]
    ring

/-- **Pointwise Multiplicativity of Negacyclic NTT**: `ntt` turns negacyclic multiplication into
elementwise multiplication (`sec:backgroundsub2`, `main.tex:139`). -/
theorem ntt_negacyclicMul {R : Type*} [CommRing R] (k : ℕ) {ψ : R} (hψ : ψ ^ (2 ^ k) = -1)
    (a b : Fin (2 ^ k) → R) (j : Fin (2 ^ k)) :
    ntt k ψ (negacyclicMul a b) j = ntt k ψ a j * ntt k ψ b j := by
  rw [ntt_spec k hψ, ntt_spec k hψ, ntt_spec k hψ]
  let ζ := ψ ^ (2 * bitRev k j.val + 1)
  have hodd : Odd (2 * bitRev k j.val + 1) := ⟨bitRev k j.val, rfl⟩
  have hζ : ζ ^ (2 ^ k) = -1 := by
    dsimp [ζ]
    rw [← pow_mul, mul_comm, pow_mul, hψ]
    exact hodd.neg_one_pow
  have hrew : ∀ v : Fin (2 ^ k) → R,
      ∑ i : Fin (2 ^ k), v i * ψ ^ ((2 * bitRev k j.val + 1) * i.val) =
      ∑ i : Fin (2 ^ k), v i * ζ ^ i.val := fun v =>
    Finset.sum_congr rfl fun i _ => by rw [← pow_mul]
  rw [hrew, hrew, hrew]
  exact eval_negacyclicMul hζ a b

/-- **Negacyclic Convolution Theorem for Algorithms 1 & 2** (`alg:alg1`, `alg:alg2`,
`main.tex:139`): computing `NTT(a) ⊙ NTT(b)` followed by `INTT` produces exact multiplication
`a * b` in `Cslib.Negacyclic R (2^k)`. -/
theorem intt_ntt_mul {R : Type*} [CommRing R] (k : ℕ) {ψ ψInv invN : R}
    (hψ : ψ ^ (2 ^ k) = -1) (hψInv : ψ * ψInv = 1) (hN : ((2 ^ k : ℕ) : R) * invN = 1)
    (a b : Negacyclic R (2 ^ k)) :
    Negacyclic.ofCoeffs
        (intt k ψInv invN (fun j => ntt k ψ a.coeffs j * ntt k ψ b.coeffs j)) =
      a * b := by
  have hpt : (fun j => ntt k ψ a.coeffs j * ntt k ψ b.coeffs j) =
      ntt k ψ (negacyclicMul a.coeffs b.coeffs) :=
    funext fun j => (ntt_negacyclicMul k hψ a.coeffs b.coeffs j).symm
  rw [hpt, intt_ntt k hψInv hN]
  rfl

/-- Formalization Note (`main.tex:651`): concrete counterexample at `Q = 17`, `N = 4` (`k = 2`),
`ψ = 2` (`2^4 = 16 ≡ -1 mod 17`) showing literal Algorithm 2 (`nttLiteral`) fails to compute
the negacyclic NTT, whereas repaired `ntt` / `intt` succeeds. -/
theorem nttLiteral_counterexample :
    let ψ : ZMod 17 := 2
    let ψInv : ZMod 17 := 9
    let inv4 : ZMod 17 := 13
    let a : Fin 4 → ZMod 17 := fun i => if i.val = 1 then 1 else 0
    ψ ^ 4 = -1 ∧ ψ * ψInv = 1 ∧ (4 : ZMod 17) * inv4 = 1 ∧
      nttLiteral 2 ψ a ⟨0, by decide⟩ ≠ ntt 2 ψ a ⟨0, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [nttLiteral_eq_id, ntt_spec 2 (by decide)]
  decide

/-- Existence of a primitive `2N`-th root `ψ` with `ψ^N = -1` and multiplicative inverses
`ψ⁻¹`, `N⁻¹` in `ZMod Q` for any prime `Q ≡ 1 (mod 2N)` (`alg:alg1`, `alg:alg2` preconditions). -/
theorem exists_negacyclic_root_zmod {Q k : ℕ} [Fact (Nat.Prime Q)]
    (hdvd : 2 * 2 ^ k ∣ Q - 1) :
    ∃ ψ ψInv invN : ZMod Q,
      ψ ^ (2 ^ k) = -1 ∧ ψ * ψInv = 1 ∧ ((2 ^ k : ℕ) : ZMod Q) * invN = 1 := by
  have hQprime : Nat.Prime Q := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod Q)ˣ)
  have hordg : orderOf g = Q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hQprime]
  obtain ⟨m, hm⟩ := hdvd
  let u : (ZMod Q)ˣ := g ^ m
  have hu_ord : orderOf u = 2 * 2 ^ k := by
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · have := hQprime.two_le; omega
      · exact hpos
    have hgcd : (2 * 2 ^ k * m).gcd m = m := Nat.gcd_eq_right (dvd_mul_left m _)
    rw [orderOf_pow (n := m) g, hordg, hm, hgcd, Nat.mul_div_cancel _ hm_pos]
  have hu_pow : u ^ (2 * 2 ^ k) = 1 := by
    rw [← hu_ord, pow_orderOf_eq_one]
  have hneg : (u : ZMod Q) ^ (2 ^ k) = -1 := by
    have hsq : ((u : ZMod Q) ^ (2 ^ k)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hu_pow
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exfalso
      have hu1 : u ^ (2 ^ k) = 1 := Units.ext (by simpa using h1)
      have hd : orderOf u ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hu1
      rw [hu_ord] at hd
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have : 2 * 2 ^ k ≤ 2 ^ k := Nat.le_of_dvd hpos hd
      omega
    · exact hm1
  have hNne : ((2 ^ k : ℕ) : ZMod Q) ≠ 0 := by
    intro hzero
    rw [ZMod.natCast_eq_zero_iff] at hzero
    have hlt : 2 ^ k < Q := by
      have hpos : 0 < Q - 1 := by have := hQprime.two_le; omega
      have hle : 2 * 2 ^ k ≤ Q - 1 := Nat.le_of_dvd hpos ⟨m, hm⟩
      omega
    exact absurd (Nat.le_of_dvd (Nat.two_pow_pos k) hzero) (not_le.mpr hlt)
  refine ⟨(u : ZMod Q), ((u⁻¹ : (ZMod Q)ˣ) : ZMod Q), (((2 ^ k : ℕ) : ZMod Q)⁻¹), hneg, ?_, ?_⟩
  · exact_mod_cast Units.mul_inv u
  · exact mul_inv_cancel₀ hNne

/-! ### Barrett Reduction (Section 4.1, `main.tex:322`) -/

/-- Standard Barrett reduction computing `x mod Q` using precomputed reciprocal `μ = 2^k / Q`
and a single conditional subtraction (`main.tex:322`). -/
def barrettReduce (Q k x : ℕ) : ℕ :=
  let μ := 2 ^ k / Q
  let qHat := (x * μ) / 2 ^ k
  let r := x - qHat * Q
  if Q ≤ r then r - Q else r

/-- **Barrett Reduction Correctness**: for `0 < Q` and `x < 2^k` (e.g., `x < Q^2` with
`Q^2 ≤ 2^k`), `barrettReduce Q k x = x % Q`. -/
theorem barrettReduce_eq_mod {Q k x : ℕ} (hQ : 0 < Q) (hx : x < 2 ^ k) :
    barrettReduce Q k x = x % Q := by
  dsimp only [barrettReduce]
  set M := 2 ^ k
  have hMpos : 0 < M := Nat.two_pow_pos k
  set μ := M / Q
  set qHat := (x * μ) / M
  have hμ_le : μ * Q ≤ M := Nat.div_mul_le_self M Q
  have hμ_gt : M < (μ + 1) * Q := by
    have h : Q * μ + M % Q = M := Nat.div_add_mod M Q
    have hmod : M % Q < Q := Nat.mod_lt M hQ
    nlinarith
  have hqHat_le : qHat * Q ≤ x := by
    have h1 : qHat * M ≤ x * μ := Nat.div_mul_le_self (x * μ) M
    have h2 : qHat * Q * M ≤ x * M := by
      calc qHat * Q * M = (qHat * M) * Q := by ring
        _ ≤ (x * μ) * Q := Nat.mul_le_mul_right Q h1
        _ = x * (μ * Q) := by ring
        _ ≤ x * M := Nat.mul_le_mul_left x hμ_le
    exact Nat.le_of_mul_le_mul_right h2 hMpos
  have hqHat_gt : x < (qHat + 2) * Q := by
    have h1 : x * μ < (qHat + 1) * M := by
      have h : M * qHat + (x * μ) % M = x * μ := Nat.div_add_mod (x * μ) M
      have hmod : (x * μ) % M < M := Nat.mod_lt (x * μ) hMpos
      nlinarith
    by_cases hx0 : x = 0
    · subst hx0; positivity
    · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      have h2' : x * M < x * ((μ + 1) * Q) := Nat.mul_lt_mul_of_pos_left hμ_gt hxpos
      have h3 : x * M < (qHat + 2) * Q * M := by
        calc x * M < x * ((μ + 1) * Q) := h2'
          _ = (x * μ) * Q + x * Q := by ring
          _ < ((qHat + 1) * M) * Q + M * Q := by
            have hA : (x * μ) * Q < ((qHat + 1) * M) * Q := Nat.mul_lt_mul_of_pos_right h1 hQ
            have hB : x * Q < M * Q := Nat.mul_lt_mul_of_pos_right hx hQ
            omega
          _ = (qHat + 2) * Q * M := by ring
      exact Nat.lt_of_mul_lt_mul_right h3
  set r := x - qHat * Q
  have hr_lt2Q : r < 2 * Q := by
    rw [add_mul] at hqHat_gt
    omega
  have hdecomp : x = r + qHat * Q := by omega
  have hmod_r : x % Q = r % Q := by
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_right]
  rw [hmod_r]
  split_ifs with hQr
  · have hlt : r - Q < Q := by omega
    have hr : r = (r - Q) + Q := by omega
    conv_rhs => rw [hr]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

/-! ### Section 4.4 Compute Pipeline Analysis: Asymmetric vs. Symmetric INTT/NTT -/

/-- Architectural parameters for the Section 4.4 INTT/NTT compute pipeline analysis
(`main.tex:374-394`): polynomial degree `N = 2^logN`, gadget decomposition length `dc`, and
one-stage latency `osl`. -/
@[ext]
structure PipelineConfig where
  /-- Binary logarithm `log₂(N)` of polynomial degree `N`. -/
  logN : ℕ
  /-- Decomposition length `dc = log_{B_G}(Q)`. -/
  dc : ℕ
  /-- Latency of one NTT/INTT outer-loop stage (`OSL`). -/
  osl : ℕ

/-- Overall latency of one NTT/INTT (`ONL = log₂(N) · OSL`, `main.tex:376`). -/
def oneNTTLatency (cfg : PipelineConfig) : ℕ :=
  cfg.logN * cfg.osl

/-- Initiation interval (cycles per input polynomial) of a single symmetric pipeline (`ONL`). -/
def symSingleInitiationInterval (cfg : PipelineConfig) : ℕ :=
  oneNTTLatency cfg

/-- Initiation interval of the asymmetric pipeline (`dc · OSL`, `main.tex:383`). -/
def asymInitiationInterval (cfg : PipelineConfig) : ℕ :=
  cfg.dc * cfg.osl

/-- Whenever `dc < log₂(N)` and `0 < OSL`, the asymmetric pipeline achieves strictly higher
throughput (smaller initiation interval) than a single symmetric pipeline (`main.tex:383`). -/
theorem asym_higher_throughput_than_single_sym (cfg : PipelineConfig)
    (hdc : cfg.dc < cfg.logN) (hosl : 0 < cfg.osl) :
    asymInitiationInterval cfg < symSingleInitiationInterval cfg :=
  Nat.mul_lt_mul_of_pos_right hdc hosl

/-- Twiddle-factor memory entries in the equal-throughput symmetric pipeline (`log₂(N)` full
copies of size `N = 2^logN`, `main.tex:387`). -/
def symTFMemory (cfg : PipelineConfig) : ℕ :=
  cfg.logN * 2 ^ cfg.logN

/-- Twiddle-factor memory entries in the asymmetric pipelined NTT: stage `s` stores `2^s`
twiddle factors, for a total of `∑_{s < log₂(N)} 2^s = N - 1` (`main.tex:387`). -/
def asymTFMemory (cfg : PipelineConfig) : ℕ :=
  ∑ s ∈ Finset.range cfg.logN, 2 ^ s

/-- Exact closed form: `asymTFMemory cfg = 2^logN - 1` (`main.tex:387`). -/
theorem asymTFMemory_eq (cfg : PipelineConfig) :
    asymTFMemory cfg = 2 ^ cfg.logN - 1 := by
  unfold asymTFMemory
  induction cfg.logN with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, mul_two]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- **Twiddle-factor memory reduction (`main.tex:387`)**: the asymmetric pipelined NTT reduces TF
memory by strictly more than a factor of `log₂(N)` (`> 10×` for `N = 2048` where `log₂(N) = 11`). -/
theorem asym_tfMemory_reduction (cfg : PipelineConfig) (hlog : 0 < cfg.logN) :
    cfg.logN * asymTFMemory cfg < symTFMemory cfg := by
  rw [asymTFMemory_eq, symTFMemory]
  have hlt : 2 ^ cfg.logN - 1 < 2 ^ cfg.logN := Nat.sub_lt (Nat.two_pow_pos _) (by omega)
  exact Nat.mul_lt_mul_of_pos_left hlt hlog

/-- Polynomial buffers in the equal-throughput symmetric pipeline (`2 · log₂(N)` for
time-interleaved access across `log₂(N)` non-pipelined NTT modules, `main.tex:389`). -/
def symPolyBuffers (cfg : PipelineConfig) : ℕ :=
  2 * cfg.logN

/-- Polynomial buffers in the asymmetric pipelined NTT (`log₂(N)` inter-stage buffers, no
time-interleaving needed, `main.tex:389`). -/
def asymPolyBuffers (cfg : PipelineConfig) : ℕ :=
  cfg.logN

/-- **50% polynomial buffer saving (`main.tex:389`)**: `2 * asymPolyBuffers = symPolyBuffers`. -/
theorem asym_polyBuffers_half (cfg : PipelineConfig) :
    2 * asymPolyBuffers cfg = symPolyBuffers cfg := by
  rfl

/-- Number of parallel `poly-mult-RLWE` modules in equal-throughput symmetric (`log₂(N)`) vs.
asymmetric (`1`) pipelines (`main.tex:391`). -/
def symPolyMultUnits (cfg : PipelineConfig) : ℕ :=
  cfg.logN

/-- Number of `poly-mult-RLWE` modules in the asymmetric pipeline (`1`, `main.tex:391`). -/
def asymPolyMultUnits (_cfg : PipelineConfig) : ℕ :=
  1

/-- **Poly-mult-RLWE unit reduction (`main.tex:391`)**: exact `log₂(N)×` reduction (`11×` for
`N = 2048`). -/
theorem asym_polyMult_reduction (cfg : PipelineConfig) :
    cfg.logN * asymPolyMultUnits cfg = symPolyMultUnits cfg := by
  simp [asymPolyMultUnits, symPolyMultUnits]

/-- Symmetric NTT runtime utilization when designed for `dcDesign` parallel NTT modules and run
at `dcRun ≤ dcDesign` (`main.tex:393`). -/
def symRuntimeUtilization (dcDesign dcRun : ℕ) : ℚ :=
  (dcRun : ℚ) / (dcDesign : ℚ)

/-- Whenever `dcRun < dcDesign`, symmetric NTT utilization drops strictly below `1`, whereas a
continuously fed pipelined asymmetric NTT stays at `100%` utilization (`main.tex:393`). -/
theorem symRuntimeUtilization_lt_one {dcDesign dcRun : ℕ} (hpos : 0 < dcDesign)
    (hlt : dcRun < dcDesign) :
    symRuntimeUtilization dcDesign dcRun < 1 := by
  rw [symRuntimeUtilization, div_lt_one (by exact_mod_cast hpos)]
  exact_mod_cast hlt

/-- Concrete `N = 2048` (`log₂(N) = 11`) Section 4.4 benchmark check (`main.tex:387-393`):
`11×` poly-mult reduction, `> 10×` TF memory reduction, `50%` buffer saving, and `2/3` symmetric
utilization when `dcDesign = 3`, `dcRun = 2`. -/
theorem pipeline_benchmark_N2048 :
    let cfg : PipelineConfig := ⟨11, 6, 1⟩
    symPolyMultUnits cfg = 11 * asymPolyMultUnits cfg ∧
    10 * asymTFMemory cfg < symTFMemory cfg ∧
    symPolyBuffers cfg = 2 * asymPolyBuffers cfg ∧
    symRuntimeUtilization 3 2 = 2 / 3 := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · rw [asymTFMemory_eq]
    decide
  · rfl

end Papers.arxiv_2204_11334
