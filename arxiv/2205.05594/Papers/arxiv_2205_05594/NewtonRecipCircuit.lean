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
public import CslibFrontier.Computability.Circuit.Boolean.Comparison
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2205_05594.BarrettCircuit
public import Papers.arxiv_2205_05594.CircuitArithmetic
public import Papers.arxiv_2205_05594.CircuitCombinators
import CslibFrontier.Computability.Circuit.Boolean.Simps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Delay Encryption by Cubing: Exact Integer Newton Reciprocal Circuit

Fan-in-2 Boolean circuit computing the exact Barrett reciprocal `m ↦ ⌊2 ^ (L + 1) / m⌋` in
depth `O((log(n + L))^2)` and size `O(n^2 log(L + 3) + (n + L)^2)` via pure-`ℕ` Newton iteration
with MSB normalization (`BarrettCircuit`), supporting the proof of Hamano et al. in Section 4.5
of Ivo Maffei and A. W. Roscoe, *Delay Encryption by Cubing*
(`arXiv:2205.05594`, `main.tex`, lines 803–805).

## Main definitions

* `Papers.arxiv_2205_05594.NewtonInv`: pure-`ℕ` Newton reciprocal invariant.
* `Papers.arxiv_2205_05594.newtonBaseCircuit`, `newtonStepCircuit`, `newtonIterCircuit`:
  2-bit initial approximation and quadratic precision-doubling circuits.
* `Papers.arxiv_2205_05594.newtonRecipNormCircuit`: exact reciprocal `⌊2^(n+L) / m'⌋` for
  normalized `m' ∈ [2^(n-1), 2^n)`.
* `Papers.arxiv_2205_05594.newtonRecipCircuit`: full exact reciprocal `⌊2^(L+1) / m⌋` for any
  `n`-bit modulus `m ≥ 1` (`n ≥ 3`).
-/

public section

namespace Papers.arxiv_2205_05594

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Pure-`ℕ` Newton Reciprocal Invariant and Step -/

/-- Pure-`ℕ` Newton invariant: for normalized `m' ∈ [2^(n-1), 2^n)` and `s = k + 3`,
`m' * u ≤ 2 ^ (n + s)` and `2 ^ (n + s) - m' * u ≤ 2 ^ (n + 2)`. -/
def NewtonInv (n k m' u : ℕ) : Prop :=
  m' * u ≤ 2 ^ (n + (k + 3)) ∧ 2 ^ (n + (k + 3)) - m' * u ≤ 2 ^ (n + 2)

/-- Pure-`ℕ` Newton update step preserves `NewtonInv` while doubling precision `k ↦ 2 * k`. -/
theorem newtonStep_spec {n k m' u : ℕ} (hm_lt : m' < 2 ^ n) (hinv : NewtonInv n k m' u) :
    NewtonInv n (k * 2) m' ((u * (2 ^ (n + k + 4) - m' * u)) / 2 ^ (n + 3)) := by
  rcases hinv with ⟨hle, herr⟩
  set s := k + 3
  set D := 2 ^ (n + s) - m' * u
  have hdiff : 2 ^ (n + k + 4) - m' * u = 2 ^ (n + s) + D := by
    have hpow : 2 ^ (n + k + 4) = 2 * 2 ^ (n + s) := by
      rw [show n + k + 4 = (n + s) + 1 by omega, pow_succ']
    omega
  set P := u * (2 ^ (n + k + 4) - m' * u)
  set u' := P / 2 ^ (n + 3)
  set r := P % 2 ^ (n + 3)
  have hP_split : 2 ^ (n + 3) * u' + r = P := Nat.div_add_mod P (2 ^ (n + 3))
  have hr_lt : r < 2 ^ (n + 3) := Nat.mod_lt P (Nat.two_pow_pos (n + 3))
  have hD_le : D ≤ 2 ^ (n + 2) := herr
  have hmP : m' * P + D ^ 2 = 2 ^ (n + 3) * 2 ^ (n + (k * 2 + 3)) := by
    have hmu : m' * u + D = 2 ^ (n + s) := by omega
    have hsq : (m' * u) * (2 ^ (n + s) + D) + D ^ 2 = 2 ^ (n + s) * 2 ^ (n + s) := by
      zify at hmu ⊢
      have hmuZ : (m' : ℤ) * (u : ℤ) = (2 ^ (n + s) : ℤ) - (D : ℤ) := by linarith
      rw [hmuZ]; ring
    have hpow : 2 ^ (n + s) * 2 ^ (n + s) = 2 ^ (n + 3) * 2 ^ (n + (k * 2 + 3)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc m' * P + D ^ 2
        = m' * (u * (2 ^ (n + k + 4) - m' * u)) + D ^ 2 := rfl
      _ = (m' * u) * (2 ^ (n + s) + D) + D ^ 2 := by rw [hdiff]; ring
      _ = 2 ^ (n + s) * 2 ^ (n + s) := hsq
      _ = 2 ^ (n + 3) * 2 ^ (n + (k * 2 + 3)) := hpow
  have hbal : 2 ^ (n + 3) * (m' * u') + m' * r + D ^ 2 =
      2 ^ (n + 3) * 2 ^ (n + (k * 2 + 3)) := by
    calc 2 ^ (n + 3) * (m' * u') + m' * r + D ^ 2
        = m' * (2 ^ (n + 3) * u' + r) + D ^ 2 := by ring
      _ = m' * P + D ^ 2 := by rw [hP_split]
      _ = 2 ^ (n + 3) * 2 ^ (n + (k * 2 + 3)) := hmP
  have hpos : 0 < 2 ^ (n + 3) := Nat.two_pow_pos (n + 3)
  have hle' : m' * u' ≤ 2 ^ (n + (k * 2 + 3)) := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    omega
  have herr_mul : 2 ^ (n + 3) * (2 ^ (n + (k * 2 + 3)) - m' * u') = m' * r + D ^ 2 := by
    have : 2 ^ (n + 3) * (2 ^ (n + (k * 2 + 3)) - m' * u') =
        2 ^ (n + 3) * 2 ^ (n + (k * 2 + 3)) - 2 ^ (n + 3) * (m' * u') :=
      Nat.mul_sub_left_distrib _ _ _
    omega
  have hmr_lt : m' * r < 2 ^ n * 2 ^ (n + 3) := Nat.mul_lt_mul'' hm_lt hr_lt
  have hDsq_le : D ^ 2 ≤ 2 ^ (n + 2) * 2 ^ (n + 2) := by
    rw [sq]; exact Nat.mul_le_mul hD_le hD_le
  have hpow_cmp : 2 ^ n * 2 ^ (n + 3) + 2 ^ (n + 2) * 2 ^ (n + 2) ≤
      2 ^ (n + 3) * 2 ^ (n + 2) := by
    have h1 : 2 ^ n * 2 ^ (n + 3) = 2 ^ (2 * n + 3) := by rw [← pow_add]; congr 1; omega
    have h2 : 2 ^ (n + 2) * 2 ^ (n + 2) = 2 * 2 ^ (2 * n + 3) := by
      rw [← pow_add, show (n + 2) + (n + 2) = (2 * n + 3) + 1 by omega, pow_succ']
    have h3 : 2 ^ (n + 3) * 2 ^ (n + 2) = 4 * 2 ^ (2 * n + 3) := by
      rw [← pow_add, show (n + 3) + (n + 2) = (2 * n + 3) + 2 by omega, pow_add]; ring
    omega
  have herr' : 2 ^ (n + (k * 2 + 3)) - m' * u' ≤ 2 ^ (n + 2) := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    omega
  exact ⟨hle', herr'⟩

/-! ### Base Approximation and Single Refinement Circuit -/

/-- Base lookup table (`j = 0`, `k = 1`, `s = 4`) taking bits `(n - 3, n - 2)` of normalized `m'`
and outputting `u₀ ∈ {25, 21, 18, 16}` in `6` bits. -/
def newtonBaseCircuit (n : ℕ) (hn : 3 ≤ n) : Circuit signature n 6 :=
  (lutCircuit 2 6 fun t =>
    natToBits 6 (match bsVal t with | 0 => 25 | 1 => 21 | 2 => 18 | _ => 16)).comp
    (sliceCircuit n (n - 3) 2 (by omega))

theorem newtonBase_spec {n : ℕ} (hn : 3 ≤ n) (m' : BitString n)
    (hm_ge : 2 ^ (n - 1) ≤ bsVal m') :
    NewtonInv n 1 (bsVal m') (bsVal ((newtonBaseCircuit n hn).eval interpretation m')) := by
  unfold newtonBaseCircuit
  rw [Circuit.eval_comp, eval_lutCircuit]
  set t := (sliceCircuit n (n - 3) 2 (by omega)).eval interpretation m'
  have ht_val : bsVal t = (bsVal m' / 2 ^ (n - 3)) % 4 := by
    simpa using bsVal_eval_sliceCircuit (by omega : n - 3 + 2 ≤ n) m'
  have hpow3 : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    have : n - 1 = (n - 3) + 2 := by omega
    conv_lhs => rw [this]
    rw [pow_add]; ring
  have hpow_n : 2 ^ n = 8 * 2 ^ (n - 3) := by
    have : n = (n - 3) + 3 := by omega
    conv_lhs => rw [this]
    rw [pow_add]; ring
  have hpow_n4 : 2 ^ (n + (1 + 3)) = 128 * 2 ^ (n - 3) := by
    have : n + (1 + 3) = (n - 3) + 7 := by omega
    conv_lhs => rw [this]
    rw [pow_add]; ring
  have hpow_n2 : 2 ^ (n + 2) = 32 * 2 ^ (n - 3) := by
    have : n + 2 = (n - 3) + 5 := by omega
    conv_lhs => rw [this]
    rw [pow_add]; ring
  have hm_lt : bsVal m' < 8 * 2 ^ (n - 3) := by
    rw [← hpow_n]; exact (BitString.equivFin n m').isLt
  have hq_ge : 4 ≤ bsVal m' / 2 ^ (n - 3) :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos (n - 3))).mpr (by omega)
  have hq_lt : bsVal m' / 2 ^ (n - 3) < 8 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (n - 3))).mpr (by linarith)
  have hq_eq : bsVal m' / 2 ^ (n - 3) = 4 + bsVal t := by omega
  have hdm := Nat.div_add_mod (bsVal m') (2 ^ (n - 3))
  rw [hq_eq] at hdm
  have hmod_lt : bsVal m' % 2 ^ (n - 3) < 2 ^ (n - 3) :=
    Nat.mod_lt _ (Nat.two_pow_pos (n - 3))
  have hm_lo : (4 + bsVal t) * 2 ^ (n - 3) ≤ bsVal m' := by rw [mul_comm]; omega
  have hm_hi : bsVal m' < (5 + bsVal t) * 2 ^ (n - 3) := by
    have : (5 + bsVal t) * 2 ^ (n - 3) = 2 ^ (n - 3) * (4 + bsVal t) + 2 ^ (n - 3) := by ring
    omega
  have ht_lt : bsVal t < 4 := by omega
  unfold NewtonInv
  rw [hpow_n4, hpow_n2]
  match ht : bsVal t with
  | 0 =>
    simp only [bsVal_natToBits_of_lt (by norm_num : 25 < 2 ^ 6)]
    rw [ht] at hm_lo hm_hi; constructor <;> omega
  | 1 =>
    simp only [bsVal_natToBits_of_lt (by norm_num : 21 < 2 ^ 6)]
    rw [ht] at hm_lo hm_hi; constructor <;> omega
  | 2 =>
    simp only [bsVal_natToBits_of_lt (by norm_num : 18 < 2 ^ 6)]
    rw [ht] at hm_lo hm_hi; constructor <;> omega
  | 3 =>
    simp only [bsVal_natToBits_of_lt (by norm_num : 16 < 2 ^ 6)]
    rw [ht] at hm_lo hm_hi; constructor <;> omega
  | _ + 4 => omega

/-- One fan-in-2 Newton refinement circuit taking `Fin.append m' u : BitString (n + (k + 5))`
and outputting `u' : BitString (k * 2 + 5)`. -/
def newtonStepCircuit (n k : ℕ) : Circuit signature (n + (k + 5)) (k * 2 + 5) :=
  let W := n + (k + 5)
  let M1 := max n (k + 5)
  let K := n + k + 4
  let mWire := sliceCircuit W 0 n (by omega)
  let uWire := sliceCircuit W n (k + 5) (by omega)
  let prodMu := (exactMulCircuit M1).comp
    (((zeroExtendCircuit n M1).comp mWire).append ((zeroExtendCircuit (k + 5) M1).comp uWire))
  let muWire := (sliceCircuit (2 * M1) 0 K (by omega)).comp prodMu
  let stage1 : Circuit signature W ((k + 5) + K) := uWire.append muWire
  let u1 := sliceCircuit ((k + 5) + K) 0 (k + 5) (by omega)
  let mu1 := sliceCircuit ((k + 5) + K) (k + 5) K (by omega)
  let diffWire := (sliceCircuit (K + 1) 0 K (by omega)).comp
    ((subCmpCircuit K).comp ((wordConstCircuit ((k + 5) + K) (fun _ => false)).append mu1))
  let stage2 : Circuit signature ((k + 5) + K) (K + K) :=
    ((zeroExtendCircuit (k + 5) K).comp u1).append diffWire
  let stage3 : Circuit signature (K + K) (k * 2 + 5) :=
    (sliceCircuit (2 * K) (n + 3) (k * 2 + 5) (by omega)).comp (exactMulCircuit K)
  stage3.comp (stage2.comp stage1)

theorem bsVal_eval_newtonStepCircuit {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (m' : BitString n)
    (u : BitString (k + 5)) (hm_ge : 2 ^ (n - 1) ≤ bsVal m')
    (hinv : NewtonInv n k (bsVal m') (bsVal u)) :
    bsVal ((newtonStepCircuit n k).eval interpretation (Fin.append m' u)) =
      (bsVal u * (2 ^ (n + k + 4) - bsVal m' * bsVal u)) / 2 ^ (n + 3) := by
  set W := n + (k + 5)
  set M1 := max n (k + 5)
  set K := n + k + 4
  set inp : BitString W := Fin.append m' u
  have hmW : (sliceCircuit W 0 n (by omega)).eval interpretation inp = m' := by
    funext i; rw [eval_sliceCircuit]; simpa [Nat.zero_add] using fin_append_left_val m' u i.isLt
  have huW : (sliceCircuit W n (k + 5) (by omega)).eval interpretation inp = u := by
    funext i; rw [eval_sliceCircuit]; exact fin_append_right_val m' u i.isLt
  have hmu_lt : bsVal m' * bsVal u < 2 ^ K := by
    have hle : bsVal m' * bsVal u ≤ 2 ^ (n + (k + 3)) := hinv.1
    have hlt : 2 ^ (n + (k + 3)) < 2 ^ K := Nat.pow_lt_pow_right (by omega) (by omega)
    exact hle.trans_lt hlt
  have hmu_pos : 0 < bsVal m' * bsVal u := by
    have herr := hinv.2
    have hlt : 2 ^ (n + 2) < 2 ^ (n + (k + 3)) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  set muWire : Circuit signature W K :=
    (sliceCircuit (2 * M1) 0 K (by omega)).comp
      ((exactMulCircuit M1).comp
        (((zeroExtendCircuit n M1).comp (sliceCircuit W 0 n (by omega))).append
          ((zeroExtendCircuit (k + 5) M1).comp (sliceCircuit W n (k + 5) (by omega)))))
  set muBits := muWire.eval interpretation inp
  have hmu_val : bsVal muBits = bsVal m' * bsVal u := by
    simp only [muBits, muWire, Circuit.eval_comp, Circuit.eval_append, hmW, huW,
      bsVal_eval_sliceCircuit, pow_zero, Nat.div_one, bsVal_eval_exactMulCircuit]
    rw [bsVal_eval_zeroExtendCircuit (le_max_left n (k + 5)),
      bsVal_eval_zeroExtendCircuit (le_max_right n (k + 5))]
    exact Nat.mod_eq_of_lt hmu_lt
  set stage1 : Circuit signature W ((k + 5) + K) :=
    (sliceCircuit W n (k + 5) (by omega)).append muWire
  have hs1 : stage1.eval interpretation inp = Fin.append u muBits := by
    simp only [stage1, Circuit.eval_append, huW, muBits]
  set diffWire : Circuit signature ((k + 5) + K) K :=
    (sliceCircuit (K + 1) 0 K (by omega)).comp
      ((subCmpCircuit K).comp
        ((wordConstCircuit ((k + 5) + K) (fun _ => false)).append
          (sliceCircuit ((k + 5) + K) (k + 5) K (by omega))))
  have hdiff_val : bsVal (diffWire.eval interpretation (Fin.append u muBits)) =
      2 ^ K - bsVal m' * bsVal u := by
    have hmu1 : (sliceCircuit ((k + 5) + K) (k + 5) K (by omega)).eval interpretation
        (Fin.append u muBits) = muBits := by
      funext i; rw [eval_sliceCircuit]; exact fin_append_right_val u muBits i.isLt
    simp only [diffWire, Circuit.eval_comp, Circuit.eval_append, eval_wordConstCircuit, hmu1,
      bsVal_eval_sliceCircuit, pow_zero, Nat.div_one, bsVal_eval_subCmpCircuit]
    have h0 : bsVal (fun _ : Fin K => false) = 0 := bsVal_false K
    rw [h0, Nat.add_zero, hmu_val]
    exact Nat.mod_eq_of_lt (by omega)
  have hu1 : (sliceCircuit ((k + 5) + K) 0 (k + 5) (by omega)).eval interpretation
      (Fin.append u muBits) = u := by
    funext i; rw [eval_sliceCircuit]; simpa [Nat.zero_add] using fin_append_left_val u muBits i.isLt
  set stage2 : Circuit signature ((k + 5) + K) (K + K) :=
    ((zeroExtendCircuit (k + 5) K).comp (sliceCircuit ((k + 5) + K) 0 (k + 5) (by omega))).append
      diffWire
  set stage3 : Circuit signature (K + K) (k * 2 + 5) :=
    (sliceCircuit (2 * K) (n + 3) (k * 2 + 5) (by omega)).comp (exactMulCircuit K)
  have hcirc : newtonStepCircuit n k = stage3.comp (stage2.comp stage1) := rfl
  have hinv' := newtonStep_spec (BitString.equivFin n m').isLt hinv
  have hu'_lt : (bsVal u * (2 ^ K - bsVal m' * bsVal u)) / 2 ^ (n + 3) < 2 ^ (k * 2 + 5) := by
    have h1 : bsVal m' * ((bsVal u * (2 ^ K - bsVal m' * bsVal u)) / 2 ^ (n + 3)) ≤
        2 ^ (n + (k * 2 + 3)) := hinv'.1
    have h2 : 2 ^ (n - 1) * ((bsVal u * (2 ^ K - bsVal m' * bsVal u)) / 2 ^ (n + 3)) ≤
        2 ^ (n - 1) * 2 ^ (k * 2 + 4) := by
      calc 2 ^ (n - 1) * _ ≤ bsVal m' * _ := Nat.mul_le_mul_right _ hm_ge
        _ ≤ 2 ^ (n + (k * 2 + 3)) := h1
        _ ≤ 2 ^ ((n - 1) + (k * 2 + 4)) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 2 ^ (n - 1) * 2 ^ (k * 2 + 4) := pow_add 2 _ _
    have h3 : (bsVal u * (2 ^ K - bsVal m' * bsVal u)) / 2 ^ (n + 3) ≤ 2 ^ (k * 2 + 4) :=
      Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos (n - 1))
    exact h3.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  rw [hcirc, Circuit.eval_comp stage3 (stage2.comp stage1), Circuit.eval_comp stage2 stage1, hs1]
  simp only [stage3, stage2, Circuit.eval_comp, Circuit.eval_append, hu1,
    bsVal_eval_sliceCircuit, bsVal_eval_exactMulCircuit, hdiff_val]
  rw [bsVal_eval_zeroExtendCircuit (by omega : k + 5 ≤ K)]
  exact Nat.mod_eq_of_lt hu'_lt

theorem size_newtonStepCircuit_le (n k : ℕ) :
    (newtonStepCircuit n k).size ≤ 550 * (n + k + 7) ^ 2 := by
  unfold newtonStepCircuit
  dsimp only
  simp only [Circuit.size_comp, Circuit.size_append, size_sliceCircuit, size_zeroExtendCircuit,
    size_wordConstCircuit]
  set M1 := max n (k + 5)
  set K := n + k + 4
  have h1 := size_exactMulCircuit_le M1
  have h2 := size_subCmpCircuit_le K
  have h3 := size_exactMulCircuit_le K
  have hM1 : M1 ≤ n + k + 5 := max_le (by omega) (by omega)
  have hK_eq : K = n + k + 4 := rfl
  have hsqM : (2 * M1 + 1) ^ 2 ≤ 4 * (n + k + 7) ^ 2 := by nlinarith
  have hsqK : (2 * K + 1) ^ 2 ≤ 4 * (n + k + 7) ^ 2 := by rw [hK_eq]; nlinarith
  have hsqK1 : (K + 1) ^ 2 ≤ (n + k + 7) ^ 2 := by rw [hK_eq]; nlinarith
  have hK_le : K ≤ (n + k + 7) ^ 2 := by rw [hK_eq]; nlinarith
  have h1_le : 1 ≤ (n + k + 7) ^ 2 := by nlinarith
  nlinarith

theorem depth_newtonStepCircuit_le (n k : ℕ) :
    (newtonStepCircuit n k).depth ≤ 34 + 30 * Nat.clog 2 (2 * (n + k + 5) + 1) := by
  unfold newtonStepCircuit
  dsimp only
  set M1 := max n (k + 5)
  set K := n + k + 4
  have hM1_le : M1 ≤ n + k + 5 := max_le (by omega) (by omega)
  have hclogM : Nat.clog 2 (2 * M1 + 1) ≤ Nat.clog 2 (2 * (n + k + 5) + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hclogK : Nat.clog 2 (2 * K + 1) ≤ Nat.clog 2 (2 * (n + k + 5) + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hclogK1 : Nat.clog 2 (K + 1) ≤ Nat.clog 2 (2 * (n + k + 5) + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hds {a lo len : ℕ} {h : lo + len ≤ a} : (sliceCircuit a lo len h).depth ≤ 0 :=
    (depth_sliceCircuit h).le
  have hm1 := depth_exactMulCircuit_le M1
  have hm2 := depth_exactMulCircuit_le K
  have hsub := depth_subCmpCircuit_le K
  refine (depth_comp_le_add
    (depth_comp_le_add hds hm2)
    (depth_comp_le_add
      (depth_append_le_max
        (depth_comp_le_add (depth_zeroExtendCircuit_le (k + 5) K) hds)
        (depth_comp_le_add hds
          (depth_comp_le_add hsub
            (depth_append_le_max (depth_wordConstCircuit_le ((k + 5) + K) (fun _ => false)) hds))))
      (depth_append_le_max hds
        (depth_comp_le_add hds
          (depth_comp_le_add hm1
            (depth_append_le_max
              (depth_comp_le_add (depth_zeroExtendCircuit_le n M1) hds)
              (depth_comp_le_add (depth_zeroExtendCircuit_le (k + 5) M1) hds))))))).trans
    (by omega)

/-! ### Iterated Newton Circuit and Final Exact Reciprocal -/

/-- Iterated Newton reciprocal circuit performing `j` quadratic refinement steps on normalized `m'`.
Output width is `2 ^ j + 5`. -/
def newtonIterCircuit (n : ℕ) (hn : 3 ≤ n) : (j : ℕ) → Circuit signature n (2 ^ j + 5)
  | 0 => newtonBaseCircuit n hn
  | j + 1 =>
    (newtonStepCircuit n (2 ^ j)).comp
      ((Circuit.id signature n).append (newtonIterCircuit n hn j))

theorem newtonIter_spec {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (m' : BitString n)
    (hm_ge : 2 ^ (n - 1) ≤ bsVal m') :
    NewtonInv n (2 ^ j) (bsVal m') (bsVal ((newtonIterCircuit n hn j).eval interpretation m')) := by
  induction j with
  | zero => exact newtonBase_spec hn m' hm_ge
  | succ j ih =>
    change NewtonInv n (2 ^ j * 2) (bsVal m')
      (bsVal (((newtonStepCircuit n (2 ^ j)).comp
        ((Circuit.id signature n).append (newtonIterCircuit n hn j))).eval interpretation m'))
    rw [Circuit.eval_comp, Circuit.eval_append]
    have hid : (Circuit.id signature n).eval interpretation m' = m' := by
      simp [Circuit.id, Circuit.eval_wiring]
    rw [hid, bsVal_eval_newtonStepCircuit (by omega) Nat.one_le_two_pow m' _ hm_ge ih]
    exact newtonStep_spec (BitString.equivFin n m').isLt ih

theorem size_newtonIterCircuit_le (n : ℕ) (hn : 3 ≤ n) (j : ℕ) :
    (newtonIterCircuit n hn j).size ≤ 46 + 1100 * j * (n + 7) ^ 2 + 1100 * 4 ^ j := by
  induction j with
  | zero =>
    have hbase : (newtonBaseCircuit n hn).size ≤ 46 := by
      unfold newtonBaseCircuit
      rw [Circuit.size_comp, size_sliceCircuit]
      have := size_lutCircuit_le 2 6 (fun t =>
        natToBits 6 (match bsVal t with | 0 => 25 | 1 => 21 | 2 => 18 | _ => 16))
      omega
    exact hbase.trans (by omega)
  | succ j ih =>
    have hsz : (newtonIterCircuit n hn (j + 1)).size =
        (newtonIterCircuit n hn j).size + (newtonStepCircuit n (2 ^ j)).size := by
      change ((newtonStepCircuit n (2 ^ j)).comp
        ((Circuit.id signature n).append (newtonIterCircuit n hn j))).size = _
      rw [Circuit.size_comp, Circuit.size_append]
      have hid : (Circuit.id signature n).size = 0 := Circuit.size_wiring id
      omega
    have hstep := size_newtonStepCircuit_le n (2 ^ j)
    have hsq : (n + 2 ^ j + 7) ^ 2 ≤ 2 * (n + 7) ^ 2 + 2 * 4 ^ j := by
      have h4 : (2 ^ j) ^ 2 = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h2ab : 2 * (n + 7) * 2 ^ j ≤ (n + 7) ^ 2 + (2 ^ j) ^ 2 := by
        zify; nlinarith [sq_nonneg ((n + 7 : ℤ) - (2 ^ j : ℤ))]
      nlinarith
    have hpow4 : 4 ^ (j + 1) = 4 * 4 ^ j := pow_succ' 4 j
    rw [hsz, hpow4]
    have h1 : 1100 * (j + 1) * (n + 7) ^ 2 = 1100 * j * (n + 7) ^ 2 + 1100 * (n + 7) ^ 2 := by ring
    omega

theorem depth_newtonIterCircuit_le (n : ℕ) (hn : 3 ≤ n) (j : ℕ) :
    (newtonIterCircuit n hn j).depth ≤
      8 + j * (34 + 30 * Nat.clog 2 (2 * (n + 2 ^ j + 5) + 1)) := by
  induction j with
  | zero =>
    have hbase : (newtonBaseCircuit n hn).depth ≤ 8 := by
      unfold newtonBaseCircuit
      refine (depth_comp_le_add
        (depth_lutCircuit_le 2 6 (fun t =>
          natToBits 6 (match bsVal t with | 0 => 25 | 1 => 21 | 2 => 18 | _ => 16)))
        (depth_sliceCircuit (by omega)).le).trans (by omega)
    exact hbase.trans (by omega)
  | succ j ih =>
    have hstep := depth_newtonStepCircuit_le n (2 ^ j)
    have hmono : Nat.clog 2 (2 * (n + 2 ^ j + 5) + 1) ≤
        Nat.clog 2 (2 * (n + 2 ^ (j + 1) + 5) + 1) :=
      Nat.clog_mono_right 2 (by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_succ j); omega)
    have hmul_le : j * (34 + 30 * Nat.clog 2 (2 * (n + 2 ^ j + 5) + 1)) ≤
        j * (34 + 30 * Nat.clog 2 (2 * (n + 2 ^ (j + 1) + 5) + 1)) :=
      Nat.mul_le_mul_left j (by omega)
    have hsucc : (j + 1) * (34 + 30 * Nat.clog 2 (2 * (n + 2 ^ (j + 1) + 5) + 1)) =
        j * (34 + 30 * Nat.clog 2 (2 * (n + 2 ^ (j + 1) + 5) + 1)) +
        (34 + 30 * Nat.clog 2 (2 * (n + 2 ^ (j + 1) + 5) + 1)) := by ring
    have hid : (Circuit.id signature n).depth ≤ 0 := (Circuit.depth_wiring id).le
    change ((newtonStepCircuit n (2 ^ j)).comp
      ((Circuit.id signature n).append (newtonIterCircuit n hn j))).depth ≤ _
    refine (depth_comp_le_add hstep (depth_append_le_max hid ih)).trans (by omega)

/-- Exact normalized reciprocal circuit: given normalized `m' ∈ [2^(n-1), 2^n)` (`n ≥ 3`),
computes exact `⌊2 ^ (n + L) / m'⌋` in `L + 2` bits. -/
def newtonRecipNormCircuit (n L : ℕ) (hn : 3 ≤ n) : Circuit signature n (L + 2) :=
  let J := Nat.clog 2 (L + 3)
  let hJ : L + 3 ≤ 2 ^ J := Nat.le_pow_clog (by omega) (L + 3)
  let shift := 2 ^ J + 3 - L
  let q0Circ := (sliceCircuit (2 ^ J + 5) shift (L + 2) (by omega)).comp (newtonIterCircuit n hn J)
  let stageA : Circuit signature n (n + (L + 2)) := (Circuit.id signature n).append q0Circ
  let mA := sliceCircuit (n + (L + 2)) 0 n (by omega)
  let q0A := sliceCircuit (n + (L + 2)) n (L + 2) (by omega)
  let q1A := (sliceCircuit (L + 3) 0 (L + 2) (by omega)).comp
    ((exactAddCircuit (L + 2)).comp
      (q0A.append (wordConstCircuit (n + (L + 2)) (natToBits (L + 2) 1))))
  let stageB : Circuit signature (n + (L + 2)) (n + (L + 2) + (L + 2)) :=
    (mA.append q0A).append q1A
  let W := n + (L + 2) + (L + 2)
  let mB := sliceCircuit W 0 n (by omega)
  let q0B := sliceCircuit W n (L + 2) (by omega)
  let q1B := sliceCircuit W (n + (L + 2)) (L + 2) (by omega)
  let M := max n (L + 2)
  let prod := (sliceCircuit (2 * M) 0 (n + L + 2) (by omega)).comp
    ((exactMulCircuit M).comp
      (((zeroExtendCircuit n M).comp mB).append ((zeroExtendCircuit (L + 2) M).comp q1B)))
  let flag := (sliceCircuit (n + L + 3) (n + L + 2) 1 (by omega)).comp
    ((subCmpCircuit (n + L + 2)).comp
      ((wordConstCircuit W (natToBits (n + L + 2) (2 ^ (n + L)))).append prod))
  let stageC : Circuit signature W (L + 2) :=
    (muxCircuit (L + 2)).comp (flag.append (q1B.append q0B))
  stageC.comp (stageB.comp stageA)

theorem bsVal_eval_newtonRecipNormCircuit {n L : ℕ} (hn : 3 ≤ n) (m' : BitString n)
    (hm_ge : 2 ^ (n - 1) ≤ bsVal m') :
    bsVal ((newtonRecipNormCircuit n L hn).eval interpretation m') = 2 ^ (n + L) / bsVal m' := by
  set J := Nat.clog 2 (L + 3)
  have hJ : L + 3 ≤ 2 ^ J := Nat.le_pow_clog (by omega) (L + 3)
  set shift := 2 ^ J + 3 - L
  have hshift_ge : 6 ≤ shift := by omega
  set uJ := (newtonIterCircuit n hn J).eval interpretation m'
  have hinv : NewtonInv n (2 ^ J) (bsVal m') (bsVal uJ) := newtonIter_spec hn J m' hm_ge
  set q0 := (sliceCircuit (2 ^ J + 5) shift (L + 2) (by omega)).eval interpretation uJ
  have hq0_val : bsVal q0 = bsVal uJ / 2 ^ shift := by
    rw [bsVal_eval_sliceCircuit]
    have huJ_lt : bsVal uJ < 2 ^ (2 ^ J + 5) := (BitString.equivFin _ uJ).isLt
    have hdiv_lt : bsVal uJ / 2 ^ shift < 2 ^ (L + 2) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos shift), ← pow_add]
      rwa [show L + 2 + shift = 2 ^ J + 5 by omega]
    exact Nat.mod_eq_of_lt hdiv_lt
  have hq0_le : bsVal m' * bsVal q0 ≤ 2 ^ (n + L) := by
    have h1 : bsVal m' * (2 ^ shift * bsVal q0) ≤ bsVal m' * bsVal uJ :=
      Nat.mul_le_mul_left _ (by rw [hq0_val, mul_comm]; exact Nat.div_mul_le_self _ _)
    have h2 : bsVal m' * bsVal uJ ≤ 2 ^ (n + (2 ^ J + 3)) := hinv.1
    have h3 : 2 ^ (n + (2 ^ J + 3)) = 2 ^ shift * 2 ^ (n + L) := by
      rw [← pow_add]; congr 1; omega
    have h4 : 2 ^ shift * (bsVal m' * bsVal q0) ≤ 2 ^ shift * 2 ^ (n + L) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h4 (Nat.two_pow_pos shift)
  have hm_pos : 0 < bsVal m' := lt_of_lt_of_le (Nat.two_pow_pos (n - 1)) hm_ge
  have hq0_upper : 2 ^ (n + L) < bsVal m' * (bsVal q0 + 2) := by
    set rem := bsVal uJ % 2 ^ shift
    have hdm : 2 ^ shift * bsVal q0 + rem = bsVal uJ := by
      rw [hq0_val]; exact Nat.div_add_mod _ _
    have hrem_lt : rem < 2 ^ shift := Nat.mod_lt _ (Nat.two_pow_pos shift)
    have hpow_eq : 2 ^ (n + (2 ^ J + 3)) = 2 ^ shift * 2 ^ (n + L) := by
      rw [← pow_add]; congr 1; omega
    have h8 : 2 ^ (n + 2) < 2 ^ shift * bsVal m' := by
      have h64 : 8 < 2 ^ shift := by
        calc 8 < 2 ^ 6 := by norm_num
          _ ≤ 2 ^ shift := Nat.pow_le_pow_right (by omega) hshift_ge
      have hpow2 : 2 ^ (n + 2) = 8 * 2 ^ (n - 1) := by
        have : n + 2 = (n - 1) + 3 := by omega
        conv_lhs => rw [this]
        rw [pow_add]; ring
      calc 2 ^ (n + 2) = 8 * 2 ^ (n - 1) := hpow2
        _ ≤ 8 * bsVal m' := Nat.mul_le_mul_left 8 hm_ge
        _ < 2 ^ shift * bsVal m' := Nat.mul_lt_mul_of_pos_right h64 hm_pos
    have hrem_mul : bsVal m' * rem < bsVal m' * 2 ^ shift :=
      Nat.mul_lt_mul_of_pos_left hrem_lt hm_pos
    have herr : 2 ^ (n + (2 ^ J + 3)) - bsVal m' * bsVal uJ ≤ 2 ^ (n + 2) := hinv.2
    have hmul_uJ : bsVal m' * bsVal uJ = 2 ^ shift * (bsVal m' * bsVal q0) + bsVal m' * rem := by
      rw [← hdm]; ring
    have hbal : 2 ^ shift * 2 ^ (n + L) < 2 ^ shift * (bsVal m' * (bsVal q0 + 2)) := by
      rw [hpow_eq, hmul_uJ] at herr
      have hexp : 2 ^ shift * (bsVal m' * (bsVal q0 + 2)) =
          2 ^ shift * (bsVal m' * bsVal q0) + 2 ^ shift * bsVal m' + 2 ^ shift * bsVal m' := by
        ring
      have hcomm : bsVal m' * 2 ^ shift = 2 ^ shift * bsVal m' := mul_comm _ _
      omega
    exact Nat.lt_of_mul_lt_mul_left hbal
  have hq0_lt_pow : bsVal q0 + 1 < 2 ^ (L + 2) := by
    have h1 : 2 ^ (n - 1) * bsVal q0 ≤ 2 ^ (n - 1) * 2 ^ (L + 1) := by
      calc 2 ^ (n - 1) * bsVal q0 ≤ bsVal m' * bsVal q0 := Nat.mul_le_mul_right _ hm_ge
        _ ≤ 2 ^ (n + L) := hq0_le
        _ = 2 ^ (n - 1) * 2 ^ (L + 1) := by rw [← pow_add]; congr 1; omega
    have h2 : bsVal q0 ≤ 2 ^ (L + 1) := Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos (n - 1))
    have h3 : 2 ≤ 2 ^ (L + 1) := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.succ_le_succ (Nat.zero_le L))
      simpa using this
    rw [pow_succ']
    omega
  have hdiv_eq : 2 ^ (n + L) / bsVal m' =
      if bsVal m' * (bsVal q0 + 1) ≤ 2 ^ (n + L) then bsVal q0 + 1 else bsVal q0 := by
    by_cases hle : bsVal m' * (bsVal q0 + 1) ≤ 2 ^ (n + L)
    · simp only [hle, ↓reduceIte]
      have h1 : bsVal q0 + 1 ≤ 2 ^ (n + L) / bsVal m' :=
        (Nat.le_div_iff_mul_le hm_pos).mpr (by rwa [mul_comm])
      have h2 : 2 ^ (n + L) / bsVal m' < bsVal q0 + 2 :=
        (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rwa [mul_comm])
      omega
    · simp only [hle, ↓reduceIte]
      have h1 : bsVal q0 ≤ 2 ^ (n + L) / bsVal m' :=
        (Nat.le_div_iff_mul_le hm_pos).mpr (by rwa [mul_comm])
      have h2 : 2 ^ (n + L) / bsVal m' < bsVal q0 + 1 :=
        (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rw [mul_comm]; omega)
      omega
  set stageA : Circuit signature n (n + (L + 2)) :=
    (Circuit.id signature n).append
      ((sliceCircuit (2 ^ J + 5) shift (L + 2) (by omega)).comp (newtonIterCircuit n hn J))
  have hA : stageA.eval interpretation m' = Fin.append m' q0 := by
    simp only [stageA, Circuit.eval_append, Circuit.eval_comp]
    have hid : (Circuit.id signature n).eval interpretation m' = m' := by
      simp [Circuit.id, Circuit.eval_wiring]
    rw [hid]
  have hmA : (sliceCircuit (n + (L + 2)) 0 n (by omega)).eval interpretation (Fin.append m' q0) =
      m' := by
    funext i; rw [eval_sliceCircuit]; simpa [Nat.zero_add] using fin_append_left_val m' q0 i.isLt
  have hq0A : (sliceCircuit (n + (L + 2)) n (L + 2) (by omega)).eval interpretation
      (Fin.append m' q0) = q0 := by
    funext i; rw [eval_sliceCircuit]; exact fin_append_right_val m' q0 i.isLt
  set q1Circ : Circuit signature (n + (L + 2)) (L + 2) :=
    (sliceCircuit (L + 3) 0 (L + 2) (by omega)).comp
      ((exactAddCircuit (L + 2)).comp
        ((sliceCircuit (n + (L + 2)) n (L + 2) (by omega)).append
          (wordConstCircuit (n + (L + 2)) (natToBits (L + 2) 1))))
  set q1 := q1Circ.eval interpretation (Fin.append m' q0)
  have hq1_val : bsVal q1 = bsVal q0 + 1 := by
    simp only [q1, q1Circ, Circuit.eval_comp, Circuit.eval_append, hq0A, eval_wordConstCircuit,
      bsVal_eval_sliceCircuit, pow_zero, Nat.div_one, bsVal_eval_exactAddCircuit]
    have h1lt : 1 < 2 ^ (L + 2) := by
      have : 4 ≤ 2 ^ (L + 2) := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ L + 2)
      omega
    rw [bsVal_natToBits_of_lt h1lt, Nat.mod_eq_of_lt hq0_lt_pow]
  set W := n + (L + 2) + (L + 2)
  set stageB : Circuit signature (n + (L + 2)) W :=
    ((sliceCircuit (n + (L + 2)) 0 n (by omega)).append
      (sliceCircuit (n + (L + 2)) n (L + 2) (by omega))).append q1Circ
  have hB : stageB.eval interpretation (Fin.append m' q0) = Fin.append (Fin.append m' q0) q1 := by
    simp only [stageB, Circuit.eval_append, hmA, hq0A, q1]
  set inpB : BitString W := Fin.append (Fin.append m' q0) q1
  have hmB : (sliceCircuit W 0 n (by omega)).eval interpretation inpB = m' := by
    funext i; rw [eval_sliceCircuit]; dsimp only
    simp only [Nat.zero_add]
    exact (fin_append_left_val _ _ (by omega : i.val < n + (L + 2))).trans
      (fin_append_left_val _ _ i.isLt)
  have hq0B : (sliceCircuit W n (L + 2) (by omega)).eval interpretation inpB = q0 := by
    funext i; rw [eval_sliceCircuit]
    change Fin.append (Fin.append m' q0) q1 ⟨n + i.val, by omega⟩ = q0 i
    rw [fin_append_left_val _ _ (by omega : n + i.val < n + (L + 2)),
      fin_append_right_val _ _ i.isLt]
  have hq1B : (sliceCircuit W (n + (L + 2)) (L + 2) (by omega)).eval interpretation inpB = q1 := by
    funext i; rw [eval_sliceCircuit]
    change Fin.append (Fin.append m' q0) q1 ⟨(n + (L + 2)) + i.val, by omega⟩ = q1 i
    exact fin_append_right_val _ _ i.isLt
  set M := max n (L + 2)
  set prodCirc : Circuit signature W (n + L + 2) :=
    (sliceCircuit (2 * M) 0 (n + L + 2) (by omega)).comp
      ((exactMulCircuit M).comp
        (((zeroExtendCircuit n M).comp (sliceCircuit W 0 n (by omega))).append
          ((zeroExtendCircuit (L + 2) M).comp
            (sliceCircuit W (n + (L + 2)) (L + 2) (by omega)))))
  have hprod_val : bsVal (prodCirc.eval interpretation inpB) = bsVal m' * (bsVal q0 + 1) := by
    simp only [prodCirc, Circuit.eval_comp, Circuit.eval_append, hmB, hq1B,
      bsVal_eval_sliceCircuit, pow_zero, Nat.div_one, bsVal_eval_exactMulCircuit]
    rw [bsVal_eval_zeroExtendCircuit (le_max_left n (L + 2)),
      bsVal_eval_zeroExtendCircuit (le_max_right n (L + 2)), hq1_val]
    have hlt : bsVal m' * (bsVal q0 + 1) < 2 ^ (n + L + 2) := by
      calc bsVal m' * (bsVal q0 + 1) < 2 ^ n * 2 ^ (L + 2) :=
            Nat.mul_lt_mul'' (BitString.equivFin n m').isLt hq0_lt_pow
        _ = 2 ^ (n + L + 2) := by rw [← pow_add]; congr 1
    exact Nat.mod_eq_of_lt hlt
  set flagCirc : Circuit signature W 1 :=
    (sliceCircuit (n + L + 3) (n + L + 2) 1 (by omega)).comp
      ((subCmpCircuit (n + L + 2)).comp
        ((wordConstCircuit W (natToBits (n + L + 2) (2 ^ (n + L)))).append prodCirc))
  have hflag : flagCirc.eval interpretation inpB =
      fun _ => decide (bsVal m' * (bsVal q0 + 1) ≤ 2 ^ (n + L)) := by
    funext a; fin_cases a
    simp only [flagCirc, Circuit.eval_comp, Circuit.eval_append, eval_wordConstCircuit,
      eval_sliceCircuit]
    have hidx : (⟨n + L + 2 + 0, by omega⟩ : Fin (n + L + 2 + 1)) = Fin.last (n + L + 2) :=
      Fin.ext (by simp [Fin.last])
    rw [hidx, msb_eval_subCmpCircuit, hprod_val,
      bsVal_natToBits_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
  set stageC : Circuit signature W (L + 2) :=
    (muxCircuit (L + 2)).comp
      (flagCirc.append
        ((sliceCircuit W (n + (L + 2)) (L + 2) (by omega)).append
          (sliceCircuit W n (L + 2) (by omega))))
  have hcirc : newtonRecipNormCircuit n L hn = stageC.comp (stageB.comp stageA) := rfl
  rw [hcirc, Circuit.eval_comp stageC (stageB.comp stageA), Circuit.eval_comp stageB stageA,
    hA, hB]
  change bsVal (stageC.eval interpretation inpB) = _
  simp only [stageC, Circuit.eval_comp, Circuit.eval_append, hflag, hq1B, hq0B,
    eval_muxCircuit, hdiv_eq]
  by_cases hle : bsVal m' * (bsVal q0 + 1) ≤ 2 ^ (n + L)
  · simp [hle, hq1_val]
  · simp [hle]

theorem size_newtonRecipNormCircuit_le (n L : ℕ) (hn : 3 ≤ n) :
    (newtonRecipNormCircuit n L hn).size ≤
      1100 * Nat.clog 2 (L + 3) * (n + 7) ^ 2 + 5200 * (n + L + 7) ^ 2 := by
  unfold newtonRecipNormCircuit
  dsimp only
  simp only [Circuit.size_comp, Circuit.size_append, size_sliceCircuit, size_zeroExtendCircuit,
    size_wordConstCircuit]
  set J := Nat.clog 2 (L + 3)
  set M := max n (L + 2)
  have hid : (Circuit.id signature n).size = 0 := Circuit.size_wiring id
  have hit := size_newtonIterCircuit_le n hn J
  have hadd := size_exactAddCircuit_le (L + 2)
  have hmul := size_exactMulCircuit_le M
  have hsub := size_subCmpCircuit_le (n + L + 2)
  have hmux : (muxCircuit (L + 2)).size = 3 * (L + 2) + 1 := size_muxCircuit (L + 2)
  have h2J : 2 ^ J < 2 * (L + 3) := by
    have hJ1 : 1 ≤ J := Nat.pos_of_ne_zero (by
      intro h0
      have := Nat.le_pow_clog (by omega : 1 < 2) (L + 3)
      change L + 3 ≤ 2 ^ J at this
      rw [h0] at this; omega)
    have hpred : 2 ^ (J - 1) < L + 3 := by
      by_contra hle
      have hclog : J ≤ J - 1 := Nat.clog_le_of_le_pow (Nat.le_of_not_lt hle)
      omega
    have hpow : 2 ^ J = 2 * 2 ^ (J - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hJ1, pow_succ']
    omega
  have h4J : 4 ^ J ≤ 4 * (n + L + 7) ^ 2 := by
    have h4 : 4 ^ J = (2 ^ J) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    have h1 : 2 ^ J ≤ 2 * (n + L + 7) := by omega
    calc (2 ^ J) ^ 2 ≤ (2 * (n + L + 7)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 4 * (n + L + 7) ^ 2 := by ring
  have hM : M ≤ n + L + 2 := max_le (by omega) (by omega)
  have hsqM : (2 * M + 1) ^ 2 ≤ 4 * (n + L + 7) ^ 2 := by nlinarith
  have hsq1 : (L + 3) ^ 2 ≤ (n + L + 7) ^ 2 := by nlinarith
  have hsq2 : (n + L + 3) ^ 2 ≤ (n + L + 7) ^ 2 := by nlinarith
  have hlin : n + L + 7 ≤ (n + L + 7) ^ 2 := by nlinarith
  have h1 : 1 ≤ (n + L + 7) ^ 2 := by nlinarith
  nlinarith

theorem depth_newtonRecipNormCircuit_le (n L : ℕ) (hn : 3 ≤ n) :
    (newtonRecipNormCircuit n L hn).depth ≤
      42 + (Nat.clog 2 (L + 3) + 1) * (34 + 30 * Nat.clog 2 (2 * (n + 2 * (L + 3) + 5) + 1)) := by
  unfold newtonRecipNormCircuit
  dsimp only
  set J := Nat.clog 2 (L + 3)
  set M := max n (L + 2)
  have h2J : 2 ^ J ≤ 2 * (L + 3) := by
    have hJ1 : 1 ≤ J := Nat.pos_of_ne_zero (by
      intro h0
      have := Nat.le_pow_clog (by omega : 1 < 2) (L + 3)
      change L + 3 ≤ 2 ^ J at this
      rw [h0] at this; omega)
    have hpred : 2 ^ (J - 1) < L + 3 := by
      by_contra hle
      have hclog : J ≤ J - 1 := Nat.clog_le_of_le_pow (Nat.le_of_not_lt hle)
      omega
    have hpow : 2 ^ J = 2 * 2 ^ (J - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hJ1, pow_succ']
    omega
  set C := Nat.clog 2 (2 * (n + 2 * (L + 3) + 5) + 1)
  have hC_iter : Nat.clog 2 (2 * (n + 2 ^ J + 5) + 1) ≤ C := Nat.clog_mono_right 2 (by omega)
  have hC_add : Nat.clog 2 (L + 3) ≤ C := Nat.clog_mono_right 2 (by omega)
  have hC_mul : Nat.clog 2 (2 * M + 1) ≤ C := Nat.clog_mono_right 2 (by
    have : M ≤ n + L + 2 := max_le (by omega) (by omega); omega)
  have hC_sub : Nat.clog 2 (n + L + 3) ≤ C := Nat.clog_mono_right 2 (by omega)
  have hds {a lo len : ℕ} {h : lo + len ≤ a} : (sliceCircuit a lo len h).depth ≤ 0 :=
    (depth_sliceCircuit h).le
  have hit := depth_newtonIterCircuit_le n hn J
  have hmul_le : J * (34 + 30 * Nat.clog 2 (2 * (n + 2 ^ J + 5) + 1)) ≤ J * (34 + 30 * C) :=
    Nat.mul_le_mul_left J (by omega)
  have hadd : (exactAddCircuit (L + 2)).depth ≤ 8 + 2 * Nat.clog 2 (L + 3) :=
    depth_exactAddCircuit_le (L + 2)
  have hmul := depth_exactMulCircuit_le M
  have hsub : (subCmpCircuit (n + L + 2)).depth ≤ 8 + 2 * Nat.clog 2 (n + L + 3) :=
    depth_subCmpCircuit_le (n + L + 2)
  have hmux := depth_muxCircuit_le (L + 2)
  have hexp : (J + 1) * (34 + 30 * C) = J * (34 + 30 * C) + 34 + 30 * C := by ring
  change _ ≤ 42 + (J + 1) * (34 + 30 * C)
  refine (depth_comp_le_add
    (depth_comp_le_add hmux
      (depth_append_le_max
        (depth_comp_le_add hds
          (depth_comp_le_add hsub
            (depth_append_le_max
              (depth_wordConstCircuit_le _ _)
              (depth_comp_le_add hds
                (depth_comp_le_add hmul
                  (depth_append_le_max
                    (depth_comp_le_add (depth_zeroExtendCircuit_le n M) hds)
                    (depth_comp_le_add (depth_zeroExtendCircuit_le (L + 2) M) hds)))))))
        (depth_append_le_max hds hds)))
    (depth_comp_le_add
      (depth_append_le_max
        (depth_append_le_max hds hds)
        (depth_comp_le_add hds
          (depth_comp_le_add hadd
            (depth_append_le_max hds (depth_wordConstCircuit_le _ _)))))
      (depth_append_le_max (Circuit.depth_wiring id).le
        (depth_comp_le_add hds hit)))).trans (by omega)

/-- Full exact integer reciprocal circuit: for `n ≥ 3` and any `n`-bit input `m` with
`0 < bsVal m`, outputs `⌊2 ^ (L + 1) / bsVal m⌋` in `L + 2` bits. -/
def newtonRecipCircuit (n L : ℕ) (hn : 3 ≤ n) : Circuit signature n (L + 2) :=
  (shiftRightByMsbCircuit (L + 2) n).comp
    ((((newtonRecipNormCircuit n L hn).comp (sliceCircuit (n + n) 0 n (by omega))).append
      (sliceCircuit (n + n) n n (by omega))).comp
      (normalizeCircuit n))

theorem bsVal_eval_newtonRecipCircuit {n L : ℕ} (hn : 3 ≤ n) (m : BitString n)
    (hm : 0 < bsVal m) :
    bsVal ((newtonRecipCircuit n L hn).eval interpretation m) = 2 ^ (L + 1) / bsVal m := by
  unfold newtonRecipCircuit
  rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_comp]
  set normOut := (normalizeCircuit n).eval interpretation m
  have hnorm := eval_normalizeCircuit m hm
  dsimp only at hnorm
  rcases hnorm with ⟨hm'_eq, hm'_ge, hisMsb⟩
  set d := Nat.log 2 (bsVal m)
  have hd_lt : d < n :=
    (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr (BitString.equivFin n m).isLt
  have hfst : (sliceCircuit (n + n) 0 n (by omega)).eval interpretation normOut =
      BitString.fstBits normOut := by
    funext i; rw [eval_sliceCircuit]
    change normOut ⟨0 + i.val, by omega⟩ = normOut (Fin.castAdd n i)
    congr 1; exact Fin.ext (by simp)
  have hsnd : (sliceCircuit (n + n) n n (by omega)).eval interpretation normOut =
      BitString.sndBits normOut := by
    funext i; rw [eval_sliceCircuit]; rfl
  rw [hfst, hsnd, bsVal_eval_shiftRightByMsbCircuit _ _ ⟨d, hd_lt⟩ hisMsb,
    bsVal_eval_newtonRecipNormCircuit hn _ hm'_ge, hm'_eq]
  have hshift_eq : 2 ^ (n + L) = 2 ^ (L + 1 + d) * 2 ^ (n - 1 - d) := by
    rw [← pow_add]; congr 1; omega
  rw [hshift_eq, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos (n - 1 - d)),
    Nat.div_div_eq_div_mul, pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos d)]

theorem size_newtonRecipCircuit_le (n L : ℕ) (hn : 3 ≤ n) :
    (newtonRecipCircuit n L hn).size ≤
      1100 * Nat.clog 2 (L + 3) * (n + 7) ^ 2 + 5205 * (n + L + 7) ^ 2 := by
  unfold newtonRecipCircuit
  simp only [Circuit.size_comp, Circuit.size_append, size_sliceCircuit]
  have h1 := size_normalizeCircuit_le n
  have h2 := size_newtonRecipNormCircuit_le n L hn
  have h3 := size_shiftRightByMsbCircuit_le (L + 2) n
  have hsq : 3 * n ^ 2 + 4 * n + 2 + (2 + n * (2 * (L + 2) + 1)) ≤ 5 * (n + L + 7) ^ 2 := by
    nlinarith
  omega

theorem depth_newtonRecipCircuit_le (n L : ℕ) (hn : 3 ≤ n) :
    (newtonRecipCircuit n L hn).depth ≤
      50 + 3 * Nat.clog 2 n +
        (Nat.clog 2 (L + 3) + 1) * (34 + 30 * Nat.clog 2 (2 * (n + 2 * (L + 3) + 5) + 1)) := by
  unfold newtonRecipCircuit
  have hds {a lo len : ℕ} {h : lo + len ≤ a} : (sliceCircuit a lo len h).depth ≤ 0 :=
    (depth_sliceCircuit h).le
  refine (depth_comp_le_add (depth_shiftRightByMsbCircuit_le (L + 2) n)
    (depth_comp_le_add
      (depth_append_le_max
        (depth_comp_le_add (depth_newtonRecipNormCircuit_le n L hn) hds)
        hds)
      (depth_normalizeCircuit_le n))).trans (by omega)

end Papers.arxiv_2205_05594
