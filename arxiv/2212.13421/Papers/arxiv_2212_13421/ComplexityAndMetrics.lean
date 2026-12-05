module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Hooshmand, Farhad Naserizadeh, Jalil
   Mazloum, "Hardware Implementation of a Polar Code-based Public Key Cryptosystem",
   arXiv:2212.13421, https://arxiv.org/abs/2212.13421. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13421.PkcPc

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Table 1 & Section 4.2–4.3: Complexity, Memory, Energy Formulas, and End-to-End Witnesses

This module formalizes the theoretical complexity comparison between PKC-PC and the McEliece
cryptosystem (Table 1, `paper.md:189–200`), the memory consumption formulas (Section 4.2,
`paper.md:260`), the energy consumption formula and monotonicity law (Section 4.3,
`paper.md:291`), and concrete non-degenerate end-to-end witnesses on the $[8, 4, 4]_2$ polar code
and $\mathrm{BEC}(1/2)$ under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2212_13421.mcElieceEncOps`, `Papers.arxiv_2212_13421.mcElieceEncOpsPerBit`,
  `Papers.arxiv_2212_13421.pkcEncOps`, `Papers.arxiv_2212_13421.pkcEncOpsPerBit`,
  `Papers.arxiv_2212_13421.mcElieceDecOps`, `Papers.arxiv_2212_13421.mcElieceDecOpsPerBit`,
  `Papers.arxiv_2212_13421.pkcDecOps`, `Papers.arxiv_2212_13421.pkcDecOpsPerBit`:
  encryption/decryption operation counts from Table 1 (`paper.md:191–200`).
* `Papers.arxiv_2212_13421.pkcEncMemory`, `Papers.arxiv_2212_13421.pkcDecMemory`:
  encryption and decryption memory formulas from Section 4.2 (`paper.md:260`).
* `Papers.arxiv_2212_13421.energyConsumption`: hardware energy formula
  $E = I \cdot N \cdot T \cdot V_{cc}$ from Section 4.3 (`paper.md:291`).

## Main results

* `Papers.arxiv_2212_13421.pkcEncOps_lt_mcElieceEncOps`,
  `Papers.arxiv_2212_13421.pkcDecOps_lt_mcElieceDecOps`,
  `Papers.arxiv_2212_13421.pkcDecOpsPerBit_lt_mcElieceDecOpsPerBit`:
  strict Table 1 complexity dominance of PKC-PC over McEliece whenever $0 < k \le n$ and
  $\log_2 n < t$ (`paper.md:189–200`).
* `Papers.arxiv_2212_13421.pkcDecMemory_eq_encMemory_add`,
  `Papers.arxiv_2212_13421.pkcEncMemory_lt_pkcDecMemory`:
  algebraic decomposition and strict ordering of encryption vs. decryption memory (`paper.md:260`).
* `Papers.arxiv_2212_13421.energyConsumption_lt_of_execTime_lt`:
  strict monotonicity of energy consumption in execution time $N \cdot T$ (`paper.md:291`).
* `Papers.arxiv_2212_13421.polar844_pkc_witness`,
  `Papers.arxiv_2212_13421.pkcPKE_844_correct_witness`,
  `Papers.arxiv_2212_13421.bec_half_844_infoSet_witness`,
  `Papers.arxiv_2212_13421.table1_256_16_16_witness`:
  concrete non-degenerate intended-domain witnesses verifying all main constructions end to end.
-/

public section

noncomputable section

open Cslib.Crypto Finset Matrix TauCeti

namespace Papers.arxiv_2212_13421

/-! ### 1. Table 1: Encryption and decryption complexity comparison (`paper.md:189–200`) -/

/-- McEliece dense encryption binary operation count $n k$ (Table 1, `paper.md:196`). -/
def mcElieceEncOps (n k : ℕ) : ℕ := n * k

/-- McEliece required binary operations per plaintext bit $n$ (Table 1, `paper.md:196`). -/
def mcElieceEncOpsPerBit (n : ℕ) : ℕ := n

/-- PKC-PC systematic encryption binary operation count $k (n - k)$ (Table 1, `paper.md:197`). -/
def pkcEncOps (n k : ℕ) : ℕ := k * (n - k)

/-- PKC-PC required binary operations per plaintext bit $n - k$ (Table 1, `paper.md:197`). -/
def pkcEncOpsPerBit (n k : ℕ) : ℕ := n - k

/-- McEliece decryption complexity expression $n^2 + n t + k^2$ (Table 1, `paper.md:196`). -/
def mcElieceDecOps (n k t : ℝ) : ℝ := n ^ 2 + n * t + k ^ 2

/-- McEliece required decryption operations per plaintext bit $(n^2 + n t + k^2) / k$
(Table 1, `paper.md:196`). -/
def mcElieceDecOpsPerBit (n k t : ℝ) : ℝ := mcElieceDecOps n k t / k

/-- PKC-PC decryption complexity expression $n^2 + n \log_2 n + k^2$ (Table 1, `paper.md:197`). -/
def pkcDecOps (n k : ℝ) : ℝ := n ^ 2 + n * Real.logb 2 n + k ^ 2

/-- PKC-PC required decryption operations per plaintext bit $(n^2 + n \log_2 n + k^2) / k$
(Table 1, `paper.md:197`). -/
def pkcDecOpsPerBit (n k : ℝ) : ℝ := pkcDecOps n k / k

/-- PKC-PC decryption complexity expression with natural logarithm $n^2 + n \ln n + k^2$. -/
def pkcDecOpsNatLog (n k : ℝ) : ℝ := n ^ 2 + n * Real.log n + k ^ 2

/-- PKC-PC per-bit decryption complexity expression with natural logarithm
$(n^2 + n \ln n + k^2) / k$. -/
def pkcDecOpsPerBitNatLog (n k : ℝ) : ℝ := pkcDecOpsNatLog n k / k

/-- Exact public-key bit-matrix cardinality $k (n - k)$ matching `pkcEncOps (2 ^ m) A.card`
(Table 1, `paper.md:197`). -/
theorem pkcPublicKey_bitSize_eq {m : ℕ} (A : Finset (Fin (2 ^ m))) :
    Fintype.card (Fin A.card × Fin (2 ^ m - A.card)) = pkcEncOps (2 ^ m) A.card := by
  simp [pkcEncOps]

/-- Per-bit encryption operation identities from Table 1 (`paper.md:196–197`):
$k(n - k) / k = n - k$ and $n k / k = n$ for $0 < k \le n$. -/
theorem encOps_div_eq_perBit {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (pkcEncOps n k : ℝ) / (k : ℝ) = (pkcEncOpsPerBit n k : ℝ) ∧
      (mcElieceEncOps n k : ℝ) / (k : ℝ) = (mcElieceEncOpsPerBit n : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  constructor
  · simp only [pkcEncOps, pkcEncOpsPerBit, Nat.cast_mul, Nat.cast_sub hkn]
    field_simp
  · simp only [mcElieceEncOps, mcElieceEncOpsPerBit, Nat.cast_mul]
    field_simp

/-- **Table 1 Encryption Dominance (`paper.md:189,196–197`)**: for every code with $0 < k \le n$,
both total and per-bit encryption operation counts of PKC-PC are strictly smaller than those of
McEliece. -/
theorem pkcEncOps_lt_mcElieceEncOps {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    pkcEncOps n k < mcElieceEncOps n k ∧ pkcEncOpsPerBit n k < mcElieceEncOpsPerBit n := by
  unfold pkcEncOps mcElieceEncOps pkcEncOpsPerBit mcElieceEncOpsPerBit
  have hsub : n - k < n := Nat.sub_lt (lt_of_lt_of_le hk hkn) hk
  refine ⟨?_, hsub⟩
  calc
    k * (n - k) < k * n := Nat.mul_lt_mul_of_pos_left hsub hk
    _ = n * k := Nat.mul_comm k n

/-- **Table 1 Decryption Dominance (`paper.md:189,196–197`)**: assuming $n > 0$ and
$\log_2 n < t$, PKC-PC decryption complexity $n^2 + n \log_2 n + k^2$ is strictly less than
McEliece decryption complexity $n^2 + n t + k^2$. -/
theorem pkcDecOps_lt_mcElieceDecOps {n k t : ℝ} (hn : 0 < n) (ht : Real.logb 2 n < t) :
    pkcDecOps n k < mcElieceDecOps n k t := by
  unfold pkcDecOps mcElieceDecOps
  have hmul : n * Real.logb 2 n < n * t := mul_lt_mul_of_pos_left ht hn
  linarith

/-- **Table 1 Per-Bit Decryption Dominance (`paper.md:189,196–197`)**: assuming $n > 0$, $k > 0$,
and $\log_2 n < t$, the required binary operations per decrypted bit of PKC-PC are strictly less
than those of McEliece. -/
theorem pkcDecOpsPerBit_lt_mcElieceDecOpsPerBit {n k t : ℝ} (hn : 0 < n) (hk : 0 < k)
    (ht : Real.logb 2 n < t) :
    pkcDecOpsPerBit n k < mcElieceDecOpsPerBit n k t := by
  unfold pkcDecOpsPerBit mcElieceDecOpsPerBit
  exact div_lt_div_of_pos_right (pkcDecOps_lt_mcElieceDecOps hn ht) hk

/-- Natural-logarithm variant of Table 1 decryption dominance: assuming $n > 0$, $k > 0$, and
$\ln n < t$, both total and per-bit decryption operation counts of PKC-PC are strictly less than
those of McEliece. -/
theorem pkcDecOpsNatLog_lt_mcElieceDecOps {n k t : ℝ} (hn : 0 < n) (hk : 0 < k)
    (ht : Real.log n < t) :
    pkcDecOpsNatLog n k < mcElieceDecOps n k t ∧
      pkcDecOpsPerBitNatLog n k < mcElieceDecOpsPerBit n k t := by
  have htot : pkcDecOpsNatLog n k < mcElieceDecOps n k t := by
    unfold pkcDecOpsNatLog mcElieceDecOps
    have hmul : n * Real.log n < n * t := mul_lt_mul_of_pos_left ht hn
    linarith
  exact ⟨htot, div_lt_div_of_pos_right htot hk⟩

/-! ### 2. Section 4.2: Memory consumption formulas (`paper.md:260`) -/

/-- Encryption memory consumption formula $n(1 + k + t + 2 n) + t^2$ (Section 4.2,
`paper.md:260`). -/
def pkcEncMemory (n k t : ℕ) : ℕ :=
  n * (1 + k + t + 2 * n) + t ^ 2

/-- Decryption memory consumption formula $n(3 n + 2 k + t + 1) + t^2 + k^2$ (Section 4.2,
`paper.md:260`). -/
def pkcDecMemory (n k t : ℕ) : ℕ :=
  n * (3 * n + 2 * k + t + 1) + t ^ 2 + k ^ 2

/-- Exact excess of decryption memory over encryption memory:
$\mathrm{Mem}_{\mathrm{Dec}} - \mathrm{Mem}_{\mathrm{Enc}} = n^2 + n k + k^2$. -/
theorem pkcDecMemory_eq_encMemory_add (n k t : ℕ) :
    pkcDecMemory n k t = pkcEncMemory n k t + (n ^ 2 + n * k + k ^ 2) := by
  unfold pkcDecMemory pkcEncMemory
  ring

/-- For every nontrivial blocklength $n > 0$, decryption memory strictly exceeds encryption
memory (Section 4.2, `paper.md:260`). -/
theorem pkcEncMemory_lt_pkcDecMemory {n : ℕ} (hn : 0 < n) (k t : ℕ) :
    pkcEncMemory n k t < pkcDecMemory n k t := by
  rw [pkcDecMemory_eq_encMemory_add]
  have hpos : 0 < n ^ 2 + n * k + k ^ 2 := by nlinarith
  omega

/-- Monotonicity of encryption memory in code length, code dimension, and error capability. -/
theorem pkcEncMemory_mono {n₁ n₂ k₁ k₂ t₁ t₂ : ℕ} (hn : n₁ ≤ n₂) (hk : k₁ ≤ k₂) (ht : t₁ ≤ t₂) :
    pkcEncMemory n₁ k₁ t₁ ≤ pkcEncMemory n₂ k₂ t₂ := by
  unfold pkcEncMemory
  have h1 : 1 + k₁ + t₁ + 2 * n₁ ≤ 1 + k₂ + t₂ + 2 * n₂ := by omega
  have h2 : n₁ * (1 + k₁ + t₁ + 2 * n₁) ≤ n₂ * (1 + k₂ + t₂ + 2 * n₂) := Nat.mul_le_mul hn h1
  have h3 : t₁ ^ 2 ≤ t₂ ^ 2 := Nat.pow_le_pow_left ht 2
  omega

/-- Monotonicity of decryption memory in code length, code dimension, and error capability. -/
theorem pkcDecMemory_mono {n₁ n₂ k₁ k₂ t₁ t₂ : ℕ} (hn : n₁ ≤ n₂) (hk : k₁ ≤ k₂) (ht : t₁ ≤ t₂) :
    pkcDecMemory n₁ k₁ t₁ ≤ pkcDecMemory n₂ k₂ t₂ := by
  unfold pkcDecMemory
  have h1 : 3 * n₁ + 2 * k₁ + t₁ + 1 ≤ 3 * n₂ + 2 * k₂ + t₂ + 1 := by omega
  have h2 : n₁ * (3 * n₁ + 2 * k₁ + t₁ + 1) ≤ n₂ * (3 * n₂ + 2 * k₂ + t₂ + 1) :=
    Nat.mul_le_mul hn h1
  have h3 : t₁ ^ 2 ≤ t₂ ^ 2 := Nat.pow_le_pow_left ht 2
  have h4 : k₁ ^ 2 ≤ k₂ ^ 2 := Nat.pow_le_pow_left hk 2
  omega

/-! ### 3. Section 4.3: Energy consumption formula (`paper.md:291`) -/

/-- Hardware energy consumption $E = I \cdot N \cdot T \cdot V_{cc}$ (Section 4.3,
`paper.md:291`). -/
def energyConsumption (I N T Vcc : ℝ) : ℝ :=
  I * N * T * Vcc

/-- Energy consumption factors through execution time $t_{\mathrm{exec}} = N \cdot T$. -/
theorem energyConsumption_eq_execTime (I N T Vcc : ℝ) :
    energyConsumption I N T Vcc = I * (N * T) * Vcc := by
  unfold energyConsumption
  ring

/-- **Section 4.3 Monotonicity (`paper.md:291`)**: for fixed positive current $I > 0$ and supply
voltage $V_{cc} > 0$, a cryptosystem with strictly shorter execution time $N_1 T_1 < N_2 T_2$
strictly consumes less energy. -/
theorem energyConsumption_lt_of_execTime_lt {I Vcc N₁ T₁ N₂ T₂ : ℝ} (hI : 0 < I) (hV : 0 < Vcc)
    (htime : N₁ * T₁ < N₂ * T₂) :
    energyConsumption I N₁ T₁ Vcc < energyConsumption I N₂ T₂ Vcc := by
  rw [energyConsumption_eq_execTime, energyConsumption_eq_execTime]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left htime hI) hV

/-! ### 4. Concrete non-degenerate end-to-end witnesses -/

/-- The canonical $[8, 4, 4]_2$ polar information set $\mathcal{A}_{8,4} = \{3, 5, 6, 7\}$ at
blocklength $n = 2^3 = 8$. -/
def polar844InfoSet : Finset (Fin (2 ^ 3)) :=
  {⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}

/-- Cardinality of `polar844InfoSet` equals $4$. -/
theorem card_polar844InfoSet : polar844InfoSet.card = 4 := by
  decide

private lemma polar844_inf'_eq (hne : polar844InfoSet.Nonempty) :
    polar844InfoSet.inf' hne (fun i ↦ 2 ^ indexBitWeight 3 i) = 4 := by
  simp [polar844InfoSet, indexBitWeight_succ, indexBitWeight_zero]

/-- Exact minimum Hamming distance of the $[8, 4, 4]_2$ polar code equals $4$. -/
theorem hammingMinDist_polar844 :
    Set.hammingMinDist (polarCode 3 polar844InfoSet : Set (Fin (2 ^ 3) → ZMod 2)) = 4 := by
  have hne : polar844InfoSet.Nonempty := ⟨⟨3, by decide⟩, by decide⟩
  rw [hammingMinDist_polarCode_eq_inf' hne, polar844_inf'_eq hne]

/-- **Concrete End-to-End PKC-PC Witness on $[8, 4, 4]_2$**: witnesses a non-degenerate polar code
of dimension $4$, rate $1/2$, minimum distance $4$, invertible lower-triangular scrambler $S$,
nonzero public key $Q$, systematic form $S^{-1} G_{\mathcal{A}} P = [I_4 \mid Q]$, exact recovery
of a nonzero plaintext under a nonzero weight-$1$ perturbation error via `pkcDecryptMinDist`, and
exact zero-error SC recovery over $\mathrm{BSC}(1/4)$ via `pkcDecryptSC`. -/
theorem polar844_pkc_witness :
    let A := polar844InfoSet
    let msg : Fin A.card → ZMod 2 := fun r ↦ if r.val = 0 ∨ r.val = 2 ∨ r.val = 3 then 1 else 0
    let err : Fin (2 ^ 3) → ZMod 2 := Pi.single ⟨2, by decide⟩ 1
    Module.finrank (ZMod 2) (polarCode 3 A) = 4 ∧
      Coding.linearCodeRate (polarCode 3 A) = 1 / 2 ∧
      Set.hammingMinDist (polarCode 3 A : Set (Fin (2 ^ 3) → ZMod 2)) = 4 ∧
      IsUnit (pkcScrambleMatrix A) ∧
      (pkcScrambleMatrix A)⁻¹ * pkcSecretGen A * pkcPermMatrix A =
        pkcEncMatrix ((Finset.card_le_univ A).trans_eq (Fintype.card_fin _)) (pkcPublicKey A) ∧
      hammingNorm err = 1 ∧
      pkcDecryptMinDist A 1
          (pkcEncrypt ((Finset.card_le_univ A).trans_eq (Fintype.card_fin _))
            (pkcPublicKey A) msg err) = some msg ∧
      pkcDecryptSC (bscZMod2 (1 / 4 : ℝ) (by norm_num) (by norm_num)) A
          (pkcEncrypt ((Finset.card_le_univ A).trans_eq (Fintype.card_fin _))
            (pkcPublicKey A) msg 0) = msg := by
  intro A msg err
  have hne : A.Nonempty := ⟨⟨3, by decide⟩, by decide⟩
  have hinf : A.inf' hne (fun i ↦ 2 ^ indexBitWeight 3 i) = 4 := polar844_inf'_eq hne
  have herr : hammingNorm err = 1 := by
    simp only [err, hammingNorm, Pi.single_apply]
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, herr, ?_, ?_⟩
  · rw [finrank_polarCode, card_polar844InfoSet]
  · rw [linearCodeRate_polarCode, card_polar844InfoSet]
    norm_num
  · exact hammingMinDist_polar844
  · exact isUnit_pkcScrambleMatrix A
  · exact pkcKeyGen_systematic_form A
  · exact pkcDecryptMinDist_encrypt_eq_some hne (by omega : 2 * 1 < _) msg (by omega)
  · exact pkcDecryptSC_encrypt_zero_err (1 / 4 : ℝ) (by norm_num) (by norm_num) A msg

/-- **Concrete `Cslib.Crypto.PKE.Correct` Witness on $[8, 4, 4]_2$ with $t = 1$**: instantiates
`pkcPKE` with parameters $m = 3, k = 4, t = 1$ on the $[8, 4, 4]_2$ polar code and proves
probabilistic public-key encryption correctness unconditionally. -/
theorem pkcPKE_844_correct_witness :
    let cand : Finset { A : Finset (Fin (2 ^ 3)) // A.card = 4 } :=
      {⟨polar844InfoSet, card_polar844InfoSet⟩}
    (pkcPKE 3 4 (by decide) 1 cand (Finset.singleton_nonempty _)).Correct := by
  intro cand
  refine pkcPKE_correct 3 4 (by decide) 1 cand (Finset.singleton_nonempty _) ?_
  intro A hA
  rw [Finset.mem_singleton] at hA
  subst hA
  have hne : polar844InfoSet.Nonempty := ⟨⟨3, by decide⟩, by decide⟩
  refine ⟨hne, ?_⟩
  have hinf := polar844_inf'_eq hne
  dsimp only
  omega

/-- **Concrete $\mathrm{BEC}(1/2)$ Channel-Selection Witness at $n = 8$**: under Equation (3)'s
Bhattacharyya recursion at $\varepsilon = 1/2$, every channel in `polar844InfoSet`
($i \in \{3, 5, 6, 7\}$) has Bhattacharyya parameter strictly below $1/2$, while every frozen
channel in `polar844InfoSetᶜ` ($j \in \{0, 1, 2, 4\}$) has Bhattacharyya parameter strictly above
$1/2$; consequently `bhattacharyyaInfoSet (becBhattacharyyaRec 3 (1/2)) 4 = polar844InfoSet`. -/
theorem bec_half_844_infoSet_witness :
    (∀ i ∈ polar844InfoSet, becBhattacharyyaRec 3 (1 / 2 : ℝ) i < 1 / 2) ∧
      (∀ j ∈ polar844InfoSetᶜ, (1 / 2 : ℝ) < becBhattacharyyaRec 3 (1 / 2 : ℝ) j) ∧
      bhattacharyyaInfoSet (becBhattacharyyaRec 3 (1 / 2 : ℝ)) 4 = polar844InfoSet := by
  have hvals :
      becBhattacharyyaRec 3 (1 / 2 : ℝ) ⟨0, by decide⟩ = 255 / 256 ∧
      becBhattacharyyaRec 3 (1 / 2 : ℝ) ⟨1, by decide⟩ = 175 / 256 ∧
      becBhattacharyyaRec 3 (1 / 2 : ℝ) ⟨2, by decide⟩ = 207 / 256 ∧
      becBhattacharyyaRec 3 (1 / 2 : ℝ) ⟨3, by decide⟩ = 31 / 256 ∧
      becBhattacharyyaRec 3 (1 / 2 : ℝ) ⟨4, by decide⟩ = 225 / 256 ∧
      becBhattacharyyaRec 3 (1 / 2 : ℝ) ⟨5, by decide⟩ = 49 / 256 ∧
      becBhattacharyyaRec 3 (1 / 2 : ℝ) ⟨6, by decide⟩ = 81 / 256 ∧
      becBhattacharyyaRec 3 (1 / 2 : ℝ) ⟨7, by decide⟩ = 1 / 256 := by
    have h00 : becBhattacharyyaRec 1 (1 / 2 : ℝ) ⟨0, by decide⟩ = 3 / 4 := by
      rw [becBhattacharyyaRec_succ_lt 0 _ _ (by decide), becBhattacharyyaRec_zero]; norm_num
    have h01 : becBhattacharyyaRec 1 (1 / 2 : ℝ) ⟨1, by decide⟩ = 1 / 4 := by
      rw [becBhattacharyyaRec_succ_ge 0 _ _ (by decide), becBhattacharyyaRec_zero]; norm_num
    have h20 : becBhattacharyyaRec 2 (1 / 2 : ℝ) ⟨0, by decide⟩ = 15 / 16 := by
      rw [becBhattacharyyaRec_succ_lt 1 _ _ (by decide), h00]; norm_num
    have h21 : becBhattacharyyaRec 2 (1 / 2 : ℝ) ⟨1, by decide⟩ = 7 / 16 := by
      rw [becBhattacharyyaRec_succ_lt 1 _ _ (by decide), h01]; norm_num
    have h22 : becBhattacharyyaRec 2 (1 / 2 : ℝ) ⟨2, by decide⟩ = 9 / 16 := by
      rw [becBhattacharyyaRec_succ_ge 1 _ _ (by decide)]
      change (becBhattacharyyaRec 1 (1 / 2 : ℝ) ⟨0, by decide⟩) ^ 2 = 9 / 16
      rw [h00]; norm_num
    have h23 : becBhattacharyyaRec 2 (1 / 2 : ℝ) ⟨3, by decide⟩ = 1 / 16 := by
      rw [becBhattacharyyaRec_succ_ge 1 _ _ (by decide)]
      change (becBhattacharyyaRec 1 (1 / 2 : ℝ) ⟨1, by decide⟩) ^ 2 = 1 / 16
      rw [h01]; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [becBhattacharyyaRec_succ_lt 2 _ _ (by decide), h20]; norm_num
    · rw [becBhattacharyyaRec_succ_lt 2 _ _ (by decide), h21]; norm_num
    · rw [becBhattacharyyaRec_succ_lt 2 _ _ (by decide), h22]; norm_num
    · rw [becBhattacharyyaRec_succ_lt 2 _ _ (by decide), h23]; norm_num
    · rw [becBhattacharyyaRec_succ_ge 2 _ _ (by decide)]
      change (becBhattacharyyaRec 2 (1 / 2 : ℝ) ⟨0, by decide⟩) ^ 2 = 225 / 256
      rw [h20]; norm_num
    · rw [becBhattacharyyaRec_succ_ge 2 _ _ (by decide)]
      change (becBhattacharyyaRec 2 (1 / 2 : ℝ) ⟨1, by decide⟩) ^ 2 = 49 / 256
      rw [h21]; norm_num
    · rw [becBhattacharyyaRec_succ_ge 2 _ _ (by decide)]
      change (becBhattacharyyaRec 2 (1 / 2 : ℝ) ⟨2, by decide⟩) ^ 2 = 81 / 256
      rw [h22]; norm_num
    · rw [becBhattacharyyaRec_succ_ge 2 _ _ (by decide)]
      change (becBhattacharyyaRec 2 (1 / 2 : ℝ) ⟨3, by decide⟩) ^ 2 = 1 / 256
      rw [h23]; norm_num
  have hgood : ∀ i ∈ polar844InfoSet, becBhattacharyyaRec 3 (1 / 2 : ℝ) i < 1 / 2 := by
    intro i hi
    fin_cases i <;> simp [polar844InfoSet] at hi <;> linarith
  have hbad : ∀ j ∈ polar844InfoSetᶜ, (1 / 2 : ℝ) < becBhattacharyyaRec 3 (1 / 2 : ℝ) j := by
    intro j hj
    fin_cases j <;> simp [polar844InfoSet] at hj <;> linarith
  refine ⟨hgood, hbad, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    by_contra hnot
    have hcompl : i ∈ polar844InfoSetᶜ := Finset.mem_compl.mpr hnot
    have hcard_eq : (bhattacharyyaInfoSet (becBhattacharyyaRec 3 (1 / 2 : ℝ)) 4).card =
        polar844InfoSet.card := by
      rw [card_bhattacharyyaInfoSet _ (by decide), card_polar844InfoSet]
    have hnot_sub :
        ¬ polar844InfoSet ⊆ bhattacharyyaInfoSet (becBhattacharyyaRec 3 (1 / 2 : ℝ)) 4 := by
      intro hsub
      have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.le
      rw [heq] at hnot
      exact hnot hi
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨j, hjA, hjnot⟩ := hnot_sub
    have hjfr : j ∈ bhattacharyyaFrozenSet (becBhattacharyyaRec 3 (1 / 2 : ℝ)) 4 :=
      (mem_bhattacharyyaFrozenSet _ 4).mpr hjnot
    have hle := bhattacharyyaInfoSet_le_frozen (becBhattacharyyaRec 3 (1 / 2 : ℝ)) 4 hi hjfr
    linarith [hgood j hjA, hbad i hcompl]
  · rw [card_polar844InfoSet, card_bhattacharyyaInfoSet _ (by decide)]

/-- **Concrete Table 1 & Section 4.2 Witness at $(n, k, t) = (256, 16, 16)$**: verifies
$\log_2 256 = 8 < 16$, strict encryption and decryption complexity reductions over McEliece,
and strict encryption vs. decryption memory ordering. -/
theorem table1_256_16_16_witness :
    Real.logb 2 (256 : ℝ) = 8 ∧
      pkcEncOps 256 16 < mcElieceEncOps 256 16 ∧
      pkcDecOps 256 16 < mcElieceDecOps 256 16 16 ∧
      pkcDecOpsPerBit 256 16 < mcElieceDecOpsPerBit 256 16 16 ∧
      pkcEncMemory 256 16 16 < pkcDecMemory 256 16 16 := by
  have hlog : Real.logb 2 (256 : ℝ) = 8 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have ht : Real.logb 2 (256 : ℝ) < 16 := by rw [hlog]; norm_num
  refine ⟨hlog, (pkcEncOps_lt_mcElieceEncOps (by decide) (by decide)).1,
    pkcDecOps_lt_mcElieceDecOps (by norm_num) ht,
    pkcDecOpsPerBit_lt_mcElieceDecOpsPerBit (by norm_num) (by norm_num) ht,
    pkcEncMemory_lt_pkcDecMemory (by decide) 16 16⟩

end Papers.arxiv_2212_13421
