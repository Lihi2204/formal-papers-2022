module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ke, Minqing Zhang, Xinpeng Zhang,
   Yiliang Han, Jia Liu, "Reversible Data hiding in Encrypted Domain with Public Key Embedding
   Mechanism", arXiv:2208.14510, https://arxiv.org/abs/2208.14510. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2208_14510.LWE
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Public Key Recoding on Encryption Redundancy (PKR-ER)

This module formalizes the PKR-ER reversible data hiding algorithm in `arXiv:2208.14510`
(Section III.C, Equations (24)–(28), and Section IV.A.2, Equations (29)–(31)).

## Main definitions

* `Papers.arxiv_2208_14510.qStep`: quantization step `Q_step = ⌊q / 2^(N + 2)⌋`
  (Section III.C.1).
* `Papers.arxiv_2208_14510.pkrSign`: sign factor `γ ∈ {+1, -1}` (Eq. (24)).
* `Papers.arxiv_2208_14510.bitsToNat` / `natToBits`: `N`-bit binary-decimal bijection
  (Eq. (25) and Section III.C.6 Step 3).
* `Papers.arxiv_2208_14510.pkrEmbed`: ciphertext recoding `c' = c + m_e · γ · Q_step`
  (Eq. (26)).
* `Papers.arxiv_2208_14510.pkrExtractPaper`: literal extraction formula of Eq. (28).
* `Papers.arxiv_2208_14510.pkrExtract`: anchor-referenced exact extraction formula valid for
  all moduli `q ≥ 2^(N + 2)`.
* `Papers.arxiv_2208_14510.pkrAlphaMin`: minimum LWE noise parameter `α_min = 2 √n / q`
  (Section IV.A.2.a).

## Main results

* `Papers.arxiv_2208_14510.pkr_decrypt_embed_correct`: lossless direct decryption
  `Dec_s(c') = m` under `|eᵀ a_r| < Q_step` (Eqs. (27), (29), (30)).
* `Papers.arxiv_2208_14510.pkr_decrypt_eq30_not_necessary`: counterexample showing Eq. (30) is
  sufficient rather than strictly necessary for direct decryption.
* `Papers.arxiv_2208_14510.pkr_extract_correct`: exact private extraction of `m_e` and `b_e`
  using `pkrExtract` for all `q ≥ 2^(N + 2)` and `|eᵀ a_r| < Q_step`.
* `Papers.arxiv_2208_14510.pkr_extract_paper_correct_of_mod_le_one`: exact extraction of
  literal Eq. (28) whenever `q % 2^(N + 2) ≤ 1` (covering `q = 57601` and `q = 78401`).
* `Papers.arxiv_2208_14510.pkr_extract_paper_counterexample_table5`: counterexample showing
  literal Eq. (28) fails at the Table V prime `q = 144407, N = 2` (`q % 16 = 7`) even for
  `|eᵀ a_r| = 1 < Q_step`.
* `Papers.arxiv_2208_14510.pkr_decryption_error_bound`: repaired Mills-ratio Gaussian
  decryption-error bound for Eq. (31), monotonicity in `N` and `α`, and
  `pkr_eq31_counterexample` refuting the unscaled `2^N` denominator in the printed exponent.
-/

public section

namespace Papers.arxiv_2208_14510

open scoped BigOperators NNReal

/-! ### Core PKR-ER Definitions (Section III.C, Eqs. (24)–(28)) -/

/-- Quantization step `Q_step = ⌊q / 2^(N + 2)⌋` dividing each quadrant of `ZMod q` into `2^N`
sub-regions (Section III.C.1). -/
def qStep (q N : ℕ) : ℕ := q / 2 ^ (N + 2)

/-- Sign factor `γ ∈ {+1, -1}` computed from the quantization variable `λ` (Eq. (24)):
`+1` on `[0, ⌊q/4⌋) ∪ [⌊q/2⌋, ⌊3q/4⌋)` and `-1` on `[⌊q/4⌋, ⌊q/2⌋) ∪ [⌊3q/4⌋, q)`. -/
def pkrSign (q : ℕ) (lam : ZMod q) : ℤ :=
  if lam.val < q / 4 ∨ (q / 2 ≤ lam.val ∧ lam.val < 3 * q / 4) then 1 else -1

/-- Characterization of `pkrSign` by quadrant intervals (Eq. (24)). -/
theorem pkrSign_eq_ite (q : ℕ) (lam : ZMod q) :
    pkrSign q lam =
      if lam.val < q / 4 ∨ (q / 2 ≤ lam.val ∧ lam.val < 3 * q / 4) then 1 else -1 := by rfl

/-- Characterization of `qStep q N = q / 2 ^ (N + 2)`. -/
theorem qStep_eq_div (q N : ℕ) : qStep q N = q / 2 ^ (N + 2) := by rfl

/-- Convert an `N`-bit message `b_e : Fin N → Bool` into its decimal value
`m_e = ∑ i, b_e(i) · 2^i ∈ {0, ..., 2^N - 1}` (Eq. (25), 0-indexed). -/
def bitsToNat {N : ℕ} (be : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, (be i).toNat * 2 ^ i.val

/-- Convert a natural number `m_e < 2^N` back to its `N`-bit binary representation
(Section III.C.6 Step 3). -/
def natToBits (N : ℕ) (me : ℕ) : Fin N → Bool :=
  fun i ↦ me.testBit i.val

/-- Public embedding shift `m_e · γ · Q_step ∈ ZMod q` from PEK `γ Q_step` (Eq. (26)). -/
def pkrEmbedShift (q N : ℕ) (γ : ℤ) (me : ℕ) : ZMod q :=
  (((me : ℤ) * (γ * (qStep q N : ℤ))) : ZMod q)

/-- Embedding message `0` produces zero ciphertext shift. -/
@[simp]
theorem pkrEmbedShift_zero (q N : ℕ) (γ : ℤ) : pkrEmbedShift q N γ 0 = 0 := by
  simp [pkrEmbedShift]

/-- PKR-ER ciphertext recoding `c' = (u, c + m_e · γ · Q_step)` (Eq. (26)). -/
def pkrEmbed {n q : ℕ} (N : ℕ) (ct : LWECiphertext n q) (γ : ℤ) (me : ℕ) :
    LWECiphertext n q where
  u := ct.u
  c := ct.c + pkrEmbedShift q N γ me

@[simp]
theorem pkrEmbed_u {n q : ℕ} (N : ℕ) (ct : LWECiphertext n q) (γ : ℤ) (me : ℕ) :
    (pkrEmbed N ct γ me).u = ct.u := by rfl

@[simp]
theorem pkrEmbed_c {n q : ℕ} (N : ℕ) (ct : LWECiphertext n q) (γ : ℤ) (me : ℕ) :
    (pkrEmbed N ct γ me).c = ct.c + pkrEmbedShift q N γ me := by rfl

/-- Natural-number ceiling division `⌈a / b⌉ = (a + b - 1) / b` for `b > 0`. -/
def natCeilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Literal extraction formula of Eq. (28) (with floor on branches 1 and 3 and ceiling on branches
2 and 4). -/
def pkrExtractPaper (q N : ℕ) (lam : ZMod q) : ℤ :=
  let Q := qStep q N
  let v := lam.val
  if v < q / 4 then ((v / Q : ℕ) : ℤ)
  else if v < q / 2 then ((2 ^ (N + 1) : ℕ) : ℤ) - (natCeilDiv v Q : ℤ)
  else if v < 3 * q / 4 then ((v / Q : ℕ) : ℤ) - ((2 ^ (N + 1) : ℕ) : ℤ)
  else ((2 ^ (N + 2) : ℕ) : ℤ) - (natCeilDiv v Q : ℤ)

/-- Anchor-referenced exact PKR-ER extraction formula valid for every modulus `q ≥ 2^(N + 2)`,
agreeing with Eq. (28) whenever `q % 2^(N + 2) ≤ 1`. -/
def pkrExtract (q N : ℕ) (lam : ZMod q) : ℕ :=
  let Q := qStep q N
  let v := lam.val
  if v < q / 4 then v / Q
  else if v < q / 2 then (q / 2 - 1 - v) / Q
  else if v < 3 * q / 4 then (v - q / 2) / Q
  else (q - 1 - v) / Q

/-! ### Basic Lemmas on Binary Conversion, Ceiling Division, and Marked `λ'` -/

/-- `natCeilDiv a b` equals the real ceiling `⌈(a : ℝ) / (b : ℝ)⌉` for every `b > 0`. -/
theorem natCeilDiv_eq_intCeil_div {a b : ℕ} (hb : 0 < b) :
    (natCeilDiv a b : ℤ) = ⌈(a : ℝ) / (b : ℝ)⌉ := by
  symm
  rw [Int.ceil_eq_iff]
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h1 : natCeilDiv a b * b < a + b := by
    simp only [natCeilDiv]
    have := Nat.div_mul_le_self (a + b - 1) b
    omega
  have h2 : a ≤ natCeilDiv a b * b := by
    simp only [natCeilDiv]
    have hdiv := Nat.div_add_mod (a + b - 1) b
    rw [mul_comm] at hdiv
    have hmod := Nat.mod_lt (a + b - 1) hb
    omega
  have h1R : ((natCeilDiv a b : ℤ) - 1 : ℝ) * (b : ℝ) < (a : ℝ) := by
    have : ((natCeilDiv a b * b : ℕ) : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_lt.mpr h1
    push_cast at this ⊢
    linarith
  have h2R : (a : ℝ) ≤ (natCeilDiv a b : ℝ) * (b : ℝ) := by
    have : (a : ℝ) ≤ ((natCeilDiv a b * b : ℕ) : ℝ) := Nat.cast_le.mpr h2
    push_cast at this
    exact this
  constructor
  · rw [lt_div_iff₀ hbR]
    simpa using h1R
  · rw [div_le_iff₀ hbR]
    simpa using h2R

/-- The marked quantization variable shifts by `pkrEmbedShift q N γ me` (Eqs. (21), (26)). -/
theorem lweQuantVar_pkrEmbed {n q : ℕ} (N : ℕ) (s : Fin n → ZMod q)
    (ct : LWECiphertext n q) (γ : ℤ) (me : ℕ) :
    lweQuantVar s (pkrEmbed N ct γ me) = lweQuantVar s ct + pkrEmbedShift q N γ me :=
  lweQuantVar_add_c s ct (pkrEmbedShift q N γ me)

/-- Every `N`-bit binary message converts to an integer strictly less than `2^N`. -/
theorem bitsToNat_lt {N : ℕ} (be : Fin N → Bool) : bitsToNat be < 2 ^ N := by
  induction N with
  | zero => simp [bitsToNat]
  | succ k ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin k, (be i.castSucc).toNat * 2 ^ i.val < 2 ^ k := ih _
    have hhead : (be (Fin.last k)).toNat ≤ 1 := by cases be (Fin.last k) <;> decide
    have hmul : (be (Fin.last k)).toNat * 2 ^ k ≤ 2 ^ k := by
      simpa using Nat.mul_le_mul_right (2 ^ k) hhead
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- Binary-to-decimal-to-binary round-trip identity (Eq. (25) & Section III.C.6 Step 3). -/
theorem natToBits_bitsToNat {N : ℕ} (be : Fin N → Bool) :
    natToBits N (bitsToNat be) = be := by
  induction N with
  | zero => ext i; exact Fin.elim0 i
  | succ k ih =>
    ext i
    rw [natToBits, bitsToNat, Fin.sum_univ_castSucc]
    set lo := bitsToNat (fun j : Fin k ↦ be j.castSucc)
    have hlo_lt : lo < 2 ^ k := bitsToNat_lt _
    have hsum : ∑ j : Fin k, (be j.castSucc).toNat * 2 ^ j.castSucc.val +
        (be (Fin.last k)).toNat * 2 ^ (Fin.last k).val =
        lo + (be (Fin.last k)).toNat * 2 ^ k := by
      simp [lo, bitsToNat]
    rw [hsum]
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.val_last, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (lo + (be (Fin.last k)).toNat * 2 ^ k) / 2 ^ k = (be (Fin.last k)).toNat := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
      rw [hdiv]
      cases be (Fin.last k) <;> decide
    | cast j =>
      simp only [Fin.val_castSucc, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdvd : 2 ^ j.val ∣ 2 ^ k := Nat.pow_dvd_pow 2 j.isLt.le
      obtain ⟨t, ht⟩ := hdvd
      have ht_even : 2 ∣ t := by
        have hdvd2 : 2 ^ (j.val + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 j.isLt
        obtain ⟨u, hu⟩ := hdvd2
        have hpos : 0 < 2 ^ j.val := by positivity
        have : 2 ^ j.val * t = 2 ^ j.val * (2 * u) := by
          calc 2 ^ j.val * t = 2 ^ k := ht.symm
            _ = 2 ^ (j.val + 1) * u := hu
            _ = 2 ^ j.val * (2 * u) := by ring
        have ht_eq : t = 2 * u := Nat.eq_of_mul_eq_mul_left hpos this
        exact ⟨u, ht_eq⟩
      obtain ⟨u, rfl⟩ := ht_even
      have hdiv : (lo + (be (Fin.last k)).toNat * 2 ^ k) / 2 ^ j.val =
          lo / 2 ^ j.val + 2 * ((be (Fin.last k)).toNat * u) := by
        have hmul : (be (Fin.last k)).toNat * 2 ^ k =
            (2 * ((be (Fin.last k)).toNat * u)) * 2 ^ j.val := by
          rw [ht]; ring
        rw [hmul, Nat.add_mul_div_right _ _ (by positivity)]
      rw [hdiv, Nat.and_comm, Nat.and_one_is_mod, Nat.add_mul_mod_self_left,
        ← Nat.and_one_is_mod, Nat.and_comm]
      have hih := congr_fun (ih (fun r : Fin k ↦ be r.castSucc)) j
      simpa [natToBits, Nat.testBit, Nat.shiftRight_eq_div_pow, lo] using hih

/-- Decimal-to-binary-to-decimal round-trip identity for `m_e < 2^N`. -/
theorem bitsToNat_natToBits {N me : ℕ} (hme : me < 2 ^ N) :
    bitsToNat (natToBits N me) = me := by
  induction N generalizing me with
  | zero => simp [bitsToNat]; omega
  | succ k ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    have hlo_lt : me % 2 ^ k < 2 ^ k := Nat.mod_lt me (by positivity)
    have hdiv_lt : me / 2 ^ k < 2 := by
      have hmul : me < 2 ^ k * 2 := by
        have : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
        omega
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hbit_eq : ∀ j : Fin k, natToBits (k + 1) me j.castSucc = natToBits k (me % 2 ^ k) j := by
      intro j
      simp only [natToBits, Fin.val_castSucc, Nat.testBit_mod_two_pow, j.isLt, decide_true,
        Bool.true_and]
    have hsum_lo : ∑ j : Fin k, (natToBits (k + 1) me j.castSucc).toNat * 2 ^ j.castSucc.val =
        me % 2 ^ k := by
      have : ∑ j : Fin k, (natToBits (k + 1) me j.castSucc).toNat * 2 ^ j.castSucc.val =
          bitsToNat (natToBits k (me % 2 ^ k)) := by
        simp only [bitsToNat, Fin.val_castSucc]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hbit_eq j]
      rw [this, ih hlo_lt]
    rw [hsum_lo]
    have hlast : (natToBits (k + 1) me (Fin.last k)).toNat = me / 2 ^ k := by
      simp only [natToBits, Fin.val_last, Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.and_comm, Nat.and_one_is_mod]
      generalize me / 2 ^ k = q at hdiv_lt ⊢
      have h01 : q = 0 ∨ q = 1 := by omega
      rcases h01 with rfl | rfl <;> rfl
    rw [hlast, Fin.val_last]
    have hdm := Nat.div_add_mod me (2 ^ k)
    linarith

/-! ### Core 4-Quadrant Analysis & PKR-ER Correctness (Eqs. (26)–(30)) -/

/-- Exact quadrant values of `λ`, `γ`, and marked `λ' = λ + m_e γ Q_step` under `|E| < Q_step`
(Eqs. (24), (26), (29), (30)). -/
private lemma pkr_quadrant_analysis {q N : ℕ} (hq : 2 ^ (N + 2) ≤ q)
    (m : Bool) (E : ℤ) (me : ℕ) (hE : |E| < (qStep q N : ℕ)) (hme : me < 2 ^ N) :
    let lam : ZMod q := (E : ZMod q) + ((m.toNat * (q / 2) : ℕ) : ZMod q)
    let γ := pkrSign q lam
    let lam' : ZMod q := lam + pkrEmbedShift q N γ me
    lweDecryptResidue q lam' = m ∧
    pkrExtract q N lam' = me ∧
    (q % 2 ^ (N + 2) ≤ 1 → pkrExtractPaper q N lam' = (me : ℤ)) := by
  set Q := qStep q N
  set r := q % 2 ^ (N + 2)
  have hQ_pos : 0 < Q := Nat.div_pos hq (by positivity)
  have hpow4 : 2 ^ (N + 2) = 4 * 2 ^ N := by ring
  have hpow2 : 2 ^ (N + 1) = 2 * 2 ^ N := by ring
  have hq_decomp : q = 4 * (2 ^ N * Q) + r := by
    have hdm := Nat.div_add_mod q (2 ^ (N + 2))
    change 2 ^ (N + 2) * Q + r = q at hdm
    nlinarith
  have hr_lt : r < 4 * 2 ^ N := by
    rw [← hpow4]
    exact Nat.mod_lt q (by positivity)
  have hpowN_pos : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
  have hQ_le_q4 : Q ≤ 2 ^ N * Q := Nat.le_mul_of_pos_left Q (by omega)
  have hq4 : q / 4 = 2 ^ N * Q + r / 4 := by omega
  have hq2 : q / 2 = 2 * (2 ^ N * Q) + r / 2 := by omega
  have hq34 : 3 * q / 4 = 3 * (2 ^ N * Q) + 3 * r / 4 := by omega
  have hE_lo : -(Q : ℤ) < E := by linarith [(abs_lt.mp hE).1]
  have hE_hi : E < (Q : ℤ) := (abs_lt.mp hE).2
  have hmeQ_le : me * Q ≤ (2 ^ N - 1) * Q := Nat.mul_le_mul_right Q (by omega)
  have hmeQ_lt : me * Q + Q ≤ 2 ^ N * Q := by
    have : (2 ^ N - 1) * Q + Q = 2 ^ N * Q := by
      have := Nat.sub_add_cancel hpowN_pos
      nlinarith
    omega
  set lam : ZMod q := (E : ZMod q) + ((m.toNat * (q / 2) : ℕ) : ZMod q)
  cases m with
  | false =>
    have hlam_eq : lam = (E : ZMod q) := by simp [lam]
    by_cases hE0 : 0 ≤ E
    · -- Region I: m = 0, 0 ≤ E < Q
      lift E to ℕ using hE0 with e
      have he_lt : e < Q := by omega
      have hlam_val : lam.val = e := by
        rw [hlam_eq, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]
      have hγ : pkrSign q lam = 1 := by
        simp only [pkrSign, hlam_val]
        split_ifs with h
        · rfl
        · exfalso; exact h (Or.inl (by omega))
      have hlam'_eq : lam + pkrEmbedShift q N (pkrSign q lam) me =
          ((e + me * Q : ℕ) : ZMod q) := by
        rw [hγ, hlam_eq, pkrEmbedShift]
        push_cast; ring
      have hlam'_val : (lam + pkrEmbedShift q N (pkrSign q lam) me).val = e + me * Q := by
        rw [hlam'_eq, ZMod.val_natCast_of_lt (by omega)]
      refine ⟨?_, ?_, ?_⟩
      · rw [lweDecryptResidue_eq_false_iff, hlam'_val]; left; omega
      · simp only [pkrExtract, hlam'_val]
        split_ifs <;> try omega
        rw [Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt he_lt, zero_add]
      · intro _
        simp only [pkrExtractPaper, hlam'_val]
        split_ifs <;> try omega
        rw [Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt he_lt, zero_add]
    · -- Region IV: m = 0, -Q < E < 0
      push Not at hE0
      have hpos : 0 < -E := by omega
      lift (-E) to ℕ using hpos.le with t ht
      have ht_pos : 1 ≤ t := by omega
      have ht_lt : t < Q := by omega
      have hE_eq : E = -(t : ℤ) := by omega
      have hlam_cast : lam = ((q - t : ℕ) : ZMod q) := by
        rw [hlam_eq, hE_eq, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Int.cast_neg,
          Int.cast_natCast]
      have hlam_val : lam.val = q - t := by
        rw [hlam_cast, ZMod.val_natCast_of_lt (by omega)]
      have hγ : pkrSign q lam = -1 := by
        simp only [pkrSign, hlam_val]
        split_ifs with h
        · exfalso; omega
        · rfl
      have hlam'_eq : lam + pkrEmbedShift q N (pkrSign q lam) me =
          ((q - t - me * Q : ℕ) : ZMod q) := by
        rw [hγ, hlam_eq, hE_eq, pkrEmbedShift]
        have hsub : t + me * Q ≤ q := by omega
        have h1 : ((q - t - me * Q : ℕ) : ZMod q) = ((q - (t + me * Q) : ℕ) : ZMod q) := by
          congr 1; omega
        rw [h1, Nat.cast_sub hsub, ZMod.natCast_self, zero_sub]
        push_cast; ring
      have hlam'_val : (lam + pkrEmbedShift q N (pkrSign q lam) me).val = q - t - me * Q := by
        rw [hlam'_eq, ZMod.val_natCast_of_lt (by omega)]
      have hge34 : 3 * q / 4 ≤ q - t - me * Q := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [lweDecryptResidue_eq_false_iff, hlam'_val]; right; omega
      · simp only [pkrExtract, hlam'_val]
        split_ifs <;> try omega
        have hnum : q - 1 - (q - t - me * Q) = (t - 1) + me * Q := by omega
        rw [hnum, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt (by omega), zero_add]
      · intro hr1
        simp only [pkrExtractPaper, hlam'_val]
        split_ifs <;> try omega
        have hceil : natCeilDiv (q - t - me * Q) Q = 2 ^ (N + 2) - me := by
          simp only [natCeilDiv]
          have hnum : q - t - me * Q + Q - 1 = (Q - 1 + r - t) + (2 ^ (N + 2) - me) * Q := by
            have hle_me : me ≤ 2 ^ (N + 2) := by omega
            have hmul : (2 ^ (N + 2) - me) * Q = 4 * (2 ^ N * Q) - me * Q := by
              rw [Nat.sub_mul, hpow4]; ring_nf
            omega
          rw [hnum, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt (by omega), zero_add]
        rw [hceil]
        have hle_me : me ≤ 2 ^ (N + 2) := by omega
        omega
  | true =>
    have hlam_eq : lam = (E : ZMod q) + ((q / 2 : ℕ) : ZMod q) := by simp [lam]
    by_cases hE0 : 0 ≤ E
    · -- Region III: m = 1, 0 ≤ E < Q
      lift E to ℕ using hE0 with e
      have he_lt : e < Q := by omega
      have hlam_cast : lam = ((q / 2 + e : ℕ) : ZMod q) := by
        rw [hlam_eq]; push_cast; ring
      have hlam_val : lam.val = q / 2 + e := by
        rw [hlam_cast, ZMod.val_natCast_of_lt (by omega)]
      have hγ : pkrSign q lam = 1 := by
        simp only [pkrSign, hlam_val]
        split_ifs with h
        · rfl
        · exfalso; exact h (Or.inr ⟨by omega, by omega⟩)
      have hlam'_eq : lam + pkrEmbedShift q N (pkrSign q lam) me =
          ((q / 2 + e + me * Q : ℕ) : ZMod q) := by
        rw [hγ, hlam_eq, pkrEmbedShift]; push_cast; ring
      have hlam'_val : (lam + pkrEmbedShift q N (pkrSign q lam) me).val =
          q / 2 + e + me * Q := by
        rw [hlam'_eq, ZMod.val_natCast_of_lt (by omega)]
      refine ⟨?_, ?_, ?_⟩
      · rw [lweDecryptResidue_eq_true_iff, hlam'_val]; omega
      · simp only [pkrExtract, hlam'_val]
        split_ifs <;> try omega
        have hnum : q / 2 + e + me * Q - q / 2 = e + me * Q := by omega
        rw [hnum, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt he_lt, zero_add]
      · intro hr1
        simp only [pkrExtractPaper, hlam'_val]
        split_ifs <;> try omega
        have hq2_exact : q / 2 = 2 ^ (N + 1) * Q := by
          have hr2 : r / 2 = 0 := by omega
          rw [hq2, hr2, add_zero, hpow2]; ring
        have hnum : q / 2 + e + me * Q = e + (2 ^ (N + 1) + me) * Q := by
          rw [hq2_exact]; ring
        rw [hnum, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt he_lt, zero_add]
        omega
    · -- Region II: m = 1, -Q < E < 0
      push Not at hE0
      have hpos : 0 < -E := by omega
      lift (-E) to ℕ using hpos.le with t ht
      have ht_pos : 1 ≤ t := by omega
      have ht_lt : t < Q := by omega
      have hE_eq : E = -(t : ℤ) := by omega
      have hlam_cast : lam = ((q / 2 - t : ℕ) : ZMod q) := by
        rw [hlam_eq, hE_eq, Nat.cast_sub (by omega)]
        push_cast; ring
      have hlam_val : lam.val = q / 2 - t := by
        rw [hlam_cast, ZMod.val_natCast_of_lt (by omega)]
      have hγ : pkrSign q lam = -1 := by
        simp only [pkrSign, hlam_val]
        split_ifs with h
        · exfalso; omega
        · rfl
      have hlam'_eq : lam + pkrEmbedShift q N (pkrSign q lam) me =
          ((q / 2 - t - me * Q : ℕ) : ZMod q) := by
        rw [hγ, hlam_eq, hE_eq, pkrEmbedShift]
        have hsub : t + me * Q ≤ q / 2 := by omega
        have h1 : ((q / 2 - t - me * Q : ℕ) : ZMod q) =
            ((q / 2 - (t + me * Q) : ℕ) : ZMod q) := by congr 1; omega
        rw [h1, Nat.cast_sub hsub]
        push_cast; ring
      have hlam'_val : (lam + pkrEmbedShift q N (pkrSign q lam) me).val =
          q / 2 - t - me * Q := by
        rw [hlam'_eq, ZMod.val_natCast_of_lt (by omega)]
      refine ⟨?_, ?_, ?_⟩
      · rw [lweDecryptResidue_eq_true_iff, hlam'_val]; omega
      · simp only [pkrExtract, hlam'_val]
        split_ifs <;> try omega
        have hnum : q / 2 - 1 - (q / 2 - t - me * Q) = (t - 1) + me * Q := by omega
        rw [hnum, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt (by omega), zero_add]
      · intro hr1
        simp only [pkrExtractPaper, hlam'_val]
        split_ifs <;> try omega
        have hq2_exact : q / 2 = 2 ^ (N + 1) * Q := by
          have hr2 : r / 2 = 0 := by omega
          rw [hq2, hr2, add_zero, hpow2]; ring
        have hceil : natCeilDiv (q / 2 - t - me * Q) Q = 2 ^ (N + 1) - me := by
          simp only [natCeilDiv]
          have hnum : q / 2 - t - me * Q + Q - 1 = (Q - 1 - t) + (2 ^ (N + 1) - me) * Q := by
            have hmul : (2 ^ (N + 1) - me) * Q = 2 ^ (N + 1) * Q - me * Q := Nat.sub_mul _ _ _
            omega
          rw [hnum, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt (by omega), zero_add]
        rw [hceil]
        have hle_me : me ≤ 2 ^ (N + 1) := by omega
        omega

/-- Direct lossless decryption of a PKR-ER marked ciphertext (Sections III.C.5 & IV.A.2.a,
Eqs. (27), (29), (30)): for any `q ≥ 2^(N + 2)`, any noise with `|eᵀ a_r| < Q_step`, and any
`N`-bit message `b_e`, `lweDecrypt s c' = m` with zero distortion (`PSNR₁ = ∞`). -/
theorem pkr_decrypt_embed_correct {n d q N : ℕ} (hq : 2 ^ (N + 2) ≤ q)
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (s : Fin n → ZMod q) (e : Fin d → ℤ)
    (m : Bool) (ar : Fin d → Bool) (be : Fin N → Bool)
    (hnoise : |intNoiseInner e ar| < (qStep q N : ℕ)) :
    let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))
    let ct := lweEncrypt pk m ar
    let γ := pkrSign q (lweQuantVar s ct)
    let ct' := pkrEmbed N ct γ (bitsToNat be)
    lweDecrypt s ct' = m := by
  dsimp only
  rw [lweDecrypt_eq_residue, lweQuantVar_pkrEmbed, lweQuantVar_lweEncrypt,
    ← intNoiseInner_cast_eq_dotProduct]
  exact (pkr_quadrant_analysis hq m (intNoiseInner e ar) (bitsToNat be) hnoise
    (bitsToNat_lt be)).1

/-- Exact data extraction of a PKR-ER marked ciphertext using the anchor-referenced extractor
`pkrExtract` (Section III.C.6 & IV.A.2.b): recovers both `m_e` and `b_e` with 100% accuracy for
all `q ≥ 2^(N + 2)` and `|eᵀ a_r| < Q_step`. -/
theorem pkr_extract_correct {n d q N : ℕ} (hq : 2 ^ (N + 2) ≤ q)
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (s : Fin n → ZMod q) (e : Fin d → ℤ)
    (m : Bool) (ar : Fin d → Bool) (be : Fin N → Bool)
    (hnoise : |intNoiseInner e ar| < (qStep q N : ℕ)) :
    let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))
    let ct := lweEncrypt pk m ar
    let γ := pkrSign q (lweQuantVar s ct)
    let ct' := pkrEmbed N ct γ (bitsToNat be)
    pkrExtract q N (lweQuantVar s ct') = bitsToNat be ∧
    natToBits N (pkrExtract q N (lweQuantVar s ct')) = be := by
  dsimp only
  rw [lweQuantVar_pkrEmbed, lweQuantVar_lweEncrypt, ← intNoiseInner_cast_eq_dotProduct]
  have hrec := (pkr_quadrant_analysis hq m (intNoiseInner e ar) (bitsToNat be) hnoise
    (bitsToNat_lt be)).2.1
  exact ⟨hrec, by rw [hrec, natToBits_bitsToNat]⟩

/-- Separability of PKR-ER (Section III.D(d) & IV.A.2): from the same marked ciphertext `ct'`,
direct decryption recovers `m` and private extraction recovers `b_e` independently. -/
theorem pkr_separable_decryption_extraction {n d q N : ℕ} (hq : 2 ^ (N + 2) ≤ q)
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (s : Fin n → ZMod q) (e : Fin d → ℤ)
    (m : Bool) (ar : Fin d → Bool) (be : Fin N → Bool)
    (hnoise : |intNoiseInner e ar| < (qStep q N : ℕ)) :
    let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))
    let ct := lweEncrypt pk m ar
    let γ := pkrSign q (lweQuantVar s ct)
    let ct' := pkrEmbed N ct γ (bitsToNat be)
    lweDecrypt s ct' = m ∧ natToBits N (pkrExtract q N (lweQuantVar s ct')) = be :=
  ⟨pkr_decrypt_embed_correct hq A s e m ar be hnoise,
    (pkr_extract_correct hq A s e m ar be hnoise).2⟩

/-- Exactness of literal Eq. (28) (`pkrExtractPaper`) whenever `q % 2^(N + 2) ≤ 1`
(which holds for the paper's `n = 240, q = 57601` for `N ≤ 6` and `n = 280, q = 78401`). -/
theorem pkr_extract_paper_correct_of_mod_le_one {n d q N : ℕ} (hq : 2 ^ (N + 2) ≤ q)
    (hmod : q % 2 ^ (N + 2) ≤ 1)
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (s : Fin n → ZMod q) (e : Fin d → ℤ)
    (m : Bool) (ar : Fin d → Bool) (be : Fin N → Bool)
    (hnoise : |intNoiseInner e ar| < (qStep q N : ℕ)) :
    let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))
    let ct := lweEncrypt pk m ar
    let γ := pkrSign q (lweQuantVar s ct)
    let ct' := pkrEmbed N ct γ (bitsToNat be)
    pkrExtractPaper q N (lweQuantVar s ct') = (bitsToNat be : ℤ) := by
  dsimp only
  rw [lweQuantVar_pkrEmbed, lweQuantVar_lweEncrypt, ← intNoiseInner_cast_eq_dotProduct]
  exact (pkr_quadrant_analysis hq m (intNoiseInner e ar) (bitsToNat be) hnoise
    (bitsToNat_lt be)).2.2 hmod

/-! ### Compiled-Source Discrepancy Counterexamples (Eqs. (28) and (30)) -/

/-- Counterexample to literal Eq. (28) at the Table V prime modulus `q = 144407`
(the minimum prime above `380² = 144400`, with `N = 2`, `Q_step = 9025`, `q % 16 = 7`):
even with noise `|eᵀ a_r| = 1 < 9025 = Q_step`, `m = 0`, and `m_e = 0`, literal Eq. (28)
outputs `-1 ≠ 0`, whereas `pkrExtract` outputs `0`. -/
theorem pkr_extract_paper_counterexample_table5 :
    Nat.Prime 144407 ∧ 380 ^ 2 < 144407 ∧ 144407 < 2 * 380 ^ 2 ∧
    ∃ (A : Matrix (Fin 1) (Fin 1) (ZMod 144407)) (s : Fin 1 → ZMod 144407)
      (e : Fin 1 → ℤ) (ar : Fin 1 → Bool),
      let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod 144407))
      let ct := lweEncrypt pk false ar
      let γ := pkrSign 144407 (lweQuantVar s ct)
      let ct' := pkrEmbed 2 ct γ 0
      |intNoiseInner e ar| < (qStep 144407 2 : ℕ) ∧
      pkrExtractPaper 144407 2 (lweQuantVar s ct') = -1 ∧
      pkrExtractPaper 144407 2 (lweQuantVar s ct') ≠ (0 : ℤ) ∧
      pkrExtract 144407 2 (lweQuantVar s ct') = 0 := by
  have hprime : Nat.Prime 144407 := by norm_num
  refine ⟨hprime, by norm_num, by norm_num, ?_⟩
  let A : Matrix (Fin 1) (Fin 1) (ZMod 144407) := Matrix.of fun _ _ ↦ 1
  let s : Fin 1 → ZMod 144407 := fun _ ↦ 7
  let e : Fin 1 → ℤ := fun _ ↦ -1
  let ar : Fin 1 → Bool := fun _ ↦ true
  have hnoise_eq : intNoiseInner e ar = -1 := by
    rw [intNoiseInner_eq_sum]
    simp [e, ar]
  have hlam : lweQuantVar s
      (pkrEmbed 2 (lweEncrypt (lweKeyGenPublic A s (fun j ↦ (e j : ZMod 144407))) false ar)
        (pkrSign 144407 (lweQuantVar s
          (lweEncrypt (lweKeyGenPublic A s (fun j ↦ (e j : ZMod 144407))) false ar))) 0) =
      (-1 : ZMod 144407) := by
    rw [lweQuantVar_pkrEmbed, pkrEmbedShift_zero, add_zero, lweQuantVar_lweEncrypt,
      ← intNoiseInner_cast_eq_dotProduct, hnoise_eq]
    simp only [Bool.toNat_false, zero_mul, Nat.cast_zero, add_zero, Int.cast_neg, Int.cast_one]
  have hval : ((-1 : ZMod 144407)).val = 144406 := by
    have h := zmod_val_intCast_of_bounds (q := 144407) (z := -1) (by omega) (by omega)
    rw [Int.cast_neg, Int.cast_one] at h
    rw [h]
    norm_num
  refine ⟨A, s, e, ar, ?_, ?_, ?_, ?_⟩
  · rw [hnoise_eq]; norm_num [qStep]
  · rw [hlam]; unfold pkrExtractPaper; dsimp only; rw [hval]; norm_num [qStep, natCeilDiv]
  · rw [hlam]; unfold pkrExtractPaper; dsimp only; rw [hval]; norm_num [qStep, natCeilDiv]
  · rw [hlam]; unfold pkrExtract; dsimp only; rw [hval]; norm_num [qStep]

/-- Counterexample showing Eq. (30) (`|eᵀ a_r| < Q_step`) is sufficient but NOT strictly
necessary for lossless direct decryption (Section IV.A.2.a): for prime `q = 23` and `N = 1`
(`Q_step = 2`, `q % 8 = 7 ≥ 4`), noise `|eᵀ a_r| = 2 = Q_step` still decrypts every `(m, m_e)`
losslessly. -/
theorem pkr_decrypt_eq30_not_necessary :
    Nat.Prime 23 ∧
    ∃ (A : Matrix (Fin 1) (Fin 1) (ZMod 23)) (s : Fin 1 → ZMod 23)
      (e : Fin 1 → ℤ) (ar : Fin 1 → Bool),
      ¬(|intNoiseInner e ar| < (qStep 23 1 : ℕ)) ∧
      ∀ (m : Bool) (be : Fin 1 → Bool),
        let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod 23))
        let ct := lweEncrypt pk m ar
        let γ := pkrSign 23 (lweQuantVar s ct)
        lweDecrypt s (pkrEmbed 1 ct γ (bitsToNat be)) = m := by
  refine ⟨by norm_num, ?_⟩
  let A : Matrix (Fin 1) (Fin 1) (ZMod 23) := Matrix.of fun _ _ ↦ 1
  let s : Fin 1 → ZMod 23 := fun _ ↦ 5
  let e : Fin 1 → ℤ := fun _ ↦ 2
  let ar : Fin 1 → Bool := fun _ ↦ true
  have hnoise_eq : intNoiseInner e ar = 2 := by
    rw [intNoiseInner_eq_sum]; simp [e, ar]
  refine ⟨A, s, e, ar, ?_, fun m be ↦ ?_⟩
  · rw [hnoise_eq]; norm_num [qStep]
  · dsimp only
    rw [lweDecrypt_eq_residue, lweQuantVar_pkrEmbed, lweQuantVar_lweEncrypt,
      ← intNoiseInner_cast_eq_dotProduct, hnoise_eq]
    have hbe : bitsToNat be = 0 ∨ bitsToNat be = 1 := by
      have := bitsToNat_lt be; omega
    rcases hbe with h0 | h1
    · rw [h0]
      cases m
      · rw [lweDecryptResidue_eq_false_iff]
        simp only [Bool.toNat_false, zero_mul, Nat.cast_zero, add_zero, pkrEmbedShift,
          Int.cast_ofNat, zero_mul]
        left; decide
      · rw [lweDecryptResidue_eq_true_iff]
        simp only [Bool.toNat_true, one_mul, pkrEmbedShift, Int.cast_ofNat]
        decide
    · rw [h1]
      cases m
      · rw [lweDecryptResidue_eq_false_iff]
        simp only [Bool.toNat_false, zero_mul, Nat.cast_zero, add_zero, pkrEmbedShift, pkrSign,
          qStep, Int.cast_ofNat]
        left; decide
      · rw [lweDecryptResidue_eq_true_iff]
        simp only [Bool.toNat_true, one_mul, pkrEmbedShift, pkrSign, qStep, Int.cast_ofNat]
        decide

/-! ### Embedding Rate & Parameter Threshold (Section IV.A.2 & IV.C.2) -/

/-- PKR-ER embedding rate is `N` bits per bit of plaintext, or `8 * N` bits per 8-bit grayscale
pixel (Sections IV.A.2.a & IV.C.2). -/
theorem pkr_embedding_rate_bits (N numBits : ℕ) (hpos : 0 < numBits) :
    ((N * numBits : ℕ) : ℝ) / (numBits : ℝ) = (N : ℝ) ∧
    ((N * (8 * numBits) : ℕ) : ℝ) / (numBits : ℝ) = 8 * (N : ℝ) := by
  have hposR : (0 : ℝ) < (numBits : ℝ) := Nat.cast_pos.mpr hpos
  constructor <;> · push_cast; field_simp

/-- Minimum LWE noise parameter `α_min = 2 √n / q` required for LWE security (`α q > 2 √n`,
Section IV.A.2.a). -/
noncomputable def pkrAlphaMin (n q : ℝ) : ℝ := 2 * Real.sqrt n / q

/-- Equivalence for the LWE security lower bound `α q > 2 √n ↔ α > α_min`
(Section IV.A.2.a). -/
theorem pkr_alpha_min_iff {α q n : ℝ} (hq : 0 < q) :
    2 * Real.sqrt n < α * q ↔ pkrAlphaMin n q < α := by
  unfold pkrAlphaMin
  rw [div_lt_iff₀ hq]

/-! ### Gaussian Decryption-Error Tail Bound (Eq. (31), Counterexample & Sharp Repair) -/

/-- Standard Mills-ratio upper bound for the complementary error function:
for all `x > 0`, `erfc(x) ≤ exp(-x²) / (√π · x)`. -/
theorem erfc_mills_upper_bound {x : ℝ} (hx : 0 < x) :
    TauCeti.Real.erfc x ≤ Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t) - TauCeti.Real.erfc t
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (-(Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t ^ 2))) t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hdenom_ne : Real.sqrt Real.pi * t ≠ 0 := by positivity
    have h1 : HasDerivAt (fun u ↦ Real.exp (-u ^ 2)) (-(2 * t) * Real.exp (-t ^ 2)) t := by
      have ha : HasDerivAt (fun u : ℝ ↦ -u ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).fun_neg
      simpa [mul_comm] using ha.exp
    have h2 : HasDerivAt (fun u ↦ Real.sqrt Real.pi * u) (Real.sqrt Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt Real.pi)
    have hq := h1.div h2 hdenom_ne
    have herfc := TauCeti.Real.hasDerivAt_erfc t
    have hsub := hq.sub herfc
    convert hsub using 1
    field_simp
    ring
  have hanti : AntitoneOn g (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hderiv t ht).deriv]
      have : 0 ≤ Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t ^ 2) := by positivity
      linarith
  have htend_first : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun t : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * t⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (Real.sqrt Real.pi)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      positivity
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hexp : Real.exp (-t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t)
          ≤ 1 / (Real.sqrt Real.pi * t) := by
            exact div_le_div_of_nonneg_right hexp (by positivity)
        _ = (Real.sqrt Real.pi)⁻¹ * t⁻¹ := by field_simp
  have htend_g : Filter.Tendsto g Filter.atTop (nhds 0) := by
    simpa using htend_first.sub TauCeti.Real.tendsto_erfc_atTop
  have hg_nonneg : 0 ≤ g x := by
    have hev : ∀ᶠ t in Filter.atTop, g t ≤ g x := by
      filter_upwards [Filter.eventually_ge_atTop x] with t ht
      exact hanti hx (lt_of_lt_of_le hx ht) ht
    exact le_of_tendsto htend_g hev
  linarith [show g x = Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) - TauCeti.Real.erfc x from rfl]

/-- Two-sided tail probability of a centered real Gaussian equals `erfc(t / √(2 v))`. -/
theorem gaussianReal_abs_ge_eq_erfc {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) :
    (ProbabilityTheory.gaussianReal 0 v).real {x : ℝ | t ≤ |x|} =
      TauCeti.Real.erfc (t / Real.sqrt (2 * (v : ℝ))) := by
  set μ := ProbabilityTheory.gaussianReal 0 v
  have hset : {x : ℝ | t ≤ |x|} = Set.Iic (-t) ∪ Set.Ici t := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    constructor <;> rintro (h | h)
    · right; exact h
    · left; linarith
    · right; linarith
    · left; exact h
  have hdisj : Disjoint (Set.Iic (-t)) (Set.Ici t) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iic] at hx1
    simp only [Set.mem_Ici] at hx2
    linarith
  have hmeas_l : MeasurableSet (Set.Iic (-t)) := measurableSet_Iic
  have hmeas_r : MeasurableSet (Set.Ici t) := measurableSet_Ici
  rw [hset, MeasureTheory.measureReal_union hdisj hmeas_r]
  have hsym : μ.real (Set.Iic (-t)) = μ.real (Set.Ici t) := by
    have hmap : μ.map (fun x : ℝ ↦ -x) = μ := by
      simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ici t = Set.Iic (-t) := by
      ext x; simp
    have h1 : μ (Set.Ici t) = μ (Set.Iic (-t)) := by
      conv_lhs => rw [← hmap]
      rw [MeasureTheory.Measure.map_apply measurable_neg hmeas_r, hpre]
    simp only [MeasureTheory.Measure.real, h1]
  have hIci_eq_Ioi : μ.real (Set.Ici t) = μ.real (Set.Ioi t) := by
    have hnull := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) hv
    have hunion : Set.Ici t = {t} ∪ Set.Ioi t := by
      ext x; simp [le_iff_eq_or_lt]
    rw [hunion, MeasureTheory.measureReal_union (by simp) measurableSet_Ioi]
    simp [MeasureTheory.Measure.real]
  rw [hsym, hIci_eq_Ioi, TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv t]
  simp only [sub_zero]
  ring

/-- Repaired Gaussian decryption-error upper bound for PKR-ER (repaired Eq. (31), Section IV.A.2.a):
if `X ~ N(0, (d/2) α²)` (std dev `√(d/2) · α`), then for all `q, d, α > 0` and `N : ℕ`,
`P(|X| ≥ q / 2^(N+2)) ≤ (2^(N+2) α / q) √(d / π) exp(-q² / (2^(2N+4) d α²))`. -/
theorem pkr_decryption_error_bound {q d α : ℝ} (hq : 0 < q) (hd : 0 < d) (hα : 0 < α) (N : ℕ) :
    let v : ℝ≥0 := ⟨(d / 2) * α ^ 2, by positivity⟩
    (ProbabilityTheory.gaussianReal 0 v).real {x : ℝ | q / (2 : ℝ) ^ (N + 2) ≤ |x|} ≤
      ((2 : ℝ) ^ (N + 2) * α / q) * Real.sqrt (d / Real.pi) *
        Real.exp (-(q ^ 2 / ((2 : ℝ) ^ (2 * N + 4) * d * α ^ 2))) := by
  intro v
  have hv_val : (v : ℝ) = (d / 2) * α ^ 2 := rfl
  have hv_ne : v ≠ 0 := by
    intro h
    have hv0 : (v : ℝ) = 0 := by simpa using congrArg NNReal.toReal h
    have hpos : (0 : ℝ) < (d / 2) * α ^ 2 := by positivity
    linarith
  have ht_pos : 0 < q / (2 : ℝ) ^ (N + 2) := by positivity
  rw [gaussianReal_abs_ge_eq_erfc hv_ne ht_pos]
  have h2v : 2 * (v : ℝ) = d * α ^ 2 := by rw [hv_val]; ring
  have hsqrt2v : Real.sqrt (2 * (v : ℝ)) = Real.sqrt d * α := by
    rw [h2v, Real.sqrt_mul hd.le, Real.sqrt_sq hα.le]
  set z : ℝ := q / (2 : ℝ) ^ (N + 2) / Real.sqrt (2 * (v : ℝ))
  have hz_pos : 0 < z := by positivity
  have hmills := erfc_mills_upper_bound hz_pos
  have hpref : (Real.sqrt Real.pi * z)⁻¹ =
      ((2 : ℝ) ^ (N + 2) * α / q) * Real.sqrt (d / Real.pi) := by
    simp only [z, hsqrt2v]
    rw [Real.sqrt_div hd.le]
    field_simp
  have hexp : -z ^ 2 = -(q ^ 2 / ((2 : ℝ) ^ (2 * N + 4) * d * α ^ 2)) := by
    simp only [z, hsqrt2v]
    have hpow : ((2 : ℝ) ^ (N + 2)) ^ 2 = (2 : ℝ) ^ (2 * N + 4) := by
      rw [← pow_mul]; congr 1; omega
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hd.le, hpow]
    field_simp
  calc TauCeti.Real.erfc z
      ≤ Real.exp (-z ^ 2) / (Real.sqrt Real.pi * z) := hmills
    _ = (Real.sqrt Real.pi * z)⁻¹ * Real.exp (-z ^ 2) := by ring
    _ = ((2 : ℝ) ^ (N + 2) * α / q) * Real.sqrt (d / Real.pi) *
          Real.exp (-(q ^ 2 / ((2 : ℝ) ^ (2 * N + 4) * d * α ^ 2))) := by
        rw [hpref, hexp]

/-- Monotonicity of the repaired PKR-ER Gaussian error bound in `N` and `α` (Section IV.A.2.a):
smaller `N` (at fixed `α`) or smaller `α` (at fixed `N`) strictly reduces or preserves the
upper bound. -/
theorem pkr_decryption_error_bound_mono {q d α₁ α₂ : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    ((2 : ℝ) ^ (N₁ + 2) * α₁ / q) * Real.sqrt (d / Real.pi) *
        Real.exp (-(q ^ 2 / ((2 : ℝ) ^ (2 * N₁ + 4) * d * α₁ ^ 2))) ≤
      ((2 : ℝ) ^ (N₂ + 2) * α₂ / q) * Real.sqrt (d / Real.pi) *
        Real.exp (-(q ^ 2 / ((2 : ℝ) ^ (2 * N₂ + 4) * d * α₂ ^ 2))) := by
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ hα
  have hpow1 : (2 : ℝ) ^ (N₁ + 2) ≤ (2 : ℝ) ^ (N₂ + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow2 : (2 : ℝ) ^ (2 * N₁ + 4) ≤ (2 : ℝ) ^ (2 * N₂ + 4) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpref : ((2 : ℝ) ^ (N₁ + 2) * α₁ / q) * Real.sqrt (d / Real.pi) ≤
      ((2 : ℝ) ^ (N₂ + 2) * α₂ / q) * Real.sqrt (d / Real.pi) := by
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply div_le_div_of_nonneg_right _ hq.le
    exact mul_le_mul hpow1 hα hα₁.le (by positivity)
  have hdenom : (2 : ℝ) ^ (2 * N₁ + 4) * d * α₁ ^ 2 ≤ (2 : ℝ) ^ (2 * N₂ + 4) * d * α₂ ^ 2 := by
    have hsq : α₁ ^ 2 ≤ α₂ ^ 2 := sq_le_sq' (by linarith) hα
    have h1 : (2 : ℝ) ^ (2 * N₁ + 4) * d ≤ (2 : ℝ) ^ (2 * N₂ + 4) * d :=
      mul_le_mul_of_nonneg_right hpow2 hd.le
    exact mul_le_mul h1 hsq (by positivity) (by positivity)
  have hexp : Real.exp (-(q ^ 2 / ((2 : ℝ) ^ (2 * N₁ + 4) * d * α₁ ^ 2))) ≤
      Real.exp (-(q ^ 2 / ((2 : ℝ) ^ (2 * N₂ + 4) * d * α₂ ^ 2))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact div_le_div_of_nonneg_left (sq_nonneg q) (by positivity) hdenom
  exact mul_le_mul hpref hexp (by positivity) (by positivity)

/-- Counterexample refuting the printed exponent `-(q² / (2^N d α²))` in Eq. (31)
(missing factor `2^(N + 4)` in the denominator): at `N = 1, d = 2, α = 1, q = 8`,
`X ~ N(0, 1)` satisfies `P(|X| ≥ 1) > √(2 / π) exp(-16)`. -/
theorem pkr_eq31_counterexample :
    let q : ℝ := 8
    let d : ℝ := 2
    let α : ℝ := 1
    let N : ℕ := 1
    let v : ℝ≥0 := ⟨(d / 2) * α ^ 2, by positivity⟩
    ((2 : ℝ) ^ (N + 2) * α / q) * Real.sqrt (d / Real.pi) *
        Real.exp (-(q ^ 2 / ((2 : ℝ) ^ N * d * α ^ 2))) <
      (ProbabilityTheory.gaussianReal 0 v).real {x : ℝ | q / (2 : ℝ) ^ (N + 2) ≤ |x|} := by
  intro q d α N v
  have hv1 : v = 1 := by
    ext
    change (2 / 2 : ℝ) * 1 ^ 2 = 1
    norm_num
  have hsub : Set.Ioi (1 : ℝ) ⊆ {x : ℝ | q / (2 : ℝ) ^ (N + 2) ≤ |x|} := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    simp only [Set.mem_ofPred_eq, q, N]
    rw [abs_of_pos (by linarith)]
    norm_num; linarith
  have hlow1 : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi 1) ≤
      (ProbabilityTheory.gaussianReal 0 v).real {x : ℝ | q / (2 : ℝ) ^ (N + 2) ≤ |x|} := by
    rw [hv1]
    exact MeasureTheory.measureReal_mono hsub
  have hlow2 : 1 * ProbabilityTheory.gaussianPDFReal 0 1 (1 + 1) ≤
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi 1) :=
    TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal 1 (by norm_num)
  have hpdf : 1 * ProbabilityTheory.gaussianPDFReal 0 1 (1 + 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := by
    rw [one_mul, ProbabilityTheory.gaussianPDFReal_def]
    norm_num
  have hrhs_simp : ((2 : ℝ) ^ (N + 2) * α / q) * Real.sqrt (d / Real.pi) *
      Real.exp (-(q ^ 2 / ((2 : ℝ) ^ N * d * α ^ 2))) =
      Real.sqrt (2 / Real.pi) * Real.exp (-16) := by
    simp only [q, d, α, N]
    norm_num
  have hstrict : Real.sqrt (2 / Real.pi) * Real.exp (-16) <
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := by
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hprod : Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h4 : (2 / Real.pi) * (2 * Real.pi) = 2 ^ 2 := by field_simp
      rw [h4, Real.sqrt_sq (by norm_num)]
    have hexp14 : (2 : ℝ) < Real.exp 14 := by
      have := Real.add_one_le_exp (14 : ℝ)
      linarith
    have hmul : (Real.sqrt (2 / Real.pi) * Real.exp (-16)) * Real.sqrt (2 * Real.pi) <
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)) * Real.sqrt (2 * Real.pi) := by
      have h1 : (Real.sqrt (2 / Real.pi) * Real.exp (-16)) * Real.sqrt (2 * Real.pi) =
          2 * Real.exp (-16) := by
        calc (Real.sqrt (2 / Real.pi) * Real.exp (-16)) * Real.sqrt (2 * Real.pi)
            = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi)) * Real.exp (-16) := by ring
          _ = 2 * Real.exp (-16) := by rw [hprod]
      have h2 : ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)) * Real.sqrt (2 * Real.pi) =
          Real.exp (-2) := by
        field_simp
      rw [h1, h2]
      have hexp_eq : Real.exp (-2) = Real.exp 14 * Real.exp (-16) := by
        rw [← Real.exp_add]; norm_num
      rw [hexp_eq]
      exact mul_lt_mul_of_pos_right hexp14 (Real.exp_pos (-16))
    exact lt_of_mul_lt_mul_right hmul hsqrt_pos.le
  calc ((2 : ℝ) ^ (N + 2) * α / q) * Real.sqrt (d / Real.pi) *
        Real.exp (-(q ^ 2 / ((2 : ℝ) ^ N * d * α ^ 2)))
      = Real.sqrt (2 / Real.pi) * Real.exp (-16) := hrhs_simp
    _ < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := hstrict
    _ = 1 * ProbabilityTheory.gaussianPDFReal 0 1 (1 + 1) := hpdf.symm
    _ ≤ (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi 1) := hlow2
    _ ≤ (ProbabilityTheory.gaussianReal 0 v).real {x : ℝ | q / (2 : ℝ) ^ (N + 2) ≤ |x|} := hlow1

/-- Intended-domain joint non-vacuity witness for PKR-ER at the paper's prime modulus
`q = 57601` (`n = 240`, `N = 1`, `Q_step = 7200`, `q % 8 = 1`). -/
theorem pkr_paper_params_nonvacuous :
    qStep 57601 1 = 7200 ∧ 57601 % 2 ^ (1 + 2) = 1 ∧
    ∃ (A : Matrix (Fin 2) (Fin 3) (ZMod 57601)) (s : Fin 2 → ZMod 57601)
      (e : Fin 3 → ℤ) (ar : Fin 3 → Bool) (be : Fin 1 → Bool),
      let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod 57601))
      let ct := lweEncrypt pk true ar
      let γ := pkrSign 57601 (lweQuantVar s ct)
      let ct' := pkrEmbed 1 ct γ (bitsToNat be)
      |intNoiseInner e ar| < (qStep 57601 1 : ℕ) ∧
      lweDecrypt s ct' = true ∧
      natToBits 1 (pkrExtract 57601 1 (lweQuantVar s ct')) = be ∧
      pkrExtractPaper 57601 1 (lweQuantVar s ct') = (bitsToNat be : ℤ) := by
  refine ⟨by norm_num [qStep], by norm_num, ?_⟩
  let A : Matrix (Fin 2) (Fin 3) (ZMod 57601) :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0
  let s : Fin 2 → ZMod 57601 := fun i ↦ if i.val = 0 then 17 else 42
  let e : Fin 3 → ℤ := fun j ↦ if j.val = 0 then -5 else 2
  let ar : Fin 3 → Bool := fun j ↦ j.val = 0 || j.val = 1
  let be : Fin 1 → Bool := fun _ ↦ true
  have hnoise : |intNoiseInner e ar| < (qStep 57601 1 : ℕ) := by
    rw [intNoiseInner_eq_sum]
    simp [e, ar, qStep, Fin.sum_univ_three]
  exact ⟨A, s, e, ar, be, hnoise,
    pkr_decrypt_embed_correct (by norm_num) A s e true ar be hnoise,
    (pkr_extract_correct (by norm_num) A s e true ar be hnoise).2,
    pkr_extract_paper_correct_of_mod_le_one (by norm_num) (by norm_num) A s e true ar be hnoise⟩

end Papers.arxiv_2208_14510
