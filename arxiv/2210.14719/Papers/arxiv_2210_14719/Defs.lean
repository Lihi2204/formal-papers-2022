module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "The appearance function for
   paper-folding words", arXiv:2210.14719 (v1, 2022-10-22), https://arxiv.org/abs/2210.14719.
   Original paper copyright (c) 2022 Rob Burns, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Appearance
public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Paper-Folding Sequences, Appearance Functions, and Dyadic Ceiling Bounds

Core definitions and foundational arithmetic properties for the formalization of Rob Burns,
*The appearance function for paper-folding words* (`arXiv:2210.14719v1`, dated `2022-10-22`):

1. **Dyadic ceiling power `pfPhi`** (`\phi(n) = 2 ^ Nat.clog 2 n`): least power of `2` at least
   `n`, characterization `2 ^ (k - 1) < n ≤ 2 ^ k ↔ Nat.clog 2 n = k`, and the Walnut-matching
   interval characterization `n ≤ x < 2 * n`.
2. **Paper-folding sequences `paperfoldingSeq` and `paperfoldingWord`**: the `1`-indexed
   paper-folding word $P_f$ attached to folding instructions $f : \mathbb{N} \to \{-1, 1\}$ via
   $P_f[2^s \cdot r] = \pm f_s$ for odd $r \equiv \pm 1 \pmod 4$, its binary recurrence,
   periodicity off multiples of $2^k$, bridge to `TauCeti.paperfolding`, and prefix `[1, 1, -1, 1,
   1, -1, -1, 1]`.
3. **Start-appearance and appearance functions `pfStartApp` and `pfApp`**: instantiation of
   `InfiniteWord.startAppearance` and `InfiniteWord.appearance` on `paperfoldingWord f`, the
   identity `pfApp f n = pfStartApp f n + n - 1`, and the comparison of factors at $4 \cdot 2^k$
   and $6 \cdot 2^k$.

## Main declarations

* `Papers.«arxiv-2210.14719».pfPhi`, `Papers.«arxiv-2210.14719».isLeast_pfPhi`,
  `Papers.«arxiv-2210.14719».pfPhi_char`.
* `Papers.«arxiv-2210.14719».paperfoldingSeq`, `Papers.«arxiv-2210.14719».paperfoldingWord`,
  `Papers.«arxiv-2210.14719».paperfoldingFactor`.
* `Papers.«arxiv-2210.14719».paperfoldingSeq_two_pow_mul_odd`,
  `Papers.«arxiv-2210.14719».paperfoldingSeq_add_two_pow_succ_of_not_dvd`,
  `Papers.«arxiv-2210.14719».paperfoldingSeq_congr_of_not_dvd`.
* `Papers.«arxiv-2210.14719».paperfoldingWord_one_eq`,
  `Papers.«arxiv-2210.14719».regularPaperfolding_prefix_eight`.
* `Papers.«arxiv-2210.14719».pfStartApp`, `Papers.«arxiv-2210.14719».pfApp`,
  `Papers.«arxiv-2210.14719».pfApp_eq_pfStartApp_add_sub_one`.
* `Papers.«arxiv-2210.14719».paperfoldingFactor_four_mul_eq_six_mul_iff`.

## Source correspondence

* Section 1 (`\label{intro}`):
  `Papers.«arxiv-2210.14719».regularPaperfolding_prefix_eight`.
* Section 2 (`\label{bg}`, `\label{pfn}`):
  `Papers.«arxiv-2210.14719».paperfoldingSeq`,
  `Papers.«arxiv-2210.14719».paperfoldingSeq_two_pow_mul_odd`,
  `Papers.«arxiv-2210.14719».pfPhi`, `Papers.«arxiv-2210.14719».isLeast_pfPhi`,
  `Papers.«arxiv-2210.14719».pfStartApp`, `Papers.«arxiv-2210.14719».pfApp`,
  `Papers.«arxiv-2210.14719».pfApp_eq_pfStartApp_add_sub_one`.
* Section 3 (`pfphi`, `pffaceq`): `Papers.«arxiv-2210.14719».pfPhi_char`,
  `Papers.«arxiv-2210.14719».paperfoldingFactor_four_mul_eq_six_mul_iff`.
-/

public section

namespace Papers.arxiv_2210_14719

/-! ### 1. The Dyadic Ceiling Function `pfPhi` -/

section Phi

/-- The least power of `2` that is at least `n`: `pfPhi n = 2 ^ Nat.clog 2 n`. -/
def pfPhi (n : ℕ) : ℕ := 2 ^ Nat.clog 2 n

/-- Definitional unfolding of `pfPhi`. -/
theorem pfPhi_def (n : ℕ) : pfPhi n = 2 ^ Nat.clog 2 n := by rfl

/-- `pfPhi n` is strictly positive for all `n : ℕ`. -/
theorem pfPhi_pos (n : ℕ) : 0 < pfPhi n := Nat.two_pow_pos _

/-- `n ≤ pfPhi n` for every `n : ℕ`. -/
theorem le_pfPhi (n : ℕ) : n ≤ pfPhi n := Nat.le_pow_clog one_lt_two n

/-- For `1 ≤ n`, `pfPhi n < 2 * n`. -/
theorem pfPhi_lt_two_mul {n : ℕ} (hn : 1 ≤ n) : pfPhi n < 2 * n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [pfPhi]
  · have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two hgt
    have hpred : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).1 (by omega)
    rw [pfPhi_def, show Nat.clog 2 n = Nat.clog 2 n - 1 + 1 by omega, pow_succ']
    omega

/-- If `2 ^ (k - 1) < n ≤ 2 ^ k`, then `Nat.clog 2 n = k`. -/
theorem clog_two_eq_of_pow_lt_le {k n : ℕ} (hlo : 2 ^ (k - 1) < n)
    (hle : n ≤ 2 ^ k) : Nat.clog 2 n = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hlo hle
    omega
  · refine le_antisymm ((Nat.clog_le_iff_le_pow one_lt_two).2 hle) ?_
    have hgt : k - 1 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt one_lt_two).2 hlo
    omega

/-- If `2 ^ (k - 1) < n ≤ 2 ^ k`, then `pfPhi n = 2 ^ k`. -/
theorem pfPhi_eq_of_pow_lt_le {k n : ℕ} (hlo : 2 ^ (k - 1) < n)
    (hle : n ≤ 2 ^ k) : pfPhi n = 2 ^ k := by
  rw [pfPhi_def, clog_two_eq_of_pow_lt_le hlo hle]

/-- Characterization of `Nat.clog 2 n = k` for `2 ≤ n`. -/
theorem pow_pred_clog_lt_and_le {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Nat.clog 2 n ∧ 2 ^ (Nat.clog 2 n - 1) < n ∧ n ≤ 2 ^ Nat.clog 2 n :=
  ⟨Nat.clog_pos one_lt_two hn,
    (Nat.lt_clog_iff_pow_lt one_lt_two).1 (Nat.sub_lt (Nat.clog_pos one_lt_two hn) Nat.one_pos),
    Nat.le_pow_clog one_lt_two n⟩

/-- For `7 ≤ n`, `3 ≤ Nat.clog 2 n`. -/
theorem three_le_clog_two_of_seven_le {n : ℕ} (hn : 7 ≤ n) : 3 ≤ Nat.clog 2 n := by
  have hlt : 2 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
  exact hlt

/-- For every `n : ℕ`, `pfPhi n` is the least power of `2` that is at least `n`. -/
theorem isLeast_pfPhi (n : ℕ) :
    IsLeast {r : ℕ | n ≤ r ∧ ∃ k : ℕ, r = 2 ^ k} (pfPhi n) := by
  refine ⟨⟨le_pfPhi n, Nat.clog 2 n, rfl⟩, ?_⟩
  rintro r ⟨hnr, k, rfl⟩
  exact pow_le_pow_right₀ one_le_two ((Nat.clog_le_iff_le_pow one_lt_two).2 hnr)

/-- For `1 ≤ n`, a power of `2` satisfies `n ≤ x < 2 * n` iff `x = pfPhi n`. -/
theorem pfPhi_char {n x : ℕ} (hn : 1 ≤ n) :
    (n ≤ x ∧ x < 2 * n ∧ ∃ k : ℕ, x = 2 ^ k) ↔ x = pfPhi n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hnx, hx2n, k, rfl⟩
    have hle : Nat.clog 2 n ≤ k := (Nat.clog_le_iff_le_pow one_lt_two).2 hnx
    have hlt : k < Nat.clog 2 n + 1 := by
      by_contra! hge
      have hpow : pfPhi n * 2 ≤ 2 ^ k := by
        rw [pfPhi_def, ← pow_succ]
        exact pow_le_pow_right₀ one_le_two hge
      have hnp := le_pfPhi n
      omega
    rw [pfPhi_def, show k = Nat.clog 2 n by omega]
  · rintro rfl
    exact ⟨le_pfPhi n, pfPhi_lt_two_mul hn, Nat.clog 2 n, rfl⟩

end Phi

/-! ### 2. General Paper-Folding Sequences `paperfoldingSeq` and `paperfoldingWord` -/

section Sequence

/-- The `1`-indexed paper-folding sequence $P_f$ associated with folding instructions
$f : \mathbb{N} \to \mathbb{Z}$ (returning `0` at unused index `0`): for $k = 2^s r \ge 1$ with
$r$ odd, $P_f[k] = f_s$ if $r \equiv 1 \pmod 4$ and $P_f[k] = -f_s$ if $r \equiv 3 \pmod 4$. -/
noncomputable def paperfoldingSeq (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k = 0 then 0
  else if ordCompl[2] k % 4 = 1 then f (k.factorization 2)
  else -f (k.factorization 2)

/-- Definitional unfolding of `paperfoldingSeq`. -/
theorem paperfoldingSeq_def (f : ℕ → ℤ) (k : ℕ) :
    paperfoldingSeq f k =
      if k = 0 then 0
      else if ordCompl[2] k % 4 = 1 then f (k.factorization 2)
      else -f (k.factorization 2) := by rfl

/-- At dummy index `0`, `paperfoldingSeq f 0 = 0`. -/
@[simp, grind =]
theorem paperfoldingSeq_zero (f : ℕ → ℤ) : paperfoldingSeq f 0 = 0 := by
  simp [paperfoldingSeq]

/-- Closed-form evaluation of `paperfoldingSeq` at `2 ^ s * r` when `r` is odd. -/
theorem paperfoldingSeq_two_pow_mul_odd (f : ℕ → ℤ) (s : ℕ) {r : ℕ} (hr : Odd r) :
    paperfoldingSeq f (2 ^ s * r) = if r % 4 = 1 then f s else -f s := by
  have hr0 : r ≠ 0 := hr.pos.ne'
  have h2notdvd : ¬ 2 ∣ r := by
    obtain ⟨m, rfl⟩ := hr
    omega
  have hne : 2 ^ s * r ≠ 0 := mul_ne_zero (Nat.two_pow_pos s).ne' hr0
  have hfac : (2 ^ s * r).factorization 2 = s := by
    rw [Nat.factorization_mul (Nat.two_pow_pos s).ne' hr0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2notdvd, add_zero]
  have hord : ordCompl[2] (2 ^ s * r) = r := by
    rw [Nat.ordCompl_self_pow_mul r s Nat.prime_two,
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd r Nat.prime_two).2 (Or.inr h2notdvd)]
  rw [paperfoldingSeq_def, ite_eq_right (fun h ↦ absurd h hne), hord, hfac]

/-- Evaluation at `2 ^ s * r` with `r` odd and `r % 4 = 1`. -/
theorem paperfoldingSeq_two_pow_mul_mod_one (f : ℕ → ℤ) (s : ℕ) {r : ℕ} (hr : Odd r)
    (hm : r % 4 = 1) : paperfoldingSeq f (2 ^ s * r) = f s := by
  simp [paperfoldingSeq_two_pow_mul_odd f s hr, hm]

/-- Evaluation at `2 ^ s * r` with `r` odd and `r % 4 = 3`. -/
theorem paperfoldingSeq_two_pow_mul_mod_three (f : ℕ → ℤ) (s : ℕ) {r : ℕ} (hr : Odd r)
    (hm : r % 4 = 3) : paperfoldingSeq f (2 ^ s * r) = -f s := by
  simp [paperfoldingSeq_two_pow_mul_odd f s hr, hm]

/-- Decomposition of any positive `m : ℕ` into `2 ^ s * r` with `Odd r`. -/
theorem eq_two_pow_mul_ordCompl {m : ℕ} (hm : 1 ≤ m) :
    m = 2 ^ (m.factorization 2) * ordCompl[2] m ∧ Odd (ordCompl[2] m) := by
  have hm0 : m ≠ 0 := by omega
  refine ⟨(Nat.ordProj_mul_ordCompl_eq_self m 2).symm, ?_⟩
  have hnotdvd : ¬ 2 ∣ ordCompl[2] m := Nat.not_dvd_ordCompl Nat.prime_two hm0
  exact Nat.odd_iff.2 (by omega)

/-- Binary even-index shift law: for `1 ≤ m`, `P_f[2 * m] = P_{f ∘ (· + 1)}[m]`. -/
theorem paperfoldingSeq_two_mul (f : ℕ → ℤ) {m : ℕ} (hm : 1 ≤ m) :
    paperfoldingSeq f (2 * m) = paperfoldingSeq (fun s ↦ f (s + 1)) m := by
  obtain ⟨hm_eq, hodd⟩ := eq_two_pow_mul_ordCompl hm
  have h2m : 2 * m = 2 ^ (m.factorization 2 + 1) * ordCompl[2] m := by
    conv_lhs => rw [hm_eq]
    rw [pow_succ']
    ring
  rw [h2m, paperfoldingSeq_two_pow_mul_odd f _ hodd]
  conv_rhs => rw [hm_eq, paperfoldingSeq_two_pow_mul_odd _ _ hodd]

/-- Binary odd-index evaluation: `P_f[2 * m + 1]` equals `f 0` if `m` is even and `-f 0` if `m`
is odd. -/
theorem paperfoldingSeq_two_mul_add_one (f : ℕ → ℤ) (m : ℕ) :
    paperfoldingSeq f (2 * m + 1) = if m % 2 = 0 then f 0 else -f 0 := by
  have hodd : Odd (2 * m + 1) := odd_two_mul_add_one m
  have h := paperfoldingSeq_two_pow_mul_odd f 0 hodd
  simp only [pow_zero, one_mul] at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have h4 : (2 * m + 1) % 4 = 1 := by omega
    simp [hm, h4]
  · have h4 : (2 * m + 1) % 4 = 3 := by omega
    simp [hm, h4]

/-- Every entry `paperfoldingSeq f k` for `1 ≤ k` lies in `{-1, 1}` whenever `f` does. -/
theorem paperfoldingSeq_mem {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {k : ℕ} (hk : 1 ≤ k) :
    paperfoldingSeq f k = 1 ∨ paperfoldingSeq f k = -1 := by
  obtain ⟨hk_eq, hodd⟩ := eq_two_pow_mul_ordCompl hk
  rw [hk_eq, paperfoldingSeq_two_pow_mul_odd f _ hodd]
  rcases hf (k.factorization 2) with h1 | h1 <;> split_ifs <;> simp [h1]

/-- **Dyadic quasi-periodicity**: if `1 ≤ m` and `¬ 2 ^ k ∣ m`, then adding `2 ^ (k + 1)` preserves
`paperfoldingSeq f`. -/
theorem paperfoldingSeq_add_two_pow_succ_of_not_dvd (f : ℕ → ℤ) {m k : ℕ} (hm : 1 ≤ m)
    (hdvd : ¬ 2 ^ k ∣ m) : paperfoldingSeq f (m + 2 ^ (k + 1)) = paperfoldingSeq f m := by
  obtain ⟨hm_eq, hodd⟩ := eq_two_pow_mul_ordCompl hm
  set s := m.factorization 2
  set r := ordCompl[2] m
  have hsk : s < k := by
    by_contra! hge
    exact hdvd (hm_eq ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hge) r)
  have hpow : 2 ^ (k + 1) = 2 ^ s * 2 ^ (k + 1 - s) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hfour : 4 ∣ 2 ^ (k + 1 - s) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide]
    exact Nat.pow_dvd_pow 2 (by omega)
  have heq : m + 2 ^ (k + 1) = 2 ^ s * (r + 2 ^ (k + 1 - s)) := by
    conv_lhs => rw [hm_eq, hpow]
    ring
  have hodd' : Odd (r + 2 ^ (k + 1 - s)) := by
    obtain ⟨t, ht⟩ := hodd
    obtain ⟨u, hu⟩ := hfour
    exact ⟨t + 2 * u, by omega⟩
  have hmod : (r + 2 ^ (k + 1 - s)) % 4 = r % 4 := by
    obtain ⟨u, hu⟩ := hfour
    omega
  rw [heq, paperfoldingSeq_two_pow_mul_odd f s hodd', hmod]
  conv_rhs => rw [hm_eq, paperfoldingSeq_two_pow_mul_odd f s hodd]

/-- General congruence invariance off multiples of `2 ^ k`: if `1 ≤ m₁`, `1 ≤ m₂`, `¬ 2 ^ k ∣ m₁`,
and `m₁ ≡ m₂ [MOD 2 ^ (k + 1)]`, then `paperfoldingSeq f m₁ = paperfoldingSeq f m₂`. -/
theorem paperfoldingSeq_congr_of_not_dvd (f : ℕ → ℤ) {m₁ m₂ k : ℕ} (hm₁ : 1 ≤ m₁)
    (hm₂ : 1 ≤ m₂) (hdvd : ¬ 2 ^ k ∣ m₁) (hmod : m₁ % 2 ^ (k + 1) = m₂ % 2 ^ (k + 1)) :
    paperfoldingSeq f m₁ = paperfoldingSeq f m₂ := by
  have hstep : ∀ a d : ℕ, 1 ≤ a → ¬ 2 ^ k ∣ a →
      paperfoldingSeq f (a + d * 2 ^ (k + 1)) = paperfoldingSeq f a := by
    intro a d ha hna
    induction d with
    | zero => simp
    | succ d ih =>
      have hna' : ¬ 2 ^ k ∣ (a + d * 2 ^ (k + 1)) := fun h ↦ by
        have hdvd_term : 2 ^ k ∣ d * 2 ^ (k + 1) :=
          dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) d
        exact hna ((Nat.dvd_add_left hdvd_term).1 h)
      rw [Nat.add_one_mul, ← add_assoc,
        paperfoldingSeq_add_two_pow_succ_of_not_dvd f (by omega) hna', ih]
  have hdiv_sub : ∀ {a b M : ℕ}, a ≤ b → a % M = b % M → ∃ d : ℕ, b = a + d * M := by
    intro a b M hab hmod
    have ha := Nat.div_add_mod a M
    have hb := Nat.div_add_mod b M
    have hq : a / M ≤ b / M := Nat.div_le_div_right hab
    refine ⟨b / M - a / M, ?_⟩
    zify [hq]
    have ha' : (M : ℤ) * (a / M : ℕ) + (a % M : ℕ) = a := by exact_mod_cast ha
    have hb' : (M : ℤ) * (b / M : ℕ) + (b % M : ℕ) = b := by exact_mod_cast hb
    have hmod' : (a % M : ℤ) = (b % M : ℤ) := by exact_mod_cast hmod
    linarith
  rcases le_total m₁ m₂ with hle | hle
  · obtain ⟨d, hd⟩ := hdiv_sub hle hmod
    rw [hd, hstep m₁ d hm₁ hdvd]
  · have hna₂ : ¬ 2 ^ k ∣ m₂ := fun h ↦ by
      have hk_dvd : 2 ^ k ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
      have h1 : m₁ % 2 ^ k = m₂ % 2 ^ k := by
        rw [← Nat.mod_mod_of_dvd m₁ hk_dvd, ← Nat.mod_mod_of_dvd m₂ hk_dvd, hmod]
      exact hdvd (Nat.dvd_of_mod_eq_zero (h1.trans (Nat.mod_eq_zero_of_dvd h)))
    obtain ⟨d, hd⟩ := hdiv_sub hle hmod.symm
    rw [hd, hstep m₂ d hm₂ hna₂]

/-- The `0`-indexed infinite word `ℕ → ℤ` corresponding to the `1`-indexed paper-folding sequence
`paperfoldingSeq f`. -/
noncomputable def paperfoldingWord (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  paperfoldingSeq f (i + 1)

/-- Definitional unfolding of `paperfoldingWord`. -/
theorem paperfoldingWord_def (f : ℕ → ℤ) (i : ℕ) :
    paperfoldingWord f i = paperfoldingSeq f (i + 1) := by rfl

/-- Evaluation formula for `paperfoldingWord`. -/
@[simp, grind =]
theorem paperfoldingWord_apply (f : ℕ → ℤ) (i : ℕ) :
    paperfoldingWord f i = paperfoldingSeq f (i + 1) := by rfl

/-- Every term of `paperfoldingWord f` lies in `{1, -1}` whenever `f` does. -/
theorem paperfoldingWord_mem {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) (i : ℕ) :
    paperfoldingWord f i = 1 ∨ paperfoldingWord f i = -1 :=
  paperfoldingSeq_mem hf (Nat.succ_pos i)

/-- Every valid paper-folding word `paperfoldingWord f` has finite range `⊆ {1, -1}`. -/
theorem finite_range_paperfoldingWord {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    (Set.range (paperfoldingWord f)).Finite := by
  have hsub : Set.range (paperfoldingWord f) ⊆ ({1, -1} : Set ℤ) := by
    rintro _ ⟨i, rfl⟩
    exact paperfoldingWord_mem hf i
  exact ((Set.finite_singleton (-1 : ℤ)).insert (1 : ℤ)).subset hsub

/-- Exact bridge between `paperfoldingWord (fun _ ↦ 1)` and `TauCeti.paperfolding`. -/
theorem paperfoldingWord_one_eq (i : ℕ) :
    paperfoldingWord (fun _ ↦ 1) i = if TauCeti.paperfolding i then -1 else 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · rw [paperfoldingWord_apply, paperfoldingSeq_two_mul_add_one, TauCeti.paperfolding_two_mul]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
    · rw [paperfoldingWord_apply, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
        paperfoldingSeq_two_mul _ (Nat.succ_pos m), TauCeti.paperfolding_two_mul_add_one]
      exact ih m (by omega)

/-- The regular paper-folding sequence begins `1, 1, -1, 1, 1, -1, -1, 1`. -/
theorem regularPaperfolding_prefix_eight :
    List.ofFn (fun j : Fin 8 ↦ paperfoldingWord (fun _ ↦ 1) j) =
      [1, 1, -1, 1, 1, -1, -1, 1] := by
  have h0 : TauCeti.paperfolding 0 = false := by simp
  have h1 : TauCeti.paperfolding 1 = false := by simp
  have h2 : TauCeti.paperfolding 2 = true := by simpa using TauCeti.paperfolding_two_mul 1
  have h3 : TauCeti.paperfolding 3 = false := by
    simpa using TauCeti.paperfolding_two_mul_add_one 1
  have h4 : TauCeti.paperfolding 4 = false := by
    simpa using TauCeti.paperfolding_four_mul 1
  have h5 : TauCeti.paperfolding 5 = true := by
    simpa [h2] using TauCeti.paperfolding_two_mul_add_one 2
  have h6 : TauCeti.paperfolding 6 = true := by
    simpa using TauCeti.paperfolding_four_mul_add_two 1
  have h7 : TauCeti.paperfolding 7 = false := by
    simpa [h3] using TauCeti.paperfolding_two_mul_add_one 3
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [List.length_ofFn] at hj
  simp only [List.getElem_ofFn, paperfoldingWord_one_eq]
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
  · simp [h0]
  · simp [h1]
  · simp [h2]
  · simp [h3]
  · simp [h4]
  · simp [h5]
  · simp [h6]
  · simp [h7]
  · omega

end Sequence

/-! ### 3. Factors, Start-Appearance `pfStartApp`, and Appearance `pfApp` -/

section AppearanceFunctions

/-- The `1`-indexed length-`n` contiguous factor $P_f[i : i + n - 1]$ of `paperfoldingSeq f`. -/
noncomputable def paperfoldingFactor (f : ℕ → ℤ) (i n : ℕ) : List ℤ :=
  List.ofFn fun j : Fin n ↦ paperfoldingSeq f (i + j)

/-- Definitional unfolding of `paperfoldingFactor`. -/
theorem paperfoldingFactor_def (f : ℕ → ℤ) (i n : ℕ) :
    paperfoldingFactor f i n = List.ofFn fun j : Fin n ↦ paperfoldingSeq f (i + j) := by rfl

/-- Length of `paperfoldingFactor f i n` is `n`. -/
@[simp, grind =]
theorem length_paperfoldingFactor (f : ℕ → ℤ) (i n : ℕ) :
    (paperfoldingFactor f i n).length = n := by
  simp [paperfoldingFactor]

/-- Element evaluation of `paperfoldingFactor f i n`. -/
@[simp, grind =]
theorem getElem_paperfoldingFactor (f : ℕ → ℤ) (i n j : ℕ)
    (hj : j < (paperfoldingFactor f i n).length) :
    (paperfoldingFactor f i n)[j] = paperfoldingSeq f (i + j) := by
  simp [paperfoldingFactor]

/-- For `1 ≤ i`, `paperfoldingFactor f i n` equals `InfiniteWord.infSlice (paperfoldingWord f)
(i - 1) n`. -/
theorem paperfoldingFactor_eq_infSlice (f : ℕ → ℤ) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    paperfoldingFactor f i n = InfiniteWord.infSlice (paperfoldingWord f) (i - 1) n := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [getElem_paperfoldingFactor, InfiniteWord.getElem_infSlice, paperfoldingWord_apply]
  congr 1
  omega

/-- Prefix truncation of `paperfoldingFactor`. -/
theorem paperfoldingFactor_take (f : ℕ → ℤ) (i n m : ℕ) :
    (paperfoldingFactor f i n).take m = paperfoldingFactor f i (min m n) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [List.getElem_take, getElem_paperfoldingFactor]

/-- The start-appearance function $S_f(n)$ of the paper-folding sequence $P_f$. -/
noncomputable def pfStartApp (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  InfiniteWord.startAppearance (paperfoldingWord f) n

/-- Definitional unfolding of `pfStartApp`. -/
theorem pfStartApp_def (f : ℕ → ℤ) (n : ℕ) :
    pfStartApp f n = InfiniteWord.startAppearance (paperfoldingWord f) n := by rfl

/-- The appearance function $A_f(n)$ of the paper-folding sequence $P_f$. -/
noncomputable def pfApp (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  InfiniteWord.appearance (paperfoldingWord f) n

/-- Definitional unfolding of `pfApp`. -/
theorem pfApp_def (f : ℕ → ℤ) (n : ℕ) :
    pfApp f n = InfiniteWord.appearance (paperfoldingWord f) n := by rfl

/-- Connection identity $A_f(n) = S_f(n) + n - 1$ for any folding sequence $f$. -/
theorem pfApp_eq_pfStartApp_add_sub_one {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) (n : ℕ) :
    pfApp f n = pfStartApp f n + n - 1 :=
  InfiniteWord.appearance_eq_startAppearance_add_sub_one (finite_range_paperfoldingWord hf) n

/-- `1 ≤ pfStartApp f n` for any valid folding sequence `f`. -/
theorem pfStartApp_pos {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) (n : ℕ) :
    1 ≤ pfStartApp f n :=
  InfiniteWord.startAppearance_pos (finite_range_paperfoldingWord hf) n

/-- Every factor `paperfoldingFactor f i n` (`1 ≤ i`) starts at some `1 ≤ j ≤ pfStartApp f n`. -/
theorem pfStartApp_spec {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n i : ℕ} (hi : 1 ≤ i) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ pfStartApp f n ∧
      paperfoldingFactor f j n = paperfoldingFactor f i n := by
  have hmem : paperfoldingFactor f i n ∈
      InfiniteWord.oneSidedLanguageOfLength (paperfoldingWord f) n := by
    rw [paperfoldingFactor_eq_infSlice f hi n]
    exact ⟨i - 1, rfl⟩
  obtain ⟨j₀, hj₀, hslice⟩ := InfiniteWord.startAppearance_spec
    (finite_range_paperfoldingWord hf) n _ hmem
  refine ⟨j₀ + 1, Nat.succ_pos j₀, hj₀, ?_⟩
  rw [paperfoldingFactor_eq_infSlice f (Nat.succ_pos j₀) n, Nat.succ_sub_one]
  exact hslice

/-- Upper bound `pfStartApp f n ≤ k` from a witness covering every `1 ≤ i`. -/
theorem pfStartApp_le (f : ℕ → ℤ) {n k : ℕ}
    (hk : ∀ i : ℕ, 1 ≤ i → ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧
      paperfoldingFactor f j n = paperfoldingFactor f i n) :
    pfStartApp f n ≤ k := by
  refine InfiniteWord.startAppearance_le fun u ⟨i₀, hu⟩ ↦ ?_
  obtain ⟨j, hj1, hjk, heq⟩ := hk (i₀ + 1) (Nat.succ_pos i₀)
  refine ⟨j - 1, by omega, ?_⟩
  rw [← paperfoldingFactor_eq_infSlice f hj1 n, heq,
    paperfoldingFactor_eq_infSlice f (Nat.succ_pos i₀) n, Nat.succ_sub_one, hu]

/-- Strict lower bound `k < pfStartApp f n` when some factor `1 ≤ i` has no copy at `1 ≤ j ≤ k`.
-/
theorem lt_pfStartApp {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n k : ℕ} {i : ℕ}
    (hi : 1 ≤ i) (hmiss : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      paperfoldingFactor f j n ≠ paperfoldingFactor f i n) :
    k < pfStartApp f n := by
  by_contra! hle
  obtain ⟨j, hj1, hjS, heq⟩ := pfStartApp_spec hf hi (n := n)
  exact hmiss j hj1 (hjS.trans hle) heq

/-- Characterization of `pfStartApp f n = k` for `1`-based factors. -/
theorem pfStartApp_eq_iff {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n k : ℕ} :
    pfStartApp f n = k ↔
      (∀ i : ℕ, 1 ≤ i → ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧
        paperfoldingFactor f j n = paperfoldingFactor f i n) ∧
      (k = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
        paperfoldingFactor f j n ≠ paperfoldingFactor f i n) := by
  refine ⟨fun h ↦ ?_, fun ⟨hle, hge⟩ ↦ ?_⟩
  · subst h
    refine ⟨fun i hi ↦ pfStartApp_spec hf hi, ?_⟩
    rcases Nat.eq_zero_or_pos (pfStartApp f n) with h0 | hpos
    · exact Or.inl h0
    · right
      by_contra! hall
      have hle : pfStartApp f n ≤ pfStartApp f n - 1 := pfStartApp_le f hall
      omega
  · refine le_antisymm (pfStartApp_le f hle) ?_
    rcases hge with rfl | ⟨i, hi, hmiss⟩
    · exact Nat.zero_le _
    · have hlt := lt_pfStartApp hf hi hmiss
      omega

/-- Monotonicity of `pfStartApp f`. -/
theorem pfStartApp_mono {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) : Monotone (pfStartApp f) :=
  InfiniteWord.startAppearance_mono (finite_range_paperfoldingWord hf)

/-- Strict monotonicity of `pfApp f` for `1 ≤ m < n`. -/
theorem pfApp_strictMono {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) : pfApp f m < pfApp f n :=
  InfiniteWord.appearance_strictMono_of_pos hm hmn
    (InfiniteWord.startAppearanceENat_ne_top_of_finite_range (finite_range_paperfoldingWord hf) n)

end AppearanceFunctions

/-! ### 4. Comparison of Factors at `4 * 2 ^ k` and `6 * 2 ^ k` -/

section FourVsSix

/-- `P_f[4 * 2 ^ k] = f (k + 2)`. -/
@[simp, grind =]
theorem paperfoldingSeq_four_mul_pow (f : ℕ → ℤ) (k : ℕ) :
    paperfoldingSeq f (4 * 2 ^ k) = f (k + 2) := by
  have hpow : 4 * 2 ^ k = 2 ^ (k + 2) * 1 := by
    rw [show k + 2 = 2 + k by omega, pow_add]
    norm_num
  rw [hpow, paperfoldingSeq_two_pow_mul_mod_one f (k + 2) odd_one (by decide)]

/-- `P_f[6 * 2 ^ k] = -f (k + 1)`. -/
@[simp, grind =]
theorem paperfoldingSeq_six_mul_pow (f : ℕ → ℤ) (k : ℕ) :
    paperfoldingSeq f (6 * 2 ^ k) = -f (k + 1) := by
  have hpow : 6 * 2 ^ k = 2 ^ (k + 1) * 3 := by
    rw [pow_succ']
    ring
  rw [hpow, paperfoldingSeq_two_pow_mul_mod_three f (k + 1) (by decide) (by decide)]

/-- For all `1 ≤ j < 2 ^ k`, `P_f[4 * 2 ^ k + j] = P_f[6 * 2 ^ k + j]`. -/
theorem paperfoldingSeq_four_mul_pow_add_eq_six_mul_pow_add (f : ℕ → ℤ) {k j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j < 2 ^ k) :
    paperfoldingSeq f (4 * 2 ^ k + j) = paperfoldingSeq f (6 * 2 ^ k + j) := by
  refine paperfoldingSeq_congr_of_not_dvd f (k := k) (by omega) (by omega) ?_ ?_
  · intro hdvd
    have hj_dvd : 2 ^ k ∣ j := (Nat.dvd_add_right (dvd_mul_left (2 ^ k) 4)).1 hdvd
    exact absurd (Nat.le_of_dvd hj1 hj_dvd) (by omega)
  · rw [show 4 * 2 ^ k = 2 * 2 ^ (k + 1) by rw [pow_succ']; ring,
      show 6 * 2 ^ k = 3 * 2 ^ (k + 1) by rw [pow_succ']; ring,
      Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right]

/-- For `1 ≤ n ≤ 2 ^ k`, `paperfoldingFactor f (4 * 2 ^ k) n = paperfoldingFactor f (6 * 2 ^ k) n`
holds if and only if `f (k + 1) ≠ f (k + 2)`. -/
theorem paperfoldingFactor_four_mul_eq_six_mul_iff {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1)
    {k n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ 2 ^ k) :
    paperfoldingFactor f (4 * 2 ^ k) n = paperfoldingFactor f (6 * 2 ^ k) n ↔
      f (k + 1) ≠ f (k + 2) := by
  refine ⟨fun heq ↦ ?_, fun hne ↦ ?_⟩
  · have h0 := congrArg (·[0]?) heq
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      getElem_paperfoldingFactor, getElem_paperfoldingFactor] at h0
    simp only [add_zero, paperfoldingSeq_four_mul_pow, paperfoldingSeq_six_mul_pow,
      Option.some.injEq] at h0
    rcases hf (k + 1) with h1 | h1 <;> rcases hf (k + 2) with h2 | h2 <;> omega
  · refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [length_paperfoldingFactor] at hj
    rw [getElem_paperfoldingFactor, getElem_paperfoldingFactor]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp only [add_zero, paperfoldingSeq_four_mul_pow, paperfoldingSeq_six_mul_pow]
      rcases hf (k + 1) with h1 | h1 <;> rcases hf (k + 2) with h2 | h2 <;> omega
    · exact paperfoldingSeq_four_mul_pow_add_eq_six_mul_pow_add f hj1 (hj.trans_le hnk)

end FourVsSix

end Papers.arxiv_2210_14719
