module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On monochromatic
   arithmetic progressions in binary words associated with pattern sequences", arXiv:2204.05287,
   https://arxiv.org/abs/2204.05287, DOI: https://doi.org/10.1016/j.tcs.2024.114815. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05287.RudinShapiroTree

import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Remaining Families of $R$, Theorem 1.4, and $L_{0, 11} = 1 / 2$ (`arxiv-2204.05287`)

Analysis of the remaining infinite families in Table 1 ($R$, including the omitted Case IIe),
Proposition 3.12 (with verified counterexamples and sharp repair), Theorem 1.4, and the upper
limit $L_{0, 11} = 1 / 2$ for Bartosz Sobolewski, *On
monochromatic arithmetic progressions in binary words associated with pattern sequences*
(`arXiv:2204.05287v2`). Propositions 3.8–3.9 and Cases III–VI of Proposition 3.11 are publicly
re-exported from `Papers.arxiv_2204_05287.RudinShapiroTree`.

## Main declarations
- `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_lt_of_mem_remainingCasesR`.
- `Papers.arxiv_2204_05287.monoProgLenFrom_rudinShapiro_zero_four`,
  `Papers.arxiv_2204_05287.not_two_mul_monoProgLenFrom_lt_four`,
  `Papers.arxiv_2204_05287.not_two_mul_monoProgLen_lt_three`,
  `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_lt_of_not_exceptional`.
- `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_rudinShapiro_zero_le`,
  `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_rudinShapiro_zero_eq_add_three_iff`,
  `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_rudinShapiro_zero_eq_add_one_iff`,
  `Papers.arxiv_2204_05287.main1_rudinShapiro_zero`,
  `Papers.arxiv_2204_05287.main1_patternProgLenFrom_zero`,
  `Papers.arxiv_2204_05287.limsupProgRatioFromZero_pair_true`.

## Source correspondence
Corresponds to `Monochromatic_arithmetic_progressions.tex`:
- Proposition 3.11 (unlabeled, all 8 cases of $R$ including Case IIe):
  `two_mul_monoProgLenFrom_lt_of_mem_remainingCasesR`.
- Proposition 3.12 (unlabeled): `monoProgLenFrom_rudinShapiro_zero_four`,
  `not_two_mul_monoProgLenFrom_lt_four`, `not_two_mul_monoProgLen_lt_three`,
  `two_mul_monoProgLenFrom_lt_of_not_exceptional`.
-  and $L_{0, 11} = 1 / 2$: `main1_rudinShapiro_zero`,
  `main1_patternProgLenFrom_zero`, `limsupProgRatioFromZero_pair_true`.

## Formalization Notes
1. In Proposition 3.11 (Case II, lines 513–556), the subcase with leading run length $a = 5 + 2 l$
   and prefix $1^{5 + 2 l} 0 1$ (Case IIe) is omitted in prose; it holds via the triple
   $(d, 5 d, (2^{\ell - 2 - 2 l} + 5) d)$.
2. In Proposition 3.12 (lines 606–617) and Theorem 1.4(iii) (, lines 127–136):
   (a) line 609 prints $A_{\mathbf{r}}(d) < d / 2$ instead of $A_{\mathbf{r}}(0, d) < d / 2$
   (false at $d = 3$, `not_two_mul_monoProgLen_lt_three`); (b) line 614 claims
   $A_{\mathbf{r}}(0, 2^k) = 3 < 2^k / 2$ for $k \ge 2$, which fails at $k = 2$ ($d = 4$,
   `monoProgLenFrom_rudinShapiro_zero_four`, `not_two_mul_monoProgLenFrom_lt_four`, since
   $2 A_{\mathbf{r}}(0, 4) = 6 > 4$). Parts (i), (ii), and the upper bound
   $2 A_{\mathbf{r}}(0, d) \le d + 3$ hold for all $d \ge 3$; part (iii) and Proposition 3.12 hold
   sharply for all $d \ge 3$ with $d \ne 4$.
-/

public section
open scoped ENNReal
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Compact Word-Occurrence and Binary-Value Helpers -/

private abbrev woc (w : List Bool) : ℕ := InfiniteWord.wordOccurrenceCount [true, true] w

private lemma rs_eq_pc (n : ℕ) :
    TauCeti.rudinShapiro n = decide (patternCount [true, true] n % 2 = 1) :=
  (patternWord_pair_true n).symm.trans (patternWord_def [true, true] n)

private lemma woc_as (u : List Bool) (b : Bool) (w : List Bool) :
    woc (u ++ [b] ++ w) = woc (u ++ [b]) + woc ([b] ++ w) :=
  wordOccurrenceCount_pair_true_append_singleton u b w

private lemma woc_cf (w : List Bool) : woc (false :: w) = woc w := by
  cases w with
  | nil => decide
  | cons b r => simpa [show woc [false, b] = 0 by cases b <;> decide] using woc_as [false] b r

private lemma woc_sf (w : List Bool) : woc (w ++ [false]) = woc w := by
  have h := wordOccurrenceCount_reverse [true, true] (w ++ [false])
  have h' := wordOccurrenceCount_reverse [true, true] w
  change woc (w ++ [false]).reverse = woc (w ++ [false]) at h
  change woc w.reverse = woc w at h'
  rw [← h, List.reverse_append, ← h']; simpa using woc_cf w.reverse

private lemma woc_f (u v : List Bool) : woc (u ++ false :: v) = woc u + woc v := by
  rw [show u ++ false :: v = u ++ [false] ++ v by simp, woc_as, woc_sf,
    show [false] ++ v = false :: v from rfl, woc_cf]

private lemma woc_rf (k : ℕ) (w : List Bool) : woc (List.replicate k false ++ w) = woc w := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, woc_cf, ih]

private lemma woc_rt (k : ℕ) : woc (List.replicate k true) = k - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      rw [show List.replicate (m + 2) true = [true] ++ [true] ++ List.replicate m true by
          simp [List.replicate_succ], woc_as, List.singleton_append,
        show woc [true, true] = 1 by decide,
        show [true] ++ List.replicate m true = List.replicate (m + 1) true by
          simp [List.replicate_succ], ih]
      omega

private lemma pc_eq (n : ℕ) : patternCount [true, true] n = woc (binExpansion n) := by
  rw [patternCount_def]; simp

private lemma pc_val (w : List Bool) : patternCount [true, true] (binWordVal w) = woc w := by
  have hpad := paddedBinWord_eq_replicate_append_binExpansion (binWordVal_lt_two_pow w)
  rw [paddedBinWord_binWordVal] at hpad
  conv_rhs => rw [hpad]
  rw [woc_rf, pc_eq]

private lemma woc_st (w : List Bool) (a : Bool) : woc (w ++ [a, true]) = woc (w ++ [a]) + a.toNat :=
  by rw [show w ++ [a, true] = w ++ [a] ++ [true] by simp, woc_as,
    show woc ([a] ++ [true]) = a.toNat by cases a <;> decide]

private lemma woc_art (w : List Bool) (a : Bool) {k : ℕ} (hk : 1 ≤ k) :
    woc (w ++ [a] ++ List.replicate k true) = woc (w ++ [a]) + a.toNat + (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [List.replicate_succ, show w ++ [a] ++ (true :: List.replicate m true) =
      (w ++ [a]) ++ [true] ++ List.replicate m true by simp [List.append_assoc], woc_as,
    show (w ++ [a]) ++ [true] = w ++ [a, true] by simp, woc_st,
    show [true] ++ List.replicate m true = List.replicate (m + 1) true by
      rw [List.replicate_succ]; rfl, woc_rt]

private lemma npow_split (a b c : ℕ) (h : a = b + c) : (2 : ℕ) ^ a = 2 ^ b * 2 ^ c := by
  rw [h, pow_add]

private lemma zpow_split (a b c : ℕ) (h : a = b + c) : (2 : ℤ) ^ a = 2 ^ b * 2 ^ c := by
  rw [h, pow_add]

private lemma le_two_pow_of {a k n : ℕ} (ha : a ≤ 2 ^ k) (hkn : k ≤ n) : a ≤ 2 ^ n :=
  ha.trans (Nat.pow_le_pow_right Nat.zero_lt_two hkn)

private lemma binWordVal_append3 (u v w : List Bool) :
    binWordVal (u ++ v ++ w) =
      2 ^ (v.length + w.length) * binWordVal u + 2 ^ w.length * binWordVal v + binWordVal w := by
  rw [binWordVal_append, binWordVal_append, pow_add]; ring

private lemma binWordVal_append4 (a b c d : List Bool) :
    binWordVal (a ++ b ++ c ++ d) =
      2 ^ (b.length + c.length + d.length) * binWordVal a +
        2 ^ (c.length + d.length) * binWordVal b +
        2 ^ d.length * binWordVal c + binWordVal d := by
  rw [binWordVal_append, binWordVal_append3, pow_add, pow_add]; ring

private lemma binWordVal_suf_ones {w : List Bool} {b : Bool} {m d : ℕ}
    (hw : w ++ b :: false :: List.replicate m true = binExpansion d) :
    d = 2 ^ m * (2 * binWordVal (w ++ [b])) + (2 ^ m - 1) ∧
      patternCount [true, true] d = woc (w ++ [b]) + (m - 1) := by
  have hsplit : binExpansion d = (w ++ [b, false]) ++ List.replicate m true := by
    simpa [List.append_assoc] using hw.symm
  refine ⟨?_, ?_⟩
  · have hv := congrArg binWordVal hsplit
    rw [binWordVal_binExpansion, binWordVal_append, List.length_replicate,
      binWordVal_replicate_true, show w ++ [b, false] = (w ++ [b]) ++ [false] by simp,
      binWordVal_snoc] at hv
    simpa using hv
  · rw [pc_eq, ← hw,
      show w ++ b :: false :: List.replicate m true =
        (w ++ [b]) ++ false :: List.replicate m true by simp, woc_f, woc_rt]

private lemma lt_of_witness {d m : ℕ} (hm1 : 1 ≤ m) (hmd : 2 * m < d)
    (hr : TauCeti.rudinShapiro (m * d) = true) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  have hle : monoProgLenFrom TauCeti.rudinShapiro 0 d ≤ (m : ℕ∞) :=
    monoProgLenFrom_le_natCast_iff.mpr ⟨m, hm1, le_rfl, by simp [hr]⟩
  calc 2 * monoProgLenFrom TauCeti.rudinShapiro 0 d ≤ 2 * (m : ℕ∞) := mul_le_mul_right hle 2
    _ = ((2 * m : ℕ) : ℕ∞) := by norm_cast
    _ < (d : ℕ∞) := mod_cast hmd

private lemma lt_of_pair {d m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂)
    (hb1 : 2 * m₁ < d) (hb2 : 2 * m₂ < d)
    (hpar : (patternCount [true, true] (m₁ * d) + patternCount [true, true] (m₂ * d)) % 2 = 1) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  by_cases r1 : patternCount [true, true] (m₁ * d) % 2 = 1
  · exact lt_of_witness h1 hb1 (by rw [rs_eq_pc]; simp [r1])
  · exact lt_of_witness h2 hb2 (by rw [rs_eq_pc]; simp [show patternCount [true, true] (m₂ * d) % 2
      = 1 by omega])

private lemma lt_of_triple {d m₁ m₂ m₃ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂) (h3 : 1 ≤ m₃)
    (hb1 : 2 * m₁ < d) (hb2 : 2 * m₂ < d) (hb3 : 2 * m₃ < d)
    (hpar : (patternCount [true, true] (m₁ * d) + patternCount [true, true] (m₂ * d) +
      patternCount [true, true] (m₃ * d)) % 2 = 1) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  by_cases r1 : patternCount [true, true] (m₁ * d) % 2 = 1
  · exact lt_of_witness h1 hb1 (by rw [rs_eq_pc]; simp [r1])
  · by_cases r2 : patternCount [true, true] (m₂ * d) % 2 = 1
    · exact lt_of_witness h2 hb2 (by rw [rs_eq_pc]; simp [r2])
    · exact lt_of_witness h3 hb3 (by rw [rs_eq_pc]; simp [show patternCount [true, true] (m₃ * d) %
        2 = 1 by omega])

private lemma binWordVal_ge_of_prefix {p : List Bool} {d : ℕ} (hp : p <+: binExpansion d) :
    2 ^ (binLength d - p.length) * binWordVal p ≤ d := by
  obtain ⟨u, hu⟩ := hp
  have hlen := congrArg List.length hu; rw [List.length_append, length_binExpansion] at hlen
  have hv := congrArg binWordVal hu
  rw [binWordVal_append, binWordVal_binExpansion, show u.length = binLength d - p.length by omega]
    at hv
  omega

private lemma three_mul_two_pow_le_of_ones {m d : ℕ} (hm : 2 ≤ m)
    (hp : List.replicate m true <+: binExpansion d) : 3 * 2 ^ (binLength d - 2) ≤ d := by
  have hrep : List.replicate m true = [true, true] ++ List.replicate (m - 2) true := by
    rw [show [true, true] = List.replicate 2 true from rfl, List.replicate_append_replicate]
    congr 1; omega
  obtain ⟨u, hu⟩ := hp
  have hlb := binWordVal_ge_of_prefix (p := [true, true]) (d := d)
    ⟨List.replicate (m - 2) true ++ u, by simpa [hrep, List.append_assoc] using hu⟩
  have h3 : binWordVal [true, true] = 3 := by simp
  rw [h3] at hlb; simp only [List.length_cons, List.length_nil] at hlb; linarith

private def rsFast : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | _ + 1, 1 => false
  | fuel + 1, m + 2 =>
    if (m + 2) % 4 = 3 then !rsFast fuel ((m + 2) / 2) else rsFast fuel ((m + 2) / 2)

private lemma rs_eq_fast (fuel n : ℕ) (hn : n < 2 ^ fuel) :
    TauCeti.rudinShapiro n = rsFast fuel n := by
  induction fuel generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using hn
    exact rudinShapiro_zero
  | succ fuel ih =>
    rcases lt_or_ge n 2 with hlt | hge
    · interval_cases n
      · exact rudinShapiro_zero
      · exact rudinShapiro_one
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hq : (m + 2) / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
      rw [rudinShapiro_def, rsFast, ih _ hq]

/-! ### 2. Proposition 3.11: Remaining Families of $R$ -/

/-- **Proposition 3.11 (Cases I and VII)**: $d \in D(10010, a 0 1^m)$ with $m \ge 5$ and
$m + a$ odd. -/
private lemma two_mul_monoProgLenFrom_lt_cases_I_VII {a : Bool} {m d : ℕ}
    (hm : 5 ≤ m) (hpar : (m + a.toNat) % 2 = 1)
    (hd : d ∈ binPrefixSuffixSet [true, false, false, true, false]
      (a :: false :: List.replicate m true)) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := mem_binPrefixSuffixSet_iff.mp hd
  set L := binLength d
  have hL_def : (binExpansion d).length = L := length_binExpansion d
  have hL7 : 7 ≤ L := by have := congrArg List.length hw; simp [hL_def] at this; omega
  have hu_len : u.length = L - 5 := by have := congrArg List.length hu; simp [hL_def] at this; omega
  have hd_pref : d = 18 * 2 ^ (L - 5) + binWordVal u := by
    have hv := congrArg binWordVal hu
    rw [binWordVal_binExpansion, binWordVal_append, hu_len,
      show binWordVal [true, false, false, true, false] = 18 by simp] at hv; linarith
  obtain ⟨hd_suf, hcount_d⟩ := binWordVal_suf_ones hw
  have hu_lt : binWordVal u < 2 ^ (L - 5) := hu_len ▸ binWordVal_lt_two_pow u
  set q := (3 * binWordVal u) / 2 ^ (L - 5)
  set r := (3 * binWordVal u) % 2 ^ (L - 5)
  have hq_le : q ≤ 2 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega))
  have hr_lt : r < 2 ^ (L - 5) := Nat.mod_lt _ (by positivity)
  have hqr : 3 * binWordVal u = q * 2 ^ (L - 5) + r := by
    rw [Nat.mul_comm q]; exact (Nat.div_add_mod _ _).symm
  set rw_u := paddedBinWord (L - 5) r
  have hrw_len : rw_u.length = L - 5 := length_paddedBinWord _ _
  have hrw_val : binWordVal rw_u = r := by rw [binWordVal_paddedBinWord, Nat.mod_eq_of_lt hr_lt]
  have h3d : 3 * d = binWordVal (paddedBinWord 6 (54 + q) ++ rw_u) := by
    rw [binWordVal_append, hrw_len, binWordVal_paddedBinWord,
      Nat.mod_eq_of_lt (by omega : 54 + q < 2 ^ 6), hrw_val, hd_pref]; linarith
  have hsum : (2 ^ (L - 3) + 3) * d =
      binWordVal ((w ++ [a, true]) ++ List.replicate (m - 4) false ++
        paddedBinWord 6 (50 + q) ++ rw_u) := by
    rw [binWordVal_append4, binWordVal_replicate_false, mul_zero, add_zero, hrw_len, hrw_val,
      binWordVal_paddedBinWord, Nat.mod_eq_of_lt (by omega : 50 + q < 2 ^ 6),
      show w ++ [a, true] = (w ++ [a]) ++ [true] by simp, binWordVal_snoc]
    simp only [List.length_replicate, length_paddedBinWord, Bool.toNat_true]
    rw [add_mul, show 2 ^ (L - 3) * d =
        2 ^ (L - 3) * (2 ^ m * (2 * binWordVal (w ++ [a])) + (2 ^ m - 1)) by rw [hd_suf],
      show 3 * d = (54 + q) * 2 ^ (L - 5) + r by rw [hd_pref]; linarith]
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    zify [h1m]
    rw [zpow_split (m - 4 + 6 + (L - 5)) (L - 3) m (by omega),
      zpow_split (L - 3) (L - 5) 2 (by omega)]
    ring
  have hcount_pair :
      (woc (paddedBinWord 6 (54 + q) ++ rw_u) +
        woc (paddedBinWord 6 (50 + q) ++ rw_u)) % 2 = 1 := by
    have hq_c : q = 0 ∨ q = 1 ∨ q = 2 := by clear_value q; omega
    rcases hq_c with hq | hq | hq
    · rw [show paddedBinWord 6 (54 + q) = [true, true, false, true, true, false] by
          rw [hq, paddedBinWord_def]; decide,
        show paddedBinWord 6 (50 + q) = [true, true, false, false, true, false] by
          rw [hq, paddedBinWord_def]; decide,
        show [true, true, false, true, true, false] ++ rw_u =
          [true, true, false, true, true] ++ false :: rw_u by rfl,
        show [true, true, false, false, true, false] ++ rw_u =
          [true, true, false, false, true] ++ false :: rw_u by rfl, woc_f, woc_f,
        show woc [true, true, false, true, true] = 2 by decide,
        show woc [true, true, false, false, true] = 1 by decide]
      omega
    · rw [show paddedBinWord 6 (54 + q) = [true, true, false, true, true, true] by
          rw [hq, paddedBinWord_def]; decide,
        show paddedBinWord 6 (50 + q) = [true, true, false, false, true, true] by
          rw [hq, paddedBinWord_def]; decide,
        show [true, true, false, true, true, true] ++ rw_u =
          [true, true, false, true, true] ++ [true] ++ rw_u by rfl,
        show [true, true, false, false, true, true] ++ rw_u =
          [true, true, false, false, true] ++ [true] ++ rw_u by rfl, woc_as, woc_as,
        show woc ([true, true, false, true, true] ++ [true]) = 3 by decide,
        show woc ([true, true, false, false, true] ++ [true]) = 2 by decide]
      omega
    · rw [show paddedBinWord 6 (54 + q) = [true, true, true, false, false, false] by
          rw [hq, paddedBinWord_def]; decide,
        show paddedBinWord 6 (50 + q) = [true, true, false, true, false, false] by
          rw [hq, paddedBinWord_def]; decide,
        show [true, true, true, false, false, false] ++ rw_u =
          [true, true, true, false, false] ++ false :: rw_u by rfl,
        show [true, true, false, true, false, false] ++ rw_u =
          [true, true, false, true, false] ++ false :: rw_u by rfl, woc_f, woc_f,
        show woc [true, true, true, false, false] = 2 by decide,
        show woc [true, true, false, true, false] = 1 by decide]
      omega
  have hcount_sum : patternCount [true, true] ((2 ^ (L - 3) + 3) * d) =
      woc (w ++ [a]) + a.toNat + woc (paddedBinWord 6 (50 + q) ++ rw_u) := by
    have hrep : List.replicate (m - 4) false = false :: List.replicate (m - 5) false := by
      conv_lhs => rw [show m - 4 = (m - 5) + 1 by omega, List.replicate_succ]
    rw [hsum, pc_val,
      show (w ++ [a, true]) ++ List.replicate (m - 4) false ++ paddedBinWord 6 (50 + q) ++ rw_u =
        (w ++ [a, true]) ++ false ::
          (List.replicate (m - 5) false ++ (paddedBinWord 6 (50 + q) ++ rw_u)) by
        simp [hrep, List.append_assoc], woc_f, woc_rf, woc_st]
  have hd_ge : 2 ^ (L - 1) ≤ d := two_pow_pred_le_of_pos (binLength_pos_iff.mp (by omega))
  have h64 : 64 ≤ 2 ^ (L - 1) := le_two_pow_of (k := 6) (by norm_num) (by omega)
  have hp_split : 2 ^ (L - 1) = 2 ^ (L - 3) * 4 := npow_split (L - 1) (L - 3) 2 (by omega)
  refine lt_of_triple (m₁ := 1) (m₂ := 3) (m₃ := 2 ^ (L - 3) + 3)
    le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  rw [one_mul, h3d, pc_val, hcount_d, hcount_sum]; omega

/-- **Proposition 3.11 (Cases IIc and VIIIc)**: prefix $1^a 0$ and suffix $b 0 1^m$ with
$5 \le m < a$. -/
private lemma two_mul_monoProgLenFrom_lt_leading_ones_gt {b : Bool} {m a d : ℕ}
    (hm : 5 ≤ m) (hma : m < a)
    (hp : List.replicate a true ++ [false] <+: binExpansion d)
    (hs : b :: false :: List.replicate m true <:+ binExpansion d) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨w, hw⟩ := hs
  set L := binLength d
  have hL_def : (binExpansion d).length = L := length_binExpansion d
  have hL_ge : a + 1 ≤ L := by have := congrArg List.length hu; simp [hL_def] at this; omega
  have hu_len : u.length = L - (a + 1) := by
    have := congrArg List.length hu; simp [hL_def] at this; omega
  obtain ⟨hd_suf, _⟩ := binWordVal_suf_ones hw
  have hpref_split : ∀ t ≤ a, d = 2 ^ (L - t) * (2 ^ t - 1) +
      binWordVal (List.replicate (a - t) true ++ [false] ++ u) := fun t ht ↦ by
    have hrep : List.replicate a true = List.replicate t true ++ List.replicate (a - t) true := by
      rw [List.replicate_append_replicate, Nat.add_sub_cancel' ht]
    have hbin : binExpansion d =
        List.replicate t true ++ (List.replicate (a - t) true ++ [false] ++ u) := by
      rw [← hu, hrep]; simp only [List.append_assoc]
    have hv := congrArg binWordVal hbin
    rw [binWordVal_binExpansion, binWordVal_append, binWordVal_replicate_true] at hv
    simp only [List.length_append, List.length_replicate, List.length_singleton, hu_len] at hv
    rwa [show a - t + 1 + (L - (a + 1)) = L - t by omega] at hv
  have hprod1 : (2 ^ (L - (m - 1)) + 1) * d =
      binWordVal ((w ++ [b, true]) ++ ([false] ++ List.replicate (m - 2) true ++ [false]) ++
        (List.replicate (a - (m - 1)) true ++ [false] ++ u)) := by
    rw [binWordVal_append3, binWordVal_append3, binWordVal_replicate_true,
      show w ++ [b, true] = (w ++ [b]) ++ [true] by simp, binWordVal_snoc]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      binWordVal_cons, binWordVal_nil, Bool.toNat_true, Bool.toNat_false, mul_zero, zero_add,
      add_zero, hu_len]
    rw [add_mul, one_mul, show 2 ^ (L - (m - 1)) * d =
        2 ^ (L - (m - 1)) * (2 ^ m * (2 * binWordVal (w ++ [b])) + (2 ^ m - 1)) by rw [hd_suf]]
    conv_lhs => arg 2; rw [hpref_split (m - 1) (by omega)]
    have h1a : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h1b : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    have h1c : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
    zify [h1a, h1b, h1c]
    rw [zpow_split (1 + (m - 2) + 1 + (a - (m - 1) + 1 + (L - (a + 1)))) (L - (m - 1)) m
        (by omega),
      show a - (m - 1) + 1 + (L - (a + 1)) = L - (m - 1) by omega,
      zpow_split (m - 1) (m - 2) 1 (by omega)]
    ring
  have hprod2 : (2 ^ (L - m) + 1) * d =
      binWordVal ((w ++ [b, true]) ++ (List.replicate (m - 1) true ++ [false]) ++
        (List.replicate (a - m) true ++ [false] ++ u)) := by
    rw [binWordVal_append3, binWordVal_snoc, binWordVal_replicate_true,
      show w ++ [b, true] = (w ++ [b]) ++ [true] by simp, binWordVal_snoc]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      Bool.toNat_true, Bool.toNat_false, add_zero, hu_len]
    rw [add_mul, one_mul, show 2 ^ (L - m) * d =
        2 ^ (L - m) * (2 ^ m * (2 * binWordVal (w ++ [b])) + (2 ^ m - 1)) by rw [hd_suf]]
    conv_lhs => arg 2; rw [hpref_split m (by omega)]
    have h1a : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h1b : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    zify [h1a, h1b]
    rw [zpow_split (m - 1 + 1 + (a - m + 1 + (L - (a + 1)))) (L - m) m (by omega),
      show a - m + 1 + (L - (a + 1)) = L - m by omega, zpow_split m (m - 1) 1 (by omega)]
    ring
  have hc1 : patternCount [true, true] ((2 ^ (L - (m - 1)) + 1) * d) =
      woc (w ++ [b]) + b.toNat + (a - 3) + woc u := by
    rw [hprod1, pc_val,
      show (w ++ [b, true]) ++ ([false] ++ List.replicate (m - 2) true ++ [false]) ++
        (List.replicate (a - (m - 1)) true ++ [false] ++ u) =
        (w ++ [b, true]) ++ false :: (List.replicate (m - 2) true ++
          false :: (List.replicate (a - (m - 1)) true ++ false :: u)) by simp [List.append_assoc],
      woc_f, woc_f, woc_f, woc_st, woc_rt, woc_rt]
    omega
  have hc2 : patternCount [true, true] ((2 ^ (L - m) + 1) * d) =
      woc (w ++ [b]) + b.toNat + (a - 2) + woc u := by
    have hrep : [true] ++ List.replicate (m - 1) true = List.replicate m true := by
      rw [show [true] = List.replicate 1 true from rfl, List.replicate_append_replicate]
      congr 1; omega
    rw [hprod2, pc_val,
      show (w ++ [b, true]) ++ (List.replicate (m - 1) true ++ [false]) ++
        (List.replicate (a - m) true ++ [false] ++ u) =
        (w ++ [b] ++ List.replicate m true) ++ false ::
          (List.replicate (a - m) true ++ false :: u) by rw [← hrep]; simp [List.append_assoc],
      woc_f, woc_f, woc_art _ _ (by omega), woc_rt]
    omega
  have hd_ge : 2 ^ (L - 1) ≤ d := two_pow_pred_le_of_pos (binLength_pos_iff.mp (by omega))
  have h1 : 2 * 2 ^ (L - (m - 1)) ≤ 2 ^ (L - 3) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hp : 2 ^ (L - 1) = 2 ^ (L - 3) * 4 := npow_split (L - 1) (L - 3) 2 (by omega)
  have h4 : 4 ≤ 2 ^ (L - 3) := le_two_pow_of (k := 2) (by norm_num) (by omega)
  have hle : 2 ^ (L - m) ≤ 2 ^ (L - (m - 1)) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  refine lt_of_pair (m₁ := 2 ^ (L - (m - 1)) + 1) (m₂ := 2 ^ (L - m) + 1)
    (Nat.le_add_left 1 _) (Nat.le_add_left 1 _) (by omega) (by omega) ?_
  rw [hc1, hc2]; omega

/-- **Proposition 3.11 (Cases IId and VIIId)**: prefix $1^a 0$ and suffix $b 0 1^m$ with
$5 \le a < m$. -/
private lemma two_mul_monoProgLenFrom_lt_leading_ones_lt {b : Bool} {m a d : ℕ}
    (ha : 5 ≤ a) (ham : a < m)
    (hp : List.replicate a true ++ [false] <+: binExpansion d)
    (hs : b :: false :: List.replicate m true <:+ binExpansion d) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨w, hw⟩ := hs
  set L := binLength d
  have hL_def : (binExpansion d).length = L := length_binExpansion d
  have hL_ge : m + 2 ≤ L := by have := congrArg List.length hw; simp [hL_def] at this; omega
  have hu_len : u.length = L - (a + 1) := by
    have := congrArg List.length hu; simp [hL_def] at this; omega
  obtain ⟨hd_suf, _⟩ := binWordVal_suf_ones hw
  have hd_pref1 : d = 2 ^ (L - (a - 1)) * (2 ^ (a - 1) - 1) + binWordVal ([true, false] ++ u) := by
    have hrep : List.replicate a true = List.replicate (a - 1) true ++ [true] := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, List.replicate_succ']
    have hv := congrArg binWordVal (show binExpansion d =
      List.replicate (a - 1) true ++ ([true, false] ++ u) by
      rw [← hu, hrep]; simp [List.append_assoc])
    rw [binWordVal_binExpansion, binWordVal_append, binWordVal_replicate_true] at hv
    simp only [List.length_append, List.length_cons, List.length_nil, hu_len] at hv
    rwa [show 2 + (L - (a + 1)) = L - (a - 1) by omega] at hv
  have hd_pref2 : d = 2 ^ (L - a) * (2 ^ a - 1) + binWordVal (false :: u) := by
    have hv := congrArg binWordVal (show binExpansion d = List.replicate a true ++ (false :: u) by
      simpa [List.append_assoc] using hu.symm)
    rw [binWordVal_binExpansion, binWordVal_append, binWordVal_replicate_true, List.length_cons,
      hu_len, show L - (a + 1) + 1 = L - a by omega] at hv
    exact hv
  have hprod1 : (2 ^ (L - (a - 1)) + 1) * d =
      binWordVal ((w ++ [b, true]) ++
        (List.replicate (m - a + 1) false ++ List.replicate (a - 2) true ++ [false]) ++
        ([true, false] ++ u)) := by
    rw [binWordVal_append3, binWordVal_append3, binWordVal_replicate_false, mul_zero, zero_add,
      binWordVal_replicate_true, show w ++ [b, true] = (w ++ [b]) ++ [true] by simp,
      binWordVal_snoc]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      binWordVal_cons, binWordVal_nil, Bool.toNat_true, Bool.toNat_false, add_zero, hu_len]
    rw [add_mul, one_mul, show 2 ^ (L - (a - 1)) * d =
        2 ^ (L - (a - 1)) * (2 ^ m * (2 * binWordVal (w ++ [b])) + (2 ^ m - 1)) by rw [hd_suf]]
    conv_lhs => arg 2; rw [hd_pref1]
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h1a : 1 ≤ 2 ^ (a - 1) := Nat.one_le_two_pow
    have h1b : 1 ≤ 2 ^ (a - 2) := Nat.one_le_two_pow
    zify [h1m, h1a, h1b]
    rw [zpow_split (m - a + 1 + (a - 2) + 1 + (2 + (L - (a + 1)))) (L - (a - 1)) m (by omega),
      show 2 + (L - (a + 1)) = L - (a - 1) by omega, zpow_split (a - 1) (a - 2) 1 (by omega)]
    ring
  have hprod2 : (2 ^ (L - a) + 1) * d =
      binWordVal ((w ++ [b, true]) ++
        (List.replicate (m - a) false ++ List.replicate (a - 1) true ++ [false]) ++
        (false :: u)) := by
    rw [binWordVal_append3, binWordVal_append3, binWordVal_replicate_false, mul_zero, zero_add,
      binWordVal_replicate_true, show w ++ [b, true] = (w ++ [b]) ++ [true] by simp,
      binWordVal_snoc]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      binWordVal_cons, binWordVal_nil, Bool.toNat_true, Bool.toNat_false, mul_zero, zero_add,
      add_zero, hu_len]
    rw [add_mul, one_mul, show 2 ^ (L - a) * d =
        2 ^ (L - a) * (2 ^ m * (2 * binWordVal (w ++ [b])) + (2 ^ m - 1)) by rw [hd_suf]]
    conv_lhs => arg 2; rw [hd_pref2, binWordVal_cons, Bool.toNat_false, mul_zero, zero_add]
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h1a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h1b : 1 ≤ 2 ^ (a - 1) := Nat.one_le_two_pow
    zify [h1m, h1a, h1b]
    rw [zpow_split (m - a + (a - 1) + 1 + (L - (a + 1) + 1)) (L - a) m (by omega),
      show L - (a + 1) + 1 = L - a by omega, zpow_split a (a - 1) 1 (by omega)]
    ring
  have hc1 : patternCount [true, true] ((2 ^ (L - (a - 1)) + 1) * d) =
      woc (w ++ [b]) + b.toNat + (a - 3) + woc u := by
    rw [hprod1, pc_val,
      show List.replicate (m - a + 1) false = false :: List.replicate (m - a) false by
        rw [List.replicate_succ],
      show (w ++ [b, true]) ++
        (false :: List.replicate (m - a) false ++ List.replicate (a - 2) true ++ [false]) ++
        ([true, false] ++ u) =
        (w ++ [b, true]) ++ false :: (List.replicate (m - a) false ++
          (List.replicate (a - 2) true ++ false :: ([true] ++ false :: u))) by
        simp [List.append_assoc],
      woc_f, woc_rf, woc_f, woc_f, woc_st, woc_rt, show woc [true] = 0 by decide]
    omega
  have hc2 : patternCount [true, true] ((2 ^ (L - a) + 1) * d) =
      woc (w ++ [b]) + b.toNat + (a - 2) + woc u := by
    have hrep : List.replicate (m - a) false = false :: List.replicate (m - a - 1) false := by
      conv_lhs => rw [show m - a = (m - a - 1) + 1 by omega, List.replicate_succ]
    rw [hprod2, pc_val,
      show (w ++ [b, true]) ++
        (List.replicate (m - a) false ++ List.replicate (a - 1) true ++ [false]) ++ (false :: u) =
        (w ++ [b, true]) ++ false :: (List.replicate (m - a - 1) false ++
          (List.replicate (a - 1) true ++ false :: (false :: u))) by
        simp [hrep, List.append_assoc],
      woc_f, woc_rf, woc_f, woc_cf, woc_st, woc_rt]
    omega
  have hd_ge : 2 ^ (L - 1) ≤ d := two_pow_pred_le_of_pos (binLength_pos_iff.mp (by omega))
  have h1 : 2 * 2 ^ (L - (a - 1)) ≤ 2 ^ (L - 3) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hp : 2 ^ (L - 1) = 2 ^ (L - 3) * 4 := npow_split (L - 1) (L - 3) 2 (by omega)
  have h4 : 4 ≤ 2 ^ (L - 3) := le_two_pow_of (k := 2) (by norm_num) (by omega)
  have hle : 2 ^ (L - a) ≤ 2 ^ (L - (a - 1)) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  refine lt_of_pair (m₁ := 2 ^ (L - (a - 1)) + 1) (m₂ := 2 ^ (L - a) + 1)
    (Nat.le_add_left 1 _) (Nat.le_add_left 1 _) (by omega) (by omega) ?_
  rw [hc1, hc2]; omega

/-- **Proposition 3.11 (Cases IIe and VIIIb)**: prefix $1^m 0 1$ and suffix $b 0 1^m$ with
$m \ge 5$ and $m + b$ odd. -/
private lemma two_mul_monoProgLenFrom_lt_leading_ones_eq_01 {b : Bool} {m d : ℕ}
    (hm : 5 ≤ m) (hpar : (m + b.toNat) % 2 = 1)
    (hp : List.replicate m true ++ [false, true] <+: binExpansion d)
    (hs : b :: false :: List.replicate m true <:+ binExpansion d) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨w, hw⟩ := hs
  set L := binLength d
  have hL_def : (binExpansion d).length = L := length_binExpansion d
  have hL_ge : m + 3 ≤ L := by
    have hL2 : m + 2 ≤ L := by have := congrArg List.length hu; simp [hL_def] at this; omega
    by_contra! hlt
    have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hu; simp [hL_def] at this; omega)
    have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hw; simp [hL_def] at this; omega)
    rw [hu_nil, List.append_nil] at hu; rw [hw_nil, List.nil_append] at hw
    have hidx := congrArg (·[m]?) (hu.trans hw.symm)
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
      List.getElem?_cons_zero, show m = (m - 2) + 2 by omega, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
      List.getElem_replicate] at hidx
    exact Bool.false_ne_true (Option.some.inj hidx)
  have hu_len : u.length = L - (m + 2) := by
    have := congrArg List.length hu; simp [hL_def] at this; omega
  have hu_lt : binWordVal u < 2 ^ (L - (m + 2)) := hu_len ▸ binWordVal_lt_two_pow u
  have hd_pref : d = 2 ^ (L - (m + 2)) * (2 ^ (m + 2) - 3) + binWordVal u := by
    have hv := congrArg binWordVal hu
    rw [binWordVal_binExpansion, binWordVal_append3, hu_len, binWordVal_replicate_true,
      show binWordVal [false, true] = 1 by simp] at hv
    simp only [List.length_cons, List.length_nil] at hv
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h3m : 3 ≤ 2 ^ (m + 2) := le_two_pow_of (k := 2) (by norm_num) (by omega)
    zify [h1m, h3m] at hv ⊢
    rw [zpow_split (0 + 1 + 1 + (L - (m + 2))) (L - (m + 2)) 2 (by omega)] at hv
    rw [zpow_split (m + 2) m 2 rfl]; linarith
  obtain ⟨hd_suf, hc_d⟩ := binWordVal_suf_ones hw
  set q := (5 * binWordVal u) / 2 ^ (L - (m + 2))
  set r := (5 * binWordVal u) % 2 ^ (L - (m + 2))
  have hq_le : q ≤ 4 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega))
  have hr_lt : r < 2 ^ (L - (m + 2)) := Nat.mod_lt _ (by positivity)
  have hqr : 5 * binWordVal u = q * 2 ^ (L - (m + 2)) + r := by
    rw [Nat.mul_comm q]; exact (Nat.div_add_mod _ _).symm
  set tail5 := paddedBinWord 3 (1 + q) ++ paddedBinWord (L - (m + 2)) r
  have htail5_len : tail5.length = L - m + 1 := by simp [tail5]; omega
  have htail5_val : binWordVal tail5 = (1 + q) * 2 ^ (L - (m + 2)) + r := by
    rw [binWordVal_append, length_paddedBinWord, binWordVal_paddedBinWord,
      binWordVal_paddedBinWord, Nat.mod_eq_of_lt (by omega : 1 + q < 2 ^ 3),
      Nat.mod_eq_of_lt hr_lt]; ring
  have h16m : 16 ≤ 5 * 2 ^ (m + 2) := by
    have : 16 ≤ 2 ^ (m + 2) := le_two_pow_of (k := 4) (by norm_num) (by omega)
    omega
  have h5d_num : 5 * d = 2 ^ (L - (m + 2)) * (5 * 2 ^ (m + 2) - 16) + binWordVal tail5 := by
    rw [hd_pref, htail5_val]
    zify [show 3 ≤ 2 ^ (m + 2) by omega, h16m] at hqr ⊢; linarith
  have h5d : 5 * d = binWordVal ([true, false, false] ++ List.replicate (m - 2) true ++
      [false] ++ tail5) := by
    rw [binWordVal_append4, binWordVal_replicate_true, h5d_num, htail5_len,
      show binWordVal [true, false, false] = 4 by simp, show binWordVal [false] = 0 by simp]
    simp only [List.length_replicate, List.length_cons, List.length_nil, mul_zero, add_zero]
    have h1 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
    zify [h1, h16m]
    rw [zpow_split (m - 2 + (0 + 1) + (L - m + 1)) (m - 2) (L - (m + 2) + 4) (by omega),
      zpow_split (L - (m + 2) + 4) (L - (m + 2)) 4 rfl,
      zpow_split (m + 2) (m - 2) 4 (by omega),
      zpow_split (0 + 1 + (L - m + 1)) (L - (m + 2)) 4 (by omega)]
    ring
  have hsum : (2 ^ (L - m + 3) + 5) * d =
      binWordVal ((w ++ [b, true]) ++
        ([true, false, false] ++ List.replicate (m - 4) true ++ [false]) ++
        [true, false] ++ tail5) := by
    rw [binWordVal_append4, binWordVal_append3, binWordVal_replicate_true,
      show w ++ [b, true] = (w ++ [b]) ++ [true] by simp, binWordVal_snoc, htail5_len,
      show binWordVal [true, false, false] = 4 by simp, show binWordVal [false] = 0 by simp,
      show binWordVal [true, false] = 2 by simp]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      Bool.toNat_true, add_zero]
    rw [add_mul, show 2 ^ (L - m + 3) * d =
        2 ^ (L - m + 3) * (2 ^ m * (2 * binWordVal (w ++ [b])) + (2 ^ m - 1)) by rw [hd_suf],
      h5d_num]
    have h1a : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h1b : 1 ≤ 2 ^ (m - 4) := Nat.one_le_two_pow
    zify [h1a, h1b, h16m]
    rw [zpow_split (0 + 1 + 1 + 1 + (m - 4) + (0 + 1) + (0 + 1 + 1) + (L - m + 1))
        (L - m + 3) m (by omega),
      show (0 + 1 + 1) + (L - m + 1) = L - m + 3 by omega,
      zpow_split (L - m + 3) (L - (m + 2)) 5 (by omega),
      zpow_split (L - m + 1) (L - (m + 2)) 3 (by omega),
      zpow_split (m + 2) (m - 4) 6 (by omega),
      zpow_split m (m - 4) 4 (by omega),
      zpow_split (m - 4 + (0 + 1)) (m - 4) 1 (by omega)]
    ring
  have hc_5d : patternCount [true, true] (5 * d) = (m - 3) + woc tail5 := by
    rw [h5d, pc_val,
      show [true, false, false] ++ List.replicate (m - 2) true ++ [false] ++ tail5 =
        [true] ++ false :: (false :: (List.replicate (m - 2) true ++ false :: tail5)) by
        simp [List.append_assoc],
      woc_f, woc_cf, woc_f, woc_rt, show woc [true] = 0 by decide]
    omega
  have hc_sum : patternCount [true, true] ((2 ^ (L - m + 3) + 5) * d) =
      woc (w ++ [b]) + b.toNat + 1 + (m - 5) + woc tail5 := by
    rw [hsum, pc_val,
      show (w ++ [b, true]) ++
        ([true, false, false] ++ List.replicate (m - 4) true ++ [false]) ++ [true, false] ++ tail5 =
        (w ++ [b] ++ List.replicate 2 true) ++ false :: (false :: (List.replicate (m - 4) true ++
          false :: ([true] ++ false :: tail5))) by simp [List.append_assoc],
      woc_f, woc_cf, woc_f, woc_f, woc_art _ _ (by omega), woc_rt, show woc [true] = 0 by decide]
    omega
  have hd_ge_34 : 3 * 2 ^ (L - 2) ≤ d :=
    three_mul_two_pow_le_of_ones (m := m) (by omega)
      ⟨[false, true] ++ u, by simpa [List.append_assoc] using hu⟩
  have h64 : 64 ≤ 2 ^ (L - 2) := le_two_pow_of (k := 6) (by norm_num) (by omega)
  have hshift : 2 * 2 ^ (L - m + 3) ≤ 2 ^ (L - 1) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hp_l : 2 ^ (L - 1) = 2 ^ (L - 2) * 2 := npow_split (L - 1) (L - 2) 1 (by omega)
  refine lt_of_triple (m₁ := 1) (m₂ := 5) (m₃ := 2 ^ (L - m + 3) + 5)
    le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  rw [one_mul, hc_d, hc_5d, hc_sum]; omega

/-- **Proposition 3.11 (Case IIa)**: $d \in D(1^{5 + 2 l} 0 0, 0 0 0 1^{5 + 2 l})$. -/
private lemma two_mul_monoProgLenFrom_lt_case_IIa {l d : ℕ}
    (hd : d ∈ binPrefixSuffixSet (List.replicate (5 + 2 * l) true ++ [false, false])
      ([false, false, false] ++ List.replicate (5 + 2 * l) true)) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  set m := 5 + 2 * l
  have hm5 : 5 ≤ m := by omega
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := mem_binPrefixSuffixSet_iff.mp hd
  set L := binLength d
  have hL_def : (binExpansion d).length = L := length_binExpansion d
  have hL_ge : 2 * m + 3 ≤ L := by
    by_contra! hlt
    have hlu : u.length + (m + 2) = L := by
      have := congrArg List.length hu; simp [hL_def] at this; omega
    have hlw : w.length + (m + 3) = L := by
      have := congrArg List.length hw; simp [hL_def] at this; omega
    have hidx := congrArg (·[w.length]?) (hu.trans hw.symm)
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate,
      List.getElem?_append_right le_rfl, Nat.sub_self] at hidx
    simp at hidx
  have hu_len : u.length = L - (m + 2) := by
    have := congrArg List.length hu; simp [hL_def] at this; omega
  have hu_lt : binWordVal u < 2 ^ (L - (m + 2)) := hu_len ▸ binWordVal_lt_two_pow u
  have hd_pref : d = 2 ^ (L - (m + 2)) * (2 ^ (m + 2) - 4) + binWordVal u := by
    have hv := congrArg binWordVal hu
    rw [binWordVal_binExpansion, binWordVal_append3, hu_len, binWordVal_replicate_true,
      show binWordVal [false, false] = 0 by simp] at hv
    simp only [List.length_cons, List.length_nil, mul_zero, add_zero] at hv
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h4m : 4 ≤ 2 ^ (m + 2) := le_two_pow_of (k := 2) (by norm_num) (by omega)
    zify [h1m, h4m] at hv ⊢
    rw [zpow_split (0 + 1 + 1 + (L - (m + 2))) (L - (m + 2)) 2 (by omega)] at hv
    rw [zpow_split (m + 2) m 2 rfl]; linarith
  have hd_suf : d = 2 ^ (m + 3) * binWordVal w + (2 ^ m - 1) := by
    have hv := congrArg binWordVal hw
    rw [binWordVal_binExpansion, binWordVal_append, binWordVal_append, binWordVal_replicate_true,
      List.length_append, List.length_replicate, show binWordVal [false, false, false] = 0 by simp]
      at hv
    simp only [List.length_cons, List.length_nil, mul_zero, zero_add] at hv
    rw [show 0 + 1 + 1 + 1 + m = m + 3 by omega] at hv; exact hv.symm
  set M := (2 ^ (m - 2) + 1) * binWordVal u + 2 ^ (L - 2) - 2 ^ (L - m)
  have hM_lo : 3 * 2 ^ (L - 4) ≤ M := by
    have hp1 : 2 ^ (L - 2) = 2 ^ (L - 4) * 4 := npow_split (L - 2) (L - 4) 2 (by omega)
    have hp2 : 2 ^ (L - m) ≤ 2 ^ (L - 5) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hp3 : 2 ^ (L - 4) = 2 ^ (L - 5) * 2 := npow_split (L - 4) (L - 5) 1 (by omega)
    omega
  have hM_hi : M < 5 * 2 ^ (L - 4) := by
    have hmul : (2 ^ (m - 2) + 1) * binWordVal u < (2 ^ (m - 2) + 1) * 2 ^ (L - (m + 2)) :=
      Nat.mul_lt_mul_of_pos_left hu_lt (by positivity)
    have hp1 : 2 ^ (L - 4) = 2 ^ (m - 2) * 2 ^ (L - (m + 2)) :=
      npow_split (L - 4) (m - 2) (L - (m + 2)) (by omega)
    have hp2 : 2 ^ (L - (m + 2)) ≤ 2 ^ (L - m) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hp3 : 2 ^ (L - 2) = 2 ^ (L - 4) * 4 := npow_split (L - 2) (L - 4) 2 (by omega)
    have hsub : 2 ^ (L - m) ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    conv_rhs at hmul => rw [add_mul, one_mul, ← hp1]
    omega
  set q := M / 2 ^ (L - 4)
  set r := M % 2 ^ (L - 4)
  have hq_range : q = 3 ∨ q = 4 := by
    have h1 := (Nat.le_div_iff_mul_le (by positivity)).mpr hM_lo
    have h2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hM_hi
    omega
  have hr_lt : r < 2 ^ (L - 4) := Nat.mod_lt _ (by positivity)
  have hqr : M = q * 2 ^ (L - 4) + r := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  set rw_r := paddedBinWord (L - 4) r
  have hrw_len : rw_r.length = L - 4 := length_paddedBinWord _ _
  have hrw_val : binWordVal rw_r = r := by rw [binWordVal_paddedBinWord, Nat.mod_eq_of_lt hr_lt]
  have hmid_prod : (2 ^ (m - 2) + 1) * d = 2 ^ (L + m - 2) + 2 ^ (L - 1) + M := by
    rw [hd_pref]
    have h4m : 4 ≤ 2 ^ (m + 2) := le_two_pow_of (k := 2) (by norm_num) (by omega)
    have hsub : 2 ^ (L - m) ≤ (2 ^ (m - 2) + 1) * binWordVal u + 2 ^ (L - 2) := by
      have := Nat.pow_le_pow_right Nat.zero_lt_two (show L - m ≤ L - 2 by omega); omega
    dsimp only [M]
    zify [h4m, hsub]
    rw [zpow_split (L + m - 2) (m - 2) (L - (m + 2) + (m + 2)) (by omega),
      zpow_split (L - (m + 2) + (m + 2)) (L - (m + 2)) (m + 2) rfl,
      zpow_split (L - 1) (L - 4) 3 (by omega), zpow_split (L - 2) (L - 4) 2 (by omega),
      zpow_split (L - m) (L - (m + 2)) 2 (by omega),
      zpow_split (L - 4) (m - 2) (L - (m + 2)) (by omega),
      zpow_split (m + 2) (m - 2) 4 (by omega)]
    ring
  have hkd : (2 ^ (m - 2) + 1) * d =
      binWordVal ([true] ++ List.replicate (m - 2) false ++ paddedBinWord 4 (8 + q) ++ rw_r) := by
    rw [binWordVal_append4, binWordVal_replicate_false, mul_zero, add_zero, hrw_len, hrw_val,
      binWordVal_paddedBinWord, Nat.mod_eq_of_lt (by omega : 8 + q < 2 ^ 4),
      show binWordVal [true] = 1 by simp]
    simp only [List.length_replicate, length_paddedBinWord]
    rw [show m - 2 + 4 + (L - 4) = L + m - 2 by omega, hmid_prod, hqr,
      npow_split (L - 1) (L - 4) 3 (by omega)]
    ring
  have hsum : (2 ^ (L - 2) + 2 ^ (m - 2) + 1) * d =
      binWordVal ((w ++ [false, true, false]) ++ List.replicate (m - 2) false ++
        paddedBinWord 4 (4 + q) ++ rw_r) := by
    rw [binWordVal_append4, binWordVal_replicate_false, mul_zero, add_zero, hrw_len, hrw_val,
      binWordVal_paddedBinWord, Nat.mod_eq_of_lt (by omega : 4 + q < 2 ^ 4), binWordVal_append,
      show binWordVal [false, true, false] = 2 by simp]
    simp only [List.length_replicate, length_paddedBinWord, List.length_cons, List.length_nil]
    rw [show (2 ^ (L - 2) + 2 ^ (m - 2) + 1) * d =
        2 ^ (L - 2) * d + (2 ^ (m - 2) + 1) * d by ring, hmid_prod, hqr]
    conv_lhs => arg 1; rw [hd_suf]
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    zify [h1m]
    rw [zpow_split (m - 2 + 4 + (L - 4)) (L - 2) m (by omega),
      zpow_split (m + 3) m 3 rfl, zpow_split (L + m - 2) (L - 2) m (by omega),
      zpow_split (L - 1) (L - 4) 3 (by omega), zpow_split (L - 2) (L - 4) 2 (by omega)]
    ring
  have hc_d : patternCount [true, true] d = woc w + (m - 1) := by
    rw [pc_eq, ← hw, show w ++ ([false, false, false] ++ List.replicate m true) =
        w ++ false :: (false :: (false :: List.replicate m true)) by simp,
      woc_f, woc_cf, woc_cf, woc_rt]
  have hc_kd : patternCount [true, true] ((2 ^ (m - 2) + 1) * d) =
      woc (paddedBinWord 4 (8 + q) ++ rw_r) := by
    have hrep : List.replicate (m - 2) false = false :: List.replicate (m - 3) false := by
      conv_lhs => rw [show m - 2 = (m - 3) + 1 by omega, List.replicate_succ]
    rw [hkd, pc_val,
      show [true] ++ List.replicate (m - 2) false ++ paddedBinWord 4 (8 + q) ++ rw_r =
        [true] ++ false :: (List.replicate (m - 3) false ++ (paddedBinWord 4 (8 + q) ++ rw_r)) by
        simp [hrep, List.append_assoc], woc_f, woc_rf, show woc [true] = 0 by decide]
    omega
  have hc_sum : patternCount [true, true] ((2 ^ (L - 2) + 2 ^ (m - 2) + 1) * d) =
      woc w + woc (paddedBinWord 4 (4 + q) ++ rw_r) := by
    rw [hsum, pc_val,
      show (w ++ [false, true, false]) ++ List.replicate (m - 2) false ++
        paddedBinWord 4 (4 + q) ++ rw_r =
        w ++ false :: ([true] ++ false :: (List.replicate (m - 2) false ++
          (paddedBinWord 4 (4 + q) ++ rw_r))) by simp [List.append_assoc],
      woc_f, woc_f, woc_rf, show woc [true] = 0 by decide]
    omega
  have hpair_q :
      (woc (paddedBinWord 4 (8 + q) ++ rw_r) + woc (paddedBinWord 4 (4 + q) ++ rw_r)) % 2 = 1 := by
    rcases hq_range with hq | hq
    · rw [show paddedBinWord 4 (8 + q) = [true, false, true, true] by
          rw [hq, paddedBinWord_def]; decide,
        show paddedBinWord 4 (4 + q) = [false, true, true, true] by
          rw [hq, paddedBinWord_def]; decide,
        show [true, false, true, true] ++ rw_r = [true, false, true] ++ [true] ++ rw_r by rfl,
        show [false, true, true, true] ++ rw_r = [false, true, true] ++ [true] ++ rw_r by rfl,
        woc_as, woc_as, show woc ([true, false, true] ++ [true]) = 1 by decide,
        show woc ([false, true, true] ++ [true]) = 2 by decide]
      omega
    · rw [show paddedBinWord 4 (8 + q) = [true, true, false, false] by
          rw [hq, paddedBinWord_def]; decide,
        show paddedBinWord 4 (4 + q) = [true, false, false, false] by
          rw [hq, paddedBinWord_def]; decide,
        show [true, true, false, false] ++ rw_r = [true, true, false] ++ false :: rw_r by rfl,
        show [true, false, false, false] ++ rw_r = [true, false, false] ++ false :: rw_r by rfl,
        woc_f, woc_f, show woc [true, true, false] = 1 by decide,
        show woc [true, false, false] = 0 by decide]
      omega
  have hd_ge_34 : 3 * 2 ^ (L - 2) ≤ d :=
    three_mul_two_pow_le_of_ones (m := m) (by omega)
      ⟨[false, false] ++ u, by simpa [List.append_assoc] using hu⟩
  have hp_lt : 2 ^ (m - 1) + 2 < 2 ^ (L - 2) := by
    have hlt1 : 2 ^ (m - 1) ≤ 2 ^ (L - 3) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have h2 : 2 < 2 ^ (L - 3) := by
      calc (2 : ℕ) < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (L - 3) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hp2 : 2 ^ (L - 2) = 2 ^ (L - 3) * 2 := npow_split (L - 2) (L - 3) 1 (by omega)
    omega
  have h2m : 2 ^ (m - 1) = 2 ^ (m - 2) * 2 := npow_split (m - 1) (m - 2) 1 (by omega)
  refine lt_of_triple (m₁ := 1) (m₂ := 2 ^ (m - 2) + 1) (m₃ := 2 ^ (L - 2) + 2 ^ (m - 2) + 1)
    le_rfl (Nat.le_add_left 1 _) (Nat.le_add_left 1 _) (by omega) (by omega) (by omega) ?_
  rw [one_mul, hc_d, hc_kd, hc_sum]; omega

/-- **Proposition 3.11 (Case IIb)**: $(6 + 2 l, 1)$ is admissible for
$(1^{5 + 2 l} 0 0, 1 0 0 1^{5 + 2 l})$. -/
private lemma isAdmissiblePair_case_IIb (l : ℕ) :
    IsAdmissiblePair (List.replicate (5 + 2 * l) true ++ [false, false])
      ([true, false, false] ++ List.replicate (5 + 2 * l) true) (6 + 2 * l) 1 := by
  set m := 5 + 2 * l
  rw [show 6 + 2 * l = m + 1 by omega]
  set p := List.replicate m true ++ [false, false]
  set s := [true, false, false] ++ List.replicate m true
  have hp_len : p.length = m + 2 := by simp [p]
  have hs_len : s.length = m + 3 := by simp [s]
  have hp_head : p.head? = some true := by
    have hrep : List.replicate m true = true :: List.replicate (m - 1) true := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, List.replicate_succ]
    simp [p, hrep]
  have hs_last : s.getLast? = some true := by
    have hrep : List.replicate m true = List.replicate (m - 1) true ++ [true] := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, List.replicate_succ']
    rw [show s = ([true, false, false] ++ List.replicate (m - 1) true) ++ [true] by
        simp [s, hrep], List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have hp_val : binWordVal p = 2 ^ (m + 2) - 4 := by
    rw [binWordVal_append, binWordVal_replicate_true, show binWordVal [false, false] = 0 by simp]
    simp only [List.length_cons, List.length_nil, add_zero]
    have hp : 2 ^ (m + 2) = 2 ^ m * 4 := npow_split (m + 2) m 2 rfl
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hs_val : binWordVal s = 2 ^ (m + 2) + 2 ^ m - 1 := by
    rw [binWordVal_append, List.length_replicate, binWordVal_replicate_true,
      show binWordVal [true, false, false] = 4 by simp]
    have hp : 2 ^ (m + 2) = 2 ^ m * 4 := npow_split (m + 2) m 2 rfl
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hσ_eq : admissibleSuffixWord s 1 = s := by
    rw [admissibleSuffixWord_def, one_mul, paddedBinWord_binWordVal]
  set γw := [true, true, false] ++ List.replicate (m - 2) true ++ [false, true, false]
  have hγ_eq : admissibleSumWord p s (m + 1) 1 = γw := by
    refine binWordVal_inj_of_length_eq (by simp [γw, hp_len, hs_len]; omega) ?_
    rw [admissibleSumWord_def, binWordVal_paddedBinWord, hσ_eq, hp_val, hs_val, hp_len, hs_len,
      binWordVal_append3, binWordVal_replicate_true,
      show binWordVal [true, true, false] = 6 by simp,
      show binWordVal [false, true, false] = 2 by simp]
    simp only [List.length_replicate, List.length_cons, List.length_nil]
    have h1a : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h4m : 4 ≤ 2 ^ (m + 2) := le_two_pow_of (k := 2) (by norm_num) (by omega)
    have hsum_eq : 2 ^ (m + 2) - 4 + 2 ^ (m + 2 - (m + 1)) * (2 ^ (m + 2) + 2 ^ m - 1) =
        2 ^ (m - 2 + 3) * 6 + 2 ^ 3 * (2 ^ (m - 2) - 1) + 2 := by
      rw [show m + 2 - (m + 1) = 1 by omega, pow_one]
      zify [h1a, h4m, show 1 ≤ 2 ^ (m + 2) + 2 ^ m by omega]
      rw [zpow_split (m - 2 + 3) (m - 2) 3 (by omega), zpow_split (m + 2) (m - 2) 4 (by omega),
        zpow_split m (m - 2) 2 (by omega)]
      ring
    rw [hsum_eq, Nat.mod_eq_of_lt]
    have hp1 : 2 ^ (m - 2 + 3) = 2 ^ (m - 2) * 8 := npow_split (m - 2 + 3) (m - 2) 3 (by omega)
    have hp2 : 2 ^ (m + 3 + (m + 2) - (m + 1)) = 2 ^ (m - 2) * 64 :=
      npow_split (m + 3 + (m + 2) - (m + 1)) (m - 2) 6 (by omega)
    omega
  refine isAdmissiblePair_of_main_idea_of_ne hp_head hs_last (by omega)
    (fun h ↦ by have := congrArg List.length h; omega) (by omega) ⟨0, rfl⟩ ?_ ?_ ?_
  · left; simp [m]; omega
  · change (woc p + woc (admissibleSuffixWord s 1) + woc (admissibleSumWord p s (m + 1) 1)) % 2 = 1
    rw [hσ_eq, hγ_eq]
    have hc_p : woc p = m - 1 := by
      rw [show p = List.replicate m true ++ false :: [false] by simp [p], woc_f, woc_rt,
        show woc [false] = 0 by decide]; omega
    have hc_s : woc s = m - 1 := by
      rw [show s = [true] ++ false :: (false :: List.replicate m true) by simp [s],
        woc_f, woc_cf, woc_rt, show woc [true] = 0 by decide]; omega
    have hc_γ : woc γw = m - 2 := by
      rw [show γw = [true, true] ++ false ::
          (List.replicate (m - 2) true ++ false :: [true, false]) by simp [γw, List.append_assoc],
        woc_f, woc_f, woc_rt, show woc [true, true] = 1 by decide,
        show woc [true, false] = 0 by decide]
      omega
    rw [hc_p, hc_s, hc_γ]; omega
  · rw [hσ_eq, hp_val, hs_val, hp_len, hs_len,
      show m + 3 - 1 = m + 2 by omega, show m + 2 - (m + 1) = 1 by omega,
      show m + 3 + (m + 2) - (m + 1) - 1 = m + 3 by omega, pow_one]
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hlt_m : 2 ^ m - 1 < 2 ^ (m + 2) := by
      have := Nat.pow_lt_pow_right Nat.one_lt_two (show m < m + 2 by omega); omega
    rw [show 2 ^ (m + 2) + 2 ^ m - 1 = (2 ^ m - 1) + 2 ^ (m + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt_m]
    have hp1 : 2 ^ (m + 2) = 2 ^ m * 4 := npow_split (m + 2) m 2 rfl
    have hp2 : 2 ^ (m + 3) = 2 ^ m * 8 := npow_split (m + 3) m 3 rfl
    have h4 : 4 ≤ 2 ^ m := le_two_pow_of (k := 2) (by norm_num) (by omega)
    omega

/-- **Proposition 3.11 (Case VIIIa)**: $(7 + 2 l, 2^{6 + 2 l} - 1)$ is admissible for
$(1^{6 + 2 l} 0 0, 1 0 1^{6 + 2 l})$. -/
private lemma isAdmissiblePair_case_VIIIa (l : ℕ) :
    IsAdmissiblePair (List.replicate (6 + 2 * l) true ++ [false, false])
      ([true, false] ++ List.replicate (6 + 2 * l) true) (7 + 2 * l) (2 ^ (6 + 2 * l) - 1) := by
  set m := 6 + 2 * l
  rw [show 7 + 2 * l = m + 1 by omega, isAdmissiblePair_iff]
  refine ⟨by omega, by simp, ?_, fun d hd ↦ ?_⟩
  · have h2m : 2 ^ m = 2 ^ (m - 1) * 2 := npow_split m (m - 1) 1 (by omega)
    have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    exact ⟨2 ^ (m - 1) - 1, by omega⟩
  · obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := mem_binPrefixSuffixSet_iff.mp hd
    set L := binLength d
    have hL_def : (binExpansion d).length = L := length_binExpansion d
    have hu_len : u.length = L - (m + 2) := by
      have := congrArg List.length hu; simp [hL_def] at this; omega
    have hu_ge_m : m ≤ u.length := by
      by_contra! hlt
      have heq := hu.trans hw.symm
      have hlen_eq := congrArg List.length heq
      simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil] at hlen_eq
      have hidx := congrArg (·[m + 1]?) heq
      rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp),
        List.length_replicate, show m + 1 - m = 1 by omega, List.getElem?_cons_succ,
        List.getElem?_cons_zero, List.getElem?_append_right (by omega),
        List.getElem?_append_right (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate] at hidx
      exact Bool.false_ne_true (Option.some.inj hidx)
    have hL_ge : 2 * m + 2 ≤ L := by omega
    have hu_val_gt2 : 2 < binWordVal u := by
      have heq := hu.trans hw.symm
      have hlen_eq := congrArg List.length heq
      simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil] at hlen_eq
      have hwl : w.length = L - (m + 2) := by omega
      have hdrop : u.drop (u.length - m) = List.replicate m true := by
        have hd1 := congrArg (List.drop (L - m)) heq
        simp only [List.drop_append, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil] at hd1
        have h1 : (List.replicate m true).drop (L - m) = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        have h2 : ([false, false] : List Bool).drop (L - m - m) = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        have h3 : w.drop (L - m) = [] := List.drop_eq_nil_of_le (by omega)
        have h4 : ([true, false] : List Bool).drop (L - m - w.length) = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        rw [h1, h2, h3, h4, show L - m - (m + (0 + 1 + 1)) = u.length - m by omega,
          show L - m - w.length - (0 + 1 + 1) = 0 by omega] at hd1
        simpa using hd1
      have hv := congrArg binWordVal (List.take_append_drop (u.length - m) u)
      rw [hdrop, binWordVal_append, binWordVal_replicate_true] at hv
      have h64 : 64 ≤ 2 ^ m := le_two_pow_of (k := 6) (by norm_num) (by omega)
      omega
    have hd_pref : d = 2 ^ (L - (m + 2)) * (2 ^ (m + 2) - 4) + binWordVal u := by
      have hv := congrArg binWordVal hu
      rw [binWordVal_binExpansion, binWordVal_append3, hu_len, binWordVal_replicate_true,
        show binWordVal [false, false] = 0 by simp] at hv
      simp only [List.length_cons, List.length_nil, mul_zero, add_zero] at hv
      have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h4m : 4 ≤ 2 ^ (m + 2) := le_two_pow_of (k := 2) (by norm_num) (by omega)
      zify [h1m, h4m] at hv ⊢
      rw [zpow_split (0 + 1 + 1 + (L - (m + 2))) (L - (m + 2)) 2 (by omega)] at hv
      rw [zpow_split (m + 2) m 2 rfl]; linarith
    have hA1 : 2 * (2 ^ (L - (m + 1)) * (2 ^ m - 1) + 1) < d := by
      rw [hd_pref]
      have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h4m : 4 ≤ 2 ^ (m + 2) := le_two_pow_of (k := 2) (by norm_num) (by omega)
      zify [h1m, h4m]
      rw [zpow_split (L - (m + 1)) (L - (m + 2)) 1 (by omega), zpow_split (m + 2) m 2 rfl]
      linarith
    refine ⟨hA1, ?_⟩
    have hd_suf : d = 2 ^ (m + 2) * binWordVal w + (3 * 2 ^ m - 1) := by
      have hv := congrArg binWordVal hw
      rw [binWordVal_binExpansion, binWordVal_append, binWordVal_append, List.length_append,
        List.length_replicate, binWordVal_replicate_true,
        show binWordVal [true, false] = 2 by simp] at hv
      simp only [List.length_cons, List.length_nil] at hv
      rw [show 0 + 1 + 1 + m = m + 2 by omega] at hv
      have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    set Q := (2 ^ m - 1) * binWordVal w + (3 * 2 ^ (m - 2) - 1)
    have hjd_num : (2 ^ m - 1) * d = 2 ^ (m + 2) * Q + 1 := by
      rw [hd_suf]
      have h1a : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h1b : 1 ≤ 3 * 2 ^ (m - 2) := by have := @Nat.one_le_two_pow (m - 2); omega
      dsimp only [Q]
      zify [h1a, show 1 ≤ 3 * 2 ^ m by omega, h1b]
      rw [zpow_split (m + 2) (m - 2) 4 (by omega), zpow_split m (m - 2) 2 (by omega)]; ring
    have hjd : (2 ^ m - 1) * d =
        binWordVal (binExpansion Q ++ List.replicate (m + 1) false ++ [true]) := by
      rw [binWordVal_append3, binWordVal_replicate_false, mul_zero, add_zero,
        binWordVal_binExpansion, hjd_num, show binWordVal [true] = 1 by simp]
      simp only [List.length_replicate, List.length_cons, List.length_nil]
    have hsum : (2 ^ (L - (m + 1)) * (2 ^ m - 1) + 1) * d =
        binWordVal (binExpansion Q ++ [false] ++ List.replicate (m + 1) true ++
          (false :: u)) := by
      rw [binWordVal_append4, binWordVal_replicate_true, binWordVal_binExpansion,
        show binWordVal [false] = 0 by simp, mul_zero, add_zero, binWordVal_cons, Bool.toNat_false,
        mul_zero, zero_add]
      simp only [List.length_replicate, List.length_cons, List.length_nil, hu_len]
      rw [add_mul, one_mul, mul_assoc, hjd_num]
      conv_lhs => arg 2; rw [hd_pref]
      have h1a : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have h4m : 4 ≤ 2 ^ (m + 2) := le_two_pow_of (k := 2) (by norm_num) (by omega)
      zify [h1a, h4m]
      rw [zpow_split (0 + 1 + (m + 1) + (L - (m + 2) + 1)) (L - (m + 1)) (m + 2) (by omega),
        show L - (m + 2) + 1 = L - (m + 1) by omega,
        zpow_split (L - (m + 1)) (L - (m + 2)) 1 (by omega), zpow_split (m + 2) (m + 1) 1 rfl]
      ring
    have hc_d : patternCount [true, true] d = (m - 1) + woc u := by
      rw [pc_eq, ← hu, show List.replicate m true ++ [false, false] ++ u =
          List.replicate m true ++ false :: (false :: u) by simp, woc_f, woc_cf, woc_rt]
    have hc_jd : patternCount [true, true] ((2 ^ m - 1) * d) = woc (binExpansion Q) := by
      rw [hjd, pc_val, show binExpansion Q ++ List.replicate (m + 1) false ++ [true] =
          binExpansion Q ++ false :: (List.replicate m false ++ [true]) by
          simp [List.replicate_succ, List.append_assoc],
        woc_f, woc_rf, show woc [true] = 0 by decide]
      omega
    have hc_sum : patternCount [true, true] ((2 ^ (L - (m + 1)) * (2 ^ m - 1) + 1) * d) =
        woc (binExpansion Q) + m + woc u := by
      rw [hsum, pc_val, show binExpansion Q ++ [false] ++ List.replicate (m + 1) true ++
          (false :: u) = binExpansion Q ++ false :: (List.replicate (m + 1) true ++ false :: u) by
          simp [List.append_assoc], woc_f, woc_f, woc_rt]
      omega
    rw [hc_d, hc_jd, hc_sum]; omega

private lemma exists_leading_ones_decomp {w : List Bool} (hfalse : false ∈ w) :
    ∃ (a : ℕ) (u : List Bool), w = List.replicate a true ++ false :: u := by
  induction w with
  | nil => simp at hfalse
  | cons b w ih =>
    cases b
    · exact ⟨0, w, rfl⟩
    · obtain ⟨a, u, hu⟩ := ih (by simpa using hfalse)
      exact ⟨a + 1, u, by rw [List.replicate_succ, List.cons_append, hu]⟩

private lemma two_mul_monoProgLenFrom_lt_case_II_or_VIII {b : Bool} {l d : ℕ}
    (hd : d ∈ binPrefixSuffixSet (List.replicate 5 true)
      ([b, false] ++ List.replicate ((if b then 6 else 5) + 2 * l) true)) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  set m := (if b then 6 else 5) + 2 * l
  have hm5 : 5 ≤ m := by cases b <;> dsimp [m] <;> omega
  have hpar : (m + b.toNat) % 2 = 1 := by cases b <;> dsimp [m] <;> omega
  obtain ⟨hp5, hs_raw⟩ := mem_binPrefixSuffixSet_iff.mp hd
  have hs : b :: false :: List.replicate m true <:+ binExpansion d := by simpa [m] using hs_raw
  have hfalse : false ∈ binExpansion d := by obtain ⟨w, hw⟩ := hs; rw [← hw]; simp
  obtain ⟨a, u, hu⟩ := exists_leading_ones_decomp hfalse
  have ha5 : 5 ≤ a := by
    by_contra! hlt
    obtain ⟨v, hv⟩ := hp5
    have hidx := congrArg (·[a]?) (hu.symm.trans hv.symm)
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
      List.getElem?_cons_zero, List.getElem?_append_left (by simp; omega),
      List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate] at hidx
    exact Bool.false_ne_true (Option.some.inj hidx)
  have hpa0 : List.replicate a true ++ [false] <+: binExpansion d :=
    ⟨u, by simpa [List.append_assoc] using hu.symm⟩
  rcases lt_trichotomy a m with hlt | rfl | hgt
  · exact two_mul_monoProgLenFrom_lt_leading_ones_lt ha5 hlt hpa0 hs
  · cases u with
    | nil =>
      obtain ⟨w, hw⟩ := hs
      have := congrArg List.length (hu.symm.trans hw.symm)
      simp at this; omega
    | cons c u' =>
      cases c
      · have hp00 : List.replicate m true ++ [false, false] <+: binExpansion d :=
          ⟨u', by simpa [List.append_assoc] using hu.symm⟩
        cases b
        · have hm_eq : m = 5 + 2 * l := by dsimp [m]
          rw [hm_eq] at hp00 hs
          obtain ⟨w, hw⟩ := hs
          cases hw_rev : w.reverse with
          | nil =>
            have hw_nil : w = [] := List.reverse_eq_nil_iff.mp hw_rev
            rw [hw_nil, List.nil_append] at hw
            have hhead := head?_binExpansion_of_pos (binLength_pos_iff.mp (by
              rw [← length_binExpansion, ← hw]; simp))
            rw [← hw] at hhead; simp at hhead
          | cons e wr =>
            have hw_eq : w = wr.reverse ++ [e] := by
              simpa [List.reverse_reverse] using congrArg List.reverse hw_rev
            have hse : [e, false, false] ++ List.replicate (5 + 2 * l) true <:+ binExpansion d :=
              ⟨wr.reverse, by simpa [hw_eq, List.append_assoc] using hw⟩
            cases e
            · exact two_mul_monoProgLenFrom_lt_case_IIa
                (mem_binPrefixSuffixSet_iff.mpr ⟨hp00, hse⟩)
            · exact two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible
                ⟨6 + 2 * l, 1, isAdmissiblePair_case_IIb l⟩
                (mem_binPrefixSuffixSet_iff.mpr ⟨hp00, hse⟩)
        · have hm_eq : m = 6 + 2 * l := by dsimp [m]
          rw [hm_eq] at hp00 hs
          exact two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible
            ⟨7 + 2 * l, 2 ^ (6 + 2 * l) - 1, isAdmissiblePair_case_VIIIa l⟩
            (mem_binPrefixSuffixSet_iff.mpr ⟨hp00, by simpa using hs⟩)
      · exact two_mul_monoProgLenFrom_lt_leading_ones_eq_01 hm5 hpar
          ⟨u', by simpa [List.append_assoc] using hu.symm⟩ hs
  · exact two_mul_monoProgLenFrom_lt_leading_ones_gt hm5 hgt hpa0 hs

/-- **Proposition 3.11 (unlabeled, all 8 cases of $R$)**: for every $(p, s) \in R$, $l \ge 0$,
and $d \in D(p, s 1^{2 l})$, we have $2 A_{\mathbf{r}}(0, d) < d$. -/
theorem two_mul_monoProgLenFrom_lt_of_mem_remainingCasesR {ps : List Bool × List Bool}
    (hps : ps ∈ remainingCasesR) {l d : ℕ}
    (hd : d ∈ binPrefixSuffixSet ps.1 (ps.2 ++ List.replicate (2 * l) true)) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  simp only [remainingCasesR_def, List.mem_cons, List.not_mem_nil, or_false] at hps
  rcases hps with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_mul_monoProgLenFrom_lt_cases_I_VII (a := false) (m := 5 + 2 * l) (by omega)
      (by simp only [Bool.toNat_false]; omega)
      (by simpa only [List.append_assoc, List.replicate_append_replicate, List.cons_append,
        List.nil_append] using hd)
  · exact two_mul_monoProgLenFrom_lt_case_II_or_VIII (b := false) (l := l)
      (by simpa only [List.append_assoc, List.replicate_append_replicate, Bool.false_eq_true,
        ↓reduceIte, show [true, true, true, true, true] = List.replicate 5 true from rfl] using hd)
  · exact two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible
      ⟨4, 5, isAdmissiblePair_cases_III_to_VI (a := true) (m := 5 + 2 * l) (Or.inl rfl) (by omega)
        (by simp only [Bool.toNat_true]; omega)⟩
      (by simpa only [List.append_assoc, List.replicate_append_replicate, List.cons_append,
        List.nil_append] using hd)
  · exact two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible
      ⟨4, 5, isAdmissiblePair_cases_III_to_VI (a := true) (m := 5 + 2 * l) (Or.inr rfl) (by omega)
        (by simp only [Bool.toNat_true]; omega)⟩
      (by simpa only [List.append_assoc, List.replicate_append_replicate, List.cons_append,
        List.nil_append] using hd)
  · exact two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible
      ⟨4, 5, isAdmissiblePair_cases_III_to_VI (a := false) (m := 6 + 2 * l) (Or.inl rfl) (by omega)
        (by simp only [Bool.toNat_false]; omega)⟩
      (by simpa only [List.append_assoc, List.replicate_append_replicate, List.cons_append,
        List.nil_append] using hd)
  · exact two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible
      ⟨4, 5, isAdmissiblePair_cases_III_to_VI (a := false) (m := 6 + 2 * l) (Or.inr rfl) (by omega)
        (by simp only [Bool.toNat_false]; omega)⟩
      (by simpa only [List.append_assoc, List.replicate_append_replicate, List.cons_append,
        List.nil_append] using hd)
  · exact two_mul_monoProgLenFrom_lt_cases_I_VII (a := true) (m := 6 + 2 * l) (by omega)
      (by simp only [Bool.toNat_true]; omega)
      (by simpa only [List.append_assoc, List.replicate_append_replicate, List.cons_append,
        List.nil_append] using hd)
  · exact two_mul_monoProgLenFrom_lt_case_II_or_VIII (b := true) (l := l)
      (by simpa only [List.append_assoc, List.replicate_append_replicate, ↓reduceIte,
        show [true, true, true, true, true] = List.replicate 5 true from rfl] using hd)

/-! ### 5. Proposition 3.12, Errata Counterexamples, Theorem 1.4, and $L_{0, 11} = 1 / 2$ -/

private lemma monoProgLenFrom_rudinShapiro_zero_one :
    monoProgLenFrom TauCeti.rudinShapiro 0 1 = 3 := by
  refine (monoProgLenFrom_eq_natCast_iff (L := 3) (by omega)).mpr ⟨fun i hi ↦ ?_, ?_⟩
  · interval_cases i
    · rfl
    · rw [rs_eq_fast 3 _ (by omega), rs_eq_fast 3 _ (by omega)]; decide
    · rw [rs_eq_fast 3 _ (by omega), rs_eq_fast 3 _ (by omega)]; decide
  · rw [rs_eq_fast 3 _ (by omega), rs_eq_fast 3 _ (by omega)]; decide

private lemma monoProgLenFrom_rudinShapiro_zero_three :
    monoProgLenFrom TauCeti.rudinShapiro 0 3 = 1 := by
  refine (monoProgLenFrom_eq_natCast_iff (L := 1) le_rfl).mpr ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rfl
  · rw [rs_eq_fast 3 _ (by omega), rs_eq_fast 3 _ (by omega)]; decide

private lemma monoProgLenFrom_rudinShapiro_zero_two_pow_mul (a d : ℕ) :
    monoProgLenFrom TauCeti.rudinShapiro 0 (2 ^ a * d) =
      monoProgLenFrom TauCeti.rudinShapiro 0 d := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, monoProgLenFrom_rudinShapiro_zero_two_mul, ih]

/-- Direct evaluation $A_{\mathbf{r}}(0, 4) = 3$. -/
theorem monoProgLenFrom_rudinShapiro_zero_four :
    monoProgLenFrom TauCeti.rudinShapiro 0 4 = 3 := by
  rw [show (4 : ℕ) = 2 ^ 2 * 1 by norm_num, monoProgLenFrom_rudinShapiro_zero_two_pow_mul,
    monoProgLenFrom_rudinShapiro_zero_one]

/-- **Source erratum counterexample for Proposition 3.12 and Theorem 1.4(iii)**:
$d = 4 \ge 3$ is not in $\{2^k - 1 : k \ge 3 \text{ odd}\} \cup \{2^k + 1 : k \ge 2\} \cup \{39\}$,
yet $2 A_{\mathbf{r}}(0, 4) = 6 \not< 4$. -/
theorem not_two_mul_monoProgLenFrom_lt_four :
    (∀ k ≥ 3, Odd k → (4 : ℕ) ≠ 2 ^ k - 1) ∧
      (∀ k ≥ 2, (4 : ℕ) ≠ 2 ^ k + 1) ∧
      (4 : ℕ) ≠ 39 ∧
      ¬ (2 * monoProgLenFrom TauCeti.rudinShapiro 0 4 < (4 : ℕ∞)) := by
  refine ⟨fun k hk _ h ↦ ?_, fun k hk h ↦ ?_, by decide, ?_⟩
  · have : 8 ≤ 2 ^ k := le_two_pow_of (k := 3) (by norm_num) hk
    omega
  · have : 4 ≤ 2 ^ k := le_two_pow_of (k := 2) (by norm_num) hk
    omega
  · rw [monoProgLenFrom_rudinShapiro_zero_four]; decide

/-- **Source erratum counterexample for the literal $A_{\mathbf{r}}(d)$ typo in Proposition 3.12
(line 609)**: $d = 3$ is not in $\{2^k - 1 : k \ge 3 \text{ odd}\} \cup \{2^k + 1 : k \ge 2\} \cup
\{39\}$, yet $A_{\mathbf{r}}(3) \ge 4$, so $2 A_{\mathbf{r}}(3) \not< 3$. -/
theorem not_two_mul_monoProgLen_lt_three :
    (∀ k ≥ 3, Odd k → (3 : ℕ) ≠ 2 ^ k - 1) ∧
      (∀ k ≥ 2, (3 : ℕ) ≠ 2 ^ k + 1) ∧
      (3 : ℕ) ≠ 39 ∧
      ¬ (2 * monoProgLen TauCeti.rudinShapiro 3 < (3 : ℕ∞)) := by
  refine ⟨fun k hk _ h ↦ ?_, fun k hk h ↦ ?_, by decide, ?_⟩
  · have : 8 ≤ 2 ^ k := le_two_pow_of (k := 3) (by norm_num) hk
    omega
  · have : 4 ≤ 2 ^ k := le_two_pow_of (k := 2) (by norm_num) hk
    omega
  · have h4 : ((4 : ℕ) : ℕ∞) ≤ monoProgLenFrom TauCeti.rudinShapiro 1 3 := by
      rw [natCast_le_monoProgLenFrom_iff]
      intro i hi
      interval_cases i
      · rfl
      · rw [rs_eq_fast 5 _ (by omega), rs_eq_fast 5 _ (by omega)]; decide
      · rw [rs_eq_fast 5 _ (by omega), rs_eq_fast 5 _ (by omega)]; decide
      · rw [rs_eq_fast 5 _ (by omega), rs_eq_fast 5 _ (by omega)]; decide
    have hmul : (8 : ℕ∞) ≤ 2 * monoProgLen TauCeti.rudinShapiro 3 := by
      calc (8 : ℕ∞) = 2 * ((4 : ℕ) : ℕ∞) := by rfl
        _ ≤ 2 * monoProgLen TauCeti.rudinShapiro 3 :=
          mul_le_mul_right (h4.trans (monoProgLenFrom_le_monoProgLen _ 1 3)) 2
    exact not_lt_of_ge (le_trans (by decide : (3 : ℕ∞) ≤ 8) hmul)

private lemma two_mul_monoProgLenFrom_lt_of_odd_not_exceptional {d : ℕ} (hd3 : 3 ≤ d)
    (hodd : Odd d) (hsub : ¬ ∃ k ≥ 3, Odd k ∧ d = 2 ^ k - 1)
    (hadd : ¬ ∃ k ≥ 2, d = 2 ^ k + 1) (h39 : d ≠ 39) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  by_cases hD1 : d ∈ binPrefixSuffixSet [true, false, false] [false, false, true]
  · exact (two_mul_monoProgLenFrom_lt_of_mem_D100_001 hD1 fun k hk heq ↦
      hadd ⟨k, by omega, heq⟩).2.2
  · by_cases hD3 : d ∈ binPrefixSuffixSet (true :: List.replicate 5 false)
        [true, true, true, true, false, true]
    · exact two_mul_monoProgLenFrom_lt_of_mem_problematic3 hD3
    · by_cases hD2 : d ∈ binPrefixSuffixSet [true] (List.replicate 5 true)
      · by_cases hpow : ∃ k ≥ 5, d = 2 ^ k - 1
        · obtain ⟨k, hk5, rfl⟩ := hpow
          rcases Nat.even_or_odd k with heven | hk_odd
          · rw [monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_even (by omega) heven]
            have h32 : 32 ≤ 2 ^ k := le_two_pow_of (k := 5) (by norm_num) hk5
            exact mod_cast (by omega : 2 * 1 < 2 ^ k - 1)
          · exact absurd ⟨k, by omega, hk_odd, rfl⟩ hsub
        · by_cases hR : ∃ ps ∈ remainingCasesR, ∃ l : ℕ,
              d ∈ binPrefixSuffixSet ps.1 (ps.2 ++ List.replicate (2 * l) true)
          · obtain ⟨ps, hps, l, hdl⟩ := hR
            exact two_mul_monoProgLenFrom_lt_of_mem_remainingCasesR hps hdl
          · push Not at hpow hR
            exact two_mul_monoProgLenFrom_lt_of_application_two hD2 hpow hR
      · refine two_mul_monoProgLenFrom_lt_of_odd_application_one hodd hD1 hD2 hD3 ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨by omega, fun h5 ↦ hadd ⟨2, le_rfl, by omega⟩,
          fun h7 ↦ hsub ⟨3, le_rfl, ⟨1, rfl⟩, by omega⟩, h39⟩

private lemma two_mul_monoProgLenFrom_le_add_three_of_odd {d : ℕ} (hd3 : 3 ≤ d) (hodd : Odd d) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d ≤ ((d + 3 : ℕ) : ℕ∞) := by
  by_cases hsub : ∃ k ≥ 3, Odd k ∧ d = 2 ^ k - 1
  · obtain ⟨k, hk, hk_odd, rfl⟩ := hsub
    rw [two_mul_monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_odd hk hk_odd]
  · by_cases h39 : d = 39
    · subst h39; rw [two_mul_monoProgLenFrom_rudinShapiro_zero_thirty_nine]
    · by_cases hadd : ∃ k ≥ 2, d = 2 ^ k + 1
      · obtain ⟨k, hk, rfl⟩ := hadd
        rw [two_mul_monoProgLenFrom_rudinShapiro_zero_two_pow_add_one hk]
        exact mod_cast (by omega : 2 ^ k + 1 + 1 ≤ 2 ^ k + 1 + 3)
      · exact le_of_lt ((two_mul_monoProgLenFrom_lt_of_odd_not_exceptional hd3 hodd hsub hadd
          h39).trans (mod_cast (by omega : d < d + 3)))

/-- **Proposition 3.12 (sharp repair)**: for all integers $d \ge 3$ with $d \ne 4$ and
$d \notin \{2^k - 1 : k \ge 3 \text{ odd}\} \cup \{2^k + 1 : k \ge 2\} \cup \{39\}$, we have
$2 A_{\mathbf{r}}(0, d) < d$. -/
theorem two_mul_monoProgLenFrom_lt_of_not_exceptional {d : ℕ} (hd3 : 3 ≤ d) (hd4 : d ≠ 4)
    (hsub : ¬ ∃ k ≥ 3, Odd k ∧ d = 2 ^ k - 1) (hadd : ¬ ∃ k ≥ 2, d = 2 ^ k + 1) (h39 : d ≠ 39) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  obtain ⟨a, d', hd'_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : d ≠ 0)
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [pow_zero, one_mul] at hd3 hsub hadd h39 ⊢
    exact two_mul_monoProgLenFrom_lt_of_odd_not_exceptional hd3 hd'_odd hsub hadd h39
  · rw [monoProgLenFrom_rudinShapiro_zero_two_pow_mul]
    rcases eq_or_ne d' 1 with rfl | hd'1
    · rw [mul_one] at hd3 hd4 ⊢
      have ha3 : 3 ≤ a := by by_contra! hlt; interval_cases a <;> omega
      rw [monoProgLenFrom_rudinShapiro_zero_one]
      have h8 : 8 ≤ 2 ^ a := le_two_pow_of (k := 3) (by norm_num) ha3
      exact mod_cast (by omega : 2 * 3 < 2 ^ a)
    · have hd'3 : 3 ≤ d' := by obtain ⟨k, rfl⟩ := hd'_odd; omega
      have ha2 : 2 ≤ 2 ^ a := le_two_pow_of (k := 1) (by norm_num) (by omega)
      rcases eq_or_ne (2 ^ a * d') 6 with h6 | hne6
      · have hd'3_eq : d' = 3 := by nlinarith
        rw [h6, hd'3_eq, monoProgLenFrom_rudinShapiro_zero_three]; decide
      · have hle := two_mul_monoProgLenFrom_le_add_three_of_odd hd'3 hd'_odd
        have hlt : d' + 3 < 2 ^ a * d' := by
          rcases eq_or_lt_of_le hd'3 with rfl | hd'4
          · have ha2' : 2 ≤ a := by
              by_contra! hlt1; have ha1 : a = 1 := by omega
              subst ha1; norm_num at hne6
            have ha4 : 4 ≤ 2 ^ a := le_two_pow_of (k := 2) (by norm_num) ha2'
            omega
          · nlinarith
        exact lt_of_le_of_lt hle (mod_cast hlt)

/-- **Theorem 1.4 (, upper bound)**: for all $d \ge 3$,
$2 A_{\mathbf{r}}(0, d) \le d + 3$. -/
theorem two_mul_monoProgLenFrom_rudinShapiro_zero_le {d : ℕ} (hd : 3 ≤ d) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d ≤ ((d + 3 : ℕ) : ℕ∞) := by
  by_cases h4 : d = 4
  · subst h4; rw [monoProgLenFrom_rudinShapiro_zero_four]; decide
  · by_cases hsub : ∃ k ≥ 3, Odd k ∧ d = 2 ^ k - 1
    · obtain ⟨k, hk, hk_odd, rfl⟩ := hsub
      rw [two_mul_monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_odd hk hk_odd]
    · by_cases h39 : d = 39
      · subst h39; rw [two_mul_monoProgLenFrom_rudinShapiro_zero_thirty_nine]
      · by_cases hadd : ∃ k ≥ 2, d = 2 ^ k + 1
        · obtain ⟨k, hk, rfl⟩ := hadd
          rw [two_mul_monoProgLenFrom_rudinShapiro_zero_two_pow_add_one hk]
          exact mod_cast (by omega : 2 ^ k + 1 + 1 ≤ 2 ^ k + 1 + 3)
        · exact le_of_lt ((two_mul_monoProgLenFrom_lt_of_not_exceptional hd h4 hsub hadd
            h39).trans (mod_cast (by omega : d < d + 3)))

/-- **Theorem 1.4 (, part (i))**: for all $d \ge 3$,
$2 A_{\mathbf{r}}(0, d) = d + 3$ if and only if $d = 2^k - 1$ for some odd $k \ge 3$ or $d = 39$.
-/
theorem two_mul_monoProgLenFrom_rudinShapiro_zero_eq_add_three_iff {d : ℕ} (hd : 3 ≤ d) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d = ((d + 3 : ℕ) : ℕ∞) ↔
      (∃ k ≥ 3, Odd k ∧ d = 2 ^ k - 1) ∨ d = 39 := by
  constructor
  · intro heq; by_contra hnot; rw [not_or] at hnot; obtain ⟨hsub, h39⟩ := hnot
    by_cases h4 : d = 4
    · subst h4; rw [monoProgLenFrom_rudinShapiro_zero_four] at heq; exact absurd heq (by decide)
    · by_cases hadd : ∃ k ≥ 2, d = 2 ^ k + 1
      · obtain ⟨k, hk, rfl⟩ := hadd
        rw [two_mul_monoProgLenFrom_rudinShapiro_zero_two_pow_add_one hk] at heq
        have := Nat.cast_injective (R := ℕ∞) heq; omega
      · have hlt := two_mul_monoProgLenFrom_lt_of_not_exceptional hd h4 hsub hadd h39
        rw [heq] at hlt; exact not_lt_of_ge (mod_cast (by omega : d ≤ d + 3)) hlt
  · rintro (⟨k, hk, hk_odd, rfl⟩ | rfl)
    · exact two_mul_monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_odd hk hk_odd
    · exact two_mul_monoProgLenFrom_rudinShapiro_zero_thirty_nine

/-- **Theorem 1.4 (, part (ii))**: for all $d \ge 3$,
$2 A_{\mathbf{r}}(0, d) = d + 1$ if and only if $d = 2^k + 1$ for some $k \ge 2$. -/
theorem two_mul_monoProgLenFrom_rudinShapiro_zero_eq_add_one_iff {d : ℕ} (hd : 3 ≤ d) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d = ((d + 1 : ℕ) : ℕ∞) ↔
      ∃ k ≥ 2, d = 2 ^ k + 1 := by
  constructor
  · intro heq; by_contra hadd
    by_cases h4 : d = 4
    · subst h4; rw [monoProgLenFrom_rudinShapiro_zero_four] at heq; exact absurd heq (by decide)
    · by_cases hsub : ∃ k ≥ 3, Odd k ∧ d = 2 ^ k - 1
      · obtain ⟨k, hk, hk_odd, rfl⟩ := hsub
        rw [two_mul_monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_odd hk hk_odd] at heq
        have := Nat.cast_injective (R := ℕ∞) heq; omega
      · by_cases h39 : d = 39
        · subst h39; rw [two_mul_monoProgLenFrom_rudinShapiro_zero_thirty_nine] at heq
          exact absurd heq (by decide)
        · have hlt := two_mul_monoProgLenFrom_lt_of_not_exceptional hd h4 hsub hadd h39
          rw [heq] at hlt; exact not_lt_of_ge (mod_cast (by omega : d ≤ d + 1)) hlt
  · rintro ⟨k, hk, rfl⟩; exact two_mul_monoProgLenFrom_rudinShapiro_zero_two_pow_add_one hk

/-- **Theorem 1.4 (, full sharp statement)**: for all $d \ge 3$,
$2 A_{\mathbf{r}}(0, d) \le d + 3$, with parts (i), (ii), and the sharp $d \ne 4$ form of
part (iii). -/
theorem main1_rudinShapiro_zero {d : ℕ} (hd : 3 ≤ d) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d ≤ ((d + 3 : ℕ) : ℕ∞) ∧
      (2 * monoProgLenFrom TauCeti.rudinShapiro 0 d = ((d + 3 : ℕ) : ℕ∞) ↔
        (∃ k ≥ 3, Odd k ∧ d = 2 ^ k - 1) ∨ d = 39) ∧
      (2 * monoProgLenFrom TauCeti.rudinShapiro 0 d = ((d + 1 : ℕ) : ℕ∞) ↔
        ∃ k ≥ 2, d = 2 ^ k + 1) ∧
      (d ≠ 4 → ¬ ((∃ k ≥ 3, Odd k ∧ d = 2 ^ k - 1) ∨ d = 39) →
        ¬ (∃ k ≥ 2, d = 2 ^ k + 1) →
        2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞)) :=
  ⟨two_mul_monoProgLenFrom_rudinShapiro_zero_le hd,
    two_mul_monoProgLenFrom_rudinShapiro_zero_eq_add_three_iff hd,
    two_mul_monoProgLenFrom_rudinShapiro_zero_eq_add_one_iff hd,
    fun h4 h1 h2 ↦ two_mul_monoProgLenFrom_lt_of_not_exceptional hd h4
      (fun h ↦ h1 (Or.inl h)) h2 (fun h ↦ h1 (Or.inr h))⟩

/-- **Theorem 1.4 (, `patternProgLenFrom` alias)**: statement of Theorem 1.4
expressed via `patternProgLenFrom [true, true] 0 d`. -/
theorem main1_patternProgLenFrom_zero {d : ℕ} (hd : 3 ≤ d) :
    2 * patternProgLenFrom [true, true] 0 d ≤ ((d + 3 : ℕ) : ℕ∞) ∧
      (2 * patternProgLenFrom [true, true] 0 d = ((d + 3 : ℕ) : ℕ∞) ↔
        (∃ k ≥ 3, Odd k ∧ d = 2 ^ k - 1) ∨ d = 39) ∧
      (2 * patternProgLenFrom [true, true] 0 d = ((d + 1 : ℕ) : ℕ∞) ↔
        ∃ k ≥ 2, d = 2 ^ k + 1) ∧
      (d ≠ 4 → ¬ ((∃ k ≥ 3, Odd k ∧ d = 2 ^ k - 1) ∨ d = 39) →
        ¬ (∃ k ≥ 2, d = 2 ^ k + 1) →
        2 * patternProgLenFrom [true, true] 0 d < (d : ℕ∞)) := by
  simpa only [patternProgLenFrom_pair_true] using main1_rudinShapiro_zero hd

/-- **Section 6 (`L_{0, 11} = 1 / 2`)**: the asymptotic upper limit
$L_{0, 11} = \limsup_{d \to \infty} A_{11}(0, d) / d$ equals $1 / 2$ in `ℝ≥0∞`. -/
theorem limsupProgRatioFromZero_pair_true :
    limsupProgRatioFromZero [true, true] = 1 / 2 := by
  rw [limsupProgRatioFromZero_def]
  set f : ℕ → ℝ≥0∞ := fun d ↦
    ENat.toENNReal (patternProgLenFrom [true, true] 0 d) / (d : ℝ≥0∞)
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / (2 * (ε : ℝ)))
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop (max 3 N)] with d hd
    have hd3 : 3 ≤ d := (le_max_left 3 N).trans hd
    have hdN : N ≤ d := (le_max_right 3 N).trans hd
    have hd_ne : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
    have h2le : 2 * ENat.toENNReal (patternProgLenFrom [true, true] 0 d) ≤ (d : ℝ≥0∞) + 3 := by
      have h := two_mul_monoProgLenFrom_rudinShapiro_zero_le hd3
      rw [← patternProgLenFrom_pair_true] at h
      simpa [map_mul, Nat.cast_add] using ENat.toENNReal_le.mpr h
    have h3le : (3 : ℝ≥0∞) ≤ 2 * (ε : ℝ≥0∞) * (d : ℝ≥0∞) := by
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hreal : (3 : ℝ) ≤ 2 * (ε : ℝ) * (d : ℝ) := by
        have h1 : (3 : ℝ) < 2 * (ε : ℝ) * (N : ℝ) := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (ε : ℝ))).mp hN
          linarith
        have h2 : (N : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hdN
        nlinarith
      have hnn : (3 : NNReal) ≤ 2 * ε * (d : NNReal) := by exact_mod_cast hreal
      exact_mod_cast hnn
    have hmul : 2 * ENat.toENNReal (patternProgLenFrom [true, true] 0 d) ≤
        2 * ((1 / 2 + (ε : ℝ≥0∞)) * (d : ℝ≥0∞)) := by
      have h2half : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
        rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      have hrhs : 2 * ((1 / 2 + (ε : ℝ≥0∞)) * (d : ℝ≥0∞)) =
          (d : ℝ≥0∞) + 2 * (ε : ℝ≥0∞) * (d : ℝ≥0∞) := by
        rw [add_mul, mul_add, ← mul_assoc, h2half, one_mul, ← mul_assoc]
      rw [hrhs]
      exact h2le.trans (add_le_add le_rfl h3le)
    dsimp only [f]
    rw [ENNReal.div_le_iff_le_mul (Or.inl hd_ne) (Or.inl hd_top)]
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hmul
  · refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 ^ (N + 2) + 1, by have := Nat.lt_two_pow_self (n := N + 2); omega, ?_⟩
    dsimp only [f]
    rw [patternProgLenFrom_pair_true,
      monoProgLenFrom_rudinShapiro_zero_two_pow_add_one (by omega : 2 ≤ N + 2), ENat.toENNReal_coe]
    have hne : ((2 ^ (N + 2) + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have htop : ((2 ^ (N + 2) + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl htop), one_div,
      ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
    have hp : 2 ^ (N + 2) = 2 ^ (N + 1) * 2 := npow_split (N + 2) (N + 1) 1 rfl
    have hle : 2 ^ (N + 2) + 1 ≤ 2 * (2 ^ (N + 2 - 1) + 1) := by
      rw [show N + 2 - 1 = N + 1 by omega]; omega
    exact_mod_cast hle

end Papers.arxiv_2204_05287
