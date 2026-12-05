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

public import Papers.arxiv_2204_05287.Defs

import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Monochromatic Progressions from Zero in Thue–Morse and $L_{0, 1} = 1$ (`arxiv-2204.05287`)

Complete self-contained formalization under standard Lean axioms of the Morgenbesser–Shallit–Stoll
theorem for monochromatic arithmetic progressions starting at $0$ in the
Thue–Morse sequence `TauCeti.thueMorse` (`patternWord [true]`), together with its verified source
erratum at $d \in \{1, 2\}$ and the asymptotic upper limit $L_{0, 1} = 1$, for Bartosz Sobolewski,
*On monochromatic arithmetic progressions in binary words associated with pattern sequences*
(`arXiv:2204.05287v2`).

## Main declarations
- `Papers.arxiv_2204_05287.not_exists_thueMorse_mul_true_digitSum_eq_three_one`,
  `Papers.arxiv_2204_05287.not_exists_thueMorse_mul_true_digitSum_eq_three_two`,
  `Papers.arxiv_2204_05287.exists_thueMorse_mul_true_digitSum_le_three`.
- `Papers.arxiv_2204_05287.monoProgLenFrom_thueMorse_zero_le`,
  `Papers.arxiv_2204_05287.monoProgLenFrom_thueMorse_zero_eq_add_four_iff`,
  `Papers.arxiv_2204_05287.monoProgLenFrom_thueMorse_zero_ne_add_three`,
  `Papers.arxiv_2204_05287.monoProgLenFrom_thueMorse_zero_ne_add_two`,
  `Papers.arxiv_2204_05287.monoProgLenFrom_thueMorse_zero_eq_add_one_iff`,
  `Papers.arxiv_2204_05287.monoProgLenFrom_thueMorse_zero_eq_self_iff`.
- `Papers.arxiv_2204_05287.mss11_thueMorse_zero`,
  `Papers.arxiv_2204_05287.mss11_patternProgLenFrom_zero`.
- `Papers.arxiv_2204_05287.limsupProgRatioFromZero_singleton_true`.

## Source correspondence
Corresponds to `Monochromatic_arithmetic_progressions.tex`:
-  (, lines 75–86):
  `monoProgLenFrom_thueMorse_zero_le`, `monoProgLenFrom_thueMorse_zero_eq_add_four_iff`,
  `monoProgLenFrom_thueMorse_zero_ne_add_three`, `monoProgLenFrom_thueMorse_zero_ne_add_two`,
  `monoProgLenFrom_thueMorse_zero_eq_add_one_iff`, `monoProgLenFrom_thueMorse_zero_eq_self_iff`,
  `exists_thueMorse_mul_true_digitSum_le_three`, `mss11_thueMorse_zero`,
  `mss11_patternProgLenFrom_zero`.
-  (Section 6, line 1143, $L_{0, 1} = 1$):
  `limsupProgRatioFromZero_singleton_true`.

## Formalization Notes
In `arXiv:2204.05287v2`, Theorem 1.1 (, line 85) states that for every
$d \in \mathbb{N}_+$ there exists $n \le d + 4$ such that $t_{d n} = 1$ and $s_2(n) = 3$. This
fails at $d = 1$ ($d + 4 = 5$) and $d = 2$ ($d + 4 = 6$), because every $n \le 6$ satisfies
$s_2(n) \le 2$ (proved in `not_exists_thueMorse_mul_true_digitSum_eq_three_one` and
`not_exists_thueMorse_mul_true_digitSum_eq_three_two`). The sharp condition $s_2(n) \le 3$
(matching Morgenbesser–Shallit–Stoll 2011) holds for all $d \ge 1$ and is proved in
`exists_thueMorse_mul_true_digitSum_le_three`. -/

public section
open scoped ENNReal
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Binary Digit Sum Identities and Overlap-Carry Criterion -/

private lemma npow_split (a b c : ℕ) (h : a = b + c) : 2 ^ a = 2 ^ b * 2 ^ c := by
  rw [h, pow_add]

private lemma le_two_pow_of {k m B : ℕ} (hB : B ≤ 2 ^ k) (hkm : k ≤ m) : B ≤ 2 ^ m :=
  hB.trans (Nat.pow_le_pow_right Nat.zero_lt_two hkm)

private lemma digitSum_two_mul (n : ℕ) : (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [show 2 * n = 0 + 2 * n by omega,
      Nat.digits_add 2 Nat.one_lt_two 0 n Nat.zero_lt_two (Or.inr hn)]
    simp

private lemma digitSum_two_mul_add_one (n : ℕ) :
    (Nat.digits 2 (2 * n + 1)).sum = (Nat.digits 2 n).sum + 1 := by
  rw [show 2 * n + 1 = 1 + 2 * n by omega,
    Nat.digits_add 2 Nat.one_lt_two 1 n Nat.one_lt_two (Or.inl one_ne_zero)]
  simp [add_comm]

private lemma digitSum_two_pow_mul_add {k x : ℕ} (hx : x < 2 ^ k) (y : ℕ) :
    (Nat.digits 2 (2 ^ k * y + x)).sum = (Nat.digits 2 y).sum + (Nat.digits 2 x).sum := by
  induction k generalizing x with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    simp
  | succ k ih =>
    have hq : x / 2 < 2 ^ k := by rw [pow_succ] at hx; omega
    have hdiv := Nat.div_add_mod x 2
    rcases Nat.mod_two_eq_zero_or_one x with hm | hm
    · rw [show 2 ^ (k + 1) * y + x = 2 * (2 ^ k * y + x / 2) by rw [pow_succ', mul_assoc]; omega,
        digitSum_two_mul, ih hq]
      conv_rhs => rw [show x = 2 * (x / 2) by omega, digitSum_two_mul]
    · rw [show 2 ^ (k + 1) * y + x = 2 * (2 ^ k * y + x / 2) + 1 by
          rw [pow_succ', mul_assoc]; omega,
        digitSum_two_mul_add_one, ih hq]
      conv_rhs => rw [show x = 2 * (x / 2) + 1 by omega, digitSum_two_mul_add_one]
      omega

private lemma digitSum_two_pow (k : ℕ) : (Nat.digits 2 (2 ^ k)).sum = 1 := by
  simpa using digitSum_two_pow_mul_add (k := k) (x := 0) (by positivity) 1

private lemma digitSum_two_pow_sub_one_sub {k x : ℕ} (hx : x < 2 ^ k) :
    (Nat.digits 2 (2 ^ k - 1 - x)).sum + (Nat.digits 2 x).sum = k := by
  induction k generalizing x with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    simp
  | succ k ih =>
    have hq : x / 2 < 2 ^ k := by rw [pow_succ] at hx; omega
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hdiv := Nat.div_add_mod x 2
    rcases Nat.mod_two_eq_zero_or_one x with hm | hm
    · rw [show 2 ^ (k + 1) - 1 - x = 2 * (2 ^ k - 1 - x / 2) + 1 by rw [pow_succ']; omega,
        digitSum_two_mul_add_one]
      conv_lhs => arg 2; rw [show x = 2 * (x / 2) by omega, digitSum_two_mul]
      have := ih hq; omega
    · rw [show 2 ^ (k + 1) - 1 - x = 2 * (2 ^ k - 1 - x / 2) by rw [pow_succ']; omega,
        digitSum_two_mul]
      conv_lhs => arg 2; rw [show x = 2 * (x / 2) + 1 by omega, digitSum_two_mul_add_one]
      have := ih hq; omega

private lemma digitSum_two_pow_sub {k c : ℕ} (hc : 1 ≤ c) (hlt : c ≤ 2 ^ k) :
    (Nat.digits 2 (2 ^ k - c)).sum + (Nat.digits 2 (c - 1)).sum = k := by
  have h := digitSum_two_pow_sub_one_sub (k := k) (x := c - 1) (by omega)
  rwa [show 2 ^ k - 1 - (c - 1) = 2 ^ k - c by omega] at h

private lemma digitSum_two_pow_sub_one (k : ℕ) : (Nat.digits 2 (2 ^ k - 1)).sum = k := by
  simpa using digitSum_two_pow_sub_one_sub (k := k) (x := 0) (by positivity)

private lemma digitSum_two_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.digits 2 (2 ^ k + 1)).sum = 2 := by
  have h1 : 1 < 2 ^ k := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right Nat.zero_lt_two hk)
  simpa using digitSum_two_pow_mul_add (k := k) (x := 1) h1 1

/-- Master overlap-carry witness criterion: if `d ∈ D(p, s)` and `(i, j)` satisfies the
non-overflow and odd carry-parity conditions with `s_2(j) ≤ 2` and `2^(ℓ - i) * j + 1 < d`, then
at least one of `m ∈ {1, j, 2^(ℓ - i) * j + 1}` satisfies `1 ≤ m < d`, `t_{m * d} = true`, and
`s_2(m) ≤ 3`. -/
private lemma exists_witness_of_overlap {d : ℕ} {p s : List Bool} {i j : ℕ}
    (hp : p <+: binExpansion d) (hs : s <:+ binExpansion d)
    (hi_le : i ≤ p.length) (hi_lt : i < binLength d)
    (hj_pos : 1 ≤ j) (hj_s2 : (Nat.digits 2 j).sum ≤ 2)
    (hn_lt : 2 ^ (binLength d - i) * j + 1 < d)
    (hno_ov : 2 ^ (p.length - i) * ((j * binWordVal s) % 2 ^ s.length) + binWordVal p <
      2 ^ (s.length + (p.length - i)))
    (hpar : ((Nat.digits 2 (binWordVal p)).sum +
      (Nat.digits 2 ((j * binWordVal s) % 2 ^ s.length)).sum +
      (Nat.digits 2 (2 ^ (p.length - i) * ((j * binWordVal s) % 2 ^ s.length) +
        binWordVal p)).sum) % 2 = 1) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  set L := binLength d; set P := binWordVal p; set S := binWordVal s
  set σ := (j * S) % 2 ^ s.length; set M := 2 ^ (p.length - i) * σ + P
  obtain ⟨u, hu⟩ := hp
  have hu_len : u.length = L - p.length := by
    have := congrArg List.length hu; simp [length_binExpansion] at this; omega
  have hp_le_L : p.length ≤ L := by
    have := congrArg List.length hu; simp [length_binExpansion] at this; omega
  have hd_pref : d = 2 ^ (L - p.length) * P + binWordVal u := by
    have := congrArg binWordVal hu
    rw [binWordVal_binExpansion, binWordVal_append, hu_len] at this; exact this.symm
  have hu_lt : binWordVal u < 2 ^ (L - p.length) := by rw [← hu_len]; exact binWordVal_lt_two_pow u
  obtain ⟨w, hw⟩ := hs
  have hd_suf : d = 2 ^ s.length * binWordVal w + S := by
    have := congrArg binWordVal hw; rw [binWordVal_binExpansion, binWordVal_append] at this
    exact this.symm
  set Q := j * binWordVal w + (j * S) / 2 ^ s.length
  have hjd : j * d = 2 ^ s.length * Q + σ := by
    have hdiv := Nat.div_add_mod (j * S) (2 ^ s.length); dsimp only [Q, σ]; rw [hd_suf]; linarith
  have hσ_lt : σ < 2 ^ s.length := Nat.mod_lt _ (by positivity)
  set n := 2 ^ (L - i) * j + 1
  have hnd : n * d = 2 ^ (L - p.length) * (2 ^ (s.length + (p.length - i)) * Q + M) +
      binWordVal u := by
    have hexp1 : 2 ^ (L - i) = 2 ^ (L - p.length) * 2 ^ (p.length - i) :=
      npow_split (L - i) (L - p.length) (p.length - i) (by omega)
    have hexp2 : 2 ^ (s.length + (p.length - i)) = 2 ^ s.length * 2 ^ (p.length - i) :=
      pow_add 2 s.length (p.length - i)
    dsimp only [n, M]; rw [add_mul, one_mul, mul_assoc, hjd]
    conv_lhs => arg 2; rw [hd_pref]
    rw [hexp1, hexp2]; ring
  have hs2_d : (Nat.digits 2 d).sum = (Nat.digits 2 P).sum + (Nat.digits 2 (binWordVal u)).sum := by
    rw [hd_pref, digitSum_two_pow_mul_add hu_lt]
  have hs2_jd : (Nat.digits 2 (j * d)).sum = (Nat.digits 2 Q).sum + (Nat.digits 2 σ).sum := by
    rw [hjd, digitSum_two_pow_mul_add hσ_lt]
  have hs2_nd : (Nat.digits 2 (n * d)).sum =
      (Nat.digits 2 Q).sum + (Nat.digits 2 M).sum + (Nat.digits 2 (binWordVal u)).sum := by
    rw [hnd, digitSum_two_pow_mul_add hu_lt, digitSum_two_pow_mul_add hno_ov]
  have hsum_odd : ((Nat.digits 2 d).sum + (Nat.digits 2 (j * d)).sum +
      (Nat.digits 2 (n * d)).sum) % 2 = 1 := by rw [hs2_d, hs2_jd, hs2_nd]; omega
  by_cases h1 : (Nat.digits 2 d).sum % 2 = 1
  · refine ⟨1, le_rfl, by omega, ?_, by decide⟩
    rw [one_mul, thueMorse_def]; exact decide_eq_true h1
  · by_cases h2 : (Nat.digits 2 (j * d)).sum % 2 = 1
    · have hj_lt : j < d := by
        have : j ≤ 2 ^ (L - i) * j := Nat.le_mul_of_pos_left j Nat.one_le_two_pow; omega
      refine ⟨j, hj_pos, hj_lt, ?_, by omega⟩
      rw [thueMorse_def]; exact decide_eq_true h2
    · have h3 : (Nat.digits 2 (n * d)).sum % 2 = 1 := by omega
      have h1_lt : 1 < 2 ^ (L - i) :=
        lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      have hn_s2 : (Nat.digits 2 n).sum ≤ 3 := by
        dsimp only [n]
        rw [digitSum_two_pow_mul_add h1_lt, show (Nat.digits 2 1).sum = 1 by decide]; omega
      refine ⟨n, by omega, hn_lt, ?_, hn_s2⟩
      rw [thueMorse_def]; exact decide_eq_true h3

/-- Specialization of `exists_witness_of_overlap` when `i = p.length < binLength d` and
`j < binWordVal p`. -/
private lemma exists_witness_of_overlap_eq {d : ℕ} {p s : List Bool} {j : ℕ}
    (hp : p <+: binExpansion d) (hs : s <:+ binExpansion d) (hp_lt : p.length < binLength d)
    (hj_pos : 1 ≤ j) (hj_s2 : (Nat.digits 2 j).sum ≤ 2) (hj_lt_P : j < binWordVal p)
    (hno_ov : (j * binWordVal s) % 2 ^ s.length + binWordVal p < 2 ^ s.length)
    (hpar : ((Nat.digits 2 (binWordVal p)).sum +
      (Nat.digits 2 ((j * binWordVal s) % 2 ^ s.length)).sum +
      (Nat.digits 2 ((j * binWordVal s) % 2 ^ s.length + binWordVal p)).sum) % 2 = 1) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  obtain ⟨u, hu⟩ := hp
  have hu_len : u.length = binLength d - p.length := by
    have := congrArg List.length hu; simp [length_binExpansion] at this; omega
  have hd_pref : d = 2 ^ (binLength d - p.length) * binWordVal p + binWordVal u := by
    have := congrArg binWordVal hu
    rw [binWordVal_binExpansion, binWordVal_append, hu_len] at this; exact this.symm
  have h2pow : 2 ≤ 2 ^ (binLength d - p.length) :=
    le_two_pow_of (k := 1) (by norm_num) (by omega)
  have hn_lt : 2 ^ (binLength d - p.length) * j + 1 < d := by
    have hmul : 2 ^ (binLength d - p.length) * (j + 1) ≤
        2 ^ (binLength d - p.length) * binWordVal p := Nat.mul_le_mul_left _ hj_lt_P
    rw [mul_add, mul_one] at hmul; omega
  exact exists_witness_of_overlap ⟨u, hu⟩ hs le_rfl hp_lt hj_pos hj_s2 hn_lt
    (by simpa using hno_ov) (by simpa using hpar)

/-! ### 2. Prefix-Suffix Tree Verifier for $a = 2, b = 2$ ($d \in D(110, 011)$) -/

private def fastDigitSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + fastDigitSum k (n / 2)

private lemma fastDigitSum_eq_digitSum (k n : ℕ) (hn : n < 2 ^ k) :
    fastDigitSum k n = (Nat.digits 2 n).sum := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using hn
    rfl
  | succ k ih =>
    have hq : n / 2 < 2 ^ k := by rw [pow_succ] at hn; omega
    have hdiv := Nat.div_add_mod n 2
    rw [fastDigitSum, ih (n / 2) hq]
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · conv_rhs => rw [show n = 2 * (n / 2) by omega, digitSum_two_mul]
      omega
    · conv_rhs => rw [show n = 2 * (n / 2) + 1 by omega, digitSum_two_mul_add_one]
      omega

private def fastBinVal (w : List Bool) : ℕ := w.foldl (fun acc b ↦ 2 * acc + b.toNat) 0

private lemma fastBinVal_eq (w : List Bool) : fastBinVal w = binWordVal w :=
  (binWordVal_def w).symm

private inductive TmTree
  | leaf (i j : ℕ)
  | splitP (t0 t1 : TmTree)
  | splitS (t0 t1 : TmTree)

private def checkTmLeaf (p s : List Bool) (i j : ℕ) : Bool :=
  let lp := p.length
  let ls := s.length
  let P := fastBinVal p
  let S := fastBinVal s
  let σ := (j * S) % 2 ^ ls
  let M := 2 ^ (lp - i) * σ + P
  let fuel := ls + lp + 4
  decide (1 ≤ i) && decide (i ≤ lp) && decide (1 ≤ j) && decide (j < 2 ^ fuel) &&
    decide (fastDigitSum fuel j ≤ 2) && decide (2 ^ (lp - i) * j < P) &&
    decide (M < 2 ^ (ls + (lp - i))) &&
    decide ((fastDigitSum fuel P + fastDigitSum fuel σ + fastDigitSum fuel M) % 2 = 1)

private def checkTmTree : List Bool → List Bool → TmTree → Bool
  | p, s, TmTree.leaf i j => checkTmLeaf p s i j
  | p, s, TmTree.splitP t0 t1 =>
      decide (p.length ≤ 4) && checkTmTree (p ++ [false]) s t0 && checkTmTree (p ++ [true]) s t1
  | p, s, TmTree.splitS t0 t1 =>
      decide (s.length ≤ 5) && checkTmTree p (false :: s) t0 && checkTmTree p (true :: s) t1

/-- 10-leaf prefix-suffix certificate tree covering all `d ∈ D(110, 011)` with `binLength d ≥ 6`. -/
private def tmTreeA2B2 : TmTree :=
  TmTree.splitS
    (TmTree.splitS
      (TmTree.leaf 3 5)
      (TmTree.splitP
        (TmTree.leaf 4 9)
        (TmTree.splitS (TmTree.leaf 4 1) (TmTree.leaf 4 3))))
    (TmTree.splitP
      (TmTree.splitS
        (TmTree.leaf 3 1)
        (TmTree.splitP
          (TmTree.splitS (TmTree.leaf 5 3) (TmTree.leaf 5 9))
          (TmTree.splitS (TmTree.leaf 5 5) (TmTree.leaf 5 9))))
      (TmTree.leaf 4 3))

private lemma checkTmTree_a2b2 :
    checkTmTree [true, true, false] [false, true, true] tmTreeA2B2 = true := by decide

private lemma exists_prefix_snoc_of_lt {p w : List Bool} (hp : p <+: w)
    (hlt : p.length < w.length) : ∃ b : Bool, p ++ [b] <+: w := by
  obtain ⟨u, rfl⟩ := hp
  cases u with | nil => simp at hlt | cons b u' => exact ⟨b, u', by simp⟩

private lemma exists_suffix_cons_of_lt {s w : List Bool} (hs : s <:+ w)
    (hlt : s.length < w.length) : ∃ b : Bool, b :: s <:+ w := by
  obtain ⟨u, rfl⟩ := hs
  cases hu : u.reverse with
  | nil => have : u = [] := List.reverse_eq_nil_iff.mp hu; subst this; simp at hlt
  | cons b ur =>
    have hu_eq : u = ur.reverse ++ [b] := by
      simpa [List.reverse_reverse] using congrArg List.reverse hu
    exact ⟨b, ur.reverse, by rw [hu_eq, List.append_assoc]; rfl⟩

private lemma exists_witness_of_checkTmTree :
    ∀ (t : TmTree) (p s : List Bool), checkTmTree p s t = true →
      ∀ {d : ℕ}, 6 ≤ binLength d → p.length < binLength d →
        p <+: binExpansion d → s <:+ binExpansion d →
        ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3
  | TmTree.leaf i j, p, s, hchk, d, _, hp_lt, hp, hs => by
    simp only [checkTmTree, checkTmLeaf, fastBinVal_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hi1, hi_le⟩, hj1⟩, hj_ltf⟩, hj_s2⟩, hjp⟩, hno_ov⟩, hpar⟩
    set fuel := s.length + p.length + 4
    have hP_lt : binWordVal p < 2 ^ fuel :=
      (binWordVal_lt_two_pow p).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    have hσ_lt : (j * binWordVal s) % 2 ^ s.length < 2 ^ fuel :=
      (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    have hM_lt : 2 ^ (p.length - i) * ((j * binWordVal s) % 2 ^ s.length) + binWordVal p <
        2 ^ fuel :=
      hno_ov.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    rw [fastDigitSum_eq_digitSum fuel j hj_ltf] at hj_s2
    rw [fastDigitSum_eq_digitSum fuel _ hP_lt, fastDigitSum_eq_digitSum fuel _ hσ_lt,
      fastDigitSum_eq_digitSum fuel _ hM_lt] at hpar
    obtain ⟨u, hu⟩ := hp
    have hu_len : u.length = binLength d - p.length := by
      have := congrArg List.length hu; simp [length_binExpansion] at this; omega
    have hd_pref : d = 2 ^ (binLength d - p.length) * binWordVal p + binWordVal u := by
      have := congrArg binWordVal hu
      rw [binWordVal_binExpansion, binWordVal_append, hu_len] at this; exact this.symm
    have h2pow : 2 ≤ 2 ^ (binLength d - p.length) :=
      le_two_pow_of (k := 1) (by norm_num) (by omega)
    have hn_lt : 2 ^ (binLength d - i) * j + 1 < d := by
      have hexp : 2 ^ (binLength d - i) =
          2 ^ (binLength d - p.length) * 2 ^ (p.length - i) :=
        npow_split (binLength d - i) (binLength d - p.length) (p.length - i) (by omega)
      have hmul : 2 ^ (binLength d - p.length) * (2 ^ (p.length - i) * j + 1) ≤
          2 ^ (binLength d - p.length) * binWordVal p := Nat.mul_le_mul_left _ hjp
      rw [hexp, mul_assoc]; rw [mul_add, mul_one] at hmul; omega
    exact exists_witness_of_overlap ⟨u, hu⟩ hs hi_le (by omega) hj1 hj_s2 hn_lt hno_ov hpar
  | TmTree.splitP t0 t1, p, s, hchk, d, hL6, hp_lt, hp, hs => by
    simp only [checkTmTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hp4, h0⟩, h1⟩
    obtain ⟨b, hb⟩ := exists_prefix_snoc_of_lt hp (by rwa [length_binExpansion])
    have hlen_next : (p ++ [b]).length < binLength d := by simp; omega
    cases b
    · exact exists_witness_of_checkTmTree t0 (p ++ [false]) s h0 hL6 hlen_next hb hs
    · exact exists_witness_of_checkTmTree t1 (p ++ [true]) s h1 hL6 hlen_next hb hs
  | TmTree.splitS t0 t1, p, s, hchk, d, hL6, hp_lt, hp, hs => by
    simp only [checkTmTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hs5, h0⟩, h1⟩
    obtain ⟨b, hb⟩ := exists_suffix_cons_of_lt hs (by rw [length_binExpansion]; omega)
    cases b
    · exact exists_witness_of_checkTmTree t0 p (false :: s) h0 hL6 hp_lt hp hb
    · exact exists_witness_of_checkTmTree t1 p (true :: s) h1 hL6 hp_lt hp hb

private lemma exists_witness_a2_b2 {d : ℕ}
    (hp : [true, true, false] <+: binExpansion d)
    (hs : [false, true, true] <:+ binExpansion d) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  by_cases h6 : 6 ≤ binLength d
  · exact exists_witness_of_checkTmTree tmTreeA2B2 [true, true, false] [false, true, true]
      checkTmTree_a2b2 h6 (by simp; omega) hp hs
  · obtain ⟨u, hu⟩ := hp
    have hu_len : u.length = binLength d - 3 := by
      have := congrArg List.length hu; simp [length_binExpansion] at this; omega
    have hL3 : 3 ≤ binLength d := by
      have := congrArg List.length hu; simp [length_binExpansion] at this; omega
    have hd_pref : d = 2 ^ u.length * 6 + binWordVal u := by
      have := congrArg binWordVal hu
      rw [binWordVal_binExpansion, binWordVal_append] at this
      simpa using this.symm
    have hu_lt : binWordVal u < 2 ^ u.length := binWordVal_lt_two_pow u
    obtain ⟨w, hw⟩ := hs
    have hd_suf : d = 8 * binWordVal w + 3 := by
      have := congrArg binWordVal hw
      rw [binWordVal_binExpansion, binWordVal_append] at this
      simpa using this.symm
    have hd_eq : d = 27 := by
      have hul : u.length ≤ 2 := by omega
      have : u.length = 0 ∨ u.length = 1 ∨ u.length = 2 := by omega
      rcases this with h | h | h <;> rw [h] at hd_pref hu_lt <;> norm_num at hd_pref hu_lt <;> omega
    subst hd_eq
    refine ⟨3, by omega, by omega, ?_, by decide⟩
    rw [show 3 * 27 = 81 by norm_num, thueMorse_def]; decide

/-! ### 3. Word Decompositions and Infinite Families for Generic Odd Differences -/

private lemma exists_leading_ones_decomp {w : List Bool} (hfalse : false ∈ w) :
    ∃ (a : ℕ) (u : List Bool), w = List.replicate a true ++ false :: u := by
  induction w with
  | nil => simp at hfalse
  | cons b w ih =>
    cases b
    · exact ⟨0, w, rfl⟩
    · obtain ⟨a, u, hu⟩ := ih (by simpa using hfalse)
      exact ⟨a + 1, u, by rw [List.replicate_succ, List.cons_append, hu]⟩

private lemma exists_trailing_ones_zeros_decomp {w : List Bool}
    (hhead : w.head? = some true) (hlast : w.getLast? = some true) (hfalse : false ∈ w) :
    ∃ (b cR : ℕ) (w0 : List Bool), 1 ≤ b ∧ 1 ≤ cR ∧
      w = w0 ++ true :: List.replicate cR false ++ List.replicate b true := by
  obtain ⟨b, v, hv⟩ := exists_leading_ones_decomp (List.mem_reverse.mpr hfalse)
  have hb : 1 ≤ b := by
    cases b with
    | zero =>
      simp only [List.replicate_zero, List.nil_append] at hv
      have h1 := List.head?_reverse (l := w); rw [hv] at h1; simp [hlast] at h1
    | succ _ => omega
  have htrue_v : true ∈ v := by
    have hlast_rev : w.reverse.getLast? = some true := by rw [List.getLast?_reverse]; exact hhead
    rw [hv, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast_rev
    cases v with
    | nil => simp at hlast_rev
    | cons _ _ => rw [List.getLast?_cons_cons] at hlast_rev; exact List.mem_of_getLast? hlast_rev
  have hlead_v : ∃ (c0 : ℕ) (r : List Bool), v = List.replicate c0 false ++ true :: r := by
    clear hv hlast hfalse hb hhead w
    induction v with
    | nil => simp at htrue_v
    | cons x v ih =>
      cases x
      · obtain ⟨c0, r, hr⟩ := ih (by simpa using htrue_v)
        exact ⟨c0 + 1, r, by rw [List.replicate_succ, List.cons_append, hr]⟩
      · exact ⟨0, v, rfl⟩
  obtain ⟨c0, r, rfl⟩ := hlead_v
  refine ⟨b, c0 + 1, r.reverse, hb, by omega, ?_⟩
  have hrev := congrArg List.reverse hv
  simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.append_assoc, List.cons_append, List.nil_append] at hrev
  simpa only [List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append] using hrev

private lemma binWordVal_replicate_true_append_false (k : ℕ) :
    binWordVal (List.replicate k true ++ [false]) = 2 ^ (k + 1) - 2 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [binWordVal_append, binWordVal_replicate_true, List.length_singleton, pow_one,
    show binWordVal [false] = 0 by simp, add_zero, pow_succ']; omega

private lemma binWordVal_replicate_false_append_true (c b : ℕ) :
    binWordVal (List.replicate c false ++ List.replicate b true) = 2 ^ b - 1 := by
  rw [binWordVal_append, binWordVal_replicate_false, mul_zero, zero_add, binWordVal_replicate_true]

private lemma binWordVal_true_zeros_ones (c b : ℕ) :
    binWordVal (true :: List.replicate c false ++ List.replicate b true) =
      2 ^ (b + c) + 2 ^ b - 1 := by
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h1bc : 1 ≤ 2 ^ (b + c) := Nat.one_le_two_pow
  rw [binWordVal_append, binWordVal_cons, binWordVal_replicate_false, List.length_replicate,
    List.length_replicate, Bool.toNat_true, mul_one, add_zero, binWordVal_replicate_true,
    ← pow_add]
  omega

private lemma suffix_zeros_ones_of_le {d c cR b : ℕ} (hc : c ≤ cR)
    (hs : true :: List.replicate cR false ++ List.replicate b true <:+ binExpansion d) :
    List.replicate c false ++ List.replicate b true <:+ binExpansion d := by
  obtain ⟨w, hw⟩ := hs
  refine ⟨w ++ true :: List.replicate (cR - c) false, ?_⟩
  rw [← hw]
  simp only [List.append_assoc, List.cons_append]
  congr 2
  rw [← List.append_assoc, List.replicate_append_replicate, Nat.sub_add_cancel hc]

/-- Case 1: trailing run of `1`s has odd length `b`. Witness `n = 2^(ℓ - 1) + 1` (`j = 1`). -/
private lemma exists_witness_case1 {d b : ℕ}
    (hd_gt : 2 ^ (binLength d - 1) + 1 < d) (hb : 1 ≤ b) (hb_odd : Odd b)
    (hs : List.replicate 1 false ++ List.replicate b true <:+ binExpansion d) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  have h1L : 1 ≤ 2 ^ (binLength d - 1) := Nat.one_le_two_pow
  have hd_pos : 0 < d := by omega
  have hL_ge : 2 ≤ binLength d := by
    have := congrArg List.length (Classical.choose_spec hs)
    simp [length_binExpansion] at this; omega
  have hp : [true] <+: binExpansion d := by
    cases h : binExpansion d with
    | nil => have := head?_binExpansion_of_pos hd_pos; rw [h] at this; simp at this
    | cons x u =>
      have := head?_binExpansion_of_pos hd_pos; rw [h] at this
      simp only [List.head?_cons, Option.some.injEq] at this; subst this; exact ⟨u, rfl⟩
  have hS : binWordVal (List.replicate 1 false ++ List.replicate b true) = 2 ^ b - 1 :=
    binWordVal_replicate_false_append_true 1 b
  have h1b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hlen_s : (List.replicate 1 false ++ List.replicate b true).length = b + 1 := by simp
  have hσ : (1 * binWordVal (List.replicate 1 false ++ List.replicate b true)) %
      2 ^ (List.replicate 1 false ++ List.replicate b true).length = 2 ^ b - 1 := by
    rw [one_mul, hS, hlen_s, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
  have hP1 : binWordVal [true] = 1 := by simp
  refine exists_witness_of_overlap hp hs (i := 1) (j := 1) le_rfl (by omega) le_rfl (by decide)
    (by simpa using hd_gt) ?_ ?_
  · rw [hσ, hP1, hlen_s, List.length_singleton, Nat.sub_self, pow_zero, one_mul, add_zero,
      Nat.sub_add_cancel h1b]
    exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  · rw [hσ, hP1, List.length_singleton, Nat.sub_self, pow_zero, one_mul, Nat.sub_add_cancel h1b,
      show (Nat.digits 2 1).sum = 1 by decide, digitSum_two_pow_sub_one, digitSum_two_pow]
    obtain ⟨r, rfl⟩ := hb_odd; omega

/-- Case 2: `b` even, `1 ≤ a < b`. Witness `n = 2^(ℓ - a - 1) + 1` (`j = 1, i = a + 1`). -/
private lemma exists_witness_case2 {d a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hb_even : Even b) (hL : a + b + 1 ≤ binLength d)
    (hp : List.replicate a true ++ [false] <+: binExpansion d)
    (hs : List.replicate 1 false ++ List.replicate b true <:+ binExpansion d) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  have hP : binWordVal (List.replicate a true ++ [false]) = 2 ^ (a + 1) - 2 :=
    binWordVal_replicate_true_append_false a
  have hS : binWordVal (List.replicate 1 false ++ List.replicate b true) = 2 ^ b - 1 :=
    binWordVal_replicate_false_append_true 1 b
  have hlen_s : (List.replicate 1 false ++ List.replicate b true).length = b + 1 := by simp
  have h4a : 4 ≤ 2 ^ (a + 1) := le_two_pow_of (k := 2) (by norm_num) (by omega)
  have h1b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hab_pow : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hσ : (1 * binWordVal (List.replicate 1 false ++ List.replicate b true)) %
      2 ^ (List.replicate 1 false ++ List.replicate b true).length = 2 ^ b - 1 := by
    rw [one_mul, hS, hlen_s, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
  have hs2_P : (Nat.digits 2 (2 ^ (a + 1) - 2)).sum = a := by
    have h := digitSum_two_pow_sub (k := a + 1) (c := 2) (by omega) (by omega)
    rw [show (Nat.digits 2 1).sum = 1 by decide] at h; omega
  have hs2_M : (Nat.digits 2 (2 ^ b - 1 + (2 ^ (a + 1) - 2))).sum = a + 1 := by
    rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with heq | hlt
    · have hM : 2 ^ b - 1 + (2 ^ (a + 1) - 2) = 2 ^ (b + 1) - 3 := by rw [← heq, pow_succ']; omega
      have h := digitSum_two_pow_sub (k := b + 1) (c := 3) (by omega)
        (by rw [← heq, pow_succ']; omega)
      rw [show (Nat.digits 2 2).sum = 1 by decide] at h; rw [hM]; omega
    · have hlt_pow : 2 ^ (a + 1) - 3 < 2 ^ b := by
        have := Nat.pow_lt_pow_right Nat.one_lt_two hlt; omega
      rw [show 2 ^ b - 1 + (2 ^ (a + 1) - 2) = 2 ^ b * 1 + (2 ^ (a + 1) - 3) by omega,
        digitSum_two_pow_mul_add hlt_pow, show (Nat.digits 2 1).sum = 1 by decide]
      have h := digitSum_two_pow_sub (k := a + 1) (c := 3) (by omega) (by omega)
      rw [show (Nat.digits 2 2).sum = 1 by decide] at h; omega
  refine exists_witness_of_overlap_eq hp hs (j := 1) (by simp; omega) le_rfl (by decide)
    (by rw [hP]; omega) ?_ ?_
  · rw [hσ, hP, hlen_s, pow_succ']; omega
  · rw [hσ, hP, hs2_P, digitSum_two_pow_sub_one, hs2_M]; obtain ⟨r, rfl⟩ := hb_even; omega

/-- Case 3a: `b` even, `a > b`, `cR ≥ 2`. Witness `n = 2^(ℓ - b - 1) + 1` (`j = 1, i = b + 1`). -/
private lemma exists_witness_case3a {d b : ℕ}
    (hb : 2 ≤ b) (hb_even : Even b) (hL : 2 * b + 2 ≤ binLength d)
    (hp : List.replicate (b + 1) true <+: binExpansion d)
    (hs : List.replicate 2 false ++ List.replicate b true <:+ binExpansion d) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  have hP : binWordVal (List.replicate (b + 1) true) = 2 ^ (b + 1) - 1 :=
    binWordVal_replicate_true (b + 1)
  have hS : binWordVal (List.replicate 2 false ++ List.replicate b true) = 2 ^ b - 1 :=
    binWordVal_replicate_false_append_true 2 b
  have hlen_s : (List.replicate 2 false ++ List.replicate b true).length = b + 2 := by simp
  have h4b : 4 ≤ 2 ^ b := le_two_pow_of (k := 2) (by norm_num) hb
  have hp1 : 2 ^ (b + 1) = 2 ^ b * 2 := npow_split (b + 1) b 1 rfl
  have hp2 : 2 ^ (b + 2) = 2 ^ b * 4 := npow_split (b + 2) b 2 rfl
  have hσ : (1 * binWordVal (List.replicate 2 false ++ List.replicate b true)) %
      2 ^ (List.replicate 2 false ++ List.replicate b true).length = 2 ^ b - 1 := by
    rw [one_mul, hS, hlen_s, Nat.mod_eq_of_lt (by omega)]
  have hs2_M : (Nat.digits 2 (2 ^ b - 1 + (2 ^ (b + 1) - 1))).sum = b := by
    rw [show 2 ^ b - 1 + (2 ^ (b + 1) - 1) = 2 ^ (b + 1) * 1 + (2 ^ b - 2) by omega,
      digitSum_two_pow_mul_add (by omega), show (Nat.digits 2 1).sum = 1 by decide]
    have h := digitSum_two_pow_sub (k := b) (c := 2) (by omega) (by omega)
    rw [show (Nat.digits 2 1).sum = 1 by decide] at h; omega
  refine exists_witness_of_overlap_eq hp hs (j := 1) (by simp; omega) le_rfl (by decide)
    (by rw [hP]; omega) ?_ ?_
  · rw [hσ, hP, hlen_s]; omega
  · rw [hσ, hP, digitSum_two_pow_sub_one, digitSum_two_pow_sub_one, hs2_M]
    obtain ⟨r, rfl⟩ := hb_even; omega

/-- Case 3b: `b` even, `a > b`, `cR = 1`. Witness `j = 2^b + 1, i = b + 1`. -/
private lemma exists_witness_case3b {d b : ℕ}
    (hb : 2 ≤ b) (hb_even : Even b) (hL : 2 * b + 2 ≤ binLength d)
    (hp : List.replicate (b + 1) true <+: binExpansion d)
    (hs : true :: List.replicate 1 false ++ List.replicate b true <:+ binExpansion d) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  have hP : binWordVal (List.replicate (b + 1) true) = 2 ^ (b + 1) - 1 :=
    binWordVal_replicate_true (b + 1)
  have hS : binWordVal (true :: List.replicate 1 false ++ List.replicate b true) =
      2 ^ (b + 1) + 2 ^ b - 1 := binWordVal_true_zeros_ones 1 b
  have hlen_s : (true :: List.replicate 1 false ++ List.replicate b true).length = b + 2 := by simp
  have h4b : 4 ≤ 2 ^ b := le_two_pow_of (k := 2) (by norm_num) hb
  have hp1 : 2 ^ (b + 1) = 2 ^ b * 2 := npow_split (b + 1) b 1 rfl
  have hp2 : 2 ^ (b + 2) = 2 ^ b * 4 := npow_split (b + 2) b 2 rfl
  have hσ : ((2 ^ b + 1) * binWordVal (true :: List.replicate 1 false ++ List.replicate b true)) %
      2 ^ (true :: List.replicate 1 false ++ List.replicate b true).length = 2 ^ (b + 1) - 1 := by
    rw [hS, hlen_s]
    have hmul : (2 ^ b + 1) * (2 ^ (b + 1) + 2 ^ b - 1) =
        (2 ^ (b + 1) - 1) + 2 ^ (b + 2) * (3 * 2 ^ (b - 2)) := by
      have h2b : 2 ^ b = 2 ^ (b - 2) * 4 := npow_split b (b - 2) 2 (by omega)
      rw [hp1, hp2]
      zify [show 1 ≤ 2 ^ b * 2 by omega, show 1 ≤ 2 ^ b * 2 + 2 ^ b by omega]
      rw [show (2 : ℤ) ^ b = 2 ^ (b - 2) * 4 by exact_mod_cast h2b]; ring
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hs2_M : (Nat.digits 2 (2 ^ (b + 1) - 1 + (2 ^ (b + 1) - 1))).sum = b + 1 := by
    have h := digitSum_two_pow_sub (k := b + 2) (c := 2) (by omega) (by omega)
    rw [show 2 ^ (b + 2) - 2 = 2 ^ (b + 1) - 1 + (2 ^ (b + 1) - 1) by omega,
      show (Nat.digits 2 1).sum = 1 by decide] at h; omega
  refine exists_witness_of_overlap_eq hp hs (j := 2 ^ b + 1) (by simp; omega) (by omega)
    (by rw [digitSum_two_pow_add_one (by omega)]) (by rw [hP]; omega) ?_ ?_
  · rw [hσ, hP, hlen_s]; omega
  · rw [hσ, hP, digitSum_two_pow_sub_one, hs2_M]; obtain ⟨r, rfl⟩ := hb_even; omega

/-- Case 5.1: `b ≥ 4` even, `a = b`, `cR = 1`. Witness `j = 3, i = b + 1`. -/
private lemma exists_witness_case5_1 {d b : ℕ}
    (hb : 4 ≤ b) (hb_even : Even b) (hL : 2 * b + 1 ≤ binLength d)
    (hp : List.replicate b true ++ [false] <+: binExpansion d)
    (hs : true :: List.replicate 1 false ++ List.replicate b true <:+ binExpansion d) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  have hP : binWordVal (List.replicate b true ++ [false]) = 2 ^ (b + 1) - 2 :=
    binWordVal_replicate_true_append_false b
  have hS : binWordVal (true :: List.replicate 1 false ++ List.replicate b true) =
      2 ^ (b + 1) + 2 ^ b - 1 := binWordVal_true_zeros_ones 1 b
  have hlen_s : (true :: List.replicate 1 false ++ List.replicate b true).length = b + 2 := by simp
  have h16 : 16 ≤ 2 ^ b := le_two_pow_of (k := 4) (by norm_num) hb
  have hp1 : 2 ^ (b + 1) = 2 ^ b * 2 := npow_split (b + 1) b 1 rfl
  have hp2 : 2 ^ (b + 2) = 2 ^ b * 4 := npow_split (b + 2) b 2 rfl
  have hσ : (3 * binWordVal (true :: List.replicate 1 false ++ List.replicate b true)) %
      2 ^ (true :: List.replicate 1 false ++ List.replicate b true).length = 2 ^ b - 3 := by
    rw [hS, hlen_s, show 3 * (2 ^ (b + 1) + 2 ^ b - 1) = (2 ^ b - 3) + 2 ^ (b + 2) * 2 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hs2_P : (Nat.digits 2 (2 ^ (b + 1) - 2)).sum = b := by
    have h := digitSum_two_pow_sub (k := b + 1) (c := 2) (by omega) (by omega)
    rw [show (Nat.digits 2 1).sum = 1 by decide] at h; omega
  have hs2_σ : (Nat.digits 2 (2 ^ b - 3)).sum = b - 1 := by
    have h := digitSum_two_pow_sub (k := b) (c := 3) (by omega) (by omega)
    rw [show (Nat.digits 2 2).sum = 1 by decide] at h; omega
  have hs2_M : (Nat.digits 2 (2 ^ b - 3 + (2 ^ (b + 1) - 2))).sum = b := by
    rw [show 2 ^ b - 3 + (2 ^ (b + 1) - 2) = 2 ^ (b + 1) * 1 + (2 ^ b - 5) by omega,
      digitSum_two_pow_mul_add (by omega), show (Nat.digits 2 1).sum = 1 by decide]
    have h := digitSum_two_pow_sub (k := b) (c := 5) (by omega) (by omega)
    rw [show (Nat.digits 2 4).sum = 1 by decide] at h; omega
  refine exists_witness_of_overlap_eq hp hs (j := 3) (by simp; omega) (by omega) (by decide)
    (by rw [hP]; omega) ?_ ?_
  · rw [hσ, hP, hlen_s]; omega
  · rw [hσ, hP, hs2_P, hs2_σ, hs2_M]; obtain ⟨r, rfl⟩ := hb_even; omega

/-- Shared modulo identity for `j = 2^b + 1` on `s = 1 0^{cR} 1^b` when `cR < b`. -/
private lemma mod_two_pow_add_one_mul_true_zeros_ones {b cR : ℕ} (hc : cR < b) :
    ((2 ^ b + 1) * (2 ^ (b + cR) + 2 ^ b - 1)) % 2 ^ (b + cR + 1) = 2 ^ (b + cR) - 1 := by
  have h1b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h1bc : 1 ≤ 2 ^ (b + cR) := Nat.one_le_two_pow
  have hmul : (2 ^ b + 1) * (2 ^ (b + cR) + 2 ^ b - 1) =
      (2 ^ (b + cR) - 1) + 2 ^ (b + cR + 1) * (2 ^ (b - 1) + 2 ^ (b - cR - 1)) := by
    have h1 : 2 ^ (b + cR + 1) * 2 ^ (b - 1) = 2 ^ b * 2 ^ (b + cR) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2 : 2 ^ (b + cR + 1) * 2 ^ (b - cR - 1) = 2 ^ b * 2 ^ b := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    zify [show 1 ≤ 2 ^ (b + cR) + 2 ^ b by omega, h1bc]
    have h1z : (2 : ℤ) ^ (b + cR + 1) * 2 ^ (b - 1) = 2 ^ b * 2 ^ (b + cR) := by exact_mod_cast h1
    have h2z : (2 : ℤ) ^ (b + cR + 1) * 2 ^ (b - cR - 1) = 2 ^ b * 2 ^ b := by exact_mod_cast h2
    linear_combination -h1z - h2z
  rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]

/-- Case 5.2: `b ≥ 4` even, `a = b`, `2 ≤ cR < b`, `cR` even. Witness `j = 2^b + 1, i = b + 1`. -/
private lemma exists_witness_case5_2 {d b cR : ℕ}
    (hb : 4 ≤ b) (hb_even : Even b) (hc2 : 2 ≤ cR) (hcb : cR < b) (hc_even : Even cR)
    (hL : 2 * b + 1 ≤ binLength d)
    (hp : List.replicate b true ++ [false] <+: binExpansion d)
    (hs : true :: List.replicate cR false ++ List.replicate b true <:+ binExpansion d) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  have hP : binWordVal (List.replicate b true ++ [false]) = 2 ^ (b + 1) - 2 :=
    binWordVal_replicate_true_append_false b
  have hS : binWordVal (true :: List.replicate cR false ++ List.replicate b true) =
      2 ^ (b + cR) + 2 ^ b - 1 := binWordVal_true_zeros_ones cR b
  have hlen_s : (true :: List.replicate cR false ++ List.replicate b true).length = b + cR + 1 := by
    simp; omega
  have h16 : 16 ≤ 2 ^ b := le_two_pow_of (k := 4) (by norm_num) hb
  have hp1 : 2 ^ (b + 1) = 2 ^ b * 2 := npow_split (b + 1) b 1 rfl
  have hlt_pow : 2 ^ (b + 1) < 2 ^ (b + cR) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have hσ : ((2 ^ b + 1) * binWordVal (true :: List.replicate cR false ++ List.replicate b true)) %
      2 ^ (true :: List.replicate cR false ++ List.replicate b true).length = 2 ^ (b + cR) - 1 := by
    rw [hS, hlen_s]; exact mod_two_pow_add_one_mul_true_zeros_ones hcb
  have hs2_P : (Nat.digits 2 (2 ^ (b + 1) - 2)).sum = b := by
    have h := digitSum_two_pow_sub (k := b + 1) (c := 2) (by omega) (by omega)
    rw [show (Nat.digits 2 1).sum = 1 by decide] at h; omega
  have hs2_M : (Nat.digits 2 (2 ^ (b + cR) - 1 + (2 ^ (b + 1) - 2))).sum = b + 1 := by
    rw [show 2 ^ (b + cR) - 1 + (2 ^ (b + 1) - 2) = 2 ^ (b + cR) * 1 + (2 ^ (b + 1) - 3) by omega,
      digitSum_two_pow_mul_add (by omega), show (Nat.digits 2 1).sum = 1 by decide]
    have h := digitSum_two_pow_sub (k := b + 1) (c := 3) (by omega) (by omega)
    rw [show (Nat.digits 2 2).sum = 1 by decide] at h; omega
  refine exists_witness_of_overlap_eq hp hs (j := 2 ^ b + 1) (by simp; omega) (by omega)
    (by rw [digitSum_two_pow_add_one (by omega)]) (by rw [hP]; omega) ?_ ?_
  · rw [hσ, hP, hlen_s, pow_succ']; omega
  · rw [hσ, hP, hs2_P, digitSum_two_pow_sub_one, hs2_M]
    obtain ⟨r, rfl⟩ := hb_even; obtain ⟨s, rfl⟩ := hc_even; omega

/-- Unified Case 5.3a + 5.5a: `b ≥ 4` even, `cR ≥ 3`, prefix `1^b 0 1`. Witness `j = 3`. -/
private lemma exists_witness_case5_p1_true {d b : ℕ}
    (hb : 4 ≤ b) (hb_even : Even b) (hL : 2 * b + 1 ≤ binLength d)
    (hp : List.replicate b true ++ [false, true] <+: binExpansion d)
    (hs : List.replicate 3 false ++ List.replicate b true <:+ binExpansion d) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  have h16 : 16 ≤ 2 ^ b := le_two_pow_of (k := 4) (by norm_num) hb
  have hp1 : 2 ^ (b + 1) = 2 ^ b * 2 := npow_split (b + 1) b 1 rfl
  have hp2 : 2 ^ (b + 2) = 2 ^ b * 4 := npow_split (b + 2) b 2 rfl
  have hp3 : 2 ^ (b + 3) = 2 ^ b * 8 := npow_split (b + 3) b 3 rfl
  have hP : binWordVal (List.replicate b true ++ [false, true]) = 2 ^ (b + 2) - 3 := by
    rw [binWordVal_append, binWordVal_replicate_true]; simp; omega
  have hS : binWordVal (List.replicate 3 false ++ List.replicate b true) = 2 ^ b - 1 :=
    binWordVal_replicate_false_append_true 3 b
  have hlen_s : (List.replicate 3 false ++ List.replicate b true).length = b + 3 := by simp
  have hσ : (3 * binWordVal (List.replicate 3 false ++ List.replicate b true)) %
      2 ^ (List.replicate 3 false ++ List.replicate b true).length = 3 * 2 ^ b - 3 := by
    rw [hS, hlen_s, show 3 * (2 ^ b - 1) = 3 * 2 ^ b - 3 by omega, Nat.mod_eq_of_lt (by omega)]
  have hs2_P : (Nat.digits 2 (2 ^ (b + 2) - 3)).sum = b + 1 := by
    have h := digitSum_two_pow_sub (k := b + 2) (c := 3) (by omega) (by omega)
    rw [show (Nat.digits 2 2).sum = 1 by decide] at h; omega
  have hs2_σ : (Nat.digits 2 (3 * 2 ^ b - 3)).sum = b := by
    rw [show 3 * 2 ^ b - 3 = 2 ^ (b + 1) * 1 + (2 ^ b - 3) by omega,
      digitSum_two_pow_mul_add (by omega), show (Nat.digits 2 1).sum = 1 by decide]
    have h := digitSum_two_pow_sub (k := b) (c := 3) (by omega) (by omega)
    rw [show (Nat.digits 2 2).sum = 1 by decide] at h; omega
  have hs2_M : (Nat.digits 2 (3 * 2 ^ b - 3 + (2 ^ (b + 2) - 3))).sum = b := by
    rw [show 3 * 2 ^ b - 3 + (2 ^ (b + 2) - 3) = 2 ^ b * 6 + (2 ^ b - 6) by omega,
      digitSum_two_pow_mul_add (by omega), show (Nat.digits 2 6).sum = 2 by decide]
    have h := digitSum_two_pow_sub (k := b) (c := 6) (by omega) (by omega)
    rw [show (Nat.digits 2 5).sum = 2 by decide] at h; omega
  refine exists_witness_of_overlap_eq hp hs (j := 3) (by simp; omega) (by omega) (by decide)
    (by rw [hP]; omega) ?_ ?_
  · rw [hσ, hP, hlen_s]; omega
  · rw [hσ, hP, hs2_P, hs2_σ, hs2_M]; obtain ⟨r, rfl⟩ := hb_even; omega

/-- Case 5.3b: `b ≥ 4` even, `3 ≤ cR < b` odd, prefix `1^b 0 0`. Witness `j = 2^b + 1`. -/
private lemma exists_witness_case5_3b {d b cR : ℕ}
    (hb : 4 ≤ b) (hb_even : Even b) (hc3 : 3 ≤ cR) (hcb : cR < b) (hc_odd : Odd cR)
    (hL : 2 * b + 1 ≤ binLength d)
    (hp : List.replicate b true ++ [false, false] <+: binExpansion d)
    (hs : true :: List.replicate cR false ++ List.replicate b true <:+ binExpansion d) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  have h16 : 16 ≤ 2 ^ b := le_two_pow_of (k := 4) (by norm_num) hb
  have hp2 : 2 ^ (b + 2) = 2 ^ b * 4 := npow_split (b + 2) b 2 rfl
  have hP : binWordVal (List.replicate b true ++ [false, false]) = 2 ^ (b + 2) - 4 := by
    rw [binWordVal_append, binWordVal_replicate_true]; simp; omega
  have hS : binWordVal (true :: List.replicate cR false ++ List.replicate b true) =
      2 ^ (b + cR) + 2 ^ b - 1 := binWordVal_true_zeros_ones cR b
  have hlen_s : (true :: List.replicate cR false ++ List.replicate b true).length = b + cR + 1 := by
    simp; omega
  have hlt_pow : 2 ^ (b + 2) < 2 ^ (b + cR) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have hσ : ((2 ^ b + 1) * binWordVal (true :: List.replicate cR false ++ List.replicate b true)) %
      2 ^ (true :: List.replicate cR false ++ List.replicate b true).length = 2 ^ (b + cR) - 1 := by
    rw [hS, hlen_s]; exact mod_two_pow_add_one_mul_true_zeros_ones hcb
  have hs2_P : (Nat.digits 2 (2 ^ (b + 2) - 4)).sum = b := by
    have h := digitSum_two_pow_sub (k := b + 2) (c := 4) (by omega) (by omega)
    rw [show (Nat.digits 2 3).sum = 2 by decide] at h; omega
  have hs2_M : (Nat.digits 2 (2 ^ (b + cR) - 1 + (2 ^ (b + 2) - 4))).sum = b + 2 := by
    rw [show 2 ^ (b + cR) - 1 + (2 ^ (b + 2) - 4) = 2 ^ (b + cR) * 1 + (2 ^ (b + 2) - 5) by omega,
      digitSum_two_pow_mul_add (by omega), show (Nat.digits 2 1).sum = 1 by decide]
    have h := digitSum_two_pow_sub (k := b + 2) (c := 5) (by omega) (by omega)
    rw [show (Nat.digits 2 4).sum = 1 by decide] at h; omega
  refine exists_witness_of_overlap_eq hp hs (j := 2 ^ b + 1) (by simp; omega) (by omega)
    (by rw [digitSum_two_pow_add_one (by omega)]) (by rw [hP]; omega) ?_ ?_
  · rw [hσ, hP, hlen_s, pow_succ']; omega
  · rw [hσ, hP, hs2_P, digitSum_two_pow_sub_one, hs2_M]
    obtain ⟨r, rfl⟩ := hb_even; obtain ⟨s, rfl⟩ := hc_odd; omega

/-- Case 5.4: `b ≥ 4` even, `a = b`, `cR > b`. Witness `j = 2^b + 1, i = b + 1`. -/
private lemma exists_witness_case5_4 {d b : ℕ}
    (hb : 4 ≤ b) (hL : 2 * b + 1 ≤ binLength d)
    (hp : List.replicate b true ++ [false] <+: binExpansion d)
    (hs : List.replicate (b + 1) false ++ List.replicate b true <:+ binExpansion d) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  have h16 : 16 ≤ 2 ^ b := le_two_pow_of (k := 4) (by norm_num) hb
  have hp1 : 2 ^ (b + 1) = 2 ^ b * 2 := npow_split (b + 1) b 1 rfl
  have hP : binWordVal (List.replicate b true ++ [false]) = 2 ^ (b + 1) - 2 :=
    binWordVal_replicate_true_append_false b
  have hS : binWordVal (List.replicate (b + 1) false ++ List.replicate b true) = 2 ^ b - 1 :=
    binWordVal_replicate_false_append_true (b + 1) b
  have hlen_s : (List.replicate (b + 1) false ++ List.replicate b true).length = 2 * b + 1 := by
    simp; omega
  have h1_2b : 1 ≤ 2 ^ (2 * b) := Nat.one_le_two_pow
  have h2b_eq : (2 ^ b + 1) * (2 ^ b - 1) = 2 ^ (2 * b) - 1 := by
    have hpow : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := npow_split (2 * b) b b (by omega)
    rw [hpow]
    zify [show 1 ≤ 2 ^ b by omega, show 1 ≤ 2 ^ b * 2 ^ b by nlinarith]; ring
  have hlt_pow : 2 ^ (b + 1) < 2 ^ (2 * b) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have hσ : ((2 ^ b + 1) * binWordVal (List.replicate (b + 1) false ++ List.replicate b true)) %
      2 ^ (List.replicate (b + 1) false ++ List.replicate b true).length = 2 ^ (2 * b) - 1 := by
    rw [hS, hlen_s, h2b_eq, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
  have hs2_P : (Nat.digits 2 (2 ^ (b + 1) - 2)).sum = b := by
    have h := digitSum_two_pow_sub (k := b + 1) (c := 2) (by omega) (by omega)
    rw [show (Nat.digits 2 1).sum = 1 by decide] at h; omega
  have hs2_M : (Nat.digits 2 (2 ^ (2 * b) - 1 + (2 ^ (b + 1) - 2))).sum = b + 1 := by
    rw [show 2 ^ (2 * b) - 1 + (2 ^ (b + 1) - 2) = 2 ^ (2 * b) * 1 + (2 ^ (b + 1) - 3) by omega,
      digitSum_two_pow_mul_add (by omega), show (Nat.digits 2 1).sum = 1 by decide]
    have h := digitSum_two_pow_sub (k := b + 1) (c := 3) (by omega) (by omega)
    rw [show (Nat.digits 2 2).sum = 1 by decide] at h; omega
  refine exists_witness_of_overlap_eq hp hs (j := 2 ^ b + 1) (by simp; omega) (by omega)
    (by rw [digitSum_two_pow_add_one (by omega)]) (by rw [hP]; omega) ?_ ?_
  · rw [hσ, hP, hlen_s, pow_succ']; omega
  · rw [hσ, hP, hs2_P, digitSum_two_pow_sub_one, hs2_M]; omega

/-- Case 5.5b: `b ≥ 4` even, `cR = b`, prefix `1^b 0 0 1`. Witness `j = 3, i = b + 3`. -/
private lemma exists_witness_case5_5b {d b : ℕ}
    (hb : 4 ≤ b) (hb_even : Even b) (hL : 2 * b + 1 ≤ binLength d)
    (hp : List.replicate b true ++ [false, false, true] <+: binExpansion d)
    (hs : List.replicate 4 false ++ List.replicate b true <:+ binExpansion d) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  have h16 : 16 ≤ 2 ^ b := le_two_pow_of (k := 4) (by norm_num) hb
  have hp1 : 2 ^ (b + 1) = 2 ^ b * 2 := npow_split (b + 1) b 1 rfl
  have hp3 : 2 ^ (b + 3) = 2 ^ b * 8 := npow_split (b + 3) b 3 rfl
  have hp4 : 2 ^ (b + 4) = 2 ^ b * 16 := npow_split (b + 4) b 4 rfl
  have hP : binWordVal (List.replicate b true ++ [false, false, true]) = 2 ^ (b + 3) - 7 := by
    rw [binWordVal_append, binWordVal_replicate_true]; simp; omega
  have hS : binWordVal (List.replicate 4 false ++ List.replicate b true) = 2 ^ b - 1 :=
    binWordVal_replicate_false_append_true 4 b
  have hlen_s : (List.replicate 4 false ++ List.replicate b true).length = b + 4 := by simp
  have hσ : (3 * binWordVal (List.replicate 4 false ++ List.replicate b true)) %
      2 ^ (List.replicate 4 false ++ List.replicate b true).length = 3 * 2 ^ b - 3 := by
    rw [hS, hlen_s, show 3 * (2 ^ b - 1) = 3 * 2 ^ b - 3 by omega, Nat.mod_eq_of_lt (by omega)]
  have hs2_P : (Nat.digits 2 (2 ^ (b + 3) - 7)).sum = b + 1 := by
    have h := digitSum_two_pow_sub (k := b + 3) (c := 7) (by omega) (by omega)
    rw [show (Nat.digits 2 6).sum = 2 by decide] at h; omega
  have hs2_σ : (Nat.digits 2 (3 * 2 ^ b - 3)).sum = b := by
    rw [show 3 * 2 ^ b - 3 = 2 ^ (b + 1) * 1 + (2 ^ b - 3) by omega,
      digitSum_two_pow_mul_add (by omega), show (Nat.digits 2 1).sum = 1 by decide]
    have h := digitSum_two_pow_sub (k := b) (c := 3) (by omega) (by omega)
    rw [show (Nat.digits 2 2).sum = 1 by decide] at h; omega
  have hs2_M : (Nat.digits 2 (3 * 2 ^ b - 3 + (2 ^ (b + 3) - 7))).sum = b := by
    rw [show 3 * 2 ^ b - 3 + (2 ^ (b + 3) - 7) = 2 ^ b * 10 + (2 ^ b - 10) by omega,
      digitSum_two_pow_mul_add (by omega), show (Nat.digits 2 10).sum = 2 by decide]
    have h := digitSum_two_pow_sub (k := b) (c := 10) (by omega) (by omega)
    rw [show (Nat.digits 2 9).sum = 2 by decide] at h; omega
  refine exists_witness_of_overlap_eq hp hs (j := 3) (by simp; omega) (by omega) (by decide)
    (by rw [hP]; omega) ?_ ?_
  · rw [hσ, hP, hlen_s]; omega
  · rw [hσ, hP, hs2_P, hs2_σ, hs2_M]; obtain ⟨r, rfl⟩ := hb_even; omega

/-- Case 5.5c: `b ≥ 4` even, `cR = b`, prefix `1^b 0 0 0`. Witness `j = 2^(b + 1) + 1`. -/
private lemma exists_witness_case5_5c {d b : ℕ}
    (hb : 4 ≤ b) (hL : 2 * b + 1 ≤ binLength d)
    (hp : List.replicate b true ++ [false, false, false] <+: binExpansion d)
    (hs : true :: List.replicate b false ++ List.replicate b true <:+ binExpansion d) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  have h16 : 16 ≤ 2 ^ b := le_two_pow_of (k := 4) (by norm_num) hb
  have hp1 : 2 ^ (b + 1) = 2 ^ b * 2 := npow_split (b + 1) b 1 rfl
  have hp3 : 2 ^ (b + 3) = 2 ^ b * 8 := npow_split (b + 3) b 3 rfl
  have hP : binWordVal (List.replicate b true ++ [false, false, false]) = 2 ^ (b + 3) - 8 := by
    rw [binWordVal_append, binWordVal_replicate_true]; simp; omega
  have hS : binWordVal (true :: List.replicate b false ++ List.replicate b true) =
      2 ^ (2 * b) + 2 ^ b - 1 := by simpa [two_mul] using binWordVal_true_zeros_ones b b
  have hlen_s : (true :: List.replicate b false ++ List.replicate b true).length = 2 * b + 1 := by
    simp; omega
  have hlt_pow : 2 ^ (b + 3) < 2 ^ (2 * b) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have hσ : ((2 ^ (b + 1) + 1) *
      binWordVal (true :: List.replicate b false ++ List.replicate b true)) %
      2 ^ (true :: List.replicate b false ++ List.replicate b true).length =
      2 ^ (2 * b) - 2 ^ b - 1 := by
    rw [hS, hlen_s]
    have hmul : (2 ^ (b + 1) + 1) * (2 ^ (2 * b) + 2 ^ b - 1) =
        (2 ^ (2 * b) - 2 ^ b - 1) + 2 ^ (2 * b + 1) * (2 ^ b + 1) := by
      have h1 : 2 ^ (2 * b + 1) = 2 ^ (2 * b) * 2 := pow_succ 2 (2 * b)
      have h2 : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := npow_split (2 * b) b b (by omega)
      rw [h1, h2, hp1]
      have hbb : 2 ^ b + 1 ≤ 2 ^ b * 2 ^ b := by nlinarith
      zify [show 1 ≤ 2 ^ b * 2 ^ b + 2 ^ b by omega, show 2 ^ b ≤ 2 ^ b * 2 ^ b by omega,
        show 1 ≤ 2 ^ b * 2 ^ b - 2 ^ b by omega]; ring
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
  have hs2_P : (Nat.digits 2 (2 ^ (b + 3) - 8)).sum = b := by
    have h := digitSum_two_pow_sub (k := b + 3) (c := 8) (by omega) (by omega)
    rw [show (Nat.digits 2 7).sum = 3 by decide] at h; omega
  have hs2_σ : (Nat.digits 2 (2 ^ (2 * b) - 2 ^ b - 1)).sum = 2 * b - 1 := by
    have h := digitSum_two_pow_sub_one_sub (k := 2 * b) (x := 2 ^ b) (by omega)
    rw [show 2 ^ (2 * b) - 1 - 2 ^ b = 2 ^ (2 * b) - 2 ^ b - 1 by omega,
      digitSum_two_pow] at h; omega
  have hs2_M : (Nat.digits 2 (2 ^ (2 * b) - 2 ^ b - 1 + (2 ^ (b + 3) - 8))).sum = b + 2 := by
    rw [show 2 ^ (2 * b) - 2 ^ b - 1 + (2 ^ (b + 3) - 8) =
        2 ^ (2 * b) * 1 + (2 ^ b * 6 + (2 ^ b - 9)) by omega,
      digitSum_two_pow_mul_add (by omega), digitSum_two_pow_mul_add (by omega),
      show (Nat.digits 2 1).sum = 1 by decide, show (Nat.digits 2 6).sum = 2 by decide]
    have h := digitSum_two_pow_sub (k := b) (c := 9) (by omega) (by omega)
    rw [show (Nat.digits 2 8).sum = 1 by decide] at h; omega
  refine exists_witness_of_overlap_eq hp hs (j := 2 ^ (b + 1) + 1) (by simp; omega) (by omega)
    (by rw [digitSum_two_pow_add_one (by omega)]) (by rw [hP]; omega) ?_ ?_
  · rw [hσ, hP, hlen_s, pow_succ' 2 (2 * b)]; omega
  · rw [hσ, hP, hs2_P, hs2_σ, hs2_M]; omega

/-- All generic odd differences (`2^(ℓ - 1) + 1 < d < 2^ℓ - 1`) admit a witness `1 ≤ m < d`
with `thueMorse (m * d) = true` and `s_2(m) ≤ 3`. -/
private lemma exists_witness_lt_of_odd_generic {d : ℕ} (hd_odd : Odd d)
    (hlo : 2 ^ (binLength d - 1) + 1 < d) (hhi : d < 2 ^ binLength d - 1) :
    ∃ m, 1 ≤ m ∧ m < d ∧ TauCeti.thueMorse (m * d) = true ∧ (Nat.digits 2 m).sum ≤ 3 := by
  have h1L : 1 ≤ 2 ^ (binLength d - 1) := Nat.one_le_two_pow
  have hd_pos : 0 < d := by omega
  have hhead : (binExpansion d).head? = some true := head?_binExpansion_of_pos hd_pos
  have hlast : (binExpansion d).getLast? = some true := by
    obtain ⟨k, rfl⟩ := hd_odd; simp [binExpansion_two_mul_add_one]
  have hfalse : false ∈ binExpansion d := by
    by_contra hnf
    have hall : binExpansion d = List.replicate (binLength d) true := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      cases hb : (binExpansion d)[i]
      · exact absurd (hb ▸ List.getElem_mem hi) hnf
      · simp
    have hval := congrArg binWordVal hall
    rw [binWordVal_binExpansion, binWordVal_replicate_true] at hval; omega
  obtain ⟨a, u, hu⟩ := exists_leading_ones_decomp hfalse
  have ha1 : 1 ≤ a := by
    cases a with
    | zero =>
      simp only [List.replicate_zero, List.nil_append] at hu; rw [hu] at hhead; simp at hhead
    | succ _ => omega
  obtain ⟨b, cR, w0, hb1, hcR1, hw⟩ := exists_trailing_ones_zeros_decomp hhead hlast hfalse
  have hpa0 : List.replicate a true ++ [false] <+: binExpansion d :=
    ⟨u, by simpa [List.append_assoc] using hu.symm⟩
  have hs_full : true :: List.replicate cR false ++ List.replicate b true <:+ binExpansion d :=
    ⟨w0, by simpa [List.append_assoc] using hw.symm⟩
  have hL_ab : a + b + 1 ≤ binLength d := by
    by_contra! hlt
    have ha_lt : a < binLength d := by
      have := congrArg List.length hu; simp [length_binExpansion] at this; omega
    have heq : List.replicate a true ++ false :: u =
        (w0 ++ true :: List.replicate cR false) ++ List.replicate b true := hu.symm.trans hw
    have hlen_w : (w0 ++ true :: List.replicate cR false).length = binLength d - b := by
      have := congrArg List.length hw; simp [length_binExpansion] at this ⊢; omega
    have hidx := congrArg (·[a]?) heq
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
      List.getElem?_cons_zero, List.getElem?_append_right (by rw [hlen_w]; omega),
      List.getElem?_eq_getElem (by rw [hlen_w]; simp; omega), List.getElem_replicate] at hidx
    exact Bool.false_ne_true (Option.some.inj hidx)
  rcases Nat.even_or_odd b with hb_even | hb_odd
  · have hb2 : 2 ≤ b := by obtain ⟨r, rfl⟩ := hb_even; omega
    rcases lt_trichotomy a b with hab | hab_eq | hab
    · exact exists_witness_case2 ha1 hab hb_even hL_ab hpa0
        (suffix_zeros_ones_of_le hcR1 hs_full)
    · subst hab_eq
      rcases eq_or_lt_of_le hb2 with rfl | hb_gt2
      · exact exists_witness_a2_b2 hpa0 (suffix_zeros_ones_of_le hcR1 hs_full)
      · have hb4 : 4 ≤ a := by obtain ⟨r, rfl⟩ := hb_even; omega
        have hL2b : 2 * a + 1 ≤ binLength d := by omega
        have hu_len : a ≤ u.length := by
          have := congrArg List.length hu; simp [length_binExpansion] at this; omega
        rcases eq_or_lt_of_le hcR1 with rfl | hcR2
        · exact exists_witness_case5_1 hb4 hb_even hL2b hpa0 hs_full
        · rcases lt_trichotomy cR a with hcb | hcb_eq | hcb
          · rcases Nat.even_or_odd cR with hc_even | hc_odd
            · exact exists_witness_case5_2 hb4 hb_even hcR2 hcb hc_even hL2b hpa0 hs_full
            · have hc3 : 3 ≤ cR := by obtain ⟨r, rfl⟩ := hc_odd; omega
              match u with
              | [] => simp at hu_len; omega
              | true :: u' =>
                exact exists_witness_case5_p1_true hb4 hb_even hL2b
                  ⟨u', by simpa [List.append_assoc] using hu.symm⟩
                  (suffix_zeros_ones_of_le hc3 hs_full)
              | false :: u' =>
                exact exists_witness_case5_3b hb4 hb_even hc3 hcb hc_odd hL2b
                  ⟨u', by simpa [List.append_assoc] using hu.symm⟩ hs_full
          · subst hcb_eq
            match u with
            | [] | [_] => simp at hu_len; omega
            | true :: u' =>
              exact exists_witness_case5_p1_true hb4 hb_even hL2b
                ⟨u', by simpa [List.append_assoc] using hu.symm⟩
                (suffix_zeros_ones_of_le (by omega) hs_full)
            | false :: true :: u' =>
              exact exists_witness_case5_5b hb4 hb_even hL2b
                ⟨u', by simpa [List.append_assoc] using hu.symm⟩
                (suffix_zeros_ones_of_le hb4 hs_full)
            | false :: false :: u' =>
              exact exists_witness_case5_5c hb4 hL2b
                ⟨u', by simpa [List.append_assoc] using hu.symm⟩ hs_full
          · exact exists_witness_case5_4 hb4 hL2b hpa0
              (suffix_zeros_ones_of_le (by omega) hs_full)
    · have hp_b1 : List.replicate (b + 1) true <+: binExpansion d := by
        refine ⟨List.replicate (a - (b + 1)) true ++ false :: u, ?_⟩
        rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_sub_cancel' hab, ← hu]
      rcases eq_or_lt_of_le hcR1 with rfl | hcR2
      · exact exists_witness_case3b hb2 hb_even (by omega) hp_b1 hs_full
      · exact exists_witness_case3a hb2 hb_even (by omega) hp_b1
          (suffix_zeros_ones_of_le hcR2 hs_full)
  · exact exists_witness_case1 hlo hb1 hb_odd (suffix_zeros_ones_of_le hcR1 hs_full)

/-! ### 4. Special Odd Families, Even-Difference Reduction, and Classification -/

private lemma monoProgLenFrom_thueMorse_zero_two_pow_mul (m d : ℕ) :
    monoProgLenFrom TauCeti.thueMorse 0 (2 ^ m * d) =
      monoProgLenFrom TauCeti.thueMorse 0 d := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, monoProgLenFrom_thueMorse_zero_two_mul, ih]

private lemma exists_two_pow_mul_odd {d : ℕ} (hd : 1 ≤ d) :
    ∃ m d', Odd d' ∧ d = 2 ^ m * d' := by
  induction d using Nat.strong_induction_on with | ind d ih =>
    rcases Nat.even_or_odd d with ⟨r, hr⟩ | hodd
    · obtain ⟨m, d', hd', heq⟩ := ih r (by omega) (by omega)
      exact ⟨m + 1, d', hd', by rw [hr, show r + r = 2 * r by omega, heq, pow_succ', mul_assoc]⟩
    · exact ⟨0, d, hodd, by simp⟩

private lemma monoProgLenFrom_thueMorse_zero_one :
    monoProgLenFrom TauCeti.thueMorse 0 1 = (1 : ℕ) := by
  refine (monoProgLenFrom_eq_natCast_iff le_rfl).mpr ⟨fun i hi ↦ ?_, by simp⟩
  obtain rfl : i = 0 := by omega
  simp

private lemma monoProgLenFrom_thueMorse_zero_two_pow_sub_one_of_odd {k : ℕ} (hk : 2 ≤ k)
    (hk_odd : Odd k) :
    monoProgLenFrom TauCeti.thueMorse 0 (2 ^ k - 1) = (1 : ℕ) := by
  refine (monoProgLenFrom_eq_natCast_iff le_rfl).mpr ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    simp
  · rw [zero_add, one_mul, thueMorse_zero, thueMorse_def, digitSum_two_pow_sub_one]
    obtain ⟨r, rfl⟩ := hk_odd; simp [Nat.add_mod]

private lemma monoProgLenFrom_thueMorse_zero_two_pow_sub_one_of_even {k : ℕ} (hk : 2 ≤ k)
    (hk_even : Even k) :
    monoProgLenFrom TauCeti.thueMorse 0 (2 ^ k - 1) = ((2 ^ k - 1 + 4 : ℕ) : ℕ∞) := by
  obtain ⟨r, rfl⟩ := hk_even
  have h4 : 4 ≤ 2 ^ (r + r) := le_two_pow_of (k := 2) (by norm_num) (by omega)
  have h2k_eq : 2 ^ (2 * (r + r)) = 2 ^ (r + r) * 2 ^ (r + r) :=
    npow_split (2 * (r + r)) (r + r) (r + r) (by omega)
  have hk1_lt : 2 ^ (r + r + 1) < 2 ^ (2 * (r + r)) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  rw [show 2 ^ (r + r) - 1 + 4 = 2 ^ (r + r) + 3 by omega]
  refine (monoProgLenFrom_eq_natCast_iff (by omega)).mpr ⟨fun i hi ↦ ?_, ?_⟩
  · rw [zero_add, thueMorse_zero, thueMorse_def]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · by_cases hi_lt : i < 2 ^ (r + r)
      · have hmul : i * (2 ^ (r + r) - 1) =
            2 ^ (r + r) * (i - 1) + (2 ^ (r + r) - 1 - (i - 1)) := by
          zify [show 1 ≤ 2 ^ (r + r) by omega, show 1 ≤ i by omega,
            show i - 1 ≤ 2 ^ (r + r) - 1 by omega]; ring
        have hsum := digitSum_two_pow_sub_one_sub (k := r + r) (x := i - 1) (by omega)
        rw [hmul, digitSum_two_pow_mul_add (by omega)]
        simp [show ((Nat.digits 2 (i - 1)).sum +
            (Nat.digits 2 (2 ^ (r + r) - 1 - (i - 1))).sum) % 2 = 0 by omega]
      · have hcases : i = 2 ^ (r + r) ∨ i = 2 ^ (r + r) + 1 ∨ i = 2 ^ (r + r) + 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [← thueMorse_def, thueMorse_two_pow_mul, thueMorse_def, digitSum_two_pow_sub_one]
          simp [show (r + r) % 2 = 0 by omega]
        · have hmul : (2 ^ (r + r) + 1) * (2 ^ (r + r) - 1) = 2 ^ (2 * (r + r)) - 1 := by
            rw [h2k_eq]; zify [show 1 ≤ 2 ^ (r + r) by omega,
              show 1 ≤ 2 ^ (r + r) * 2 ^ (r + r) by nlinarith]; ring
          rw [hmul, digitSum_two_pow_sub_one]; simp [show 2 * (r + r) % 2 = 0 by omega]
        · have hmul : (2 ^ (r + r) + 2) * (2 ^ (r + r) - 1) =
              2 ^ (2 * (r + r)) * 1 + (2 ^ (r + r) - 2) := by
            rw [h2k_eq]; zify [show 1 ≤ 2 ^ (r + r) by omega, show 2 ≤ 2 ^ (r + r) by omega]; ring
          have hlt2 : 2 ^ (r + r) - 2 < 2 ^ (2 * (r + r)) := by
            have := Nat.pow_lt_pow_right Nat.one_lt_two (show r + r < 2 * (r + r) by omega); omega
          rw [hmul, digitSum_two_pow_mul_add hlt2, show (Nat.digits 2 1).sum = 1 by decide]
          have h := digitSum_two_pow_sub (k := r + r) (c := 2) (by omega) (by omega)
          rw [show (Nat.digits 2 1).sum = 1 by decide] at h
          simp [show (1 + (Nat.digits 2 (2 ^ (r + r) - 2)).sum) % 2 = 0 by omega]
  · rw [zero_add, thueMorse_zero, thueMorse_def]
    have hmul : (2 ^ (r + r) + 3) * (2 ^ (r + r) - 1) =
        2 ^ (2 * (r + r)) * 1 + (2 ^ (r + r + 1) - 3) := by
      have hp1 : 2 ^ (r + r + 1) = 2 ^ (r + r) * 2 := pow_succ 2 (r + r)
      rw [h2k_eq, hp1]
      zify [show 1 ≤ 2 ^ (r + r) by omega, show 3 ≤ 2 ^ (r + r) * 2 by omega]; ring
    rw [hmul, digitSum_two_pow_mul_add (by omega), show (Nat.digits 2 1).sum = 1 by decide]
    have h := digitSum_two_pow_sub (k := r + r + 1) (c := 3) (by omega) (by rw [pow_succ']; omega)
    rw [show (Nat.digits 2 2).sum = 1 by decide] at h
    simp [show (1 + (Nat.digits 2 (2 ^ (r + r + 1) - 3)).sum) % 2 = 1 by omega]

private lemma monoProgLenFrom_thueMorse_zero_two_pow_add_one {k : ℕ} (hk : 2 ≤ k) :
    monoProgLenFrom TauCeti.thueMorse 0 (2 ^ k + 1) = ((2 ^ k + 1 : ℕ) : ℕ∞) := by
  have h4 : 4 ≤ 2 ^ k := le_two_pow_of (k := 2) (by norm_num) hk
  refine (monoProgLenFrom_eq_natCast_iff (by omega)).mpr ⟨fun i hi ↦ ?_, ?_⟩
  · rw [zero_add, thueMorse_zero, thueMorse_def]
    by_cases hi_lt : i < 2 ^ k
    · rw [show i * (2 ^ k + 1) = 2 ^ k * i + i by ring, digitSum_two_pow_mul_add hi_lt]
      simp [show ((Nat.digits 2 i).sum + (Nat.digits 2 i).sum) % 2 = 0 by omega]
    · have hi_eq : i = 2 ^ k := by omega
      subst hi_eq
      rw [← thueMorse_def, thueMorse_two_pow_mul, thueMorse_def,
        digitSum_two_pow_add_one (by omega)]
      decide
  · rw [zero_add, thueMorse_zero, thueMorse_def]
    have hmul : (2 ^ k + 1) * (2 ^ k + 1) = 2 ^ (2 * k) * 1 + (2 ^ (k + 1) * 1 + 1) := by
      rw [show 2 * k = k + k by omega, pow_add, pow_succ']; ring
    have hlt1 : 1 < 2 ^ (k + 1) := by rw [pow_succ']; omega
    have hlt2 : 2 ^ (k + 1) * 1 + 1 < 2 ^ (2 * k) := by
      have hp1 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      have h2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := npow_split (2 * k) k k (by omega)
      nlinarith
    rw [hmul, digitSum_two_pow_mul_add hlt2, digitSum_two_pow_mul_add hlt1,
      show (Nat.digits 2 1).sum = 1 by decide]
    decide

private lemma monoProgLenFrom_thueMorse_zero_six :
    monoProgLenFrom TauCeti.thueMorse 0 6 = ((6 + 1 : ℕ) : ℕ∞) := by
  have h3 := monoProgLenFrom_thueMorse_zero_two_pow_sub_one_of_even (k := 2) le_rfl ⟨1, rfl⟩
  conv_lhs => rw [show (6 : ℕ) = 2 * (2 ^ 2 - 1) by norm_num]
  rw [monoProgLenFrom_thueMorse_zero_two_mul, h3]; norm_num

private lemma odd_case_split {d : ℕ} (hd_odd : Odd d) :
    d = 1 ∨ (∃ k ≥ 2, d = 2 ^ k - 1) ∨ (∃ k ≥ 2, d = 2 ^ k + 1) ∨
      (2 ^ (binLength d - 1) + 1 < d ∧ d < 2 ^ binLength d - 1) := by
  have hd_pos : 0 < d := by obtain ⟨r, rfl⟩ := hd_odd; omega
  rcases lt_or_ge (binLength d) 4 with hlt | hge
  · have hd_lt : d < 8 := (lt_two_pow_binLength d).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (show binLength d ≤ 3 by omega))
    obtain ⟨r, rfl⟩ := hd_odd
    have hr : r ≤ 3 := by omega
    interval_cases r
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨2, le_rfl, by norm_num⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨2, le_rfl, by norm_num⟩))
    · exact Or.inr (Or.inl ⟨3, by omega, by norm_num⟩)
  · have hlo : 2 ^ (binLength d - 1) ≤ d := two_pow_pred_le_of_pos hd_pos
    have hhi : d < 2 ^ binLength d := lt_two_pow_binLength d
    have hne_lo : d ≠ 2 ^ (binLength d - 1) := by
      intro heq
      have hev : Even (2 ^ (binLength d - 1)) := by
        rw [show binLength d - 1 = (binLength d - 2) + 1 by omega, pow_succ']
        exact even_two_mul _
      rw [← heq] at hev; exact (Nat.not_even_iff_odd.mpr hd_odd) hev
    by_cases h1 : d = 2 ^ (binLength d - 1) + 1
    · exact Or.inr (Or.inr (Or.inl ⟨binLength d - 1, by omega, h1⟩))
    · by_cases h2 : d = 2 ^ binLength d - 1
      · exact Or.inr (Or.inl ⟨binLength d, by omega, h2⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

private lemma exists_witness_odd {d : ℕ} (hd_odd : Odd d) :
    ∃ n ≤ d + 4, TauCeti.thueMorse (d * n) = true ∧ (Nat.digits 2 n).sum ≤ 3 := by
  rcases odd_case_split hd_odd with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨hlo, hhi⟩
  · exact ⟨1, by omega, by simp, by decide⟩
  · rcases Nat.even_or_odd k with hk_even | hk_odd
    · have h4 : 4 ≤ 2 ^ k := le_two_pow_of (k := 2) (by norm_num) hk
      have hlen := monoProgLenFrom_thueMorse_zero_two_pow_sub_one_of_even hk hk_even
      have hne := ((monoProgLenFrom_eq_natCast_iff (by omega)).mp hlen).2
      rw [zero_add, thueMorse_zero, Bool.ne_false_iff, mul_comm] at hne
      refine ⟨2 ^ k - 1 + 4, le_rfl, hne, ?_⟩
      rw [show 2 ^ k - 1 + 4 = 2 ^ k * 1 + 3 by omega, digitSum_two_pow_mul_add (by omega)]
      decide
    · have h4 : 4 ≤ 2 ^ k := le_two_pow_of (k := 2) (by norm_num) hk
      refine ⟨1, by omega, ?_, by decide⟩
      rw [mul_one, thueMorse_def, digitSum_two_pow_sub_one]
      obtain ⟨r, rfl⟩ := hk_odd; simp [Nat.add_mod]
  · have h4 : 4 ≤ 2 ^ k := le_two_pow_of (k := 2) (by norm_num) hk
    have hlen := monoProgLenFrom_thueMorse_zero_two_pow_add_one hk
    have hne := ((monoProgLenFrom_eq_natCast_iff (by omega)).mp hlen).2
    rw [zero_add, thueMorse_zero, Bool.ne_false_iff] at hne
    exact ⟨2 ^ k + 1, by omega, hne, by rw [digitSum_two_pow_add_one (by omega)]; omega⟩
  · obtain ⟨m, _, hlt, htm, hs2⟩ := exists_witness_lt_of_odd_generic hd_odd hlo hhi
    exact ⟨m, by omega, by rwa [mul_comm], hs2⟩

private lemma monoProgLenFrom_thueMorse_zero_cases {d : ℕ} (hd : 1 ≤ d) :
    ((∃ k ≥ 2, Even k ∧ d = 2 ^ k - 1) ∧
        monoProgLenFrom TauCeti.thueMorse 0 d = (d + 4 : ℕ)) ∨
      (d = 6 ∧ monoProgLenFrom TauCeti.thueMorse 0 d = (d + 1 : ℕ)) ∨
      ((d = 1 ∨ ∃ k ≥ 2, d = 2 ^ k + 1) ∧
        monoProgLenFrom TauCeti.thueMorse 0 d = (d : ℕ)) ∨
      monoProgLenFrom TauCeti.thueMorse 0 d < (d : ℕ∞) := by
  obtain ⟨m, d', hd'_odd, rfl⟩ := exists_two_pow_mul_odd hd
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [pow_zero, one_mul]
    rcases odd_case_split hd'_odd with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨hlo, hhi⟩
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, monoProgLenFrom_thueMorse_zero_one⟩))
    · rcases Nat.even_or_odd k with hk_even | hk_odd
      · exact Or.inl ⟨⟨k, hk, hk_even, rfl⟩,
          monoProgLenFrom_thueMorse_zero_two_pow_sub_one_of_even hk hk_even⟩
      · refine Or.inr (Or.inr (Or.inr ?_))
        rw [monoProgLenFrom_thueMorse_zero_two_pow_sub_one_of_odd hk hk_odd]
        have h4 : 4 ≤ 2 ^ k := le_two_pow_of (k := 2) (by norm_num) hk
        exact mod_cast (by omega : 1 < 2 ^ k - 1)
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨k, hk, rfl⟩,
        monoProgLenFrom_thueMorse_zero_two_pow_add_one hk⟩))
    · refine Or.inr (Or.inr (Or.inr ?_))
      obtain ⟨n, hn1, hn_lt, htm, _⟩ := exists_witness_lt_of_odd_generic hd'_odd hlo hhi
      exact monoProgLenFrom_lt_natCast_iff.mpr ⟨n, hn1, hn_lt, by simp [htm]⟩
  · have h2m : 2 ≤ 2 ^ m := le_two_pow_of (k := 1) (by norm_num) (by omega)
    by_cases h6 : 2 ^ m * d' = 6
    · exact Or.inr (Or.inl ⟨h6, by rw [h6]; exact monoProgLenFrom_thueMorse_zero_six⟩)
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [monoProgLenFrom_thueMorse_zero_two_pow_mul]
      rcases odd_case_split hd'_odd with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨hlo, hhi⟩
      · rw [monoProgLenFrom_thueMorse_zero_one]; exact mod_cast (by omega : 1 < 2 ^ m * 1)
      · rcases Nat.even_or_odd k with hk_even | hk_odd
        · rw [monoProgLenFrom_thueMorse_zero_two_pow_sub_one_of_even hk hk_even]
          rcases eq_or_lt_of_le hk with rfl | hk3
          · have hm2 : 2 ≤ m := by
              by_contra! hlt1; have hm1 : m = 1 := by omega
              subst hm1; exact h6 (by norm_num)
            have h4m : 4 ≤ 2 ^ m := le_two_pow_of (k := 2) (by norm_num) hm2
            exact mod_cast (by omega : 2 ^ 2 - 1 + 4 < 2 ^ m * (2 ^ 2 - 1))
          · have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := hk_even; omega
            have h16 : 16 ≤ 2 ^ k := le_two_pow_of (k := 4) (by norm_num) hk4
            have h15 : 15 ≤ 2 ^ k - 1 := by omega
            exact mod_cast (by nlinarith : 2 ^ k - 1 + 4 < 2 ^ m * (2 ^ k - 1))
        · rw [monoProgLenFrom_thueMorse_zero_two_pow_sub_one_of_odd hk hk_odd]
          have h4k : 4 ≤ 2 ^ k := le_two_pow_of (k := 2) (by norm_num) hk
          have h3 : 3 ≤ 2 ^ k - 1 := by omega
          exact mod_cast (by nlinarith : 1 < 2 ^ m * (2 ^ k - 1))
      · rw [monoProgLenFrom_thueMorse_zero_two_pow_add_one hk]
        exact mod_cast (by nlinarith : 2 ^ k + 1 < 2 ^ m * (2 ^ k + 1))
      · obtain ⟨n, hn1, hn_lt, htm, _⟩ := exists_witness_lt_of_odd_generic hd'_odd hlo hhi
        exact monoProgLenFrom_lt_natCast_iff.mpr
          ⟨n, hn1, by nlinarith, by simp [htm]⟩

/-! ### 5. Erratum Counterexamples, Sharp Repair, Theorem 1.1, and $L_{0, 1} = 1$ -/

/-- **Source erratum counterexample at $d = 1$** (, line 85): no $n \le 1 + 4$
satisfies $t_{1 \cdot n} = 1$ and $s_2(n) = 3$. -/
theorem not_exists_thueMorse_mul_true_digitSum_eq_three_one :
    ¬ ∃ n ≤ 1 + 4, TauCeti.thueMorse (1 * n) = true ∧ (Nat.digits 2 n).sum = 3 := by
  rintro ⟨n, hn, _, hs2⟩; interval_cases n <;> simp at hs2

/-- **Source erratum counterexample at $d = 2$** (, line 85): no $n \le 2 + 4$
satisfies $t_{2 \cdot n} = 1$ and $s_2(n) = 3$. -/
theorem not_exists_thueMorse_mul_true_digitSum_eq_three_two :
    ¬ ∃ n ≤ 2 + 4, TauCeti.thueMorse (2 * n) = true ∧ (Nat.digits 2 n).sum = 3 := by
  rintro ⟨n, hn, _, hs2⟩; interval_cases n <;> simp at hs2

/-- **Sharp repair of  (line 85)**: for every $d \ge 1$, there exists
$n \le d + 4$ such that $t_{d n} = 1$ and $s_2(n) \le 3$. -/
theorem exists_thueMorse_mul_true_digitSum_le_three {d : ℕ} (hd : 1 ≤ d) :
    ∃ n ≤ d + 4, TauCeti.thueMorse (d * n) = true ∧ (Nat.digits 2 n).sum ≤ 3 := by
  obtain ⟨m, d', hd'_odd, rfl⟩ := exists_two_pow_mul_odd hd
  obtain ⟨n, hn_le, htm, hs2⟩ := exists_witness_odd hd'_odd
  have hd'_le : d' ≤ 2 ^ m * d' := Nat.le_mul_of_pos_left d' (by positivity)
  refine ⟨n, by omega, ?_, hs2⟩
  rwa [mul_assoc, thueMorse_two_pow_mul]

/-- **Theorem 1.1 (, upper bound)**: for every $d \ge 1$,
$A_{\mathbf{t}}(0, d) \le d + 4$. -/
theorem monoProgLenFrom_thueMorse_zero_le {d : ℕ} (hd : 1 ≤ d) :
    monoProgLenFrom TauCeti.thueMorse 0 d ≤ (d + 4 : ℕ) := by
  obtain ⟨n, hn_le, htm, _⟩ := exists_thueMorse_mul_true_digitSum_le_three hd
  have hn_pos : 1 ≤ n := by
    by_contra! h0
    obtain rfl : n = 0 := by omega
    simp at htm
  exact monoProgLenFrom_le_natCast_iff.mpr ⟨n, hn_pos, hn_le, by simp [mul_comm, htm]⟩

/-- **Theorem 1.1 (, part (i))**: for every $d \ge 1$,
$A_{\mathbf{t}}(0, d) = d + 4$ if and only if $d = 2^k - 1$ for some even $k \ge 2$. -/
theorem monoProgLenFrom_thueMorse_zero_eq_add_four_iff {d : ℕ} (hd : 1 ≤ d) :
    monoProgLenFrom TauCeti.thueMorse 0 d = (d + 4 : ℕ) ↔
      ∃ k ≥ 2, Even k ∧ d = 2 ^ k - 1 := by
  constructor
  · intro heq
    rcases monoProgLenFrom_thueMorse_zero_cases hd with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h
    · exact h
    · rw [heq] at h; have := Nat.cast_injective (R := ℕ∞) h; omega
    · rw [heq] at h; have := Nat.cast_injective (R := ℕ∞) h; omega
    · rw [heq] at h; exact absurd h (not_lt_of_ge (mod_cast (by omega : d ≤ d + 4)))
  · rintro ⟨k, hk, hk_even, rfl⟩
    exact monoProgLenFrom_thueMorse_zero_two_pow_sub_one_of_even hk hk_even

/-- **Theorem 1.1 (, part (ii), $d + 3$)**: for every $d \ge 1$,
$A_{\mathbf{t}}(0, d) \ne d + 3$. -/
theorem monoProgLenFrom_thueMorse_zero_ne_add_three {d : ℕ} (hd : 1 ≤ d) :
    monoProgLenFrom TauCeti.thueMorse 0 d ≠ (d + 3 : ℕ) := by
  intro heq
  rcases monoProgLenFrom_thueMorse_zero_cases hd with
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [heq] at h
  · have := Nat.cast_injective (R := ℕ∞) h; omega
  · have := Nat.cast_injective (R := ℕ∞) h; omega
  · have := Nat.cast_injective (R := ℕ∞) h; omega
  · exact absurd h (not_lt_of_ge (mod_cast (by omega : d ≤ d + 3)))

/-- **Theorem 1.1 (, part (ii), $d + 2$)**: for every $d \ge 1$,
$A_{\mathbf{t}}(0, d) \ne d + 2$. -/
theorem monoProgLenFrom_thueMorse_zero_ne_add_two {d : ℕ} (hd : 1 ≤ d) :
    monoProgLenFrom TauCeti.thueMorse 0 d ≠ (d + 2 : ℕ) := by
  intro heq
  rcases monoProgLenFrom_thueMorse_zero_cases hd with
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [heq] at h
  · have := Nat.cast_injective (R := ℕ∞) h; omega
  · have := Nat.cast_injective (R := ℕ∞) h; omega
  · have := Nat.cast_injective (R := ℕ∞) h; omega
  · exact absurd h (not_lt_of_ge (mod_cast (by omega : d ≤ d + 2)))

/-- **Theorem 1.1 (, part (iii))**: for every $d \ge 1$,
$A_{\mathbf{t}}(0, d) = d + 1$ if and only if $d = 6$. -/
theorem monoProgLenFrom_thueMorse_zero_eq_add_one_iff {d : ℕ} (hd : 1 ≤ d) :
    monoProgLenFrom TauCeti.thueMorse 0 d = (d + 1 : ℕ) ↔ d = 6 := by
  constructor
  · intro heq
    rcases monoProgLenFrom_thueMorse_zero_cases hd with ⟨_, h⟩ | ⟨h6, _⟩ | ⟨_, h⟩ | h
    · rw [heq] at h; have := Nat.cast_injective (R := ℕ∞) h; omega
    · exact h6
    · rw [heq] at h; have := Nat.cast_injective (R := ℕ∞) h; omega
    · rw [heq] at h; exact absurd h (not_lt_of_ge (mod_cast (by omega : d ≤ d + 1)))
  · rintro rfl; exact monoProgLenFrom_thueMorse_zero_six

/-- **Theorem 1.1 (, part (iv))**: for every $d \ge 1$,
$A_{\mathbf{t}}(0, d) = d$ if and only if $d = 1$ or $d = 2^k + 1$ for some $k \ge 2$. -/
theorem monoProgLenFrom_thueMorse_zero_eq_self_iff {d : ℕ} (hd : 1 ≤ d) :
    monoProgLenFrom TauCeti.thueMorse 0 d = (d : ℕ) ↔ d = 1 ∨ ∃ k ≥ 2, d = 2 ^ k + 1 := by
  constructor
  · intro heq
    rcases monoProgLenFrom_thueMorse_zero_cases hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h0, _⟩ | h
    · rw [heq] at h; have := Nat.cast_injective (R := ℕ∞) h; omega
    · rw [heq] at h; have := Nat.cast_injective (R := ℕ∞) h; omega
    · exact h0
    · rw [heq] at h; exact absurd h (lt_irrefl _)
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact monoProgLenFrom_thueMorse_zero_one
    · exact monoProgLenFrom_thueMorse_zero_two_pow_add_one hk

/-- **Theorem 1.1 (, full sharp statement)**: complete characterization of
$A_{\mathbf{t}}(0, d)$ for all $d \ge 1$ together with the sharp $s_2(n) \le 3$ witness bound. -/
theorem mss11_thueMorse_zero {d : ℕ} (hd : 1 ≤ d) :
    monoProgLenFrom TauCeti.thueMorse 0 d ≤ (d + 4 : ℕ) ∧
      (monoProgLenFrom TauCeti.thueMorse 0 d = (d + 4 : ℕ) ↔
        ∃ k ≥ 2, Even k ∧ d = 2 ^ k - 1) ∧
      monoProgLenFrom TauCeti.thueMorse 0 d ≠ (d + 3 : ℕ) ∧
      monoProgLenFrom TauCeti.thueMorse 0 d ≠ (d + 2 : ℕ) ∧
      (monoProgLenFrom TauCeti.thueMorse 0 d = (d + 1 : ℕ) ↔ d = 6) ∧
      (monoProgLenFrom TauCeti.thueMorse 0 d = (d : ℕ) ↔
        d = 1 ∨ ∃ k ≥ 2, d = 2 ^ k + 1) ∧
      ∃ n ≤ d + 4, TauCeti.thueMorse (d * n) = true ∧ (Nat.digits 2 n).sum ≤ 3 :=
  ⟨monoProgLenFrom_thueMorse_zero_le hd,
    monoProgLenFrom_thueMorse_zero_eq_add_four_iff hd,
    monoProgLenFrom_thueMorse_zero_ne_add_three hd,
    monoProgLenFrom_thueMorse_zero_ne_add_two hd,
    monoProgLenFrom_thueMorse_zero_eq_add_one_iff hd,
    monoProgLenFrom_thueMorse_zero_eq_self_iff hd,
    exists_thueMorse_mul_true_digitSum_le_three hd⟩

/-- **Theorem 1.1 (, `patternProgLenFrom` alias)**: full sharp statement
expressed via `patternProgLenFrom [true] 0 d`. -/
theorem mss11_patternProgLenFrom_zero {d : ℕ} (hd : 1 ≤ d) :
    patternProgLenFrom [true] 0 d ≤ (d + 4 : ℕ) ∧
      (patternProgLenFrom [true] 0 d = (d + 4 : ℕ) ↔
        ∃ k ≥ 2, Even k ∧ d = 2 ^ k - 1) ∧
      patternProgLenFrom [true] 0 d ≠ (d + 3 : ℕ) ∧
      patternProgLenFrom [true] 0 d ≠ (d + 2 : ℕ) ∧
      (patternProgLenFrom [true] 0 d = (d + 1 : ℕ) ↔ d = 6) ∧
      (patternProgLenFrom [true] 0 d = (d : ℕ) ↔
        d = 1 ∨ ∃ k ≥ 2, d = 2 ^ k + 1) ∧
      ∃ n ≤ d + 4, patternWord [true] (d * n) = true ∧ (Nat.digits 2 n).sum ≤ 3 := by
  simpa only [patternProgLenFrom_singleton_true, patternWord_singleton_true] using
    mss11_thueMorse_zero hd

/-- **Section 6 (`L_{0, 1} = 1`)**: the asymptotic upper limit
$L_{0, 1} = \limsup_{d \to \infty} A_1(0, d) / d$ equals $1$ in `ℝ≥0∞`. -/
theorem limsupProgRatioFromZero_singleton_true :
    limsupProgRatioFromZero [true] = 1 := by
  rw [limsupProgRatioFromZero_def]
  set f : ℕ → ℝ≥0∞ := fun d ↦
    ENat.toENNReal (patternProgLenFrom [true] 0 d) / (d : ℝ≥0∞)
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / (ε : ℝ))
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop (max 1 N)] with d hd
    have hd1 : 1 ≤ d := (le_max_left 1 N).trans hd
    have hdN : N ≤ d := (le_max_right 1 N).trans hd
    have hd_ne : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
    have hle : ENat.toENNReal (patternProgLenFrom [true] 0 d) ≤ (d : ℝ≥0∞) + 4 := by
      have h := monoProgLenFrom_thueMorse_zero_le hd1
      rw [← patternProgLenFrom_singleton_true] at h
      simpa [Nat.cast_add] using ENat.toENNReal_le.mpr h
    have h4le : (4 : ℝ≥0∞) ≤ (ε : ℝ≥0∞) * (d : ℝ≥0∞) := by
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hreal : (4 : ℝ) ≤ (ε : ℝ) * (d : ℝ) := by
        have h1 : (4 : ℝ) < (ε : ℝ) * (N : ℝ) := by
          have := (div_lt_iff₀ hε_pos).mp hN; linarith
        have h2 : (N : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hdN
        nlinarith
      have hnn : (4 : NNReal) ≤ ε * (d : NNReal) := by exact_mod_cast hreal
      exact_mod_cast hnn
    dsimp only [f]
    rw [ENNReal.div_le_iff_le_mul (Or.inl hd_ne) (Or.inl hd_top), add_mul, one_mul]
    exact hle.trans (add_le_add le_rfl h4le)
  · refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [Filter.frequently_atTop]
    intro N
    set k := 2 * (N + 1)
    have hk2 : 2 ≤ k := by omega
    have hke : Even k := ⟨N + 1, by omega⟩
    have hpow_gt : N + 1 < 2 ^ k :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    refine ⟨2 ^ k - 1, by omega, ?_⟩
    dsimp only [f]
    rw [patternProgLenFrom_singleton_true,
      monoProgLenFrom_thueMorse_zero_two_pow_sub_one_of_even hk2 hke, ENat.toENNReal_coe]
    have hne : ((2 ^ k - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htop : ((2 ^ k - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl htop), one_mul]
    exact_mod_cast (by omega : 2 ^ k - 1 ≤ 2 ^ k - 1 + 4)

end Papers.arxiv_2204_05287
