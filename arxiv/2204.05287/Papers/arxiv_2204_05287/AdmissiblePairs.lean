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

/-!
# Admissible Pairs, Iterative Branching, and Section 3 Lemmas (`arxiv-2204.05287`)

Special differences $d = 2^k - 1$, $d = 39$, and $d = 2^k + 1$, the admissible-pair framework,
the iterative prefix-suffix branching algorithm and fast kernel tree verifier, and the analytical
lemmas on the infinite problematic families for Bartosz Sobolewski, *On monochromatic arithmetic
progressions in binary words associated with pattern sequences* (`arXiv:2204.05287v2`, Sections
3.1–3.4).

## Main declarations
- `Papers.arxiv_2204_05287.rudinShapiro_mul_two_pow_sub_one`,
  `Papers.arxiv_2204_05287.rudinShapiro_two_pow_mul_two_pow_sub_one`,
  `Papers.arxiv_2204_05287.rudinShapiro_two_pow_pred_add_one_mul_two_pow_sub_one`,
  `Papers.arxiv_2204_05287.monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_odd`,
  `Papers.arxiv_2204_05287.monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_even`,
  `Papers.arxiv_2204_05287.monoProgLenFrom_rudinShapiro_zero_thirty_nine`,
  `Papers.arxiv_2204_05287.monoProgLenFrom_rudinShapiro_zero_two_pow_add_one`.
- `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible`,
  `Papers.arxiv_2204_05287.admissibleSuffixWord`,
  `Papers.arxiv_2204_05287.admissibleSumWord`,
  `Papers.arxiv_2204_05287.not_isAdmissiblePair_main_idea_counterexample`,
  `Papers.arxiv_2204_05287.isAdmissiblePair_of_main_idea`,
  `Papers.arxiv_2204_05287.isAdmissiblePair_of_main_idea_of_ne`,
  `Papers.arxiv_2204_05287.main_idea_conditions_of_ne_binWordVal`,
  `Papers.arxiv_2204_05287.two_le_of_main_idea_cond_a`,
  `Papers.arxiv_2204_05287.checkMainIdea`,
  `Papers.arxiv_2204_05287.isAdmissiblePair_of_checkMainIdea_eq_true`,
  `Papers.arxiv_2204_05287.isAdmissiblePair_example_basic_concept`,
  `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_lt_example_basic_concept`.

## Source correspondence
Corresponds to `Monochromatic_arithmetic_progressions.tex`:
-  (, line 232 $d = 39$,
  ): `rudinShapiro_mul_two_pow_sub_one`,
  `monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_odd`,
  `monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_even`,
  `monoProgLenFrom_rudinShapiro_zero_thirty_nine`,
  `monoProgLenFrom_rudinShapiro_zero_two_pow_add_one`.
- , , , Remark 3:
  `two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible`, `admissibleSuffixWord`,
  `admissibleSumWord`, `not_isAdmissiblePair_main_idea_counterexample`,
  `isAdmissiblePair_of_main_idea`, `isAdmissiblePair_of_main_idea_of_ne`,
  `main_idea_conditions_of_ne_binWordVal`, `two_le_of_main_idea_cond_a`,
  `checkMainIdea`, `isAdmissiblePair_of_checkMainIdea_eq_true`,
  `isAdmissiblePair_example_basic_concept`.

## Formalization Notes
In `arXiv:2204.05287v2`, Lemma 3.4 (, lines 287–296) omits the boundary
guard at $d = [p]_2$ when $p = s$ and $\ell(j) = i - 1$: for $p = s = 101$, $i = 2$, $j = 1$,
all hypotheses (a)–(c) hold ($2^{-1} \cdot 1 < 2^{-3} \cdot 5$, $\sigma = 101$, $\gamma = 1111$,
$|p|_{11} + |\sigma|_{11} + |\gamma|_{11} = 3$, no carry into the leftmost bit of $\sigma$), yet
$d = 5 \in D(101, 101)$ violates (A1) ($2 (2^{3 - 2} \cdot 1 + 1) = 6 \not< 5$) and has
$A_{\mathbf{r}}(0, 5) = 3 \not< 5 / 2$ (`not_isAdmissiblePair_main_idea_counterexample`). Under
the original hypotheses, (A1) and (A2) hold for every $d \in D(p, s) \setminus \{[p]_2\}$
(`main_idea_conditions_of_ne_binWordVal`), hence for all $d \in D(p, s)$ whenever $p \ne s$
(`isAdmissiblePair_of_main_idea_of_ne`) or when $p = s \implies 2(2^{|p|-i} j + 1) < [p]_2$
(`isAdmissiblePair_of_main_idea`).
-/

public section
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Word-Occurrence Helpers and Section 3.1 Special Differences -/

private lemma rudinShapiro_eq_decide_patternCount (n : ℕ) :
    TauCeti.rudinShapiro n = decide (patternCount [true, true] n % 2 = 1) :=
  (patternWord_pair_true n).symm.trans (patternWord_def [true, true] n)

private lemma wordOccurrenceCount_pair_true_cons_false (w : List Bool) :
    InfiniteWord.wordOccurrenceCount [true, true] (false :: w) =
      InfiniteWord.wordOccurrenceCount [true, true] w := by
  cases w with
  | nil => decide
  | cons b rest =>
    simpa [show InfiniteWord.wordOccurrenceCount [true, true] [false, b] = 0 by cases b <;> decide]
      using wordOccurrenceCount_pair_true_append_singleton [false] b rest

private lemma wordOccurrenceCount_pair_true_snoc_false (w : List Bool) :
    InfiniteWord.wordOccurrenceCount [true, true] (w ++ [false]) =
      InfiniteWord.wordOccurrenceCount [true, true] w := by
  rw [← wordOccurrenceCount_reverse [true, true] (w ++ [false]), List.reverse_append,
    ← wordOccurrenceCount_reverse [true, true] w]
  simpa using wordOccurrenceCount_pair_true_cons_false w.reverse

private lemma wordOccurrenceCount_pair_true_false_append (u v : List Bool) :
    InfiniteWord.wordOccurrenceCount [true, true] (u ++ false :: v) =
      InfiniteWord.wordOccurrenceCount [true, true] u +
        InfiniteWord.wordOccurrenceCount [true, true] v := by
  rw [show u ++ false :: v = u ++ [false] ++ v by simp,
    wordOccurrenceCount_pair_true_append_singleton, wordOccurrenceCount_pair_true_snoc_false,
    show [false] ++ v = false :: v from rfl, wordOccurrenceCount_pair_true_cons_false]

private lemma wordOccurrenceCount_pair_true_replicate_false_append (k : ℕ) (w : List Bool) :
    InfiniteWord.wordOccurrenceCount [true, true] (List.replicate k false ++ w) =
      InfiniteWord.wordOccurrenceCount [true, true] w := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append,
      wordOccurrenceCount_pair_true_cons_false, ih]

private lemma wordOccurrenceCount_pair_true_replicate_false (k : ℕ) :
    InfiniteWord.wordOccurrenceCount [true, true] (List.replicate k false) = 0 := by
  simpa using wordOccurrenceCount_pair_true_replicate_false_append k []

private lemma wordOccurrenceCount_pair_true_replicate_true (k : ℕ) :
    InfiniteWord.wordOccurrenceCount [true, true] (List.replicate k true) = k - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      rw [show List.replicate (m + 2) true = [true] ++ [true] ++ List.replicate m true by
          simp [List.replicate_succ],
        wordOccurrenceCount_pair_true_append_singleton, List.singleton_append]
      have h1 : InfiniteWord.wordOccurrenceCount [true, true] [true, true] = 1 := by decide
      rw [h1, show [true] ++ List.replicate m true = List.replicate (m + 1) true by
          simp [List.replicate_succ], ih]
      omega

private lemma patternCount_pair_true_eq (n : ℕ) :
    patternCount [true, true] n = InfiniteWord.wordOccurrenceCount [true, true] (binExpansion n) :=
  by rw [patternCount_def]; simp

private lemma patternCount_pair_true_binWordVal (w : List Bool) :
    patternCount [true, true] (binWordVal w) = InfiniteWord.wordOccurrenceCount [true, true] w := by
  have hpad := paddedBinWord_eq_replicate_append_binExpansion (binWordVal_lt_two_pow w)
  rw [paddedBinWord_binWordVal] at hpad
  conv_rhs => rw [hpad]
  rw [wordOccurrenceCount_pair_true_replicate_false_append, patternCount_pair_true_eq]

private def rudinShapiroFastAux : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | _ + 1, 1 => false
  | fuel + 1, m + 2 =>
    if (m + 2) % 4 = 3 then !rudinShapiroFastAux fuel ((m + 2) / 2)
    else rudinShapiroFastAux fuel ((m + 2) / 2)

private lemma rudinShapiro_eq_fastAux (fuel n : ℕ) (hn : n < 2 ^ fuel) :
    TauCeti.rudinShapiro n = rudinShapiroFastAux fuel n := by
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
      rw [rudinShapiro_def, rudinShapiroFastAux, ih _ hq]

private lemma rudinShapiro_eq_fast (n : ℕ) :
    TauCeti.rudinShapiro n = rudinShapiroFastAux n n :=
  rudinShapiro_eq_fastAux n n Nat.lt_two_pow_self

private lemma rudinShapiro_odd_mul_two_pow_sub_one {k n : ℕ} (hk : 3 ≤ k) (hodd : Odd n)
    (hn : n < 2 ^ (k - 1)) :
    TauCeti.rudinShapiro (n * (2 ^ k - 1)) = decide ((k - 1) % 2 = 1) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm_lt : m < 2 ^ (k - 2) := by
    have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    omega
  set w := paddedBinWord (k - 2) m
  have hw_len : w.length = k - 2 := length_paddedBinWord _ _
  have hw_val : binWordVal w = m := by
    rw [binWordVal_paddedBinWord, Nat.mod_eq_of_lt hm_lt]
  have hnot_val : binWordVal (bitNotWord w) + m = 2 ^ (k - 2) - 1 := by
    simpa [hw_len, hw_val] using binWordVal_bitNotWord w
  set u := [false] ++ w ++ [false]
  set v := [true] ++ bitNotWord w ++ [true]
  have hu_val : binWordVal u = 2 * m := by simp [u, hw_val]
  have hv_len : v.length = k := by simp [v, hw_len]; omega
  have hv_val : binWordVal v = 2 ^ k - 1 - 2 * m := by
    have hp1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    have hp2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
    have hv_eq : v = true :: (bitNotWord w ++ [true]) := by simp [v]
    rw [hv_eq, binWordVal_cons, List.length_append, length_bitNotWord, List.length_singleton,
      hw_len, Bool.toNat_true, mul_one, binWordVal_snoc, Bool.toNat_true,
      show k - 2 + 1 = k - 1 by omega]
    omega
  have hprod : (2 * m + 1) * (2 ^ k - 1) = binWordVal (u ++ v) := by
    rw [binWordVal_append, hv_len, hu_val, hv_val]
    have h2m_le : 2 * m ≤ 2 ^ k - 1 := by
      have hp : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      omega
    zify [h2m_le, @Nat.one_le_two_pow k]
    ring
  have hcount : patternCount [true, true] ((2 * m + 1) * (2 ^ k - 1)) =
      InfiniteWord.wordOccurrenceCount [true, true] u +
        InfiniteWord.wordOccurrenceCount [false, false] u := by
    rw [hprod, patternCount_pair_true_binWordVal]
    have huv : u ++ v = ([false] ++ w) ++ false :: v := by simp [u]
    rw [huv, wordOccurrenceCount_pair_true_false_append,
      ← wordOccurrenceCount_pair_true_snoc_false ([false] ++ w)]
    have hnot : v = bitNotWord u := by simp [u, v]
    have hpair_not : ([true, true] : List Bool) = bitNotWord [false, false] := by simp
    rw [hnot, hpair_not, wordOccurrenceCount_bitNotWord]
  have hsum := sum_wordOccurrenceCount_two_eq_pred (u := u) (by simp [u])
  have h01 : InfiniteWord.wordOccurrenceCount [false, true] u =
      InfiniteWord.wordOccurrenceCount [true, false] u :=
    wordOccurrenceCount_zero_one_eq_one_zero w
  have hu_len : u.length = k := by simp [u, hw_len]; omega
  rw [rudinShapiro_eq_decide_patternCount, hcount]
  rw [hu_len, h01] at hsum
  exact decide_eq_decide.mpr (by omega)

/-- **Proposition 3.1 (part 1)**: for $k \ge 3$, $d = 2^k - 1$, and $1 \le n \le 2^{k - 1}$, one
has $r_{n d} = (k - 1) \bmod 2$. -/
theorem rudinShapiro_mul_two_pow_sub_one {k n : ℕ} (hk : 3 ≤ k) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ (k - 1)) :
    TauCeti.rudinShapiro (n * (2 ^ k - 1)) = decide ((k - 1) % 2 = 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
    · rw [show (m + m) * (2 ^ k - 1) = 2 * (m * (2 ^ k - 1)) by ring, rudinShapiro_two_mul]
      exact ih m (by omega) (by omega) (by omega)
    · have hne : n ≠ 2 ^ (k - 1) := by
        rintro rfl
        have hev : Even (2 ^ (k - 1)) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
          exact even_two_mul _
        exact (Nat.not_odd_iff_even.mpr hev) hodd
      exact rudinShapiro_odd_mul_two_pow_sub_one hk hodd (lt_of_le_of_ne hn2 hne)

/-- **Proposition 3.1 (dyadic chain)**: for $k \ge 3$ and $m \le k - 1$,
$r_{2^m (2^k - 1)} = (k - 1) \bmod 2$. -/
theorem rudinShapiro_two_pow_mul_two_pow_sub_one {k m : ℕ} (hk : 3 ≤ k) (hm : m ≤ k - 1) :
    TauCeti.rudinShapiro (2 ^ m * (2 ^ k - 1)) = decide ((k - 1) % 2 = 1) :=
  rudinShapiro_mul_two_pow_sub_one hk Nat.one_le_two_pow (Nat.pow_le_pow_right Nat.zero_lt_two hm)

/-- **Proposition 3.1 (part 2, step $2^{k-1} + 1$)**: for $k \ge 3$,
$r_{(2^{k - 1} + 1)(2^k - 1)} = k \bmod 2$. -/
theorem rudinShapiro_two_pow_pred_add_one_mul_two_pow_sub_one {k : ℕ} (hk : 3 ≤ k) :
    TauCeti.rudinShapiro ((2 ^ (k - 1) + 1) * (2 ^ k - 1)) = decide (k % 2 = 1) := by
  set w := [true] ++ List.replicate k false ++ List.replicate (k - 1) true
  have hw_val : (2 ^ (k - 1) + 1) * (2 ^ k - 1) = binWordVal w := by
    have hw_eq : w = true :: (List.replicate k false ++ List.replicate (k - 1) true) := by simp [w]
    rw [hw_eq, binWordVal_cons, List.length_append, List.length_replicate, List.length_replicate,
      Bool.toNat_true, mul_one, binWordVal_append, binWordVal_replicate_false, mul_zero, zero_add,
      binWordVal_replicate_true, show 2 ^ (k + (k - 1)) = 2 ^ (k - 1) * 2 ^ k by
        rw [← pow_add, add_comm]]
    have hp1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hp2 : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hp3 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    zify [hp2, hp3, @Nat.one_le_two_pow k]
    rw [show (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) by exact_mod_cast hp1]
    ring
  have hcount : patternCount [true, true] ((2 ^ (k - 1) + 1) * (2 ^ k - 1)) = k - 2 := by
    rw [hw_val, patternCount_pair_true_binWordVal]
    have hsplit : w = [true] ++ false :: (List.replicate (k - 1) false ++
        List.replicate (k - 1) true) := by
      have hk_eq : List.replicate k false = false :: List.replicate (k - 1) false := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, List.replicate_succ]
      simp [w, hk_eq]
    rw [hsplit, wordOccurrenceCount_pair_true_false_append,
      wordOccurrenceCount_pair_true_replicate_false_append,
      wordOccurrenceCount_pair_true_replicate_true]
    have h1 : InfiniteWord.wordOccurrenceCount [true, true] [true] = 0 := by decide
    omega
  rw [rudinShapiro_eq_decide_patternCount, hcount]
  exact decide_eq_decide.mpr (by omega)

/-- **Proposition 3.1 (consequence)**: if $k \ge 3$ is odd, then
$A_{\mathbf{r}}(0, 2^k - 1) = 2^{k - 1} + 1$. -/
theorem monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_odd {k : ℕ} (hk : 3 ≤ k)
    (hodd : Odd k) :
    monoProgLenFrom TauCeti.rudinShapiro 0 (2 ^ k - 1) = ((2 ^ (k - 1) + 1 : ℕ) : ℕ∞) := by
  obtain ⟨m, rfl⟩ := hodd
  rw [monoProgLenFrom_eq_natCast_iff (Nat.le_add_left 1 _)]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · rw [zero_add, rudinShapiro_mul_two_pow_sub_one hk (Nat.pos_of_ne_zero hi0) (by omega),
        rudinShapiro_zero]
      simp
  · rw [zero_add, rudinShapiro_two_pow_pred_add_one_mul_two_pow_sub_one hk, rudinShapiro_zero]
    simp [show (2 * m + 1) % 2 = 1 by omega]

/-- **Proposition 3.1 (doubled form)**: if $k \ge 3$ is odd and $d = 2^k - 1$, then
$2 A_{\mathbf{r}}(0, d) = d + 3$. -/
theorem two_mul_monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_odd {k : ℕ} (hk : 3 ≤ k)
    (hodd : Odd k) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 (2 ^ k - 1) = ((2 ^ k - 1 + 3 : ℕ) : ℕ∞) := by
  rw [monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_odd hk hodd]
  have hp : 2 * 2 ^ (k - 1) = 2 ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  exact_mod_cast (by omega : 2 * (2 ^ (k - 1) + 1) = 2 ^ k - 1 + 3)

/-- For even $k \ge 2$, $r_{2^k - 1} = 1$ (`true`). -/
theorem rudinShapiro_two_pow_sub_one_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    TauCeti.rudinShapiro (2 ^ k - 1) = true := by
  obtain ⟨m, rfl⟩ := heven
  rw [rudinShapiro_eq_decide_patternCount, patternCount_pair_true_eq, binExpansion_two_pow_sub_one,
    wordOccurrenceCount_pair_true_replicate_true]
  simp [show (m + m - 1) % 2 = 1 by omega]

/-- For even $k \ge 2$, $A_{\mathbf{r}}(0, 2^k - 1) = 1$. -/
theorem monoProgLenFrom_rudinShapiro_zero_two_pow_sub_one_of_even {k : ℕ} (hk : 2 ≤ k)
    (heven : Even k) : monoProgLenFrom TauCeti.rudinShapiro 0 (2 ^ k - 1) = 1 := by
  refine (monoProgLenFrom_eq_natCast_iff (L := 1) le_rfl).mpr ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    simp
  · simp [rudinShapiro_two_pow_sub_one_of_even hk heven]

/-- Direct evaluation $A_{\mathbf{r}}(0, 39) = 21$ (`Monochromatic_arithmetic_progressions.tex`,
line 232). -/
theorem monoProgLenFrom_rudinShapiro_zero_thirty_nine :
    monoProgLenFrom TauCeti.rudinShapiro 0 39 = 21 := by
  rw [funext rudinShapiro_eq_fast, show (21 : ℕ∞) = ((21 : ℕ) : ℕ∞) from rfl,
    monoProgLenFrom_eq_natCast_iff (by decide)]
  decide

/-- Doubled form $2 A_{\mathbf{r}}(0, 39) = 39 + 3$ at $d = 39$. -/
theorem two_mul_monoProgLenFrom_rudinShapiro_zero_thirty_nine :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 39 = ((39 + 3 : ℕ) : ℕ∞) := by
  rw [monoProgLenFrom_rudinShapiro_zero_thirty_nine]; rfl

/-- **Proposition 3.2 (step 1)**: for $k \ge 2$ and $n < 2^{k - 1} + 1$,
$r_{n (2^k + 1)} = 0$ (`false`). -/
theorem rudinShapiro_mul_two_pow_add_one_of_lt {k n : ℕ} (hk : 2 ≤ k) (hn : n < 2 ^ (k - 1) + 1) :
    TauCeti.rudinShapiro (n * (2 ^ k + 1)) = false := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
      · rw [show (m + m) * (2 ^ k + 1) = 2 * (m * (2 ^ k + 1)) by ring, rudinShapiro_two_mul]
        exact ih m (by omega) (by omega)
      · have hn_lt : n < 2 ^ (k - 1) := by
          have hev : Even (2 ^ (k - 1)) := by
            rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']; exact even_two_mul _
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | rfl
          · exact hlt
          · exact absurd hodd (Nat.not_odd_iff_even.mpr hev)
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have hn_lt_k : n < 2 ^ k := hn_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
        have hbl_le : binLength n ≤ k - 1 := by
          by_contra! hgt
          have hle := two_pow_pred_le_of_pos hn_pos
          have hp := Nat.pow_le_pow_right Nat.zero_lt_two (show k - 1 ≤ binLength n - 1 by omega)
          omega
        have hexp : binExpansion (n * (2 ^ k + 1)) =
            binExpansion n ++ (List.replicate (k - binLength n) false ++ binExpansion n) := by
          rw [show n * (2 ^ k + 1) = 2 ^ k * n + n by ring,
            binExpansion_two_pow_mul_add hn_pos hn_lt_k,
            paddedBinWord_eq_replicate_append_binExpansion hn_lt_k, ← length_binExpansion]
        have hrep : List.replicate (k - binLength n) false =
            false :: List.replicate (k - binLength n - 1) false := by
          conv_lhs => rw [show k - binLength n = (k - binLength n - 1) + 1 by omega,
            List.replicate_succ]
        rw [rudinShapiro_eq_decide_patternCount, patternCount_pair_true_eq, hexp, hrep,
          List.cons_append, wordOccurrenceCount_pair_true_false_append,
          wordOccurrenceCount_pair_true_replicate_false_append]
        simp only [decide_eq_false_iff_not]
        omega

/-- **Proposition 3.2 (step 2)**: for $k \ge 2$, $r_{(2^{k - 1} + 1)(2^k + 1)} = 1$ (`true`). -/
theorem rudinShapiro_two_pow_pred_add_one_mul_two_pow_add_one {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.rudinShapiro ((2 ^ (k - 1) + 1) * (2 ^ k + 1)) = true := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [rudinShapiro_eq_fast]; decide
  · set u := List.replicate (k - 2) false ++ [true]
    set w := [true] ++ List.replicate (k - 2) false ++ [true, true] ++ u
    have hu_len : u.length = k - 1 := by simp [u]; omega
    have hu_val : binWordVal u = 1 := by simp [u]
    have hw_val : (2 ^ (k - 1) + 1) * (2 ^ k + 1) = binWordVal w := by
      have hval_pref : binWordVal ([true] ++ List.replicate (k - 2) false) = 2 ^ (k - 2) := by
        simp [List.length_replicate]
      have hval_11 : binWordVal [true, true] = 3 := by
        rw [binWordVal_cons, binWordVal_singleton]; decide
      rw [show w = ([true] ++ List.replicate (k - 2) false) ++ ([true, true] ++ u) by
          simp [w, List.append_assoc],
        binWordVal_append, hval_pref, binWordVal_append, hval_11, hu_val, List.length_append,
        List.length_cons, List.length_singleton, hu_len]
      have hp1 : 2 ^ (1 + 1 + (k - 1)) * 2 ^ (k - 2) = 2 ^ (k - 1) * 2 ^ k := by
        rw [← pow_add, ← pow_add, show 1 + 1 + (k - 1) + (k - 2) = (k - 1) + k by omega]
      have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hp1, hk1]; ring
    rw [rudinShapiro_eq_decide_patternCount, hw_val, patternCount_pair_true_binWordVal]
    have hrep : List.replicate (k - 2) false = false :: List.replicate (k - 3) false := by
      conv_lhs => rw [show k - 2 = (k - 3) + 1 by omega, List.replicate_succ]
    have hw_eq : w = [true] ++ false :: (List.replicate (k - 3) false ++
        ([true, true] ++ false :: (List.replicate (k - 3) false ++ [true]))) := by
      simp [w, u, hrep, List.append_assoc]
    rw [hw_eq, wordOccurrenceCount_pair_true_false_append,
      wordOccurrenceCount_pair_true_replicate_false_append,
      wordOccurrenceCount_pair_true_false_append,
      wordOccurrenceCount_pair_true_replicate_false_append]
    decide

/-- **Proposition 3.2**: for $k \ge 2$ and $d = 2^k + 1$,
$A_{\mathbf{r}}(0, d) = 2^{k - 1} + 1$. -/
theorem monoProgLenFrom_rudinShapiro_zero_two_pow_add_one {k : ℕ} (hk : 2 ≤ k) :
    monoProgLenFrom TauCeti.rudinShapiro 0 (2 ^ k + 1) = ((2 ^ (k - 1) + 1 : ℕ) : ℕ∞) := by
  rw [monoProgLenFrom_eq_natCast_iff (Nat.le_add_left 1 _)]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [zero_add, rudinShapiro_mul_two_pow_add_one_of_lt hk hi, rudinShapiro_zero]
  · rw [zero_add, rudinShapiro_two_pow_pred_add_one_mul_two_pow_add_one hk, rudinShapiro_zero]
    decide

/-- **Proposition 3.2 (doubled form)**: for $k \ge 2$ and $d = 2^k + 1$,
$2 A_{\mathbf{r}}(0, d) = d + 1$. -/
theorem two_mul_monoProgLenFrom_rudinShapiro_zero_two_pow_add_one {k : ℕ} (hk : 2 ≤ k) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 (2 ^ k + 1) = ((2 ^ k + 1 + 1 : ℕ) : ℕ∞) := by
  rw [monoProgLenFrom_rudinShapiro_zero_two_pow_add_one hk]
  have hp : 2 * 2 ^ (k - 1) = 2 ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  exact_mod_cast (by omega : 2 * (2 ^ (k - 1) + 1) = 2 ^ k + 1 + 1)

/-! ### 2. Admissible Pairs and Lemma 3.4 -/

/-- **Proposition 3.3**: if $(p, s)$ admits an admissible pair $(i, j)$,
then every $d \in D(p, s)$ satisfies $2 A_{\mathbf{r}}(0, d) < d$. -/
theorem two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible {p s : List Bool}
    (hadm : ∃ i j : ℕ, IsAdmissiblePair p s i j) {d : ℕ} (hd : d ∈ binPrefixSuffixSet p s) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  obtain ⟨i, j, hpair⟩ := hadm
  obtain ⟨_, _, hj_odd, hall⟩ := isAdmissiblePair_iff.mp hpair
  obtain ⟨ha1, ha2⟩ := hall d hd
  have hj_pos : 1 ≤ j := hj_odd.pos
  set N := 2 ^ (binLength d - i) * j + 1
  have hle : monoProgLenFrom TauCeti.rudinShapiro 0 d ≤ (N : ℕ∞) := by
    rw [monoProgLenFrom_le_natCast_iff]
    by_contra! hnone
    have h0 : ∀ m : ℕ, 1 ≤ m → m ≤ N → patternCount [true, true] (m * d) % 2 = 0 := fun m hm1 hm2 ↦
      by
      have h := hnone m hm1 hm2
      rw [zero_add, rudinShapiro_eq_decide_patternCount, rudinShapiro_zero,
        decide_eq_false_iff_not] at h
      omega
    have h1 := h0 1 le_rfl (by omega)
    have h2 := h0 j hj_pos (by
      have : 1 * j ≤ 2 ^ (binLength d - i) * j :=
        Nat.mul_le_mul_right j Nat.one_le_two_pow
      omega)
    have h3 := h0 N (by omega) le_rfl
    rw [one_mul] at h1
    omega
  calc 2 * monoProgLenFrom TauCeti.rudinShapiro 0 d ≤ 2 * (N : ℕ∞) := mul_le_mul_right hle 2
    _ = ((2 * N : ℕ) : ℕ∞) := by norm_cast
    _ < (d : ℕ∞) := mod_cast ha1

/-- The $|s|$-bit suffix word $\sigma = \mathrm{paddedBinWord}(|s|, j [s]_2)$ in Lemma 3.4. -/
def admissibleSuffixWord (s : List Bool) (j : ℕ) : List Bool :=
  paddedBinWord s.length (j * binWordVal s)

theorem admissibleSuffixWord_def (s : List Bool) (j : ℕ) :
    admissibleSuffixWord s j = paddedBinWord s.length (j * binWordVal s) := by rfl

@[simp, grind =] theorem length_admissibleSuffixWord (s : List Bool) (j : ℕ) :
    (admissibleSuffixWord s j).length = s.length := length_paddedBinWord _ _

/-- The $(|s| + |p| - i)$-bit sum word $\gamma$ of $p + \sigma 0^{|p| - i}$ in Lemma 3.4. -/
def admissibleSumWord (p s : List Bool) (i j : ℕ) : List Bool :=
  paddedBinWord (s.length + p.length - i)
    (binWordVal p + 2 ^ (p.length - i) * binWordVal (admissibleSuffixWord s j))

theorem admissibleSumWord_def (p s : List Bool) (i j : ℕ) :
    admissibleSumWord p s i j = paddedBinWord (s.length + p.length - i)
      (binWordVal p + 2 ^ (p.length - i) * binWordVal (admissibleSuffixWord s j)) := by rfl

@[simp, grind =] theorem length_admissibleSumWord (p s : List Bool) (i j : ℕ) :
    (admissibleSumWord p s i j).length = s.length + p.length - i := length_paddedBinWord _ _

/-- **Remark 3 (lines 321–323)**: condition (a) of Lemma 3.4 with `Odd j`, `i < p.length`, and
`p.length ≤ s.length` forces `2 ≤ i ∧ i < p.length ∧ p.length ≤ s.length`. -/
theorem two_le_of_main_idea_cond_a {p s : List Bool} {i j : ℕ} (hps : p.length ≤ s.length)
    (hip : i < p.length) (hj : Odd j)
    (ha : binLength j < i - 1 ∨
      (binLength j = i - 1 ∧ j * 2 ^ p.length < binWordVal p * 2 ^ binLength j)) :
    2 ≤ i ∧ i < p.length ∧ p.length ≤ s.length := by
  have hj_bl : 1 ≤ binLength j := binLength_pos_iff.mpr hj.pos
  refine ⟨?_, hip, hps⟩
  rcases ha with hlt | ⟨heq, _⟩ <;> omega

/-- Rational equivalence for the tie-breaking inequality in Lemma 3.4(a). -/
theorem main_idea_cond_a_rat_iff {p : List Bool} {j : ℕ} :
    (j : ℚ) / 2 ^ binLength j < (binWordVal p : ℚ) / 2 ^ p.length ↔
      j * 2 ^ p.length < binWordVal p * 2 ^ binLength j := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

/-- Under the no-carry condition (c) of Lemma 3.4, $p + \sigma 0^{|p| - i}$ fits in
$|s| + |p| - i$ bits without overflow and preserves the leading digit of $\sigma$. -/
theorem admissibleSumWord_no_overflow_and_head_eq {p s : List Bool} {i j : ℕ}
    (hps : p.length ≤ s.length) (hi1 : 1 ≤ i) (hip : i < p.length)
    (hc : binWordVal p + 2 ^ (p.length - i) *
      (binWordVal (admissibleSuffixWord s j) % 2 ^ (s.length - 1)) <
        2 ^ (s.length + p.length - i - 1)) :
    binWordVal p + 2 ^ (p.length - i) * binWordVal (admissibleSuffixWord s j) <
      2 ^ (s.length + p.length - i) ∧
        (admissibleSumWord p s i j).head? = (admissibleSuffixWord s j).head? := by
  set σ := admissibleSuffixWord s j
  have hσ_len : σ.length = s.length := length_admissibleSuffixWord s j
  have hs_pos : 2 ≤ s.length := by omega
  cases hσ_eq : σ with
  | nil => simp [hσ_eq] at hσ_len; omega
  | cons a σ₀ =>
    have hσ₀_len : σ₀.length = s.length - 1 := by simp [hσ_eq] at hσ_len; omega
    have hσ_val : binWordVal (a :: σ₀) = 2 ^ (s.length - 1) * a.toNat + binWordVal σ₀ := by
      rw [binWordVal_cons, hσ₀_len]
    have hσ_mod : binWordVal (a :: σ₀) % 2 ^ (s.length - 1) = binWordVal σ₀ := by
      rw [hσ_val, mul_comm (2 ^ (s.length - 1)) a.toNat, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (hσ₀_len ▸ binWordVal_lt_two_pow σ₀)]
    rw [hσ_eq, hσ_mod] at hc
    set lowSum := binWordVal p + 2 ^ (p.length - i) * binWordVal σ₀
    have hsum_eq : binWordVal p + 2 ^ (p.length - i) * binWordVal (a :: σ₀) =
        2 ^ (s.length + p.length - i - 1) * a.toNat + lowSum := by
      rw [hσ_val, mul_add, ← mul_assoc, ← pow_add,
        show p.length - i + (s.length - 1) = s.length + p.length - i - 1 by omega]
      ring
    have hpow_split : 2 ^ (s.length + p.length - i) = 2 * 2 ^ (s.length + p.length - i - 1) := by
      conv_lhs => rw [show s.length + p.length - i = (s.length + p.length - i - 1) + 1 by omega,
        pow_succ']
    have ha_le : a.toNat ≤ 1 := Bool.toNat_le a
    have hlt_tot : 2 ^ (s.length + p.length - i - 1) * a.toNat + lowSum <
        2 ^ (s.length + p.length - i) := by
      cases a <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, zero_add] <;>
        omega
    refine ⟨by rwa [hsum_eq], ?_⟩
    set γ_tail := paddedBinWord (s.length + p.length - i - 1) lowSum
    have hγ_eq : admissibleSumWord p s i j = a :: γ_tail := by
      refine binWordVal_inj_of_length_eq (by simp [γ_tail]; omega) ?_
      rw [admissibleSumWord_def, binWordVal_paddedBinWord, show admissibleSuffixWord s j = a :: σ₀
        from hσ_eq, hsum_eq, Nat.mod_eq_of_lt hlt_tot, binWordVal_cons, length_paddedBinWord,
        binWordVal_paddedBinWord, Nat.mod_eq_of_lt hc]
    rw [hγ_eq, List.head?_cons, List.head?_cons]

/-- **Source erratum counterexample for Lemma 3.4**: for $p = s = 101$,
$i = 2$, $j = 1$, all hypotheses (a)–(c) of Lemma 3.4 hold, yet $(2, 1)$ is not admissible for
$(101, 101)$ because $d = 5 \in D(101, 101)$ violates (A1) ($2 (2^{3 - 2} \cdot 1 + 1) = 6 \not< 5$)
and satisfies $A_{\mathbf{r}}(0, 5) = 3$. -/
theorem not_isAdmissiblePair_main_idea_counterexample :
    let p := [true, false, true]
    p.head? = some true ∧ p.getLast? = some true ∧ p.length ≤ p.length ∧ 2 < p.length ∧ Odd 1 ∧
      (binLength 1 = 2 - 1 ∧ 1 * 2 ^ p.length < binWordVal p * 2 ^ binLength 1) ∧
      (InfiniteWord.wordOccurrenceCount [true, true] p +
        InfiniteWord.wordOccurrenceCount [true, true] (admissibleSuffixWord p 1) +
        InfiniteWord.wordOccurrenceCount [true, true] (admissibleSumWord p p 2 1)) % 2 = 1 ∧
      binWordVal p + 2 ^ (p.length - 2) *
        (binWordVal (admissibleSuffixWord p 1) % 2 ^ (p.length - 1)) <
        2 ^ (p.length + p.length - 2 - 1) ∧
      ¬ IsAdmissiblePair p p 2 1 ∧ monoProgLenFrom TauCeti.rudinShapiro 0 5 = 3 := by
  dsimp only
  have hval5 : binWordVal [true, false, true] = 5 := by simp [binWordVal_def]
  have hbl1 : binLength 1 = 1 := by simp [binLength_def, binExpansion_def]
  have hbl5 : binLength 5 = 3 := by simp [binLength_def, binExpansion_def]
  have hexp5 : binExpansion 5 = [true, false, true] := by simp [binExpansion_def]
  have hσ5 : admissibleSuffixWord [true, false, true] 1 = [true, false, true] := by
    rw [admissibleSuffixWord_def, hval5, one_mul, paddedBinWord_def]; decide
  have hγ5 : admissibleSumWord [true, false, true] [true, false, true] 2 1 =
      [true, true, true, true] := by
    rw [admissibleSumWord_def, hσ5, hval5, paddedBinWord_def]; decide
  refine ⟨rfl, rfl, le_rfl, by decide, ⟨0, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbl1, hval5]; decide
  · rw [hσ5, hγ5]; decide
  · rw [hσ5, hval5]; decide
  · intro hadm
    have h5 : 5 ∈ binPrefixSuffixSet [true, false, true] [true, false, true] := by
      rw [mem_binPrefixSuffixSet_iff, hexp5]; exact ⟨List.prefix_rfl, List.suffix_rfl⟩
    have hA1 := ((isAdmissiblePair_iff.mp hadm).2.2.2 5 h5).1
    rw [hbl5] at hA1; omega
  · have h5 : (5 : ℕ) = 2 ^ 2 + 1 := by norm_num
    rw [h5, monoProgLenFrom_rudinShapiro_zero_two_pow_add_one le_rfl]
    rfl

/-- **Lemma 3.4 (, interior version)**: under the exact hypotheses (a)–(c)
of Lemma 3.4, conditions (A1) and (A2) hold for every $d \in D(p, s)$ with $d \ne [p]_2$
(equivalently, $|p| < \ell(d)$). -/
theorem main_idea_conditions_of_ne_binWordVal {p s : List Bool} {i j : ℕ}
    (hp : p.head? = some true) (hs : s.getLast? = some true) (hps : p.length ≤ s.length)
    (hip : i < p.length) (hj : Odd j)
    (ha : binLength j < i - 1 ∨
      (binLength j = i - 1 ∧ j * 2 ^ p.length < binWordVal p * 2 ^ binLength j))
    (hb : (InfiniteWord.wordOccurrenceCount [true, true] p +
      InfiniteWord.wordOccurrenceCount [true, true] (admissibleSuffixWord s j) +
        InfiniteWord.wordOccurrenceCount [true, true] (admissibleSumWord p s i j)) % 2 = 1)
    (hc : binWordVal p + 2 ^ (p.length - i) *
      (binWordVal (admissibleSuffixWord s j) % 2 ^ (s.length - 1)) <
        2 ^ (s.length + p.length - i - 1))
    {d : ℕ} (hd : d ∈ binPrefixSuffixSet p s)
    (hguard : d = binWordVal p → 2 * (2 ^ (p.length - i) * j + 1) < binWordVal p) :
    2 * (2 ^ (binLength d - i) * j + 1) < d ∧
      (patternCount [true, true] d + patternCount [true, true] (j * d) +
        patternCount [true, true] ((2 ^ (binLength d - i) * j + 1) * d)) % 2 = 1 := by
  have hi2 : 2 ≤ i := (two_le_of_main_idea_cond_a hps hip hj ha).1
  obtain ⟨hpref, hsuff⟩ := mem_binPrefixSuffixSet_iff.mp hd
  obtain ⟨u, hd_pu⟩ := hpref
  obtain ⟨v, hd_vs⟩ := hsuff
  have hp_len : p.length ≤ binLength d := by
    rw [binLength_def, ← hd_pu, List.length_append]; omega
  have hs_len : s.length ≤ binLength d := by
    rw [binLength_def, ← hd_vs, List.length_append]; omega
  have hd_pos : 0 < d := by
    rw [← binLength_pos_iff]; omega
  have hu_len : u.length = binLength d - p.length := by
    have := congrArg List.length hd_pu
    simp only [List.length_append, length_binExpansion] at this; omega
  refine ⟨?_, ?_⟩
  · -- Condition (A1)
    rcases ha with hlt | ⟨heq, htie⟩
    · have hj_lt : j < 2 ^ (i - 2) := (lt_two_pow_binLength j).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      have hmul : 2 ^ (binLength d - i) * j ≤ 2 ^ (binLength d - 2) - 2 ^ (binLength d - i) := by
        have hp_eq : 2 ^ (binLength d - i) * 2 ^ (i - 2) = 2 ^ (binLength d - 2) := by
          rw [← pow_add, show binLength d - i + (i - 2) = binLength d - 2 by omega]
        have hle1 : 2 ^ (binLength d - i) * (j + 1) ≤ 2 ^ (binLength d - i) * 2 ^ (i - 2) :=
          Nat.mul_le_mul_left _ hj_lt
        rw [mul_add, mul_one, hp_eq] at hle1; omega
      have h2pow : 2 ≤ 2 ^ (binLength d - i) :=
        (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      have hpow_le : 2 ^ (binLength d - i) ≤ 2 ^ (binLength d - 2) :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have hd_lo : 2 ^ (binLength d - 1) ≤ d := two_pow_pred_le_of_pos hd_pos
      have hp_top : 2 * 2 ^ (binLength d - 2) = 2 ^ (binLength d - 1) := by
        conv_rhs => rw [show binLength d - 1 = (binLength d - 2) + 1 by omega, pow_succ']
      omega
    · rw [heq] at htie
      have hpow_fac : 2 ^ p.length = 2 ^ (p.length + 1 - i) * 2 ^ (i - 1) := by
        rw [← pow_add, show p.length + 1 - i + (i - 1) = p.length by omega]
      have hj_step : j * 2 ^ (p.length + 1 - i) + 1 ≤ binWordVal p := by
        rw [hpow_fac, ← mul_assoc] at htie
        have hlt' := Nat.lt_of_mul_lt_mul_right htie
        omega
      have hd_val : d = 2 ^ u.length * binWordVal p + binWordVal u := by
        conv_lhs => rw [← binWordVal_binExpansion d, ← hd_pu, binWordVal_append]
      have hprod_le : 2 ^ u.length * (j * 2 ^ (p.length + 1 - i) + 1) ≤ d := by
        rw [hd_val]; exact le_trans (Nat.mul_le_mul_left _ hj_step) (Nat.le_add_right _ _)
      have hexp_eq : 2 ^ u.length * (j * 2 ^ (p.length + 1 - i)) =
          2 * (2 ^ (binLength d - i) * j) := by
        rw [hu_len, mul_left_comm _ j, ← pow_add,
          show binLength d - p.length + (p.length + 1 - i) = (binLength d - i) + 1 by omega,
          pow_succ']
        ring
      rw [mul_add, mul_one, hexp_eq] at hprod_le
      rcases eq_or_lt_of_le (Nat.zero_le u.length) with hu0 | hu_pos
      · have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hu0.symm
        have hd_eq : d = binWordVal p := by
          rw [← binWordVal_binExpansion d, ← hd_pu, hu_nil, List.append_nil]
        have hbl_eq : binLength d = p.length := by omega
        rw [hbl_eq, hd_eq]
        exact hguard hd_eq
      · have h2u : 2 ≤ 2 ^ u.length :=
          (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.zero_lt_two hu_pos)
        have hd_odd : d % 2 = 1 := by
          have hlast : (binExpansion d).getLast? = some true := by
            rcases eq_or_ne s [] with rfl | hs_ne
            · simp at hs
            · rw [← hd_vs, List.getLast?_append_of_ne_nil _ hs_ne]; exact hs
          rcases Nat.mod_two_eq_zero_or_one d with hm | hm
          · exfalso
            rw [show d = 2 * (d / 2) by omega, binExpansion_two_mul_of_pos (by omega),
              List.getLast?_concat] at hlast
            simp at hlast
          · exact hm
        omega
  · -- Condition (A2)
    set σ := admissibleSuffixWord s j
    set γ := admissibleSumWord p s i j
    have hσ_len : σ.length = s.length := length_admissibleSuffixWord s j
    cases hσ_eq : σ with
    | nil => simp [hσ_eq] at hσ_len; omega
    | cons a σ₀ =>
      have hσ₀_len : σ₀.length = s.length - 1 := by simp [hσ_eq] at hσ_len; omega
      have hσ_val : binWordVal (a :: σ₀) = 2 ^ (s.length - 1) * a.toNat + binWordVal σ₀ := by
        rw [binWordVal_cons, hσ₀_len]
      have hσ_mod : binWordVal (a :: σ₀) % 2 ^ (s.length - 1) = binWordVal σ₀ := by
        rw [hσ_val, mul_comm (2 ^ (s.length - 1)) a.toNat, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (hσ₀_len ▸ binWordVal_lt_two_pow σ₀)]
      have hp_ne : p ≠ [] := by cases p <;> simp at hp ⊢
      obtain ⟨b, p_init, hp_snoc⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hp_ne)
      set p₀ := p_init.reverse
      have hp_eq : p = p₀ ++ [b] := by
        simpa [p₀] using congrArg List.reverse hp_snoc
      have hp₀_len : p₀.length = p.length - 1 := by
        have := congrArg List.length hp_eq; simp at this; omega
      have hp_val : binWordVal p = 2 * binWordVal p₀ + b.toNat := by
        rw [hp_eq, binWordVal_snoc]
      rw [hσ_eq, hσ_mod] at hc
      have hpi_split : 2 ^ (p.length - i) = 2 * 2 ^ (p.length - i - 1) := by
        conv_lhs => rw [show p.length - i = (p.length - i - 1) + 1 by omega, pow_succ']
      set midVal := binWordVal p₀ + 2 ^ (p.length - i - 1) * binWordVal σ₀
      have hlow_eq : binWordVal p + 2 ^ (p.length - i) * binWordVal σ₀ =
          2 * midVal + b.toNat := by
        rw [hp_val, hpi_split]; simp only [midVal]; ring
      have hpow_mid : 2 ^ (s.length + p.length - i - 1) =
          2 * 2 ^ (s.length + p.length - i - 2) := by
        conv_lhs => rw [show s.length + p.length - i - 1 = (s.length + p.length - i - 2) + 1 by
          omega, pow_succ']
      have hmid_lt : midVal < 2 ^ (s.length + p.length - i - 2) := by omega
      set γ' := paddedBinWord (s.length + p.length - i - 2) midVal
      have hno_ov := (admissibleSumWord_no_overflow_and_head_eq (j := j) hps (by omega) hip (by
        rw [show admissibleSuffixWord s j = a :: σ₀ from hσ_eq, hσ_mod]; exact hc)).1
      have hγ_decomp : γ = [a] ++ γ' ++ [b] := by
        refine binWordVal_inj_of_length_eq (by simp [γ, γ']; omega) ?_
        dsimp only [γ, γ']
        rw [admissibleSumWord_def, binWordVal_paddedBinWord, Nat.mod_eq_of_lt hno_ov,
          show admissibleSuffixWord s j = a :: σ₀ from hσ_eq, hσ_val,
          show [a] ++ paddedBinWord (s.length + p.length - i - 2) midVal ++ [b] =
            a :: (paddedBinWord (s.length + p.length - i - 2) midVal ++ [b]) by simp,
          binWordVal_cons, List.length_append, length_paddedBinWord, List.length_singleton,
          show s.length + p.length - i - 2 + 1 = s.length + p.length - i - 1 by omega,
          binWordVal_snoc, binWordVal_paddedBinWord, Nat.mod_eq_of_lt hmid_lt]
        have hp_a : 2 ^ (p.length - i) * 2 ^ (s.length - 1) =
            2 ^ (s.length + p.length - i - 1) := by
          rw [← pow_add, show p.length - i + (s.length - 1) = s.length + p.length - i - 1 by omega]
        calc binWordVal p + 2 ^ (p.length - i) * (2 ^ (s.length - 1) * a.toNat + binWordVal σ₀)
            = 2 ^ (p.length - i) * 2 ^ (s.length - 1) * a.toNat +
                (binWordVal p + 2 ^ (p.length - i) * binWordVal σ₀) := by ring
          _ = 2 ^ (s.length + p.length - i - 1) * a.toNat + (2 * midVal + b.toNat) := by
                rw [hp_a, hlow_eq]
      -- Now express d, j * d, and (2 ^ (ℓ - i) * j + 1) * d as binary words
      have hcount_d : patternCount [true, true] d =
          InfiniteWord.wordOccurrenceCount [true, true] p +
            InfiniteWord.wordOccurrenceCount [true, true] ([b] ++ u) := by
        rw [patternCount_pair_true_eq, ← hd_pu, hp_eq,
          wordOccurrenceCount_pair_true_append_singleton, ← hp_eq]
      have hjd_mod : (j * d) % 2 ^ s.length = binWordVal σ := by
        have hd_vs_val : d = 2 ^ s.length * binWordVal v + binWordVal s := by
          conv_lhs => rw [← binWordVal_binExpansion d, ← hd_vs, binWordVal_append]
        dsimp only [σ]
        rw [admissibleSuffixWord_def, binWordVal_paddedBinWord, hd_vs_val, mul_add,
          mul_left_comm j (2 ^ s.length), mul_comm (2 ^ s.length), Nat.mul_add_mod_self_right]
      set q := j * d / 2 ^ s.length
      set w := binExpansion q
      have hjd_val : j * d = binWordVal (w ++ σ) := by
        rw [binWordVal_append, hσ_len, binWordVal_binExpansion, ← hjd_mod]
        exact (Nat.div_add_mod (j * d) (2 ^ s.length)).symm
      have hcount_jd : patternCount [true, true] (j * d) =
          InfiniteWord.wordOccurrenceCount [true, true] (w ++ [a]) +
            InfiniteWord.wordOccurrenceCount [true, true] σ := by
        rw [hjd_val, patternCount_pair_true_binWordVal, hσ_eq,
          show w ++ a :: σ₀ = w ++ [a] ++ σ₀ by simp,
          wordOccurrenceCount_pair_true_append_singleton,
          show [a] ++ σ₀ = a :: σ₀ from rfl]
      have hsum_val : (2 ^ (binLength d - i) * j + 1) * d = binWordVal (w ++ γ ++ u) := by
        rw [List.append_assoc, binWordVal_append, List.length_append, length_admissibleSumWord,
          hu_len, binWordVal_append, hu_len, binWordVal_binExpansion]
        dsimp only [γ]
        rw [admissibleSumWord_def, binWordVal_paddedBinWord, Nat.mod_eq_of_lt hno_ov]
        have hd_pu_val : d = 2 ^ (binLength d - p.length) * binWordVal p + binWordVal u := by
          conv_lhs => rw [← binWordVal_binExpansion d, ← hd_pu, binWordVal_append, hu_len]
        have hjd_eq : j * d = 2 ^ s.length * q + binWordVal σ := by
          rw [hjd_val, binWordVal_append, hσ_len, binWordVal_binExpansion]
        have hexp1 : 2 ^ (s.length + p.length - i + (binLength d - p.length)) =
            2 ^ (binLength d - i) * 2 ^ s.length := by
          rw [← pow_add,
            show s.length + p.length - i + (binLength d - p.length) = binLength d - i + s.length by
              omega]
        have hexp2 : 2 ^ (binLength d - p.length) * 2 ^ (p.length - i) =
            2 ^ (binLength d - i) := by
          rw [← pow_add, show binLength d - p.length + (p.length - i) = binLength d - i by omega]
        rw [hexp1]
        set ℓ := binLength d
        calc (2 ^ (ℓ - i) * j + 1) * d
            = 2 ^ (ℓ - i) * (j * d) + d := by ring
          _ = 2 ^ (ℓ - i) * (2 ^ s.length * q + binWordVal σ) +
              (2 ^ (ℓ - p.length) * binWordVal p + binWordVal u) := by
                rw [hjd_eq, hd_pu_val]
          _ = 2 ^ (ℓ - i) * 2 ^ s.length * q +
              (2 ^ (ℓ - p.length) * binWordVal p +
                2 ^ (ℓ - i) * binWordVal σ + binWordVal u) := by ring
          _ = 2 ^ (ℓ - i) * 2 ^ s.length * q +
              (2 ^ (ℓ - p.length) *
                (binWordVal p + 2 ^ (p.length - i) * binWordVal σ) + binWordVal u) := by
                rw [← hexp2]; ring
      have hcount_sum : patternCount [true, true] ((2 ^ (binLength d - i) * j + 1) * d) =
          InfiniteWord.wordOccurrenceCount [true, true] (w ++ [a]) +
            InfiniteWord.wordOccurrenceCount [true, true] γ +
              InfiniteWord.wordOccurrenceCount [true, true] ([b] ++ u) := by
        rw [hsum_val, patternCount_pair_true_binWordVal, hγ_decomp,
          show w ++ ([a] ++ γ' ++ [b]) ++ u = w ++ [a] ++ (γ' ++ [b] ++ u) by simp,
          wordOccurrenceCount_pair_true_append_singleton,
          show [a] ++ (γ' ++ [b] ++ u) = ([a] ++ γ') ++ [b] ++ u by simp,
          wordOccurrenceCount_pair_true_append_singleton, ← hγ_decomp]
        ring
      rw [hcount_d, hcount_jd, hcount_sum]
      omega

/-- **Lemma 3.4 (, sharp repair)**: sufficient finite-block criterion for
$(i, j)$ to be an admissible pair for $(p, s)$, including the sharp boundary guard at $d = [p]_2$
when $p = s$. -/
theorem isAdmissiblePair_of_main_idea {p s : List Bool} {i j : ℕ}
    (hp : p.head? = some true) (hs : s.getLast? = some true) (hps : p.length ≤ s.length)
    (hip : i < p.length) (hj : Odd j)
    (ha : binLength j < i - 1 ∨
      (binLength j = i - 1 ∧ j * 2 ^ p.length < binWordVal p * 2 ^ binLength j))
    (hb : (InfiniteWord.wordOccurrenceCount [true, true] p +
      InfiniteWord.wordOccurrenceCount [true, true] (admissibleSuffixWord s j) +
        InfiniteWord.wordOccurrenceCount [true, true] (admissibleSumWord p s i j)) % 2 = 1)
    (hc : binWordVal p + 2 ^ (p.length - i) *
      (binWordVal (admissibleSuffixWord s j) % 2 ^ (s.length - 1)) <
        2 ^ (s.length + p.length - i - 1))
    (hguard : p = s → 2 * (2 ^ (p.length - i) * j + 1) < binWordVal p) :
    IsAdmissiblePair p s i j := by
  have hi2 : 2 ≤ i := (two_le_of_main_idea_cond_a hps hip hj ha).1
  rw [isAdmissiblePair_iff]
  refine ⟨by omega, by omega, hj, fun d hd ↦
    main_idea_conditions_of_ne_binWordVal hp hs hps hip hj ha hb hc hd fun hdp ↦ ?_⟩
  have hps_eq : p = s := by
    obtain ⟨_, v, hvs⟩ := mem_binPrefixSuffixSet_iff.mp hd
    have hbin : binExpansion d = p := by rw [hdp, binExpansion_binWordVal_of_head_true hp]
    rw [hbin] at hvs
    have hv_len := congrArg List.length hvs
    simp only [List.length_append] at hv_len
    have hv_nil : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    simpa [hv_nil] using hvs.symm
  exact hguard hps_eq

/-- **Lemma 3.4 (, $p \ne s$ corollary)**: when $p \ne s$, the original
hypotheses (a)–(c) of Lemma 3.4 suffice with no boundary guard. -/
theorem isAdmissiblePair_of_main_idea_of_ne {p s : List Bool} {i j : ℕ}
    (hp : p.head? = some true) (hs : s.getLast? = some true) (hps : p.length ≤ s.length)
    (hne : p ≠ s) (hip : i < p.length) (hj : Odd j)
    (ha : binLength j < i - 1 ∨
      (binLength j = i - 1 ∧ j * 2 ^ p.length < binWordVal p * 2 ^ binLength j))
    (hb : (InfiniteWord.wordOccurrenceCount [true, true] p +
      InfiniteWord.wordOccurrenceCount [true, true] (admissibleSuffixWord s j) +
        InfiniteWord.wordOccurrenceCount [true, true] (admissibleSumWord p s i j)) % 2 = 1)
    (hc : binWordVal p + 2 ^ (p.length - i) *
      (binWordVal (admissibleSuffixWord s j) % 2 ^ (s.length - 1)) <
        2 ^ (s.length + p.length - i - 1)) :
    IsAdmissiblePair p s i j :=
  isAdmissiblePair_of_main_idea hp hs hps hip hj ha hb hc fun h ↦ absurd h hne

private lemma count_zip_drop_eq_wordOccurrenceCount (w : List Bool) :
    (w.zip (w.drop 1)).count (true, true) = InfiniteWord.wordOccurrenceCount [true, true] w := by
  induction w with
  | nil => decide
  | cons a tail ih =>
    cases tail with
    | nil => cases a <;> decide
    | cons b rest =>
      have hsplit : InfiniteWord.wordOccurrenceCount [true, true] (a :: b :: rest) =
          InfiniteWord.wordOccurrenceCount [true, true] [a, b] +
            InfiniteWord.wordOccurrenceCount [true, true] (b :: rest) := by
        simpa using wordOccurrenceCount_pair_true_append_singleton [a] b rest
      rw [hsplit, ← ih]
      simp only [List.drop_succ_cons, List.drop_zero, List.zip_cons_cons, List.count_cons]
      have h00 : InfiniteWord.wordOccurrenceCount [true, true] [false, false] = 0 := by decide
      have h01 : InfiniteWord.wordOccurrenceCount [true, true] [false, true] = 0 := by decide
      have h10 : InfiniteWord.wordOccurrenceCount [true, true] [true, false] = 0 := by decide
      have h11 : InfiniteWord.wordOccurrenceCount [true, true] [true, true] = 1 := by decide
      cases a <;> cases b <;> simp [h00, h01, h10, h11, Nat.add_comm]

/-- Fast kernel-reducible Boolean checker for the hypotheses of Lemma 3.4
with the sharp $p = s$ boundary guard. Marked `@[expose]` so finite prefix-suffix trees can
discharge admissibility by `decide`. -/
@[expose] def checkMainIdea (p s : List Bool) (i j : ℕ) : Bool :=
  p.head? == some true &&
  s.getLast? == some true &&
  decide (p.length ≤ s.length) &&
  decide (2 ≤ i) &&
  decide (i < p.length) &&
  decide (j % 2 = 1) &&
  (let pv := p.foldl (fun acc b ↦ 2 * acc + b.toNat) 0
   let sv := s.foldl (fun acc b ↦ 2 * acc + b.toNat) 0
   (decide (j < 2 ^ (i - 2)) ||
     (decide (2 ^ (i - 2) ≤ j) && decide (j < 2 ^ (i - 1)) &&
       decide (j * 2 ^ p.length < pv * 2 ^ (i - 1)))) &&
   (if p == s then decide (2 * (2 ^ (p.length - i) * j + 1) < pv) else true) &&
   let σv := (j * sv) % 2 ^ s.length
   decide (pv + 2 ^ (p.length - i) * (σv % 2 ^ (s.length - 1)) <
     2 ^ (s.length + p.length - i - 1)) &&
   let sumv := pv + 2 ^ (p.length - i) * σv
   let σ := List.ofFn fun k : Fin s.length ↦ σv.testBit (s.length - 1 - k.1)
   let γLen := s.length + p.length - i
   let γ := List.ofFn fun k : Fin γLen ↦ sumv.testBit (γLen - 1 - k.1)
   decide (((p.zip (p.drop 1)).count (true, true) +
     (σ.zip (σ.drop 1)).count (true, true) +
     (γ.zip (γ.drop 1)).count (true, true)) % 2 = 1))

theorem checkMainIdea_def (p s : List Bool) (i j : ℕ) :
    checkMainIdea p s i j =
      (p.head? == some true &&
       s.getLast? == some true &&
       decide (p.length ≤ s.length) &&
       decide (2 ≤ i) &&
       decide (i < p.length) &&
       decide (j % 2 = 1) &&
       (let pv := p.foldl (fun acc b ↦ 2 * acc + b.toNat) 0
        let sv := s.foldl (fun acc b ↦ 2 * acc + b.toNat) 0
        (decide (j < 2 ^ (i - 2)) ||
          (decide (2 ^ (i - 2) ≤ j) && decide (j < 2 ^ (i - 1)) &&
            decide (j * 2 ^ p.length < pv * 2 ^ (i - 1)))) &&
        (if p == s then decide (2 * (2 ^ (p.length - i) * j + 1) < pv) else true) &&
        let σv := (j * sv) % 2 ^ s.length
        decide (pv + 2 ^ (p.length - i) * (σv % 2 ^ (s.length - 1)) <
          2 ^ (s.length + p.length - i - 1)) &&
        let sumv := pv + 2 ^ (p.length - i) * σv
        let σ := List.ofFn fun k : Fin s.length ↦ σv.testBit (s.length - 1 - k.1)
        let γLen := s.length + p.length - i
        let γ := List.ofFn fun k : Fin γLen ↦ sumv.testBit (γLen - 1 - k.1)
        decide (((p.zip (p.drop 1)).count (true, true) +
          (σ.zip (σ.drop 1)).count (true, true) +
          (γ.zip (γ.drop 1)).count (true, true)) % 2 = 1))) := by rfl

/-- Soundness of `checkMainIdea`: `checkMainIdea p s i j = true` implies `IsAdmissiblePair p s i j`.
-/
theorem isAdmissiblePair_of_checkMainIdea_eq_true {p s : List Bool} {i j : ℕ}
    (h : checkMainIdea p s i j = true) : IsAdmissiblePair p s i j := by
  simp only [checkMainIdea_def, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, ← binWordVal_def] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hs⟩, hps⟩, hi2⟩, hip⟩, hj_mod⟩, hrest⟩ := h
  obtain ⟨⟨ha_raw, hguard_raw⟩, hc_raw, hb_raw⟩ := hrest
  have hj_odd : Odd j := Nat.odd_iff.mpr hj_mod
  have ha : binLength j < i - 1 ∨
      (binLength j = i - 1 ∧ j * 2 ^ p.length < binWordVal p * 2 ^ binLength j) := by
    rcases ha_raw with hj_lt | ⟨⟨hj_lo, hj_hi⟩, htie⟩
    · left
      by_contra! hge
      have hpos : 0 < j := hj_odd.pos
      have hle := two_pow_pred_le_of_pos hpos
      have hp_le := Nat.pow_le_pow_right Nat.zero_lt_two (show i - 2 ≤ binLength j - 1 by omega)
      omega
    · right
      have hbl : binLength j = i - 1 := by
        have := binLength_eq_of_Ico_two_pow hj_lo (by
          rwa [show i - 2 + 1 = i - 1 by omega])
        omega
      exact ⟨hbl, by rwa [hbl]⟩
  have hguard : p = s → 2 * (2 ^ (p.length - i) * j + 1) < binWordVal p := by
    intro hps_eq
    simpa [hps_eq] using hguard_raw
  have hσ_eq : (List.ofFn fun k : Fin s.length ↦
      ((j * binWordVal s) % 2 ^ s.length).testBit (s.length - 1 - k.1)) =
        admissibleSuffixWord s j := by
    rw [← paddedBinWord_def, paddedBinWord_mod, ← admissibleSuffixWord_def]
  have hσv_eq : (j * binWordVal s) % 2 ^ s.length = binWordVal (admissibleSuffixWord s j) := by
    rw [admissibleSuffixWord_def, binWordVal_paddedBinWord]
  have hγ_eq : (List.ofFn fun k : Fin (s.length + p.length - i) ↦
      (binWordVal p + 2 ^ (p.length - i) * ((j * binWordVal s) % 2 ^ s.length)).testBit
        (s.length + p.length - i - 1 - k.1)) = admissibleSumWord p s i j := by
    rw [← paddedBinWord_def, hσv_eq, ← admissibleSumWord_def]
  rw [hσ_eq, hγ_eq, count_zip_drop_eq_wordOccurrenceCount, count_zip_drop_eq_wordOccurrenceCount,
    count_zip_drop_eq_wordOccurrenceCount] at hb_raw
  rw [hσv_eq] at hc_raw
  exact isAdmissiblePair_of_main_idea hp hs hps hip hj_odd ha hb_raw hc_raw hguard

/-- **Example 1 (, lines 252–265)**: $(i, j) = (4, 5)$ is an admissible
pair for $(11011, 11101)$. -/
theorem isAdmissiblePair_example_basic_concept :
    IsAdmissiblePair [true, true, false, true, true] [true, true, true, false, true] 4 5 :=
  isAdmissiblePair_of_checkMainIdea_eq_true (by decide)

/-- **Example 1 (, consequence)**: $2 A_{\mathbf{r}}(0, d) < d$ for all
$d \in D(11011, 11101)$. -/
theorem two_mul_monoProgLenFrom_lt_example_basic_concept {d : ℕ}
    (hd : d ∈ binPrefixSuffixSet [true, true, false, true, true] [true, true, true, false, true]) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) :=
  two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible
    ⟨4, 5, isAdmissiblePair_example_basic_concept⟩ hd

end Papers.arxiv_2204_05287
