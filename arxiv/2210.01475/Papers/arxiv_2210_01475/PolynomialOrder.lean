module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Chowdhury, "Designing a parallel
   suffix sort", arXiv:2210.01475, https://arxiv.org/abs/2210.01475. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01475.Defs
import Mathlib.Data.List.Induction

/-!
# Polynomial Ordering, Run-Length Representation, and Greedy Factorization

Formalizes Sections 2, 2.1, and the extreme-case factor count claims of Section 3 of
Kunal Chowdhury, *"Designing a parallel suffix sort"* (`arXiv:2210.01475`,
`paper.md`).

## Main results

* `Papers.arxiv_2210_01475.rankEncode_lt_iff` and `isSuffixArray_rankEncode_iff`:
  order-preserving alphabet rank compression (`1, x, x^2, ...`) preserves lexicographic order
  and `Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray`.
* `Papers.arxiv_2210_01475.rleDecode_rleEncode` and `isCanonicalRle_rleEncode`:
  lossless canonical run-length polynomial encoding (Section 2).
* `Papers.arxiv_2210_01475.paperPolyLt_counterexample_aa_ab`,
  `paperPolyLt_counterexample_suffixes_aaab`, and `no_coeff_monotone_order_on_bucket_aaaba`:
  formal counterexamples showing that the literal Section 2 rule (`paper.md:31-41`, comparing
  coefficients directly via `c_a < c_b`) disagrees with lexicographic string order whenever a
  repeated character is followed by a strictly larger character.
* `Papers.arxiv_2210_01475.rleLexLt_rleEncode_iff_lt` and `paperPolyLt_iff_lt_of_decreasing`:
  sharp repair (`rleLexLt`) agreeing unconditionally with lexicographic order on all strings,
  together with the decreasing-run sufficiency regime where `paperPolyLt` does agree.
* `Papers.arxiv_2210_01475.polyDecode_factorize`, `factorize_valid`, `factorize_drop_eq`,
  `bucketKey_isPrefix`, `quotientTail_head_le_bucketKey_getLast`,
  `distinctBuckets_length_of_nodup`, and `all_same_single_bucket_distinct_coeffs`:
  lossless validity, maximality, tail stability, and Section 3 extreme-case bucket counts for
  the greedy polynomial factorization of Section 2.1.
-/

public section

namespace Papers.arxiv_2210_01475

private theorem list_cons_lt_cons_iff {β : Type*} [LinearOrder β] (x y : β) (xs ys : List β) :
    x :: xs < y :: ys ↔ x < y ∨ (x = y ∧ xs < ys) := by
  constructor
  · intro h
    cases h with
    | rel hlt => exact Or.inl hlt
    | cons htail => exact Or.inr ⟨rfl, htail⟩
  · rintro (hlt | ⟨rfl, htail⟩)
    · exact List.Lex.rel hlt
    · exact List.Lex.cons htail

private theorem list_cons_lt_cons_of_ne {β : Type*} [LinearOrder β] {x y : β} (h : x ≠ y)
    (xs ys : List β) : x :: xs < y :: ys ↔ x < y := by
  rw [list_cons_lt_cons_iff]
  simp [h]

private theorem list_cons_lt_cons_same {β : Type*} [LinearOrder β] (x : β) (xs ys : List β) :
    x :: xs < x :: ys ↔ xs < ys := by
  rw [list_cons_lt_cons_iff]
  simp

section AlphabetCompression

variable {α : Type*} [LinearOrder α]

/-- Alphabet rank compression strictly preserves lexicographic order on strings whose characters
all occur in `s`. -/
theorem rankEncode_lt_iff (s : List α) :
    ∀ {u v : List α}, (∀ c ∈ u, c ∈ s) → (∀ c ∈ v, c ∈ s) →
      (rankEncode s u < rankEncode s v ↔ u < v) := by
  intro u
  induction u with
  | nil =>
    intro v _ _
    cases v with
    | nil => simp
    | cons b bs =>
      simp only [rankEncode_nil, rankEncode_cons]
      exact ⟨fun _ ↦ List.Lex.nil, fun _ ↦ List.Lex.nil⟩
  | cons a as ih =>
    intro v hu hv
    cases v with
    | nil =>
      simp only [rankEncode_nil, rankEncode_cons]
      exact ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩
    | cons b bs =>
      have ha : a ∈ s := hu a (List.mem_cons_self ..)
      have hb : b ∈ s := hv b (List.mem_cons_self ..)
      have has : ∀ c ∈ as, c ∈ s := fun c hc ↦ hu c (List.mem_cons_of_mem _ hc)
      have hbs : ∀ c ∈ bs, c ∈ s := fun c hc ↦ hv c (List.mem_cons_of_mem _ hc)
      rw [rankEncode_cons, rankEncode_cons, list_cons_lt_cons_iff, list_cons_lt_cons_iff,
          charRank_lt_iff s ha hb, charRank_eq_iff s ha hb, ih has hbs]

/-- Suffix-array validity is invariant under Section 2 / Section 5 alphabet rank compression. -/
theorem isSuffixArray_rankEncode_iff (s : List α) (sa : List ℕ) :
    Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray (rankEncode s s) sa ↔
      Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray s sa := by
  rw [Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff,
      Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff, length_rankEncode]
  refine and_congr Iff.rfl ?_
  have hiff : ∀ i j : ℕ, (rankEncode s s).drop i < (rankEncode s s).drop j ↔ s.drop i < s.drop j :=
    fun i j ↦ by
      rw [rankEncode_drop, rankEncode_drop]
      exact rankEncode_lt_iff s
        (fun c hc ↦ List.mem_of_mem_drop hc)
        (fun c hc ↦ List.mem_of_mem_drop hc)
  constructor
  · intro h; exact h.imp fun {i j} hij ↦ (hiff i j).mp hij
  · intro h; exact h.imp fun {i j} hij ↦ (hiff i j).mpr hij

end AlphabetCompression

section RleOrderTheorems

variable {α : Type*}

/-- Decoding a canonical RLE encoding recovers the original string. -/
theorem rleDecode_rleEncode [DecidableEq α] (s : List α) : rleDecode (rleEncode s) = s := by
  induction s with
  | nil => simp
  | cons c cs ih =>
    rw [rleEncode_cons]
    cases h : rleEncode cs with
    | nil =>
      rw [h] at ih
      simp only [rleDecode_nil] at ih
      subst ih
      simp
    | cons t ts =>
      rw [h] at ih
      by_cases hc : c = t.degree
      · subst hc
        simp only [↓reduceIte, rleDecode_cons, List.replicate_succ, List.cons_append]
        rw [← ih, rleDecode_cons]
      · simp only [hc, ↓reduceIte, rleDecode_cons, List.replicate_one, List.singleton_append]
        rw [← ih, rleDecode_cons]

/-- `rleEncode s` is always canonical (positive coefficients and distinct adjacent degrees). -/
theorem isCanonicalRle_rleEncode [DecidableEq α] (s : List α) : IsCanonicalRle (rleEncode s) := by
  induction s with
  | nil =>
    rw [isCanonicalRle_iff, rleEncode_nil]
    exact ⟨(fun _ h ↦ nomatch h), List.IsChain.nil⟩
  | cons c cs ih =>
    rw [isCanonicalRle_iff] at ih ⊢
    rw [rleEncode_cons]
    cases h : rleEncode cs with
    | nil =>
      refine ⟨?_, List.IsChain.singleton _⟩
      intro u hu
      rw [List.mem_singleton] at hu
      subst hu
      exact le_rfl
    | cons t ts =>
      rw [h] at ih
      rcases ih with ⟨hpos, hchain⟩
      by_cases hc : c = t.degree
      · subst hc
        simp only [↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Nat.succ_le_succ (Nat.zero_le _)
          · exact hpos u (List.mem_cons_of_mem _ hu')
        · cases ts with
          | nil => exact List.IsChain.singleton _
          | cons t' ts' =>
            cases hchain with
            | cons_cons hne htail =>
              exact List.IsChain.cons_cons hne htail
      · simp only [hc, ↓reduceIte]
        refine ⟨?_, List.IsChain.cons_cons hc hchain⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact le_rfl
        · exact hpos u hu'

/-- Helper: `rleEncode` prepending `m ≥ 1` copies of `c` before a string whose encoding starts
with a different degree (or is empty). -/
private theorem rleEncode_replicate_append [DecidableEq α] (c : α) :
    ∀ (m : ℕ) (_ : 1 ≤ m) (s : List α),
      (∀ t ts, rleEncode s = t :: ts → c ≠ t.degree) →
      rleEncode (List.replicate m c ++ s) = ⟨c, m⟩ :: rleEncode s := by
  intro m hm s hne
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, List.replicate_one, List.singleton_append]
      rw [rleEncode_cons]
      cases h : rleEncode s with
      | nil => rfl
      | cons t ts =>
        have hct := hne t ts h
        simp [hct]
    | succ k' =>
      rw [List.replicate_succ, List.cons_append, rleEncode_cons,
          ih (Nat.succ_le_succ (Nat.zero_le _))]
      simp only [↓reduceIte]

/-- Re-encoding a decoded canonical RLE polynomial recovers the polynomial identically. -/
theorem rleEncode_rleDecode [DecidableEq α] {p : List (RleTerm α)} (hp : IsCanonicalRle p) :
    rleEncode (rleDecode p) = p := by
  induction p with
  | nil => simp
  | cons t ts ih =>
    rw [isCanonicalRle_iff] at hp
    rcases hp with ⟨hpos, hchain⟩
    have ht : 1 ≤ t.coeff := hpos t (List.mem_cons_self ..)
    have hts : IsCanonicalRle ts := by
      rw [isCanonicalRle_iff]
      refine ⟨fun u hu ↦ hpos u (List.mem_cons_of_mem _ hu), ?_⟩
      cases hchain with
      | singleton => exact List.IsChain.nil
      | cons_cons _ htail => exact htail
    have iht := ih hts
    rw [rleDecode_cons, rleEncode_replicate_append t.degree t.coeff ht (rleDecode ts)]
    · rw [iht]
    · intro u us hu
      rw [iht] at hu
      cases hu
      cases hchain with
      | cons_cons hne _ => exact hne

/-- `rleDecode` is injective on canonical run-length polynomials. -/
theorem rleDecode_injective_on_canonical {p q : List (RleTerm α)}
    (hp : IsCanonicalRle p) (hq : IsCanonicalRle q) (h : rleDecode p = rleDecode q) :
    p = q := by
  classical
  rw [← rleEncode_rleDecode hp, ← rleEncode_rleDecode hq, h]

/-- Helper: lexicographic comparison after stripping a common prefix `List.replicate k c`. -/
private theorem replicate_append_lt_iff [LinearOrder α] (k : ℕ) (c : α) (u v : List α) :
    List.replicate k c ++ u < List.replicate k c ++ v ↔ u < v := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append, list_cons_lt_cons_same, ih]

/-- Helper: first element of `rleDecode (t :: ts)` when `1 ≤ t.coeff`. -/
private theorem rleDecode_cons_eq_cons [LinearOrder α] {t : RleTerm α} {ts : List (RleTerm α)}
    (ht : 1 ≤ t.coeff) :
    rleDecode (t :: ts) = t.degree :: (List.replicate (t.coeff - 1) t.degree ++ rleDecode ts) := by
  cases hm : t.coeff with
  | zero => omega
  | succ k =>
    rw [rleDecode_cons, hm, List.replicate_succ, List.cons_append]
    simp

/-- Sharp repair of Section 2 (`paper.md:31-41`): on canonical run-length polynomials,
`rleLexLt p q` holds iff `rleDecode p < rleDecode q`. -/
theorem rleLexLt_iff_rleDecode_lt [LinearOrder α] :
    ∀ {p q : List (RleTerm α)}, IsCanonicalRle p → IsCanonicalRle q →
      (rleLexLt p q ↔ rleDecode p < rleDecode q) := by
  intro p
  induction p with
  | nil =>
    intro q _ hq
    cases q with
    | nil =>
      rw [rleLexLt_nil_nil, rleDecode_nil]
      exact ⟨False.elim, fun h ↦ nomatch h⟩
    | cons b bs =>
      rw [isCanonicalRle_iff] at hq
      have hb : 1 ≤ b.coeff := hq.1 b (List.mem_cons_self ..)
      rw [rleLexLt_nil_cons, rleDecode_nil, rleDecode_cons_eq_cons hb]
      exact ⟨fun _ ↦ List.Lex.nil, fun _ ↦ trivial⟩
  | cons a as ih =>
    intro q hp hq
    rw [isCanonicalRle_iff] at hp hq
    have ha : 1 ≤ a.coeff := hp.1 a (List.mem_cons_self ..)
    cases q with
    | nil =>
      rw [rleLexLt_cons_nil, rleDecode_nil, rleDecode_cons_eq_cons ha]
      exact ⟨False.elim, fun h ↦ nomatch h⟩
    | cons b bs =>
      have hb : 1 ≤ b.coeff := hq.1 b (List.mem_cons_self ..)
      have has : IsCanonicalRle as := by
        rw [isCanonicalRle_iff]
        refine ⟨fun u hu ↦ hp.1 u (List.mem_cons_of_mem _ hu), ?_⟩
        cases hp.2 with
        | singleton => exact List.IsChain.nil
        | cons_cons _ htail => exact htail
      have hbs : IsCanonicalRle bs := by
        rw [isCanonicalRle_iff]
        refine ⟨fun u hu ↦ hq.1 u (List.mem_cons_of_mem _ hu), ?_⟩
        cases hq.2 with
        | singleton => exact List.IsChain.nil
        | cons_cons _ htail => exact htail
      rw [rleLexLt_cons_cons]
      by_cases hdeg : a.degree ≠ b.degree
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hdeg), rleDecode_cons_eq_cons ha,
            rleDecode_cons_eq_cons hb, list_cons_lt_cons_of_ne hdeg]
      · push Not at hdeg
        simp only [hdeg, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hcoeff : a.coeff = b.coeff
        · simp only [hcoeff, ↓reduceIte]
          rw [rleDecode_cons, rleDecode_cons, hdeg, hcoeff, replicate_append_lt_iff]
          exact ih has hbs
        · simp only [hcoeff, ↓reduceIte]
          by_cases hlt : a.coeff < b.coeff
          · simp only [hlt, ↓reduceIte]
            have hsub : b.coeff = a.coeff + (b.coeff - a.coeff) := by omega
            rw [rleDecode_cons, rleDecode_cons, hdeg, hsub, List.replicate_add,
                List.append_assoc, replicate_append_lt_iff]
            have hrem : List.replicate (b.coeff - a.coeff) b.degree ++ rleDecode bs =
                b.degree :: (List.replicate (b.coeff - a.coeff - 1) b.degree ++ rleDecode bs) := by
              cases hk : b.coeff - a.coeff with
              | zero => omega
              | succ k => simp [List.replicate_succ]
            rw [hrem]
            cases as with
            | nil =>
              simp only [rleDecode_nil]
              exact ⟨fun _ ↦ List.Lex.nil, fun _ ↦ trivial⟩
            | cons a' as' =>
              have ha' : 1 ≤ a'.coeff := hp.1 a' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hne' : a'.degree ≠ b.degree := by
                cases hp.2 with
                | cons_cons h _ => rw [← hdeg]; exact h.symm
              rw [rleDecode_cons_eq_cons ha', list_cons_lt_cons_of_ne hne']
          · simp only [hlt, ↓reduceIte]
            have hgt : b.coeff < a.coeff := by omega
            have hsub : a.coeff = b.coeff + (a.coeff - b.coeff) := by omega
            rw [rleDecode_cons, rleDecode_cons, hdeg, hsub, List.replicate_add,
                List.append_assoc, replicate_append_lt_iff]
            have hrem : List.replicate (a.coeff - b.coeff) b.degree ++ rleDecode as =
                b.degree :: (List.replicate (a.coeff - b.coeff - 1) b.degree ++ rleDecode as) := by
              cases hk : a.coeff - b.coeff with
              | zero => omega
              | succ k => simp [List.replicate_succ]
            rw [hrem]
            cases bs with
            | nil =>
              simp only [rleDecode_nil]
              exact ⟨False.elim, fun h ↦ nomatch h⟩
            | cons b' bs' =>
              have hb' : 1 ≤ b'.coeff := hq.1 b' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hne' : b.degree ≠ b'.degree := by
                cases hq.2 with
                | cons_cons h _ => exact h
              rw [rleDecode_cons_eq_cons hb', list_cons_lt_cons_of_ne hne']

/-- Unconditional equivalence between `rleLexLt` on run-length encodings and lexicographic
string order for all strings over any linearly ordered alphabet. -/
theorem rleLexLt_rleEncode_iff_lt [LinearOrder α] (s t : List α) :
    rleLexLt (rleEncode s) (rleEncode t) ↔ s < t := by
  have h := rleLexLt_iff_rleDecode_lt (isCanonicalRle_rleEncode s) (isCanonicalRle_rleEncode t)
  rwa [rleDecode_rleEncode, rleDecode_rleEncode] at h

/-- Sufficiency regime for the literal Section 2 comparison rule `paperPolyLt`: when both
canonical run-length polynomials have strictly decreasing degrees across adjacent terms
(weakly decreasing strings), `paperPolyLt` agrees identically with lexicographic order. -/
theorem paperPolyLt_iff_lt_of_decreasing [LinearOrder α] {p q : List (RleTerm α)}
    (hp : IsCanonicalRle p) (hq : IsCanonicalRle q)
    (hdec_p : p.IsChain (fun a b ↦ b.degree < a.degree))
    (hdec_q : q.IsChain (fun a b ↦ b.degree < a.degree)) :
    paperPolyLt p q ↔ rleDecode p < rleDecode q := by
  rw [← rleLexLt_iff_rleDecode_lt hp hq]
  induction p generalizing q with
  | nil =>
    cases q <;> simp
  | cons a as ih =>
    cases q with
    | nil => simp
    | cons b bs =>
      rw [paperPolyLt_cons_cons, rleLexLt_cons_cons]
      by_cases hdeg : a.degree ≠ b.degree
      · simp [hdeg]
      · push Not at hdeg
        simp only [hdeg, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hcoeff : a.coeff = b.coeff
        · simp only [hcoeff, not_true_eq_false, ↓reduceIte]
          have has : IsCanonicalRle as := by
            rw [isCanonicalRle_iff] at hp ⊢
            refine ⟨fun u hu ↦ hp.1 u (List.mem_cons_of_mem _ hu), ?_⟩
            cases hp.2 with
            | singleton => exact List.IsChain.nil
            | cons_cons _ htail => exact htail
          have hbs : IsCanonicalRle bs := by
            rw [isCanonicalRle_iff] at hq ⊢
            refine ⟨fun u hu ↦ hq.1 u (List.mem_cons_of_mem _ hu), ?_⟩
            cases hq.2 with
            | singleton => exact List.IsChain.nil
            | cons_cons _ htail => exact htail
          have hdp : as.IsChain (fun x y ↦ y.degree < x.degree) := by
            cases hdec_p with
            | singleton => exact List.IsChain.nil
            | cons_cons _ htail => exact htail
          have hdq : bs.IsChain (fun x y ↦ y.degree < x.degree) := by
            cases hdec_q with
            | singleton => exact List.IsChain.nil
            | cons_cons _ htail => exact htail
          exact ih has hbs hdp hdq
        · simp only [hcoeff, not_false_eq_true, ↓reduceIte]
          by_cases hlt : a.coeff < b.coeff
          · simp only [hlt, ↓reduceIte, true_iff]
            cases as with
            | nil => trivial
            | cons a' as' =>
              cases hdec_p with
              | cons_cons h _ => rwa [← hdeg]
          · simp only [hlt, ↓reduceIte, false_iff]
            cases bs with
            | nil => exact id
            | cons b' bs' =>
              cases hdec_q with
              | cons_cons h _ => exact not_lt_of_gt h

/-- Counterexample 1 to the literal Section 2 comparison rule (`paper.md:31-41`):
for `s = [0, 0]` (`"aa"`) and `t = [0, 1]` (`"ab"`) over `Fin 2`, `s < t` lexicographically,
yet `paperPolyLt` reverses the order because `c_t = 1 < 2 = c_s`. -/
theorem paperPolyLt_counterexample_aa_ab :
    let s : List (Fin 2) := [0, 0]
    let t : List (Fin 2) := [0, 1]
    s < t ∧ ¬ paperPolyLt (rleEncode s) (rleEncode t) ∧
      paperPolyLt (rleEncode t) (rleEncode s) := by
  refine ⟨?_, ?_, ?_⟩
  · exact List.Lex.cons (List.Lex.rel (by decide))
  · simp [rleEncode_cons, paperPolyLt_cons_cons]
  · simp [rleEncode_cons, paperPolyLt_cons_cons]

/-- Counterexample 2 on suffixes of a single string `w = [0, 0, 0, 1]` (`"aaab"`):
suffix 0 (`"aaab"`) precedes suffix 1 (`"aab"`) lexicographically, yet `paperPolyLt` places
suffix 1 before suffix 0. -/
theorem paperPolyLt_counterexample_suffixes_aaab :
    let w : List (Fin 2) := [0, 0, 0, 1]
    w.drop 0 < w.drop 1 ∧
      ¬ paperPolyLt (rleEncode (w.drop 0)) (rleEncode (w.drop 1)) ∧
      paperPolyLt (rleEncode (w.drop 1)) (rleEncode (w.drop 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide)))
  · simp [rleEncode_cons, paperPolyLt_cons_cons]
  · simp [rleEncode_cons, paperPolyLt_cons_cons]

/-- Non-monotonicity of leading coefficients inside a single bucket on `w = [0, 0, 0, 1, 0]`
(`"aaaba"`): suffixes `4` (`"a"`, coeff 1), `0` (`"aaaba"`, coeff 3), and `1` (`"aaba"`,
coeff 2) all belong to bucket `[0]` and appear in lexicographic order `4 < 0 < 1`, so neither
ascending nor descending coefficient ordering matches lexicographic suffix order. -/
theorem no_coeff_monotone_order_on_bucket_aaaba :
    let w : List (Fin 2) := [0, 0, 0, 1, 0]
    bucketKey (w.drop 4) = [0] ∧ bucketKey (w.drop 0) = [0] ∧ bucketKey (w.drop 1) = [0] ∧
    leadingCoeff (w.drop 4) = 1 ∧ leadingCoeff (w.drop 0) = 3 ∧ leadingCoeff (w.drop 1) = 2 ∧
    w.drop 4 < w.drop 0 ∧ w.drop 0 < w.drop 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bucketKey_of_factorize_cons (factorize_singleton (0 : Fin 2))]
  · have hf : factorize ([0, 0, 0, 1, 0] : List (Fin 2)) =
        ⟨[0], 3⟩ :: factorize ([1, 0] : List (Fin 2)) := by
      rw [factorize_cons_cons_eq, takeEqRun_cons_eq, takeEqRun_cons_ne (by decide)]
    exact bucketKey_of_factorize_cons hf
  · have hf : factorize ([0, 0, 1, 0] : List (Fin 2)) =
        ⟨[0], 2⟩ :: factorize ([1, 0] : List (Fin 2)) := by
      rw [factorize_cons_cons_eq, takeEqRun_cons_ne (by decide)]
    exact bucketKey_of_factorize_cons hf
  · exact leadingCoeff_of_factorize_cons (factorize_singleton (0 : Fin 2))
  · have hf : factorize ([0, 0, 0, 1, 0] : List (Fin 2)) =
        ⟨[0], 3⟩ :: factorize ([1, 0] : List (Fin 2)) := by
      rw [factorize_cons_cons_eq, takeEqRun_cons_eq, takeEqRun_cons_ne (by decide)]
    exact leadingCoeff_of_factorize_cons hf
  · have hf : factorize ([0, 0, 1, 0] : List (Fin 2)) =
        ⟨[0], 2⟩ :: factorize ([1, 0] : List (Fin 2)) := by
      rw [factorize_cons_cons_eq, takeEqRun_cons_ne (by decide)]
    exact leadingCoeff_of_factorize_cons hf
  · exact List.Lex.cons List.Lex.nil
  · exact List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide)))

end RleOrderTheorems

section FactorizationTheorems

variable {α : Type*} [LinearOrder α]

/-- Decomposition property of `takeEqRun`: the consumed run followed by the remainder equals
the input list. -/
theorem takeEqRun_append (c : α) (l : List α) :
    List.replicate (takeEqRun c l).1 c ++ (takeEqRun c l).2 = l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = c
    · subst hx
      rw [takeEqRun_cons_eq, List.replicate_succ, List.cons_append, ih]
    · rw [takeEqRun_cons_ne hx]; rfl

/-- Maximality of `takeEqRun`: the remainder does not start with `c`. -/
theorem takeEqRun_rest_head_ne (c : α) (l : List α) {d : α} {ds : List α}
    (h : (takeEqRun c l).2 = d :: ds) : d ≠ c := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = c
    · subst hx
      rw [takeEqRun_cons_eq] at h
      exact ih h
    · rw [takeEqRun_cons_ne hx] at h
      cases h
      exact hx

/-- Decomposition property of `takeIncRun`: the increasing segment followed by the remainder
equals the input list. -/
theorem takeIncRun_append (prev : α) (l : List α) :
    (takeIncRun prev l).1 ++ (takeIncRun prev l).2 = l := by
  induction l generalizing prev with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : prev < x
    · rw [takeIncRun_cons_lt hx, List.cons_append, ih x]
    · rw [takeIncRun_cons_not_lt hx]; rfl

/-- Strict monotonicity of the segment returned by `takeIncRun`. -/
theorem takeIncRun_pairwise_lt (prev : α) (l : List α) :
    (prev :: (takeIncRun prev l).1).Pairwise (· < ·) := by
  induction l generalizing prev with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : prev < x
    · rw [takeIncRun_cons_lt hx]
      have htail := ih x
      refine List.pairwise_cons.mpr ⟨?_, htail⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact lt_trans hx (List.rel_of_pairwise_cons htail hy')
    · rw [takeIncRun_cons_not_lt hx]
      simp

/-- Maximality of `takeIncRun`: any character immediately following the increasing segment is
at most the last character of `prev :: (takeIncRun prev l).1`. -/
theorem takeIncRun_rest_head_le (prev : α) (l : List α) {d : α} {ds : List α}
    (h : (takeIncRun prev l).2 = d :: ds) :
    d ≤ (prev :: (takeIncRun prev l).1).getLast (List.cons_ne_nil _ _) := by
  induction l generalizing prev with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : prev < x
    · rw [takeIncRun_cons_lt hx] at h ⊢
      have hlast : (prev :: x :: (takeIncRun x xs).1).getLast (List.cons_ne_nil _ _) =
          (x :: (takeIncRun x xs).1).getLast (List.cons_ne_nil _ _) := by
        simp
      rw [hlast]
      exact ih x h
    · rw [takeIncRun_cons_not_lt hx] at h ⊢
      cases h
      simpa using not_lt.mp hx

/-- Lossless round-trip: decoding `factorize s` recovers `s` identically (Section 2.1). -/
theorem polyDecode_factorize (s : List α) : polyDecode (factorize s) = s := by
  induction hlen : s.length using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    match s with
    | [] => simp
    | [c] => simp [PolyFactor.decode_coeff_one]
    | c :: d :: rest =>
      by_cases heq : c = d
      · subst heq
        rw [factorize_cons_cons_eq, polyDecode_cons, PolyFactor.decode_singleton]
        have hlt : (takeEqRun c rest).2.length < n := by
          have := takeEqRun_snd_length_le c rest
          simp only [List.length_cons] at hlen
          omega
        rw [ih _ hlt _ rfl]
        have happ := takeEqRun_append c rest
        simpa [List.replicate_succ, List.cons_append] using congrArg (fun l ↦ c :: c :: l) happ
      · by_cases hlt : c < d
        · rw [factorize_cons_cons_lt hlt, polyDecode_cons, PolyFactor.decode_coeff_one]
          have hlen' : (takeIncRun d rest).2.length < n := by
            have := takeIncRun_snd_length_le d rest
            simp only [List.length_cons] at hlen
            omega
          rw [ih _ hlen' _ rfl]
          have happ := takeIncRun_append d rest
          simpa [List.cons_append] using congrArg (fun l ↦ c :: d :: l) happ
        · have hgt : d < c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          rw [factorize_cons_cons_gt hgt, polyDecode_cons, PolyFactor.decode_coeff_one]
          have hlen' : (d :: rest).length < n := by
            simp only [List.length_cons] at hlen ⊢
            omega
          rw [ih _ hlen' _ rfl]
          rfl

/-- Every factor produced by `factorize s` satisfies `PolyFactor.IsValid`. -/
theorem factorize_valid (s : List α) : ∀ f ∈ factorize s, f.IsValid := by
  induction hlen : s.length using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    match s with
    | [] => simp
    | [c] =>
      intro f hf
      rw [factorize_singleton, List.mem_singleton] at hf
      subst hf
      rw [PolyFactor.isValid_iff]
      exact ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, le_rfl,
        fun h ↦ absurd h (Nat.lt_irrefl 1)⟩
    | c :: d :: rest =>
      by_cases heq : c = d
      · subst heq
        rw [factorize_cons_cons_eq]
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · rw [PolyFactor.isValid_iff]
          exact ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _,
            Nat.succ_le_succ (Nat.zero_le _), fun _ ↦ rfl⟩
        · have hlt : (takeEqRun c rest).2.length < n := by
            have := takeEqRun_snd_length_le c rest
            simp only [List.length_cons] at hlen
            omega
          exact ih _ hlt _ rfl f hf'
      · by_cases hlt : c < d
        · rw [factorize_cons_cons_lt hlt]
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf'
          · rw [PolyFactor.isValid_iff]
            have htail := takeIncRun_pairwise_lt d rest
            have hpw : (c :: d :: (takeIncRun d rest).1).Pairwise (· < ·) := by
              refine List.pairwise_cons.mpr ⟨?_, htail⟩
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hlt
              · exact lt_trans hlt (List.rel_of_pairwise_cons htail hy')
            exact ⟨List.cons_ne_nil _ _, hpw, le_rfl, fun h ↦ absurd h (Nat.lt_irrefl 1)⟩
          · have hlen' : (takeIncRun d rest).2.length < n := by
              have := takeIncRun_snd_length_le d rest
              simp only [List.length_cons] at hlen
              omega
            exact ih _ hlen' _ rfl f hf'
        · have hgt : d < c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          rw [factorize_cons_cons_gt hgt]
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf'
          · rw [PolyFactor.isValid_iff]
            exact ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, le_rfl,
              fun h ↦ absurd h (Nat.lt_irrefl 1)⟩
          · have hlen' : (d :: rest).length < n := by
              simp only [List.length_cons] at hlen ⊢
              omega
            exact ih _ hlen' _ rfl f hf'

/-- `factorize s` is empty iff `s` is empty. -/
theorem factorize_eq_nil_iff (s : List α) : factorize s = [] ↔ s = [] := by
  constructor
  · intro h
    have hd := polyDecode_factorize s
    rw [h, polyDecode_nil] at hd
    exact hd.symm
  · intro h; subst h; exact factorize_nil

/-- Tail stability of greedy factorization: any suffix of `factorize s` is the greedy
factorization of its own decoded string. -/
theorem factorize_drop_eq (s : List α) (k : ℕ) :
    (factorize s).drop k = factorize (polyDecode ((factorize s).drop k)) := by
  induction k generalizing s with
  | zero => simp [polyDecode_factorize]
  | succ k ih =>
    match s with
    | [] => simp
    | [c] => simp
    | c :: d :: rest =>
      by_cases heq : c = d
      · subst heq
        rw [factorize_cons_cons_eq, List.drop_succ_cons]
        exact ih (takeEqRun c rest).2
      · by_cases hlt : c < d
        · rw [factorize_cons_cons_lt hlt, List.drop_succ_cons]
          exact ih (takeIncRun d rest).2
        · have hgt : d < c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          rw [factorize_cons_cons_gt hgt, List.drop_succ_cons]
          exact ih (d :: rest)

/-- The leading bucket key of a nonempty string is nonempty. -/
theorem bucketKey_ne_nil {s : List α} (hs : s ≠ []) : bucketKey s ≠ [] := by
  cases h : factorize s with
  | nil => exact absurd ((factorize_eq_nil_iff s).mp h) hs
  | cons f fs =>
    rw [bucketKey_of_factorize_cons h]
    exact ((PolyFactor.isValid_iff f).mp (factorize_valid s f (h ▸ List.mem_cons_self ..))).1

/-- `bucketKey s` is strictly increasing. -/
theorem bucketKey_pairwise_lt (s : List α) : (bucketKey s).Pairwise (· < ·) := by
  cases h : factorize s with
  | nil =>
    rw [(factorize_eq_nil_iff s).mp h, bucketKey_nil]
    exact List.Pairwise.nil
  | cons f fs =>
    rw [bucketKey_of_factorize_cons h]
    exact ((PolyFactor.isValid_iff f).mp (factorize_valid s f (h ▸ List.mem_cons_self ..))).2.1

/-- `bucketKey s` is always a prefix of `s`. -/
theorem bucketKey_isPrefix (s : List α) : bucketKey s <+: s := by
  match s with
  | [] => simp
  | [c] =>
    rw [bucketKey_of_factorize_cons (factorize_singleton c)]
  | c :: d :: rest =>
    by_cases heq : c = d
    · subst heq
      rw [bucketKey_of_factorize_cons (factorize_cons_cons_eq c rest)]
      exact ⟨c :: rest, rfl⟩
    · by_cases hlt : c < d
      · rw [bucketKey_of_factorize_cons (factorize_cons_cons_lt hlt rest)]
        refine ⟨(takeIncRun d rest).2, ?_⟩
        simpa [List.cons_append] using
          congrArg (fun l ↦ c :: d :: l) (takeIncRun_append d rest)
      · have hgt : d < c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        rw [bucketKey_of_factorize_cons (factorize_cons_cons_gt hgt rest)]
        exact ⟨d :: rest, rfl⟩

/-- `s` decomposes as `bucketKey s ++ quotientTail s`. -/
theorem bucketKey_append_quotientTail (s : List α) :
    bucketKey s ++ quotientTail s = s := by
  rw [quotientTail_eq_drop]
  rcases bucketKey_isPrefix s with ⟨t, ht⟩
  generalize bucketKey s = k at ht ⊢
  rw [← ht, List.drop_left]

/-- The first character of `bucketKey (c :: cs)` is `c`. -/
theorem bucketKey_head_eq (c : α) (cs : List α) :
    (bucketKey (c :: cs)).head? = some c := by
  have hne : bucketKey (c :: cs) ≠ [] := bucketKey_ne_nil (List.cons_ne_nil _ _)
  have happ := bucketKey_append_quotientTail (c :: cs)
  cases hk : bucketKey (c :: cs) with
  | nil => exact absurd hk hne
  | cons a as =>
    rw [hk, List.cons_append] at happ
    have hhead := congrArg List.head? happ
    simpa using hhead

/-- Maximality of the greedy leading bucket key: if `quotientTail s` is nonempty with head `d`,
then `d` is at most the last character of `bucketKey s`. -/
theorem quotientTail_head_le_bucketKey_getLast {s : List α} (hs : s ≠ []) {d : α} {ds : List α}
    (ht : quotientTail s = d :: ds) :
    d ≤ (bucketKey s).getLast (bucketKey_ne_nil hs) := by
  match s with
  | [] => exact absurd rfl hs
  | [c] =>
    rw [quotientTail_eq_drop, bucketKey_of_factorize_cons (factorize_singleton c)] at ht
    simp at ht
  | c :: x :: rest =>
    by_cases heq : c = x
    · subst heq
      have hbk := bucketKey_of_factorize_cons (factorize_cons_cons_eq c rest)
      rw [quotientTail_eq_drop, hbk] at ht
      simp only [List.length_singleton, List.drop_succ_cons, List.drop_zero] at ht
      cases ht
      simp [hbk]
    · by_cases hlt : c < x
      · have hbk := bucketKey_of_factorize_cons (factorize_cons_cons_lt hlt rest)
        have happ :
            (c :: x :: (takeIncRun x rest).1) ++ (takeIncRun x rest).2 = c :: x :: rest := by
          simpa [List.cons_append] using congrArg (fun l ↦ c :: x :: l) (takeIncRun_append x rest)
        rw [quotientTail_eq_drop, hbk] at ht
        have hdrop : (c :: x :: rest).drop (c :: x :: (takeIncRun x rest).1).length =
            (takeIncRun x rest).2 := by
          rw [← happ, List.drop_left]
        rw [hdrop] at ht
        have hle := takeIncRun_rest_head_le x rest ht
        have hlast : (bucketKey (c :: x :: rest)).getLast (bucketKey_ne_nil hs) =
            (x :: (takeIncRun x rest).1).getLast (List.cons_ne_nil _ _) := by
          simp [hbk]
        rw [hlast]
        exact hle
      · have hgt : x < c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hbk := bucketKey_of_factorize_cons (factorize_cons_cons_gt hgt rest)
        rw [quotientTail_eq_drop, hbk] at ht
        simp only [List.length_singleton, List.drop_succ_cons, List.drop_zero] at ht
        cases ht
        simp [hbk, le_of_lt hgt]

/-- Exact reconstruction of a nonempty string `s` from its leading bucket key, leading
coefficient, and residue string. -/
theorem eq_leading_append_residueString {s : List α} (hs : s ≠ []) :
    (PolyFactor.mk (bucketKey s) (leadingCoeff s)).decode ++ residueString s = s := by
  cases h : factorize s with
  | nil => exact absurd ((factorize_eq_nil_iff s).mp h) hs
  | cons f fs =>
    rw [bucketKey_of_factorize_cons h, leadingCoeff_of_factorize_cons h,
        residueString_eq_polyDecode_factorResidue, factorResidue_of_factorize_cons h]
    have hd := polyDecode_factorize s
    rw [h, polyDecode_cons] at hd
    exact hd

/-- Exact residue characterization for singleton-bucket strings `bucketKey s = [c]`:
`s = List.replicate (leadingCoeff s) c ++ residueString s`, `1 ≤ leadingCoeff s`, and
any head character `d` of `residueString s` differs from `c` (and satisfies `d < c` if
`leadingCoeff s = 1`). -/
theorem singleton_bucket_decomp {s : List α} {c : α} (hb : bucketKey s = [c]) :
    1 ≤ leadingCoeff s ∧
    s = List.replicate (leadingCoeff s) c ++ residueString s ∧
    (∀ d ds, residueString s = d :: ds → d ≠ c) ∧
    (leadingCoeff s = 1 → ∀ d ds, residueString s = d :: ds → d < c) := by
  match s with
  | [] => simp at hb
  | [a] =>
    have hf := factorize_singleton a
    rw [bucketKey_of_factorize_cons hf] at hb
    cases hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [leadingCoeff_of_factorize_cons hf]
    · simp [leadingCoeff_of_factorize_cons hf, residueString_eq_polyDecode_factorResidue,
            factorResidue_of_factorize_cons hf]
    · intro d ds hd
      simp [residueString_eq_polyDecode_factorResidue, factorResidue_of_factorize_cons hf] at hd
    · intro _ d ds hd
      simp [residueString_eq_polyDecode_factorResidue, factorResidue_of_factorize_cons hf] at hd
  | a :: b :: rest =>
    by_cases heq : a = b
    · subst heq
      have hf := factorize_cons_cons_eq a rest
      rw [bucketKey_of_factorize_cons hf] at hb
      cases hb
      have hlc : leadingCoeff (c :: c :: rest) = (takeEqRun c rest).1 + 2 :=
        leadingCoeff_of_factorize_cons hf
      have hres : residueString (c :: c :: rest) = (takeEqRun c rest).2 := by
        rw [residueString_eq_polyDecode_factorResidue, factorResidue_of_factorize_cons hf,
            polyDecode_factorize]
      refine ⟨by rw [hlc]; omega, ?_, ?_, ?_⟩
      · rw [hlc, hres]
        have happ := takeEqRun_append c rest
        simpa [List.replicate_succ, List.cons_append] using
          (congrArg (fun l ↦ c :: c :: l) happ).symm
      · intro d ds hd
        rw [hres] at hd
        exact takeEqRun_rest_head_ne c rest hd
      · intro h1; rw [hlc] at h1; omega
    · by_cases hlt : a < b
      · have hf := factorize_cons_cons_lt hlt rest
        rw [bucketKey_of_factorize_cons hf] at hb
        cases hb
      · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hf := factorize_cons_cons_gt hgt rest
        rw [bucketKey_of_factorize_cons hf] at hb
        cases hb
        have hlc : leadingCoeff (c :: b :: rest) = 1 :=
          leadingCoeff_of_factorize_cons hf
        have hres : residueString (c :: b :: rest) = b :: rest := by
          rw [residueString_eq_polyDecode_factorResidue, factorResidue_of_factorize_cons hf,
              polyDecode_factorize]
        refine ⟨by rw [hlc], ?_, ?_, ?_⟩
        · rw [hlc, hres]; rfl
        · intro d ds hd
          rw [hres] at hd; cases hd
          exact ne_of_lt hgt
        · intro _ d ds hd
          rw [hres] at hd; cases hd
          exact hgt

/-- Section 3 extreme case 1 (`paper.md:61`): when all `n` characters of `s` are pairwise
distinct, the `n` suffixes produce `n` distinct leading factors (buckets). -/
theorem distinctBuckets_length_of_nodup {s : List α} (hs : s.Nodup) :
    (distinctBuckets s).length = s.length := by
  have hinj : ∀ i ∈ List.range s.length, ∀ j ∈ List.range s.length,
      bucketKey (s.drop i) = bucketKey (s.drop j) → i = j := by
    intro i hi j hj hbk
    rw [List.mem_range] at hi hj
    have hsi : s.drop i = s[i] :: s.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hsj : s.drop j = s[j] :: s.drop (j + 1) := List.drop_eq_getElem_cons hj
    have h1 := bucketKey_head_eq s[i] (s.drop (i + 1))
    have h2 := bucketKey_head_eq s[j] (s.drop (j + 1))
    rw [← hsi] at h1
    rw [← hsj] at h2
    rw [hbk, h2] at h1
    have hch : s[i] = s[j] := Option.some.inj h1.symm
    exact (hs.getElem_inj_iff (i := i) (j := j)).mp hch
  have hnd_map : ((List.range s.length).map (fun i ↦ bucketKey (s.drop i))).Nodup :=
    (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj h ↦ hinj i hi j hj h
  have hperm : (distinctBuckets s).Perm
      ((List.range s.length).map (fun i ↦ bucketKey (s.drop i))) := by
    refine (List.perm_ext_iff_of_nodup (distinctBuckets_nodup s) hnd_map).mpr fun b ↦ ?_
    rw [mem_distinctBuckets, List.mem_map]
    simp only [List.mem_range]
  rw [hperm.length_eq, List.length_map, List.length_range]

/-- Helper: `takeEqRun c (List.replicate k c) = (k, [])`. -/
private theorem takeEqRun_replicate (c : α) (k : ℕ) :
    takeEqRun c (List.replicate k c) = (k, []) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, takeEqRun_cons_eq, ih]

omit [LinearOrder α] in
/-- Helper: dropping `i` elements from `List.replicate n c`. -/
private theorem drop_replicate_eq (i n : ℕ) (c : α) :
    (List.replicate n c).drop i = List.replicate (n - i) c := by
  induction i generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [List.replicate_succ, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
      exact ih m

/-- Section 3 extreme case 2 (`paper.md:61`): when all `n > 0` characters of `s` are identical
(`s = List.replicate n c`), all `n` suffixes share the single bucket `[c]` with pairwise
distinct coefficients `n - i` (`i = 0, ..., n - 1`). -/
theorem all_same_single_bucket_distinct_coeffs {n : ℕ} (hn : 0 < n) (c : α) :
    let s := List.replicate n c
    distinctBuckets s = [[c]] ∧
      ∀ i < n, bucketKey (s.drop i) = [c] ∧ leadingCoeff (s.drop i) = n - i := by
  intro s
  have hstep : ∀ i < n, bucketKey (s.drop i) = [c] ∧ leadingCoeff (s.drop i) = n - i := by
    intro i hi
    have hdrop : s.drop i = List.replicate (n - i) c := drop_replicate_eq i n c
    rw [hdrop]
    cases hm : n - i with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        simp only [Nat.zero_add, List.replicate_one]
        exact ⟨bucketKey_of_factorize_cons (factorize_singleton c),
               leadingCoeff_of_factorize_cons (factorize_singleton c)⟩
      | succ k' =>
        have hrep : List.replicate (k' + 2) c = c :: c :: List.replicate k' c := by
          simp [List.replicate_succ]
        rw [hrep]
        have hf := factorize_cons_cons_eq c (List.replicate k' c)
        rw [takeEqRun_replicate] at hf
        exact ⟨bucketKey_of_factorize_cons hf, leadingCoeff_of_factorize_cons hf⟩
  refine ⟨?_, hstep⟩
  have hmem : ∀ b, b ∈ distinctBuckets s ↔ b = [c] := by
    intro b
    rw [mem_distinctBuckets]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [s, List.length_replicate] at hi
      exact (hstep i hi).1
    · rintro rfl
      refine ⟨0, by simp [s, hn], (hstep 0 hn).1⟩
  cases hdb : distinctBuckets s with
  | nil =>
    have := (hmem [c]).mpr rfl
    rw [hdb] at this
    exact nomatch this
  | cons b bs =>
    have hb : b = [c] := (hmem b).mp (by rw [hdb]; exact List.mem_cons_self ..)
    subst hb
    cases bs with
    | nil => rfl
    | cons b' bs' =>
      have hb' : b' = [c] :=
        (hmem b').mp (by rw [hdb]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      subst hb'
      have hnd := distinctBuckets_nodup s
      rw [hdb] at hnd
      exact absurd (List.mem_cons_self ..) (List.nodup_cons.mp hnd).1

end FactorizationTheorems

end Papers.arxiv_2210_01475
