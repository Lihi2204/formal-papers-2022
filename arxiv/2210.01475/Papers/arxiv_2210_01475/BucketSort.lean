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

public import Papers.arxiv_2210_01475.PolynomialOrder
public import CslibFrontier.Algorithms.Sorting.Counting
import Mathlib.Data.List.Sort

/-!
# Bucket-Based Suffix Sort (Proposition 3.1) and Two-Stack Factorization (Section 5)

Formalizes Sections 3, 3.1, the suffix-reuse observation of Section 4.1, and Section 5 of
Kunal Chowdhury, *"Designing a parallel suffix sort"* (`arXiv:2210.01475`,
`paper.md`), connecting directly to
`Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray` and `Cslib.Algorithms.CountingSort`.

## Main results

* `Papers.arxiv_2210_01475.leftDiv_eq_some_iff`, `leftDiv_append`, `leftDiv_bucketKey`,
  `concat_not_comm`, `polyFactor_concat_not_comm`: non-commutative left-division of
  strings and polynomials (Section 3, `paper.md:64`).
* `Papers.arxiv_2210_01475.lt_of_bucketKey_lt`: unconditional cross-bucket monotonicity
  (`bucketKey u < bucketKey v → u < v`).
* `Papers.arxiv_2210_01475.bucketEntryLt_iff_lt` and
  `residueString_lt_iff_of_long_bucket`: exact intra-bucket equivalence on
  `(leadingCoeff, residueString)` pairs.
* `Papers.arxiv_2210_01475.isSuffixArray_bucketSuffixSort` and
  `bucketSuffixSort_eq_suffixArray`: full proof of Proposition 3.1 (`paper.md:66-71`),
  establishing `Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray s (bucketSuffixSort s)`.
* `Papers.arxiv_2210_01475.countingSort_bucket_scatter`: parallel bucket partitioning via
  `Cslib.Algorithms.CountingSort.position` and `scatter_span_image`.
* `Papers.arxiv_2210_01475.residueString_eq_drop_add` and
  `residue_order_from_suffix_order`: Section 4.1 reuse observation (`paper.md:90`).
* `Papers.arxiv_2210_01475.not_isSuffixArray_naiveBucketSuffixSort`: formal counterexample
  showing that sorting within buckets by the literal Section 2 ascending-coefficient order
  fails on `"aaab"`.
* `Papers.arxiv_2210_01475.paperStackQueueFactorize_mixed_counterexample_aab`,
  `paperStackQueueFactorize_mixed_counterexample_abb`, and `stackQueueFactorize_eq_factorize`:
  discrepancy witnesses for literal Section 5 (`paper.md:256-271`) and full equivalence of
  the repaired two-stack + queue algorithm with `factorize`.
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
  rw [list_cons_lt_cons_iff]; simp [h]

private theorem append_left_lt_iff {β : Type*} [LinearOrder β] (p u v : List β) :
    p ++ u < p ++ v ↔ u < v := by
  induction p with
  | nil => simp
  | cons a as ih =>
    rw [List.cons_append, List.cons_append, list_cons_lt_cons_iff]
    simp [ih]

section LeftDivision

variable {α β : Type*}

/-- Exact characterization of non-commutative left-division (`paper.md:64`):
`leftDiv x s = some y` iff `x ++ y = s`. -/
theorem leftDiv_eq_some_iff [DecidableEq β] (x s y : List β) :
    leftDiv x s = some y ↔ x ++ y = s := by
  induction x generalizing s with
  | nil =>
    rw [leftDiv_nil, List.nil_append]
    exact ⟨fun h ↦ (Option.some.inj h).symm, fun h ↦ congrArg some h.symm⟩
  | cons a as ih =>
    cases s with
    | nil =>
      rw [leftDiv_cons_nil]
      simp
    | cons c cs =>
      rw [leftDiv_cons_cons]
      by_cases hac : a = c
      · subst hac
        simp only [↓reduceIte, List.cons_append, List.cons.injEq, true_and]
        exact ih cs
      · simp only [hac, ↓reduceIte, List.cons_append, List.cons.injEq, false_and, iff_false]
        intro h; cases h

/-- Left-dividing `x ++ y` by `x` returns `some y` (Section 3, `paper.md:64`). -/
theorem leftDiv_append [DecidableEq β] (x y : List β) :
    leftDiv x (x ++ y) = some y :=
  (leftDiv_eq_some_iff x (x ++ y) y).mpr rfl

/-- Left-dividing any string `s` by its leading bucket key yields `some (quotientTail s)`. -/
theorem leftDiv_bucketKey [LinearOrder α] (s : List α) :
    leftDiv (bucketKey s) s = some (quotientTail s) :=
  (leftDiv_eq_some_iff (bucketKey s) s (quotientTail s)).mpr (bucketKey_append_quotientTail s)

/-- Non-commutativity of string concatenation on distinct characters (Section 3, `paper.md:64`). -/
theorem concat_not_comm {a b : β} (h : a ≠ b) : [a] ++ [b] ≠ [b] ++ [a] := by
  intro heq
  simp only [List.singleton_append, List.cons.injEq] at heq
  exact h heq.1

/-- Non-commutativity of polynomial factor concatenation (Section 3, `paper.md:64`). -/
theorem polyFactor_concat_not_comm {a b : α} (h : a ≠ b) :
    ([⟨[a], 1⟩] : List (PolyFactor α)) ++ [⟨[b], 1⟩] ≠ [⟨[b], 1⟩] ++ [⟨[a], 1⟩] := by
  intro heq
  simp only [List.singleton_append, List.cons.injEq, PolyFactor.mk.injEq] at heq
  exact h heq.1.1.1

end LeftDivision

section BucketOrderTheorems

variable {α : Type*} [LinearOrder α]

/-- Helper for cross-bucket monotonicity by induction on the smaller bucket key `k₁`. -/
private theorem append_lt_append_of_key_lt :
    ∀ {k₁ k₂ t₁ t₂ : List α} (hk₁ : k₁ ≠ []),
      k₂.Pairwise (· < ·) →
      (∀ d ds, t₁ = d :: ds → d ≤ k₁.getLast hk₁) →
      k₁ < k₂ →
      k₁ ++ t₁ < k₂ ++ t₂ := by
  intro k₁
  induction k₁ with
  | nil => intro _ _ _ hk₁; exact absurd rfl hk₁
  | cons a as ih =>
    intro k₂ t₁ t₂ hk₁ hk₂_inc hmax hlt
    cases k₂ with
    | nil => exact nomatch hlt
    | cons b bs =>
      rw [list_cons_lt_cons_iff] at hlt
      rcases hlt with hab | ⟨rfl, htail⟩
      · exact List.Lex.rel hab
      · rw [List.cons_append, List.cons_append, list_cons_lt_cons_iff]
        right
        refine ⟨rfl, ?_⟩
        cases as with
        | nil =>
          cases bs with
          | nil => exact nomatch htail
          | cons b' bs' =>
            have hab' : a < b' := List.rel_of_pairwise_cons hk₂_inc (List.mem_cons_self ..)
            cases t₁ with
            | nil => exact List.Lex.nil
            | cons d ds =>
              have hda : d ≤ a := by simpa using hmax d ds rfl
              exact List.Lex.rel (lt_of_le_of_lt hda hab')
        | cons a' as' =>
          have hlast : (a :: a' :: as').getLast hk₁ =
              (a' :: as').getLast (List.cons_ne_nil _ _) := by simp
          rw [hlast] at hmax
          exact ih (List.cons_ne_nil _ _) (List.Pairwise.of_cons hk₂_inc) hmax htail

/-- Unconditional cross-bucket monotonicity (core of Proposition 3.1): if a nonempty string `u`
satisfies `bucketKey u < bucketKey v`, then `u < v` lexicographically. -/
theorem lt_of_bucketKey_lt {u v : List α} (hu : u ≠ [])
    (h : bucketKey u < bucketKey v) : u < v := by
  rw [← bucketKey_append_quotientTail u, ← bucketKey_append_quotientTail v]
  exact append_lt_append_of_key_lt (bucketKey_ne_nil hu) (bucketKey_pairwise_lt v)
    (fun d ds ht ↦ quotientTail_head_le_bucketKey_getLast hu ht) h

/-- Within any bucket, lexicographic comparison of strings equals lexicographic comparison of
their bucket quotient tails. -/
theorem quotientTail_lt_iff {u v : List α} (hb : bucketKey u = bucketKey v) :
    quotientTail u < quotientTail v ↔ u < v := by
  conv_rhs => rw [← bucketKey_append_quotientTail u, ← bucketKey_append_quotientTail v, hb]
  exact (append_left_lt_iff (bucketKey v) (quotientTail u) (quotientTail v)).symm

/-- Exact intra-bucket equivalence (repaired Proposition 3.1): for any two nonempty strings
sharing the same bucket key `bucketKey u = bucketKey v`, `bucketEntryLt` on their
`(leadingCoeff, residueString)` pairs is equivalent to lexicographic order `u < v`. -/
theorem bucketEntryLt_iff_lt {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (hb : bucketKey u = bucketKey v) :
    bucketEntryLt (bucketKey u) (leadingCoeff u, residueString u)
      (leadingCoeff v, residueString v) ↔ u < v := by
  have hk_ne : bucketKey u ≠ [] := bucketKey_ne_nil hu
  cases hk : bucketKey u with
  | nil => exact absurd hk hk_ne
  | cons c ks =>
    cases ks with
    | nil =>
      have hbu : bucketKey u = [c] := hk
      have hbv : bucketKey v = [c] := hb.symm.trans hk
      rcases singleton_bucket_decomp hbu with ⟨_, hsu, hneu, _⟩
      rcases singleton_bucket_decomp hbv with ⟨_, hsv, hnev, _⟩
      rw [bucketEntryLt_iff]
      by_cases hmeq : leadingCoeff u = leadingCoeff v
      · simp only [hmeq, ↓reduceIte]
        conv_rhs => rw [hsu, hsv, hmeq]
        exact (append_left_lt_iff (List.replicate (leadingCoeff v) c)
          (residueString u) (residueString v)).symm
      · simp only [hmeq, ↓reduceIte]
        by_cases hmlt : leadingCoeff u < leadingCoeff v
        · simp only [hmlt, ↓reduceIte]
          have hsub : leadingCoeff v = leadingCoeff u + (leadingCoeff v - leadingCoeff u) := by
            omega
          conv_rhs =>
            rw [hsu, hsv, hsub, List.replicate_add, List.append_assoc]
          rw [append_left_lt_iff]
          have hrem : List.replicate (leadingCoeff v - leadingCoeff u) c ++ residueString v =
              c :: (List.replicate (leadingCoeff v - leadingCoeff u - 1) c ++ residueString v) := by
            cases hr : leadingCoeff v - leadingCoeff u with
            | zero => omega
            | succ k => simp [List.replicate_succ]
          rw [hrem]
          cases hru : residueString u with
          | nil => exact ⟨fun _ ↦ List.Lex.nil, fun _ ↦ trivial⟩
          | cons d ds =>
            have hdc : d ≠ c := hneu d ds hru
            exact (list_cons_lt_cons_of_ne hdc _ _).symm
        · simp only [hmlt, ↓reduceIte]
          have hmgt : leadingCoeff v < leadingCoeff u := by omega
          have hsub : leadingCoeff u = leadingCoeff v + (leadingCoeff u - leadingCoeff v) := by
            omega
          conv_rhs =>
            rw [hsu, hsv, hsub, List.replicate_add, List.append_assoc]
          rw [append_left_lt_iff]
          have hrem : List.replicate (leadingCoeff u - leadingCoeff v) c ++ residueString u =
              c :: (List.replicate (leadingCoeff u - leadingCoeff v - 1) c ++ residueString u) := by
            cases hr : leadingCoeff u - leadingCoeff v with
            | zero => omega
            | succ k => simp [List.replicate_succ]
          rw [hrem]
          cases hrv : residueString v with
          | nil => exact ⟨False.elim, fun h ↦ nomatch h⟩
          | cons d ds =>
            have hdc : c ≠ d := (hnev d ds hrv).symm
            exact (list_cons_lt_cons_of_ne hdc _ _).symm
    | cons c' ks' =>
      have hcu : leadingCoeff u = 1 := by
        cases hfu : factorize u with
        | nil => exact absurd ((factorize_eq_nil_iff u).mp hfu) hu
        | cons f fs =>
          have hval :=
            (PolyFactor.isValid_iff f).mp (factorize_valid u f (hfu ▸ List.mem_cons_self ..))
          have hfk : f.key = c :: c' :: ks' := by rw [← bucketKey_of_factorize_cons hfu, hk]
          rw [leadingCoeff_of_factorize_cons hfu]
          by_contra hne
          have hgt : 1 < f.coeff := by omega
          have hlen := hval.2.2.2 hgt
          rw [hfk] at hlen
          simp at hlen
      have hcv : leadingCoeff v = 1 := by
        cases hfv : factorize v with
        | nil => exact absurd ((factorize_eq_nil_iff v).mp hfv) hv
        | cons f fs =>
          have hval :=
            (PolyFactor.isValid_iff f).mp (factorize_valid v f (hfv ▸ List.mem_cons_self ..))
          have hfk : f.key = c :: c' :: ks' := by
            rw [← bucketKey_of_factorize_cons hfv, ← hb, hk]
          rw [leadingCoeff_of_factorize_cons hfv]
          by_contra hne
          have hgt : 1 < f.coeff := by omega
          have hlen := hval.2.2.2 hgt
          rw [hfk] at hlen
          simp at hlen
      rw [bucketEntryLt_iff, hcu, hcv]
      simp only [↓reduceIte]
      have hsu := eq_leading_append_residueString hu
      have hsv := eq_leading_append_residueString hv
      rw [hcu, PolyFactor.decode_coeff_one, hk] at hsu
      rw [hcv, PolyFactor.decode_coeff_one, ← hb, hk] at hsv
      conv_rhs => rw [← hsu, ← hsv]
      exact (append_left_lt_iff (c :: c' :: ks') (residueString u) (residueString v)).symm

/-- For multi-character buckets (`2 ≤ (bucketKey u).length`), coefficients are always `1` and
string comparison reduces directly to comparing residue strings. -/
theorem residueString_lt_iff_of_long_bucket {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (hb : bucketKey u = bucketKey v) (hlen : 2 ≤ (bucketKey u).length) :
    leadingCoeff u = 1 ∧ leadingCoeff v = 1 ∧ (residueString u < residueString v ↔ u < v) := by
  have hcu : leadingCoeff u = 1 := by
    cases hfu : factorize u with
    | nil => exact absurd ((factorize_eq_nil_iff u).mp hfu) hu
    | cons f fs =>
      have hval := (PolyFactor.isValid_iff f).mp (factorize_valid u f (hfu ▸ List.mem_cons_self ..))
      have hfk : f.key = bucketKey u := (bucketKey_of_factorize_cons hfu).symm
      rw [leadingCoeff_of_factorize_cons hfu]
      by_contra hne
      have h1 := hval.2.2.2 (by omega)
      rw [hfk] at h1
      omega
  have hcv : leadingCoeff v = 1 := by
    cases hfv : factorize v with
    | nil => exact absurd ((factorize_eq_nil_iff v).mp hfv) hv
    | cons f fs =>
      have hval := (PolyFactor.isValid_iff f).mp (factorize_valid v f (hfv ▸ List.mem_cons_self ..))
      have hfk : f.key = bucketKey u := by rw [← bucketKey_of_factorize_cons hfv, ← hb]
      rw [leadingCoeff_of_factorize_cons hfv]
      by_contra hne
      have h1 := hval.2.2.2 (by omega)
      rw [hfk] at h1
      omega
  refine ⟨hcu, hcv, ?_⟩
  have hiff := bucketEntryLt_iff_lt hu hv hb
  rw [bucketEntryLt_iff, hcu, hcv] at hiff
  simpa using hiff

/-- Congruence for `List.orderedInsert` when two relations agree on `x` against every element
of `l`. -/
private theorem orderedInsert_eq_of_eq_on {β : Type*} (r₁ r₂ : β → β → Prop)
    [DecidableRel r₁] [DecidableRel r₂] (x : β) :
    ∀ (l : List β), (∀ y ∈ l, r₁ x y ↔ r₂ x y) →
      l.orderedInsert r₁ x = l.orderedInsert r₂ x := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons y ys ih =>
    intro h
    have hxy : r₁ x y ↔ r₂ x y := h y (List.mem_cons_self ..)
    simp only [List.orderedInsert_cons, hxy]
    split_ifs
    · rfl
    · congr 1
      exact ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz)

/-- Congruence for `List.insertionSort` when two relations agree on all pairs in the list. -/
private theorem insertionSort_eq_of_eq_on {β : Type*} (r₁ r₂ : β → β → Prop)
    [DecidableRel r₁] [DecidableRel r₂] :
    ∀ (l : List β), (∀ x ∈ l, ∀ y ∈ l, r₁ x y ↔ r₂ x y) →
      l.insertionSort r₁ = l.insertionSort r₂ := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    rw [List.insertionSort_cons, List.insertionSort_cons]
    rw [ih fun a ha b hb ↦ h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]
    refine orderedInsert_eq_of_eq_on r₁ r₂ x _ fun y hy ↦ ?_
    rw [List.mem_insertionSort] at hy
    exact h x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy)

omit [LinearOrder α] in
/-- Distinct suffix starting indices produce distinct suffixes. -/
private theorem drop_ne_drop {s : List α} {i j : ℕ} (hi : i < s.length) (hj : j < s.length)
    (hij : i ≠ j) : s.drop i ≠ s.drop j := by
  intro heq
  have := congrArg List.length heq
  simp only [List.length_drop] at this
  omega

/-- Within a bucket `b`, `(leadingCoeff, residueString)` determines a nonempty suffix uniquely. -/
private theorem drop_eq_of_entry_eq {s : List α} {b : List α} {i j : ℕ}
    (hi : i < s.length) (hj : j < s.length)
    (hbi : bucketKey (s.drop i) = b) (hbj : bucketKey (s.drop j) = b)
    (he : (leadingCoeff (s.drop i), residueString (s.drop i)) =
          (leadingCoeff (s.drop j), residueString (s.drop j))) :
    s.drop i = s.drop j := by
  have hni : s.drop i ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hnj : s.drop j ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hci : leadingCoeff (s.drop i) = leadingCoeff (s.drop j) := congrArg Prod.fst he
  have hri : residueString (s.drop i) = residueString (s.drop j) := congrArg Prod.snd he
  rw [← eq_leading_append_residueString hni, ← eq_leading_append_residueString hnj,
      hbi, hbj, hci, hri]

/-- Every bucket `bucketIndices s b` is strictly sorted by suffix order. -/
theorem bucketIndices_pairwise_drop_lt (s : List α) (b : List α) :
    (bucketIndices s b).Pairwise (fun i j ↦ s.drop i < s.drop j) := by
  let flt := (List.range s.length).filter (fun i ↦ decide (bucketKey (s.drop i) = b))
  have heq_is : bucketIndices s b = flt.insertionSort (fun i j ↦ s.drop i ≤ s.drop j) := by
    rw [bucketIndices_eq_insertionSort]
    refine insertionSort_eq_of_eq_on _ _ flt fun i hi j hj ↦ ?_
    simp only [flt, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi hj
    have hni : s.drop i ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hnj : s.drop j ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hlt_iff := bucketEntryLt_iff_lt hni hnj (hi.2.trans hj.2.symm)
    rw [hi.2] at hlt_iff
    have heq_iff : (leadingCoeff (s.drop i), residueString (s.drop i)) =
        (leadingCoeff (s.drop j), residueString (s.drop j)) ↔ s.drop i = s.drop j := by
      refine ⟨drop_eq_of_entry_eq hi.1 hj.1 hi.2 hj.2, fun h ↦ by rw [h]⟩
    dsimp only
    rw [hlt_iff, heq_iff, le_iff_lt_or_eq]
  rw [heq_is]
  have htrans : IsTrans ℕ (fun i j ↦ s.drop i ≤ s.drop j) :=
    ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₁ h₂⟩
  have htot : Std.Total (fun i j ↦ s.drop i ≤ s.drop j) :=
    ⟨fun a b ↦ le_total (s.drop a) (s.drop b)⟩
  have hle : (flt.insertionSort (fun i j ↦ s.drop i ≤ s.drop j)).Pairwise
      (fun i j ↦ s.drop i ≤ s.drop j) :=
    List.pairwise_insertionSort (fun i j ↦ s.drop i ≤ s.drop j) flt
  have hnd : (flt.insertionSort (fun i j ↦ s.drop i ≤ s.drop j)).Nodup :=
    (List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_range.filter _)
  refine (hle.and hnd).imp_of_mem fun {i j} hi hj ⟨hij, hne⟩ ↦ ?_
  rw [List.mem_insertionSort] at hi hj
  simp only [flt, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi hj
  exact lt_of_le_of_ne hij (drop_ne_drop hi.1 hj.1 hne)

/-- **Main Theorem (Proposition 3.1, `paper.md:66-71`)**:
Partitioning suffixes of `s` into ordered leading-factor buckets, sorting each bucket by
`(leadingCoeff, residueString)` under `bucketEntryLt`, and concatenating yields a valid
suffix array (`Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray`). -/
theorem isSuffixArray_bucketSuffixSort (s : List α) :
    Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray s (bucketSuffixSort s) := by
  have hmem_bi : ∀ b i, i ∈ bucketIndices s b ↔ i < s.length ∧ bucketKey (s.drop i) = b := by
    intro b i
    rw [(bucketIndices_perm_filter s b).mem_iff, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
  have hpw : (bucketSuffixSort s).Pairwise (fun i j ↦ s.drop i < s.drop j) := by
    rw [bucketSuffixSort_eq_flatten, List.pairwise_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [List.mem_map] at hl
      rcases hl with ⟨b, _, rfl⟩
      exact bucketIndices_pairwise_drop_lt s b
    · rw [List.pairwise_map]
      exact (distinctBuckets_pairwise_lt s).imp fun {b₁ b₂} hlt i hi j hj ↦ by
        rcases (hmem_bi b₁ i).mp hi with ⟨hi_lt, hbi⟩
        rcases (hmem_bi b₂ j).mp hj with ⟨hj_lt, hbj⟩
        have hni : s.drop i ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        exact lt_of_bucketKey_lt hni (hbi.symm ▸ hbj.symm ▸ hlt)
  have hnd : (bucketSuffixSort s).Nodup :=
    hpw.imp fun {a b} (hlt : s.drop a < s.drop b) (heq : a = b) ↦ lt_irrefl _ (heq ▸ hlt)
  have hperm : (bucketSuffixSort s).Perm (List.range s.length) := by
    refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun i ↦ ?_
    rw [bucketSuffixSort_eq_flatten, List.mem_flatten, List.mem_range]
    constructor
    · rintro ⟨l, hl, hi⟩
      rw [List.mem_map] at hl
      rcases hl with ⟨b, _, rfl⟩
      exact ((hmem_bi b i).mp hi).1
    · intro hi
      refine ⟨bucketIndices s (bucketKey (s.drop i)), ?_, (hmem_bi _ i).mpr ⟨hi, rfl⟩⟩
      exact List.mem_map_of_mem ((mem_distinctBuckets s).mpr ⟨i, hi, rfl⟩)
  exact ⟨hperm, hpw⟩

/-- Corollary: `bucketSuffixSort s` equals the canonical reference suffix array
`Cslib.Algorithms.Lean.SuffixArray.suffixArray s`. -/
theorem bucketSuffixSort_eq_suffixArray (s : List α) :
    bucketSuffixSort s = Cslib.Algorithms.Lean.SuffixArray.suffixArray s :=
  (Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff_eq_suffixArray).mp
    (isSuffixArray_bucketSuffixSort s)

/-- Bucket rank assigned to suffix `i` of `s`: its index in `distinctBuckets s`. -/
def bucketRank (s : List α) (i : ℕ) : ℕ :=
  (distinctBuckets s).idxOf (bucketKey (s.drop i))

/-- Parallel counting-sort bucket scatter (connecting Section 3 & Section 7 to
`Cslib.Algorithms.CountingSort`): scattering suffix positions `0..s.length - 1` by
`bucketRank s` via `Cslib.Algorithms.CountingSort.position` is a bijection on `Fin s.length`,
respects suffix order across distinct buckets, and maps each bucket `r` onto a contiguous
output interval. -/
theorem countingSort_bucket_scatter (s : List α) :
    Function.Bijective
      (fun i : Fin s.length ↦
        (⟨Cslib.Algorithms.CountingSort.position (bucketRank s) s.length i.val,
          Cslib.Algorithms.CountingSort.position_lt (bucketRank s) i.isLt⟩ : Fin s.length)) ∧
    (∀ i j : ℕ, i < s.length → j < s.length → bucketRank s i < bucketRank s j →
      Cslib.Algorithms.CountingSort.position (bucketRank s) s.length i <
        Cslib.Algorithms.CountingSort.position (bucketRank s) s.length j ∧
      s.drop i < s.drop j) ∧
    (∀ (r : ℕ) (stored : ℕ → ℕ),
      (∀ i < s.length,
        stored (Cslib.Algorithms.CountingSort.position (bucketRank s) s.length i) = i) →
      (Finset.Ico (Nat.count (fun k ↦ bucketRank s k < r) s.length)
        (Nat.count (fun k ↦ bucketRank s k < r + 1) s.length)).image stored =
      ((Finset.range s.length).filter (fun i ↦ bucketRank s i = r)).image id) := by
  refine ⟨Cslib.Algorithms.CountingSort.position_bijective (bucketRank s) s.length, ?_, ?_⟩
  · intro i j hi hj hlt
    refine ⟨Cslib.Algorithms.CountingSort.position_lt_key (bucketRank s) hi hlt, ?_⟩
    have hmi : bucketKey (s.drop i) ∈ distinctBuckets s :=
      (mem_distinctBuckets s).mpr ⟨i, hi, rfl⟩
    have hmj : bucketKey (s.drop j) ∈ distinctBuckets s :=
      (mem_distinctBuckets s).mpr ⟨j, hj, rfl⟩
    have hri : bucketRank s i < (distinctBuckets s).length :=
      List.idxOf_lt_length_of_mem hmi
    have hrj : bucketRank s j < (distinctBuckets s).length :=
      List.idxOf_lt_length_of_mem hmj
    have hgi : (distinctBuckets s)[bucketRank s i]'hri = bucketKey (s.drop i) :=
      List.getElem_idxOf hri
    have hgj : (distinctBuckets s)[bucketRank s j]'hrj = bucketKey (s.drop j) :=
      List.getElem_idxOf hrj
    have hbk_lt : bucketKey (s.drop i) < bucketKey (s.drop j) := by
      have h := List.pairwise_iff_getElem.mp (distinctBuckets_pairwise_lt s)
        (bucketRank s i) (bucketRank s j) hri hrj hlt
      rwa [hgi, hgj] at h
    have hni : s.drop i ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    exact lt_of_bucketKey_lt hni hbk_lt
  · intro r stored hstored
    exact Cslib.Algorithms.CountingSort.scatter_span_image (bucketRank s) s.length r stored id
      hstored

/-- Section 4.1 residue-reuse observation (`paper.md:90`): the residue string of suffix `i`
after dividing by its leading factor is itself the suffix starting at `i + leadingFactorLen`. -/
theorem residueString_eq_drop_add (s : List α) {i : ℕ} (hi : i < s.length) :
    residueString (s.drop i) = s.drop (i + leadingFactorLen (s.drop i)) := by
  have hne : s.drop i ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  cases hf : factorize (s.drop i) with
  | nil => exact absurd ((factorize_eq_nil_iff _).mp hf) hne
  | cons f fs =>
    have hlen : leadingFactorLen (s.drop i) = f.decode.length :=
      leadingFactorLen_of_factorize_cons hf
    have hdec := polyDecode_factorize (s.drop i)
    rw [hf, polyDecode_cons] at hdec
    have hres : residueString (s.drop i) = polyDecode fs := by
      rw [residueString_eq_polyDecode_factorResidue, factorResidue_of_factorize_cons hf]
    rw [hres, hlen, ← List.drop_drop, ← hdec, List.drop_left]

/-- Corollary of Section 4.1 reuse observation: for two suffixes in the same bucket with equal
leading coefficients (in particular, any multi-character bucket), their relative order coincides
with the suffix order of their shifted residue positions `i + leadingFactorLen` and
`j + leadingFactorLen`. -/
theorem residue_order_from_suffix_order (s : List α) {i j : ℕ}
    (hi : i < s.length) (hj : j < s.length)
    (hb : bucketKey (s.drop i) = bucketKey (s.drop j))
    (hc : leadingCoeff (s.drop i) = leadingCoeff (s.drop j)) :
    s.drop i < s.drop j ↔
      s.drop (i + leadingFactorLen (s.drop i)) < s.drop (j + leadingFactorLen (s.drop j)) := by
  have hni : s.drop i ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hnj : s.drop j ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hiff := bucketEntryLt_iff_lt hni hnj hb
  rw [bucketEntryLt_iff, hc] at hiff
  simp only [↓reduceIte] at hiff
  rw [← hiff, residueString_eq_drop_add s hi, residueString_eq_drop_add s hj]

/-- Concrete counterexample showing that sorting inside buckets via the literal Section 2
ascending-coefficient rule (`naiveBucketSuffixSort`) fails `IsSuffixArray` on
`w = [0, 0, 0, 1]` (`"aaab"`): index `1` (`"aab"`) is placed before index `0` (`"aaab"`). -/
theorem not_isSuffixArray_naiveBucketSuffixSort :
    let w : List (Fin 2) := [0, 0, 0, 1]
    ¬ Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray w (naiveBucketSuffixSort w) := by
  intro w hsa
  have h01 : w.drop 0 < w.drop 1 :=
    List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide)))
  have hfilt : (List.range w.length).filter (fun i ↦ decide (bucketKey (w.drop i) = [0])) =
      [0, 1] := by
    have hbk0 : bucketKey (w.drop 0) = [0] := by
      have hf : factorize ([0, 0, 0, 1] : List (Fin 2)) =
          ⟨[0], 3⟩ :: factorize ([1] : List (Fin 2)) := by
        rw [factorize_cons_cons_eq, takeEqRun_cons_eq, takeEqRun_cons_ne (by decide)]
      exact bucketKey_of_factorize_cons hf
    have hbk1 : bucketKey (w.drop 1) = [0] := by
      have hf : factorize ([0, 0, 1] : List (Fin 2)) =
          ⟨[0], 2⟩ :: factorize ([1] : List (Fin 2)) := by
        rw [factorize_cons_cons_eq, takeEqRun_cons_ne (by decide)]
      exact bucketKey_of_factorize_cons hf
    have hbk2 : bucketKey (w.drop 2) = [0, 1] := by
      have hf : factorize ([0, 1] : List (Fin 2)) =
          ⟨[0, 1], 1⟩ :: factorize ([] : List (Fin 2)) := by
        rw [factorize_cons_cons_lt (by decide), takeIncRun_nil]
      exact bucketKey_of_factorize_cons hf
    have hbk3 : bucketKey (w.drop 3) = [1] :=
      bucketKey_of_factorize_cons (factorize_singleton (1 : Fin 2))
    have hr4 : List.range w.length = [0, 1, 2, 3] := rfl
    rw [hr4]
    simp only [List.filter_cons, List.filter_nil, hbk0, hbk1, hbk2, hbk3]
    decide
  have hnb : naiveBucketIndices w [0] = [1, 0] := by
    rw [naiveBucketIndices_eq_insertionSort, hfilt]
    have hlc0 : leadingCoeff (w.drop 0) = 3 := by
      have hf : factorize ([0, 0, 0, 1] : List (Fin 2)) =
          ⟨[0], 3⟩ :: factorize ([1] : List (Fin 2)) := by
        rw [factorize_cons_cons_eq, takeEqRun_cons_eq, takeEqRun_cons_ne (by decide)]
      exact leadingCoeff_of_factorize_cons hf
    have hlc1 : leadingCoeff (w.drop 1) = 2 := by
      have hf : factorize ([0, 0, 1] : List (Fin 2)) =
          ⟨[0], 2⟩ :: factorize ([1] : List (Fin 2)) := by
        rw [factorize_cons_cons_eq, takeEqRun_cons_ne (by decide)]
      exact leadingCoeff_of_factorize_cons hf
    have hnot :
        ¬ (naiveBucketEntryLt (leadingCoeff (w.drop 0), residueString (w.drop 0))
            (leadingCoeff (w.drop 1), residueString (w.drop 1)) ∨
          (leadingCoeff (w.drop 0), residueString (w.drop 0)) =
            (leadingCoeff (w.drop 1), residueString (w.drop 1))) := by
      rw [hlc0, hlc1]
      simp [naiveBucketEntryLt_iff]
    simp only [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_nil,
               List.orderedInsert_cons, hnot, ↓reduceIte]
  have hmem0 : [0] ∈ distinctBuckets w := by
    rw [mem_distinctBuckets]
    refine ⟨0, by decide, ?_⟩
    have hf : factorize ([0, 0, 0, 1] : List (Fin 2)) =
        ⟨[0], 3⟩ :: factorize ([1] : List (Fin 2)) := by
      rw [factorize_cons_cons_eq, takeEqRun_cons_eq, takeEqRun_cons_ne (by decide)]
    exact bucketKey_of_factorize_cons hf
  have hpw := hsa.sorted
  rw [naiveBucketSuffixSort_eq_flatten, List.pairwise_flatten] at hpw
  have hpw0 : (naiveBucketIndices w [0]).Pairwise (fun i j ↦ w.drop i < w.drop j) :=
    hpw.1 _ (List.mem_map_of_mem hmem0)
  rw [hnb] at hpw0
  have h10 : w.drop 1 < w.drop 0 := List.rel_of_pairwise_cons hpw0 (List.mem_cons_self ..)
  exact lt_asymm h01 h10

end BucketOrderTheorems

section StackQueueTheorems

variable {α : Type*} [LinearOrder α]

/-- Discrepancy witness 1 for literal Section 5 (`paper.md:256-271`): on `"aab"` (`[0, 0, 1]`),
the literal two-stack algorithm fuses the repeated character `0` (coeff 2) and the following
increasing character `1` into a single mixed factor `[⟨0, 2⟩, ⟨1, 1⟩]`, which cannot be packed
into a Section 6.1 32-bit word with a single 6-bit coefficient and disagrees with Table 1.1. -/
theorem paperStackQueueFactorize_mixed_counterexample_aab :
    paperStackQueueFactorize ([0, 0, 1] : List (Fin 2)) = [[⟨0, 2⟩, ⟨1, 1⟩]] := by
  rw [paperStackQueueFactorize_eq_aux, paperStackQueueAux_cons_nil,
      paperStackQueueAux_cons_cons]
  simp only [↓reduceIte]
  rw [paperStackQueueAux_cons_cons]
  have hlt : (0 : Fin 2) < 1 := by decide
  have hne : (0 : Fin 2) ≠ 1 := ne_of_lt hlt
  simp only [hne, ↓reduceIte, hlt]
  rw [paperStackQueueAux_nil_cons, drainToSecondary_eq_reverse_append]
  rfl

/-- Discrepancy witness 2 for literal Section 5 (`paper.md:256-271`): on `"abb"` (`[0, 1, 1]`),
the literal two-stack algorithm fuses `0` and `1` (coeff 2) into a single mixed factor
`[⟨0, 1⟩, ⟨1, 2⟩]`, disagreeing with Table 3.1's split `(1.x^2.x^3).2x^3`. -/
theorem paperStackQueueFactorize_mixed_counterexample_abb :
    paperStackQueueFactorize ([0, 1, 1] : List (Fin 2)) = [[⟨0, 1⟩, ⟨1, 2⟩]] := by
  rw [paperStackQueueFactorize_eq_aux, paperStackQueueAux_cons_nil,
      paperStackQueueAux_cons_cons]
  have hlt : (0 : Fin 2) < 1 := by decide
  have hne : (0 : Fin 2) ≠ 1 := ne_of_lt hlt
  simp only [hne, ↓reduceIte, hlt]
  rw [paperStackQueueAux_cons_cons]
  simp only [↓reduceIte]
  rw [paperStackQueueAux_nil_cons, drainToSecondary_eq_reverse_append]
  rfl

/-- Helper: consuming an equal run while holding a repeated-character stack `[⟨c, m⟩]` (`2 ≤ m`). -/
private theorem stackQueueAux_repeat_step (c : α) :
    ∀ (s : List α) (m : ℕ) (_ : 2 ≤ m) (q : List (PolyFactor α)),
      stackQueueAux [⟨c, m⟩] q s =
        match (takeEqRun c s).2 with
        | [] => q ++ [⟨[c], m + (takeEqRun c s).1⟩]
        | x :: xs => stackQueueAux [⟨x, 1⟩] (q ++ [⟨[c], m + (takeEqRun c s).1⟩]) xs := by
  intro s
  induction s with
  | nil =>
    intro m _ q
    rw [stackQueueAux_nil, flushStackToFactor_singleton, takeEqRun_nil]
    simp
  | cons x xs ih =>
    intro m hm q
    rw [stackQueueAux_cons_singleton]
    by_cases hx : c = x
    · subst hx
      simp only [↓reduceIte]
      rw [takeEqRun_cons_eq, ih (m + 1) (by omega) q]
      have hadd : m + 1 + (takeEqRun c xs).1 = m + ((takeEqRun c xs).1 + 1) := by omega
      rw [hadd]
    · have hm1 : m ≠ 1 := by omega
      have hne : x ≠ c := Ne.symm hx
      simp only [hx, hm1, false_and, ↓reduceIte]
      rw [takeEqRun_cons_ne hne]
      simp

/-- Helper: consuming a strictly increasing run while holding a stack `t :: t' :: ts`. -/
private theorem stackQueueAux_inc_step :
    ∀ (s : List α) (t t' : RleTerm α) (ts : List (RleTerm α)) (q : List (PolyFactor α)),
      stackQueueAux (t :: t' :: ts) q s =
        match (takeIncRun t.degree s).2 with
        | [] =>
          q ++ [⟨(t :: t' :: ts).reverse.map RleTerm.degree ++ (takeIncRun t.degree s).1, 1⟩]
        | x :: xs =>
          stackQueueAux [⟨x, 1⟩]
            (q ++ [⟨(t :: t' :: ts).reverse.map RleTerm.degree ++ (takeIncRun t.degree s).1, 1⟩])
            xs := by
  intro s
  induction s with
  | nil =>
    intro t t' ts q
    rw [stackQueueAux_nil, flushStackToFactor_cons_cons, takeIncRun_nil]
    simp
  | cons x xs ih =>
    intro t t' ts q
    rw [stackQueueAux_cons_cons_cons]
    by_cases hlt : t.degree < x
    · simp only [hlt, ↓reduceIte]
      rw [takeIncRun_cons_lt hlt, ih ⟨x, 1⟩ t (t' :: ts) q]
      have hrev :
          (⟨x, 1⟩ :: t :: t' :: ts).reverse.map RleTerm.degree ++ (takeIncRun x xs).1 =
          (t :: t' :: ts).reverse.map RleTerm.degree ++ (x :: (takeIncRun x xs).1) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev]
    · simp only [hlt, ↓reduceIte]
      rw [takeIncRun_cons_not_lt hlt, drainToSecondary_eq_reverse_append]
      simp

/-- Helper: running `stackQueueAux` from singleton stack `[⟨c, 1⟩]` appends `factorize (c :: cs)`
onto `q`. -/
private theorem stackQueueAux_singleton_eq_factorize :
    ∀ (n : ℕ) (c : α) (cs : List α) (q : List (PolyFactor α)),
      (c :: cs).length ≤ n →
      stackQueueAux [⟨c, 1⟩] q cs = q ++ factorize (c :: cs) := by
  intro n
  induction n with
  | zero => intro c cs _ h; simp at h
  | succ n ih =>
    intro c cs q hlen
    match cs with
    | [] =>
      rw [stackQueueAux_nil, flushStackToFactor_singleton, factorize_singleton]
    | d :: rest =>
      rw [stackQueueAux_cons_singleton]
      by_cases heq : c = d
      · subst heq
        simp only [↓reduceIte]
        rw [stackQueueAux_repeat_step c rest 2 le_rfl q, factorize_cons_cons_eq]
        have hlen_r : (takeEqRun c rest).2.length ≤ rest.length :=
          takeEqRun_snd_length_le c rest
        have hadd : 2 + (takeEqRun c rest).1 = (takeEqRun c rest).1 + 2 := Nat.add_comm _ _
        rw [hadd]
        cases hr : (takeEqRun c rest).2 with
        | nil => simp
        | cons x xs =>
          have hxlen : (x :: xs).length ≤ n := by
            rw [← hr]
            simp only [List.length_cons] at hlen
            omega
          dsimp only
          rw [ih x xs _ hxlen, List.append_assoc, List.singleton_append]
      · by_cases hlt : c < d
        · simp only [heq, hlt, true_and, ↓reduceIte]
          rw [stackQueueAux_inc_step rest ⟨d, 1⟩ ⟨c, 1⟩ [] q, factorize_cons_cons_lt hlt]
          have hlen_r : (takeIncRun d rest).2.length ≤ rest.length :=
            takeIncRun_snd_length_le d rest
          have hrev :
              ([⟨d, 1⟩, ⟨c, 1⟩] : List (RleTerm α)).reverse.map RleTerm.degree ++
                (takeIncRun d rest).1 =
              c :: d :: (takeIncRun d rest).1 := rfl
          rw [hrev]
          cases hr : (takeIncRun d rest).2 with
          | nil => simp
          | cons x xs =>
            have hxlen : (x :: xs).length ≤ n := by
              rw [← hr]
              simp only [List.length_cons] at hlen
              omega
            dsimp only
            rw [ih x xs _ hxlen, List.append_assoc, List.singleton_append]
        · have hgt : d < c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          simp only [heq, hlt, and_false, ↓reduceIte]
          rw [factorize_cons_cons_gt hgt]
          have hdlen : (d :: rest).length ≤ n := by
            simp only [List.length_cons] at hlen ⊢
            omega
          rw [ih d rest _ hdlen, List.append_assoc, List.singleton_append]

/-- **Equivalence Theorem (Repaired Section 5)**: the repaired two-stack + queue algorithm
`stackQueueFactorize` computes the exact greedy polynomial factorization `factorize s` for
every string `s` over any linearly ordered alphabet. -/
theorem stackQueueFactorize_eq_factorize (s : List α) :
    stackQueueFactorize s = factorize s := by
  rw [stackQueueFactorize_eq_aux]
  cases s with
  | nil =>
    rw [stackQueueAux_nil, flushStackToFactor_nil, factorize_nil]
  | cons c cs =>
    rw [stackQueueAux_cons_nil,
        stackQueueAux_singleton_eq_factorize (c :: cs).length c cs [] le_rfl,
        List.nil_append]

end StackQueueTheorems

end Papers.arxiv_2210_01475
