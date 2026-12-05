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

public import Papers.arxiv_2204_05287.AdmissiblePairs

/-!
# Iterative Prefix-Suffix Branching, Tree Verifier, and Suffix Reduction (`arxiv-2204.05287`)

Iterative prefix-suffix branching algorithm, kernel-verified admissible certificate trees, the
first and second algorithmic applications covering odd differences outside the problematic
families, and the suffix-extension reduction lemma for Bartosz Sobolewski, *On monochromatic
arithmetic progressions in binary words associated with pattern sequences* (`arXiv:2204.05287v2`,
Sections 3.3–3.4).

## Main declarations
- `Papers.arxiv_2204_05287.HasMainIdeaPair`,
  `Papers.arxiv_2204_05287.branchingK`,
  `Papers.arxiv_2204_05287.branchingS`,
  `Papers.arxiv_2204_05287.branchingE`,
  `Papers.arxiv_2204_05287.branchingUnionS`,
  `Papers.arxiv_2204_05287.branchingUnionE`,
  `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_lt_of_mem_branchingUnionS`,
  `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_lt_of_branchingK_empty`.
- `Papers.arxiv_2204_05287.AdmissibleTree`,
  `Papers.arxiv_2204_05287.checkTree`,
  `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_lt_of_checkTree`,
  `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_lt_of_odd_application_one`.
- `Papers.arxiv_2204_05287.isAdmissiblePair_suffix_add_two_mul`,
  `Papers.arxiv_2204_05287.remainingCasesR`,
  `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_lt_of_application_two`.
- `Papers.arxiv_2204_05287.rudinShapiro_problematic1_counterexample`,
  `Papers.arxiv_2204_05287.rudinShapiro_two_pow_sub_two_add_one_mul_of_mem_D100_001`,
  `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_lt_of_mem_D100_001`.
- `Papers.arxiv_2204_05287.rudinShapiro_problematic3_witness`,
  `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_lt_of_mem_problematic3`.
- `Papers.arxiv_2204_05287.isAdmissiblePair_cases_III_to_VI`.

## Source correspondence
Corresponds to `Monochromatic_arithmetic_progressions.tex`:
- : `branchingK`, `branchingS`, `branchingE`,
  `branchingUnionS`, `branchingUnionE`, `two_mul_monoProgLenFrom_lt_of_mem_branchingUnionS`,
  `two_mul_monoProgLenFrom_lt_of_branchingK_empty`.
- : `AdmissibleTree`, `checkTree`,
  `two_mul_monoProgLenFrom_lt_of_checkTree`,
  `two_mul_monoProgLenFrom_lt_of_odd_application_one`.
- : `rudinShapiro_problematic1_counterexample`,
  `rudinShapiro_two_pow_sub_two_add_one_mul_of_mem_D100_001`,
  `two_mul_monoProgLenFrom_lt_of_mem_D100_001`.
- : `rudinShapiro_problematic3_witness`,
  `two_mul_monoProgLenFrom_lt_of_mem_problematic3`.
- : `isAdmissiblePair_suffix_add_two_mul`.
- , : `remainingCasesR`,
  `two_mul_monoProgLenFrom_lt_of_application_two`.
- Proposition 3.11 (Cases III–VI): `isAdmissiblePair_cases_III_to_VI`.

## Formalization Notes
In `arXiv:2204.05287v2`, Proposition 3.8 (, lines 396–408) states
$r_{(2^{\ell - 1} + 1) d} = 1$ (and asserts $d / 2 > 2^{\ell - 1} + 1$). This is false at
$d = 73 \in D(100, 001) \setminus \{2^k + 1 : k \ge 3\}$
(`rudinShapiro_problematic1_counterexample`, where $\ell = 7$, $r_{65 \cdot 73} = 0$, and
$2 (2^{\ell - 1} + 1) = 130 > 73$). The sharp repair uses $2^{\ell - 2} + 1$, giving both
$r_{(2^{\ell - 2} + 1) d} = 1$ and $2 (2^{\ell - 2} + 1) < d$
(`two_mul_monoProgLenFrom_lt_of_mem_D100_001`).
-/

public section
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Word-Extension and Witness Helpers -/

private lemma exists_prefix_snoc_of_lt {p w : List Bool} (hp : p <+: w)
    (hlt : p.length < w.length) : ∃ b : Bool, p ++ [b] <+: w := by
  obtain ⟨u, rfl⟩ := hp
  cases u with
  | nil => simp at hlt
  | cons b u' => exact ⟨b, u', by simp⟩

private lemma exists_suffix_cons_of_lt {s w : List Bool} (hs : s <:+ w)
    (hlt : s.length < w.length) : ∃ b : Bool, b :: s <:+ w := by
  obtain ⟨u, rfl⟩ := hs
  cases hu : u.reverse with
  | nil =>
    have : u = [] := List.reverse_eq_nil_iff.mp hu
    subst this; simp at hlt
  | cons b ur =>
    have hu_eq : u = ur.reverse ++ [b] := by
      simpa [List.reverse_reverse] using congrArg List.reverse hu
    exact ⟨b, ur.reverse, by rw [hu_eq, List.append_assoc]; rfl⟩

private lemma binExpansion_eq_of_suffix_of_length_le {s : List Bool} {d : ℕ}
    (hs : s <:+ binExpansion d) (hle : (binExpansion d).length ≤ s.length) :
    binExpansion d = s := by
  obtain ⟨u, hu⟩ := hs
  have hlen := congrArg List.length hu
  simp only [List.length_append] at hlen
  have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [hu_nil] using hu.symm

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
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, wordOccurrenceCount_pair_true_cons_false, ih]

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

private lemma two_mul_monoProgLenFrom_lt_of_witness {d m : ℕ} (hm1 : 1 ≤ m) (hmd : 2 * m < d)
    (hr : TauCeti.rudinShapiro (m * d) = true) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  have hle : monoProgLenFrom TauCeti.rudinShapiro 0 d ≤ (m : ℕ∞) :=
    monoProgLenFrom_le_natCast_iff.mpr ⟨m, hm1, le_rfl, by simp [hr]⟩
  calc 2 * monoProgLenFrom TauCeti.rudinShapiro 0 d ≤ 2 * (m : ℕ∞) := mul_le_mul_right hle 2
    _ = ((2 * m : ℕ) : ℕ∞) := by norm_cast
    _ < (d : ℕ∞) := mod_cast hmd

private def rudinShapiroFast : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | _ + 1, 1 => false
  | fuel + 1, m + 2 =>
    if (m + 2) % 4 = 3 then !rudinShapiroFast fuel ((m + 2) / 2)
    else rudinShapiroFast fuel ((m + 2) / 2)

private lemma rudinShapiro_eq_fast (fuel n : ℕ) (hn : n < 2 ^ fuel) :
    TauCeti.rudinShapiro n = rudinShapiroFast fuel n := by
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
      rw [rudinShapiro_def, rudinShapiroFast, ih _ hq]

/-! ### 2. Iterative Branching Algorithm -/

/-- Existence of a pair `(i, j)` certified by `checkMainIdea` for prefix-suffix block `(p, s)`. -/
def HasMainIdeaPair (p s : List Bool) : Prop :=
  ∃ i j : ℕ, checkMainIdea p s i j = true

theorem hasMainIdeaPair_def (p s : List Bool) :
    HasMainIdeaPair p s = (∃ i j : ℕ, checkMainIdea p s i j = true) := by rfl

@[simp, grind =] theorem hasMainIdeaPair_iff {p s : List Bool} :
    HasMainIdeaPair p s ↔ ∃ i j : ℕ, checkMainIdea p s i j = true := by rfl

/-- The set $K_m$ of unresolved prefix-suffix pairs entering iteration $m \ge 1$ of the
iterative branching algorithm from input $(p_1, s_1)$. -/
def branchingK (p₁ s₁ : List Bool) : ℕ → Set (List Bool × List Bool)
  | 0 => ∅
  | 1 => {(p₁, s₁)}
  | m + 2 =>
      {q | ∃ ps ∈ branchingK p₁ s₁ (m + 1), ¬ HasMainIdeaPair ps.1 ps.2 ∧
        (q = (ps.1 ++ [false], false :: ps.2) ∨ q = (ps.1 ++ [false], true :: ps.2) ∨
         q = (ps.1 ++ [true], false :: ps.2) ∨ q = (ps.1 ++ [true], true :: ps.2))}

theorem branchingK_zero (p₁ s₁ : List Bool) : branchingK p₁ s₁ 0 = ∅ := by rfl

@[simp, grind =] theorem branchingK_one (p₁ s₁ : List Bool) :
    branchingK p₁ s₁ 1 = {(p₁, s₁)} := by rfl

theorem branchingK_succ_succ (p₁ s₁ : List Bool) (m : ℕ) :
    branchingK p₁ s₁ (m + 2) =
      {q | ∃ ps ∈ branchingK p₁ s₁ (m + 1), ¬ HasMainIdeaPair ps.1 ps.2 ∧
        (q = (ps.1 ++ [false], false :: ps.2) ∨ q = (ps.1 ++ [false], true :: ps.2) ∨
         q = (ps.1 ++ [true], false :: ps.2) ∨ q = (ps.1 ++ [true], true :: ps.2))} := by rfl

/-- The set $S_m \subseteq K_m$ of pairs resolved with an admissible pair in iteration $m$. -/
def branchingS (p₁ s₁ : List Bool) (m : ℕ) : Set (List Bool × List Bool) :=
  {ps ∈ branchingK p₁ s₁ m | HasMainIdeaPair ps.1 ps.2}

theorem branchingS_def (p₁ s₁ : List Bool) (m : ℕ) :
    branchingS p₁ s₁ m = {ps ∈ branchingK p₁ s₁ m | HasMainIdeaPair ps.1 ps.2} := by rfl

@[simp, grind =] theorem mem_branchingS_iff {p₁ s₁ : List Bool} {m : ℕ}
    {ps : List Bool × List Bool} :
    ps ∈ branchingS p₁ s₁ m ↔ ps ∈ branchingK p₁ s₁ m ∧ HasMainIdeaPair ps.1 ps.2 := by rfl

/-- The set $E_m$ of exceptional integers $d = [s]_2$ encountered at iteration $m$ with
$p \in \mathrm{Pref}(s)$ and $2 A_{\mathbf{r}}(0, d) \ge d$. -/
noncomputable def branchingE (p₁ s₁ : List Bool) (m : ℕ) : Set ℕ :=
  {d : ℕ | ∃ ps ∈ branchingK p₁ s₁ m, ps.1 <+: ps.2 ∧ d = binWordVal ps.2 ∧
    (d : ℕ∞) ≤ 2 * monoProgLenFrom TauCeti.rudinShapiro 0 d}

theorem branchingE_def (p₁ s₁ : List Bool) (m : ℕ) :
    branchingE p₁ s₁ m = {d : ℕ | ∃ ps ∈ branchingK p₁ s₁ m, ps.1 <+: ps.2 ∧ d = binWordVal ps.2 ∧
      (d : ℕ∞) ≤ 2 * monoProgLenFrom TauCeti.rudinShapiro 0 d} := by rfl

@[simp, grind =] theorem mem_branchingE_iff {p₁ s₁ : List Bool} {m d : ℕ} :
    d ∈ branchingE p₁ s₁ m ↔ ∃ ps ∈ branchingK p₁ s₁ m, ps.1 <+: ps.2 ∧ d = binWordVal ps.2 ∧
      (d : ℕ∞) ≤ 2 * monoProgLenFrom TauCeti.rudinShapiro 0 d := by rfl

/-- Cumulative resolved set $S^{(m)} = \bigcup_{j = 1}^{m} S_j$. -/
def branchingUnionS (p₁ s₁ : List Bool) (m : ℕ) : Set (List Bool × List Bool) :=
  ⋃ j ∈ Finset.Icc 1 m, branchingS p₁ s₁ j

theorem branchingUnionS_def (p₁ s₁ : List Bool) (m : ℕ) :
    branchingUnionS p₁ s₁ m = ⋃ j ∈ Finset.Icc 1 m, branchingS p₁ s₁ j := by rfl

@[simp, grind =] theorem mem_branchingUnionS_iff {p₁ s₁ : List Bool} {m : ℕ}
    {ps : List Bool × List Bool} :
    ps ∈ branchingUnionS p₁ s₁ m ↔ ∃ j, 1 ≤ j ∧ j ≤ m ∧ ps ∈ branchingS p₁ s₁ j := by
  simp only [branchingUnionS, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
  exact ⟨fun ⟨j, ⟨h1, h2⟩, h3⟩ ↦ ⟨j, h1, h2, h3⟩, fun ⟨j, h1, h2, h3⟩ ↦ ⟨j, ⟨h1, h2⟩, h3⟩⟩

/-- Cumulative exception set $E^{(m)} = \bigcup_{j = 1}^{m} E_j$. -/
noncomputable def branchingUnionE (p₁ s₁ : List Bool) (m : ℕ) : Set ℕ :=
  ⋃ j ∈ Finset.Icc 1 m, branchingE p₁ s₁ j

theorem branchingUnionE_def (p₁ s₁ : List Bool) (m : ℕ) :
    branchingUnionE p₁ s₁ m = ⋃ j ∈ Finset.Icc 1 m, branchingE p₁ s₁ j := by rfl

@[simp, grind =] theorem mem_branchingUnionE_iff {p₁ s₁ : List Bool} {m d : ℕ} :
    d ∈ branchingUnionE p₁ s₁ m ↔ ∃ j, 1 ≤ j ∧ j ≤ m ∧ d ∈ branchingE p₁ s₁ j := by
  simp only [branchingUnionE, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
  exact ⟨fun ⟨j, ⟨h1, h2⟩, h3⟩ ↦ ⟨j, h1, h2, h3⟩, fun ⟨j, h1, h2, h3⟩ ↦ ⟨j, ⟨h1, h2⟩, h3⟩⟩

private lemma branchingK_length_le {p₁ s₁ : List Bool} (hps : p₁.length ≤ s₁.length) :
    ∀ {m : ℕ} {ps : List Bool × List Bool}, ps ∈ branchingK p₁ s₁ m → ps.1.length ≤ ps.2.length
  | 0, _, h => by simp [branchingK_zero] at h
  | 1, ps, h => by
    simp only [branchingK_one, Set.mem_singleton_iff] at h
    subst h; exact hps
  | m + 2, q, h => by
    rw [branchingK_succ_succ] at h
    obtain ⟨ps, hpsK, _, hq⟩ := h
    have ih := branchingK_length_le hps hpsK
    rcases hq with rfl | rfl | rfl | rfl <;> simp <;> omega

private lemma branchingK_cover_or_resolved {p₁ s₁ : List Bool} (hps : p₁.length ≤ s₁.length) :
    ∀ {m : ℕ} (_ : 1 ≤ m) {d : ℕ} (_ : d ∈ binPrefixSuffixSet p₁ s₁),
      d ∈ branchingUnionE p₁ s₁ m ∨
        2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) ∨
        (∃ ps ∈ branchingUnionS p₁ s₁ m, d ∈ binPrefixSuffixSet ps.1 ps.2) ∨
        (∃ ps ∈ branchingK p₁ s₁ (m + 1), d ∈ binPrefixSuffixSet ps.1 ps.2) := by
  intro m hm d hd
  induction m, hm using Nat.le_induction with
  | base =>
    by_cases hadm : HasMainIdeaPair p₁ s₁
    · right; right; left
      exact ⟨(p₁, s₁), mem_branchingUnionS_iff.mpr
        ⟨1, le_rfl, le_rfl, mem_branchingS_iff.mpr ⟨by simp, hadm⟩⟩, hd⟩
    · obtain ⟨hd1, hd2⟩ := mem_binPrefixSuffixSet_iff.mp hd
      rcases le_or_gt (binExpansion d).length s₁.length with hle | hgt
      · have hbin : binExpansion d = s₁ := binExpansion_eq_of_suffix_of_length_le hd2 hle
        have hpref : p₁ <+: s₁ := hbin ▸ hd1
        have hd_val : d = binWordVal s₁ := by rw [← hbin, binWordVal_binExpansion]
        rcases lt_or_ge (2 * monoProgLenFrom TauCeti.rudinShapiro 0 d) (d : ℕ∞) with hlt | hge
        · exact Or.inr (Or.inl hlt)
        · left
          exact mem_branchingUnionE_iff.mpr
            ⟨1, le_rfl, le_rfl, mem_branchingE_iff.mpr ⟨(p₁, s₁), by simp, hpref, hd_val, hge⟩⟩
      · obtain ⟨bp, hbp⟩ := exists_prefix_snoc_of_lt hd1 (lt_of_le_of_lt hps hgt)
        obtain ⟨bs, hbs⟩ := exists_suffix_cons_of_lt hd2 hgt
        right; right; right
        refine ⟨(p₁ ++ [bp], bs :: s₁), ?_, mem_binPrefixSuffixSet_iff.mpr ⟨hbp, hbs⟩⟩
        rw [branchingK_succ_succ]
        refine ⟨(p₁, s₁), by simp, hadm, ?_⟩
        cases bp <;> cases bs <;> simp
  | succ m hm ih =>
    rcases ih with hE | hlt | ⟨ps, hpsS, hdps⟩ | ⟨ps, hpsK, hdps⟩
    · left
      obtain ⟨j, hj1, hjm, hjE⟩ := mem_branchingUnionE_iff.mp hE
      exact mem_branchingUnionE_iff.mpr ⟨j, hj1, Nat.le_succ_of_le hjm, hjE⟩
    · exact Or.inr (Or.inl hlt)
    · right; right; left
      obtain ⟨j, hj1, hjm, hjS⟩ := mem_branchingUnionS_iff.mp hpsS
      exact ⟨ps, mem_branchingUnionS_iff.mpr ⟨j, hj1, Nat.le_succ_of_le hjm, hjS⟩, hdps⟩
    · by_cases hadm : HasMainIdeaPair ps.1 ps.2
      · right; right; left
        refine ⟨ps, mem_branchingUnionS_iff.mpr
          ⟨m + 1, by omega, le_rfl, mem_branchingS_iff.mpr ⟨hpsK, hadm⟩⟩, hdps⟩
      · have hlen_le : ps.1.length ≤ ps.2.length := branchingK_length_le hps hpsK
        obtain ⟨hdps1, hdps2⟩ := mem_binPrefixSuffixSet_iff.mp hdps
        rcases le_or_gt (binExpansion d).length ps.2.length with hle | hgt
        · have hbin : binExpansion d = ps.2 := binExpansion_eq_of_suffix_of_length_le hdps2 hle
          have hpref : ps.1 <+: ps.2 := hbin ▸ hdps1
          have hd_val : d = binWordVal ps.2 := by rw [← hbin, binWordVal_binExpansion]
          rcases lt_or_ge (2 * monoProgLenFrom TauCeti.rudinShapiro 0 d) (d : ℕ∞) with hlt | hge
          · exact Or.inr (Or.inl hlt)
          · left
            exact mem_branchingUnionE_iff.mpr
              ⟨m + 1, by omega, le_rfl, mem_branchingE_iff.mpr ⟨ps, hpsK, hpref, hd_val, hge⟩⟩
        · obtain ⟨bp, hbp⟩ := exists_prefix_snoc_of_lt hdps1 (lt_of_le_of_lt hlen_le hgt)
          obtain ⟨bs, hbs⟩ := exists_suffix_cons_of_lt hdps2 hgt
          right; right; right
          refine ⟨(ps.1 ++ [bp], bs :: ps.2), ?_, mem_binPrefixSuffixSet_iff.mpr ⟨hbp, hbs⟩⟩
          rw [branchingK_succ_succ]
          refine ⟨ps, hpsK, hadm, ?_⟩
          cases bp <;> cases bs <;> simp

/-- **Proposition 3.6 (, part 1)**: every difference `d`
covered by the cumulative resolved set $S^{(m)}$ (outside $E^{(m)}$) satisfies
$2 A_{\mathbf{r}}(0, d) < d$. -/
theorem two_mul_monoProgLenFrom_lt_of_mem_branchingUnionS {p₁ s₁ : List Bool} {m d : ℕ}
    (hd : d ∈ (⋃ ps ∈ branchingUnionS p₁ s₁ m, binPrefixSuffixSet ps.1 ps.2) \
      branchingUnionE p₁ s₁ m) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  obtain ⟨hmem, _⟩ := hd
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨ps, hpsS, hdps⟩ := hmem
  obtain ⟨_, _, _, _, i, j, hij⟩ := mem_branchingUnionS_iff.mp hpsS
  exact two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible
    ⟨i, j, isAdmissiblePair_of_checkMainIdea_eq_true hij⟩ hdps

/-- **Proposition 3.6 (, part 2)**: if the iterative
branching algorithm terminates after $m \ge 1$ iterations ($K_{m + 1} = \varnothing$), then
every $d \in D(p_1, s_1) \setminus E^{(m)}$ satisfies $2 A_{\mathbf{r}}(0, d) < d$. -/
theorem two_mul_monoProgLenFrom_lt_of_branchingK_empty {p₁ s₁ : List Bool} {m : ℕ}
    (hps : p₁.length ≤ s₁.length) (hm : 1 ≤ m) (hempty : branchingK p₁ s₁ (m + 1) = ∅)
    {d : ℕ} (hd : d ∈ binPrefixSuffixSet p₁ s₁ \ branchingUnionE p₁ s₁ m) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  rcases branchingK_cover_or_resolved hps hm hd.1 with hE | hlt | ⟨ps, hpsS, hdps⟩ | ⟨ps, hpsK, _⟩
  · exact absurd hE hd.2
  · exact hlt
  · exact two_mul_monoProgLenFrom_lt_of_mem_branchingUnionS
      ⟨Set.mem_biUnion hpsS hdps, hd.2⟩
  · rw [hempty] at hpsK; exact False.elim hpsK

/-! ### 3. Fast Kernel-Verifiable Certificate Trees (`AdmissibleTree`) -/

/-- Finite prefix-suffix branching certificate tree for the admissible-pair algorithm. -/
inductive AdmissibleTree where
  | leaf (i j : ℕ)
  | skip
  | splitPrefix (t0 t1 : AdmissibleTree)
  | splitBoth (t00 t01 t10 t11 : AdmissibleTree)
  deriving Repr, DecidableEq

/-- Computable verifier checking that every leaf of an `AdmissibleTree` passes `checkMainIdea`,
every `skip` satisfies `skipFn p s`, and every split records `[s]_2` in `exc` whenever
`p <+: s` (or `p` can equal `(d)_2` at a `splitPrefix` node). -/
def checkTree (skipFn : List Bool → List Bool → Bool) (exc : List ℕ) :
    List Bool → List Bool → AdmissibleTree → Bool
  | p, s, .leaf i j => checkMainIdea p s i j
  | p, s, .skip => skipFn p s
  | p, s, .splitPrefix t0 t1 =>
      decide (p.length ≤ s.length) &&
      (if p.length == s.length && p == s then
        (s.foldl (fun acc b ↦ 2 * acc + b.toNat) 0) ∈ exc
      else true) &&
      checkTree skipFn exc (p ++ [false]) s t0 &&
      checkTree skipFn exc (p ++ [true]) s t1
  | p, s, .splitBoth t00 t01 t10 t11 =>
      decide (p.length ≤ s.length) &&
      (if List.isPrefixOf p s then
        (s.foldl (fun acc b ↦ 2 * acc + b.toNat) 0) ∈ exc
      else true) &&
      checkTree skipFn exc (p ++ [false]) (false :: s) t00 &&
      checkTree skipFn exc (p ++ [false]) (true :: s) t01 &&
      checkTree skipFn exc (p ++ [true]) (false :: s) t10 &&
      checkTree skipFn exc (p ++ [true]) (true :: s) t11

theorem checkTree_leaf (skipFn exc p s i j) :
    checkTree skipFn exc p s (.leaf i j) = checkMainIdea p s i j := by rfl

theorem checkTree_skip (skipFn exc p s) :
    checkTree skipFn exc p s .skip = skipFn p s := by rfl

/-- Soundness of `checkTree`: if `checkTree skipFn exc p s t = true` and `d ∈ D(p, s)` avoids
the exception list `exc` and all skipped branches `skipFn p' s' = true`, then
$2 A_{\mathbf{r}}(0, d) < d$. -/
theorem two_mul_monoProgLenFrom_lt_of_checkTree
    {skipFn : List Bool → List Bool → Bool} {exc : List ℕ}
    {p s : List Bool} {t : AdmissibleTree}
    (hcheck : checkTree skipFn exc p s t = true)
    {d : ℕ} (hd : d ∈ binPrefixSuffixSet p s) (hexc : d ∉ exc)
    (hskip : ∀ p' s', skipFn p' s' = true → d ∉ binPrefixSuffixSet p' s') :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  induction t generalizing p s with
  | leaf i j =>
    exact two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible
      ⟨i, j, isAdmissiblePair_of_checkMainIdea_eq_true hcheck⟩ hd
  | skip =>
    exact absurd hd (hskip p s hcheck)
  | splitPrefix t0 t1 ih0 ih1 =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨hps, hguard⟩, ht0⟩, ht1⟩ := hcheck
    obtain ⟨hd1, hd2⟩ := mem_binPrefixSuffixSet_iff.mp hd
    rcases le_or_gt (binExpansion d).length p.length with hle | hgt
    · have hlen_s : s.length ≤ (binExpansion d).length := hd2.length_le
      have hbin_s : binExpansion d = s :=
        binExpansion_eq_of_suffix_of_length_le hd2 (by omega)
      have hp_eq : p = s := by
        obtain ⟨u, hu⟩ := hd1
        rw [hbin_s] at hu
        have hlu := congrArg List.length hu
        simp only [List.length_append] at hlu
        have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        simpa [hu_nil] using hu
      have hmem : binWordVal s ∈ exc := by
        rw [binWordVal_def]
        simpa [hp_eq] using hguard
      have hd_val : d = binWordVal s := by rw [← hbin_s, binWordVal_binExpansion]
      exact absurd (hd_val ▸ hmem) hexc
    · obtain ⟨bp, hbp⟩ := exists_prefix_snoc_of_lt hd1 hgt
      cases bp
      · exact ih0 ht0 (mem_binPrefixSuffixSet_iff.mpr ⟨hbp, hd2⟩)
      · exact ih1 ht1 (mem_binPrefixSuffixSet_iff.mpr ⟨hbp, hd2⟩)
  | splitBoth t00 t01 t10 t11 ih00 ih01 ih10 ih11 =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨hps, hguard⟩, ht00⟩, ht01⟩, ht10⟩, ht11⟩ := hcheck
    obtain ⟨hd1, hd2⟩ := mem_binPrefixSuffixSet_iff.mp hd
    rcases le_or_gt (binExpansion d).length s.length with hle | hgt
    · have hbin_s : binExpansion d = s := binExpansion_eq_of_suffix_of_length_le hd2 hle
      have hpref : p <+: s := hbin_s ▸ hd1
      have hpref_bool : List.isPrefixOf p s = true := List.isPrefixOf_iff_prefix.mpr hpref
      have hmem : binWordVal s ∈ exc := by
        rw [binWordVal_def]
        simpa [hpref_bool] using hguard
      have hd_val : d = binWordVal s := by rw [← hbin_s, binWordVal_binExpansion]
      exact absurd (hd_val ▸ hmem) hexc
    · obtain ⟨bp, hbp⟩ := exists_prefix_snoc_of_lt hd1 (lt_of_le_of_lt hps hgt)
      obtain ⟨bs, hbs⟩ := exists_suffix_cons_of_lt hd2 hgt
      cases bp <;> cases bs
      · exact ih00 ht00 (mem_binPrefixSuffixSet_iff.mpr ⟨hbp, hbs⟩)
      · exact ih01 ht01 (mem_binPrefixSuffixSet_iff.mpr ⟨hbp, hbs⟩)
      · exact ih10 ht10 (mem_binPrefixSuffixSet_iff.mpr ⟨hbp, hbs⟩)
      · exact ih11 ht11 (mem_binPrefixSuffixSet_iff.mpr ⟨hbp, hbs⟩)

/-! ### 4. Proposition 3.7 -/

private def decodeTreeAux : ℕ → List ℕ → Option (AdmissibleTree × List ℕ)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, 0 :: rest => some (.skip, rest)
  | fuel + 1, 1 :: rest =>
    match decodeTreeAux fuel rest with
    | none => none
    | some (t00, r1) =>
      match decodeTreeAux fuel r1 with
      | none => none
      | some (t01, r2) =>
        match decodeTreeAux fuel r2 with
        | none => none
        | some (t10, r3) =>
          match decodeTreeAux fuel r3 with
          | none => none
          | some (t11, r4) => some (.splitBoth t00 t01 t10 t11, r4)
  | _ + 1, (n + 2) :: rest => some (.leaf (n / 32) (n % 32), rest)

private def app1Skip (p s : List Bool) : Bool :=
  (List.isPrefixOf [true, false, false] p && List.isSuffixOf [false, false, true] s) ||
  (List.isPrefixOf [true, false, false, false, false, false] p &&
    List.isSuffixOf [true, true, true, true, false, true] s) ||
  List.isSuffixOf [true, true, true, true, true] s

private def app1RawExceptions : List ℕ :=
  [1, 3, 5, 7, 13, 15, 25, 39, 41, 53, 61, 115]

private def app1TreeCodes : List ℕ := [
  1, 1, 0, 1, 1, 131, 99, 1, 163, 133, 169, 133, 99, 1, 133, 1, 169, 0, 1, 167, 99, 167, 99,
  169, 1, 99, 131, 99, 131, 133, 1, 99, 131, 99, 1, 1, 163, 195, 163, 213, 167, 167, 1, 133,
  171, 133, 171, 1, 1, 133, 99, 133, 99, 1, 169, 1, 1, 199, 99, 171, 99, 207, 171, 171, 171,
  169, 1, 131, 99, 131, 99, 1, 169, 171, 171, 169, 1, 99, 1, 1, 131, 163, 131, 1, 135, 135, 135,
  135, 1, 133, 1, 167, 169, 167, 135, 133, 165, 1, 135, 131, 135, 131, 1, 1, 131, 165, 131, 165,
  133, 171, 133, 1, 1, 135, 1, 1, 203, 195, 203, 195, 1, 197, 205, 197, 173, 1, 195, 203, 195,
  203, 1, 205, 173, 205, 173, 135, 163, 131, 131, 1, 1, 135, 163, 135, 163, 1, 165, 211, 165, 1,
  135, 167, 135, 167, 1, 135, 213, 135, 217, 1, 211, 165, 215, 165, 99, 1, 67, 67, 67, 67, 1, 1,
  99, 1, 1, 163, 131, 1, 1, 251, 167, 227, 167, 195, 195, 1, 203, 205, 203, 205, 131, 133, 133,
  1, 167, 1, 201, 169, 203, 169, 1, 195, 131, 1, 169, 237, 169, 227, 131, 167, 67, 99, 1, 1, 99,
  133, 99, 67, 1, 1, 131, 99, 67, 99, 0, 1, 67, 99, 67, 99, 0, 1, 133, 67, 1, 131, 163, 131, 1,
  1, 1, 247, 165, 247, 165, 195, 227, 195, 169, 199, 169, 67, 1, 1, 67, 131, 67, 131, 0, 1, 67,
  133, 67, 133, 0, 1, 1, 99, 131, 99, 1, 169, 1, 133, 171, 133, 171, 1, 167, 135, 167, 135, 169,
  67, 1, 1, 133, 1, 1, 167, 171, 167, 171, 205, 173, 173, 133, 163, 99, 131, 99, 67, 1, 1, 67,
  133, 67, 1, 165, 169, 169, 165, 1, 1, 99, 67, 99, 67, 0, 1, 99, 67, 99, 67, 0, 1, 67, 99, 67,
  99, 1, 1, 131, 67, 131, 67, 0, 1, 133, 67, 133, 67, 0, 1, 1, 67, 1, 1, 131, 135, 131, 135, 1,
  171, 133, 1, 165, 131, 165, 131, 101, 1, 135, 131, 135, 131, 1, 133, 101, 133, 101, 67, 99, 1,
  1, 67, 99, 67, 99, 1, 1, 99, 67, 99, 67, 135, 135, 101, 1, 67, 1, 135, 1, 165, 101, 165, 101,
  135, 1, 167, 101, 167, 101, 67, 1, 1, 163, 131, 163, 131, 135, 1, 1, 101, 133, 101, 133, 131,
  1, 101, 133, 101, 133, 131, 135, 1, 101, 1, 171, 1, 173, 213, 173, 175, 1, 67, 133, 67, 133,
  171, 101, 135, 1, 1, 101, 99, 101, 99, 67, 1, 99, 101, 99, 101, 67, 1, 1, 99, 67, 99, 67, 1,
  135, 101, 1, 67, 131, 67, 131, 101, 1, 1, 101, 1, 201, 169, 1, 195, 135, 195, 135, 169, 101,
  175, 67, 1, 101, 131, 101, 131, 67, 1, 101, 1, 137, 1, 175, 173, 175, 173, 137, 1, 173, 175,
  173, 175, 101, 1, 1, 99, 67, 99, 67, 137, 1, 99, 67, 99, 67, 137, 1, 1, 67, 1, 1, 165, 99,
  101, 99, 133, 101, 101, 67, 1, 133, 1, 135, 1, 171, 169, 171, 169, 135, 1, 169, 171, 169, 171,
  1, 99, 131, 99, 131, 133, 1, 1, 67, 99, 67, 99, 1, 1, 171, 67, 173, 67, 0, 1, 131, 67, 131,
  67, 0, 1, 67, 101, 67, 101, 1, 1, 99, 67, 99, 67, 0, 1, 99, 67, 99, 67, 0, 1, 1, 99, 1, 1,
  131, 135, 131, 135, 1, 101, 165, 101, 165, 137, 1, 101, 1, 169, 135, 169, 135, 101, 1, 169,
  135, 169, 135, 99, 1, 1, 135, 131, 135, 131, 137, 1, 135, 131, 135, 131, 137, 67, 1, 1, 101,
  131, 101, 131, 99, 1, 101, 135, 101, 135, 99, 67, 1, 1, 1, 1, 133, 173, 133, 173, 131, 167,
  131, 67, 137, 67, 1, 1, 67, 99, 67, 99, 0, 1, 67, 99, 67, 99, 0, 1, 99, 67, 99, 67, 1, 1, 67,
  1, 165, 169, 165, 169, 67, 1, 169, 165, 169, 165, 0, 1, 67, 131, 67, 131, 0
]

private def app1Tree : AdmissibleTree :=
  match decodeTreeAux 10 app1TreeCodes with
  | some (t, []) => t
  | _ => .skip

private lemma checkTree_app1Tree :
    checkTree app1Skip app1RawExceptions [true] [true] app1Tree = true := by
  decide

private lemma mem_binPrefixSuffixSet_one_one_of_odd {d : ℕ} (hodd : Odd d) :
    d ∈ binPrefixSuffixSet [true] [true] := by
  obtain ⟨k, rfl⟩ := hodd
  have hpos : 0 < 2 * k + 1 := by omega
  rw [mem_binPrefixSuffixSet_iff]
  refine ⟨?_, ?_⟩
  · cases hbin : binExpansion (2 * k + 1) with
    | nil => exact absurd hbin (binExpansion_eq_nil_iff.not.mpr hpos.ne')
    | cons b w =>
      have hhd := head?_binExpansion_of_pos hpos
      rw [hbin, List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      exact ⟨w, rfl⟩
  · rw [binExpansion_two_mul_add_one]
    exact ⟨binExpansion k, rfl⟩

/-- **Proposition 3.7**: every odd integer `d` outside
$D(100, 001) \cup D(1, 1^5) \cup D(10^5, 1^4 0 1) \cup \{1, 5, 7, 39\}$ satisfies
$2 A_{\mathbf{r}}(0, d) < d$. -/
theorem two_mul_monoProgLenFrom_lt_of_odd_application_one {d : ℕ} (hodd : Odd d)
    (h1 : d ∉ binPrefixSuffixSet [true, false, false] [false, false, true])
    (h2 : d ∉ binPrefixSuffixSet [true] (List.replicate 5 true))
    (h3 : d ∉ binPrefixSuffixSet (true :: List.replicate 5 false)
      [true, true, true, true, false, true])
    (h4 : d ∉ ({1, 5, 7, 39} : Set ℕ)) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  have h11 : d ∈ binPrefixSuffixSet [true] [true] := mem_binPrefixSuffixSet_one_one_of_odd hodd
  by_cases hexc : d ∈ app1RawExceptions
  · simp only [app1RawExceptions, List.mem_cons, List.not_mem_nil, or_false] at hexc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h4
    rcases hexc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h4.1
    · exact two_mul_monoProgLenFrom_lt_of_witness (m := 1) le_rfl (by omega)
        (by rw [rudinShapiro_eq_fast 3 _ (by omega)]; decide)
    · exact absurd rfl h4.2.1
    · exact absurd rfl h4.2.2.1
    · exact two_mul_monoProgLenFrom_lt_of_witness (m := 1) le_rfl (by omega)
        (by rw [rudinShapiro_eq_fast 5 _ (by omega)]; decide)
    · exact two_mul_monoProgLenFrom_lt_of_witness (m := 1) le_rfl (by omega)
        (by rw [rudinShapiro_eq_fast 5 _ (by omega)]; decide)
    · exact two_mul_monoProgLenFrom_lt_of_witness (m := 1) le_rfl (by omega)
        (by rw [rudinShapiro_eq_fast 6 _ (by omega)]; decide)
    · exact absurd rfl h4.2.2.2
    · exact two_mul_monoProgLenFrom_lt_of_witness (m := 11) (by omega) (by omega)
        (by rw [rudinShapiro_eq_fast 10 _ (by omega)]; decide)
    · exact two_mul_monoProgLenFrom_lt_of_witness (m := 1) le_rfl (by omega)
        (by rw [rudinShapiro_eq_fast 7 _ (by omega)]; decide)
    · exact two_mul_monoProgLenFrom_lt_of_witness (m := 1) le_rfl (by omega)
        (by rw [rudinShapiro_eq_fast 7 _ (by omega)]; decide)
    · exact two_mul_monoProgLenFrom_lt_of_witness (m := 1) le_rfl (by omega)
        (by rw [rudinShapiro_eq_fast 8 _ (by omega)]; decide)
  · refine two_mul_monoProgLenFrom_lt_of_checkTree checkTree_app1Tree h11 hexc ?_
    intro p' s' hsk hd'
    obtain ⟨hd'1, hd'2⟩ := mem_binPrefixSuffixSet_iff.mp hd'
    obtain ⟨h11_1, _⟩ := mem_binPrefixSuffixSet_iff.mp h11
    simp only [app1Skip, Bool.or_eq_true, Bool.and_eq_true, List.isPrefixOf_iff_prefix,
      List.isSuffixOf_iff_suffix] at hsk
    rcases hsk with (⟨hp', hs'⟩ | ⟨hp', hs'⟩) | hs'
    · exact h1 (mem_binPrefixSuffixSet_iff.mpr ⟨hp'.trans hd'1, hs'.trans hd'2⟩)
    · exact h3 (mem_binPrefixSuffixSet_iff.mpr ⟨hp'.trans hd'1, hs'.trans hd'2⟩)
    · exact h2 (mem_binPrefixSuffixSet_iff.mpr ⟨h11_1, hs'.trans hd'2⟩)

/-! ### 5. Lemma 3.9 -/

private lemma suffix_ones_parity_formula {k i d : ℕ} {a : Bool}
    (hi2 : 2 ≤ i) (hik : i < k)
    (hd : d ∈ binPrefixSuffixSet [true] (a :: false :: List.replicate k true)) :
    2 * (2 ^ (binLength d - i) + 1) < d ∧
      (patternCount [true, true] d + patternCount [true, true] (1 * d) +
        patternCount [true, true] ((2 ^ (binLength d - i) * 1 + 1) * d)) % 2 =
        (k - 1 + a.toNat +
          InfiniteWord.wordOccurrenceCount [true, true] ((binExpansion d).take (i + 1)) +
          InfiniteWord.wordOccurrenceCount [true, true]
            (paddedBinWord i (binWordVal ((binExpansion d).take i) - 1) ++
              [(binExpansion d)[i]'(by
                have := (mem_binPrefixSuffixSet_iff.mp hd).2.length_le
                simp only [List.length_cons, List.length_replicate] at this
                omega)])) % 2 := by
  set L := binLength d
  have hL_def : (binExpansion d).length = L := length_binExpansion d
  obtain ⟨w, hw⟩ := (mem_binPrefixSuffixSet_iff.mp hd).2
  have hL_ge : k + 2 ≤ L := by
    have := congrArg List.length hw
    simp only [List.length_append, List.length_cons, List.length_replicate, hL_def] at this
    omega
  have hw_len : w.length = L - (k + 2) := by
    have := congrArg List.length hw
    simp only [List.length_append, List.length_cons, List.length_replicate, hL_def] at this
    omega
  have hd_pos : 0 < d := binLength_pos_iff.mp (by omega)
  have hhead_d : (binExpansion d).head? = some true := head?_binExpansion_of_pos hd_pos
  have hwa_head : (w ++ [a, false]).head? = some true := by
    have hsplit : binExpansion d = (w ++ [a, false]) ++ List.replicate k true := by
      simpa [List.append_assoc] using hw.symm
    rw [hsplit, List.head?_append_of_ne_nil _ (by simp)] at hhead_d
    exact hhead_d
  have hwa_len : (w ++ [a, false]).length = L - k := by simp [hw_len]; omega
  have hd_suf_val : d = 2 ^ k * binWordVal (w ++ [a, false]) + (2 ^ k - 1) := by
    have hsplit : binExpansion d = (w ++ [a, false]) ++ List.replicate k true := by
      simpa [List.append_assoc] using hw.symm
    have hv := congrArg binWordVal hsplit
    rw [binWordVal_binExpansion, binWordVal_append, List.length_replicate,
      binWordVal_replicate_true] at hv
    exact hv
  have hA1 : 2 * (2 ^ (L - i) + 1) < d := by
    have hwa_lb : 2 ^ (L - k - 1) ≤ binWordVal (w ++ [a, false]) := by
      simpa [hwa_len] using two_pow_pred_le_binWordVal_of_head_true hwa_head
    have hpow_mul : 2 ^ k * 2 ^ (L - k - 1) = 2 ^ (L - 1) := by
      rw [← pow_add, show k + (L - k - 1) = L - 1 by omega]
    have hd_lb : 2 ^ (L - 1) + (2 ^ k - 1) ≤ d := by
      have := Nat.mul_le_mul_left (2 ^ k) hwa_lb
      omega
    have hk_lb : 8 ≤ 2 ^ k := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hshift : 2 * 2 ^ (L - i) ≤ 2 ^ (L - 1) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    omega
  refine ⟨hA1, ?_⟩
  set q₁ := (binExpansion d).take i
  set b := (binExpansion d)[i]'(by omega)
  set u := (binExpansion d).drop (i + 1)
  have hq₁_len : q₁.length = i := by simp [q₁, hL_def]; omega
  have hu_len : u.length = L - (i + 1) := by simp [u, hL_def]
  have hbin_pref : binExpansion d = q₁ ++ [b] ++ u := by
    have h1 : (binExpansion d).take i ++ (binExpansion d).drop i = binExpansion d :=
      List.take_append_drop i (binExpansion d)
    have h2 : (binExpansion d).drop i = b :: u :=
      List.drop_eq_getElem_cons (by omega : i < (binExpansion d).length)
    rw [h2] at h1
    simpa [q₁, List.append_assoc] using h1.symm
  have htake_succ : (binExpansion d).take (i + 1) = q₁ ++ [b] := by
    rw [hbin_pref, List.take_append_of_le_length (by simp [hq₁_len]),
      List.take_of_length_le (by simp [hq₁_len])]
  have hq₁_head : q₁.head? = some true := by
    have hq₁_ne : q₁ ≠ [] := by intro h; rw [h] at hq₁_len; simp at hq₁_len; omega
    rw [hbin_pref, List.append_assoc, List.head?_append_of_ne_nil _ hq₁_ne] at hhead_d
    exact hhead_d
  have hq₁_ge : 2 ≤ binWordVal q₁ := by
    have h1 := two_pow_pred_le_binWordVal_of_head_true hq₁_head
    rw [hq₁_len] at h1
    have h2 : 2 ^ 1 ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    omega
  have hq₁_lt : binWordVal q₁ < 2 ^ i := hq₁_len ▸ binWordVal_lt_two_pow q₁
  have hd_pref_val : d = 2 ^ (L - i) * binWordVal q₁ + binWordVal (b :: u) := by
    have hv := congrArg binWordVal hbin_pref
    rw [binWordVal_binExpansion, List.append_assoc, binWordVal_append, List.singleton_append,
      List.length_cons, hu_len, show L - (i + 1) + 1 = L - i by omega] at hv
    exact hv
  set v := paddedBinWord i (binWordVal q₁ - 1)
  have hv_len : v.length = i := length_paddedBinWord _ _
  have hv_val : binWordVal v = binWordVal q₁ - 1 := by
    rw [binWordVal_paddedBinWord, Nat.mod_eq_of_lt (by omega)]
  set prodWord := w ++ [a, true] ++ List.replicate (k - i) false ++ v ++ [b] ++ u
  have hprod_val : (2 ^ (L - i) * 1 + 1) * d = binWordVal prodWord := by
    have hwa_val : binWordVal (w ++ [a, false]) = 2 * binWordVal (w ++ [a]) := by
      rw [show w ++ [a, false] = (w ++ [a]) ++ [false] by simp, binWordVal_snoc]
      simp
    have hwat_val : binWordVal (w ++ [a, true]) = 2 * binWordVal (w ++ [a]) + 1 := by
      rw [show w ++ [a, true] = (w ++ [a]) ++ [true] by simp, binWordVal_snoc]
      simp
    have hlen_tail : (List.replicate (k - i) false ++ v ++ [b] ++ u).length = L + k - i := by
      simp [hv_len, hu_len]; omega
    have hlen_bu : ([b] ++ u).length = L - i := by
      simp [hu_len]; omega
    have hval_tail : binWordVal (List.replicate (k - i) false ++ v ++ [b] ++ u) =
        2 ^ (L - i) * (binWordVal q₁ - 1) + binWordVal (b :: u) := by
      rw [show List.replicate (k - i) false ++ v ++ [b] ++ u =
          List.replicate (k - i) false ++ (v ++ ([b] ++ u)) by simp [List.append_assoc],
        binWordVal_append, binWordVal_replicate_false, mul_zero, zero_add,
        binWordVal_append, hlen_bu, hv_val, List.singleton_append]
    have hval_prodWord : binWordVal prodWord =
        2 ^ (L + k - i) * (2 * binWordVal (w ++ [a]) + 1) +
          2 ^ (L - i) * (binWordVal q₁ - 1) + binWordVal (b :: u) := by
      rw [show prodWord = (w ++ [a, true]) ++ (List.replicate (k - i) false ++ v ++ [b] ++ u) by
          simp [prodWord, List.append_assoc],
        binWordVal_append, hlen_tail, hwat_val, hval_tail]
      ring
    rw [hval_prodWord, mul_one, add_mul, one_mul]
    have hterm1 : 2 ^ (L - i) * d =
        2 ^ (L - i) * (2 ^ k * (2 * binWordVal (w ++ [a])) + (2 ^ k - 1)) := by
      rw [hd_suf_val, hwa_val]
    rw [hterm1]
    conv_lhs => arg 2; rw [hd_pref_val]
    have hp1 : 2 ^ (L + k - i) = 2 ^ (L - i) * 2 ^ k := by
      rw [← pow_add, show L - i + k = L + k - i by omega]
    have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hp1]
    zify [hk_pos, show 1 ≤ binWordVal q₁ by omega]
    ring
  have hcount_d_suf : patternCount [true, true] d =
      InfiniteWord.wordOccurrenceCount [true, true] (w ++ [a]) + (k - 1) := by
    rw [patternCount_pair_true_eq, ← hw,
      show w ++ a :: false :: List.replicate k true =
          (w ++ [a]) ++ false :: List.replicate k true by simp,
      wordOccurrenceCount_pair_true_false_append, wordOccurrenceCount_pair_true_replicate_true]
  have hcount_d_pref : patternCount [true, true] d =
      InfiniteWord.wordOccurrenceCount [true, true] (q₁ ++ [b]) +
        InfiniteWord.wordOccurrenceCount [true, true] ([b] ++ u) := by
    rw [patternCount_pair_true_eq, hbin_pref, wordOccurrenceCount_pair_true_append_singleton]
  have hcount_prod : patternCount [true, true] ((2 ^ (L - i) * 1 + 1) * d) =
      InfiniteWord.wordOccurrenceCount [true, true] (w ++ [a]) + a.toNat +
        InfiniteWord.wordOccurrenceCount [true, true] (v ++ [b]) +
        InfiniteWord.wordOccurrenceCount [true, true] ([b] ++ u) := by
    rw [hprod_val, patternCount_pair_true_binWordVal]
    have hrep : List.replicate (k - i) false = false :: List.replicate (k - i - 1) false := by
      conv_lhs => rw [show k - i = (k - i - 1) + 1 by omega, List.replicate_succ]
    have hsplit : prodWord = (w ++ [a, true]) ++ false ::
        (List.replicate (k - i - 1) false ++ (v ++ [b] ++ u)) := by
      simp [prodWord, hrep, List.append_assoc]
    rw [hsplit, wordOccurrenceCount_pair_true_false_append,
      wordOccurrenceCount_pair_true_replicate_false_append,
      wordOccurrenceCount_pair_true_append_singleton]
    have hwat : InfiniteWord.wordOccurrenceCount [true, true] (w ++ [a, true]) =
        InfiniteWord.wordOccurrenceCount [true, true] (w ++ [a]) + a.toNat := by
      rw [show w ++ [a, true] = w ++ [a] ++ [true] by simp,
        wordOccurrenceCount_pair_true_append_singleton]
      have ha1 : InfiniteWord.wordOccurrenceCount [true, true] ([a] ++ [true]) = a.toNat := by
        cases a <;> decide
      rw [ha1]
    omega
  rw [one_mul, hcount_prod, htake_succ]
  omega

/-- **Lemma 3.9**: if $2 \le i < k$, $p$ begins with `true`, and
$(i, 1)$ is admissible for $(p, a 0 1^k)$, then $(i, 1)$ is admissible for $(p, a 0 1^{k + 2 l})$
for every $l \ge 0$. -/
theorem isAdmissiblePair_suffix_add_two_mul {k i : ℕ} {p : List Bool} {a : Bool}
    (hi2 : 2 ≤ i) (hik : i < k) (hp : p.head? = some true)
    (hadm : IsAdmissiblePair p (a :: false :: List.replicate k true) i 1) (l : ℕ) :
    IsAdmissiblePair p (a :: false :: List.replicate (k + 2 * l) true) i 1 := by
  rw [isAdmissiblePair_iff] at hadm ⊢
  refine ⟨by omega, by simp; omega, ⟨0, rfl⟩, fun d' hd' ↦ ?_⟩
  obtain ⟨hd'1, hd'2⟩ := mem_binPrefixSuffixSet_iff.mp hd'
  have h1 : d' ∈ binPrefixSuffixSet [true] (a :: false :: List.replicate (k + 2 * l) true) := by
    rw [mem_binPrefixSuffixSet_iff]
    refine ⟨?_, hd'2⟩
    cases hp_eq : p with
    | nil => rw [hp_eq] at hp; simp at hp
    | cons c p' =>
      rw [hp_eq] at hp hd'1
      simp only [List.head?_cons, Option.some.injEq] at hp
      subst hp
      exact List.IsPrefix.trans ⟨p', rfl⟩ hd'1
  have hform' := suffix_ones_parity_formula hi2 (by omega : i < k + 2 * l) h1
  refine ⟨by simpa only [mul_one] using hform'.1, ?_⟩
  set P := (binExpansion d').take (max p.length (i + 1))
  have hlen_d' : max p.length (i + 1) ≤ (binExpansion d').length := by
    have h1' := hd'1.length_le
    have h2' := hd'2.length_le
    simp only [List.length_cons, List.length_replicate] at h2'
    omega
  have hP_len : P.length = max p.length (i + 1) := by
    rw [List.length_take, Nat.min_eq_left hlen_d']
  have hp_pref_P : p <+: P := by
    obtain ⟨u, hu⟩ := hd'1
    exact ⟨u.take (max p.length (i + 1) - p.length), by
      have htake : (p ++ u).take (max p.length (i + 1)) =
          p ++ u.take (max p.length (i + 1) - p.length) := by
        rw [List.take_append, List.take_of_length_le (Nat.le_max_left _ _)]
      simpa [P, ← hu] using htake.symm⟩
  have hP_head : P.head? = some true := by
    obtain ⟨u, hu⟩ := hp_pref_P
    have hp_ne : p ≠ [] := by cases p <;> simp at hp ⊢
    rw [← hu, List.head?_append_of_ne_nil _ hp_ne, hp]
  set d := binWordVal (P ++ a :: false :: List.replicate k true)
  have hbin_d : binExpansion d = P ++ a :: false :: List.replicate k true := by
    refine binExpansion_binWordVal_of_head_true ?_
    have hP_ne : P ≠ [] := by intro h; rw [h] at hP_head; simp at hP_head
    rw [List.head?_append_of_ne_nil _ hP_ne, hP_head]
  have hd_mem : d ∈ binPrefixSuffixSet p (a :: false :: List.replicate k true) := by
    rw [mem_binPrefixSuffixSet_iff, hbin_d]
    exact ⟨hp_pref_P.trans (List.prefix_append P _), List.suffix_append P _⟩
  have hd_mem1 : d ∈ binPrefixSuffixSet [true] (a :: false :: List.replicate k true) := by
    rw [mem_binPrefixSuffixSet_iff]
    refine ⟨?_, (mem_binPrefixSuffixSet_iff.mp hd_mem).2⟩
    rw [hbin_d]
    cases hP_eq : P with
    | nil => rw [hP_eq] at hP_head; simp at hP_head
    | cons c P' =>
      rw [hP_eq] at hP_head
      simp only [List.head?_cons, Option.some.injEq] at hP_head
      subst hP_head
      exact ⟨P' ++ a :: false :: List.replicate k true, by simp⟩
  have hform := suffix_ones_parity_formula hi2 hik hd_mem1
  have hadm_d := (hadm.2.2.2 d hd_mem).2
  have htake_i : (binExpansion d).take i = (binExpansion d').take i := by
    rw [hbin_d, List.take_append_of_le_length (by omega), List.take_take,
      Nat.min_eq_left (by omega)]
  have htake_i1 : (binExpansion d).take (i + 1) = (binExpansion d').take (i + 1) := by
    rw [hbin_d, List.take_append_of_le_length (by omega), List.take_take,
      Nat.min_eq_left (by omega)]
  have hget_i : (binExpansion d)[i]'(by rw [hbin_d]; simp; omega) =
      (binExpansion d')[i]'(by omega) := by
    have h1 := congrArg (·[i]?) htake_i1
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by rw [hbin_d]; simp; omega),
      List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  rw [hform'.2]
  rw [hform.2] at hadm_d
  rw [htake_i, htake_i1, hget_i] at hadm_d
  have hk_sub : k + 2 * l - 1 = k - 1 + 2 * l := by omega
  rw [hk_sub]
  omega

/-! ### 6. Table 1 (`R`) and Proposition 3.10 -/

/-- The 8 unresolved prefix-suffix pairs $R$ from Table 1. -/
def remainingCasesR : List (List Bool × List Bool) :=
  [ ([true, false, false, true, false], [false, false] ++ List.replicate 5 true),
    ([true, true, true, true, true],    [false, false] ++ List.replicate 5 true),
    ([true, false, true, true, false],  [true, false]  ++ List.replicate 5 true),
    ([true, true, false, false, true],  [true, false]  ++ List.replicate 5 true),
    ([true, false, true, true, false],  [false, false] ++ List.replicate 6 true),
    ([true, true, false, false, true],  [false, false] ++ List.replicate 6 true),
    ([true, false, false, true, false], [true, false]  ++ List.replicate 6 true),
    ([true, true, true, true, true],    [true, false]  ++ List.replicate 6 true) ]

theorem remainingCasesR_def : remainingCasesR =
    [ ([true, false, false, true, false], [false, false] ++ List.replicate 5 true),
      ([true, true, true, true, true],    [false, false] ++ List.replicate 5 true),
      ([true, false, true, true, false],  [true, false]  ++ List.replicate 5 true),
      ([true, true, false, false, true],  [true, false]  ++ List.replicate 5 true),
      ([true, false, true, true, false],  [false, false] ++ List.replicate 6 true),
      ([true, true, false, false, true],  [false, false] ++ List.replicate 6 true),
      ([true, false, false, true, false], [true, false]  ++ List.replicate 6 true),
      ([true, true, true, true, true],    [true, false]  ++ List.replicate 6 true) ] := by rfl

private def app2TreeEven : AdmissibleTree :=
  .splitPrefix
    (.splitPrefix
      (.splitPrefix (.leaf 3 1) (.splitPrefix .skip (.leaf 4 1)))
      (.leaf 2 1))
    (.splitPrefix
      (.leaf 2 1)
      (.splitPrefix (.leaf 3 1) (.splitPrefix (.leaf 4 1) .skip)))

private def app2TreeOdd : AdmissibleTree :=
  .splitPrefix
    (.splitPrefix
      (.splitPrefix (.splitPrefix (.leaf 4 1) (.leaf 2 1)) (.leaf 2 1))
      (.splitPrefix (.leaf 3 1) (.splitPrefix .skip (.leaf 4 1))))
    (.splitPrefix
      (.splitPrefix (.splitPrefix (.leaf 4 1) .skip) (.leaf 3 1))
      (.leaf 2 1))

private def checkApp2Tree (a : Bool) (k : ℕ) : List Bool → AdmissibleTree → Bool
  | p, .leaf i j =>
      decide (2 ≤ i) && decide (i < k) && decide (j = 1) &&
        checkMainIdea p (a :: false :: List.replicate k true) i 1
  | p, .skip => decide ((p, a :: false :: List.replicate k true) ∈ remainingCasesR)
  | p, .splitPrefix t0 t1 =>
      decide (p.length < 5) &&
        checkApp2Tree a k (p ++ [false]) t0 &&
        checkApp2Tree a k (p ++ [true]) t1
  | _, .splitBoth _ _ _ _ => false

private lemma checkApp2Tree_5_false : checkApp2Tree false 5 [true] app2TreeEven = true := by decide
private lemma checkApp2Tree_5_true : checkApp2Tree true 5 [true] app2TreeOdd = true := by decide
private lemma checkApp2Tree_6_false : checkApp2Tree false 6 [true] app2TreeOdd = true := by decide
private lemma checkApp2Tree_6_true : checkApp2Tree true 6 [true] app2TreeEven = true := by decide

private lemma two_mul_monoProgLenFrom_lt_of_checkApp2Tree {a : Bool} {k l : ℕ}
    {p : List Bool} {t : AdmissibleTree} (hp : p.head? = some true)
    (hcheck : checkApp2Tree a k p t = true)
    {d : ℕ} (hd : d ∈ binPrefixSuffixSet p (a :: false :: List.replicate (k + 2 * l) true))
    (h5 : 5 ≤ (binExpansion d).length)
    (hR : ∀ ps ∈ remainingCasesR, ∀ l' : ℕ,
      d ∉ binPrefixSuffixSet ps.1 (ps.2 ++ List.replicate (2 * l') true)) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  induction t generalizing p with
  | leaf i j =>
    simp only [checkApp2Tree, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨hi2, hik⟩, _⟩, hmain⟩ := hcheck
    have hadm := isAdmissiblePair_suffix_add_two_mul hi2 hik hp
      (isAdmissiblePair_of_checkMainIdea_eq_true hmain) l
    exact two_mul_monoProgLenFrom_rudinShapiro_zero_lt_of_admissible ⟨i, 1, hadm⟩ hd
  | skip =>
    simp only [checkApp2Tree, decide_eq_true_eq] at hcheck
    have heq : (a :: false :: List.replicate k true) ++ List.replicate (2 * l) true =
        a :: false :: List.replicate (k + 2 * l) true := by
      rw [List.cons_append, List.cons_append, List.replicate_append_replicate]
    exact absurd (heq ▸ hd) (hR _ hcheck l)
  | splitPrefix t0 t1 ih0 ih1 =>
    simp only [checkApp2Tree, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨hplen, ht0⟩, ht1⟩ := hcheck
    obtain ⟨hd1, hd2⟩ := mem_binPrefixSuffixSet_iff.mp hd
    obtain ⟨bp, hbp⟩ := exists_prefix_snoc_of_lt hd1 (by omega)
    have hhead_snoc : ∀ b, (p ++ [b]).head? = some true := fun b ↦ by
      have hp_ne : p ≠ [] := by cases p <;> simp at hp ⊢
      rw [List.head?_append_of_ne_nil _ hp_ne, hp]
    cases bp
    · exact ih0 (hhead_snoc false) ht0 (mem_binPrefixSuffixSet_iff.mpr ⟨hbp, hd2⟩)
    · exact ih1 (hhead_snoc true) ht1 (mem_binPrefixSuffixSet_iff.mpr ⟨hbp, hd2⟩)
  | splitBoth _ _ _ _ => simp [checkApp2Tree] at hcheck

private lemma exists_max_trailing_ones {w : List Bool} (hhead : w.head? = some true)
    (hfalse : false ∈ w) :
    ∃ (u : List Bool) (a : Bool) (m : ℕ), w = u ++ a :: false :: List.replicate m true := by
  induction w using List.reverseRecOn with
  | nil => simp at hfalse
  | append_singleton w' b ih =>
    cases b
    · have hw'_ne : w' ≠ [] := by
        rintro rfl
        simp at hhead
      cases hrev : w'.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hw'_ne
      | cons a ur =>
        have hw'_eq : w' = ur.reverse ++ [a] := by
          simpa [List.reverse_reverse] using congrArg List.reverse hrev
        exact ⟨ur.reverse, a, 0, by simp [hw'_eq, List.append_assoc]⟩
    · have hw'_ne : w' ≠ [] := by
        rintro rfl
        simp at hfalse
      have hhead' : w'.head? = some true := by
        rw [List.head?_append_of_ne_nil _ hw'_ne] at hhead
        exact hhead
      have hfalse' : false ∈ w' := by simpa using hfalse
      obtain ⟨u, a, m, hm⟩ := ih hhead' hfalse'
      refine ⟨u, a, m + 1, ?_⟩
      rw [hm, List.append_assoc, List.cons_append, List.cons_append,
        show List.replicate m true ++ [true] = List.replicate (m + 1) true by
          rw [List.replicate_succ']]

/-- **Proposition 3.10**: every
$d \in D(1, 1^5)$ outside $\{2^k - 1 : k \ge 5\} \cup \bigcup_{(p, s) \in R} \bigcup_{l \ge 0}
D(p, s 1^{2 l})$ satisfies $2 A_{\mathbf{r}}(0, d) < d$. -/
theorem two_mul_monoProgLenFrom_lt_of_application_two {d : ℕ}
    (hd : d ∈ binPrefixSuffixSet [true] (List.replicate 5 true))
    (hpow : ∀ k ≥ 5, d ≠ 2 ^ k - 1)
    (hR : ∀ ps ∈ remainingCasesR, ∀ l : ℕ,
      d ∉ binPrefixSuffixSet ps.1 (ps.2 ++ List.replicate (2 * l) true)) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  obtain ⟨hpref1, hsuf5⟩ := mem_binPrefixSuffixSet_iff.mp hd
  have hlen5 : 5 ≤ (binExpansion d).length := by
    simpa using hsuf5.length_le
  have hd_pos : 0 < d := binLength_pos_iff.mp (by rw [← length_binExpansion]; omega)
  have hhead : (binExpansion d).head? = some true := head?_binExpansion_of_pos hd_pos
  have hfalse : false ∈ binExpansion d := by
    by_contra hnf
    have hall : binExpansion d = List.replicate (binExpansion d).length true := by
      refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb ↦ ?_⟩
      cases b
      · exact absurd hb hnf
      · rfl
    have hval := congrArg binWordVal hall
    rw [binWordVal_binExpansion, binWordVal_replicate_true] at hval
    exact hpow (binExpansion d).length hlen5 hval
  obtain ⟨u, a, m, hm⟩ := exists_max_trailing_ones hhead hfalse
  have hm5 : 5 ≤ m := by
    by_contra! hlt
    obtain ⟨v, hv⟩ := hsuf5
    have heq : u ++ a :: false :: List.replicate m true = v ++ List.replicate 5 true :=
      hm.symm.trans hv.symm
    have hlen_eq := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_replicate] at hlen_eq
    have hidx := congrArg (·[u.length + 1]?) heq
    rw [List.getElem?_append_right (by omega), show u.length + 1 - u.length = 1 by omega,
      List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.getElem?_append_right (by omega),
      List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate] at hidx
    exact Bool.false_ne_true (Option.some.inj hidx)
  rcases Nat.mod_two_eq_zero_or_one (m - 5) with hpar | hpar
  · set l := (m - 5) / 2
    have hm_eq : m = 5 + 2 * l := by omega
    have hsuf : a :: false :: List.replicate (5 + 2 * l) true <:+ binExpansion d :=
      ⟨u, by rw [← hm_eq, hm]⟩
    cases a
    · exact two_mul_monoProgLenFrom_lt_of_checkApp2Tree rfl checkApp2Tree_5_false
        (mem_binPrefixSuffixSet_iff.mpr ⟨hpref1, hsuf⟩) hlen5 hR
    · exact two_mul_monoProgLenFrom_lt_of_checkApp2Tree rfl checkApp2Tree_5_true
        (mem_binPrefixSuffixSet_iff.mpr ⟨hpref1, hsuf⟩) hlen5 hR
  · set l := (m - 6) / 2
    have hm_eq : m = 6 + 2 * l := by omega
    have hsuf : a :: false :: List.replicate (6 + 2 * l) true <:+ binExpansion d :=
      ⟨u, by rw [← hm_eq, hm]⟩
    cases a
    · exact two_mul_monoProgLenFrom_lt_of_checkApp2Tree rfl checkApp2Tree_6_false
        (mem_binPrefixSuffixSet_iff.mpr ⟨hpref1, hsuf⟩) hlen5 hR
    · exact two_mul_monoProgLenFrom_lt_of_checkApp2Tree rfl checkApp2Tree_6_true
        (mem_binPrefixSuffixSet_iff.mpr ⟨hpref1, hsuf⟩) hlen5 hR

/-! ### 5. Propositions 3.8–3.9 (`D(100, 001)`, `D(10^5, 1^4 0 1)`) and Cases III–VI of `R` -/

private lemma npow_split (a b c : ℕ) (h : a = b + c) : (2 : ℕ) ^ a = 2 ^ b * 2 ^ c := by
  rw [h, pow_add]

private lemma zpow_split (a b c : ℕ) (h : a = b + c) : (2 : ℤ) ^ a = 2 ^ b * 2 ^ c := by
  rw [h, pow_add]

private lemma binWordVal_append3 (u v w : List Bool) :
    binWordVal (u ++ v ++ w) =
      2 ^ (v.length + w.length) * binWordVal u + 2 ^ w.length * binWordVal v + binWordVal w := by
  rw [binWordVal_append, binWordVal_append, pow_add]; ring

/-- **Source erratum counterexample for Proposition 3.8**:
$d = 73 \in D(100, 001) \setminus \{2^k + 1 : k \in \mathbb{N}\}$ has $\ell(73) = 7$, yet
$r_{(2^{\ell(73) - 1} + 1) \cdot 73} = r_{65 \cdot 73} = 0$ and
$2 (2^{\ell(73) - 1} + 1) = 130 \not< 73$. -/
theorem rudinShapiro_problematic1_counterexample :
    73 ∈ binPrefixSuffixSet [true, false, false] [false, false, true] ∧
      (∀ k : ℕ, 73 ≠ 2 ^ k + 1) ∧
      TauCeti.rudinShapiro ((2 ^ (binLength 73 - 1) + 1) * 73) = false ∧
      ¬ (2 * (2 ^ (binLength 73 - 1) + 1) < 73) := by
  have hexp73 : binExpansion 73 = [true, false, false, true, false, false, true] := by
    rw [binExpansion_eq_iff]; simp
  have hbl73 : binLength 73 = 7 := by rw [binLength_def, hexp73]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_binPrefixSuffixSet_iff, hexp73]
    exact ⟨⟨[true, false, false, true], rfl⟩, ⟨[true, false, false, true], rfl⟩⟩
  · intro k hk
    have hk7 : k < 7 := by
      by_contra! hge; have := Nat.pow_le_pow_right Nat.zero_lt_two hge; omega
    interval_cases k <;> omega
  · rw [hbl73, rudinShapiro_eq_fast 14 _ (by norm_num)]; decide
  · rw [hbl73]; omega

/-- **Proposition 3.8 (, sharp witness)**: for every
$d \in D(100, 001)$, $r_{(2^{\ell(d) - 2} + 1) d} = 1$. -/
theorem rudinShapiro_two_pow_sub_two_add_one_mul_of_mem_D100_001 {d : ℕ}
    (hd : d ∈ binPrefixSuffixSet [true, false, false] [false, false, true]) :
    TauCeti.rudinShapiro ((2 ^ (binLength d - 2) + 1) * d) = true := by
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := mem_binPrefixSuffixSet_iff.mp hd
  set L := binLength d
  have hL_def : (binExpansion d).length = L := length_binExpansion d
  have hu_len : u.length = L - 3 := by have := congrArg List.length hu; simp [hL_def] at this; omega
  have hw_len : w.length = L - 3 := by have := congrArg List.length hw; simp [hL_def] at this; omega
  have hL4 : 4 ≤ L := by
    have hL3 : 3 ≤ L := by have := congrArg List.length hu; simp [hL_def] at this; omega
    by_contra! hlt
    have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hu_nil, List.append_nil] at hu; rw [hw_nil, List.nil_append] at hw
    have := hu.trans hw.symm; simp at this
  have hd_pref : d = 4 * 2 ^ (L - 3) + binWordVal u := by
    have hv := congrArg binWordVal hu
    rw [binWordVal_binExpansion, binWordVal_append, hu_len,
      show binWordVal [true, false, false] = 4 by simp] at hv; linarith
  have hd_suf : d = 8 * binWordVal w + 1 := by
    have hv := congrArg binWordVal hw
    rw [binWordVal_binExpansion, binWordVal_append,
      show binWordVal [false, false, true] = 1 by simp] at hv
    simp only [List.length_cons, List.length_nil] at hv; norm_num at hv; linarith
  have hprod : (2 ^ (L - 2) + 1) * d = binWordVal (w ++ [false, true, true, false] ++ u) := by
    rw [binWordVal_append3, hu_len, show binWordVal [false, true, true, false] = 6 by simp]
    simp only [List.length_cons, List.length_nil]
    rw [add_mul, one_mul, show 2 ^ (L - 2) * d = 2 ^ (L - 2) * (8 * binWordVal w + 1) by
      rw [hd_suf]]
    conv_lhs => arg 2; rw [hd_pref]
    rw [npow_split (L - 2) (L - 3) 1 (by omega),
      npow_split (0 + 1 + 1 + 1 + 1 + (L - 3)) (L - 3) 4 (by omega)]
    ring
  have hcw : patternCount [true, true] d = InfiniteWord.wordOccurrenceCount [true, true] w := by
    rw [patternCount_pair_true_eq, ← hw, wordOccurrenceCount_pair_true_false_append,
      wordOccurrenceCount_pair_true_cons_false,
      show InfiniteWord.wordOccurrenceCount [true, true] [true] = 0 by decide]
    omega
  have hcu : patternCount [true, true] d = InfiniteWord.wordOccurrenceCount [true, true] u := by
    rw [patternCount_pair_true_eq, ← hu,
      show [true, false, false] ++ u = [true] ++ false :: (false :: u) by rfl,
      wordOccurrenceCount_pair_true_false_append, wordOccurrenceCount_pair_true_cons_false,
      show InfiniteWord.wordOccurrenceCount [true, true] [true] = 0 by decide]
    omega
  have hcp : patternCount [true, true] ((2 ^ (L - 2) + 1) * d) =
      InfiniteWord.wordOccurrenceCount [true, true] w + 1 +
        InfiniteWord.wordOccurrenceCount [true, true] u := by
    rw [hprod, patternCount_pair_true_binWordVal,
      show w ++ [false, true, true, false] ++ u =
        w ++ false :: ([true, true] ++ false :: u) by simp,
      wordOccurrenceCount_pair_true_false_append, wordOccurrenceCount_pair_true_false_append,
      show InfiniteWord.wordOccurrenceCount [true, true] [true, true] = 1 by decide]
    omega
  rw [rudinShapiro_eq_decide_patternCount, hcp]; simp only [decide_eq_true_eq]; omega

/-- **Proposition 3.8 (, sharp repair)**: for every
$d \in D(100, 001)$ with $d \ne 2^k + 1$ for all $k \ge 3$, we have
$2 (2^{\ell(d) - 2} + 1) < d$, $r_{(2^{\ell(d) - 2} + 1) d} = 1$, and
$2 A_{\mathbf{r}}(0, d) < d$. -/
theorem two_mul_monoProgLenFrom_lt_of_mem_D100_001 {d : ℕ}
    (hd : d ∈ binPrefixSuffixSet [true, false, false] [false, false, true])
    (hne : ∀ k ≥ 3, d ≠ 2 ^ k + 1) :
    2 * (2 ^ (binLength d - 2) + 1) < d ∧
      TauCeti.rudinShapiro ((2 ^ (binLength d - 2) + 1) * d) = true ∧
      2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  have hr := rudinShapiro_two_pow_sub_two_add_one_mul_of_mem_D100_001 hd
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := mem_binPrefixSuffixSet_iff.mp hd
  set L := binLength d
  have hL_def : (binExpansion d).length = L := length_binExpansion d
  have hL4 : 4 ≤ L := by
    have hL3 : 3 ≤ L := by have := congrArg List.length hu; simp [hL_def] at this; omega
    by_contra! hlt
    have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hu; simp [hL_def] at this; omega)
    have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hw; simp [hL_def] at this; omega)
    rw [hu_nil, List.append_nil] at hu; rw [hw_nil, List.nil_append] at hw
    have := hu.trans hw.symm; simp at this
  have hd_odd : d % 2 = 1 := by
    have hv := congrArg binWordVal hw
    rw [binWordVal_binExpansion, binWordVal_append,
      show binWordVal [false, false, true] = 1 by simp] at hv
    simp only [List.length_cons, List.length_nil] at hv; norm_num at hv; omega
  have hd_ge : 2 ^ (L - 1) ≤ d := two_pow_pred_le_of_pos (binLength_pos_iff.mp (by omega))
  have hp : 2 ^ (L - 1) = 2 ^ (L - 2) * 2 := npow_split (L - 1) (L - 2) 1 (by omega)
  have hd_ne : d ≠ 2 ^ (L - 1) + 1 := hne (L - 1) (by omega)
  have hbound : 2 * (2 ^ (L - 2) + 1) < d := by omega
  exact ⟨hbound, hr, two_mul_monoProgLenFrom_lt_of_witness (Nat.le_add_left 1 _) hbound hr⟩

/-- **Proposition 3.9 (, witness)**: for every
$d \in D(10^5, 1^4 0 1)$, at least one of $r_{(2^{\ell(d) - 4} + 1) d}$ or
$r_{(2^{\ell(d) - 5} + 1) d}$ equals `true`. -/
theorem rudinShapiro_problematic3_witness {d : ℕ}
    (hd : d ∈ binPrefixSuffixSet (true :: List.replicate 5 false)
      [true, true, true, true, false, true]) :
    TauCeti.rudinShapiro ((2 ^ (binLength d - 4) + 1) * d) = true ∨
      TauCeti.rudinShapiro ((2 ^ (binLength d - 5) + 1) * d) = true := by
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := mem_binPrefixSuffixSet_iff.mp hd
  set L := binLength d
  have hL_def : (binExpansion d).length = L := length_binExpansion d
  have hL6 : 6 ≤ L := by have := congrArg List.length hu; simp [hL_def] at this; omega
  have hu_len : u.length = L - 6 := by have := congrArg List.length hu; simp [hL_def] at this; omega
  have hd_pref : d = 32 * 2 ^ (L - 6) + binWordVal u := by
    have hv := congrArg binWordVal hu
    rw [binWordVal_binExpansion, binWordVal_append, hu_len,
      show binWordVal (true :: List.replicate 5 false) = 32 by simp] at hv; linarith
  have hd_suf : d = 64 * binWordVal w + 61 := by
    have hv := congrArg binWordVal hw
    rw [binWordVal_binExpansion, binWordVal_append,
      show binWordVal [true, true, true, true, false, true] = 61 by simp] at hv
    simp only [List.length_cons, List.length_nil] at hv; norm_num at hv; linarith
  set v := binExpansion (binWordVal w + 1)
  have hv_val : binWordVal v = binWordVal w + 1 := binWordVal_binExpansion _
  have hprod1 : (2 ^ (L - 4) + 1) * d =
      binWordVal (v ++ [false, false, false, true, false, true, false, false] ++ u) := by
    rw [binWordVal_append3, hu_len, hv_val,
      show binWordVal [false, false, false, true, false, true, false, false] = 20 by simp]
    simp only [List.length_cons, List.length_nil]
    rw [add_mul, one_mul, show 2 ^ (L - 4) * d = 2 ^ (L - 4) * (64 * binWordVal w + 61) by
      rw [hd_suf]]
    conv_lhs => arg 2; rw [hd_pref]
    rw [npow_split (L - 4) (L - 6) 2 (by omega),
      npow_split (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (L - 6)) (L - 6) 8 (by omega)]
    ring
  have hprod2 : (2 ^ (L - 5) + 1) * d =
      binWordVal (v ++ [false, false, true, true, false, true, false] ++ u) := by
    rw [binWordVal_append3, hu_len, hv_val,
      show binWordVal [false, false, true, true, false, true, false] = 26 by simp]
    simp only [List.length_cons, List.length_nil]
    rw [add_mul, one_mul, show 2 ^ (L - 5) * d = 2 ^ (L - 5) * (64 * binWordVal w + 61) by
      rw [hd_suf]]
    conv_lhs => arg 2; rw [hd_pref]
    rw [npow_split (L - 5) (L - 6) 1 (by omega),
      npow_split (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (L - 6)) (L - 6) 7 (by omega)]
    ring
  have hc1 : patternCount [true, true] ((2 ^ (L - 4) + 1) * d) =
      InfiniteWord.wordOccurrenceCount [true, true] v +
        InfiniteWord.wordOccurrenceCount [true, true] u := by
    rw [hprod1, patternCount_pair_true_binWordVal,
      show v ++ [false, false, false, true, false, true, false, false] ++ u =
        v ++ false :: ([false, false, true, false, true, false] ++ false :: u) by simp,
      wordOccurrenceCount_pair_true_false_append, wordOccurrenceCount_pair_true_false_append,
      show InfiniteWord.wordOccurrenceCount [true, true]
        [false, false, true, false, true, false] = 0 by decide]
    omega
  have hc2 : patternCount [true, true] ((2 ^ (L - 5) + 1) * d) =
      InfiniteWord.wordOccurrenceCount [true, true] v + 1 +
        InfiniteWord.wordOccurrenceCount [true, true] u := by
    rw [hprod2, patternCount_pair_true_binWordVal,
      show v ++ [false, false, true, true, false, true, false] ++ u =
        v ++ false :: ([false, true, true, false, true] ++ false :: u) by simp,
      wordOccurrenceCount_pair_true_false_append, wordOccurrenceCount_pair_true_false_append,
      show InfiniteWord.wordOccurrenceCount [true, true]
        [false, true, true, false, true] = 1 by decide]
    omega
  rw [rudinShapiro_eq_decide_patternCount, rudinShapiro_eq_decide_patternCount, hc1, hc2]
  simp only [decide_eq_true_eq]; omega

/-- **Proposition 3.9 (, consequence)**: for every
$d \in D(10^5, 1^4 0 1)$, $2 A_{\mathbf{r}}(0, d) < d$. -/
theorem two_mul_monoProgLenFrom_lt_of_mem_problematic3 {d : ℕ}
    (hd : d ∈ binPrefixSuffixSet (true :: List.replicate 5 false)
      [true, true, true, true, false, true]) :
    2 * monoProgLenFrom TauCeti.rudinShapiro 0 d < (d : ℕ∞) := by
  set L := binLength d
  have hL6 : 6 ≤ L := by
    have := (mem_binPrefixSuffixSet_iff.mp hd).1.length_le
    rw [length_binExpansion] at this; simp at this; omega
  have hd_ge : 2 ^ (L - 1) ≤ d := two_pow_pred_le_of_pos (binLength_pos_iff.mp (by omega))
  have hp1 : 2 ^ (L - 1) = 2 ^ (L - 4) * 8 := npow_split (L - 1) (L - 4) 3 (by omega)
  have hp2 : 4 ≤ 2 ^ (L - 4) := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - 4) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hle : 2 ^ (L - 5) ≤ 2 ^ (L - 4) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  rcases rudinShapiro_problematic3_witness hd with hr | hr
  · exact two_mul_monoProgLenFrom_lt_of_witness (m := 2 ^ (L - 4) + 1)
      (Nat.le_add_left 1 _) (by omega) hr
  · exact two_mul_monoProgLenFrom_lt_of_witness (m := 2 ^ (L - 5) + 1)
      (Nat.le_add_left 1 _) (by omega) hr

/-- **Proposition 3.11 (Cases III–VI)**: for $p \in \{10110, 11001\}$, $a \in \{0, 1\}$, and
$m \ge 5$ with $m + a$ even, $(4, 5)$ is an admissible pair for $(p, a 0 1^m)$. -/
theorem isAdmissiblePair_cases_III_to_VI {p : List Bool} {a : Bool} {m : ℕ}
    (hp_case : p = [true, false, true, true, false] ∨ p = [true, true, false, false, true])
    (hm : 5 ≤ m) (hpar : (m + a.toNat) % 2 = 0) :
    IsAdmissiblePair p (a :: false :: List.replicate m true) 4 5 := by
  set s := a :: false :: List.replicate m true
  have hs_len : s.length = m + 2 := by simp [s]
  have hp_head : p.head? = some true := by rcases hp_case with rfl | rfl <;> rfl
  have hp_len : p.length = 5 := by rcases hp_case with rfl | rfl <;> rfl
  have hs_last : s.getLast? = some true := by
    have hrep : List.replicate m true = List.replicate (m - 1) true ++ [true] := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, List.replicate_succ']
    rw [show s = (a :: false :: List.replicate (m - 1) true) ++ [true] by simp [s, hrep],
      List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have h8m : 8 ≤ 2 ^ m := by
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hs_val : binWordVal s = a.toNat * 2 ^ (m + 1) + (2 ^ m - 1) := by
    simp only [s, binWordVal_cons, List.length_cons, List.length_replicate, Bool.toNat_false,
      mul_zero, zero_add, binWordVal_replicate_true]; ring
  set σw := [a, false] ++ List.replicate (m - 3) true ++ [false, true, true]
  have hσw_val : binWordVal σw = a.toNat * 2 ^ (m + 1) + (2 ^ m - 5) := by
    rw [binWordVal_append3, binWordVal_replicate_true,
      show binWordVal [false, true, true] = 3 by simp,
      show binWordVal [a, false] = 2 * a.toNat by cases a <;> simp]
    simp only [List.length_replicate, List.length_cons, List.length_nil]
    have h1 : 1 ≤ 2 ^ (m - 3) := Nat.one_le_two_pow
    zify [h1, show 5 ≤ 2 ^ m by omega]
    rw [zpow_split (m - 3 + 3) (m - 3) 3 (by omega), zpow_split (m + 1) (m - 3) 4 (by omega),
      zpow_split m (m - 3) 3 (by omega)]
    ring
  have hσ_eq : admissibleSuffixWord s 5 = σw := by
    refine binWordVal_inj_of_length_eq (by simp [σw, hs_len]; omega) ?_
    rw [admissibleSuffixWord_def, binWordVal_paddedBinWord, hs_len, hs_val, hσw_val]
    have h5lt : a.toNat * 2 ^ (m + 1) + (2 ^ m - 5) < 2 ^ (m + 2) := by
      have hp1 : 2 ^ (m + 1) = 2 ^ m * 2 := npow_split (m + 1) m 1 rfl
      have hp2 : 2 ^ (m + 2) = 2 ^ m * 4 := npow_split (m + 2) m 2 rfl
      cases a <;> simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add] <;>
        omega
    have h5eq : 5 * (a.toNat * 2 ^ (m + 1) + (2 ^ m - 1)) =
        (a.toNat * 2 ^ (m + 1) + (2 ^ m - 5)) + (2 * a.toNat + 1) * 2 ^ (m + 2) := by
      zify [show 1 ≤ 2 ^ m by omega, show 5 ≤ 2 ^ m by omega]
      rw [zpow_split (m + 1) m 1 rfl, zpow_split (m + 2) m 2 rfl]; ring
    rw [h5eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h5lt]
  have hσ_mod : binWordVal (admissibleSuffixWord s 5) % 2 ^ (s.length - 1) = 2 ^ m - 5 := by
    rw [hσ_eq, hσw_val, hs_len, show m + 2 - 1 = m + 1 by omega, add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
  have hcount_σ : InfiniteWord.wordOccurrenceCount [true, true] (admissibleSuffixWord s 5) =
      m - 3 := by
    rw [hσ_eq, show σw = [a] ++ false :: (List.replicate (m - 3) true ++ false :: [true, true]) by
        simp [σw, List.append_assoc],
      wordOccurrenceCount_pair_true_false_append, wordOccurrenceCount_pair_true_false_append,
      wordOccurrenceCount_pair_true_replicate_true,
      show InfiniteWord.wordOccurrenceCount [true, true] [a] = 0 by cases a <;> decide,
      show InfiniteWord.wordOccurrenceCount [true, true] [true, true] = 1 by decide]
    omega
  have hbl5 : binLength 5 = 3 := binLength_eq_of_Ico_two_pow (k := 2) (by norm_num) (by norm_num)
  refine isAdmissiblePair_of_main_idea_of_ne hp_head hs_last (by omega)
    (fun h ↦ by have := congrArg List.length h; omega) (by omega) ⟨2, rfl⟩ ?_ ?_ ?_
  · right; refine ⟨by omega, ?_⟩; rw [hp_len, hbl5]
    rcases hp_case with rfl | rfl <;> simp
  · set tail := if p = [true, false, true, true, false]
      then [true, true, false, false] else [true, true, true, true]
    have htail_len : tail.length = 4 := by rcases hp_case with rfl | rfl <;> rfl
    have htail_val : binWordVal p = binWordVal tail + 10 := by
      rcases hp_case with rfl | rfl <;> simp [tail]
    set γw := [a, true] ++ List.replicate (m - 3) false ++ tail
    have hγ_eq : admissibleSumWord p s 4 5 = γw := by
      refine binWordVal_inj_of_length_eq (by simp [γw, htail_len, hp_len, hs_len]; omega) ?_
      rw [admissibleSumWord_def, binWordVal_paddedBinWord, hp_len, hs_len, hσ_eq, hσw_val,
        binWordVal_append3, binWordVal_replicate_false, mul_zero, add_zero, htail_len, htail_val,
        show binWordVal [a, true] = 2 * a.toNat + 1 by cases a <;> simp]
      simp only [List.length_replicate]
      have htv_lt : binWordVal tail < 16 := by rcases hp_case with rfl | rfl <;> simp [tail]
      have hsum_eq : binWordVal tail + 10 + 2 ^ (5 - 4) * (a.toNat * 2 ^ (m + 1) + (2 ^ m - 5)) =
          2 ^ (m - 3 + 4) * (2 * a.toNat + 1) + binWordVal tail := by
        zify [show 5 ≤ 2 ^ m by omega]
        rw [zpow_split (m + 1) m 1 rfl, zpow_split (m - 3 + 4) m 1 (by omega)]; ring
      have hlt : 2 ^ (m - 3 + 4) * (2 * a.toNat + 1) + binWordVal tail < 2 ^ (m + 2 + 5 - 4) := by
        have hp2 : 2 ^ (m - 3 + 4) = 2 ^ m * 2 := npow_split (m - 3 + 4) m 1 (by omega)
        have hp3 : 2 ^ (m + 2 + 5 - 4) = 2 ^ m * 8 := npow_split (m + 2 + 5 - 4) m 3 (by omega)
        cases a <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      rw [hsum_eq, Nat.mod_eq_of_lt hlt]
    have hcount_γ : InfiniteWord.wordOccurrenceCount [true, true] γw =
        a.toNat + InfiniteWord.wordOccurrenceCount [true, true] tail := by
      have hrep : List.replicate (m - 3) false = false :: List.replicate (m - 4) false := by
        conv_lhs => rw [show m - 3 = (m - 4) + 1 by omega, List.replicate_succ]
      rw [show γw = [a, true] ++ false :: (List.replicate (m - 4) false ++ tail) by
          simp [γw, hrep, List.append_assoc],
        wordOccurrenceCount_pair_true_false_append,
        wordOccurrenceCount_pair_true_replicate_false_append,
        show InfiniteWord.wordOccurrenceCount [true, true] [a, true] = a.toNat by
          cases a <;> decide]
    have hodd_pt : (InfiniteWord.wordOccurrenceCount [true, true] p +
        InfiniteWord.wordOccurrenceCount [true, true] tail) % 2 = 0 := by
      rcases hp_case with rfl | rfl <;> decide
    rw [hγ_eq, hcount_σ, hcount_γ]; omega
  · rw [hσ_mod, hp_len, hs_len, show m + 2 + 5 - 4 - 1 = m + 2 by omega]
    have hp_le : binWordVal p ≤ 25 := by rcases hp_case with rfl | rfl <;> simp
    have hpow : 2 ^ (m + 2) = 2 ^ m * 4 := npow_split (m + 2) m 2 rfl
    have h32 : 32 ≤ 2 ^ m := by
      calc (32 : ℕ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two hm
    omega

end Papers.arxiv_2204_05287
