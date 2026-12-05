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

public import Papers.arxiv_2204_05287.RudinShapiroMorphisms

/-!
# Subword Structure and Doubling Invariance for Rudin–Shapiro (`arxiv-2204.05287`)

Prefix-appearance bounds, dyadic position uniqueness, reversal dualities, common-factor bounds, and
even-difference progression invariance for the Rudin–Shapiro sequence `TauCeti.rudinShapiro`
($\mathbf{r}$) and its odd-index subsequence `rudinShapiroOdd` ($\mathbf{s}$, $s_n = r_{2n+1}$) in
Bartosz Sobolewski, *On monochromatic arithmetic progressions in binary words associated with
pattern sequences* (`arXiv:2204.05287v2`).

We formalize:
1. **Prefix appearance modulo $2^{t+1}$**: every factor of length $\le 2^t + 1$ ($t \ge 1$) of
   $\mathbf{r}$ or $\mathbf{s}$ already occurs in the prefix of length $7 \cdot 2^{t+1}$ at the
   same position modulo $2^{t+1}$.
2. **Unique position modulo $2^{t+2}$**: for $t \ge 3$, every factor of length $\ge 2^t + 1$
   contained in a $2^{t+1}$-aligned block of $\mathbf{r}$ or $\mathbf{s}$ has a uniquely
   determined occurrence position modulo $2^{t+2}$.
3. **Reversal duality and congruence**: $w \in \mathrm{Sub}(\mathbf{r})$ if and only if
   $w^R \in \mathrm{Sub}(\mathbf{s})$, and for $t \ge 3$ and any $2^{t+1}$-aligned subword $w$ of
   $\mathbf{r}$ of length $\ge 2^t + 1$, occurrences $w$ at $n$ in $\mathbf{r}$ and $w^R$ at $m$
   in $\mathbf{s}$ satisfy $(n + m + |w|) \bmod 2^{t+2} = 0$.
4. **Common subwords of $\mathbf{r}$ and $\mathbf{s}$**: characterization via factors $w$ of
   $\mathbf{r}$ with $w^R \in \mathrm{Sub}(\mathbf{r})$, sharp upper bound $|w| \le 14$, and an
   explicit length-$14$ common factor witness.
5. **Doubling invariance of $A_{\mathbf{r}}$**: equality
   $A_{\mathbf{s}}(d) = A_{\mathbf{r}}(d)$ and scaling invariance
   $A_{\mathbf{r}}(2d) = A_{\mathbf{r}}(d)$ and $A_{\mathbf{r}}(2^j d) = A_{\mathbf{r}}(d)$.

## Main declarations
- `Papers.arxiv_2204_05287.exists_prefix_occurrence_rudinShapiro`,
  `Papers.arxiv_2204_05287.isInfix_prefix_rudinShapiro_of_mem_factors`,
  `Papers.arxiv_2204_05287.exists_prefix_occurrence_rudinShapiroOdd`,
  `Papers.arxiv_2204_05287.isInfix_prefix_rudinShapiroOdd_of_mem_factors`.
- `Papers.arxiv_2204_05287.rudinShapiro_pos_mod_eq_of_aligned_subword`,
  `Papers.arxiv_2204_05287.rudinShapiroOdd_pos_mod_eq_of_aligned_subword`.
- `Papers.arxiv_2204_05287.mem_factors_rudinShapiro_iff_reverse_mem_rudinShapiroOdd`,
  `Papers.arxiv_2204_05287.rudinShapiro_add_pos_reverse_mod_eq_zero`.
- `Papers.arxiv_2204_05287.mem_common_factors_rudinShapiro_iff`,
  `Papers.arxiv_2204_05287.length_le_fourteen_of_mem_common_factors`,
  `Papers.arxiv_2204_05287.length_le_fourteen_of_mem_factors_rudinShapiro_and_reverse`,
  `Papers.arxiv_2204_05287.exists_common_factor_rudinShapiro_length_fourteen`.
- `Papers.arxiv_2204_05287.monoProgLen_rudinShapiroOdd_eq`,
  `Papers.arxiv_2204_05287.monoProgLenFrom_rudinShapiro_two_pow_mul_le`,
  `Papers.arxiv_2204_05287.monoProgLen_rudinShapiro_two_pow_mul`,
  `Papers.arxiv_2204_05287.monoProgLen_rudinShapiro_two_mul`,
  `Papers.arxiv_2204_05287.patternProgLen_pair_true_two_pow_mul`,
  `Papers.arxiv_2204_05287.patternProgLen_pair_true_two_mul`,
  `Papers.arxiv_2204_05287.monoProgLen_rudinShapiroOdd_two_mul`.

## Source correspondence
Corresponds to `Monochromatic_arithmetic_progressions.tex`:
- , :
  `exists_prefix_occurrence_rudinShapiro`, `isInfix_prefix_rudinShapiro_of_mem_factors`,
  `exists_prefix_occurrence_rudinShapiroOdd`, `isInfix_prefix_rudinShapiroOdd_of_mem_factors`.
- :
  `rudinShapiro_pos_mod_eq_of_aligned_subword`,
  `rudinShapiroOdd_pos_mod_eq_of_aligned_subword`.
- , :
  `mem_factors_rudinShapiro_iff_reverse_mem_rudinShapiroOdd`,
  `rudinShapiro_add_pos_reverse_mod_eq_zero`.
- : `mem_common_factors_rudinShapiro_iff`,
  `length_le_fourteen_of_mem_common_factors`,
  `length_le_fourteen_of_mem_factors_rudinShapiro_and_reverse`,
  `exists_common_factor_rudinShapiro_length_fourteen`.
- : `monoProgLen_rudinShapiroOdd_eq`,
  `monoProgLenFrom_rudinShapiro_two_pow_mul_le`, `monoProgLen_rudinShapiro_two_pow_mul`,
  `monoProgLen_rudinShapiro_two_mul`, `patternProgLen_pair_true_two_pow_mul`,
  `patternProgLen_pair_true_two_mul`, `monoProgLen_rudinShapiroOdd_two_mul`.

## Formalization Notes
None. -/

public section
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Prefix Appearance Modulo $2^{t+1}$ -/

private def rhoStep : Bool × Bool → List (Bool × Bool)
  | (false, false) => [(false, false), (false, true)]
  | (false, true) => [(false, false), (true, false)]
  | (true, false) => [(true, true), (false, true)]
  | (true, true) => [(true, true), (true, false)]

private def rhoIter (p : Bool × Bool) : ℕ → List (Bool × Bool)
  | 0 => [p]
  | n + 1 => (rhoIter p n).flatMap rhoStep

private lemma rhoStep_eq (p : Bool × Bool) :
    rhoStep p = rudinShapiroPairMorphism.wordBlock p := by
  rcases p with ⟨_ | _, _ | _⟩ <;> simp [rhoStep]

private lemma rhoIter_eq (p : Bool × Bool) (t : ℕ) :
    rhoIter p t = rudinShapiroPairMorphism.iterWord p t := by
  induction t with
  | zero => simp [rhoIter]
  | succ t ih =>
    rw [rhoIter, ih, UniformMorphism.iterWord_succ, UniformMorphism.expandWord_def]
    congr 1; funext q; exact rhoStep_eq q

private lemma rsFixedPoint_eq_rhoIter4 (k : ℕ) (hk : k < 16) :
    rudinShapiroPairMorphism.fixedPoint (false, false) k =
      (rhoIter (false, false) 4)[k]'(by rw [rhoIter_eq, UniformMorphism.length_iterWord]; omega) :=
  by
    have hlen : k < (rudinShapiroPairMorphism.iterWord (false, false) 4).length := by
      rw [UniformMorphism.length_iterWord]; omega
    rw [← isProlongable_rudinShapiroPairMorphism.getElem_iterWord le_rfl 4 hlen]
    simp only [rhoIter_eq]

private def sigmaStep : Bool × Bool → List (Bool × Bool)
  | (false, true) => [(false, true), (false, false)]
  | (false, false) => [(false, true), (true, true)]
  | (true, true) => [(true, false), (false, false)]
  | (true, false) => [(true, false), (true, true)]

private def sigmaIter (p : Bool × Bool) : ℕ → List (Bool × Bool)
  | 0 => [p]
  | n + 1 => (sigmaIter p n).flatMap sigmaStep

private lemma sigmaStep_eq (p : Bool × Bool) :
    sigmaStep p = rudinShapiroOddPairMorphism.wordBlock p := by
  rcases p with ⟨_ | _, _ | _⟩ <;> simp [sigmaStep]

private lemma sigmaIter_eq (p : Bool × Bool) (t : ℕ) :
    sigmaIter p t = rudinShapiroOddPairMorphism.iterWord p t := by
  induction t with
  | zero => simp [sigmaIter]
  | succ t ih =>
    rw [sigmaIter, ih, UniformMorphism.iterWord_succ, UniformMorphism.expandWord_def]
    congr 1; funext q; exact sigmaStep_eq q

private lemma rsOddFixedPoint_eq_sigmaIter4 (k : ℕ) (hk : k < 16) :
    rudinShapiroOddPairMorphism.fixedPoint (false, true) k =
      (sigmaIter (false, true) 4)[k]'(by
        rw [sigmaIter_eq, UniformMorphism.length_iterWord]; omega) := by
  have hlen : k < (rudinShapiroOddPairMorphism.iterWord (false, true) 4).length := by
    rw [UniformMorphism.length_iterWord]; omega
  rw [← isProlongable_rudinShapiroOddPairMorphism.getElem_iterWord le_rfl 4 hlen]
  simp only [sigmaIter_eq]

private lemma exists_pair_match_rudinShapiro (m : ℕ) :
    ∃ m₀ < 13, m₀ % 2 = m % 2 ∧
      rudinShapiroPairMorphism.fixedPoint (false, false) m₀ =
        rudinShapiroPairMorphism.fixedPoint (false, false) m ∧
      rudinShapiroPairMorphism.fixedPoint (false, false) (m₀ + 1) =
        rudinShapiroPairMorphism.fixedPoint (false, false) (m + 1) := by
  have hA := rudinShapiroPairMorphism_fixedPoint_even_iff m
  have hB := rudinShapiroPairMorphism_fixedPoint_even_iff (m + 1)
  rcases hA_eq : rudinShapiroPairMorphism.fixedPoint (false, false) m with ⟨a₁, a₂⟩
  rcases hB_eq : rudinShapiroPairMorphism.fixedPoint (false, false) (m + 1) with ⟨b₁, b₂⟩
  rw [hA_eq] at hA
  rw [hB_eq] at hB
  have hwit : ∀ m₀ < 13, m₀ % 2 = m % 2 →
      (rhoIter (false, false) 4)[m₀]? = some (a₁, a₂) →
      (rhoIter (false, false) 4)[m₀ + 1]? = some (b₁, b₂) →
      ∃ m₀ < 13, m₀ % 2 = m % 2 ∧
        rudinShapiroPairMorphism.fixedPoint (false, false) m₀ = (a₁, a₂) ∧
        rudinShapiroPairMorphism.fixedPoint (false, false) (m₀ + 1) = (b₁, b₂) := by
    intro m₀ hm₀ hpar h1 h2
    rw [List.getElem?_eq_getElem (by rw [rhoIter_eq, UniformMorphism.length_iterWord]; omega),
      Option.some.injEq] at h1
    rw [List.getElem?_eq_getElem (by rw [rhoIter_eq, UniformMorphism.length_iterWord]; omega),
      Option.some.injEq] at h2
    exact ⟨m₀, hm₀, hpar, (rsFixedPoint_eq_rhoIter4 m₀ (by omega)).trans h1,
      (rsFixedPoint_eq_rhoIter4 (m₀ + 1) (by omega)).trans h2⟩
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hBm : (m + 1) % 2 = 1 := by omega
    have hAe : a₁ = a₂ := hA.mpr hm
    have hBe : b₁ ≠ b₂ := fun h ↦ by have := hB.mp h; omega
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      first
      | exact absurd rfl hBe
      | exact absurd hAe (by decide)
      | exact hwit 0 (by decide) hm.symm (by decide) (by decide)
      | exact hwit 2 (by decide) hm.symm (by decide) (by decide)
      | exact hwit 6 (by decide) hm.symm (by decide) (by decide)
      | exact hwit 12 (by decide) hm.symm (by decide) (by decide)
  · have hBm : (m + 1) % 2 = 0 := by omega
    have hAe : a₁ ≠ a₂ := fun h ↦ by have := hA.mp h; omega
    have hBe : b₁ = b₂ := hB.mpr hBm
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      first
      | exact absurd rfl hAe
      | exact absurd hBe (by decide)
      | exact hwit 1 (by decide) hm.symm (by decide) (by decide)
      | exact hwit 5 (by decide) hm.symm (by decide) (by decide)
      | exact hwit 3 (by decide) hm.symm (by decide) (by decide)
      | exact hwit 11 (by decide) hm.symm (by decide) (by decide)

private lemma exists_pair_match_rudinShapiroOdd (m : ℕ) :
    ∃ m₀ < 13, m₀ % 2 = m % 2 ∧
      rudinShapiroOddPairMorphism.fixedPoint (false, true) m₀ =
        rudinShapiroOddPairMorphism.fixedPoint (false, true) m ∧
      rudinShapiroOddPairMorphism.fixedPoint (false, true) (m₀ + 1) =
        rudinShapiroOddPairMorphism.fixedPoint (false, true) (m + 1) := by
  have hA := rudinShapiroOddPairMorphism_fixedPoint_odd_iff m
  have hB := rudinShapiroOddPairMorphism_fixedPoint_odd_iff (m + 1)
  rcases hA_eq : rudinShapiroOddPairMorphism.fixedPoint (false, true) m with ⟨a₁, a₂⟩
  rcases hB_eq : rudinShapiroOddPairMorphism.fixedPoint (false, true) (m + 1) with ⟨b₁, b₂⟩
  rw [hA_eq] at hA
  rw [hB_eq] at hB
  have hwit : ∀ m₀ < 13, m₀ % 2 = m % 2 →
      (sigmaIter (false, true) 4)[m₀]? = some (a₁, a₂) →
      (sigmaIter (false, true) 4)[m₀ + 1]? = some (b₁, b₂) →
      ∃ m₀ < 13, m₀ % 2 = m % 2 ∧
        rudinShapiroOddPairMorphism.fixedPoint (false, true) m₀ = (a₁, a₂) ∧
        rudinShapiroOddPairMorphism.fixedPoint (false, true) (m₀ + 1) = (b₁, b₂) := by
    intro m₀ hm₀ hpar h1 h2
    rw [List.getElem?_eq_getElem (by rw [sigmaIter_eq, UniformMorphism.length_iterWord]; omega),
      Option.some.injEq] at h1
    rw [List.getElem?_eq_getElem (by rw [sigmaIter_eq, UniformMorphism.length_iterWord]; omega),
      Option.some.injEq] at h2
    exact ⟨m₀, hm₀, hpar, (rsOddFixedPoint_eq_sigmaIter4 m₀ (by omega)).trans h1,
      (rsOddFixedPoint_eq_sigmaIter4 (m₀ + 1) (by omega)).trans h2⟩
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hBm : (m + 1) % 2 = 1 := by omega
    have hAe : a₁ ≠ a₂ := fun h ↦ by have := hA.mp h; omega
    have hBe : b₁ = b₂ := hB.mpr hBm
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      first
      | exact absurd rfl hAe
      | exact absurd hBe (by decide)
      | exact hwit 0 (by decide) hm.symm (by decide) (by decide)
      | exact hwit 2 (by decide) hm.symm (by decide) (by decide)
      | exact hwit 6 (by decide) hm.symm (by decide) (by decide)
      | exact hwit 12 (by decide) hm.symm (by decide) (by decide)
  · have hBm : (m + 1) % 2 = 0 := by omega
    have hAe : a₁ = a₂ := hA.mpr hm
    have hBe : b₁ ≠ b₂ := fun h ↦ by have := hB.mp h; omega
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      first
      | exact absurd rfl hBe
      | exact absurd hAe (by decide)
      | exact hwit 1 (by decide) hm.symm (by decide) (by decide)
      | exact hwit 5 (by decide) hm.symm (by decide) (by decide)
      | exact hwit 3 (by decide) hm.symm (by decide) (by decide)
      | exact hwit 11 (by decide) hm.symm (by decide) (by decide)

private lemma exists_prefix_occurrence_of_pairMorphism {φ : UniformMorphism 2 (Bool × Bool)}
    {a₀ : Bool × Bool} {u : ℕ → Bool} (hφ : φ.IsProlongable a₀)
    (hu : ∀ n, φ.fixedPoint a₀ n = (u (2 * n), u (2 * n + 1)))
    (hmatch : ∀ m, ∃ m₀ < 13, m₀ % 2 = m % 2 ∧
      φ.fixedPoint a₀ m₀ = φ.fixedPoint a₀ m ∧ φ.fixedPoint a₀ (m₀ + 1) = φ.fixedPoint a₀ (m + 1))
    {t i : ℕ} {w : List Bool} (ht : 1 ≤ t) (hw : w.length ≤ 2 ^ t + 1)
    (hi : InfiniteWord.infSlice u i w.length = w) :
    ∃ j : ℕ, j + w.length ≤ 7 * 2 ^ (t + 1) ∧ j % 2 ^ (t + 1) = i % 2 ^ (t + 1) ∧
      InfiniteWord.infSlice u j w.length = w := by
  let s : ℕ := t - 1
  have hts : s + 1 = t := Nat.sub_add_cancel ht
  let m : ℕ := i / 2 ^ t
  let off : ℕ := i % 2 ^ t
  have hoff_lt : off < 2 ^ t := Nat.mod_lt i (by positivity)
  have hi_eq : i = 2 ^ t * m + off := (Nat.div_add_mod i (2 ^ t)).symm
  obtain ⟨m₀, hm₀_lt, hpar, hA, hB⟩ := hmatch m
  let j : ℕ := 2 ^ t * m₀ + off
  have hfit : off + w.length ≤ 2 * 2 ^ t := by omega
  have hj_bound : j + w.length ≤ 7 * 2 ^ (t + 1) := by
    have : m₀ ≤ 12 := by omega
    rw [pow_succ]; dsimp [j]; nlinarith
  have hj_mod : j % 2 ^ (t + 1) = i % 2 ^ (t + 1) := by
    have hm_eq : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
    have hm₀_eq : m₀ = 2 * (m₀ / 2) + m % 2 := by
      rw [← hpar]; exact (Nat.div_add_mod m₀ 2).symm
    have hr_lt : 2 ^ t * (m % 2) + off < 2 ^ (t + 1) := by
      have hp1 : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
      rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> rw [hm2] <;> omega
    have hi_mod : i % 2 ^ (t + 1) = 2 ^ t * (m % 2) + off := by
      conv_lhs => rw [hi_eq, hm_eq]
      rw [show 2 ^ t * (2 * (m / 2) + m % 2) + off =
        (2 ^ t * (m % 2) + off) + (m / 2) * 2 ^ (t + 1) by rw [pow_succ]; ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    have hj_mod' : j % 2 ^ (t + 1) = 2 ^ t * (m % 2) + off := by
      conv_lhs => rw [show j = 2 ^ t * m₀ + off from rfl, hm₀_eq]
      rw [show 2 ^ t * (2 * (m₀ / 2) + m % 2) + off =
        (2 ^ t * (m % 2) + off) + (m₀ / 2) * 2 ^ (t + 1) by rw [pow_succ]; ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    exact hj_mod'.trans hi_mod.symm
  have htwo_block :
      InfiniteWord.infSlice u (2 ^ t * m₀) (2 * 2 ^ t) =
        InfiniteWord.infSlice u (2 ^ t * m) (2 * 2 ^ t) := by
    rw [show 2 * 2 ^ t = 2 ^ t + 2 ^ t by ring, InfiniteWord.infSlice_add,
      InfiniteWord.infSlice_add, show 2 ^ t * m₀ + 2 ^ t = 2 ^ t * (m₀ + 1) by ring,
      show 2 ^ t * m + 2 ^ t = 2 ^ t * (m + 1) by ring, ← hts,
      infSlice_aligned_of_pairMorphism hφ hu s m₀,
      infSlice_aligned_of_pairMorphism hφ hu s (m₀ + 1),
      infSlice_aligned_of_pairMorphism hφ hu s m,
      infSlice_aligned_of_pairMorphism hφ hu s (m + 1), hA, hB]
  refine ⟨j, hj_bound, hj_mod, ?_⟩
  rw [show j = 2 ^ t * m₀ + off from rfl, ← infSlice_subslice u hfit, htwo_block,
    infSlice_subslice u hfit, ← hi_eq, hi]

/-- If `w` has length at most $2^t + 1$ ($t \ge 1$) and occurs in `TauCeti.rudinShapiro` at
index `i`, then `w` already occurs within the prefix of length $7 \cdot 2^{t+1}$ at an index `j`
congruent to `i` modulo $2^{t+1}$. -/
theorem exists_prefix_occurrence_rudinShapiro {t i : ℕ} {w : List Bool} (ht : 1 ≤ t)
    (hw : w.length ≤ 2 ^ t + 1) (hi : InfiniteWord.infSlice TauCeti.rudinShapiro i w.length = w) :
    ∃ j : ℕ, j + w.length ≤ 7 * 2 ^ (t + 1) ∧ j % 2 ^ (t + 1) = i % 2 ^ (t + 1) ∧
      InfiniteWord.infSlice TauCeti.rudinShapiro j w.length = w :=
  exists_prefix_occurrence_of_pairMorphism isProlongable_rudinShapiroPairMorphism
    rudinShapiroPairMorphism_fixedPoint exists_pair_match_rudinShapiro ht hw hi

/-- Every factor `w` of `TauCeti.rudinShapiro` of length $\le 2^t + 1$ ($t \ge 1$) is an infix of
the prefix of length $7 \cdot 2^{t+1}$. -/
theorem isInfix_prefix_rudinShapiro_of_mem_factors {t : ℕ} {w : List Bool} (ht : 1 ≤ t)
    (hw : w.length ≤ 2 ^ t + 1)
    (hmem : w ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro) :
    w <:+: InfiniteWord.infSlice TauCeti.rudinShapiro 0 (7 * 2 ^ (t + 1)) := by
  obtain ⟨i, hi⟩ := hmem
  obtain ⟨j, hj_le, -, hj_eq⟩ := exists_prefix_occurrence_rudinShapiro ht hw hi
  refine isInfix_of_drop_take_eq (j := j) ?_
  rw [infSlice_subslice TauCeti.rudinShapiro hj_le, zero_add, hj_eq]

/-- If `w` has length at most $2^t + 1$ ($t \ge 1$) and occurs in `rudinShapiroOdd` at index `i`,
then `w` already occurs within the prefix of length $7 \cdot 2^{t+1}$ at an index `j` congruent to
`i` modulo $2^{t+1}$. -/
theorem exists_prefix_occurrence_rudinShapiroOdd {t i : ℕ} {w : List Bool} (ht : 1 ≤ t)
    (hw : w.length ≤ 2 ^ t + 1) (hi : InfiniteWord.infSlice rudinShapiroOdd i w.length = w) :
    ∃ j : ℕ, j + w.length ≤ 7 * 2 ^ (t + 1) ∧ j % 2 ^ (t + 1) = i % 2 ^ (t + 1) ∧
      InfiniteWord.infSlice rudinShapiroOdd j w.length = w :=
  exists_prefix_occurrence_of_pairMorphism isProlongable_rudinShapiroOddPairMorphism
    rudinShapiroOddPairMorphism_fixedPoint exists_pair_match_rudinShapiroOdd ht hw hi

/-- Every factor `w` of `rudinShapiroOdd` of length $\le 2^t + 1$ ($t \ge 1$) is an infix of the
prefix of length $7 \cdot 2^{t+1}$. -/
theorem isInfix_prefix_rudinShapiroOdd_of_mem_factors {t : ℕ} {w : List Bool} (ht : 1 ≤ t)
    (hw : w.length ≤ 2 ^ t + 1)
    (hmem : w ∈ InfiniteWord.oneSidedWordFactors rudinShapiroOdd) :
    w <:+: InfiniteWord.infSlice rudinShapiroOdd 0 (7 * 2 ^ (t + 1)) := by
  obtain ⟨i, hi⟩ := hmem
  obtain ⟨j, hj_le, -, hj_eq⟩ := exists_prefix_occurrence_rudinShapiroOdd ht hw hi
  refine isInfix_of_drop_take_eq (j := j) ?_
  rw [infSlice_subslice rudinShapiroOdd hj_le, zero_add, hj_eq]

/-! ### 2. Unique Position Modulo $2^{t+2}$ and Reversal Duality -/

private lemma eq_of_bne_eq_bne {a b c : Bool} (h : bne a c = bne b c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private def fastBinVal (w : List Bool) : ℕ :=
  w.foldl (fun acc b ↦ 2 * acc + b.toNat) 0

private def rsFastFuel : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n =>
    if n = 0 then false
    else if n % 2 = 0 then rsFastFuel fuel (n / 2)
    else if (n / 2) % 2 = 1 then !rsFastFuel fuel (n / 2)
    else rsFastFuel fuel (n / 2)

private lemma rsFastFuel_eq (fuel : ℕ) :
    ∀ n : ℕ, n < 2 ^ fuel → rsFastFuel fuel n = TauCeti.rudinShapiro n := by
  induction fuel with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; simp [rsFastFuel]
  | succ fuel ih =>
    intro n hn
    rw [rsFastFuel]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [hn0, ↓reduceIte]
      have hdiv_lt : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := pow_succ' 2 fuel
        omega
      by_cases h2 : n % 2 = 0
      · simp only [h2, ↓reduceIte, ih (n / 2) hdiv_lt]
        have hmul : 2 * (n / 2) = n := by omega
        conv_rhs => rw [← hmul]
        rw [rudinShapiro_two_mul]
      · simp only [h2, ↓reduceIte, ih (n / 2) hdiv_lt]
        have hmul : 2 * (n / 2) + 1 = n := by omega
        conv_rhs => rw [← hmul]
        rw [rudinShapiro_two_mul_add_one]

private def rsFast (n : ℕ) : Bool := rsFastFuel 10 n

private lemma rsFast_eq {n : ℕ} (hn : n < 1024) : rsFast n = TauCeti.rudinShapiro n :=
  rsFastFuel_eq 10 n (by simpa using hn)

private def rsSliceVal (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => 2 * rsSliceVal start len + (rsFast (start + len)).toNat

private lemma rsSliceVal_eq {start len : ℕ} (h : start + len ≤ 1024) :
    rsSliceVal start len = fastBinVal (InfiniteWord.infSlice TauCeti.rudinShapiro start len) := by
  induction len with
  | zero => simp [rsSliceVal, fastBinVal]
  | succ len ih =>
    rw [rsSliceVal, ih (by omega), InfiniteWord.infSlice_add, InfiniteWord.infSlice_one,
      fastBinVal, fastBinVal, List.foldl_append, List.foldl_cons, List.foldl_nil,
      rsFast_eq (by omega)]

private def rsSliceRevVal (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => 2 * rsSliceRevVal (start + 1) len + (rsFast start).toNat

private lemma rsSliceRevVal_eq {start len : ℕ} (h : start + len ≤ 1024) :
    rsSliceRevVal start len =
      fastBinVal (InfiniteWord.infSlice TauCeti.rudinShapiro start len).reverse := by
  induction len generalizing start with
  | zero => simp [rsSliceRevVal, fastBinVal]
  | succ len ih =>
    rw [rsSliceRevVal, ih (by omega), show len + 1 = 1 + len by omega,
      InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, List.reverse_append,
      List.reverse_singleton, fastBinVal, fastBinVal, List.foldl_append,
      List.foldl_cons, List.foldl_nil, rsFast_eq (by omega)]

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, d + 1 => allPow2 f lo d && allPow2 f (lo + 2 ^ d) d

private lemma allPow2_eq_true {f : ℕ → Bool} :
    ∀ {d lo j : ℕ}, allPow2 f lo d = true → lo ≤ j → j < lo + 2 ^ d → f j = true
  | 0, lo, j, hall, hlo, hhi => by
    have : j = lo := by omega
    subst this; exact hall
  | d + 1, lo, j, hall, hlo, hhi => by
    rw [allPow2, Bool.and_eq_true] at hall
    have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hj : j < lo + 2 ^ d
    · exact allPow2_eq_true hall.1 hlo hj
    · exact allPow2_eq_true hall.2 (by omega) (by omega)

private def rsAligned9Table : List (ℕ × ℕ) :=
  ([0, 1, 3, 6] : List ℕ).flatMap fun m ↦
    (List.range 8).map fun off ↦
      (rsSliceVal (16 * m + off) 9, (16 * m + off) % 32)

private def rsBaseT3Check : Bool :=
  allPow2 (fun j ↦
    if j < 216 then
      match rsAligned9Table.lookup (rsSliceVal j 9) with
      | none => true
      | some r => j % 32 == r
    else true) 0 8

private lemma rsBaseT3Check_true : rsBaseT3Check = true := by decide

private lemma lookup_ne_none_of_mem {k v : ℕ} :
    ∀ {tbl : List (ℕ × ℕ)}, (k, v) ∈ tbl → tbl.lookup k ≠ none
  | [], h => by simp at h
  | (k', v') :: rest, h => by
    simp only [List.mem_cons] at h
    rw [List.lookup_cons]
    rcases h with heq | hmem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp
    · cases hk : (k == k')
      · exact lookup_ne_none_of_mem hmem
      · simp

private lemma exists_small_fixedPoint_rudinShapiro (p : Bool × Bool) :
    ∃ m₀ ∈ ([0, 1, 3, 6] : List ℕ),
      rudinShapiroPairMorphism.fixedPoint (false, false) m₀ = p := by
  rcases p with ⟨_ | _, _ | _⟩
  · exact ⟨0, by simp, (rsFixedPoint_eq_rhoIter4 0 (by decide)).trans (by decide)⟩
  · exact ⟨1, by simp, (rsFixedPoint_eq_rhoIter4 1 (by decide)).trans (by decide)⟩
  · exact ⟨3, by simp, (rsFixedPoint_eq_rhoIter4 3 (by decide)).trans (by decide)⟩
  · exact ⟨6, by simp, (rsFixedPoint_eq_rhoIter4 6 (by decide)).trans (by decide)⟩

private lemma rudinShapiro_pos_mod_32_of_aligned9 {w : List Bool} {i₁ i₂ : ℕ}
    (hw_len : w.length = 9)
    (halign : ∃ m off : ℕ, off + 9 ≤ 16 ∧
      InfiniteWord.infSlice TauCeti.rudinShapiro (16 * m + off) 9 = w)
    (hi₁ : InfiniteWord.infSlice TauCeti.rudinShapiro i₁ 9 = w)
    (hi₂ : InfiniteWord.infSlice TauCeti.rudinShapiro i₂ 9 = w) :
    i₁ % 32 = i₂ % 32 := by
  obtain ⟨m, off, hoff_le, hmw⟩ := halign
  obtain ⟨m₀, hm₀_mem, hm₀_fp⟩ :=
    exists_small_fixedPoint_rudinShapiro (rudinShapiroPairMorphism.fixedPoint (false, false) m)
  have hm₀_bound : 16 * m₀ + off + 9 ≤ 1024 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₀_mem
    rcases hm₀_mem with rfl | rfl | rfl | rfl <;> omega
  have hw_m₀ : InfiniteWord.infSlice TauCeti.rudinShapiro (16 * m₀ + off) 9 = w := by
    have hblk :
        InfiniteWord.infSlice TauCeti.rudinShapiro (16 * m₀) 16 =
          InfiniteWord.infSlice TauCeti.rudinShapiro (16 * m) 16 := by
      simpa [hm₀_fp] using (infSlice_rudinShapiro_aligned 3 m₀).trans
        (hm₀_fp ▸ (infSlice_rudinShapiro_aligned 3 m).symm)
    rw [← infSlice_subslice TauCeti.rudinShapiro hoff_le, hblk,
      infSlice_subslice TauCeti.rudinShapiro hoff_le, hmw]
  have hmem_tbl : (fastBinVal w, (16 * m₀ + off) % 32) ∈ rsAligned9Table := by
    rw [← hw_m₀, ← rsSliceVal_eq hm₀_bound, rsAligned9Table, List.mem_flatMap]
    exact ⟨m₀, hm₀_mem, List.mem_map.mpr ⟨off, List.mem_range.mpr (by omega), rfl⟩⟩
  have hne_none := lookup_ne_none_of_mem hmem_tbl
  rcases hlook : rsAligned9Table.lookup (fastBinVal w) with _ | r
  · exact absurd hlook hne_none
  · have hpin : ∀ i : ℕ, InfiniteWord.infSlice TauCeti.rudinShapiro i 9 = w → i % 32 = r := by
      intro i hi
      obtain ⟨j, hj_le, hj_mod, hj_eq⟩ :=
        exists_prefix_occurrence_rudinShapiro (t := 4) (by decide) (by rw [hw_len]; decide)
          (by simpa [hw_len] using hi)
      rw [hw_len] at hj_le hj_eq
      have hj_lt : j < 216 := by omega
      have hall := allPow2_eq_true rsBaseT3Check_true (Nat.zero_le j) (by omega)
      simp only [hj_lt, ↓reduceIte] at hall
      have hj_val : rsSliceVal j 9 = fastBinVal w := by
        rw [rsSliceVal_eq (by omega), hj_eq]
      rw [hj_val, hlook] at hall
      have hj_r : j % 32 = r := beq_iff_eq.mp hall
      simpa using hj_mod.symm.trans hj_r
    exact (hpin i₁ hi₁).trans (hpin i₂ hi₂).symm

/-- For $t \ge 3$, if `w` has length at least $2^t + 1$ and occurs inside some $2^{t+1}$-aligned
block of `TauCeti.rudinShapiro`, then all occurrences of `w` in `TauCeti.rudinShapiro` share the
same starting index modulo $2^{t+2}$. -/
theorem rudinShapiro_pos_mod_eq_of_aligned_subword {t i₁ i₂ : ℕ} {w : List Bool} (ht : 3 ≤ t)
    (hw_lo : 2 ^ t + 1 ≤ w.length)
    (halign : ∃ m off : ℕ, off + w.length ≤ 2 ^ (t + 1) ∧
      InfiniteWord.infSlice TauCeti.rudinShapiro (2 ^ (t + 1) * m + off) w.length = w)
    (hi₁ : InfiniteWord.infSlice TauCeti.rudinShapiro i₁ w.length = w)
    (hi₂ : InfiniteWord.infSlice TauCeti.rudinShapiro i₂ w.length = w) :
    i₁ % 2 ^ (t + 2) = i₂ % 2 ^ (t + 2) := by
  induction t, ht using Nat.le_induction generalizing w i₁ i₂ with
  | base =>
    obtain ⟨m, off, hoff_le, hmw⟩ := halign
    have hw9 : 9 ≤ w.length := by simpa using hw_lo
    let w₉ := w.take 9
    have hw₉_len : w₉.length = 9 := List.length_take_of_le hw9
    have hslice9 : ∀ idx, InfiniteWord.infSlice TauCeti.rudinShapiro idx w.length = w →
        InfiniteWord.infSlice TauCeti.rudinShapiro idx 9 = w₉ := fun idx hidx ↦ by
      rw [show w₉ = (InfiniteWord.infSlice TauCeti.rudinShapiro idx w.length).take 9 by
        rw [hidx], InfiniteWord.infSlice_take, Nat.min_eq_left hw9]
    exact rudinShapiro_pos_mod_32_of_aligned9 hw₉_len
      ⟨m, off, by omega, hslice9 (16 * m + off) (by simpa using hmw)⟩
      (hslice9 i₁ hi₁) (hslice9 i₂ hi₂)
  | succ s hs ih =>
    obtain ⟨n, off, hoff_le, hnw⟩ := halign
    have hpow_pos : 0 < 2 ^ (s + 1) := by positivity
    have hoff_lt : off < 2 ^ (s + 1) := by
      have : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := pow_succ' 2 (s + 1)
      omega
    have hcross : 2 ^ (s + 1) < off + w.length := by
      have : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := pow_succ' 2 (s + 1)
      omega
    let lenU : ℕ := 2 ^ (s + 1) - off
    let lenV : ℕ := w.length - lenU
    let u := w.take lenU
    let v := w.drop lenU
    have hlenU : u.length = lenU := List.length_take_of_le (by omega)
    have hlenV : v.length = lenV := List.length_drop
    have hsum_len : lenU + lenV = w.length := Nat.add_sub_of_le (by omega)
    let i₀ : ℕ := 2 ^ (s + 2) * n + off
    have htakeU : ∀ idx, InfiniteWord.infSlice TauCeti.rudinShapiro idx w.length = w →
        InfiniteWord.infSlice TauCeti.rudinShapiro idx u.length = u := fun idx hidx ↦ by
      rw [hlenU, show u = (InfiniteWord.infSlice TauCeti.rudinShapiro idx w.length).take lenU by
        rw [hidx], InfiniteWord.infSlice_take, Nat.min_eq_left (by omega)]
    have hdropV : ∀ idx, InfiniteWord.infSlice TauCeti.rudinShapiro idx w.length = w →
        InfiniteWord.infSlice TauCeti.rudinShapiro (idx + lenU) v.length = v := fun idx hidx ↦ by
      rw [hlenV, show v = (InfiniteWord.infSlice TauCeti.rudinShapiro idx w.length).drop lenU by
        rw [hidx], InfiniteWord.infSlice_drop]
    have hu_align : ∃ m' off' : ℕ, off' + u.length ≤ 2 ^ (s + 1) ∧
        InfiniteWord.infSlice TauCeti.rudinShapiro (2 ^ (s + 1) * m' + off') u.length = u := by
      refine ⟨2 * n, off, by rw [hlenU]; omega, ?_⟩
      rw [show 2 ^ (s + 1) * (2 * n) + off = i₀ by dsimp [i₀]; rw [pow_succ' 2 (s + 1)]; ring]
      exact htakeU i₀ hnw
    have hv_align : ∃ m' off' : ℕ, off' + v.length ≤ 2 ^ (s + 1) ∧
        InfiniteWord.infSlice TauCeti.rudinShapiro (2 ^ (s + 1) * m' + off') v.length = v := by
      refine ⟨2 * n + 1, 0, ?_, ?_⟩
      · rw [hlenV, zero_add]
        have : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := pow_succ' 2 (s + 1)
        omega
      · have hidx_eq : 2 ^ (s + 1) * (2 * n + 1) + 0 = i₀ + lenU := by
          dsimp [i₀, lenU]
          have h2 : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := pow_succ' 2 (s + 1)
          have hmul : 2 ^ (s + 1) * (2 * n + 1) = 2 ^ (s + 2) * n + 2 ^ (s + 1) := by
            rw [h2]; ring
          omega
        rw [hidx_eq]
        exact hdropV i₀ hnw
    have hpin : ∀ idx, InfiniteWord.infSlice TauCeti.rudinShapiro idx w.length = w →
        idx % 2 ^ (s + 3) = i₀ % 2 ^ (s + 3) := by
      intro idx hidx
      have hmod_half : idx % 2 ^ (s + 2) = i₀ % 2 ^ (s + 2) := by
        have hor : 2 ^ s + 1 ≤ lenU ∨ 2 ^ s + 1 ≤ lenV := by
          have : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
          omega
        rcases hor with hU_big | hV_big
        · exact ih (hlenU ▸ hU_big) hu_align (htakeU idx hidx) (htakeU i₀ hnw)
        · have hv_mod := ih (hlenV ▸ hV_big) hv_align (hdropV idx hidx) (hdropV i₀ hnw)
          have hmeq : idx + lenU ≡ i₀ + lenU [MOD 2 ^ (s + 2)] := hv_mod
          exact Nat.ModEq.add_right_cancel' lenU hmeq
      have hoff_lt2 : off < 2 ^ (s + 2) := hoff_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two
        (Nat.lt_succ_self (s + 1)))
      have hi₀_mod : i₀ % 2 ^ (s + 2) = off := by
        dsimp [i₀]; rw [mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hoff_lt2]
      let m : ℕ := idx / 2 ^ (s + 2)
      have hidx_eq : idx = 2 ^ (s + 2) * m + off := by
        have hdiv := Nat.div_add_mod idx (2 ^ (s + 2))
        rw [hmod_half, hi₀_mod] at hdiv; exact hdiv.symm
      have hbit1 :
          TauCeti.rudinShapiro (2 ^ (s + 2) * m + (2 ^ (s + 1) - 1)) =
            TauCeti.rudinShapiro (2 ^ (s + 2) * n + (2 ^ (s + 1) - 1)) := by
        have hk : lenU - 1 < w.length := by omega
        have h1 := congrArg (·[lenU - 1]?) (hidx.trans hnw.symm)
        rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem?_eq_getElem (by simp [hk]),
          InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice, Option.some.injEq] at h1
        have ha : idx + (lenU - 1) = 2 ^ (s + 2) * m + (2 ^ (s + 1) - 1) := by
          rw [hidx_eq]; dsimp [lenU]; omega
        have hb : 2 ^ (s + 1 + 1) * n + off + (lenU - 1) =
            2 ^ (s + 2) * n + (2 ^ (s + 1) - 1) := by
          change 2 ^ (s + 2) * n + off + (lenU - 1) = 2 ^ (s + 2) * n + (2 ^ (s + 1) - 1)
          dsimp [lenU]; omega
        rw [ha, hb] at h1
        exact h1
      have hbit2 :
          TauCeti.rudinShapiro (2 ^ (s + 2) * m + 2 ^ (s + 1)) =
            TauCeti.rudinShapiro (2 ^ (s + 2) * n + 2 ^ (s + 1)) := by
        have hk : lenU < w.length := by omega
        have h2 := congrArg (·[lenU]?) (hidx.trans hnw.symm)
        rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem?_eq_getElem (by simp [hk]),
          InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice, Option.some.injEq] at h2
        have ha : idx + lenU = 2 ^ (s + 2) * m + 2 ^ (s + 1) := by
          rw [hidx_eq]; dsimp [lenU]; omega
        have hb : 2 ^ (s + 1 + 1) * n + off + lenU = 2 ^ (s + 2) * n + 2 ^ (s + 1) := by
          change 2 ^ (s + 2) * n + off + lenU = 2 ^ (s + 2) * n + 2 ^ (s + 1)
          dsimp [lenU]; omega
        rw [ha, hb] at h2
        exact h2
      have hl1_lt : 2 ^ (s + 1) - 1 < 2 ^ (s + 2) := by
        have : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := pow_succ' 2 (s + 1); omega
      have hl1_half : 2 ^ (s + 1) - 1 < 2 ^ ((s + 2) - 1) := by simp
      rw [rudinShapiro_two_pow_mul_add (by omega) hl1_lt m,
        rudinShapiro_two_pow_mul_add (by omega) hl1_lt n] at hbit1
      simp only [hl1_half, ↓reduceIte] at hbit1
      have hrm : TauCeti.rudinShapiro m = TauCeti.rudinShapiro n := eq_of_bne_eq_bne hbit1
      have hl2_lt : 2 ^ (s + 1) < 2 ^ (s + 2) :=
        Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self (s + 1))
      have hl2_half : ¬ 2 ^ (s + 1) < 2 ^ ((s + 2) - 1) := by simp
      rw [rudinShapiro_two_pow_mul_add (by omega) hl2_lt m,
        rudinShapiro_two_pow_mul_add (by omega) hl2_lt n] at hbit2
      simp only [hl2_half, ↓reduceIte] at hbit2
      have hsm : rudinShapiroOdd m = rudinShapiroOdd n := eq_of_bne_eq_bne hbit2
      rw [rudinShapiroOdd_def, rudinShapiroOdd_def, rudinShapiro_two_mul_add_one,
        rudinShapiro_two_mul_add_one, hrm] at hsm
      have hpar_mn : m % 2 = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;>
          rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2 <;>
          cases TauCeti.rudinShapiro n <;> simp_all
      have hm_eq : m = 2 * (m / 2) + n % 2 := by
        rw [← hpar_mn]; exact (Nat.div_add_mod m 2).symm
      have hn_eq : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      rw [hidx_eq, show i₀ = 2 ^ (s + 2) * n + off from rfl]
      conv_lhs => rw [hm_eq]
      conv_rhs => rw [hn_eq]
      rw [show 2 ^ (s + 2) * (2 * (m / 2) + n % 2) + off =
          (2 ^ (s + 2) * (n % 2) + off) + (m / 2) * 2 ^ (s + 3) by rw [pow_succ]; ring,
        show 2 ^ (s + 2) * (2 * (n / 2) + n % 2) + off =
          (2 ^ (s + 2) * (n % 2) + off) + (n / 2) * 2 ^ (s + 3) by rw [pow_succ]; ring,
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
    exact (hpin i₁ hi₁).trans (hpin i₂ hi₂).symm

private lemma reverse_drop_take_eq {α : Type*} {P Q : List α} {N i L : ℕ} (hrev : P = Q.reverse)
    (hQ : Q.length = N) (hi : i + L ≤ N) :
    ((P.drop i).take L).reverse = (Q.drop (N - i - L)).take L := by
  subst hrev; subst hQ
  refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
  simp only [List.length_reverse, List.length_take, List.length_drop] at hk₁ hk₂
  have hk_lt : k < L := by omega
  rw [List.getElem_reverse, List.getElem_take, List.getElem_drop, List.getElem_reverse,
    List.getElem_take, List.getElem_drop]
  congr 1
  have hlen : ((Q.reverse.drop i).take L).length = L := by simp; omega
  omega

private lemma infSlice_rudinShapiroOdd_prefix_eq_reverse (T : ℕ) :
    InfiniteWord.infSlice rudinShapiroOdd 0 (2 ^ (T + 1)) =
      (InfiniteWord.infSlice TauCeti.rudinShapiro
        (2 ^ (T + 1) * (if T % 2 = 1 then 1 else 3)) (2 ^ (T + 1))).reverse := by
  rw [infSlice_rudinShapiroOdd_zero_two_pow_succ,
    rudinShapiroOddPairMorphism_iterWord_eq_reverse, infSlice_rudinShapiro_aligned]
  rcases Nat.mod_two_eq_zero_or_one T with hT | hT
  · have hfp3 : rudinShapiroPairMorphism.fixedPoint (false, false) 3 = (true, false) :=
      (rsFixedPoint_eq_rhoIter4 3 (by decide)).trans (by decide)
    simp [hT, hfp3]
  · have hfp1 : rudinShapiroPairMorphism.fixedPoint (false, false) 1 = (false, true) :=
      (rsFixedPoint_eq_rhoIter4 1 (by decide)).trans (by decide)
    simp [hT, hfp1]

private lemma infSlice_rudinShapiro_prefix_eq_reverse_odd (T : ℕ) :
    InfiniteWord.infSlice TauCeti.rudinShapiro 0 (2 ^ (T + 1)) =
      (InfiniteWord.infSlice rudinShapiroOdd
        (2 ^ (T + 1) * (if T % 2 = 1 then 3 else 1)) (2 ^ (T + 1))).reverse := by
  have hrev := congrArg List.reverse
    (rudinShapiroOddPairMorphism_iterWord_eq_reverse T
      (if T % 2 = 1 then (true, true) else (false, false)))
  rw [List.reverse_reverse] at hrev
  rw [infSlice_rudinShapiro_zero_two_pow_succ, infSlice_rudinShapiroOdd_aligned]
  rcases Nat.mod_two_eq_zero_or_one T with hT | hT
  · have hfp1 : rudinShapiroOddPairMorphism.fixedPoint (false, true) 1 = (false, false) :=
      (rsOddFixedPoint_eq_sigmaIter4 1 (by decide)).trans (by decide)
    simpa [hT, hfp1] using hrev.symm
  · have hfp3 : rudinShapiroOddPairMorphism.fixedPoint (false, true) 3 = (true, true) :=
      (rsOddFixedPoint_eq_sigmaIter4 3 (by decide)).trans (by decide)
    simpa [hT, hfp3] using hrev.symm

/-- Reversal duality of subwords: `w` is a finite factor of `TauCeti.rudinShapiro` if and only if
`w.reverse` is a finite factor of `rudinShapiroOdd`. -/
theorem mem_factors_rudinShapiro_iff_reverse_mem_rudinShapiroOdd {w : List Bool} :
    w ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro ↔
      w.reverse ∈ InfiniteWord.oneSidedWordFactors rudinShapiroOdd := by
  constructor
  · rintro ⟨i, hi⟩
    let T : ℕ := i + w.length
    have hle : i + w.length ≤ 2 ^ (T + 1) :=
      (Nat.lt_two_pow_self (n := T)).le.trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ T))
    let M : ℕ := if T % 2 = 1 then 3 else 1
    refine ⟨2 ^ (T + 1) * M + (2 ^ (T + 1) - i - w.length), ?_⟩
    rw [List.length_reverse,
      ← infSlice_subslice rudinShapiroOdd (L := 2 ^ (T + 1)) (by omega)]
    dsimp [M]
    rw [← reverse_drop_take_eq (infSlice_rudinShapiro_prefix_eq_reverse_odd T)
        (InfiniteWord.length_infSlice ..) hle,
      infSlice_subslice TauCeti.rudinShapiro hle, zero_add, hi]
  · rintro ⟨i, hi⟩
    let T : ℕ := i + w.length
    have hle : i + w.length ≤ 2 ^ (T + 1) :=
      (Nat.lt_two_pow_self (n := T)).le.trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ T))
    let M : ℕ := if T % 2 = 1 then 1 else 3
    refine ⟨2 ^ (T + 1) * M + (2 ^ (T + 1) - i - w.length), ?_⟩
    have hi' : InfiniteWord.infSlice rudinShapiroOdd i w.length = w.reverse := by
      simpa using hi
    rw [← infSlice_subslice TauCeti.rudinShapiro (L := 2 ^ (T + 1)) (by omega)]
    dsimp [M]
    rw [← reverse_drop_take_eq (infSlice_rudinShapiroOdd_prefix_eq_reverse T)
        (InfiniteWord.length_infSlice ..) hle,
      infSlice_subslice rudinShapiroOdd hle, zero_add, hi', List.reverse_reverse]

/-- For $t \ge 3$, if `w` has length at least $2^t + 1$ and occurs inside some $2^{t+1}$-aligned
block of `rudinShapiroOdd`, then all occurrences of `w` in `rudinShapiroOdd` share the same
starting index modulo $2^{t+2}$. -/
theorem rudinShapiroOdd_pos_mod_eq_of_aligned_subword {t i₁ i₂ : ℕ} {w : List Bool} (ht : 3 ≤ t)
    (hw_lo : 2 ^ t + 1 ≤ w.length)
    (halign : ∃ m off : ℕ, off + w.length ≤ 2 ^ (t + 1) ∧
      InfiniteWord.infSlice rudinShapiroOdd (2 ^ (t + 1) * m + off) w.length = w)
    (hi₁ : InfiniteWord.infSlice rudinShapiroOdd i₁ w.length = w)
    (hi₂ : InfiniteWord.infSlice rudinShapiroOdd i₂ w.length = w) :
    i₁ % 2 ^ (t + 2) = i₂ % 2 ^ (t + 2) := by
  obtain ⟨m, off, hoff_le, hmw⟩ := halign
  have halign_rev : ∃ m' off' : ℕ, off' + w.reverse.length ≤ 2 ^ (t + 1) ∧
      InfiniteWord.infSlice TauCeti.rudinShapiro (2 ^ (t + 1) * m' + off') w.reverse.length =
        w.reverse := by
    let p := rudinShapiroOddPairMorphism.fixedPoint (false, true) m
    let p' : Bool × Bool := if t % 2 = 1 then (!p.2, !p.1) else (p.2, p.1)
    obtain ⟨m', -, hm'_fp⟩ := exists_small_fixedPoint_rudinShapiro p'
    refine ⟨m', 2 ^ (t + 1) - off - w.length, by simp; omega, ?_⟩
    have hblk :
        InfiniteWord.infSlice rudinShapiroOdd (2 ^ (t + 1) * m) (2 ^ (t + 1)) =
          (InfiniteWord.infSlice TauCeti.rudinShapiro (2 ^ (t + 1) * m') (2 ^ (t + 1))).reverse :=
      by
        rw [infSlice_rudinShapiroOdd_aligned, infSlice_rudinShapiro_aligned, hm'_fp]
        exact rudinShapiroOddPairMorphism_iterWord_eq_reverse t p
    rw [List.length_reverse, ← infSlice_subslice TauCeti.rudinShapiro (L := 2 ^ (t + 1)) (by omega),
      ← reverse_drop_take_eq hblk (InfiniteWord.length_infSlice ..) hoff_le,
      infSlice_subslice rudinShapiroOdd hoff_le, hmw]
  let T : ℕ := max (t + 1) (i₁ + i₂ + w.length)
  let N : ℕ := 2 ^ (T + 1)
  let M : ℕ := if T % 2 = 1 then 1 else 3
  have hi₁_le : i₁ + w.length ≤ N := by
    have : i₁ + w.length ≤ T := by omega
    exact this.trans ((Nat.lt_two_pow_self (n := T)).le.trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ T)))
  have hi₂_le : i₂ + w.length ≤ N := by
    have : i₂ + w.length ≤ T := by omega
    exact this.trans ((Nat.lt_two_pow_self (n := T)).le.trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ T)))
  have hrev_occ : ∀ idx (hle : idx + w.length ≤ N),
      InfiniteWord.infSlice rudinShapiroOdd idx w.length = w →
        InfiniteWord.infSlice TauCeti.rudinShapiro (N * M + (N - idx - w.length))
          w.reverse.length = w.reverse := by
    intro idx hle hidx
    rw [List.length_reverse, ← infSlice_subslice TauCeti.rudinShapiro (L := N) (by omega)]
    dsimp [N, M]
    rw [← reverse_drop_take_eq (infSlice_rudinShapiroOdd_prefix_eq_reverse T)
        (InfiniteWord.length_infSlice ..) hle,
      infSlice_subslice rudinShapiroOdd hle, zero_add, hidx]
  have hmod_rev := rudinShapiro_pos_mod_eq_of_aligned_subword ht (by simpa using hw_lo) halign_rev
    (hrev_occ i₁ hi₁_le hi₁) (hrev_occ i₂ hi₂_le hi₂)
  have hdvd : 2 ^ (t + 2) ∣ N := Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have h1 : (N * M + (N - i₁ - w.length) + (i₁ + w.length)) % 2 ^ (t + 2) =
      (N * M + (N - i₂ - w.length) + (i₁ + w.length)) % 2 ^ (t + 2) :=
    Nat.ModEq.add_right (i₁ + w.length) hmod_rev
  have hlhs : N * M + (N - i₁ - w.length) + (i₁ + w.length) = 2 ^ (t + 2) * (q * (M + 1)) := by
    have : N - i₁ - w.length + (i₁ + w.length) = N := by omega
    calc N * M + (N - i₁ - w.length) + (i₁ + w.length)
        = N * M + (N - i₁ - w.length + (i₁ + w.length)) := by ring
      _ = N * (M + 1) := by rw [this]; ring
      _ = 2 ^ (t + 2) * (q * (M + 1)) := by rw [hq]; ring
  rw [hlhs, Nat.mul_mod_right] at h1
  have hsum2 : (N * M + (N - i₂ - w.length) + (i₂ + w.length)) % 2 ^ (t + 2) = 0 := by
    have : N - i₂ - w.length + (i₂ + w.length) = N := by omega
    have hrhs : N * M + (N - i₂ - w.length) + (i₂ + w.length) = 2 ^ (t + 2) * (q * (M + 1)) := by
      calc N * M + (N - i₂ - w.length) + (i₂ + w.length)
          = N * M + (N - i₂ - w.length + (i₂ + w.length)) := by ring
        _ = N * (M + 1) := by rw [this]; ring
        _ = 2 ^ (t + 2) * (q * (M + 1)) := by rw [hq]; ring
    rw [hrhs, Nat.mul_mod_right]
  have hcong : (N * M + (N - i₂ - w.length) + w.length) + i₁ ≡
      (N * M + (N - i₂ - w.length) + w.length) + i₂ [MOD 2 ^ (t + 2)] := by
    change ((N * M + (N - i₂ - w.length) + w.length) + i₁) % 2 ^ (t + 2) =
      ((N * M + (N - i₂ - w.length) + w.length) + i₂) % 2 ^ (t + 2)
    rw [show (N * M + (N - i₂ - w.length) + w.length) + i₁ =
        N * M + (N - i₂ - w.length) + (i₁ + w.length) by ring,
      show (N * M + (N - i₂ - w.length) + w.length) + i₂ =
        N * M + (N - i₂ - w.length) + (i₂ + w.length) by ring, ← h1, hsum2]
  exact Nat.ModEq.add_left_cancel' _ hcong

/-- Reversal position congruence: for $t \ge 3$, if `w` has length $\ge 2^t + 1$, occurs inside a
$2^{t+1}$-aligned block of `TauCeti.rudinShapiro`, occurs at `n` in `TauCeti.rudinShapiro`, and
`w.reverse` occurs at `m` in `rudinShapiroOdd`, then `(n + m + w.length) % 2 ^ (t + 2) = 0`. -/
theorem rudinShapiro_add_pos_reverse_mod_eq_zero {t n m : ℕ} {w : List Bool} (ht : 3 ≤ t)
    (hw_lo : 2 ^ t + 1 ≤ w.length)
    (halign : ∃ b off : ℕ, off + w.length ≤ 2 ^ (t + 1) ∧
      InfiniteWord.infSlice TauCeti.rudinShapiro (2 ^ (t + 1) * b + off) w.length = w)
    (hn : InfiniteWord.infSlice TauCeti.rudinShapiro n w.length = w)
    (hm : InfiniteWord.infSlice rudinShapiroOdd m w.length = w.reverse) :
    (n + m + w.length) % 2 ^ (t + 2) = 0 := by
  let T : ℕ := max (t + 1) (m + w.length)
  let N : ℕ := 2 ^ (T + 1)
  let M : ℕ := if T % 2 = 1 then 1 else 3
  have hm_le : m + w.length ≤ N := by
    have : m + w.length ≤ T := le_max_right _ _
    exact this.trans ((Nat.lt_two_pow_self (n := T)).le.trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ T)))
  have hw_lift :
      InfiniteWord.infSlice TauCeti.rudinShapiro (N * M + (N - m - w.length)) w.length = w := by
    rw [← infSlice_subslice TauCeti.rudinShapiro (L := N) (by omega)]
    dsimp [N, M]
    rw [← reverse_drop_take_eq (infSlice_rudinShapiroOdd_prefix_eq_reverse T)
        (InfiniteWord.length_infSlice ..) hm_le,
      infSlice_subslice rudinShapiroOdd hm_le, zero_add, hm, List.reverse_reverse]
  have hmod := rudinShapiro_pos_mod_eq_of_aligned_subword ht hw_lo halign hn hw_lift
  have hadd : (n + (m + w.length)) % 2 ^ (t + 2) =
      (N * M + (N - m - w.length) + (m + w.length)) % 2 ^ (t + 2) :=
    Nat.ModEq.add_right (m + w.length) hmod
  obtain ⟨q, hq⟩ := (Nat.pow_dvd_pow 2 (by omega) : 2 ^ (t + 2) ∣ N)
  have hrhs : N * M + (N - m - w.length) + (m + w.length) = 2 ^ (t + 2) * (q * (M + 1)) := by
    have : N - m - w.length + (m + w.length) = N := by omega
    calc N * M + (N - m - w.length) + (m + w.length)
        = N * M + (N - m - w.length + (m + w.length)) := by ring
      _ = N * (M + 1) := by rw [this]; ring
      _ = 2 ^ (t + 2) * (q * (M + 1)) := by dsimp [N]; rw [hq]; ring
  rw [add_assoc, hadd, hrhs, Nat.mul_mod_right]

/-! ### 3. Common Subwords of $\mathbf{r}$ and $\mathbf{s}$ -/

/-- A binary word `w` is a common factor of `TauCeti.rudinShapiro` and `rudinShapiroOdd` if and
only if both `w` and `w.reverse` are factors of `TauCeti.rudinShapiro`. -/
theorem mem_common_factors_rudinShapiro_iff {w : List Bool} :
    (w ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro ∧
        w ∈ InfiniteWord.oneSidedWordFactors rudinShapiroOdd) ↔
      (w ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro ∧
        w.reverse ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro) := by
  refine and_congr_right fun _ ↦ ?_
  simpa using (mem_factors_rudinShapiro_iff_reverse_mem_rudinShapiroOdd (w := w.reverse)).symm

private inductive BitTrie where
  | leaf : List ℕ → BitTrie
  | node : BitTrie → BitTrie → BitTrie

private def BitTrie.empty : ℕ → BitTrie
  | 0 => .leaf []
  | d + 1 => .node (.empty d) (.empty d)

private def BitTrie.insert : ℕ → ℕ → BitTrie → BitTrie
  | 0, x, .leaf xs => .leaf (x :: xs)
  | _, _, .leaf xs => .leaf xs
  | 0, _, .node l r => .node l r
  | d + 1, x, .node l r =>
    if (x / 2 ^ d) % 2 = 0 then .node (l.insert d x) r else .node l (r.insert d x)

private def BitTrie.mem : ℕ → ℕ → BitTrie → Bool
  | 0, x, .leaf xs => xs.contains x
  | _, _, .leaf _ => false
  | 0, _, .node _ _ => false
  | d + 1, x, .node l r =>
    if (x / 2 ^ d) % 2 = 0 then l.mem d x else r.mem d x

private def BitTrie.WellFormed : ℕ → BitTrie → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.WellFormed d ∧ r.WellFormed d
  | _, _ => False

private lemma BitTrie.wellFormed_empty (d : ℕ) : (BitTrie.empty d).WellFormed d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private lemma BitTrie.wellFormed_insert {d x : ℕ} {t : BitTrie} (ht : t.WellFormed d) :
    (t.insert d x).WellFormed d := by
  induction d generalizing t with
  | zero => cases t <;> simp_all [BitTrie.WellFormed, BitTrie.insert]
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      rcases ht with ⟨hl, hr⟩
      simp only [BitTrie.insert]
      split_ifs
      · exact ⟨ih hl, hr⟩
      · exact ⟨hl, ih hr⟩

private lemma BitTrie.mem_insert_self {d x : ℕ} {t : BitTrie} (ht : t.WellFormed d) :
    (t.insert d x).mem d x = true := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf xs => simp [BitTrie.insert, BitTrie.mem]
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      rcases ht with ⟨hl, hr⟩
      simp only [BitTrie.insert]
      split_ifs with h
      · simp only [BitTrie.mem, h, ↓reduceIte]; exact ih hl
      · simp only [BitTrie.mem, h, ↓reduceIte]; exact ih hr

private def BitTrie.merge : BitTrie → BitTrie → BitTrie
  | .leaf xs, .leaf ys => .leaf (xs ++ ys)
  | .node l₁ r₁, .node l₂ r₂ => .node (l₁.merge l₂) (r₁.merge r₂)
  | t₁, _ => t₁

private lemma BitTrie.wellFormed_merge {d : ℕ} {t₁ t₂ : BitTrie}
    (h₁ : t₁.WellFormed d) (h₂ : t₂.WellFormed d) : (t₁.merge t₂).WellFormed d := by
  induction d generalizing t₁ t₂ with
  | zero => cases t₁ <;> cases t₂ <;> simp_all [BitTrie.WellFormed, BitTrie.merge]
  | succ d ih =>
    cases t₁ with
    | leaf _ => cases h₁
    | node l₁ r₁ =>
      cases t₂ with
      | leaf _ => cases h₂
      | node l₂ r₂ => exact ⟨ih h₁.1 h₂.1, ih h₁.2 h₂.2⟩

private lemma BitTrie.mem_merge_eq {d y : ℕ} {t₁ t₂ : BitTrie}
    (h₁ : t₁.WellFormed d) (h₂ : t₂.WellFormed d) :
    (t₁.merge t₂).mem d y = (t₁.mem d y || t₂.mem d y) := by
  induction d generalizing t₁ t₂ with
  | zero =>
    cases t₁ with
    | leaf xs =>
      cases t₂ with
      | leaf ys => simp [BitTrie.merge, BitTrie.mem]
      | node _ _ => cases h₂
    | node _ _ => cases h₁
  | succ d ih =>
    cases t₁ with
    | leaf _ => cases h₁
    | node l₁ r₁ =>
      cases t₂ with
      | leaf _ => cases h₂
      | node l₂ r₂ =>
        rcases h₁ with ⟨hl₁, hr₁⟩
        rcases h₂ with ⟨hl₂, hr₂⟩
        simp only [BitTrie.merge, BitTrie.mem]
        split_ifs
        · exact ih hl₁ hl₂
        · exact ih hr₁ hr₂

private def BitTrie.ofPow2 (d bound : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → BitTrie
  | lo, 0 => if lo < bound then (BitTrie.empty d).insert d (f lo) else BitTrie.empty d
  | lo, k + 1 => (BitTrie.ofPow2 d bound f lo k).merge (BitTrie.ofPow2 d bound f (lo + 2 ^ k) k)

private lemma BitTrie.wellFormed_ofPow2 (d bound : ℕ) (f : ℕ → ℕ) :
    ∀ (k lo : ℕ), (BitTrie.ofPow2 d bound f lo k).WellFormed d
  | 0, lo => by
    rw [BitTrie.ofPow2]
    split_ifs
    · exact BitTrie.wellFormed_insert (BitTrie.wellFormed_empty d)
    · exact BitTrie.wellFormed_empty d
  | k + 1, lo =>
    BitTrie.wellFormed_merge (BitTrie.wellFormed_ofPow2 d bound f k lo)
      (BitTrie.wellFormed_ofPow2 d bound f k (lo + 2 ^ k))

private lemma BitTrie.mem_ofPow2 (d bound : ℕ) (f : ℕ → ℕ) :
    ∀ (k lo j : ℕ), lo ≤ j → j < lo + 2 ^ k → j < bound →
      (BitTrie.ofPow2 d bound f lo k).mem d (f j) = true
  | 0, lo, j, hlo, hhi, hb => by
    have : j = lo := by omega
    subst this
    simp only [BitTrie.ofPow2, hb, ↓reduceIte]
    exact BitTrie.mem_insert_self (BitTrie.wellFormed_empty d)
  | k + 1, lo, j, hlo, hhi, hb => by
    rw [BitTrie.ofPow2, BitTrie.mem_merge_eq (BitTrie.wellFormed_ofPow2 d bound f k lo)
      (BitTrie.wellFormed_ofPow2 d bound f k (lo + 2 ^ k))]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    by_cases hj : j < lo + 2 ^ k
    · rw [BitTrie.mem_ofPow2 d bound f k lo j hlo hj hb]; rfl
    · rw [BitTrie.mem_ofPow2 d bound f k (lo + 2 ^ k) j (by omega) (by omega) hb, Bool.or_true]

private def rsFwd15Trie : BitTrie :=
  BitTrie.ofPow2 6 210 (fun j ↦ rsSliceVal j 15) 0 8

private def rsNoCommon15Check : Bool :=
  allPow2 (fun j ↦ if j < 210 then !(rsFwd15Trie.mem 6 (rsSliceRevVal j 15)) else true) 0 8

private lemma rsNoCommon15Check_true : rsNoCommon15Check = true := by decide

/-- If both `w` and `w.reverse` are factors of `TauCeti.rudinShapiro`, then `w.length ≤ 14`. -/
theorem length_le_fourteen_of_mem_factors_rudinShapiro_and_reverse {w : List Bool}
    (hr : w ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro)
    (hrev : w.reverse ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro) :
    w.length ≤ 14 := by
  by_contra! hgt
  have hw15 : 15 ≤ w.length := hgt
  obtain ⟨i₁, hi₁⟩ := hr
  let u := w.take 15
  have hu_len : u.length = 15 := List.length_take_of_le hw15
  have hu_r : InfiniteWord.infSlice TauCeti.rudinShapiro i₁ u.length = u := by
    rw [hu_len, show u = (InfiniteWord.infSlice TauCeti.rudinShapiro i₁ w.length).take 15 by
      rw [hi₁], InfiniteWord.infSlice_take, Nat.min_eq_left hw15]
  have hu_s : u ∈ InfiniteWord.oneSidedWordFactors rudinShapiroOdd := by
    obtain ⟨k, hk⟩ := mem_factors_rudinShapiro_iff_reverse_mem_rudinShapiroOdd.mp hrev
    rw [List.reverse_reverse] at hk
    exact ⟨k, by rw [hu_len, show u = (InfiniteWord.infSlice rudinShapiroOdd k w.length).take 15 by
      rw [hk], InfiniteWord.infSlice_take, Nat.min_eq_left hw15]⟩
  obtain ⟨i₂, hi₂⟩ := (mem_factors_rudinShapiro_iff_reverse_mem_rudinShapiroOdd
    (w := u.reverse)).mpr (by simpa using hu_s)
  obtain ⟨j₁, hj₁_le, -, hj₁_eq⟩ := exists_prefix_occurrence_rudinShapiro (t := 4) (by decide)
    (by rw [hu_len]; decide) hu_r
  obtain ⟨j₂, hj₂_le, -, hj₂_eq⟩ := exists_prefix_occurrence_rudinShapiro (t := 4) (by decide)
    (by rw [List.length_reverse, hu_len]; decide) hi₂
  rw [hu_len] at hj₁_le hj₁_eq
  rw [List.length_reverse, hu_len] at hj₂_le hj₂_eq
  have hj₂_lt : j₂ < 210 := by omega
  have hall := allPow2_eq_true rsNoCommon15Check_true (Nat.zero_le j₂) (by omega)
  simp only [hj₂_lt, ↓reduceIte] at hall
  have hval_eq : rsSliceRevVal j₂ 15 = rsSliceVal j₁ 15 := by
    rw [rsSliceRevVal_eq (by omega), rsSliceVal_eq (by omega), hj₂_eq, List.reverse_reverse, hj₁_eq]
  have hmem : rsFwd15Trie.mem 6 (rsSliceVal j₁ 15) = true :=
    BitTrie.mem_ofPow2 6 210 (fun j ↦ rsSliceVal j 15) 8 0 j₁ (Nat.zero_le j₁) (by omega)
      (by omega)
  rw [hval_eq, hmem] at hall
  exact Bool.false_ne_true hall

/-- Every common factor `w` of `TauCeti.rudinShapiro` and `rudinShapiroOdd` has length at most
$14$. -/
theorem length_le_fourteen_of_mem_common_factors {w : List Bool}
    (hr : w ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro)
    (hs : w ∈ InfiniteWord.oneSidedWordFactors rudinShapiroOdd) :
    w.length ≤ 14 :=
  length_le_fourteen_of_mem_factors_rudinShapiro_and_reverse hr
    (mem_common_factors_rudinShapiro_iff.mp ⟨hr, hs⟩).2

/-- Sharpness of the length-$14$ bound: there exists a length-$14$ binary word occurring in both
`TauCeti.rudinShapiro` (at index $30$) and `rudinShapiroOdd` (at index $52$). -/
theorem exists_common_factor_rudinShapiro_length_fourteen :
    ∃ w : List Bool, w.length = 14 ∧
      w ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro ∧
      w ∈ InfiniteWord.oneSidedWordFactors rudinShapiroOdd := by
  let w : List Bool := InfiniteWord.infSlice TauCeti.rudinShapiro 30 14
  have hw_len : w.length = 14 := InfiniteWord.length_infSlice _ _ _
  have hw_s : InfiniteWord.infSlice rudinShapiroOdd 52 14 = w := by
    refine List.ext_getElem (by simp [hw_len]) fun k hk₁ hk₂ ↦ ?_
    have hk : k < 14 := by simpa using hk₁
    rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice, rudinShapiroOdd_def,
      ← rsFast_eq (by omega), ← rsFast_eq (by omega)]
    have hcheck : ∀ i : Fin 14, rsFast (2 * (52 + i.1) + 1) = rsFast (30 + i.1) := by decide
    exact hcheck ⟨k, hk⟩
  exact ⟨w, hw_len, ⟨30, by simp [hw_len, w]⟩, ⟨52, by simpa [hw_len] using hw_s⟩⟩

/-! ### 4. Doubling Invariance $A_{\mathbf{r}}(2d) = A_{\mathbf{r}}(d)$ -/

private lemma monoProgLen_le_of_reverse_factors {u v : ℕ → Bool}
    (hrev : ∀ w : List Bool, w ∈ InfiniteWord.oneSidedWordFactors u →
      w.reverse ∈ InfiniteWord.oneSidedWordFactors v) (d : ℕ) :
    monoProgLen u d ≤ monoProgLen v d := by
  refine monoProgLen_le_iff.mpr fun n ↦ ?_
  suffices ∀ L : ℕ, (L : ℕ∞) ≤ monoProgLenFrom u n d → (L : ℕ∞) ≤ monoProgLen v d by
    cases hx : monoProgLenFrom u n d with
    | coe L => exact this L (by rw [hx])
    | top =>
      by_contra! hlt
      cases hy : monoProgLen v d with
      | top => rw [hy] at hlt; exact not_top_lt hlt
      | coe M =>
        have hM := this (M + 1) (by rw [hx]; exact le_top)
        rw [hy] at hM
        exact absurd (Nat.cast_le.mp hM) (by omega)
  intro L hL
  rcases eq_or_ne L 0 with rfl | hL0
  · simp
  · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
    have hall := natCast_le_monoProgLenFrom_iff.mp hL
    let lenW : ℕ := (L - 1) * d + 1
    let w : List Bool := InfiniteWord.infSlice u n lenW
    have hw_len : w.length = lenW := InfiniteWord.length_infSlice _ _ _
    obtain ⟨m, hm⟩ := hrev w ⟨n, by simp [w, hw_len]⟩
    rw [List.length_reverse, hw_len] at hm
    refine natCast_le_monoProgLen_iff.mpr ⟨m, natCast_le_monoProgLenFrom_iff.mpr ?_⟩
    have hval : ∀ i < L, v (m + i * d) = u n := by
      intro i hi
      have hid_lt : i * d < lenW := by
        have : i * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by omega)
        dsimp [lenW]; omega
      have hget := congrArg (·[i * d]?) hm
      rw [List.getElem?_eq_getElem (by simp [hid_lt]),
        List.getElem?_eq_getElem (by simp [hw_len, hid_lt]),
        InfiniteWord.getElem_infSlice, List.getElem_reverse,
        Option.some.injEq] at hget
      rw [hget]
      have hidx : w.length - 1 - i * d = (L - 1 - i) * d := by
        rw [hw_len]; dsimp [lenW]
        rw [← Nat.sub_mul]
      have hidx_lt : (L - 1 - i) * d < lenW := by
        have : (L - 1 - i) * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by omega)
        dsimp [lenW]; omega
      have hidx_lt' : w.length - 1 - i * d < w.length := by
        rw [hidx, hw_len]; exact hidx_lt
      have hw_get : w[w.length - 1 - i * d]'hidx_lt' = u (n + (L - 1 - i) * d) := by
        have h1 : w[w.length - 1 - i * d]'hidx_lt' =
            w[(L - 1 - i) * d]'(by rw [hw_len]; exact hidx_lt) := by
          congr 1
        rw [h1]
        exact InfiniteWord.getElem_infSlice u n lenW ((L - 1 - i) * d)
          (by rw [InfiniteWord.length_infSlice]; exact hidx_lt)
      exact hw_get.trans (hall (L - 1 - i) (by omega))
    intro i hi
    rw [hval i hi, ← show v (m + 0 * d) = u n from hval 0 hL1, zero_mul, add_zero]

/-- Reversal duality preserves the supremum monochromatic arithmetic progression length:
$A_{\mathbf{s}}(d) = A_{\mathbf{r}}(d)$ for every difference $d \in \mathbb{N}$. -/
theorem monoProgLen_rudinShapiroOdd_eq (d : ℕ) :
    monoProgLen rudinShapiroOdd d = monoProgLen TauCeti.rudinShapiro d :=
  le_antisymm
    (monoProgLen_le_of_reverse_factors
      (fun w hw ↦ mem_factors_rudinShapiro_iff_reverse_mem_rudinShapiroOdd.mpr (by simpa using hw))
      d)
    (monoProgLen_le_of_reverse_factors
      (fun _ hw ↦ mem_factors_rudinShapiro_iff_reverse_mem_rudinShapiroOdd.mp hw) d)

private lemma rudinShapiro_two_pow_mul_eq (j q : ℕ) :
    TauCeti.rudinShapiro (2 ^ j * q) = TauCeti.rudinShapiro q := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, rudinShapiro_two_mul, ih]

/-- For $j \ge 1$, the monochromatic progression length from `n` with step $2^j d$ in
`TauCeti.rudinShapiro` is bounded by the maximum of the step-`d` progression lengths from
`n / 2 ^ j` in `TauCeti.rudinShapiro` and `rudinShapiroOdd`. -/
theorem monoProgLenFrom_rudinShapiro_two_pow_mul_le {j : ℕ} (hj : 1 ≤ j) (n d : ℕ) :
    monoProgLenFrom TauCeti.rudinShapiro n (2 ^ j * d) ≤
      max (monoProgLenFrom TauCeti.rudinShapiro (n / 2 ^ j) d)
        (monoProgLenFrom rudinShapiroOdd (n / 2 ^ j) d) := by
  let m : ℕ := n / 2 ^ j
  let l : ℕ := n % 2 ^ j
  have hl_lt : l < 2 ^ j := Nat.mod_lt n (by positivity)
  have hn_eq : n = 2 ^ j * m + l := (Nat.div_add_mod n (2 ^ j)).symm
  by_cases hhalf : l < 2 ^ (j - 1)
  · have heq : monoProgLenFrom TauCeti.rudinShapiro n (2 ^ j * d) =
        monoProgLenFrom TauCeti.rudinShapiro m d := by
      rw [← monoProgLenFrom_bne_const TauCeti.rudinShapiro (TauCeti.rudinShapiro l) m d,
        monoProgLenFrom_def, monoProgLenFrom_def]
      congr 2; ext i; simp only [Set.mem_ofPred_eq]
      have hstep : ∀ k : ℕ, TauCeti.rudinShapiro (n + k * (2 ^ j * d)) =
          bne (TauCeti.rudinShapiro (m + k * d)) (TauCeti.rudinShapiro l) := fun k ↦ by
        rw [hn_eq, show 2 ^ j * m + l + k * (2 ^ j * d) = 2 ^ j * (m + k * d) + l by ring,
          rudinShapiro_two_pow_mul_add hj hl_lt]
        simp only [hhalf, ↓reduceIte]
      exact and_congr_right fun _ ↦ by
        rw [hstep i]; conv_lhs => rw [show TauCeti.rudinShapiro n =
          TauCeti.rudinShapiro (n + 0 * (2 ^ j * d)) by simp, hstep 0]
        simp
    exact heq.trans_le (le_max_left _ _)
  · have heq : monoProgLenFrom TauCeti.rudinShapiro n (2 ^ j * d) =
        monoProgLenFrom rudinShapiroOdd m d := by
      rw [← monoProgLenFrom_bne_const rudinShapiroOdd (TauCeti.rudinShapiro l) m d,
        monoProgLenFrom_def, monoProgLenFrom_def]
      congr 2; ext i; simp only [Set.mem_ofPred_eq]
      have hstep : ∀ k : ℕ, TauCeti.rudinShapiro (n + k * (2 ^ j * d)) =
          bne (rudinShapiroOdd (m + k * d)) (TauCeti.rudinShapiro l) := fun k ↦ by
        rw [hn_eq, show 2 ^ j * m + l + k * (2 ^ j * d) = 2 ^ j * (m + k * d) + l by ring,
          rudinShapiro_two_pow_mul_add hj hl_lt]
        simp only [hhalf, ↓reduceIte]
      exact and_congr_right fun _ ↦ by
        rw [hstep i]; conv_lhs => rw [show TauCeti.rudinShapiro n =
          TauCeti.rudinShapiro (n + 0 * (2 ^ j * d)) by simp, hstep 0]
        simp
    exact heq.trans_le (le_max_right _ _)

/-- Scaling the common difference by $2^j$ preserves `monoProgLen TauCeti.rudinShapiro`:
$A_{\mathbf{r}}(2^j d) = A_{\mathbf{r}}(d)$ for all $j, d \in \mathbb{N}$. -/
theorem monoProgLen_rudinShapiro_two_pow_mul (j d : ℕ) :
    monoProgLen TauCeti.rudinShapiro (2 ^ j * d) = monoProgLen TauCeti.rudinShapiro d := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · refine le_antisymm (monoProgLen_le_iff.mpr fun n ↦ ?_) (monoProgLen_le_iff.mpr fun n ↦ ?_)
    · refine (monoProgLenFrom_rudinShapiro_two_pow_mul_le (Nat.pos_of_ne_zero hj0) n d).trans ?_
      exact max_le (monoProgLenFrom_le_monoProgLen _ _ _)
        ((monoProgLenFrom_le_monoProgLen _ _ _).trans_eq (monoProgLen_rudinShapiroOdd_eq d))
    · have hstart :
          monoProgLenFrom TauCeti.rudinShapiro (2 ^ j * n) (2 ^ j * d) =
            monoProgLenFrom TauCeti.rudinShapiro n d := by
        rw [monoProgLenFrom_def, monoProgLenFrom_def]; congr 2; ext l
        simp only [Set.mem_ofPred_eq]
        rw [show 2 ^ j * n + l * (2 ^ j * d) = 2 ^ j * (n + l * d) by ring,
          rudinShapiro_two_pow_mul_eq, rudinShapiro_two_pow_mul_eq]
      exact hstart.symm.trans_le (monoProgLenFrom_le_monoProgLen _ _ _)

/-- Doubling the common difference preserves $A_{\mathbf{r}}(2d) = A_{\mathbf{r}}(d)$ in the
Rudin–Shapiro sequence. -/
theorem monoProgLen_rudinShapiro_two_mul (d : ℕ) :
    monoProgLen TauCeti.rudinShapiro (2 * d) = monoProgLen TauCeti.rudinShapiro d := by
  simpa using monoProgLen_rudinShapiro_two_pow_mul 1 d

/-- Scaling the common difference by $2^j$ preserves $A_{11}(2^j d) = A_{11}(d)$ for the pattern
`[true, true]`. -/
theorem patternProgLen_pair_true_two_pow_mul (j d : ℕ) :
    patternProgLen [true, true] (2 ^ j * d) = patternProgLen [true, true] d := by
  simp [monoProgLen_rudinShapiro_two_pow_mul]

/-- Doubling the common difference preserves $A_{11}(2d) = A_{11}(d)$ for the pattern
`[true, true]`. -/
theorem patternProgLen_pair_true_two_mul (d : ℕ) :
    patternProgLen [true, true] (2 * d) = patternProgLen [true, true] d := by
  simp [monoProgLen_rudinShapiro_two_mul]

/-- Doubling the common difference also preserves $A_{\mathbf{s}}(2d) = A_{\mathbf{s}}(d)$ in the
odd-index Rudin–Shapiro subsequence `rudinShapiroOdd`. -/
theorem monoProgLen_rudinShapiroOdd_two_mul (d : ℕ) :
    monoProgLen rudinShapiroOdd (2 * d) = monoProgLen rudinShapiroOdd d := by
  rw [monoProgLen_rudinShapiroOdd_eq, monoProgLen_rudinShapiro_two_mul,
    ← monoProgLen_rudinShapiroOdd_eq]

end Papers.arxiv_2204_05287
