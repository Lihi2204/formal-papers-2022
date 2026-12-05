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

public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Papers.arxiv_2204_05287.Defs

/-!
# Pair Morphisms and Negation Symmetry for Rudin–Shapiro (`arxiv-2204.05287`)

Uniform-morphism presentations, aligned-block slicing, reversal identities, and bitwise negation
invariance for the Rudin–Shapiro sequence `TauCeti.rudinShapiro` ($\mathbf{r}$) and its odd-index
subsequence `rudinShapiroOdd` ($\mathbf{s}$, $s_n = r_{2n+1}$) in Bartosz Sobolewski, *On
monochromatic arithmetic progressions in binary words associated with pattern sequences*
(`arXiv:2204.05287v2`).

We formalize:
1. **$2$-block substitutions $\rho$ and $\sigma$ on `TauCeti.UniformMorphism 2 (Bool × Bool)`**:
   pair flattening `pairToWord` and `pairsToWord`, bitwise pair negation `bitNotPair`, prolongable
   fixed-point recovery of `TauCeti.rudinShapiro` from `(false, false)` under
   `rudinShapiroPairMorphism` and of `rudinShapiroOdd` from `(false, true)` under
   `rudinShapiroOddPairMorphism`, $2^{t+1}$-aligned block slicing, parity characterizations,
   negation equivariance, and the odd/even iterate reversal laws relating $\sigma^t$ and $\rho^t$.
2. **Negation invariance of factors**: closure of `InfiniteWord.oneSidedWordFactors` under
   `bitNotWord` for both `TauCeti.rudinShapiro` and `rudinShapiroOdd`, together with reduction of
   monochromatic progressions to initial value `false`.

## Main declarations
- `Papers.arxiv_2204_05287.bitNotPair`, `Papers.arxiv_2204_05287.pairToWord`,
  `Papers.arxiv_2204_05287.pairsToWord`.
- `Papers.arxiv_2204_05287.rudinShapiroPairMorphism`,
  `Papers.arxiv_2204_05287.rudinShapiroOddPairMorphism`,
  `Papers.arxiv_2204_05287.isProlongable_rudinShapiroPairMorphism`,
  `Papers.arxiv_2204_05287.isProlongable_rudinShapiroOddPairMorphism`,
  `Papers.arxiv_2204_05287.rudinShapiroPairMorphism_fixedPoint`,
  `Papers.arxiv_2204_05287.rudinShapiroOddPairMorphism_fixedPoint`,
  `Papers.arxiv_2204_05287.infSlice_aligned_of_pairMorphism`,
  `Papers.arxiv_2204_05287.infSlice_rudinShapiro_aligned`,
  `Papers.arxiv_2204_05287.infSlice_rudinShapiro_zero_two_pow_succ`,
  `Papers.arxiv_2204_05287.infSlice_rudinShapiroOdd_aligned`,
  `Papers.arxiv_2204_05287.infSlice_rudinShapiroOdd_zero_two_pow_succ`,
  `Papers.arxiv_2204_05287.rudinShapiroPairMorphism_fixedPoint_even_iff`,
  `Papers.arxiv_2204_05287.rudinShapiroOddPairMorphism_fixedPoint_odd_iff`,
  `Papers.arxiv_2204_05287.rudinShapiroOddPairMorphism_iterWord_eq_reverse`,
  `Papers.arxiv_2204_05287.rudinShapiroOddPairMorphism_iterWord_odd`,
  `Papers.arxiv_2204_05287.rudinShapiroOddPairMorphism_iterWord_even`.
- `Papers.arxiv_2204_05287.infSlice_subslice`,
  `Papers.arxiv_2204_05287.isInfix_of_drop_take_eq`,
  `Papers.arxiv_2204_05287.mem_factors_rudinShapiro_iff_bitNotWord`,
  `Papers.arxiv_2204_05287.mem_factors_rudinShapiroOdd_iff_bitNotWord`,
  `Papers.arxiv_2204_05287.exists_rudinShapiro_false_of_le_monoProgLenFrom`,
  `Papers.arxiv_2204_05287.monoProgLen_rudinShapiro_le_natCast_iff`.

## Source correspondence
Corresponds to `Monochromatic_arithmetic_progressions.tex`:
- :
  `bitNotPair`, `pairToWord`, `pairsToWord`, `rudinShapiroPairMorphism`,
  `rudinShapiroOddPairMorphism`, `rudinShapiroPairMorphism_fixedPoint`,
  `rudinShapiroOddPairMorphism_fixedPoint`, `infSlice_rudinShapiro_aligned`,
  `infSlice_rudinShapiroOdd_aligned`, `rudinShapiroPairMorphism_iterWord_bitNotPair`,
  `rudinShapiroOddPairMorphism_iterWord_bitNotPair`,
  `rudinShapiroOddPairMorphism_iterWord_eq_reverse`,
  `rudinShapiroOddPairMorphism_iterWord_odd`, `rudinShapiroOddPairMorphism_iterWord_even`.
- : `mem_factors_rudinShapiro_iff_bitNotWord`,
  `mem_factors_rudinShapiroOdd_iff_bitNotWord`, `exists_rudinShapiro_false_of_le_monoProgLenFrom`,
  `monoProgLen_rudinShapiro_le_natCast_iff`.

## Formalization Notes
None. -/

public section
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Pair Alphabet $\Sigma_{\mathbf{r}} = \{0, 1\}^2$, Substitutions $\rho$ and $\sigma$,
and Reversal Relations -/

/-- Componentwise Boolean negation on `Bool × Bool`, representing $\overline{ab}$ on
$\Sigma_{\mathbf{r}} = \{00, 01, 10, 11\}$. -/
@[expose] def bitNotPair (p : Bool × Bool) : Bool × Bool := (!p.1, !p.2)

theorem bitNotPair_def (p : Bool × Bool) : bitNotPair p = (!p.1, !p.2) := rfl

@[simp, grind =] theorem fst_bitNotPair (p : Bool × Bool) : (bitNotPair p).1 = !p.1 := rfl

@[simp, grind =] theorem snd_bitNotPair (p : Bool × Bool) : (bitNotPair p).2 = !p.2 := rfl

@[simp, grind =] theorem bitNotPair_bitNotPair (p : Bool × Bool) :
    bitNotPair (bitNotPair p) = p := by
  cases p; simp [bitNotPair]

/-- Flatten a pair `p : Bool × Bool` to the two-letter binary word `[p.1, p.2]`. -/
@[expose] def pairToWord (p : Bool × Bool) : List Bool := [p.1, p.2]

theorem pairToWord_def (p : Bool × Bool) : pairToWord p = [p.1, p.2] := rfl

@[simp, grind =] theorem length_pairToWord (p : Bool × Bool) : (pairToWord p).length = 2 := rfl

@[simp, grind =] theorem pairToWord_bitNotPair (p : Bool × Bool) :
    pairToWord (bitNotPair p) = bitNotWord (pairToWord p) := by
  simp [pairToWord, bitNotPair]

@[simp, grind =] theorem reverse_pairToWord (p : Bool × Bool) :
    (pairToWord p).reverse = pairToWord p.swap := rfl

/-- Flatten a word of pairs `ps : List (Bool × Bool)` into a binary word `List Bool` by
concatenating `[p.1, p.2]` for each pair `p`. -/
@[expose] def pairsToWord (ps : List (Bool × Bool)) : List Bool := ps.flatMap pairToWord

theorem pairsToWord_def (ps : List (Bool × Bool)) : pairsToWord ps = ps.flatMap pairToWord := rfl

@[simp, grind =] theorem pairsToWord_nil : pairsToWord [] = [] := rfl

@[simp, grind =] theorem pairsToWord_cons (p : Bool × Bool) (ps : List (Bool × Bool)) :
    pairsToWord (p :: ps) = pairToWord p ++ pairsToWord ps := rfl

/-- Flattening a singleton pair `[p]` yields `pairToWord p`. -/
theorem pairsToWord_singleton (p : Bool × Bool) : pairsToWord [p] = pairToWord p := by simp

@[simp, grind =] theorem pairsToWord_append (u v : List (Bool × Bool)) :
    pairsToWord (u ++ v) = pairsToWord u ++ pairsToWord v := by
  simp [pairsToWord]

@[simp, grind =] theorem length_pairsToWord (ps : List (Bool × Bool)) :
    (pairsToWord ps).length = 2 * ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp only [pairsToWord_cons, List.length_append, length_pairToWord, ih,
      List.length_cons]; ring

@[simp, grind =] theorem pairsToWord_map_bitNotPair (ps : List (Bool × Bool)) :
    pairsToWord (ps.map bitNotPair) = bitNotWord (pairsToWord ps) := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih]

/-- Reversing `pairsToWord ps` reverses the list of pairs and swaps each pair. -/
theorem reverse_pairsToWord (ps : List (Bool × Bool)) :
    (pairsToWord ps).reverse = pairsToWord (ps.reverse.map Prod.swap) := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih]

private lemma getElem_pairsToWord (ps : List (Bool × Bool)) (k : ℕ)
    (hk : k < (pairsToWord ps).length) :
    (pairsToWord ps)[k] =
      if k % 2 = 0 then (ps[k / 2]'(by rw [length_pairsToWord] at hk; omega)).1
      else (ps[k / 2]'(by rw [length_pairsToWord] at hk; omega)).2 := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
    rcases k with _ | _ | k
    · simp [pairToWord]
    · simp [pairToWord]
    · have hk' : k < (pairsToWord ps).length := by
        rw [pairsToWord_cons, List.length_append, length_pairToWord] at hk; omega
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      have hmod : (k + 2) % 2 = k % 2 := by omega
      simp only [pairsToWord_cons, pairToWord_def, List.cons_append, List.nil_append,
        List.getElem_cons_succ, hdiv, hmod]
      exact ih k hk'

/-- The $2$-uniform substitution $\rho$ on
$\Sigma_{\mathbf{r}} = \mathrm{Bool} \times \mathrm{Bool}$ generating the Rudin–Shapiro
sequence: `00 ↦ 00 01`, `01 ↦ 00 10`, `10 ↦ 11 01`, `11 ↦ 11 10`. -/
@[expose] def rudinShapiroPairMorphism : UniformMorphism 2 (Bool × Bool) where
  block p d :=
    match p, d.1 with
    | (false, false), 0 => (false, false)
    | (false, false), _ => (false, true)
    | (false, true), 0 => (false, false)
    | (false, true), _ => (true, false)
    | (true, false), 0 => (true, true)
    | (true, false), _ => (false, true)
    | (true, true), 0 => (true, true)
    | (true, true), _ => (true, false)

theorem rudinShapiroPairMorphism_def :
    rudinShapiroPairMorphism =
      ⟨fun p d ↦
        match p, d.1 with
        | (false, false), 0 => (false, false)
        | (false, false), _ => (false, true)
        | (false, true), 0 => (false, false)
        | (false, true), _ => (true, false)
        | (true, false), 0 => (true, true)
        | (true, false), _ => (false, true)
        | (true, true), 0 => (true, true)
        | (true, true), _ => (true, false)⟩ := rfl

private lemma rudinShapiroPairMorphism_block_zero (p : Bool × Bool) :
    rudinShapiroPairMorphism.block p 0 = (p.1, p.1) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl

private lemma rudinShapiroPairMorphism_block_one (p : Bool × Bool) :
    rudinShapiroPairMorphism.block p 1 = (p.2, !p.2) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl

@[simp, grind =] theorem rudinShapiroPairMorphism_wordBlock_ff :
    rudinShapiroPairMorphism.wordBlock (false, false) = [(false, false), (false, true)] := by
  rw [UniformMorphism.wordBlock_def]; rfl

@[simp, grind =] theorem rudinShapiroPairMorphism_wordBlock_ft :
    rudinShapiroPairMorphism.wordBlock (false, true) = [(false, false), (true, false)] := by
  rw [UniformMorphism.wordBlock_def]; rfl

@[simp, grind =] theorem rudinShapiroPairMorphism_wordBlock_tf :
    rudinShapiroPairMorphism.wordBlock (true, false) = [(true, true), (false, true)] := by
  rw [UniformMorphism.wordBlock_def]; rfl

@[simp, grind =] theorem rudinShapiroPairMorphism_wordBlock_tt :
    rudinShapiroPairMorphism.wordBlock (true, true) = [(true, true), (true, false)] := by
  rw [UniformMorphism.wordBlock_def]; rfl

/-- The Rudin–Shapiro pair morphism $\rho$ is prolongable at `(false, false)`. -/
theorem isProlongable_rudinShapiroPairMorphism :
    rudinShapiroPairMorphism.IsProlongable (false, false) := by
  rw [UniformMorphism.isProlongable_iff]; rfl

/-- The $2$-uniform substitution $\sigma$ on
$\Sigma_{\mathbf{r}} = \mathrm{Bool} \times \mathrm{Bool}$ generating the odd-index Rudin–Shapiro
subsequence $\mathbf{s}$:
`01 ↦ 01 00`, `00 ↦ 01 11`, `11 ↦ 10 00`, `10 ↦ 10 11`. -/
@[expose] def rudinShapiroOddPairMorphism : UniformMorphism 2 (Bool × Bool) where
  block p d :=
    match p, d.1 with
    | (false, true), 0 => (false, true)
    | (false, true), _ => (false, false)
    | (false, false), 0 => (false, true)
    | (false, false), _ => (true, true)
    | (true, true), 0 => (true, false)
    | (true, true), _ => (false, false)
    | (true, false), 0 => (true, false)
    | (true, false), _ => (true, true)

theorem rudinShapiroOddPairMorphism_def :
    rudinShapiroOddPairMorphism =
      ⟨fun p d ↦
        match p, d.1 with
        | (false, true), 0 => (false, true)
        | (false, true), _ => (false, false)
        | (false, false), 0 => (false, true)
        | (false, false), _ => (true, true)
        | (true, true), 0 => (true, false)
        | (true, true), _ => (false, false)
        | (true, false), 0 => (true, false)
        | (true, false), _ => (true, true)⟩ := rfl

private lemma rudinShapiroOddPairMorphism_block_zero (p : Bool × Bool) :
    rudinShapiroOddPairMorphism.block p 0 = (p.1, !p.1) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl

private lemma rudinShapiroOddPairMorphism_block_one (p : Bool × Bool) :
    rudinShapiroOddPairMorphism.block p 1 = (!p.2, !p.2) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl

@[simp, grind =] theorem rudinShapiroOddPairMorphism_wordBlock_ft :
    rudinShapiroOddPairMorphism.wordBlock (false, true) = [(false, true), (false, false)] := by
  rw [UniformMorphism.wordBlock_def]; rfl

@[simp, grind =] theorem rudinShapiroOddPairMorphism_wordBlock_ff :
    rudinShapiroOddPairMorphism.wordBlock (false, false) = [(false, true), (true, true)] := by
  rw [UniformMorphism.wordBlock_def]; rfl

@[simp, grind =] theorem rudinShapiroOddPairMorphism_wordBlock_tt :
    rudinShapiroOddPairMorphism.wordBlock (true, true) = [(true, false), (false, false)] := by
  rw [UniformMorphism.wordBlock_def]; rfl

@[simp, grind =] theorem rudinShapiroOddPairMorphism_wordBlock_tf :
    rudinShapiroOddPairMorphism.wordBlock (true, false) = [(true, false), (true, true)] := by
  rw [UniformMorphism.wordBlock_def]; rfl

/-- The odd-index Rudin–Shapiro pair morphism $\sigma$ is prolongable at `(false, true)`. -/
theorem isProlongable_rudinShapiroOddPairMorphism :
    rudinShapiroOddPairMorphism.IsProlongable (false, true) := by
  rw [UniformMorphism.isProlongable_iff]; rfl

/-- Fixed-point recovery of `TauCeti.rudinShapiro` in $2$-letter blocks from
`rudinShapiroPairMorphism` starting at `(false, false)`. -/
theorem rudinShapiroPairMorphism_fixedPoint (m : ℕ) :
    rudinShapiroPairMorphism.fixedPoint (false, false) m =
      (TauCeti.rudinShapiro (2 * m), TauCeti.rudinShapiro (2 * m + 1)) := by
  have heq :
      (fun n ↦ (TauCeti.rudinShapiro (2 * n), TauCeti.rudinShapiro (2 * n + 1))) =
        rudinShapiroPairMorphism.fixedPoint (false, false) := by
    rw [isProlongable_rudinShapiroPairMorphism.eq_fixedPoint_iff le_rfl]
    refine ⟨by simp, fun n d ↦ ?_⟩
    rcases d with ⟨_ | _ | d, hd⟩
    · change (TauCeti.rudinShapiro (2 * (2 * n)), TauCeti.rudinShapiro (2 * (2 * n) + 1)) =
        rudinShapiroPairMorphism.block _ 0
      rw [rudinShapiroPairMorphism_block_zero, rudinShapiro_two_mul, rudinShapiro_two_mul,
        show 2 * (2 * n) + 1 = 4 * n + 1 by ring, rudinShapiro_four_mul_add_one]
    · change (TauCeti.rudinShapiro (2 * (2 * n + 1)),
          TauCeti.rudinShapiro (2 * (2 * n + 1) + 1)) =
        rudinShapiroPairMorphism.block _ 1
      rw [rudinShapiroPairMorphism_block_one, rudinShapiro_two_mul,
        show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring, rudinShapiro_four_mul_add_three]
    · omega
  exact (congrFun heq m).symm

/-- Fixed-point recovery of `rudinShapiroOdd` in $2$-letter blocks from
`rudinShapiroOddPairMorphism` starting at `(false, true)`. -/
theorem rudinShapiroOddPairMorphism_fixedPoint (m : ℕ) :
    rudinShapiroOddPairMorphism.fixedPoint (false, true) m =
      (rudinShapiroOdd (2 * m), rudinShapiroOdd (2 * m + 1)) := by
  have heq :
      (fun n ↦ (rudinShapiroOdd (2 * n), rudinShapiroOdd (2 * n + 1))) =
        rudinShapiroOddPairMorphism.fixedPoint (false, true) := by
    rw [isProlongable_rudinShapiroOddPairMorphism.eq_fixedPoint_iff le_rfl]
    refine ⟨?_, fun n d ↦ ?_⟩
    · simp only [rudinShapiroOdd_def, mul_zero, zero_add, mul_one, rudinShapiro_one]
      simpa using congrArg (Prod.mk false) (rudinShapiro_four_mul_add_three 0)
    · rcases d with ⟨_ | _ | d, hd⟩
      · change (rudinShapiroOdd (2 * (2 * n)), rudinShapiroOdd (2 * (2 * n) + 1)) =
          rudinShapiroOddPairMorphism.block _ 0
        rw [rudinShapiroOddPairMorphism_block_zero]
        simp only [rudinShapiroOdd_def]
        rw [show 2 * (2 * (2 * n) + 1) + 1 = 4 * (2 * n) + 3 by ring,
          rudinShapiro_four_mul_add_three,
          show 2 * (2 * (2 * n)) + 1 = 4 * (2 * n) + 1 by ring, rudinShapiro_four_mul_add_one,
          rudinShapiro_two_mul, show 2 * (2 * n) + 1 = 4 * n + 1 by ring,
          rudinShapiro_four_mul_add_one]
      · change (rudinShapiroOdd (2 * (2 * n + 1)), rudinShapiroOdd (2 * (2 * n + 1) + 1)) =
          rudinShapiroOddPairMorphism.block _ 1
        rw [rudinShapiroOddPairMorphism_block_one]
        simp only [rudinShapiroOdd_def]
        rw [show 2 * (2 * (2 * n + 1) + 1) + 1 = 4 * (2 * n + 1) + 3 by ring,
          rudinShapiro_four_mul_add_three,
          show 2 * (2 * (2 * n + 1)) + 1 = 4 * (2 * n + 1) + 1 by ring,
          rudinShapiro_four_mul_add_one,
          show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring, rudinShapiro_four_mul_add_three,
          Bool.not_not]
      · omega
  exact (congrFun heq m).symm

/-- For any prolongable $2$-uniform morphism `φ` on `Bool × Bool` whose fixed point encodes
consecutive pairs `(u (2 * n), u (2 * n + 1))` of a binary sequence `u`, every $2^{t+1}$-aligned
slice of `u` at block index `m` equals the flattened $t$-fold iterate of `φ` at the `m`-th
fixed-point pair. -/
theorem infSlice_aligned_of_pairMorphism {φ : UniformMorphism 2 (Bool × Bool)}
    {a₀ : Bool × Bool} {u : ℕ → Bool} (hφ : φ.IsProlongable a₀)
    (hu : ∀ n, φ.fixedPoint a₀ n = (u (2 * n), u (2 * n + 1))) (t m : ℕ) :
    InfiniteWord.infSlice u (2 ^ (t + 1) * m) (2 ^ (t + 1)) =
      pairsToWord (φ.iterWord (φ.fixedPoint a₀ m) t) := by
  have hlen :
      (pairsToWord (φ.iterWord (φ.fixedPoint a₀ m) t)).length = 2 ^ (t + 1) := by
    rw [length_pairsToWord, φ.length_iterWord, pow_succ']
  refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ ?_
  rw [InfiniteWord.getElem_infSlice, getElem_pairsToWord]
  have hk_lt : k < 2 ^ (t + 1) := by simpa using hk₁
  have hq_lt : k / 2 < 2 ^ t := by rw [pow_succ'] at hk_lt; omega
  have hiter :
      (φ.iterWord (φ.fixedPoint a₀ m) t)[k / 2]'(by simpa using hq_lt) =
        φ.fixedPoint a₀ (2 ^ t * m + k / 2) := by
    have hwb := φ.wordBlock_pow (φ.fixedPoint a₀ m) t
    have hget :
        ((φ.pow t).wordBlock (φ.fixedPoint a₀ m))[k / 2]'(by simpa using hq_lt) =
          (φ.pow t).block (φ.fixedPoint a₀ m) ⟨k / 2, hq_lt⟩ :=
      (φ.pow t).getElem_wordBlock _ _ _
    simpa [hwb] using hget.trans (hφ.fixedPoint_pow_mul_add le_rfl t m ⟨k / 2, hq_lt⟩).symm
  rw [hiter, hu]
  have hdiv := Nat.div_add_mod k 2
  rcases Nat.mod_two_eq_zero_or_one k with hm | hm
  · simp only [hm, ↓reduceIte]; congr 1; rw [pow_succ']; ring_nf; omega
  · simp only [hm, one_ne_zero, ↓reduceIte]; congr 1; rw [pow_succ']; ring_nf; omega

/-- Every $2^{t+1}$-aligned slice of `TauCeti.rudinShapiro` at block index `m` equals the flattened
$t$-fold $\rho$-image of the `m`-th fixed-point pair. -/
theorem infSlice_rudinShapiro_aligned (t m : ℕ) :
    InfiniteWord.infSlice TauCeti.rudinShapiro (2 ^ (t + 1) * m) (2 ^ (t + 1)) =
      pairsToWord
        (rudinShapiroPairMorphism.iterWord
          (rudinShapiroPairMorphism.fixedPoint (false, false) m) t) :=
  infSlice_aligned_of_pairMorphism isProlongable_rudinShapiroPairMorphism
    rudinShapiroPairMorphism_fixedPoint t m

/-- The initial $2^{t+1}$-prefix of `TauCeti.rudinShapiro` equals
`pairsToWord (rudinShapiroPairMorphism.iterWord (false, false) t)`. -/
theorem infSlice_rudinShapiro_zero_two_pow_succ (t : ℕ) :
    InfiniteWord.infSlice TauCeti.rudinShapiro 0 (2 ^ (t + 1)) =
      pairsToWord (rudinShapiroPairMorphism.iterWord (false, false) t) := by
  simpa using infSlice_rudinShapiro_aligned t 0

/-- Every $2^{t+1}$-aligned slice of `rudinShapiroOdd` at block index `m` equals the flattened
$t$-fold $\sigma$-image of the `m`-th fixed-point pair. -/
theorem infSlice_rudinShapiroOdd_aligned (t m : ℕ) :
    InfiniteWord.infSlice rudinShapiroOdd (2 ^ (t + 1) * m) (2 ^ (t + 1)) =
      pairsToWord
        (rudinShapiroOddPairMorphism.iterWord
          (rudinShapiroOddPairMorphism.fixedPoint (false, true) m) t) :=
  infSlice_aligned_of_pairMorphism isProlongable_rudinShapiroOddPairMorphism
    rudinShapiroOddPairMorphism_fixedPoint t m

/-- The initial $2^{t+1}$-prefix of `rudinShapiroOdd` equals
`pairsToWord (rudinShapiroOddPairMorphism.iterWord (false, true) t)`. -/
theorem infSlice_rudinShapiroOdd_zero_two_pow_succ (t : ℕ) :
    InfiniteWord.infSlice rudinShapiroOdd 0 (2 ^ (t + 1)) =
      pairsToWord (rudinShapiroOddPairMorphism.iterWord (false, true) t) := by
  simpa using infSlice_rudinShapiroOdd_aligned t 0

/-- Parity characterization of `rudinShapiroPairMorphism.fixedPoint (false, false) m`:
even positions carry `{00, 11}` and odd positions carry `{01, 10}`. -/
theorem rudinShapiroPairMorphism_fixedPoint_even_iff (m : ℕ) :
    (rudinShapiroPairMorphism.fixedPoint (false, false) m).1 =
      (rudinShapiroPairMorphism.fixedPoint (false, false) m).2 ↔ m % 2 = 0 := by
  rw [rudinShapiroPairMorphism_fixedPoint, rudinShapiro_two_mul, rudinShapiro_two_mul_add_one]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    cases TauCeti.rudinShapiro m <;> simp [hm]

/-- Parity characterization of `rudinShapiroOddPairMorphism.fixedPoint (false, true) m`:
even positions carry `{01, 10}` and odd positions carry `{00, 11}`. -/
theorem rudinShapiroOddPairMorphism_fixedPoint_odd_iff (m : ℕ) :
    (rudinShapiroOddPairMorphism.fixedPoint (false, true) m).1 =
      (rudinShapiroOddPairMorphism.fixedPoint (false, true) m).2 ↔ m % 2 = 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [isProlongable_rudinShapiroOddPairMorphism.fixedPoint_div_mod le_rfl m]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hfin : (⟨m % 2, Nat.mod_lt m (by decide)⟩ : Fin 2) = 0 := Fin.ext hm
      rw [hfin, rudinShapiroOddPairMorphism_block_zero]
      cases (rudinShapiroOddPairMorphism.fixedPoint (false, true) (m / 2)).1 <;> simp [hm]
    · have hfin : (⟨m % 2, Nat.mod_lt m (by decide)⟩ : Fin 2) = 1 := Fin.ext hm
      rw [hfin, rudinShapiroOddPairMorphism_block_one]; simp [hm]

private lemma wordBlock_two_eq (φ : UniformMorphism 2 (Bool × Bool)) (p : Bool × Bool) :
    φ.wordBlock p = [φ.block p 0, φ.block p 1] := by
  rw [UniformMorphism.wordBlock_def]
  rfl

private lemma expandWord_map_comm {φ : UniformMorphism 2 (Bool × Bool)}
    {f : Bool × Bool → Bool × Bool} (hf : ∀ p d, φ.block (f p) d = f (φ.block p d))
    (ps : List (Bool × Bool)) :
    φ.expandWord (ps.map f) = (φ.expandWord ps).map f := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, UniformMorphism.expandWord_cons, List.map_append, ih]
    congr 1
    rw [wordBlock_two_eq, wordBlock_two_eq, List.map_cons, List.map_singleton, hf, hf]

private lemma iterWord_map_comm {φ : UniformMorphism 2 (Bool × Bool)}
    {f : Bool × Bool → Bool × Bool} (hf : ∀ p d, φ.block (f p) d = f (φ.block p d))
    (p : Bool × Bool) (t : ℕ) :
    φ.iterWord (f p) t = (φ.iterWord p t).map f := by
  induction t with
  | zero => simp
  | succ t ih => rw [UniformMorphism.iterWord_succ, ih, expandWord_map_comm hf,
      ← UniformMorphism.iterWord_succ]

/-- Bitwise negation `bitNotPair` commutes with `rudinShapiroPairMorphism.block`. -/
@[simp, grind =] theorem rudinShapiroPairMorphism_block_bitNotPair (p : Bool × Bool) (d : Fin 2) :
    rudinShapiroPairMorphism.block (bitNotPair p) d =
      bitNotPair (rudinShapiroPairMorphism.block p d) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rcases d with ⟨_ | d, hd⟩ <;> rfl

/-- Word expansion under $\rho$ commutes with `List.map bitNotPair`:
$\rho(\overline{w}) = \overline{\rho(w)}$. -/
@[simp, grind =] theorem rudinShapiroPairMorphism_expandWord_map_bitNotPair
    (ps : List (Bool × Bool)) :
    rudinShapiroPairMorphism.expandWord (ps.map bitNotPair) =
      (rudinShapiroPairMorphism.expandWord ps).map bitNotPair :=
  expandWord_map_comm rudinShapiroPairMorphism_block_bitNotPair ps

/-- Iterating $\rho$ on a negated pair negates the flattened binary block:
$\rho^t(\overline{p}) = \overline{\rho^t(p)}$. -/
@[simp, grind =] theorem rudinShapiroPairMorphism_iterWord_bitNotPair (p : Bool × Bool) (t : ℕ) :
    pairsToWord (rudinShapiroPairMorphism.iterWord (bitNotPair p) t) =
      bitNotWord (pairsToWord (rudinShapiroPairMorphism.iterWord p t)) := by
  rw [iterWord_map_comm rudinShapiroPairMorphism_block_bitNotPair, pairsToWord_map_bitNotPair]

/-- Bitwise negation `bitNotPair` commutes with `rudinShapiroOddPairMorphism.block`. -/
@[simp, grind =] theorem rudinShapiroOddPairMorphism_block_bitNotPair
    (p : Bool × Bool) (d : Fin 2) :
    rudinShapiroOddPairMorphism.block (bitNotPair p) d =
      bitNotPair (rudinShapiroOddPairMorphism.block p d) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rcases d with ⟨_ | d, hd⟩ <;> rfl

/-- Word expansion under $\sigma$ commutes with `List.map bitNotPair`:
$\sigma(\overline{w}) = \overline{\sigma(w)}$. -/
@[simp, grind =] theorem rudinShapiroOddPairMorphism_expandWord_map_bitNotPair
    (ps : List (Bool × Bool)) :
    rudinShapiroOddPairMorphism.expandWord (ps.map bitNotPair) =
      (rudinShapiroOddPairMorphism.expandWord ps).map bitNotPair :=
  expandWord_map_comm rudinShapiroOddPairMorphism_block_bitNotPair ps

/-- Iterating $\sigma$ on a negated pair negates the flattened binary block:
$\sigma^t(\overline{p}) = \overline{\sigma^t(p)}$. -/
@[simp, grind =] theorem rudinShapiroOddPairMorphism_iterWord_bitNotPair
    (p : Bool × Bool) (t : ℕ) :
    pairsToWord (rudinShapiroOddPairMorphism.iterWord (bitNotPair p) t) =
      bitNotWord (pairsToWord (rudinShapiroOddPairMorphism.iterWord p t)) := by
  rw [iterWord_map_comm rudinShapiroOddPairMorphism_block_bitNotPair, pairsToWord_map_bitNotPair]

private lemma iterWord_two_succ (φ : UniformMorphism 2 (Bool × Bool)) (p : Bool × Bool) (t : ℕ) :
    φ.iterWord p (t + 1) = φ.iterWord (φ.block p 0) t ++ φ.iterWord (φ.block p 1) t := by
  have hiter_append : ∀ (u v : List (Bool × Bool)) (n : ℕ),
      φ.expandWord^[n] (u ++ v) = φ.expandWord^[n] u ++ φ.expandWord^[n] v := by
    intro u v n; induction n generalizing u v with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, UniformMorphism.expandWord_append, ih,
        ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
  have hwb : φ.wordBlock p = [φ.block p 0] ++ [φ.block p 1] := wordBlock_two_eq φ p
  rw [UniformMorphism.iterWord_succ', hwb, hiter_append, ← UniformMorphism.iterWord_def,
    ← UniformMorphism.iterWord_def]

private def dualPair (t : ℕ) (p : Bool × Bool) : Bool × Bool :=
  if t % 2 = 1 then (!p.2, !p.1) else (p.2, p.1)

/-- Unified reversal identity linking $\sigma^t$ and $\rho^t$ for every $t \in \mathbb{N}$ and
pair `p : Bool × Bool`. -/
theorem rudinShapiroOddPairMorphism_iterWord_eq_reverse (t : ℕ) (p : Bool × Bool) :
    pairsToWord (rudinShapiroOddPairMorphism.iterWord p t) =
      (pairsToWord
        (rudinShapiroPairMorphism.iterWord
          (if t % 2 = 1 then (!p.2, !p.1) else (p.2, p.1)) t)).reverse := by
  change pairsToWord (rudinShapiroOddPairMorphism.iterWord p t) =
    (pairsToWord (rudinShapiroPairMorphism.iterWord (dualPair t p) t)).reverse
  induction t generalizing p with
  | zero =>
    rw [UniformMorphism.iterWord_zero, UniformMorphism.iterWord_zero]
    rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  | succ t ih =>
    rw [iterWord_two_succ, pairsToWord_append, ih, ih, iterWord_two_succ, pairsToWord_append,
      List.reverse_append]
    have hstep :
        dualPair t (rudinShapiroOddPairMorphism.block p 0) =
          rudinShapiroPairMorphism.block (dualPair (t + 1) p) 1 ∧
        dualPair t (rudinShapiroOddPairMorphism.block p 1) =
          rudinShapiroPairMorphism.block (dualPair (t + 1) p) 0 := by
      rcases Nat.mod_two_eq_zero_or_one t with ht | ht
      · have ht1 : (t + 1) % 2 = 1 := by omega
        rcases p with ⟨_ | _, _ | _⟩ <;>
          simp only [dualPair, ht, ht1, rudinShapiroOddPairMorphism_block_zero,
            rudinShapiroOddPairMorphism_block_one, rudinShapiroPairMorphism_block_zero,
            rudinShapiroPairMorphism_block_one, ↓reduceIte, Bool.not_false, Bool.not_true,
            zero_ne_one, and_self]
      · have ht1 : (t + 1) % 2 = 0 := by omega
        rcases p with ⟨_ | _, _ | _⟩ <;>
          simp only [dualPair, ht, ht1, rudinShapiroOddPairMorphism_block_zero,
            rudinShapiroOddPairMorphism_block_one, rudinShapiroPairMorphism_block_zero,
            rudinShapiroPairMorphism_block_one, ↓reduceIte, Bool.not_false, Bool.not_true,
            zero_ne_one, and_self]
    rw [hstep.1, hstep.2]

/-- For odd $t$, the flattened $t$-fold $\sigma$-iterates reverse the corresponding $\rho$-iterates:
$\sigma^t(01) = \rho^t(01)^R$, $\sigma^t(00) = \rho^t(11)^R$, $\sigma^t(11) = \rho^t(00)^R$, and
$\sigma^t(10) = \rho^t(10)^R$. -/
theorem rudinShapiroOddPairMorphism_iterWord_odd {t : ℕ} (ht : Odd t) :
    pairsToWord (rudinShapiroOddPairMorphism.iterWord (false, true) t) =
        (pairsToWord (rudinShapiroPairMorphism.iterWord (false, true) t)).reverse ∧
      pairsToWord (rudinShapiroOddPairMorphism.iterWord (false, false) t) =
        (pairsToWord (rudinShapiroPairMorphism.iterWord (true, true) t)).reverse ∧
      pairsToWord (rudinShapiroOddPairMorphism.iterWord (true, true) t) =
        (pairsToWord (rudinShapiroPairMorphism.iterWord (false, false) t)).reverse ∧
      pairsToWord (rudinShapiroOddPairMorphism.iterWord (true, false) t) =
        (pairsToWord (rudinShapiroPairMorphism.iterWord (true, false) t)).reverse := by
  have hm : t % 2 = 1 := Nat.odd_iff.mp ht
  exact ⟨by simpa [hm] using rudinShapiroOddPairMorphism_iterWord_eq_reverse t (false, true),
    by simpa [hm] using rudinShapiroOddPairMorphism_iterWord_eq_reverse t (false, false),
    by simpa [hm] using rudinShapiroOddPairMorphism_iterWord_eq_reverse t (true, true),
    by simpa [hm] using rudinShapiroOddPairMorphism_iterWord_eq_reverse t (true, false)⟩

/-- For even $t$, the flattened $t$-fold $\sigma$-iterates reverse the corresponding
$\rho$-iterates: $\sigma^t(01) = \rho^t(10)^R$, $\sigma^t(00) = \rho^t(00)^R$,
$\sigma^t(11) = \rho^t(11)^R$, and $\sigma^t(10) = \rho^t(01)^R$. -/
theorem rudinShapiroOddPairMorphism_iterWord_even {t : ℕ} (ht : Even t) :
    pairsToWord (rudinShapiroOddPairMorphism.iterWord (false, true) t) =
        (pairsToWord (rudinShapiroPairMorphism.iterWord (true, false) t)).reverse ∧
      pairsToWord (rudinShapiroOddPairMorphism.iterWord (false, false) t) =
        (pairsToWord (rudinShapiroPairMorphism.iterWord (false, false) t)).reverse ∧
      pairsToWord (rudinShapiroOddPairMorphism.iterWord (true, true) t) =
        (pairsToWord (rudinShapiroPairMorphism.iterWord (true, true) t)).reverse ∧
      pairsToWord (rudinShapiroOddPairMorphism.iterWord (true, false) t) =
        (pairsToWord (rudinShapiroPairMorphism.iterWord (false, true) t)).reverse := by
  have hm : t % 2 = 0 := Nat.even_iff.mp ht
  exact ⟨by simpa [hm] using rudinShapiroOddPairMorphism_iterWord_eq_reverse t (false, true),
    by simpa [hm] using rudinShapiroOddPairMorphism_iterWord_eq_reverse t (false, false),
    by simpa [hm] using rudinShapiroOddPairMorphism_iterWord_eq_reverse t (true, true),
    by simpa [hm] using rudinShapiroOddPairMorphism_iterWord_eq_reverse t (true, false)⟩

/-! ### 2. Negation Invariance of Factors -/

/-- Extracting a contiguous subslice of length `len` at offset `off` from
`InfiniteWord.infSlice u a L` yields `InfiniteWord.infSlice u (a + off) len` whenever
`off + len ≤ L`. -/
theorem infSlice_subslice {α : Type*} (u : ℕ → α) {a L off len : ℕ} (h : off + len ≤ L) :
    ((InfiniteWord.infSlice u a L).drop off).take len = InfiniteWord.infSlice u (a + off) len := by
  rw [InfiniteWord.infSlice_drop, InfiniteWord.infSlice_take, Nat.min_eq_left (by omega)]

/-- If dropping `j` elements from `P` and taking `w.length` elements yields `w`, then `w` is an
infix of `P`. -/
theorem isInfix_of_drop_take_eq {α : Type*} {w P : List α} {j : ℕ}
    (h : (P.drop j).take w.length = w) : w <:+: P := by
  refine ⟨P.take j, (P.drop j).drop w.length, ?_⟩
  rw [List.append_assoc]
  calc P.take j ++ (w ++ (P.drop j).drop w.length)
      = P.take j ++ ((P.drop j).take w.length ++ (P.drop j).drop w.length) := by rw [h]
    _ = P := by rw [List.take_append_drop, List.take_append_drop]

private lemma rudinShapiro_six_shift_neg {t k : ℕ} (hk : k < 2 ^ (t + 1)) :
    TauCeti.rudinShapiro (2 ^ (t + 1) * 6 + k) = !TauCeti.rudinShapiro k := by
  have hfp6 : rudinShapiroPairMorphism.fixedPoint (false, false) 6 = bitNotPair (false, false) := by
    have h1 := isProlongable_rudinShapiroPairMorphism.fixedPoint_mul_add le_rfl 1 0
    have h3 := isProlongable_rudinShapiroPairMorphism.fixedPoint_mul_add le_rfl 1 1
    have h6 := isProlongable_rudinShapiroPairMorphism.fixedPoint_mul_add le_rfl 0 3
    simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_add, mul_one, Nat.reduceMul,
      Nat.reduceAdd, UniformMorphism.fixedPoint_zero] at h1 h3 h6
    rw [h6, h3, h1]; rfl
  have hblock :
      InfiniteWord.infSlice TauCeti.rudinShapiro (2 ^ (t + 1) * 6) (2 ^ (t + 1)) =
        bitNotWord (InfiniteWord.infSlice TauCeti.rudinShapiro 0 (2 ^ (t + 1))) := by
    rw [infSlice_rudinShapiro_aligned, hfp6, rudinShapiroPairMorphism_iterWord_bitNotPair,
      ← infSlice_rudinShapiro_zero_two_pow_succ]
  have hget := congrArg (·[k]?) hblock
  rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem?_eq_getElem (by simp [hk]),
    InfiniteWord.getElem_infSlice, getElem_bitNotWord, InfiniteWord.getElem_infSlice,
    zero_add] at hget
  exact Option.some.inj hget

private lemma rudinShapiroOdd_six_shift_neg {t k : ℕ} (hk : k < 2 ^ (t + 1)) :
    rudinShapiroOdd (2 ^ (t + 1) * 6 + k) = !rudinShapiroOdd k := by
  have hfp6 : rudinShapiroOddPairMorphism.fixedPoint (false, true) 6 = bitNotPair (false, true) :=
    by
      have h1 := isProlongable_rudinShapiroOddPairMorphism.fixedPoint_mul_add le_rfl 1 0
      have h3 := isProlongable_rudinShapiroOddPairMorphism.fixedPoint_mul_add le_rfl 1 1
      have h6 := isProlongable_rudinShapiroOddPairMorphism.fixedPoint_mul_add le_rfl 0 3
      simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_add, mul_one, Nat.reduceMul,
        Nat.reduceAdd, UniformMorphism.fixedPoint_zero] at h1 h3 h6
      rw [h6, h3, h1]; rfl
  have hblock :
      InfiniteWord.infSlice rudinShapiroOdd (2 ^ (t + 1) * 6) (2 ^ (t + 1)) =
        bitNotWord (InfiniteWord.infSlice rudinShapiroOdd 0 (2 ^ (t + 1))) := by
    rw [infSlice_rudinShapiroOdd_aligned, hfp6, rudinShapiroOddPairMorphism_iterWord_bitNotPair,
      ← infSlice_rudinShapiroOdd_zero_two_pow_succ]
  have hget := congrArg (·[k]?) hblock
  rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem?_eq_getElem (by simp [hk]),
    InfiniteWord.getElem_infSlice, getElem_bitNotWord, InfiniteWord.getElem_infSlice,
    zero_add] at hget
  exact Option.some.inj hget

/-- The set of finite factors of `TauCeti.rudinShapiro` is closed under bitwise negation
`bitNotWord`. -/
theorem mem_factors_rudinShapiro_iff_bitNotWord {w : List Bool} :
    w ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro ↔
      bitNotWord w ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro := by
  suffices ∀ v : List Bool, v ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro →
      bitNotWord v ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro from
    ⟨this w, fun h ↦ by simpa using this (bitNotWord w) h⟩
  rintro v ⟨i, hi⟩
  let t : ℕ := i + v.length
  have hlt : i + v.length < 2 ^ (t + 1) :=
    (Nat.lt_two_pow_self (n := t)).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ t))
  refine ⟨2 ^ (t + 1) * 6 + i, List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_⟩
  have hk_lt : k < v.length := by simpa using hk₂
  have hv : v[k]'hk_lt = TauCeti.rudinShapiro (i + k) := by
    have hget := congrArg (·[k]?) hi
    rw [List.getElem?_eq_getElem (by simp [hk_lt]), List.getElem?_eq_getElem hk_lt,
      InfiniteWord.getElem_infSlice, Option.some.injEq] at hget
    exact hget.symm
  rw [InfiniteWord.getElem_infSlice, getElem_bitNotWord, hv, add_assoc,
    rudinShapiro_six_shift_neg (by omega)]

/-- The set of finite factors of `rudinShapiroOdd` is closed under bitwise negation `bitNotWord`. -/
theorem mem_factors_rudinShapiroOdd_iff_bitNotWord {w : List Bool} :
    w ∈ InfiniteWord.oneSidedWordFactors rudinShapiroOdd ↔
      bitNotWord w ∈ InfiniteWord.oneSidedWordFactors rudinShapiroOdd := by
  suffices ∀ v : List Bool, v ∈ InfiniteWord.oneSidedWordFactors rudinShapiroOdd →
      bitNotWord v ∈ InfiniteWord.oneSidedWordFactors rudinShapiroOdd from
    ⟨this w, fun h ↦ by simpa using this (bitNotWord w) h⟩
  rintro v ⟨i, hi⟩
  let t : ℕ := i + v.length
  have hlt : i + v.length < 2 ^ (t + 1) :=
    (Nat.lt_two_pow_self (n := t)).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ t))
  refine ⟨2 ^ (t + 1) * 6 + i, List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_⟩
  have hk_lt : k < v.length := by simpa using hk₂
  have hv : v[k]'hk_lt = rudinShapiroOdd (i + k) := by
    have hget := congrArg (·[k]?) hi
    rw [List.getElem?_eq_getElem (by simp [hk_lt]), List.getElem?_eq_getElem hk_lt,
      InfiniteWord.getElem_infSlice, Option.some.injEq] at hget
    exact hget.symm
  rw [InfiniteWord.getElem_infSlice, getElem_bitNotWord, hv, add_assoc,
    rudinShapiroOdd_six_shift_neg (by omega)]

/-- Every length-`L` monochromatic progression in `TauCeti.rudinShapiro` starting at `n` of
difference `d` is matched by a length-`L` progression of difference `d` starting at some `n'`
with `TauCeti.rudinShapiro n' = false`. -/
theorem exists_rudinShapiro_false_of_le_monoProgLenFrom {n d L : ℕ}
    (hL : (L : ℕ∞) ≤ monoProgLenFrom TauCeti.rudinShapiro n d) :
    ∃ n' : ℕ, TauCeti.rudinShapiro n' = false ∧
      (L : ℕ∞) ≤ monoProgLenFrom TauCeti.rudinShapiro n' d := by
  cases h : TauCeti.rudinShapiro n
  · exact ⟨n, h, hL⟩
  · let t : ℕ := n + L * d
    have hlt : n + L * d < 2 ^ (t + 1) :=
      (Nat.lt_two_pow_self (n := t)).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ t))
    refine ⟨2 ^ (t + 1) * 6 + n, ?_, ?_⟩
    · rw [rudinShapiro_six_shift_neg (by omega), h]; rfl
    · rw [natCast_le_monoProgLenFrom_iff]
      have hall := natCast_le_monoProgLenFrom_iff.mp hL
      intro i hi
      have hi_lt : n + i * d < 2 ^ (t + 1) := by
        have : i * d ≤ L * d := Nat.mul_le_mul_right d hi.le
        omega
      rw [show 2 ^ (t + 1) * 6 + n + i * d = 2 ^ (t + 1) * 6 + (n + i * d) by ring,
        rudinShapiro_six_shift_neg hi_lt, rudinShapiro_six_shift_neg (by omega), hall i hi]

/-- Bounding `monoProgLen TauCeti.rudinShapiro d` by a finite length `B : ℕ` reduces to bounding
progressions starting at indices `n` with `TauCeti.rudinShapiro n = false`. -/
theorem monoProgLen_rudinShapiro_le_natCast_iff {d B : ℕ} :
    monoProgLen TauCeti.rudinShapiro d ≤ (B : ℕ∞) ↔
      ∀ n : ℕ, TauCeti.rudinShapiro n = false →
        monoProgLenFrom TauCeti.rudinShapiro n d ≤ (B : ℕ∞) := by
  rw [monoProgLen_le_iff]
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  by_contra! hgt
  have hsucc : ((B + 1 : ℕ) : ℕ∞) ≤ monoProgLenFrom TauCeti.rudinShapiro n d := by
    cases hx : monoProgLenFrom TauCeti.rudinShapiro n d with
    | top => simp
    | coe M => rw [hx] at hgt; exact_mod_cast Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hgt)
  obtain ⟨n', hn'0, hn'le⟩ := exists_rudinShapiro_false_of_le_monoProgLenFrom hsucc
  exact absurd (hn'le.trans (h n' hn'0)) (by norm_cast; omega)

end Papers.arxiv_2204_05287
