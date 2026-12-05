module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang-Yu Ma, "A Note on Additive
   Complements", arXiv:2205.04128, https://arxiv.org/abs/2205.04128. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.PerfectComplement
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Core Definitions and Bridges for `arxiv-2205.04128`

This module defines the radix sequences `a_j`, mixed-radix additive complements `A` and `B` (built
directly on `Set.mixedRadixEvenSet` and `Set.mixedRadixOddSet`), the extremal sequences `y_k` and
`z_k`, the alternating reciprocal-product sequences `D_k` and `D_k^*`, and the limit-superior set
`\mathcal{L}` from Fang-Yu Ma's *A Note on Additive Complements* (`arXiv:2205.04128`), together with
foundational structural API.

## Main declarations

- `Papers.arxiv_2205_04128.IsAdmissibleRadix`: admissibility of `{b_j}` (`b 0 = 1`, `2 ≤ b j`
  for `j ≥ 1`).
- `Papers.arxiv_2205_04128.shiftRadix`: shifted radix `j ↦ b (j + 1)` bridging to
  `Nat.mixedRadixProd`.
- `Papers.arxiv_2205_04128.seqA`: partial radix products `a_k = ∏_{i ≤ k} b_i`.
- `Papers.arxiv_2205_04128.compA`, `Papers.arxiv_2205_04128.compB`: Cantor additive
  complements `A` and `B`.
- `Papers.arxiv_2205_04128.seqY`, `Papers.arxiv_2205_04128.seqZ`: extremal sequences `y_k` and
  `z_k`.
- `Papers.arxiv_2205_04128.termD`, `Papers.arxiv_2205_04128.termDStar`: alternating reciprocal
  sums `D_k` and `D_k^*`.
- `Papers.arxiv_2205_04128.ratioAB`, `Papers.arxiv_2205_04128.erealRatioAB`,
  `Papers.arxiv_2205_04128.scriptL`: counting product ratio and the set `\mathcal{L}` of finite
  `limsup A(x)B(x)/x` values attained with `A(x)B(x) - x = 1` infinitely often.

## Source correspondence

Corresponds to the definitions of additive complements, counting functions, `\mathcal{L}`, `D_k`,
`a_j`, `(A, B)`, `y_k`, `z_k`, and `D_k^*` in `main.tex`
(`arXiv:2205.04128`).

## Formalization Notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2205_04128

open Filter

/-! ### 1. Admissible radix sequences and partial products `a_k` -/

section Radix

/-- Admissibility predicate for a radix sequence `b : ℕ → ℕ`: `b 0 = 1` and `b j ≥ 2` for all
`j ≥ 1`. -/
def IsAdmissibleRadix (b : ℕ → ℕ) : Prop :=
  b 0 = 1 ∧ ∀ j ≥ 1, 2 ≤ b j

/-- Definitional unfolding of `IsAdmissibleRadix`. -/
theorem isAdmissibleRadix_def (b : ℕ → ℕ) :
    IsAdmissibleRadix b = (b 0 = 1 ∧ ∀ j ≥ 1, 2 ≤ b j) := (rfl)

@[simp, grind =]
theorem isAdmissibleRadix_iff {b : ℕ → ℕ} :
    IsAdmissibleRadix b ↔ b 0 = 1 ∧ ∀ j ≥ 1, 2 ≤ b j := Iff.rfl

/-- `b 0 = 1` for any admissible radix sequence `b`. -/
theorem IsAdmissibleRadix.zero_eq {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) : b 0 = 1 := hb.1

/-- `2 ≤ b j` for `1 ≤ j` when `b` is admissible. -/
theorem IsAdmissibleRadix.two_le {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {j : ℕ} (hj : 1 ≤ j) :
    2 ≤ b j := hb.2 j hj

/-- Positivity of `b j` for all `j : ℕ` when `b` is admissible. -/
theorem IsAdmissibleRadix.pos {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (j : ℕ) : 0 < b j := by
  cases j with
  | zero => rw [hb.zero_eq]; exact Nat.one_pos
  | succ k => exact Nat.zero_lt_of_lt (hb.two_le (Nat.succ_pos k))

/-- Shifted radix sequence `j ↦ b (j + 1)` indexing digit bounds `0 ≤ ε_j ≤ b_{j+1} - 1`. -/
def shiftRadix (b : ℕ → ℕ) (j : ℕ) : ℕ := b (j + 1)

/-- Definitional unfolding of `shiftRadix`. -/
theorem shiftRadix_def (b : ℕ → ℕ) : shiftRadix b = fun j ↦ b (j + 1) := (rfl)

@[simp, grind =]
theorem shiftRadix_apply (b : ℕ → ℕ) (j : ℕ) : shiftRadix b j = b (j + 1) := (rfl)

/-- Every value of `shiftRadix b` is at least `2` for an admissible radix `b`. -/
theorem IsAdmissibleRadix.two_le_shiftRadix {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (j : ℕ) :
    2 ≤ shiftRadix b j :=
  hb.two_le (Nat.succ_pos j)

/-- Partial radix product `a_k = ∏ i ∈ Finset.range (k + 1), b i`. -/
def seqA (b : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ Finset.range (k + 1), b i

/-- Definitional unfolding of `seqA`. -/
theorem seqA_def (b : ℕ → ℕ) (k : ℕ) :
    seqA b k = ∏ i ∈ Finset.range (k + 1), b i := (rfl)

@[simp, grind =]
theorem seqA_zero (b : ℕ → ℕ) : seqA b 0 = b 0 := by
  simp [seqA_def]

/-- Successor recurrence `seqA b (k + 1) = seqA b k * b (k + 1)`. -/
theorem seqA_succ (b : ℕ → ℕ) (k : ℕ) :
    seqA b (k + 1) = seqA b k * b (k + 1) := by
  simp [seqA_def, Finset.prod_range_succ]

/-- Bridge identifying `seqA b k` with `Nat.mixedRadixProd (shiftRadix b) k` whenever
`b 0 = 1`. -/
theorem seqA_eq_mixedRadixProd {b : ℕ → ℕ} (hb0 : b 0 = 1) (k : ℕ) :
    seqA b k = Nat.mixedRadixProd (shiftRadix b) k := by
  induction k with
  | zero => simp [hb0]
  | succ k ih => rw [seqA_succ, ih, Nat.mixedRadixProd_succ, shiftRadix_apply]

/-- Positivity of `seqA b k` for admissible `b`. -/
theorem IsAdmissibleRadix.seqA_pos {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    0 < seqA b k := by
  rw [seqA_eq_mixedRadixProd hb.zero_eq]
  exact Nat.mixedRadixProd_pos fun i _ ↦ Nat.zero_lt_of_lt (hb.two_le_shiftRadix i)

/-- Monotonicity of `seqA b` for admissible `b`. -/
theorem IsAdmissibleRadix.seqA_mono {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) :
    Monotone (seqA b) := by
  intro j k hjk
  rw [seqA_eq_mixedRadixProd hb.zero_eq, seqA_eq_mixedRadixProd hb.zero_eq]
  exact Nat.mixedRadixProd_mono (fun i ↦ Nat.one_le_of_lt (hb.two_le_shiftRadix i)) hjk

/-- Strict monotonicity of `seqA b` for admissible `b`. -/
theorem IsAdmissibleRadix.seqA_strictMono {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) :
    StrictMono (seqA b) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [seqA_succ]
  have hpos := hb.seqA_pos k
  have h2 := hb.two_le (Nat.succ_pos k)
  nlinarith

/-- Exponential lower bound `2 ^ k ≤ seqA b k` for admissible `b`. -/
theorem IsAdmissibleRadix.two_pow_le_seqA {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    2 ^ k ≤ seqA b k := by
  rw [seqA_eq_mixedRadixProd hb.zero_eq]
  exact Nat.two_pow_le_mixedRadixProd hb.two_le_shiftRadix k

/-- Divergence of `seqA b` to `+∞` for admissible `b`. -/
theorem IsAdmissibleRadix.tendsto_seqA_atTop {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) :
    Tendsto (seqA b) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨N, fun k hk ↦ ?_⟩
  exact (hk.trans Nat.lt_two_pow_self.le).trans (hb.two_pow_le_seqA k)

end Radix

/-! ### 2. Additive complements `A, B` and extremal sequences `y_k, z_k` -/

section Complements

/-- Even-indexed Cantor complement `A` associated with radix sequence `b`. -/
def compA (b : ℕ → ℕ) : Set ℕ := Set.mixedRadixEvenSet (shiftRadix b)

/-- Definitional unfolding of `compA`. -/
theorem compA_def (b : ℕ → ℕ) :
    compA b = Set.mixedRadixEvenSet (shiftRadix b) := (rfl)

/-- Odd-indexed Cantor complement `B` associated with radix sequence `b`. -/
def compB (b : ℕ → ℕ) : Set ℕ := Set.mixedRadixOddSet (shiftRadix b)

/-- Definitional unfolding of `compB`. -/
theorem compB_def (b : ℕ → ℕ) :
    compB b = Set.mixedRadixOddSet (shiftRadix b) := (rfl)

private lemma finset_sum_single_eval {b : ℕ → ℕ} (hb0 : b 0 = 1) (n : ℕ) (p : ℕ)
    (ε : ℕ → ℕ) :
    Nat.mixedRadixEval (shiftRadix b)
      (∑ j ∈ Finset.range (n + 1), Finsupp.single (2 * j + p) (ε j)) =
      ∑ j ∈ Finset.range (n + 1), ε j * seqA b (2 * j + p) := by
  classical
  have hrec : ∀ s : Finset ℕ,
      Nat.mixedRadixEval (shiftRadix b)
        (∑ j ∈ s, Finsupp.single (2 * j + p) (ε j)) =
        ∑ j ∈ s, ε j * seqA b (2 * j + p) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Nat.mixedRadixEval_def, Finsupp.sum_add_index'
        (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      have h1 : Nat.mixedRadixEval (shiftRadix b) (Finsupp.single (2 * a + p) (ε a)) =
          ε a * seqA b (2 * a + p) := by
        rw [Nat.mixedRadixEval_single, seqA_eq_mixedRadixProd hb0]
      rw [← Nat.mixedRadixEval_def, ← Nat.mixedRadixEval_def, h1, ih, Finset.sum_insert ha]
  exact hrec (Finset.range (n + 1))

private lemma finset_sum_single_apply (n p : ℕ) (hp : p < 2) (ε : ℕ → ℕ) (i : ℕ) :
    (∑ j ∈ Finset.range (n + 1), Finsupp.single (2 * j + p) (ε j)) i =
      if i % 2 = p ∧ (i - p) / 2 ≤ n ∧ p ≤ i then ε ((i - p) / 2) else 0 := by
  classical
  have hsum : ∀ s : Finset ℕ,
      (∑ j ∈ s, Finsupp.single (2 * j + p) (ε j)) i =
        ∑ j ∈ s, (Finsupp.single (2 * j + p) (ε j)) i := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
  rw [hsum]
  split_ifs with hi
  · refine (Finset.sum_eq_single ((i - p) / 2) (fun j _ hne ↦ ?_) (fun hmem ↦ ?_)).trans ?_
    · rw [Finsupp.single_apply]; split_ifs with heq
      · exact (hne (by omega)).elim
      · rfl
    · exfalso; exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2.1))
    · rw [Finsupp.single_apply]; split_ifs with heq
      · rfl
      · exfalso; exact heq (by omega)
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Finsupp.single_apply]; split_ifs with heq
    · exfalso; apply hi; exact ⟨by omega, by omega, by omega⟩
    · rfl

/-- Finite-sum membership characterization for `compA b`. -/
theorem IsAdmissibleRadix.mem_compA_iff {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {x : ℕ} :
    x ∈ compA b ↔ ∃ (n : ℕ) (ε : ℕ → ℕ), (∀ j ≤ n, ε j ≤ b (2 * j + 1) - 1) ∧
      ∑ j ∈ Finset.range (n + 1), ε j * seqA b (2 * j) = x := by
  rw [compA_def, Set.mem_mixedRadixEvenSet_iff]
  constructor
  · rintro ⟨d, hd_lt, hd_odd, rfl⟩
    let S : ℕ := (d.support.sup id) / 2
    refine ⟨S, fun j ↦ d (2 * j), fun j _ ↦ Nat.le_pred_of_lt (hd_lt (2 * j)), ?_⟩
    rw [Nat.mixedRadixEval_def, Finsupp.sum]
    have hsub : d.support ⊆ (Finset.range (S + 1)).image (2 * ·) := by
      intro i hi
      have hile : i ≤ d.support.sup id := Finset.le_sup (f := id) hi
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
      · exact False.elim ((Finsupp.mem_support_iff.mp hi) (hd_odd j))
    rw [Finset.sum_subset hsub (fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, zero_mul])]
    rw [Finset.sum_image (fun a _ c _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [seqA_eq_mixedRadixProd hb.zero_eq (2 * j)]
  · rintro ⟨n, ε, hε_le, rfl⟩
    let d : ℕ →₀ ℕ := ∑ j ∈ Finset.range (n + 1), Finsupp.single (2 * j + 0) (ε j)
    refine ⟨d, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · dsimp only [d]; rw [finset_sum_single_apply n 0 (by decide) ε i]
      split_ifs with hi
      · rcases hi with ⟨hmod, hle_n, _⟩
        have hle := hε_le ((i - 0) / 2) hle_n
        have h2 := hb.two_le_shiftRadix i
        have hidx : 2 * ((i - 0) / 2) + 1 = i + 1 := by omega
        rw [hidx] at hle
        rw [shiftRadix_apply] at h2 ⊢; omega
      · exact Nat.zero_lt_of_lt (hb.two_le_shiftRadix i)
    · dsimp only [d]; rw [finset_sum_single_apply n 0 (by decide) ε (2 * i + 1)]
      simp
    · dsimp only [d]; simpa using finset_sum_single_eval hb.zero_eq n 0 ε

/-- Finite-sum membership characterization for `compB b`. -/
theorem IsAdmissibleRadix.mem_compB_iff {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {x : ℕ} :
    x ∈ compB b ↔ ∃ (n : ℕ) (ε : ℕ → ℕ), (∀ j ≤ n, ε j ≤ b (2 * j + 2) - 1) ∧
      ∑ j ∈ Finset.range (n + 1), ε j * seqA b (2 * j + 1) = x := by
  rw [compB_def, Set.mem_mixedRadixOddSet_iff]
  constructor
  · rintro ⟨d, hd_lt, hd_even, rfl⟩
    let S : ℕ := (d.support.sup id) / 2
    refine ⟨S, fun j ↦ d (2 * j + 1), fun j _ ↦ Nat.le_pred_of_lt (hd_lt (2 * j + 1)), ?_⟩
    rw [Nat.mixedRadixEval_def, Finsupp.sum]
    have hsub : d.support ⊆ (Finset.range (S + 1)).image (fun j ↦ 2 * j + 1) := by
      intro i hi
      have hile : i ≤ d.support.sup id := Finset.le_sup (f := id) hi
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact False.elim ((Finsupp.mem_support_iff.mp hi) (by
          rw [show j + j = 2 * j by omega]; exact hd_even j))
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
    rw [Finset.sum_subset hsub (fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, zero_mul])]
    rw [Finset.sum_image (fun a _ c _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [seqA_eq_mixedRadixProd hb.zero_eq (2 * j + 1)]
  · rintro ⟨n, ε, hε_le, rfl⟩
    let d : ℕ →₀ ℕ := ∑ j ∈ Finset.range (n + 1), Finsupp.single (2 * j + 1) (ε j)
    refine ⟨d, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · dsimp only [d]; rw [finset_sum_single_apply n 1 (by decide) ε i]
      split_ifs with hi
      · rcases hi with ⟨hmod, hle_n, hge1⟩
        have hle := hε_le ((i - 1) / 2) hle_n
        have h2 := hb.two_le_shiftRadix i
        have hidx : 2 * ((i - 1) / 2) + 2 = i + 1 := by omega
        rw [hidx] at hle
        rw [shiftRadix_apply] at h2 ⊢; omega
      · exact Nat.zero_lt_of_lt (hb.two_le_shiftRadix i)
    · dsimp only [d]; rw [finset_sum_single_apply n 1 (by decide) ε (2 * i)]
      simp
    · dsimp only [d]; exact finset_sum_single_eval hb.zero_eq n 1 ε

/-- Infinitude of `compA b` for admissible `b`. -/
theorem IsAdmissibleRadix.compA_infinite {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) :
    (compA b).Infinite :=
  Set.mixedRadixEvenSet_infinite hb.two_le_shiftRadix

/-- Infinitude of `compB b` for admissible `b`. -/
theorem IsAdmissibleRadix.compB_infinite {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) :
    (compB b).Infinite :=
  Set.mixedRadixOddSet_infinite hb.two_le_shiftRadix

/-- `(compA b, compB b)` is a perfect additive complement for admissible `b`. -/
theorem IsAdmissibleRadix.compA_isPerfectAdditiveComplement_compB {b : ℕ → ℕ}
    (hb : IsAdmissibleRadix b) :
    (compA b).IsPerfectAdditiveComplement (compB b) :=
  Set.isPerfectAdditiveComplement_mixedRadixEvenSet_oddSet hb.two_le_shiftRadix

/-- `(compA b, compB b)` is an asymptotic additive complement for admissible `b`. -/
theorem IsAdmissibleRadix.compA_isAdditiveComplement_compB {b : ℕ → ℕ}
    (hb : IsAdmissibleRadix b) :
    (compA b).IsAdditiveComplement (compB b) :=
  hb.compA_isPerfectAdditiveComplement_compB.isAdditiveComplement

/-- Extremal sequence `y_k = ∑_{i < k} (b_{2i+1} - 1) a_{2i} + a_{2k}`. -/
def seqY (b : ℕ → ℕ) (k : ℕ) : ℕ :=
  (∑ i ∈ Finset.range k, (b (2 * i + 1) - 1) * seqA b (2 * i)) + seqA b (2 * k)

/-- Definitional unfolding of `seqY`. -/
theorem seqY_def (b : ℕ → ℕ) (k : ℕ) :
    seqY b k = (∑ i ∈ Finset.range k, (b (2 * i + 1) - 1) * seqA b (2 * i)) + seqA b (2 * k) :=
  (rfl)

/-- Bridge expressing `seqY b k` via `Nat.mixedRadixEvenPrefixMax (shiftRadix b) k`. -/
theorem seqY_eq_evenPrefixMax_add {b : ℕ → ℕ} (hb0 : b 0 = 1) (k : ℕ) :
    seqY b k = Nat.mixedRadixEvenPrefixMax (shiftRadix b) k + seqA b (2 * k) := by
  rw [seqY_def, Nat.mixedRadixEvenPrefixMax_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shiftRadix_apply, seqA_eq_mixedRadixProd hb0 (2 * i)]

/-- Extremal sequence `z_k = ∑_{i < k} (b_{2i+2} - 1) a_{2i+1} + a_{2k+1}`. -/
def seqZ (b : ℕ → ℕ) (k : ℕ) : ℕ :=
  (∑ i ∈ Finset.range k, (b (2 * i + 2) - 1) * seqA b (2 * i + 1)) + seqA b (2 * k + 1)

/-- Definitional unfolding of `seqZ`. -/
theorem seqZ_def (b : ℕ → ℕ) (k : ℕ) :
    seqZ b k =
      (∑ i ∈ Finset.range k, (b (2 * i + 2) - 1) * seqA b (2 * i + 1)) + seqA b (2 * k + 1) :=
  (rfl)

/-- Bridge expressing `seqZ b k` via `Nat.mixedRadixOddPrefixMax (shiftRadix b) k`. -/
theorem seqZ_eq_oddPrefixMax_add {b : ℕ → ℕ} (hb0 : b 0 = 1) (k : ℕ) :
    seqZ b k = Nat.mixedRadixOddPrefixMax (shiftRadix b) k + seqA b (2 * k + 1) := by
  rw [seqZ_def, Nat.mixedRadixOddPrefixMax_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shiftRadix_apply, seqA_eq_mixedRadixProd hb0 (2 * i + 1)]

/-- `seqY b k ∈ compA b` for all `k` when `b` is admissible. -/
theorem IsAdmissibleRadix.seqY_mem_compA {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    seqY b k ∈ compA b := by
  rw [hb.mem_compA_iff]
  refine ⟨k, fun j ↦ if j < k then b (2 * j + 1) - 1 else 1, fun j _ ↦ ?_, ?_⟩
  · dsimp only; split_ifs
    · exact le_rfl
    · have h2 := hb.two_le (show 1 ≤ 2 * j + 1 by omega); omega
  · rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, one_mul]
    rw [seqY_def]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp [hj]

/-- `seqZ b k ∈ compB b` for all `k` when `b` is admissible. -/
theorem IsAdmissibleRadix.seqZ_mem_compB {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    seqZ b k ∈ compB b := by
  rw [hb.mem_compB_iff]
  refine ⟨k, fun j ↦ if j < k then b (2 * j + 2) - 1 else 1, fun j _ ↦ ?_, ?_⟩
  · dsimp only; split_ifs
    · exact le_rfl
    · have h2 := hb.two_le (show 1 ≤ 2 * j + 2 by omega); omega
  · rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, one_mul]
    rw [seqZ_def]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp [hj]

/-- Lower bound `seqA b (2 * k) ≤ seqY b k`. -/
theorem seqA_le_seqY (b : ℕ → ℕ) (k : ℕ) : seqA b (2 * k) ≤ seqY b k := by
  rw [seqY_def]; exact Nat.le_add_left _ _

/-- Lower bound `seqA b (2 * k + 1) ≤ seqZ b k`. -/
theorem seqA_le_seqZ (b : ℕ → ℕ) (k : ℕ) : seqA b (2 * k + 1) ≤ seqZ b k := by
  rw [seqZ_def]; exact Nat.le_add_left _ _

/-- Positivity of `seqY b k` for admissible `b`. -/
theorem IsAdmissibleRadix.seqY_pos {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    0 < seqY b k :=
  lt_of_lt_of_le (hb.seqA_pos (2 * k)) (seqA_le_seqY b k)

/-- Positivity of `seqZ b k` for admissible `b`. -/
theorem IsAdmissibleRadix.seqZ_pos {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    0 < seqZ b k :=
  lt_of_lt_of_le (hb.seqA_pos (2 * k + 1)) (seqA_le_seqZ b k)

private lemma evenPrefixMax_lt_seqA {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    Nat.mixedRadixEvenPrefixMax (shiftRadix b) k < seqA b (2 * k) := by
  rw [Nat.mixedRadixEvenPrefixMax_def, seqA_eq_mixedRadixProd hb.zero_eq (2 * k)]
  have htel := Nat.one_add_sum_pred_mul_mixedRadixProd (m := shiftRadix b) (k := 2 * k)
    fun i _ ↦ Nat.one_le_of_lt (hb.two_le_shiftRadix i)
  have hsub : ∑ i ∈ Finset.range k, (shiftRadix b (2 * i) - 1) * Nat.mixedRadixProd (shiftRadix b)
      (2 * i) ≤ ∑ i ∈ Finset.range (2 * k), (shiftRadix b i - 1) *
        Nat.mixedRadixProd (shiftRadix b) i := by
    rw [← Finset.sum_image (f := fun i ↦ (shiftRadix b i - 1) *
        Nat.mixedRadixProd (shiftRadix b) i) (g := (2 * ·)) (fun a _ c _ h ↦ by
          dsimp only at h; omega)]
    refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢; omega
  omega

private lemma oddPrefixMax_lt_seqA {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    Nat.mixedRadixOddPrefixMax (shiftRadix b) k < seqA b (2 * k + 1) := by
  rw [Nat.mixedRadixOddPrefixMax_def, seqA_eq_mixedRadixProd hb.zero_eq (2 * k + 1)]
  have htel := Nat.one_add_sum_pred_mul_mixedRadixProd (m := shiftRadix b) (k := 2 * k + 1)
    fun i _ ↦ Nat.one_le_of_lt (hb.two_le_shiftRadix i)
  have hsub : ∑ i ∈ Finset.range k, (shiftRadix b (2 * i + 1) - 1) *
      Nat.mixedRadixProd (shiftRadix b) (2 * i + 1) ≤
      ∑ i ∈ Finset.range (2 * k + 1), (shiftRadix b i - 1) *
        Nat.mixedRadixProd (shiftRadix b) i := by
    rw [← Finset.sum_image (f := fun i ↦ (shiftRadix b i - 1) *
        Nat.mixedRadixProd (shiftRadix b) i) (g := fun j ↦ 2 * j + 1)
        (fun a _ c _ h ↦ by dsimp only at h; omega)]
    refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢; omega
  omega

/-- Upper bound `seqY b k < 2 * seqA b (2 * k)` and `seqY b k < seqA b (2 * k + 1)`. -/
theorem IsAdmissibleRadix.seqY_lt {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    seqY b k < 2 * seqA b (2 * k) ∧ seqY b k < seqA b (2 * k + 1) := by
  rw [seqY_eq_evenPrefixMax_add hb.zero_eq]
  have h1 := evenPrefixMax_lt_seqA hb k
  have h2 : 2 * seqA b (2 * k) ≤ seqA b (2 * k + 1) := by
    rw [seqA_succ b (2 * k), mul_comm (seqA b (2 * k))]
    exact Nat.mul_le_mul_right _ (hb.two_le (by omega))
  omega

/-- Upper bound `seqZ b k < 2 * seqA b (2 * k + 1)` and `seqZ b k < seqA b (2 * k + 2)`. -/
theorem IsAdmissibleRadix.seqZ_lt {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    seqZ b k < 2 * seqA b (2 * k + 1) ∧ seqZ b k < seqA b (2 * k + 2) := by
  rw [seqZ_eq_oddPrefixMax_add hb.zero_eq]
  have h1 := oddPrefixMax_lt_seqA hb k
  have h2 : 2 * seqA b (2 * k + 1) ≤ seqA b (2 * k + 2) := by
    rw [seqA_succ b (2 * k + 1), mul_comm (seqA b (2 * k + 1))]
    exact Nat.mul_le_mul_right _ (hb.two_le (by omega))
  omega

/-- Divergence of `seqY b` to `+∞` for admissible `b`. -/
theorem IsAdmissibleRadix.tendsto_seqY_atTop {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) :
    Tendsto (seqY b) atTop atTop :=
  tendsto_atTop_mono (seqA_le_seqY b) (hb.tendsto_seqA_atTop.comp
    (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩))

/-- Divergence of `seqZ b` to `+∞` for admissible `b`. -/
theorem IsAdmissibleRadix.tendsto_seqZ_atTop {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) :
    Tendsto (seqZ b) atTop atTop :=
  tendsto_atTop_mono (seqA_le_seqZ b) (hb.tendsto_seqA_atTop.comp
    (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩))

end Complements

/-! ### 3. Definitions of `D_k`, `D_k^*`, `ratioAB`, and `\mathcal{L}` -/

section LimitDefinitions

/-- Alternating reciprocal product `D_k = ∑_{i=0}^{k-1} (-1)^i / (∏_{j=0}^i b_{k-j})`. -/
noncomputable def termD (b : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / ∏ j ∈ Finset.range (i + 1), (b (k - j) : ℝ)

/-- Definitional unfolding of `termD`. -/
theorem termD_def (b : ℕ → ℕ) (k : ℕ) :
    termD b k =
      ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / ∏ j ∈ Finset.range (i + 1), (b (k - j) : ℝ) :=
  (rfl)

@[simp, grind =]
theorem termD_zero (b : ℕ → ℕ) : termD b 0 = 0 := by
  simp [termD_def]

/-- Evaluation of `termD b 1`. -/
theorem termD_one (b : ℕ → ℕ) : termD b 1 = 1 / (b 1 : ℝ) := by
  simp [termD_def]

/-- Modified alternating sum `D_k^*`: `D_{2m}^* = D_{2m}` and
`D_{2m+1}^* = D_{2m+1} - 1 / (b_1 ⋯ b_{2m+1})`. -/
noncomputable def termDStar (b : ℕ → ℕ) (k : ℕ) : ℝ :=
  if Even k then termD b k else termD b k - 1 / ∏ j ∈ Finset.range k, (b (j + 1) : ℝ)

/-- Definitional unfolding of `termDStar`. -/
theorem termDStar_def (b : ℕ → ℕ) (k : ℕ) :
    termDStar b k =
      if Even k then termD b k else termD b k - 1 / ∏ j ∈ Finset.range k, (b (j + 1) : ℝ) :=
  (rfl)

@[simp]
theorem termDStar_even (b : ℕ → ℕ) (k : ℕ) : termDStar b (2 * k) = termD b (2 * k) := by
  simp [termDStar_def]

/-- Odd-index formula `D_{2k+1}^* = D_{2k+1} - 1 / a_{2k+1}`. -/
theorem termDStar_odd {b : ℕ → ℕ} (hb0 : b 0 = 1) (k : ℕ) :
    termDStar b (2 * k + 1) = termD b (2 * k + 1) - 1 / (seqA b (2 * k + 1) : ℝ) := by
  rw [termDStar_def, ite_eq_right (Nat.not_even_two_mul_add_one k)]
  congr 2
  rw [seqA_eq_mixedRadixProd hb0, Nat.mixedRadixProd_def]
  simp [shiftRadix_apply]

/-- Truncated sum formula `D_{2k+1}^* = ∑_{i < 2k} (-1)^i / (∏_{j ≤ i} b_{2k+1-j})`. -/
theorem termDStar_odd_eq_sum {b : ℕ → ℕ} (k : ℕ) :
    termDStar b (2 * k + 1) =
      ∑ i ∈ Finset.range (2 * k),
        (-1 : ℝ) ^ i / ∏ j ∈ Finset.range (i + 1), (b (2 * k + 1 - j) : ℝ) := by
  rw [termDStar_def, ite_eq_right (Nat.not_even_two_mul_add_one k), termD_def,
    Finset.sum_range_succ]
  have heven : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
  have hprod : ∏ j ∈ Finset.range (2 * k + 1), (b (2 * k + 1 - j) : ℝ) =
      ∏ j ∈ Finset.range (2 * k + 1), (b (j + 1) : ℝ) := by
    refine Finset.prod_bij (fun j _ ↦ 2 * k - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨2 * k - m, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_range] at hj; congr 2; omega
  rw [heven, hprod, add_sub_cancel_right]

/-- Normalized counting product `(A.realCount x * B.realCount x : ℝ) / x`. -/
noncomputable def ratioAB (A B : Set ℕ) (x : ℝ) : ℝ :=
  (A.realCount x * B.realCount x : ℝ) / x

/-- Definitional unfolding of `ratioAB`. -/
theorem ratioAB_def (A B : Set ℕ) (x : ℝ) :
    ratioAB A B x = (A.realCount x * B.realCount x : ℝ) / x := (rfl)

@[simp, grind =]
theorem ratioAB_natCast (A B : Set ℕ) (n : ℕ) :
    ratioAB A B (n : ℝ) = (A.natCount n * B.natCount n : ℝ) / (n : ℝ) := by
  simp [ratioAB_def]

/-- `EReal`-valued normalized counting product `(ratioAB A B x : EReal)`. -/
noncomputable def erealRatioAB (A B : Set ℕ) (x : ℝ) : EReal :=
  (ratioAB A B x : EReal)

/-- Definitional unfolding of `erealRatioAB`. -/
theorem erealRatioAB_def (A B : Set ℕ) (x : ℝ) :
    erealRatioAB A B x = (ratioAB A B x : EReal) := (rfl)

/-- The set `\mathcal{L}` of finite limit superiors `limsup_{x → +∞} A(x)B(x)/x` over infinite
additive complements `(A, B)` satisfying `A(x)B(x) - x = 1` for infinitely many `x`. -/
def scriptL : Set ℝ :=
  { r : ℝ | ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ A.IsAdditiveComplement B ∧
      limsup (erealRatioAB A B) atTop = (r : EReal) ∧
      {x : ℝ | (A.realCount x : ℝ) * (B.realCount x : ℝ) - x = 1}.Infinite }

/-- Definitional unfolding of `scriptL`. -/
theorem scriptL_def :
    scriptL = { r : ℝ | ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ A.IsAdditiveComplement B ∧
        limsup (erealRatioAB A B) atTop = (r : EReal) ∧
        {x : ℝ | (A.realCount x : ℝ) * (B.realCount x : ℝ) - x = 1}.Infinite } := (rfl)

@[simp]
theorem mem_scriptL_iff {r : ℝ} :
    r ∈ scriptL ↔ ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ A.IsAdditiveComplement B ∧
        limsup (erealRatioAB A B) atTop = (r : EReal) ∧
        {x : ℝ | (A.realCount x : ℝ) * (B.realCount x : ℝ) - x = 1}.Infinite := Iff.rfl

end LimitDefinitions

end Papers.arxiv_2205_04128
