module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Biswas, "Prasatul Matrix: A Direct
   Comparison Approach for Analyzing Evolutionary Optimization Algorithms", arXiv:2212.00671
   (v1), https://arxiv.org/abs/2212.00671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00671.Measures

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The $\mathcal{L}$-Matrix Algorithm and Errata Counterexamples

Formalization of Algorithm 1 ($\mathcal{L}$-Matrix Algorithm, `bare_jrnl_main.tex:395-463`) and
explicit Lean counterexamples documenting the statement discrepancies in `arXiv:2212.00671v1`:

1. **Single-pass $\mathcal{L}$-Matrix algorithm**: `lMatrixStep`, `stepCounterIdx`,
   `lMatrixCounters` (folding in $n$ steps over `List.finRange n`), and `lMatrixAlgorithm`
   assembling the $3 \times 3$ matrix via the row-major indexing $k = 3i + j$ (1-based
   $3(i - 1) + j$).
2. **Exact correctness**: whenever $O \le U_b$, `lMatrixAlgorithm p q = prasatulMatrix O p q`
   (`lMatrixAlgorithm_eq_prasatulMatrix`), and the nine loop counters sum to $n$
   (`sum_lMatrixCounters`).
3. **Compiling counterexamples to source typos**:
   - `exists_literalKTrace_gt_one`: literal trace denominator $\sum \mathcal{L}_{ii}$ in
     Section 2.4 (`eq (320)`) yields $K_1^o = 2 > 1$ on a monotone two-trial instance.
   - `exists_literalLMatrixAlgorithm_ne_prasatulMatrix`: literal index assignment $k = i + j - 1$
     in Algorithm 1 (`line 458`) fails to equal `prasatulMatrix` on a monotone one-trial
     instance.

## Main declarations

- `Papers.arxiv_2212_00671.lMatrixStep`, `Papers.arxiv_2212_00671.stepCounterIdx`,
  `Papers.arxiv_2212_00671.lMatrixCounters`, `Papers.arxiv_2212_00671.lMatrixAlgorithm`,
  `Papers.arxiv_2212_00671.literalLMatrixAlgorithm`.
- `Papers.arxiv_2212_00671.sum_lMatrixCounters`,
  `Papers.arxiv_2212_00671.lMatrixAlgorithm_eq_prasatulMatrix`.
- `Papers.arxiv_2212_00671.exists_literalKTrace_gt_one`,
  `Papers.arxiv_2212_00671.exists_literalLMatrixAlgorithm_ne_prasatulMatrix`.

## Source correspondence

From `bare_jrnl_main.tex` (`arXiv:2212.00671v1`):
- Algorithm 1 (lines 395–463): `lMatrixStep`, `lMatrixCounters`, `lMatrixAlgorithm`, and
  `lMatrixAlgorithm_eq_prasatulMatrix`.

## Formalization Notes

See `README.md#formalization-notes` for `arXiv:2212.00671v1` notes on the trace denominator
typo $\sum \mathcal{L}_{ii}$ in Section 2.4 and the $k \gets i + j - 1$ indexing typo in
Algorithm 1.
-/

public section

namespace Papers.arxiv_2212_00671

open scoped BigOperators

/-! ### Single-Pass L-Matrix Algorithm (Algorithm 1) -/

section LMatrixAlgorithm

/-- Helper updating one counter coordinate `idx : Fin 9` by `+1`. -/
private def incCounter (c : Fin 9 → ℕ) (idx : Fin 9) : Fin 9 → ℕ :=
  fun k ↦ if k = idx then c k + 1 else c k

/-- One iteration step of the single-pass $\mathcal{L}$-matrix procedure classifying a single
trial pair `(pi, qi)` against `ub` ($U_b$), `um` ($U_\sigma$), and `uw` ($U_w$) and incrementing
the corresponding counter in `Fin 9 → ℕ` (where `0..8` correspond to 1-based `c_1..c_9`). -/
noncomputable def lMatrixStep (ub um uw pi qi : ℝ) (c : Fin 9 → ℕ) : Fin 9 → ℕ := by
  classical
  exact
    if pi ≤ ub then
      if pi < qi then incCounter c 0
      else if pi = qi then incCounter c 3
      else incCounter c 6
    else if pi ≤ um then
      if pi < qi then incCounter c 1
      else if pi = qi then incCounter c 4
      else incCounter c 7
    else if pi ≤ uw then
      if pi < qi then incCounter c 2
      else if pi = qi then incCounter c 5
      else incCounter c 8
    else c

/-- Counter index `Fin 9` assigned to a trial pair `(pi, qi)` relative to `(ub, um, uw)`. -/
noncomputable def stepCounterIdx (ub um uw pi qi : ℝ) : Option (Fin 9) := by
  classical
  exact
    if pi ≤ ub then
      if pi < qi then some 0
      else if pi = qi then some 3
      else some 6
    else if pi ≤ um then
      if pi < qi then some 1
      else if pi = qi then some 4
      else some 7
    else if pi ≤ uw then
      if pi < qi then some 2
      else if pi = qi then some 5
      else some 8
    else none

/-- Coordinatewise characterization of `lMatrixStep` in terms of `stepCounterIdx`. -/
theorem lMatrixStep_apply (ub um uw pi qi : ℝ) (c : Fin 9 → ℕ) (k : Fin 9) :
    lMatrixStep ub um uw pi qi c k =
      c k + if stepCounterIdx ub um uw pi qi = some k then 1 else 0 := by
  classical
  simp only [lMatrixStep, stepCounterIdx]
  split_ifs <;> simp_all [incCounter, eq_comm]

/-- Single-pass accumulation of the nine counters `c_1..c_9` (indexed `0..8`) across all `n`
trials in `List.finRange n`. -/
noncomputable def lMatrixCounters {n : ℕ} [NeZero n] (p q : Fin n → ℝ) : Fin 9 → ℕ :=
  (List.finRange n).foldl
    (fun c i ↦ lMatrixStep (universeBest p q) (universeMean p q) (universeWorst p q) (p i) (q i) c)
    (fun _ ↦ 0)

/-- Evaluation of a `foldl` of `lMatrixStep` along an arbitrary list of trial indices. -/
private lemma foldl_lMatrixStep_apply {n : ℕ} (ub um uw : ℝ) (p q : Fin n → ℝ)
    (xs : List (Fin n)) (c0 : Fin 9 → ℕ) (k : Fin 9) :
    (xs.foldl (fun c i ↦ lMatrixStep ub um uw (p i) (q i) c) c0) k =
      c0 k + xs.countP (fun i ↦ decide (stepCounterIdx ub um uw (p i) (q i) = some k)) := by
  induction xs generalizing c0 with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldl_cons, List.countP_cons]
    rw [ih, lMatrixStep_apply]
    by_cases h : stepCounterIdx ub um uw (p i) (q i) = some k
    · simp only [h, ↓reduceIte, decide_true]
      omega
    · simp [h]

/-- Exact count characterization of `lMatrixCounters` as a `Finset` cardinality over `Fin n`. -/
theorem lMatrixCounters_apply {n : ℕ} [NeZero n] (p q : Fin n → ℝ) (k : Fin 9) :
    lMatrixCounters p q k =
      (Finset.univ.filter fun i : Fin n ↦
        stepCounterIdx (universeBest p q) (universeMean p q) (universeWorst p q) (p i) (q i) =
          some k).card := by
  rw [lMatrixCounters, foldl_lMatrixStep_apply, zero_add, List.countP_eq_length_filter]
  have hfilt_nodup : ((List.finRange n).filter
      (fun i ↦ decide (stepCounterIdx (universeBest p q) (universeMean p q)
        (universeWorst p q) (p i) (q i) = some k))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hfilt_nodup]
  congr 1
  ext i
  simp

/-- Row-major assembly of the $3 \times 3$ matrix from the nine counters (`k = 3i + j`,
corresponding to 1-based $k = 3(i - 1) + j$). -/
noncomputable def lMatrixAlgorithm {n : ℕ} [NeZero n] (p q : Fin n → ℝ) :
    Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ lMatrixCounters p q ⟨3 * i.val + j.val, by omega⟩

/-- Evaluation lemma for `lMatrixAlgorithm`. -/
@[simp, grind =]
lemma lMatrixAlgorithm_apply {n : ℕ} [NeZero n] (p q : Fin n → ℝ) (i j : Fin 3) :
    lMatrixAlgorithm p q i j = lMatrixCounters p q ⟨3 * i.val + j.val, by omega⟩ := by
  rfl

/-- Helper membership characterization of `comparabilityLevel` by matching on `r : Fin 3`. -/
private lemma mem_comparabilityLevel_iff {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) (r : Fin 3) :
    i ∈ comparabilityLevel p q r ↔
      (r = 0 ∧ p i < q i) ∨ (r = 1 ∧ p i = q i) ∨ (r = 2 ∧ q i < p i) := by
  fin_cases r <;> simp

/-- Helper membership characterization of `optimalityLevel` by matching on `s : Fin 3`. -/
private lemma mem_optimalityLevel_iff {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ)
    (i : Fin n) (s : Fin 3) :
    i ∈ optimalityLevel O p q s ↔
      (s = 0 ∧ O ≤ p i ∧ p i ≤ universeBest p q) ∨
        (s = 1 ∧ universeBest p q < p i ∧ p i ≤ universeMean p q) ∨
        (s = 2 ∧ universeMean p q < p i ∧ p i ≤ universeWorst p q) := by
  fin_cases s <;> simp

/-- Uniqueness of the `(r, s)` index encoding in `Fin 9`. -/
private lemma fin9_mk_eq_iff (r s r0 s0 : Fin 3) :
    (⟨3 * r.val + s.val, by omega⟩ : Fin 9) = ⟨3 * r0.val + s0.val, by omega⟩ ↔
      r = r0 ∧ s = s0 := by
  fin_cases r <;> fin_cases s <;> fin_cases r0 <;> fin_cases s0 <;> decide

/-- Each trial index `i` produces a unique cell `(r0, s0)` matched by both `stepCounterIdx`
and `comparabilityLevel p q r0 ∩ optimalityLevel O p q s0`. -/
private lemma stepCounterIdx_unique_pair {n : ℕ} [NeZero n] {O : ℝ} {p q : Fin n → ℝ}
    (hO : O ≤ universeBest p q) (i : Fin n) :
    ∃ r0 s0 : Fin 3,
      stepCounterIdx (universeBest p q) (universeMean p q) (universeWorst p q) (p i) (q i) =
        some ⟨3 * r0.val + s0.val, by omega⟩ ∧
      i ∈ comparabilityLevel p q r0 ∩ optimalityLevel O p q s0 := by
  have hlb : universeBest p q ≤ p i := universeBest_le_left p q i
  have hub : p i ≤ universeWorst p q := left_le_universeWorst p q i
  have hOpi : O ≤ p i := hO.trans hlb
  dsimp only [stepCounterIdx]
  by_cases h1 : p i ≤ universeBest p q
  · rcases lt_trichotomy (p i) (q i) with hlt | heq | hgt
    · refine ⟨0, 0, ?_, Finset.mem_inter.mpr ⟨by simp [hlt], by simp [hOpi, h1]⟩⟩
      split_ifs; rfl
    · refine ⟨1, 0, ?_, Finset.mem_inter.mpr ⟨by simp [heq], by simp [hOpi, h1]⟩⟩
      split_ifs <;> first | rfl | (exfalso; linarith)
    · refine ⟨2, 0, ?_, Finset.mem_inter.mpr ⟨by simp [hgt], by simp [hOpi, h1]⟩⟩
      split_ifs <;> first | rfl | (exfalso; linarith)
  · have hgt1 : universeBest p q < p i := lt_of_not_ge h1
    by_cases h2 : p i ≤ universeMean p q
    · rcases lt_trichotomy (p i) (q i) with hlt | heq | hgt
      · refine ⟨0, 1, ?_, Finset.mem_inter.mpr ⟨by simp [hlt], by simp [hgt1, h2]⟩⟩
        split_ifs; rfl
      · refine ⟨1, 1, ?_, Finset.mem_inter.mpr ⟨by simp [heq], by simp [hgt1, h2]⟩⟩
        split_ifs <;> first | rfl | (exfalso; linarith)
      · refine ⟨2, 1, ?_, Finset.mem_inter.mpr ⟨by simp [hgt], by simp [hgt1, h2]⟩⟩
        split_ifs <;> first | rfl | (exfalso; linarith)
    · have hgt2 : universeMean p q < p i := lt_of_not_ge h2
      rcases lt_trichotomy (p i) (q i) with hlt | heq | hgt
      · refine ⟨0, 2, ?_, Finset.mem_inter.mpr ⟨by simp [hlt], by simp [hgt2, hub]⟩⟩
        split_ifs; rfl
      · refine ⟨1, 2, ?_, Finset.mem_inter.mpr ⟨by simp [heq], by simp [hgt2, hub]⟩⟩
        split_ifs <;> first | rfl | (exfalso; linarith)
      · refine ⟨2, 2, ?_, Finset.mem_inter.mpr ⟨by simp [hgt], by simp [hgt2, hub]⟩⟩
        split_ifs <;> first | rfl | (exfalso; linarith)

/-- Exact bridge between `stepCounterIdx` at row `r` / column `s` and membership in
`comparabilityLevel p q r ∩ optimalityLevel O p q s` whenever $O \le U_b$. -/
private lemma stepCounterIdx_eq_some_iff {n : ℕ} [NeZero n] {O : ℝ} {p q : Fin n → ℝ}
    (hO : O ≤ universeBest p q) (i : Fin n) (r s : Fin 3) :
    stepCounterIdx (universeBest p q) (universeMean p q) (universeWorst p q) (p i) (q i) =
        some ⟨3 * r.val + s.val, by omega⟩ ↔
      i ∈ comparabilityLevel p q r ∩ optimalityLevel O p q s := by
  obtain ⟨r0, s0, hstep, hmem0⟩ := stepCounterIdx_unique_pair hO i
  rw [hstep, Option.some.injEq, fin9_mk_eq_iff]
  rw [Finset.mem_inter] at hmem0 ⊢
  constructor
  · rintro ⟨rfl, rfl⟩
    exact hmem0
  · rintro ⟨hr, hs⟩
    have hr_eq : r0 = r := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_comparabilityLevel p q (Finset.mem_univ r0) (Finset.mem_univ r) hne)
        hmem0.1 hr
    have hs_eq : s0 = s := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_optimalityLevel O p q (Finset.mem_univ s0) (Finset.mem_univ s) hne)
        hmem0.2 hs
    exact ⟨hr_eq, hs_eq⟩

/-- Equivalence between the single-pass $\mathcal{L}$-matrix procedure and the partition-count
matrix: whenever $O \le U_b$, `lMatrixAlgorithm p q` equals `prasatulMatrix O p q`. -/
theorem lMatrixAlgorithm_eq_prasatulMatrix {n : ℕ} [NeZero n] {O : ℝ} {p q : Fin n → ℝ}
    (hO : O ≤ universeBest p q) :
    lMatrixAlgorithm p q = prasatulMatrix O p q := by
  classical
  ext r s
  rw [lMatrixAlgorithm_apply, lMatrixCounters_apply, prasatulMatrix_apply]
  congr 1
  ext i
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    stepCounterIdx_eq_some_iff hO i r s

/-- Row-major equivalence between `Fin 3 × Fin 3` and `Fin 9`. -/
private def fin3ProdEquivFin9 : Fin 3 × Fin 3 ≃ Fin 9 where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩)
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Conservation of total counter updates: the single $n$-iteration pass produces counts summing
to $n$. -/
theorem sum_lMatrixCounters {n : ℕ} [NeZero n] (p q : Fin n → ℝ) :
    ∑ k : Fin 9, lMatrixCounters p q k = n := by
  have hsum := sum_prasatulMatrix (O := universeBest p q) (p := p) (q := q) le_rfl
  rw [← lMatrixAlgorithm_eq_prasatulMatrix (O := universeBest p q) le_rfl] at hsum
  calc
    ∑ k : Fin 9, lMatrixCounters p q k
      = ∑ ij : Fin 3 × Fin 3, lMatrixCounters p q ⟨3 * ij.1.val + ij.2.val, by omega⟩ :=
        (Fintype.sum_equiv fin3ProdEquivFin9 _ _ (fun _ ↦ rfl)).symm
    _ = ∑ i : Fin 3, ∑ j : Fin 3, lMatrixAlgorithm p q i j := by
        rw [Fintype.sum_prod_type]
        simp only [lMatrixAlgorithm_apply]
    _ = n := hsum

end LMatrixAlgorithm

/-! ### Compiling Errata Counterexamples (`arXiv:2212.00671v1`) -/

section ErrataCounterexamples

/-- Anti-diagonal $3 \times 3$ matrix assembly reading counters at `i.val + j.val` (1-based
`i + j - 1`) instead of row-major `3 * i.val + j.val`. -/
noncomputable def literalLMatrixAlgorithm {n : ℕ} [NeZero n] (p q : Fin n → ℝ) :
    Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ lMatrixCounters p q ⟨i.val + j.val, by omega⟩

/-- Evaluation lemma for `literalLMatrixAlgorithm`. -/
@[simp, grind =]
lemma literalLMatrixAlgorithm_apply {n : ℕ} [NeZero n] (p q : Fin n → ℝ) (i j : Fin 3) :
    literalLMatrixAlgorithm p q i j = lMatrixCounters p q ⟨i.val + j.val, by omega⟩ := by
  rfl

/-- Witness showing that normalizing Overall Optimality by the diagonal trace `∑ L_{ii}`
can exceed `1` on a monotone two-trial finite search-space instance (`K_1^o = 2 > 1`). -/
theorem exists_literalKTrace_gt_one :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (f : S → ℝ) (xp xq : Fin 2 → S),
      Monotone (f ∘ xp) ∧ Monotone (f ∘ xq) ∧
        1 < literalOverallOptimalityTrace (prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq)) := by
  let f : Fin 2 → ℝ := ![0, 1]
  let xp : Fin 2 → Fin 2 := ![0, 0]
  let xq : Fin 2 → Fin 2 := ![0, 1]
  refine ⟨Fin 2, inferInstance, inferInstance, f, xp, xq, ?_, ?_, ?_⟩
  · intro i j _
    fin_cases i <;> fin_cases j <;> simp [f, xp]
  · intro i j hij
    have h01 : (f ∘ xq) 0 ≤ (f ∘ xq) 1 := by norm_num [f, xq]
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact h01
    · exact absurd hij (by decide)
    · exact le_rfl
  · have hopt : optima f = 0 := by
      apply le_antisymm (optima_le f 0)
      rw [le_optima_iff]; intro x; fin_cases x <;> norm_num [f]
    have hub : universeBest (f ∘ xp) (f ∘ xq) = 0 := by
      apply le_antisymm
      · have h := universeBest_le_left (f ∘ xp) (f ∘ xq) 0
        simpa [f, xp] using h
      · rw [le_universeBest_iff]
        exact ⟨fun i ↦ by fin_cases i <;> norm_num [f, xp],
          fun i ↦ by fin_cases i <;> norm_num [f, xq]⟩
    have huw : universeWorst (f ∘ xp) (f ∘ xq) = 1 := by
      apply le_antisymm
      · rw [universeWorst_le_iff]
        exact ⟨fun i ↦ by fin_cases i <;> norm_num [f, xp],
          fun i ↦ by fin_cases i <;> norm_num [f, xq]⟩
      · have h := right_le_universeWorst (f ∘ xp) (f ∘ xq) 1
        simpa [f, xq] using h
    have hum : universeMean (f ∘ xp) (f ∘ xq) = 1 / 4 := by
      rw [universeMean_eq_div, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [f, xp, xq]
    have hmat : ∀ i j : Fin 3,
        prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) i j =
          if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) then 1 else 0 := by
      intro i j
      rw [prasatulMatrix_apply]
      have hset : comparabilityLevel (f ∘ xp) (f ∘ xq) i ∩
          optimalityLevel (optima f) (f ∘ xp) (f ∘ xq) j =
          Finset.univ.filter fun k : Fin 2 ↦
            ((i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 0)) := by
        ext k
        rw [Finset.mem_inter, mem_comparabilityLevel_iff, mem_optimalityLevel_iff,
          hopt, hub, hum, huw, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [f, xp, xq]
      rw [hset]
      fin_cases i <;> fin_cases j <;> decide
    simp only [literalOverallOptimalityTrace_apply, literalKOptimalityLevelTrace_apply,
      matrixTrace_apply, hmat, Fin.sum_univ_three]
    norm_num

/-- Witness showing that assembling counters at `i.val + j.val` (1-based `i + j - 1`) disagrees
with `prasatulMatrix` on a monotone one-trial finite search-space instance. -/
theorem exists_literalLMatrixAlgorithm_ne_prasatulMatrix :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (f : S → ℝ) (xp xq : Fin 1 → S),
      Monotone (f ∘ xp) ∧ Monotone (f ∘ xq) ∧
        literalLMatrixAlgorithm (f ∘ xp) (f ∘ xq) ≠
          prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) := by
  let f : Fin 2 → ℝ := ![0, 1]
  let xp : Fin 1 → Fin 2 := fun _ ↦ 1
  let xq : Fin 1 → Fin 2 := fun _ ↦ 0
  refine ⟨Fin 2, inferInstance, inferInstance, f, xp, xq, monotone_const, monotone_const, ?_⟩
  have hL : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) = lMatrixAlgorithm (f ∘ xp) (f ∘ xq) :=
    (lMatrixAlgorithm_eq_prasatulMatrix (optima_le_universeBest f xp xq)).symm
  have h22_p : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 2 2 = 1 := by
    have hub : universeBest (f ∘ xp) (f ∘ xq) = 0 := by
      apply le_antisymm
      · have h := universeBest_le_right (f ∘ xp) (f ∘ xq) 0
        simpa [f, xq] using h
      · rw [le_universeBest_iff]
        exact ⟨fun _ ↦ by norm_num [f, xp], fun _ ↦ by norm_num [f, xq]⟩
    have huw : universeWorst (f ∘ xp) (f ∘ xq) = 1 := by
      apply le_antisymm
      · rw [universeWorst_le_iff]
        exact ⟨fun _ ↦ by norm_num [f, xp], fun _ ↦ by norm_num [f, xq]⟩
      · have h := left_le_universeWorst (f ∘ xp) (f ∘ xq) 0
        simpa [f, xp] using h
    have hum : universeMean (f ∘ xp) (f ∘ xq) = 1 / 2 := by
      rw [universeMean_eq_div]; norm_num [f, xp, xq]
    rw [prasatulMatrix_apply]
    have hset : comparabilityLevel (f ∘ xp) (f ∘ xq) 2 ∩
        optimalityLevel (optima f) (f ∘ xp) (f ∘ xq) 2 = {0} := by
      ext k
      rw [Finset.mem_inter, mem_comparabilityLevel_iff, mem_optimalityLevel_iff, hum, huw]
      fin_cases k
      simp [f, xp, xq]; norm_num
    rw [hset, Finset.card_singleton]
  have h11_p : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 1 1 = 0 := by
    have hdisj : comparabilityLevel (f ∘ xp) (f ∘ xq) 1 ∩
        optimalityLevel (optima f) (f ∘ xp) (f ∘ xq) 1 = ∅ := by
      ext k
      rw [Finset.mem_inter, mem_comparabilityLevel_iff, mem_optimalityLevel_iff]
      fin_cases k
      simp [f, xp, xq]
    rw [prasatulMatrix_apply, hdisj, Finset.card_empty]
  have h4_eq : lMatrixCounters (f ∘ xp) (f ∘ xq) 4 = 0 := by
    have h := congrArg (fun M ↦ M 1 1) hL
    simp only [lMatrixAlgorithm_apply] at h
    exact h.symm.trans h11_p
  intro heq
  have h22_lit := congrArg (fun M ↦ M 2 2) heq
  simp only [literalLMatrixAlgorithm_apply] at h22_lit
  have hidx : (⟨(2 : Fin 3).val + (2 : Fin 3).val, by omega⟩ : Fin 9) = 4 := by decide
  rw [hidx, h4_eq, h22_p] at h22_lit
  exact zero_ne_one h22_lit

end ErrataCounterexamples

end Papers.arxiv_2212_00671
