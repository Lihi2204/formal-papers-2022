module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyrios Deligkas, Michail Fasoulakis,
   Evangelos Markakis, "A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in
   Bimatrix Games", arXiv:2204.11525, https://arxiv.org/abs/2204.11525. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11525.Defs
public import CslibFrontier.GameTheory.Bimatrix.FNP
public import CslibFrontier.Computability.PolyTime.Int.Table
public import CslibFrontier.Foundations.Data.List.DotProduct
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integer-Cleared Bimatrix Games and Executable Matrix Arithmetic

This module bridges `Cslib.GameTheory.BimatrixCode` (rational payoff matrices with binary encodings)
to exact cleared-integer row tables (`clearMatA`, `clearMatB`, `transposeInt`, `matVecInt`,
`matBilinInt`), list extrema (`argminIdx`, `argmaxIdx`, `maxListInt`), and scaled mixed-strategy
vectors (`scaledVec`).

## Main definitions

* `Papers.arxiv_2204_11525.isNormalizedB`, `Papers.arxiv_2204_11525.IsNormalizedCode`:
  executable and propositional `[0, 1]`-normalization for `BimatrixCode`.
* `Papers.arxiv_2204_11525.clearMatA`, `Papers.arxiv_2204_11525.clearMatB`,
  `Papers.arxiv_2204_11525.transposeInt`, `Papers.arxiv_2204_11525.matVecInt`,
  `Papers.arxiv_2204_11525.matBilinInt`: exact integer matrix operations over `c.clearScale`.
* `Papers.arxiv_2204_11525.argminIdx`, `Papers.arxiv_2204_11525.argmaxIdx`,
  `Papers.arxiv_2204_11525.maxListInt`, `Papers.arxiv_2204_11525.unitVec`,
  `Papers.arxiv_2204_11525.scaledVec`: extrema, basis vectors, and scaled strategies.

## Main results

* `Papers.arxiv_2204_11525.isNormalizedCode_iff_isNormalizedB`,
  `Papers.arxiv_2204_11525.IsNormalizedCode.toGame_isNormalized`: decidability and game
  normalization.
* `Papers.arxiv_2204_11525.matVecInt_clearMatA_cast`,
  `Papers.arxiv_2204_11525.matVecInt_transposeB_cast`,
  `Papers.arxiv_2204_11525.matBilinInt_clearMatA_cast`,
  `Papers.arxiv_2204_11525.matBilinInt_transposeB_cast`,
  `Papers.arxiv_2204_11525.maxListInt_clearMatA_cast`,
  `Papers.arxiv_2204_11525.maxListInt_transposeB_cast`,
  `Papers.arxiv_2204_11525.dotProduct_eq_fin_sum`: exact real-cast and finite-sum transfer
  identities.
-/

public section

namespace Papers.arxiv_2204_11525

open Cslib Cslib.GameTheory Finset Matrix Mathlib.Tactic.Matrix

section ListHelpers

/-- In-bounds `getD` returns an element of the list. -/
theorem getD_mem_of_lt {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- In-bounds `getD` on `(List.range n).map f` equals `f i`. -/
theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  have hlen : i < ((List.range n).map f).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_range]

/-- In-bounds `getD` on `List.replicate n a` equals `a`. -/
theorem getD_replicate {α : Type*} (n : ℕ) (a d : α) {i : ℕ} (hi : i < n) :
    (List.replicate n a).getD i d = a := by
  have hlen : i < (List.replicate n a).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_replicate]

/-- In-bounds `getD` commutes with `List.map`. -/
theorem getD_map_of_lt {α β : Type*} (l : List α) (f : α → β) (da : α) (db : β) {i : ℕ}
    (hi : i < l.length) :
    (l.map f).getD i db = f (l.getD i da) := by
  have hlen : i < (l.map f).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getD_eq_getElem _ _ hi]

/-- Left-half `getD` on list append. -/
theorem getD_append_left_lt {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  have hlen : i < (l₁ ++ l₂).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]

/-- Right-half `getD` on list append. -/
theorem getD_append_right_lt {α : Type*} (l₁ l₂ : List α) (d : α) {j : ℕ} (hj : j < l₂.length) :
    (l₁ ++ l₂).getD (l₁.length + j) d = l₂.getD j d := by
  have hlen : l₁.length + j < (l₁ ++ l₂).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_append_right (Nat.le_add_right _ _),
    List.getD_eq_getElem _ _ hj]
  simp only [Nat.add_sub_cancel_left]

/-- Sum of a list of length `m` equals the `Finset.univ` sum of its `getD` entries. -/
theorem list_sum_eq_fin_sum {R : Type*} [AddCommMonoid R] {m : ℕ} (v : List R)
    (hlen : v.length = m) (d : R) :
    v.sum = ∑ i : Fin m, v.getD i.1 d := by
  subst hlen
  rw [← List.sum_map_range (n := v.length) (f := fun i => v.getD i d)]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]

/-- `ListMatrix.dotProduct n a b` expressed as a `Fin n` sum of `getD` entries. -/
theorem dotProduct_eq_fin_sum {R : Type*} [Mul R] [AddCommMonoid R] (n : ℕ) (a b : List R) :
    ListMatrix.dotProduct n a b = ∑ i : Fin n, a.getD i.1 0 * b.getD i.1 0 := by
  rw [ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range]

/-- Summing `f` over `List.range N` with an additive shift `δ` at `a0 < N`. -/
theorem sum_range_update_add (N a0 : ℕ) (ha0 : a0 < N) (f : ℕ → ℤ) (δ : ℤ) :
    ((List.range N).map fun a => if a = a0 then f a + δ else f a).sum =
      ((List.range N).map f).sum + δ := by
  rw [List.sum_map_range, List.sum_map_range]
  have hsplit : (∑ a : Fin N, if a.1 = a0 then f a.1 + δ else f a.1) =
      (∑ a : Fin N, f a.1) + ∑ a : Fin N, if a.1 = a0 then δ else 0 := by
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  congr 1
  rw [Finset.sum_eq_single (⟨a0, ha0⟩ : Fin N)]
  · simp
  · intro a _ hne
    have : a.1 ≠ a0 := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact (h (mem_univ _)).elim

end ListHelpers

section NormalizedCode

/-- Executable test that `c : BimatrixCode` is well-formed with all entries in `[0, 1]`. -/
@[nolint defsWithUnderscore]
def isNormalizedB (c : BimatrixCode) : Bool :=
  c.wellFormedB &&
    c.matA.all (fun r => r.all fun q => decide (0 ≤ q) && decide (q ≤ 1)) &&
    c.matB.all (fun r => r.all fun q => decide (0 ≤ q) && decide (q ≤ 1))

/-- Equation lemma for `isNormalizedB`. -/
theorem isNormalizedB_eq (c : BimatrixCode) :
    isNormalizedB c =
      (c.wellFormedB &&
        c.matA.all (fun r => r.all fun q => decide (0 ≤ q) && decide (q ≤ 1)) &&
        c.matB.all (fun r => r.all fun q => decide (0 ≤ q) && decide (q ≤ 1))) := by
  rw [isNormalizedB]

/-- Predicate asserting that `c : BimatrixCode` is well-formed with all entries in `[0, 1]`. -/
@[expose, nolint defsWithUnderscore] def IsNormalizedCode (c : BimatrixCode) : Prop :=
  c.WellFormed ∧
    (∀ r ∈ c.matA, ∀ q ∈ r, 0 ≤ q ∧ q ≤ 1) ∧
    (∀ r ∈ c.matB, ∀ q ∈ r, 0 ≤ q ∧ q ≤ 1)

/-- `IsNormalizedCode` is equivalent to the executable check `isNormalizedB`. -/
theorem isNormalizedCode_iff_isNormalizedB (c : BimatrixCode) :
    IsNormalizedCode c ↔ isNormalizedB c = true := by
  simp only [IsNormalizedCode, isNormalizedB, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, BimatrixCode.wellFormed_iff_wellFormedB, and_assoc]

/-- A normalized code is well-formed. -/
theorem IsNormalizedCode.wellFormed {c : BimatrixCode} (hc : IsNormalizedCode c) :
    c.WellFormed :=
  hc.1

/-- A normalized code has a positive number of rows. -/
theorem IsNormalizedCode.rows_pos {c : BimatrixCode} (hc : IsNormalizedCode c) :
    0 < c.rows :=
  hc.1.1

/-- A normalized code has a positive number of columns. -/
theorem IsNormalizedCode.cols_pos {c : BimatrixCode} (hc : IsNormalizedCode c) :
    0 < c.cols :=
  hc.1.2.1

/-- Row `i` of `c.matA` has length `c.cols` for a well-formed code. -/
theorem wellFormed_matA_row_length {c : BimatrixCode} (hc : c.WellFormed) {i : ℕ}
    (hi : i < c.rows) : (c.matA.getD i []).length = c.cols :=
  hc.2.2.2.1 _ (getD_mem_of_lt hi [])

/-- Row `i` of `c.matB` has length `c.cols` for a well-formed code. -/
theorem wellFormed_matB_row_length {c : BimatrixCode} (hc : c.WellFormed) {i : ℕ}
    (hi : i < c.rows) : (c.matB.getD i []).length = c.cols := by
  have hi' : i < c.matB.length := by rw [hc.2.2.1]; exact hi
  exact hc.2.2.2.2 _ (getD_mem_of_lt hi' [])

/-- A normalized `BimatrixCode` induces a `[0, 1]`-normalized `BimatrixGame`. -/
theorem IsNormalizedCode.toGame_isNormalized {c : BimatrixCode} (hc : IsNormalizedCode c) :
    IsNormalized c.toGame := by
  refine isNormalized_iff.2 ⟨fun i j => ?_, fun i j => ?_⟩
  · have hr : c.matA.getD i.1 [] ∈ c.matA := getD_mem_of_lt i.2 []
    have hlen : (c.matA.getD i.1 []).length = c.cols := wellFormed_matA_row_length hc.1 i.2
    have hq : (c.matA.getD i.1 []).getD j.1 0 ∈ c.matA.getD i.1 [] :=
      getD_mem_of_lt (hlen.symm ▸ j.2) 0
    obtain ⟨h0, h1⟩ := hc.2.1 _ hr _ hq
    simpa only [BimatrixCode.toGame, Matrix.map_apply, BimatrixCode.toMatA, Matrix.of_apply] using
      ⟨Rat.cast_nonneg.2 h0, (Rat.cast_le (K := ℝ)).2 h1 |>.trans (by norm_num)⟩
  · have hi' : i.1 < c.matB.length := by rw [hc.1.2.2.1]; exact i.2
    have hr : c.matB.getD i.1 [] ∈ c.matB := getD_mem_of_lt hi' []
    have hlen : (c.matB.getD i.1 []).length = c.cols := wellFormed_matB_row_length hc.1 i.2
    have hq : (c.matB.getD i.1 []).getD j.1 0 ∈ c.matB.getD i.1 [] :=
      getD_mem_of_lt (hlen.symm ▸ j.2) 0
    obtain ⟨h0, h1⟩ := hc.2.2 _ hr _ hq
    simpa only [BimatrixCode.toGame, Matrix.map_apply, BimatrixCode.toMatB, Matrix.of_apply] using
      ⟨Rat.cast_nonneg.2 h0, (Rat.cast_le (K := ℝ)).2 h1 |>.trans (by norm_num)⟩

end NormalizedCode

section MatrixOps

/-- Integer-cleared payoff matrix `A` scaled by `c.clearScale`. -/
@[nolint defsWithUnderscore]
def clearMatA (c : BimatrixCode) : List (List ℤ) :=
  c.matA.map fun row => row.map (BimatrixCode.scaledEntry c.clearScale)

/-- Integer-cleared payoff matrix `B` scaled by `c.clearScale`. -/
@[nolint defsWithUnderscore]
def clearMatB (c : BimatrixCode) : List (List ℤ) :=
  c.matB.map fun row => row.map (BimatrixCode.scaledEntry c.clearScale)

/-- Transpose of an `m × n` integer table into an `n × m` integer table. -/
@[nolint defsWithUnderscore]
def transposeInt (m n : ℕ) (M : List (List ℤ)) : List (List ℤ) :=
  tabulateTable n m fun j i => rowEntry M i j

/-- Matrix-vector product of an `m × n` integer row table with an integer vector of length `n`. -/
@[nolint defsWithUnderscore]
def matVecInt (m n : ℕ) (M : List (List ℤ)) (v : List ℤ) : List ℤ :=
  (List.range m).map fun i => ListMatrix.dotProduct n (M.getD i []) v

/-- Bilinear form `uᵀ M v` on an `m × n` integer row table. -/
@[nolint defsWithUnderscore]
def matBilinInt (m n : ℕ) (M : List (List ℤ)) (u v : List ℤ) : ℤ :=
  ListMatrix.dotProduct m u (matVecInt m n M v)

/-- Index of a minimum element in a list of integers (`0` when empty). -/
@[nolint defsWithUnderscore]
def argminIdx (l : List ℤ) : ℕ :=
  (List.range l.length).foldl (fun best i => if l.getD i 0 < l.getD best 0 then i else best) 0

/-- Index of a maximum element in a list of integers (`0` when empty). -/
@[nolint defsWithUnderscore]
def argmaxIdx (l : List ℤ) : ℕ :=
  (List.range l.length).foldl (fun best i => if l.getD best 0 < l.getD i 0 then i else best) 0

/-- Maximum entry of a nonempty integer list (`0` when empty). -/
@[nolint defsWithUnderscore]
def maxListInt (l : List ℤ) : ℤ :=
  l.getD (argmaxIdx l) 0

/-- Standard basis integer vector of length `len` with `1` at `idx` and `0` elsewhere. -/
@[nolint defsWithUnderscore]
def unitVec (len idx : ℕ) : List ℤ :=
  (List.range len).map fun i => if i = idx then 1 else 0

/-- Real strategy vector obtained by dividing an integer vector by denominator `L`. -/
@[nolint defsWithUnderscore]
noncomputable def scaledVec {m : ℕ} (v : List ℤ) (L : ℤ) : Fin m → ℝ :=
  fun i => (v.getD i.1 0 : ℝ) / (L : ℝ)

/-- Equation lemma for `clearMatA`. -/
theorem clearMatA_eq (c : BimatrixCode) :
    clearMatA c = c.matA.map fun row => row.map (BimatrixCode.scaledEntry c.clearScale) := by
  rw [clearMatA]

/-- Equation lemma for `clearMatB`. -/
theorem clearMatB_eq (c : BimatrixCode) :
    clearMatB c = c.matB.map fun row => row.map (BimatrixCode.scaledEntry c.clearScale) := by
  rw [clearMatB]

/-- Equation lemma for `transposeInt`. -/
theorem transposeInt_eq (m n : ℕ) (M : List (List ℤ)) :
    transposeInt m n M = tabulateTable n m fun j i => rowEntry M i j := by
  rw [transposeInt]

/-- Equation lemma for `matVecInt`. -/
theorem matVecInt_eq (m n : ℕ) (M : List (List ℤ)) (v : List ℤ) :
    matVecInt m n M v = (List.range m).map fun i => ListMatrix.dotProduct n (M.getD i []) v := by
  rw [matVecInt]

/-- Equation lemma for `matBilinInt`. -/
theorem matBilinInt_eq (m n : ℕ) (M : List (List ℤ)) (u v : List ℤ) :
    matBilinInt m n M u v = ListMatrix.dotProduct m u (matVecInt m n M v) := by
  rw [matBilinInt]

/-- Equation lemma for `argminIdx`. -/
theorem argminIdx_eq (l : List ℤ) :
    argminIdx l =
      (List.range l.length).foldl
        (fun best i => if l.getD i 0 < l.getD best 0 then i else best) 0 := by
  rw [argminIdx]

/-- Equation lemma for `argmaxIdx`. -/
theorem argmaxIdx_eq (l : List ℤ) :
    argmaxIdx l =
      (List.range l.length).foldl
        (fun best i => if l.getD best 0 < l.getD i 0 then i else best) 0 := by
  rw [argmaxIdx]

/-- Equation lemma for `maxListInt`. -/
theorem maxListInt_eq (l : List ℤ) : maxListInt l = l.getD (argmaxIdx l) 0 := by
  rw [maxListInt]

/-- Equation lemma for `unitVec`. -/
theorem unitVec_eq (len idx : ℕ) :
    unitVec len idx = (List.range len).map fun i => if i = idx then 1 else 0 := by
  rw [unitVec]

/-- Equation lemma for `scaledVec`. -/
theorem scaledVec_apply {m : ℕ} (v : List ℤ) (L : ℤ) (i : Fin m) :
    scaledVec (m := m) v L i = (v.getD i.1 0 : ℝ) / (L : ℝ) := by
  rw [scaledVec]

/-- Length of `matVecInt m n M v` is `m`. -/
@[simp]
theorem length_matVecInt (m n : ℕ) (M : List (List ℤ)) (v : List ℤ) :
    (matVecInt m n M v).length = m := by
  simp [matVecInt]

/-- Length of `unitVec len idx` is `len`. -/
@[simp]
theorem length_unitVec (len idx : ℕ) : (unitVec len idx).length = len := by
  simp [unitVec]

/-- Entry lookup on `unitVec len idx`. -/
theorem getD_unitVec {len idx i : ℕ} (hi : i < len) :
    (unitVec len idx).getD i 0 = if i = idx then 1 else 0 :=
  getD_map_range len (fun i => if i = idx then (1 : ℤ) else 0) 0 hi

/-- All entries of `unitVec len idx` are nonnegative. -/
theorem unitVec_nonneg (len idx : ℕ) : ∀ a ∈ unitVec len idx, 0 ≤ a := by
  intro a ha
  simp only [unitVec, List.mem_map, List.mem_range] at ha
  rcases ha with ⟨i, -, rfl⟩
  split_ifs <;> omega

/-- Sum of `unitVec len idx` is `1` when `idx < len`. -/
theorem sum_unitVec {len idx : ℕ} (hidx : idx < len) : (unitVec len idx).sum = 1 := by
  rw [unitVec, List.sum_map_range]
  rw [Finset.sum_eq_single (⟨idx, hidx⟩ : Fin len)]
  · simp
  · intro i _ hi
    have hne : i.1 ≠ idx := fun h => hi (Fin.ext h)
    simp [hne]
  · intro h; exact (h (mem_univ _)).elim

/-- Scaled `unitVec m idx` with denominator `1` equals `Pi.single ⟨idx, hidx⟩ 1`. -/
theorem scaledVec_unitVec {m idx : ℕ} (hidx : idx < m) :
    scaledVec (m := m) (unitVec m idx) 1 = Pi.single (⟨idx, hidx⟩ : Fin m) 1 := by
  ext i
  rw [scaledVec_apply, getD_unitVec i.2]
  by_cases h : i = ⟨idx, hidx⟩
  · subst h; simp
  · have hne : i.1 ≠ idx := fun heq => h (Fin.ext heq)
    simp [h, hne]

/-- A nonnegative integer list of length `m` summing to `L > 0` defines a mixed strategy via
`scaledVec`. -/
theorem isMixedStrategy_scaledVec {m : ℕ} {v : List ℤ} {L : ℤ}
    (hlen : v.length = m) (hnn : ∀ a ∈ v, 0 ≤ a) (hL : 0 < L) (hsum : v.sum = L) :
    IsMixedStrategy (scaledVec (m := m) v L) := by
  refine isMixedStrategy_iff.2 ⟨fun i => ?_, ?_⟩
  · rw [scaledVec_apply]
    have hmem : v.getD i.1 0 ∈ v := getD_mem_of_lt (hlen.symm ▸ i.2) 0
    exact div_nonneg (Int.cast_nonneg (hnn _ hmem)) (Int.cast_nonneg hL.le)
  · simp only [scaledVec_apply, ← sum_div]
    have h1 : (∑ i : Fin m, (v.getD i.1 0 : ℝ)) = ((∑ i : Fin m, v.getD i.1 0 : ℤ) : ℝ) := by
      push_cast; rfl
    rw [h1, ← list_sum_eq_fin_sum v hlen 0, hsum]
    have hLne : (L : ℝ) ≠ 0 := Int.cast_ne_zero.2 hL.ne'
    exact div_self hLne

/-- Prefix invariant for `argminIdx` over `List.range k`. -/
private lemma argmin_fold_inv (l : List ℤ) (k : ℕ) (hk : 0 < k) :
    let idx := (List.range k).foldl
      (fun best i => if l.getD i 0 < l.getD best 0 then i else best) 0
    idx < k ∧ ∀ i < k, l.getD idx 0 ≤ l.getD i 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [List.range_zero, List.foldl_nil, lt_self_iff_false, ↓reduceIte]
      refine ⟨by omega, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this; exact le_rfl
    · obtain ⟨hlt, hle⟩ := ih (by omega)
      dsimp only
      split_ifs with hcmp
      · refine ⟨by omega, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · exact hcmp.le.trans (hle i hi')
        · exact le_rfl
      · refine ⟨by omega, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · exact hle i hi'
        · exact le_of_not_gt hcmp

/-- `argminIdx l < l.length` whenever `0 < l.length`. -/
theorem argminIdx_lt {l : List ℤ} (hl : 0 < l.length) : argminIdx l < l.length :=
  (argmin_fold_inv l l.length hl).1

/-- `argminIdx l` attains the minimum among all in-bounds entries of `l`. -/
theorem getD_argminIdx_le {l : List ℤ} {i : ℕ} (hi : i < l.length) :
    l.getD (argminIdx l) 0 ≤ l.getD i 0 :=
  (argmin_fold_inv l l.length (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)).2 i hi

/-- Prefix invariant for `argmaxIdx` over `List.range k`. -/
private lemma argmax_fold_inv (l : List ℤ) (k : ℕ) (hk : 0 < k) :
    let idx := (List.range k).foldl
      (fun best i => if l.getD best 0 < l.getD i 0 then i else best) 0
    idx < k ∧ ∀ i < k, l.getD i 0 ≤ l.getD idx 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [List.range_zero, List.foldl_nil, lt_self_iff_false, ↓reduceIte]
      refine ⟨by omega, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this; exact le_rfl
    · obtain ⟨hlt, hle⟩ := ih (by omega)
      dsimp only
      split_ifs with hcmp
      · refine ⟨by omega, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · exact (hle i hi').trans hcmp.le
        · exact le_rfl
      · refine ⟨by omega, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · exact hle i hi'
        · exact le_of_not_gt hcmp

/-- `argmaxIdx l < l.length` whenever `0 < l.length`. -/
theorem argmaxIdx_lt {l : List ℤ} (hl : 0 < l.length) : argmaxIdx l < l.length :=
  (argmax_fold_inv l l.length hl).1

/-- Every in-bounds entry of `l` is at most `maxListInt l`. -/
theorem getD_le_maxListInt {l : List ℤ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 ≤ maxListInt l :=
  (argmax_fold_inv l l.length (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)).2 i hi

/-- In-bounds entry lookup on `clearMatA c` equals `scaledEntry c.clearScale` of the entry. -/
theorem rowEntry_clearMatA {c : BimatrixCode} (hc : c.WellFormed) {i j : ℕ}
    (hi : i < c.rows) (hj : j < c.cols) :
    rowEntry (clearMatA c) i j =
      BimatrixCode.scaledEntry c.clearScale ((c.matA.getD i []).getD j 0) := by
  have hlen : (c.matA.getD i []).length = c.cols := wellFormed_matA_row_length hc hi
  have hj' : j < (c.matA.getD i []).length := by omega
  rw [rowEntry, clearMatA, getD_map_of_lt c.matA _ [] [] hi, getD_map_of_lt _ _ 0 0 hj']

/-- In-bounds entry lookup on `clearMatB c` equals `scaledEntry c.clearScale` of the entry. -/
theorem rowEntry_clearMatB {c : BimatrixCode} (hc : c.WellFormed) {i j : ℕ}
    (hi : i < c.rows) (hj : j < c.cols) :
    rowEntry (clearMatB c) i j =
      BimatrixCode.scaledEntry c.clearScale ((c.matB.getD i []).getD j 0) := by
  have hiB : i < c.matB.length := by rw [hc.2.2.1]; exact hi
  have hlen : (c.matB.getD i []).length = c.cols := wellFormed_matB_row_length hc hi
  have hj' : j < (c.matB.getD i []).length := by omega
  rw [rowEntry, clearMatB, getD_map_of_lt c.matB _ [] [] hiB, getD_map_of_lt _ _ 0 0 hj']

/-- Real cast of an entry of `clearMatA c` equals `c.clearScale * c.toGame.A i j`. -/
theorem rowEntry_clearMatA_cast {c : BimatrixCode} (hc : c.WellFormed)
    (i : Fin c.rows) (j : Fin c.cols) :
    ((rowEntry (clearMatA c) i.1 j.1 : ℤ) : ℝ) = (c.clearScale : ℝ) * c.toGame.A i j := by
  rw [rowEntry_clearMatA hc i.2 j.2]
  have hr : c.matA.getD i.1 [] ∈ c.matA := getD_mem_of_lt i.2 []
  have hlen : (c.matA.getD i.1 []).length = c.cols := wellFormed_matA_row_length hc i.2
  have hq : (c.matA.getD i.1 []).getD j.1 0 ∈ c.matA.getD i.1 [] :=
    getD_mem_of_lt (hlen.symm ▸ j.2) 0
  have hdvd := BimatrixCode.den_dvd_clearScale (c := c) (Or.inl rfl) hr hq
  have hcast := BimatrixCode.scaledEntry_cast hdvd
  have hR : ((BimatrixCode.scaledEntry c.clearScale ((c.matA.getD i.1 []).getD j.1 0) : ℤ) : ℝ) =
      (((BimatrixCode.scaledEntry c.clearScale ((c.matA.getD i.1 []).getD j.1 0) : ℤ) : ℚ) : ℝ) :=
    by norm_cast
  rw [hR, hcast]
  simp [BimatrixCode.toGame, BimatrixCode.toMatA]

/-- Real cast of an entry of `clearMatB c` equals `c.clearScale * c.toGame.B i j`. -/
theorem rowEntry_clearMatB_cast {c : BimatrixCode} (hc : c.WellFormed)
    (i : Fin c.rows) (j : Fin c.cols) :
    ((rowEntry (clearMatB c) i.1 j.1 : ℤ) : ℝ) = (c.clearScale : ℝ) * c.toGame.B i j := by
  rw [rowEntry_clearMatB hc i.2 j.2]
  have hiB : i.1 < c.matB.length := by rw [hc.2.2.1]; exact i.2
  have hr : c.matB.getD i.1 [] ∈ c.matB := getD_mem_of_lt hiB []
  have hlen : (c.matB.getD i.1 []).length = c.cols := wellFormed_matB_row_length hc i.2
  have hq : (c.matB.getD i.1 []).getD j.1 0 ∈ c.matB.getD i.1 [] :=
    getD_mem_of_lt (hlen.symm ▸ j.2) 0
  have hdvd := BimatrixCode.den_dvd_clearScale (c := c) (Or.inr rfl) hr hq
  have hcast := BimatrixCode.scaledEntry_cast hdvd
  have hR : ((BimatrixCode.scaledEntry c.clearScale ((c.matB.getD i.1 []).getD j.1 0) : ℤ) : ℝ) =
      (((BimatrixCode.scaledEntry c.clearScale ((c.matB.getD i.1 []).getD j.1 0) : ℤ) : ℚ) : ℝ) :=
    by norm_cast
  rw [hR, hcast]
  simp [BimatrixCode.toGame, BimatrixCode.toMatB]

/-- Cleared integer entries of `A` lie in `[0, c.clearScale]` for a normalized code. -/
theorem rowEntry_clearMatA_bounds {c : BimatrixCode} (hc : IsNormalizedCode c)
    (i : Fin c.rows) (j : Fin c.cols) :
    0 ≤ rowEntry (clearMatA c) i.1 j.1 ∧ rowEntry (clearMatA c) i.1 j.1 ≤ c.clearScale := by
  have hcast := rowEntry_clearMatA_cast hc.1 i j
  have hD : (0 : ℝ) < (c.clearScale : ℝ) := Int.cast_pos.2 (BimatrixCode.clearScale_pos c)
  have hG := hc.toGame_isNormalized
  have h0 : (0 : ℝ) ≤ ((rowEntry (clearMatA c) i.1 j.1 : ℤ) : ℝ) := by
    rw [hcast]; exact mul_nonneg hD.le (hG.A_nonneg i j)
  have h1 : ((rowEntry (clearMatA c) i.1 j.1 : ℤ) : ℝ) ≤ (c.clearScale : ℝ) := by
    rw [hcast]; nlinarith [hG.A_le_one i j]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- Cleared integer entries of `B` lie in `[0, c.clearScale]` for a normalized code. -/
theorem rowEntry_clearMatB_bounds {c : BimatrixCode} (hc : IsNormalizedCode c)
    (i : Fin c.rows) (j : Fin c.cols) :
    0 ≤ rowEntry (clearMatB c) i.1 j.1 ∧ rowEntry (clearMatB c) i.1 j.1 ≤ c.clearScale := by
  have hcast := rowEntry_clearMatB_cast hc.1 i j
  have hD : (0 : ℝ) < (c.clearScale : ℝ) := Int.cast_pos.2 (BimatrixCode.clearScale_pos c)
  have hG := hc.toGame_isNormalized
  have h0 : (0 : ℝ) ≤ ((rowEntry (clearMatB c) i.1 j.1 : ℤ) : ℝ) := by
    rw [hcast]; exact mul_nonneg hD.le (hG.B_nonneg i j)
  have h1 : ((rowEntry (clearMatB c) i.1 j.1 : ℤ) : ℝ) ≤ (c.clearScale : ℝ) := by
    rw [hcast]; nlinarith [hG.B_le_one i j]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- In-bounds entry lookup on `transposeInt m n M` swaps indices. -/
theorem rowEntry_transposeInt {m n i j : ℕ} (M : List (List ℤ)) (hi : i < m) (hj : j < n) :
    rowEntry (transposeInt m n M) j i = rowEntry M i j := by
  rw [transposeInt, rowEntry_tabulateTable_of_lt _ hj hi]

/-- Real cast of `matVecInt c.rows c.cols (clearMatA c) yNum` equals `D * L * (A *ᵥ y)`. -/
theorem matVecInt_clearMatA_cast {c : BimatrixCode} (hc : c.WellFormed)
    (yNum : List ℤ) {L : ℤ} (hL : L ≠ 0) (i : Fin c.rows) :
    (((matVecInt c.rows c.cols (clearMatA c) yNum).getD i.1 0 : ℤ) : ℝ) =
      (c.clearScale : ℝ) * (L : ℝ) * (c.toGame.A *ᵥ scaledVec yNum L) i := by
  rw [matVecInt, getD_map_range _ _ 0 i.2, dotProduct_eq_fin_sum]
  push_cast
  rw [mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hre : ((clearMatA c).getD i.1 []).getD j.1 0 = rowEntry (clearMatA c) i.1 j.1 := rfl
  rw [hre, rowEntry_clearMatA_cast hc i j, scaledVec_apply]
  have hLne : (L : ℝ) ≠ 0 := Int.cast_ne_zero.2 hL
  field_simp [hLne]

/-- Real cast of `matVecInt c.rows c.cols (clearMatB c) yNum` equals `D * L * (B *ᵥ y)`. -/
theorem matVecInt_clearMatB_cast {c : BimatrixCode} (hc : c.WellFormed)
    (yNum : List ℤ) {L : ℤ} (hL : L ≠ 0) (i : Fin c.rows) :
    (((matVecInt c.rows c.cols (clearMatB c) yNum).getD i.1 0 : ℤ) : ℝ) =
      (c.clearScale : ℝ) * (L : ℝ) * (c.toGame.B *ᵥ scaledVec yNum L) i := by
  rw [matVecInt, getD_map_range _ _ 0 i.2, dotProduct_eq_fin_sum]
  push_cast
  rw [mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hre : ((clearMatB c).getD i.1 []).getD j.1 0 = rowEntry (clearMatB c) i.1 j.1 := rfl
  rw [hre, rowEntry_clearMatB_cast hc i j, scaledVec_apply]
  have hLne : (L : ℝ) ≠ 0 := Int.cast_ne_zero.2 hL
  field_simp [hLne]

/-- Real cast of `matVecInt c.cols c.rows (transposeInt ... (clearMatA c)) xNum` equals
`D * L * (x ᵥ* A)`. -/
theorem matVecInt_transposeA_cast {c : BimatrixCode} (hc : c.WellFormed)
    (xNum : List ℤ) {L : ℤ} (hL : L ≠ 0) (j : Fin c.cols) :
    (((matVecInt c.cols c.rows
        (transposeInt c.rows c.cols (clearMatA c)) xNum).getD j.1 0 : ℤ) : ℝ) =
      (c.clearScale : ℝ) * (L : ℝ) * (scaledVec xNum L ᵥ* c.toGame.A) j := by
  rw [matVecInt, getD_map_range _ _ 0 j.2, dotProduct_eq_fin_sum]
  push_cast
  rw [vecMul, dotProduct, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hre :
      ((transposeInt c.rows c.cols (clearMatA c)).getD j.1 []).getD i.1 0 =
        rowEntry (clearMatA c) i.1 j.1 :=
    rowEntry_transposeInt (clearMatA c) i.2 j.2
  rw [hre, rowEntry_clearMatA_cast hc i j, scaledVec_apply]
  have hLne : (L : ℝ) ≠ 0 := Int.cast_ne_zero.2 hL
  field_simp [hLne]

/-- Real cast of `matVecInt c.cols c.rows (transposeInt ... (clearMatB c)) xNum` equals
`D * L * (x ᵥ* B)`. -/
theorem matVecInt_transposeB_cast {c : BimatrixCode} (hc : c.WellFormed)
    (xNum : List ℤ) {L : ℤ} (hL : L ≠ 0) (j : Fin c.cols) :
    (((matVecInt c.cols c.rows
        (transposeInt c.rows c.cols (clearMatB c)) xNum).getD j.1 0 : ℤ) : ℝ) =
      (c.clearScale : ℝ) * (L : ℝ) * (scaledVec xNum L ᵥ* c.toGame.B) j := by
  rw [matVecInt, getD_map_range _ _ 0 j.2, dotProduct_eq_fin_sum]
  push_cast
  rw [vecMul, dotProduct, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hre :
      ((transposeInt c.rows c.cols (clearMatB c)).getD j.1 []).getD i.1 0 =
        rowEntry (clearMatB c) i.1 j.1 :=
    rowEntry_transposeInt (clearMatB c) i.2 j.2
  rw [hre, rowEntry_clearMatB_cast hc i j, scaledVec_apply]
  have hLne : (L : ℝ) ≠ 0 := Int.cast_ne_zero.2 hL
  field_simp [hLne]

/-- Real cast of `matBilinInt c.rows c.cols (clearMatA c) xNum yNum` equals
`D * Lx * Ly * payoff₁ x y`. -/
theorem matBilinInt_clearMatA_cast {c : BimatrixCode} (hc : c.WellFormed)
    (xNum yNum : List ℤ) {Lx Ly : ℤ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0) :
    ((matBilinInt c.rows c.cols (clearMatA c) xNum yNum : ℤ) : ℝ) =
      (c.clearScale : ℝ) * (Lx : ℝ) * (Ly : ℝ) *
        c.toGame.payoff₁ (scaledVec xNum Lx) (scaledVec yNum Ly) := by
  rw [matBilinInt, dotProduct_eq_fin_sum]
  push_cast
  rw [BimatrixGame.payoff₁_eq_dotProduct, dotProduct, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [matVecInt_clearMatA_cast hc yNum hLy i, scaledVec_apply]
  have hLxne : (Lx : ℝ) ≠ 0 := Int.cast_ne_zero.2 hLx
  field_simp [hLxne]

/-- Real cast of `matBilinInt c.cols c.rows (transposeInt ... (clearMatB c)) yNum xNum` equals
`D * Lx * Ly * payoff₂ x y`. -/
theorem matBilinInt_transposeB_cast {c : BimatrixCode} (hc : c.WellFormed)
    (xNum yNum : List ℤ) {Lx Ly : ℤ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0) :
    ((matBilinInt c.cols c.rows
        (transposeInt c.rows c.cols (clearMatB c)) yNum xNum : ℤ) : ℝ) =
      (c.clearScale : ℝ) * (Lx : ℝ) * (Ly : ℝ) *
        c.toGame.payoff₂ (scaledVec xNum Lx) (scaledVec yNum Ly) := by
  rw [matBilinInt, dotProduct_eq_fin_sum]
  push_cast
  rw [BimatrixGame.payoff₂_eq_dotProduct, dotProduct, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [matVecInt_transposeB_cast hc xNum hLx j, scaledVec_apply]
  have hLyne : (Ly : ℝ) ≠ 0 := Int.cast_ne_zero.2 hLy
  field_simp [hLyne]

/-- Real cast of `maxListInt (matVecInt c.rows c.cols (clearMatA c) yNum)` equals
`D * L * maxRowPayoff c.toGame y`. -/
theorem maxListInt_clearMatA_cast {c : BimatrixCode} (hc : c.WellFormed)
    (yNum : List ℤ) {L : ℤ} (hL : 0 < L) :
    have : Nonempty (Fin c.rows) := ⟨⟨0, hc.1⟩⟩
    ((maxListInt (matVecInt c.rows c.cols (clearMatA c) yNum) : ℤ) : ℝ) =
      (c.clearScale : ℝ) * (L : ℝ) * maxRowPayoff c.toGame (scaledVec yNum L) := by
  have : Nonempty (Fin c.rows) := ⟨⟨0, hc.1⟩⟩
  set v := matVecInt c.rows c.cols (clearMatA c) yNum
  have hlen : v.length = c.rows := length_matVecInt _ _ _ _
  have hvpos : 0 < v.length := by rw [hlen]; exact hc.1
  have hidx : argmaxIdx v < c.rows := hlen ▸ argmaxIdx_lt hvpos
  have hDL : (0 : ℝ) < (c.clearScale : ℝ) * (L : ℝ) :=
    mul_pos (Int.cast_pos.2 (BimatrixCode.clearScale_pos c)) (Int.cast_pos.2 hL)
  refine le_antisymm ?_ ?_
  · rw [maxListInt_eq]
    have hcast := matVecInt_clearMatA_cast hc yNum hL.ne' ⟨argmaxIdx v, hidx⟩
    rw [hcast]
    exact mul_le_mul_of_nonneg_left (mulVec_A_le_maxRowPayoff c.toGame _ _) hDL.le
  · rw [mul_comm ((c.clearScale : ℝ) * (L : ℝ)), ← le_div_iff₀ hDL, maxRowPayoff_le_iff]
    intro i
    rw [le_div_iff₀ hDL, mul_comm]
    have hi_v : i.1 < v.length := by rw [hlen]; exact i.2
    have hle : ((v.getD i.1 0 : ℤ) : ℝ) ≤ ((maxListInt v : ℤ) : ℝ) := by
      exact_mod_cast getD_le_maxListInt hi_v
    rwa [matVecInt_clearMatA_cast hc yNum hL.ne' i] at hle

/-- Real cast of `maxListInt (matVecInt c.cols c.rows (transposeInt ... (clearMatB c)) xNum)`
equals `D * L * maxColPayoff c.toGame x`. -/
theorem maxListInt_transposeB_cast {c : BimatrixCode} (hc : c.WellFormed)
    (xNum : List ℤ) {L : ℤ} (hL : 0 < L) :
    have : Nonempty (Fin c.cols) := ⟨⟨0, hc.2.1⟩⟩
    ((maxListInt (matVecInt c.cols c.rows
        (transposeInt c.rows c.cols (clearMatB c)) xNum) : ℤ) : ℝ) =
      (c.clearScale : ℝ) * (L : ℝ) * maxColPayoff c.toGame (scaledVec xNum L) := by
  have : Nonempty (Fin c.cols) := ⟨⟨0, hc.2.1⟩⟩
  set v := matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) xNum
  have hlen : v.length = c.cols := length_matVecInt _ _ _ _
  have hvpos : 0 < v.length := by rw [hlen]; exact hc.2.1
  have hidx : argmaxIdx v < c.cols := hlen ▸ argmaxIdx_lt hvpos
  have hDL : (0 : ℝ) < (c.clearScale : ℝ) * (L : ℝ) :=
    mul_pos (Int.cast_pos.2 (BimatrixCode.clearScale_pos c)) (Int.cast_pos.2 hL)
  refine le_antisymm ?_ ?_
  · rw [maxListInt_eq]
    have hcast := matVecInt_transposeB_cast hc xNum hL.ne' ⟨argmaxIdx v, hidx⟩
    rw [hcast]
    exact mul_le_mul_of_nonneg_left (vecMul_B_le_maxColPayoff c.toGame _ _) hDL.le
  · rw [mul_comm ((c.clearScale : ℝ) * (L : ℝ)), ← le_div_iff₀ hDL, maxColPayoff_le_iff]
    intro j
    rw [le_div_iff₀ hDL, mul_comm]
    have hj_v : j.1 < v.length := by rw [hlen]; exact j.2
    have hle : ((v.getD j.1 0 : ℤ) : ℝ) ≤ ((maxListInt v : ℤ) : ℝ) := by
      exact_mod_cast getD_le_maxListInt hj_v
    rwa [matVecInt_transposeB_cast hc xNum hL.ne' j] at hle

end MatrixOps

end Papers.arxiv_2204_11525
