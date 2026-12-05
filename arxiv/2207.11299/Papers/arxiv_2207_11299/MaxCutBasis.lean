module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Dai, Lek-Heng Lim, "Rank-constrained
   Hyperbolic Programming", arXiv:2207.11299, https://arxiv.org/abs/2207.11299. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.LinearAlgebra.Matrix.PosDef

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.Matrix.Order

/-!
# Weighted Max-Cut, Sign Vectors, and Canonical PSD Basis of $\mathbb{S}^n$

Formalizes the real weighted Max-Cut formulation and the canonical positive-semidefinite spanning
basis of $\mathbb{S}^n$ for `arXiv:2207.11299` under standard Lean axioms:

1. **Real weighted Max-Cut, sign vectors, and unweighted graph bridge**: `weightedCutVal`,
   `maxWeightedCut`, `IsSignVec`, `signVecOfFinset`, `finsetOfSignVec`, the quadratic sign-vector
   formulation of symmetric weighted cuts, and `graphWeightMatrix` connecting `weightedCutVal` to
   Mathlib's `SimpleGraph.interedges`.
2. **Spanning positive-semidefinite basis of $\mathbb{S}^n$ & outer-product trace
   characterization**: `exists_posSemidef_add_smul_one`,
   `eq_zero_iff_trace_one_and_shifted_basis_eq_zero`, the explicit `{0, 1}`-integer-factor basis
   `canonicalPSDFactor` / `canonicalPSDBasis` of size $1 + n(n+1)/2$,
   `eq_vecMulVec_self_iff_trace_canonicalPSDBasis_eq_zero`, and polynomial-time entry computability
   `computableInPolyTime_canonicalPSDFactorBit`.

## Main declarations

- **Weighted & unweighted Max-Cut**: `Papers.arxiv_2207_11299.weightedCutVal`,
  `Papers.arxiv_2207_11299.maxWeightedCut`, `Papers.arxiv_2207_11299.IsSignVec`,
  `Papers.arxiv_2207_11299.signVecOfFinset`, `Papers.arxiv_2207_11299.finsetOfSignVec`,
  `Papers.arxiv_2207_11299.quarter_sum_offDiag_mul_one_sub_eq_weightedCutVal`,
  `Papers.arxiv_2207_11299.graphWeightMatrix`,
  `Papers.arxiv_2207_11299.weightedCutVal_graphWeightMatrix`.
- **Canonical PSD basis of $\mathbb{S}^n$**:
  `Papers.arxiv_2207_11299.exists_posSemidef_add_smul_one`,
  `Papers.arxiv_2207_11299.eq_zero_iff_trace_one_and_shifted_basis_eq_zero`,
  `Papers.arxiv_2207_11299.triPair`, `Papers.arxiv_2207_11299.canonicalPSDFactorBit`,
  `Papers.arxiv_2207_11299.canonicalPSDFactor`, `Papers.arxiv_2207_11299.canonicalPSDBasis`,
  `Papers.arxiv_2207_11299.eq_vecMulVec_self_iff_trace_canonicalPSDBasis_eq_zero`,
  `Papers.arxiv_2207_11299.computableInPolyTime_canonicalPSDFactorBit`.

## Source correspondence

- `main.tex` (lines 125–155, 280–601, 1319–1391).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2207_11299

/-! ### Section 1: Real Weighted Max-Cut, Sign Vectors, and Unweighted Graph Bridge -/

/-- Cut value of a vertex subset `S ⊆ Fin n` under a real weight matrix
`w : Matrix (Fin n) (Fin n) ℝ`, defined as the sum of `w i j` over `i ∈ S` and `j ∈ Sᶜ`. -/
def weightedCutVal {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, w i j

lemma weightedCutVal_def {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    weightedCutVal w S = ∑ i ∈ S, ∑ j ∈ Sᶜ, w i j := rfl

@[simp, grind =]
lemma weightedCutVal_apply {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    weightedCutVal w S = ∑ i ∈ S, ∑ j ∈ Sᶜ, w i j := rfl

@[grind =]
lemma weightedCutVal_empty {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    weightedCutVal w ∅ = 0 := by
  simp

/-- For a symmetric weight matrix `w`, complementing `S` preserves `weightedCutVal w S`. -/
theorem weightedCutVal_compl_of_isSymm {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : w.IsSymm) (S : Finset (Fin n)) :
    weightedCutVal w Sᶜ = weightedCutVal w S := by
  rw [weightedCutVal_def, weightedCutVal_def, compl_compl,
    Finset.sum_comm (s := Sᶜ) (t := S) (f := fun i j ↦ w i j)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hw.apply i j

/-- Maximum weighted cut value over all bipartitions `(S, Sᶜ)` of `Fin n`. -/
noncomputable def maxWeightedCut {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ (weightedCutVal w)

lemma maxWeightedCut_def {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    maxWeightedCut w = Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ (weightedCutVal w) := rfl

/-- Every vertex subset `S` has cut value at most `maxWeightedCut w`. -/
theorem weightedCutVal_le_maxWeightedCut {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) : weightedCutVal w S ≤ maxWeightedCut w :=
  Finset.le_sup' (weightedCutVal w) (Finset.mem_univ S)

/-- Upper-bound characterization of `maxWeightedCut w`. -/
theorem maxWeightedCut_le_iff {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    maxWeightedCut w ≤ t ↔ ∀ S : Finset (Fin n), weightedCutVal w S ≤ t :=
  ⟨fun h S ↦ (weightedCutVal_le_maxWeightedCut w S).trans h,
   fun h ↦ Finset.sup'_le _ _ fun S _ ↦ h S⟩

/-- Attainment of `maxWeightedCut w` by some vertex subset `S : Finset (Fin n)`. -/
theorem exists_weightedCutVal_eq_maxWeightedCut {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    ∃ S : Finset (Fin n), weightedCutVal w S = maxWeightedCut w :=
  let ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ ∅⟩ (weightedCutVal w)
  ⟨S, hS.symm⟩

/-- `maxWeightedCut w` is always nonnegative, witnessed by the empty cut `∅`. -/
theorem maxWeightedCut_nonneg {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ maxWeightedCut w := by
  simpa using weightedCutVal_le_maxWeightedCut w ∅

/-- Predicate asserting that `x : Fin n → ℝ` is a `{±1}` sign vector. -/
def IsSignVec {n : ℕ} (x : Fin n → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1

lemma isSignVec_def {n : ℕ} (x : Fin n → ℝ) :
    IsSignVec x = (∀ i, x i = 1 ∨ x i = -1) := rfl

@[simp, grind =]
lemma isSignVec_iff {n : ℕ} {x : Fin n → ℝ} :
    IsSignVec x ↔ ∀ i, x i = 1 ∨ x i = -1 := Iff.rfl

/-- A real vector `x : Fin n → ℝ` is a `{±1}` sign vector iff `(x i)^2 = 1` for every `i`. -/
theorem isSignVec_iff_sq_eq_one {n : ℕ} {x : Fin n → ℝ} :
    IsSignVec x ↔ ∀ i, x i ^ 2 = 1 :=
  forall_congr' fun _ ↦ sq_eq_one_iff.symm

/-- `{±1}` sign vector associated to `S : Finset (Fin n)`, taking `+1` on `S` and `-1` on `Sᶜ`. -/
def signVecOfFinset {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then 1 else -1

lemma signVecOfFinset_def {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    signVecOfFinset S i = if i ∈ S then 1 else -1 := rfl

@[simp, grind =]
lemma signVecOfFinset_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    signVecOfFinset S i = if i ∈ S then 1 else -1 := rfl

/-- Subset `{i | x i = 1}` associated to a real vector `x : Fin n → ℝ`. -/
noncomputable def finsetOfSignVec {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ x i = 1

lemma finsetOfSignVec_def {n : ℕ} (x : Fin n → ℝ) :
    finsetOfSignVec x =
      (let _ := Classical.propDecidable; Finset.univ.filter fun i ↦ x i = 1) := rfl

@[simp, grind =]
lemma mem_finsetOfSignVec_iff {n : ℕ} {x : Fin n → ℝ} {i : Fin n} :
    i ∈ finsetOfSignVec x ↔ x i = 1 := by
  classical simp [finsetOfSignVec]

/-- Every `signVecOfFinset S` is a `{±1}` sign vector. -/
theorem isSignVec_signVecOfFinset {n : ℕ} (S : Finset (Fin n)) :
    IsSignVec (signVecOfFinset S) := fun i ↦ by
  by_cases hi : i ∈ S <;> simp [signVecOfFinset, hi]

/-- Left-inverse round-trip: `finsetOfSignVec (signVecOfFinset S) = S`. -/
@[simp, grind =]
theorem finsetOfSignVec_signVecOfFinset {n : ℕ} (S : Finset (Fin n)) :
    finsetOfSignVec (signVecOfFinset S) = S := by
  ext i; rw [mem_finsetOfSignVec_iff, signVecOfFinset_apply]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi]; norm_num

/-- Right-inverse round-trip on `{±1}` sign vectors: `signVecOfFinset (finsetOfSignVec x) = x`. -/
theorem signVecOfFinset_finsetOfSignVec {n : ℕ} {x : Fin n → ℝ} (hx : IsSignVec x) :
    signVecOfFinset (finsetOfSignVec x) = x := by
  funext i
  rcases hx i with h1 | hm1
  · simp [signVecOfFinset, h1]
  · simp [signVecOfFinset, hm1]; norm_num

/-- Explicit equivalence between `Finset (Fin n)` and `{x : Fin n → ℝ // IsSignVec x}`. -/
noncomputable def finsetEquivSignVec (n : ℕ) :
    Finset (Fin n) ≃ {x : Fin n → ℝ // IsSignVec x} where
  toFun S := ⟨signVecOfFinset S, isSignVec_signVecOfFinset S⟩
  invFun x := finsetOfSignVec x.1
  left_inv := finsetOfSignVec_signVecOfFinset
  right_inv x := Subtype.ext (signVecOfFinset_finsetOfSignVec x.2)

/-- Quadratic `{±1}` identity for symmetric weighted cuts: for symmetric `w` and `hx : IsSignVec x`,
`(1 / 4) * ∑ i, ∑ j, (if i = j then 0 else w i j) * (1 - x i * x j)` equals
`weightedCutVal w (finsetOfSignVec x)` (diagonal entries of `w` do not affect cuts). -/
theorem quarter_sum_offDiag_mul_one_sub_eq_weightedCutVal {n : ℕ}
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm) {x : Fin n → ℝ} (hx : IsSignVec x) :
    (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else w i j) * (1 - x i * x j) =
      weightedCutVal w (finsetOfSignVec x) := by
  let S := finsetOfSignVec x
  have hxS : ∀ i ∈ S, x i = 1 := fun _ hi ↦ mem_finsetOfSignVec_iff.mp hi
  have hxSc : ∀ i ∈ Sᶜ, x i = -1 := fun i hi ↦
    (hx i).resolve_left (by simpa [S, mem_finsetOfSignVec_iff] using hi)
  let f (i j : Fin n) : ℝ := (if i = j then 0 else w i j) * (1 - x i * x j)
  have hinner_S : ∀ i ∈ S, ∑ j : Fin n, f i j = 2 * ∑ j ∈ Sᶜ, w i j := fun i hi ↦ by
    rw [← Finset.sum_add_sum_compl S (f i),
      Finset.sum_eq_zero (fun j hj ↦ by simp [f, hxS i hi, hxS j hj]), zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := fun h ↦ by subst h; exact (Finset.mem_compl.mp hj hi).elim
    simp [f, hne, hxS i hi, hxSc j hj]; ring
  have hinner_Sc : ∀ i ∈ Sᶜ, ∑ j : Fin n, f i j = 2 * ∑ j ∈ S, w i j := fun i hi ↦ by
    rw [← Finset.sum_add_sum_compl S (f i)]
    have hz : ∑ j ∈ Sᶜ, f i j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [f, hxSc i hi, hxSc j hj]
    rw [hz, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := fun h ↦ by subst h; exact (Finset.mem_compl.mp hi hj).elim
    simp [f, hne, hxSc i hi, hxS j hj]; ring
  have htot : ∑ i : Fin n, ∑ j : Fin n, f i j = 4 * weightedCutVal w S := by
    rw [← Finset.sum_add_sum_compl S (fun i ↦ ∑ j : Fin n, f i j),
      Finset.sum_congr rfl hinner_S, Finset.sum_congr rfl hinner_Sc,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hsym := weightedCutVal_compl_of_isSymm hw S
    rw [weightedCutVal_def, compl_compl] at hsym
    rw [hsym, ← weightedCutVal_def]; ring
  change (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, f i j = weightedCutVal w S
  rw [htot]; ring

/-- `{0, 1}` real adjacency weight matrix associated to a finite simple graph `G` on `Fin n`. -/
def graphWeightMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if G.Adj i j then 1 else 0

lemma graphWeightMatrix_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphWeightMatrix G = Matrix.of fun i j ↦ if G.Adj i j then 1 else 0 := rfl

@[simp, grind =]
lemma graphWeightMatrix_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) : graphWeightMatrix G i j = if G.Adj i j then 1 else 0 := rfl

/-- The `{0, 1}` adjacency weight matrix of a simple graph is symmetric. -/
theorem isSymm_graphWeightMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (graphWeightMatrix G).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [G.adj_comm]

@[grind =]
lemma graphWeightMatrix_diag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    graphWeightMatrix G i i = 0 := by simp

/-- For a simple graph `G`, `weightedCutVal (graphWeightMatrix G) S` equals
`((G.interedges S Sᶜ).card : ℝ)`. -/
@[grind =]
theorem weightedCutVal_graphWeightMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    weightedCutVal (graphWeightMatrix G) S = ((G.interedges S Sᶜ).card : ℝ) := by
  rw [weightedCutVal_def, SimpleGraph.interedges, Rel.interedges, Finset.card_filter, Nat.cast_sum,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G.Adj i j <;> simp [hadj]

/-! ### Section 2: Spanning PSD Basis of $\mathbb{S}^n$ & Outer-Product Trace Characterization -/

private lemma abs_sum_mul_le_sum_abs_mul_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    |∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j| ≤
      (∑ a : Fin n, ∑ b : Fin n, |A a b|) * ∑ i : Fin n, x i ^ 2 := by
  calc |∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j|
      ≤ ∑ i : Fin n, ∑ j : Fin n, |x i * A i j * x j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i : Fin n, ∑ j : Fin n, |A i j| * (|x i| * |x j|) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_mul]; ring
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| * (∑ k : Fin n, x k ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
        have hx2 := sq_abs (x i); have hy2 := sq_abs (x j)
        have hi := Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ i)
        have hj := Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)
        linarith
    _ = (∑ a : Fin n, ∑ b : Fin n, |A a b|) * ∑ k : Fin n, x k ^ 2 := by simp_rw [← Finset.sum_mul]

/-- Every symmetric real matrix `A : Matrix (Fin n) (Fin n) ℝ` becomes positive semidefinite after
adding a suitable nonnegative scalar multiple `lam • 1` of the identity matrix. -/
theorem exists_posSemidef_add_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (A + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  let lam : ℝ := ∑ a : Fin n, ∑ b : Fin n, |A a b|
  refine ⟨lam, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hA.add (Matrix.isSymm_one.smul lam))) fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ ((A + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) =
      (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) + lam * ∑ i : Fin n, x i ^ 2 := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    congr 1
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · congr 1
      simp only [star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]
  have habs := abs_sum_mul_le_sum_abs_mul_sq A x
  have hneg := neg_abs_le (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j)
  linarith

/-- General basis-shift trace characterization on $\mathbb{S}^n$: if
`C : ι → Matrix (Fin n) (Fin n) ℝ` spans `{S | S.IsSymm}`, then for any scalar shifts `lam : ι → ℝ`
and any symmetric matrix `D`, `D = 0` holds iff `(1 * D).trace = 0` and
`((C i + lam i • 1) * D).trace = 0` for all `i`. -/
theorem eq_zero_iff_trace_one_and_shifted_basis_eq_zero {n : ℕ} {ι : Type*}
    {C : ι → Matrix (Fin n) (Fin n) ℝ}
    (hspan : ∀ S : Matrix (Fin n) (Fin n) ℝ, S.IsSymm → S ∈ Submodule.span ℝ (Set.range C))
    (lam : ι → ℝ) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) :
    D = 0 ↔ ((1 : Matrix (Fin n) (Fin n) ℝ) * D).trace = 0 ∧
      ∀ i : ι, ((C i + lam i • (1 : Matrix (Fin n) (Fin n) ℝ)) * D).trace = 0 := by
  refine ⟨by rintro rfl; simp, fun ⟨htr1, htrC⟩ ↦ ?_⟩
  have hCi : ∀ i : ι, (C i * D).trace = 0 := fun i ↦ by
    have h := htrC i
    rwa [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, htr1, smul_zero,
      add_zero] at h
  have hspan0 : ∀ S ∈ Submodule.span ℝ (Set.range C), (S * D).trace = 0 := fun S hS ↦
    Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact hCi i) (by simp)
      (fun A B _ _ hA hB ↦ by rw [add_mul, Matrix.trace_add, hA, hB, add_zero])
      (fun c A _ hA ↦ by rw [smul_mul_assoc, Matrix.trace_smul, hA, smul_zero]) hS
  refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
  rw [Matrix.isHermitian_iff_isSymm.mpr hD]
  exact hspan0 D (hspan D hD)

/-- Triangular-number pair decoder mapping `t : ℕ` to `(i, j)` with `i < j`, inverse to
`(i, j) ↦ j * (j - 1) / 2 + i`. -/
def triPair (t : ℕ) : ℕ × ℕ :=
  let j := (Nat.sqrt (8 * t + 1) + 1) / 2
  (t - j * (j - 1) / 2, j)

lemma triPair_def (t : ℕ) :
    triPair t = (let j := (Nat.sqrt (8 * t + 1) + 1) / 2; (t - j * (j - 1) / 2, j)) := rfl

private lemma two_mul_tri_eq (j : ℕ) : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rw [show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  · rw [show 2 * k + 1 - 1 = 2 * k by omega,
      show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
      Nat.mul_div_cancel_left _ (by decide)]

/-- For `t < n * (n - 1) / 2`, `triPair t = (i, j)` satisfies `i < j` and `j < n` together with
`t = j * (j - 1) / 2 + i`. -/
theorem triPair_lt {n t : ℕ} (ht : t < n * (n - 1) / 2) :
    (triPair t).1 < (triPair t).2 ∧ (triPair t).2 < n ∧
      (triPair t).2 * ((triPair t).2 - 1) / 2 + (triPair t).1 = t := by
  dsimp only [triPair]
  set s := Nat.sqrt (8 * t + 1); set j := (s + 1) / 2
  have hs_lo := Nat.sqrt_le (8 * t + 1); have hs_hi := Nat.lt_succ_sqrt (8 * t + 1)
  have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hj_pos : 1 ≤ j := by dsimp only [j]; omega
  have h2j_sub : 2 * j - 1 ≤ s := by dsimp only [j]; omega
  have hs_lt_2j1 : s < 2 * j + 1 := by dsimp only [j]; omega
  have hsq_lo := (Nat.mul_le_mul h2j_sub h2j_sub).trans hs_lo
  have hsq_hi : 8 * t + 1 < (2 * j + 1) * (2 * j + 1) := by
    have hle : s + 1 ≤ 2 * j + 1 := by omega
    exact lt_of_lt_of_le hs_hi (Nat.mul_le_mul hle hle)
  have h2tri := two_mul_tri_eq j
  obtain ⟨m, hjm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [hjm] at hsq_lo hsq_hi h2tri ⊢
  have h4lo : 4 * (2 * ((m + 1) * (m + 1 - 1) / 2)) + 1 =
      (2 * (m + 1) - 1) * (2 * (m + 1) - 1) := by
    rw [h2tri, Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
  have h4hi : 4 * (2 * ((m + 1) * (m + 1 - 1) / 2) + 2 * (m + 1)) + 1 =
      (2 * (m + 1) + 1) * (2 * (m + 1) + 1) := by rw [h2tri, Nat.add_sub_cancel]; ring
  have hj_lt_n : m + 1 < n := by
    have h2n := two_mul_tri_eq n
    by_contra hge
    have hnj : n ≤ m + 1 := by omega
    have := Nat.mul_le_mul hnj (Nat.sub_le_sub_right hnj 1)
    omega
  exact ⟨by omega, hj_lt_n, by omega⟩

/-- Exact encoding/decoding round-trip for strict pairs `i < j`:
`triPair (j * (j - 1) / 2 + i) = (i, j)` and `j * (j - 1) / 2 + i < n * (n - 1) / 2` for `j < n`. -/
theorem triPair_encode {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    j * (j - 1) / 2 + i < n * (n - 1) / 2 ∧ triPair (j * (j - 1) / 2 + i) = (i, j) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  set t := (m + 1) * (m + 1 - 1) / 2 + i
  have h2j := two_mul_tri_eq (m + 1); have h2n := two_mul_tri_eq n
  have ht_lt : t < n * (n - 1) / 2 := by
    have hle := Nat.mul_le_mul (by omega : m + 2 ≤ n) (by omega : m + 1 ≤ n - 1)
    have hstep : 2 * t < (m + 2) * (m + 1) := by
      dsimp only [t]; simp only [Nat.add_sub_cancel] at h2j ⊢; nlinarith
    omega
  have hlo : (2 * (m + 1) - 1) * (2 * (m + 1) - 1) ≤ 8 * t + 1 := by
    have h4 : 4 * (2 * ((m + 1) * (m + 1 - 1) / 2)) + 1 =
        (2 * (m + 1) - 1) * (2 * (m + 1) - 1) := by
      rw [h2j, Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
    dsimp only [t]; omega
  have hhi : 8 * t + 1 < (2 * (m + 1) + 1) * (2 * (m + 1) + 1) := by
    have h4 : 4 * (2 * ((m + 1) * (m + 1 - 1) / 2) + 2 * (m + 1)) + 1 =
        (2 * (m + 1) + 1) * (2 * (m + 1) + 1) := by rw [h2j, Nat.add_sub_cancel]; ring
    dsimp only [t]; omega
  have hs_lo := Nat.le_sqrt.mpr hlo
  have hs_hi : Nat.sqrt (8 * t + 1) < 2 * (m + 1) + 1 := by
    by_contra hge
    have hle : 2 * (m + 1) + 1 ≤ Nat.sqrt (8 * t + 1) := by omega
    have := (Nat.mul_le_mul hle hle).trans (Nat.sqrt_le (8 * t + 1)); omega
  have hj_eq : (Nat.sqrt (8 * t + 1) + 1) / 2 = m + 1 := by omega
  exact ⟨ht_lt, by dsimp only [triPair]; rw [hj_eq]; exact Prod.ext (by dsimp only [t]; omega) rfl⟩

private lemma one_add_tri_eq (n : ℕ) :
    1 + n + n * (n - 1) / 2 = 1 + n * (n + 1) / 2 := by
  have h1 := two_mul_tri_eq n; have h2 := two_mul_tri_eq (n + 1)
  simp only [Nat.add_sub_cancel, mul_comm (n + 1) n] at h2
  have hmul : n * (n + 1) = n * (n - 1) + 2 * n := by
    cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
  omega

/-- Total Boolean entry predicate for `canonicalPSDFactor`: returns `true` iff `ℓ < 1 + n*(n+1)/2`,
`r < n`, `c < n`, and the `(r, c)` entry of the `ℓ`-th `{0, 1}` factor matrix is `1`. -/
def canonicalPSDFactorBit (n ℓ r c : ℕ) : Bool :=
  decide (ℓ < 1 + n * (n + 1) / 2) && decide (r < n) && decide (c < n) &&
    if ℓ = 0 then decide (r = c)
    else if ℓ ≤ n then decide (r = ℓ - 1) && decide (c = ℓ - 1)
    else
      let p := triPair (ℓ - (n + 1))
      decide (c = 0) && (decide (r = p.1) || decide (r = p.2))

lemma canonicalPSDFactorBit_def (n ℓ r c : ℕ) :
    canonicalPSDFactorBit n ℓ r c =
      (decide (ℓ < 1 + n * (n + 1) / 2) && decide (r < n) && decide (c < n) &&
        if ℓ = 0 then decide (r = c)
        else if ℓ ≤ n then decide (r = ℓ - 1) && decide (c = ℓ - 1)
        else
          let p := triPair (ℓ - (n + 1))
          decide (c = 0) && (decide (r = p.1) || decide (r = p.2))) := rfl

/-- Canonical `{0, 1}`-valued `n × n` integer factor matrices indexed by
`ℓ : Fin (1 + n * (n + 1) / 2)`:
- `ℓ = 0`: the identity matrix `1`;
- `1 ≤ ℓ ≤ n`: diagonal matrix unit `E_{i,i}` at `i = ℓ - 1`;
- `n + 1 ≤ ℓ`: rank-one column matrix with `1` at `(i, 0)` and `(j, 0)` for
  `(i, j) = triPair (ℓ - (n + 1))`. -/
def canonicalPSDFactor (n : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun r c ↦ if canonicalPSDFactorBit n ℓ.1 r.1 c.1 then 1 else 0

lemma canonicalPSDFactor_def (n : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2)) :
    canonicalPSDFactor n ℓ =
      Matrix.of fun r c ↦ if canonicalPSDFactorBit n ℓ.1 r.1 c.1 then 1 else 0 := rfl

@[simp, grind =]
lemma canonicalPSDFactor_apply (n : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2)) (r c : Fin n) :
    canonicalPSDFactor n ℓ r c = if canonicalPSDFactorBit n ℓ.1 r.1 c.1 then 1 else 0 := rfl

/-- Every entry of `canonicalPSDFactor n ℓ` lies in `{0, 1}`. -/
theorem canonicalPSDFactor_entry_zero_or_one (n : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2))
    (r c : Fin n) : canonicalPSDFactor n ℓ r c = 0 ∨ canonicalPSDFactor n ℓ r c = 1 := by
  by_cases h : canonicalPSDFactorBit n ℓ.1 r.1 c.1 = true <;> simp [canonicalPSDFactor_apply, h]

/-- Agreement between `canonicalPSDFactorBit` and `(canonicalPSDFactor n ℓ r c = 1)`. -/
theorem canonicalPSDFactorBit_eq_decide (n : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2)) (r c : Fin n) :
    canonicalPSDFactorBit n ℓ.1 r.1 c.1 = decide (canonicalPSDFactor n ℓ r c = 1) := by
  cases h : canonicalPSDFactorBit n ℓ.1 r.1 c.1 <;> simp [canonicalPSDFactor_apply, h]

/-- Canonical positive-semidefinite spanning family of $\mathbb{S}^n$ of size `1 + n * (n + 1) / 2`,
defined by `V * Vᵀ` for `V = (canonicalPSDFactor n ℓ).map Int.cast`. -/
def canonicalPSDBasis (n : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2)) : Matrix (Fin n) (Fin n) ℝ :=
  let V : Matrix (Fin n) (Fin n) ℝ := (canonicalPSDFactor n ℓ).map Int.cast
  V * Vᵀ

lemma canonicalPSDBasis_def (n : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2)) :
    canonicalPSDBasis n ℓ =
      (let V : Matrix (Fin n) (Fin n) ℝ := (canonicalPSDFactor n ℓ).map Int.cast; V * Vᵀ) := rfl

/-- Every matrix in `canonicalPSDBasis n` is symmetric. -/
theorem isSymm_canonicalPSDBasis (n : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2)) :
    (canonicalPSDBasis n ℓ).IsSymm := Matrix.isSymm_mul_transpose_self _

/-- Every matrix in `canonicalPSDBasis n` is positive semidefinite. -/
theorem posSemidef_canonicalPSDBasis (n : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2)) :
    (canonicalPSDBasis n ℓ).PosSemidef := by
  let V : Matrix (Fin n) (Fin n) ℝ := (canonicalPSDFactor n ℓ).map Int.cast
  have hconj : Vᴴ = Vᵀ := by ext r c; simp
  simpa [canonicalPSDBasis, hconj] using Matrix.posSemidef_self_mul_conjTranspose V

private lemma canonicalPSDBasis_zero (n : ℕ) :
    canonicalPSDBasis n ⟨0, by omega⟩ = 1 := by
  have hV : ((canonicalPSDFactor n ⟨0, by omega⟩).map (Int.cast : ℤ → ℝ)) = 1 := by
    refine Matrix.ext fun r c ↦ ?_
    have h0 : 0 < 1 + n * (n + 1) / 2 := by omega
    simp only [Matrix.map_apply, canonicalPSDFactor_apply, canonicalPSDFactorBit, h0,
      r.2, c.2, decide_true, Bool.true_and, ↓reduceIte, Matrix.one_apply, Fin.ext_iff]
    by_cases h : r.1 = c.1 <;> simp [h]
  dsimp only [canonicalPSDBasis]; rw [hV, Matrix.transpose_one, mul_one]

private lemma canonicalPSDBasis_diag (n : ℕ) (i : Fin n) :
    canonicalPSDBasis n ⟨i.1 + 1, by have := one_add_tri_eq n; omega⟩ =
      Matrix.of (fun r c : Fin n ↦ if r = i ∧ c = i then (1 : ℝ) else 0) := by
  let ℓ : Fin (1 + n * (n + 1) / 2) := ⟨i.1 + 1, by have := one_add_tri_eq n; omega⟩
  let V : Matrix (Fin n) (Fin n) ℝ := (canonicalPSDFactor n ℓ).map Int.cast
  have hV : ∀ r c : Fin n, V r c = if r = i ∧ c = i then 1 else 0 := fun r c ↦ by
    have hlt := ℓ.2; have hne0 : ℓ.1 ≠ 0 := by dsimp only [ℓ]; omega
    have hlen : ℓ.1 ≤ n := by dsimp only [ℓ]; omega
    have hsub : ℓ.1 - 1 = i.1 := by dsimp only [ℓ]; omega
    simp only [V, Matrix.map_apply, canonicalPSDFactor_apply, canonicalPSDFactorBit, hlt, r.2, c.2,
      decide_true, Bool.true_and, hne0, ↓reduceIte, hlen, hsub, Fin.ext_iff]
    by_cases hr : r.1 = i.1 <;> by_cases hc : c.1 = i.1 <;> simp [hr, hc]
  change V * Vᵀ = _
  refine Matrix.ext fun r c ↦ ?_
  rw [Matrix.mul_apply, Matrix.of_apply, Finset.sum_congr rfl fun k _ ↦ by
    rw [hV r k, Matrix.transpose_apply, hV c k]]
  by_cases hri : r = i
  · rw [hri]; by_cases hci : c = i
    · rw [hci, Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp)]; simp
    · simp [hci]
  · simp [hri]

private lemma canonicalPSDBasis_pair (n : ℕ) {i j : Fin n} (hij : i.1 < j.1) :
    canonicalPSDBasis n ⟨n + 1 + (j.1 * (j.1 - 1) / 2 + i.1), by
        have h1 := (triPair_encode hij j.2).1; have h2 := one_add_tri_eq n; omega⟩ =
      Matrix.vecMulVec
        (fun r : Fin n ↦ (if r = i then (1 : ℝ) else 0) + (if r = j then 1 else 0))
        (fun r : Fin n ↦ (if r = i then (1 : ℝ) else 0) + (if r = j then 1 else 0)) := by
  have ht := triPair_encode hij j.2
  let ℓ : Fin (1 + n * (n + 1) / 2) := ⟨n + 1 + (j.1 * (j.1 - 1) / 2 + i.1), by
    have := one_add_tri_eq n; omega⟩
  let V : Matrix (Fin n) (Fin n) ℝ := (canonicalPSDFactor n ℓ).map Int.cast
  let z0 : Fin n := ⟨0, by omega⟩
  let u : Fin n → ℝ := fun r ↦ (if r = i then 1 else 0) + (if r = j then 1 else 0)
  have hij_ne : i ≠ j := fun h ↦ by subst h; omega
  have hu_val : ∀ r : Fin n, (if r = i ∨ r = j then (1 : ℝ) else 0) = u r := fun r ↦ by
    by_cases hri : r = i
    · subst hri; simp [u, hij_ne]
    · by_cases hrj : r = j <;> [subst hrj; skip] <;> simp [u, Ne.symm hij_ne, *]
  have hV : ∀ r c : Fin n, V r c = if c = z0 then u r else 0 := fun r c ↦ by
    have hlt := ℓ.2; have hne0 : ℓ.1 ≠ 0 := by dsimp only [ℓ]; omega
    have hnle : ¬ ℓ.1 ≤ n := by dsimp only [ℓ]; omega
    have hsub : ℓ.1 - (n + 1) = j.1 * (j.1 - 1) / 2 + i.1 := by dsimp only [ℓ]; omega
    simp only [V, Matrix.map_apply, canonicalPSDFactor_apply, canonicalPSDFactorBit, hlt, r.2, c.2,
      decide_true, Bool.true_and, hne0, ↓reduceIte, hnle, hsub, ht.2, ← hu_val r]
    by_cases hc0 : c = z0
    · subst hc0; by_cases hri : r = i
      · subst hri; simp [z0]
      · by_cases hrj : r = j
        · subst hrj; simp [z0]
        · have hri' : r.1 ≠ i.1 := fun h ↦ hri (Fin.ext h)
          have hrj' : r.1 ≠ j.1 := fun h ↦ hrj (Fin.ext h)
          simp [z0, hri, hrj, hri', hrj']
    · have hc0' : c.1 ≠ 0 := fun h ↦ hc0 (Fin.ext h)
      simp [hc0, hc0']
  change V * Vᵀ = Matrix.vecMulVec u u
  refine Matrix.ext fun r c ↦ ?_
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_congr rfl fun k _ ↦ by
    rw [hV r k, Matrix.transpose_apply, hV c k],
    Finset.sum_eq_single z0 (fun k _ hk0 ↦ by simp [hk0]) (by simp)]
  simp

/-- If a symmetric matrix `D : Matrix (Fin n) (Fin n) ℝ` is trace-orthogonal to every element of
`canonicalPSDBasis n`, then `D = 0`. -/
theorem eq_zero_of_trace_canonicalPSDBasis_eq_zero {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm)
    (htr : ∀ ℓ : Fin (1 + n * (n + 1) / 2), (canonicalPSDBasis n ℓ * D).trace = 0) :
    D = 0 := by
  have hdiag : ∀ i : Fin n, D i i = 0 := fun i ↦ by
    have h := htr ⟨i.1 + 1, by have := one_add_tri_eq n; omega⟩
    rw [canonicalPSDBasis_diag n i, Matrix.trace, Finset.sum_eq_single i
      (fun r _ hri ↦ by rw [Matrix.diag_apply, Matrix.mul_apply]; exact
        Finset.sum_eq_zero fun k _ ↦ by rw [Matrix.of_apply]; simp [hri]) (by simp)] at h
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i
      (fun k _ hki ↦ by rw [Matrix.of_apply]; simp [hki]) (by simp)] at h
    simpa using h
  have hoff : ∀ {i j : Fin n}, i.1 < j.1 → D i j = 0 := fun {i j} hij ↦ by
    have h := htr ⟨n + 1 + (j.1 * (j.1 - 1) / 2 + i.1), by
      have h1 := (triPair_encode hij j.2).1; have h2 := one_add_tri_eq n; omega⟩
    rw [canonicalPSDBasis_pair n hij] at h
    let u : Fin n → ℝ := fun r ↦ (if r = i then 1 else 0) + (if r = j then 1 else 0)
    have hsum_u : ∀ f : Fin n → ℝ, ∑ r : Fin n, u r * f r = f i + f j := fun f ↦ by
      simp only [u, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1 : (Matrix.vecMulVec u u * D).trace =
        ∑ r : Fin n, u r * (∑ c : Fin n, u c * D c r) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
    change (Matrix.vecMulVec u u * D).trace = 0 at h
    rw [h1, hsum_u, hsum_u, hsum_u, hdiag i, hdiag j, hD.apply i j] at h; linarith
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.zero_apply]
  rcases lt_trichotomy i.1 j.1 with hij | heq | hji
  · exact hoff hij
  · obtain rfl : i = j := Fin.ext heq; exact hdiag i
  · exact (hD.apply j i).trans (hoff hji)

/-- `canonicalPSDBasis n` spans `{S : Matrix (Fin n) (Fin n) ℝ | S.IsSymm}`. -/
theorem span_canonicalPSDBasis_eq_isSymm (n : ℕ) :
    ∀ S : Matrix (Fin n) (Fin n) ℝ, S.IsSymm →
      S ∈ Submodule.span ℝ (Set.range (canonicalPSDBasis n)) := by
  intro S hS
  let U := Submodule.span ℝ (Set.range (canonicalPSDBasis n))
  have hmem_basis : ∀ ℓ : Fin (1 + n * (n + 1) / 2), canonicalPSDBasis n ℓ ∈ U :=
    fun ℓ ↦ Submodule.subset_span ⟨ℓ, rfl⟩
  have hmem_diag : ∀ i : Fin n,
      Matrix.of (fun r c : Fin n ↦ if r = i ∧ c = i then (1 : ℝ) else 0) ∈ U :=
    fun i ↦ canonicalPSDBasis_diag n i ▸ hmem_basis _
  have hmem_sym_pair : ∀ {i j : Fin n}, i.1 < j.1 →
      Matrix.of (fun r c : Fin n ↦
        if (r = i ∧ c = j) ∨ (r = j ∧ c = i) then (1 : ℝ) else 0) ∈ U := fun {i j} hij ↦ by
    have hij_ne : i ≠ j := fun h ↦ by subst h; omega
    have hji_ne : j ≠ i := Ne.symm hij_ne
    let B := canonicalPSDBasis n ⟨n + 1 + (j.1 * (j.1 - 1) / 2 + i.1), by
      have h1 := (triPair_encode hij j.2).1; have h2 := one_add_tri_eq n; omega⟩
    let Ei := Matrix.of (fun r c : Fin n ↦ if r = i ∧ c = i then (1 : ℝ) else 0)
    let Ej := Matrix.of (fun r c : Fin n ↦ if r = j ∧ c = j then (1 : ℝ) else 0)
    have heq : Matrix.of (fun r c : Fin n ↦
        if (r = i ∧ c = j) ∨ (r = j ∧ c = i) then (1 : ℝ) else 0) = B - Ei - Ej := by
      refine Matrix.ext fun r c ↦ ?_
      dsimp only [B, Ei, Ej]; rw [canonicalPSDBasis_pair n hij]
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.of_apply]
      by_cases hri : r = i
      · subst hri; by_cases hci : c = r <;> [subst hci; by_cases hcj : c = j] <;> simp [*]
      · by_cases hrj : r = j
        · subst hrj; by_cases hci : c = i <;> [subst hci; by_cases hcj : c = r] <;> simp [*]
        · simp [hri, hrj]
    rw [heq]; exact U.sub_mem (U.sub_mem (hmem_basis _) (hmem_diag i)) (hmem_diag j)
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1.1 < p.2.1
  have hS_eq : S =
      (∑ i : Fin n, S i i • Matrix.of (fun r c : Fin n ↦ if r = i ∧ c = i then (1 : ℝ) else 0)) +
      ∑ p ∈ P, S p.1 p.2 • Matrix.of (fun r c : Fin n ↦
        if (r = p.1 ∧ c = p.2) ∨ (r = p.2 ∧ c = p.1) then (1 : ℝ) else 0) := by
    refine Matrix.ext fun r c ↦ ?_
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rcases lt_trichotomy r.1 c.1 with hrc | heq | hcr
    · have hrc_ne : r ≠ c := fun h ↦ by subst h; omega
      have hp : (r, c) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩
      rw [Finset.sum_eq_zero fun i _ ↦ by
          simp [show ¬(r = i ∧ c = i) from fun h ↦ hrc_ne (h.1.trans h.2.symm)],
        zero_add, Finset.sum_eq_single (r, c) ?_ (fun h ↦ (h hp).elim)]; · simp
      intro p hpP hne
      have hp_lt := (Finset.mem_filter.mp hpP).2
      simp [show ¬(r = p.1 ∧ c = p.2) from fun h ↦ hne (Prod.ext h.1.symm h.2.symm),
        show ¬(r = p.2 ∧ c = p.1) from fun h ↦ by
          have := congrArg Fin.val h.1; have := congrArg Fin.val h.2; omega]
    · obtain rfl : r = c := Fin.ext heq
      rw [Finset.sum_eq_zero (s := P) fun p hpP ↦ by
          have hp_ne : p.1 ≠ p.2 := fun h ↦ by
            have := (Finset.mem_filter.mp hpP).2; rw [h] at this; omega
          simp [show ¬(r = p.1 ∧ r = p.2) from fun h ↦ hp_ne (h.1.symm.trans h.2),
            show ¬(r = p.2 ∧ r = p.1) from fun h ↦ hp_ne (h.2.symm.trans h.1)],
        add_zero, Finset.sum_eq_single r (fun i _ hir ↦ by simp [Ne.symm hir]) (by simp)]
      simp
    · have hcr_ne : r ≠ c := fun h ↦ by subst h; omega
      have hp : (c, r) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩
      rw [Finset.sum_eq_zero fun i _ ↦ by
          simp [show ¬(r = i ∧ c = i) from fun h ↦ hcr_ne (h.1.trans h.2.symm)],
        zero_add, Finset.sum_eq_single (c, r) ?_ (fun h ↦ (h hp).elim)]
      · simp [hS.apply c r]
      intro p hpP hne
      have hp_lt := (Finset.mem_filter.mp hpP).2
      simp [show ¬(r = p.1 ∧ c = p.2) from fun h ↦ by
          have := congrArg Fin.val h.1; have := congrArg Fin.val h.2; omega,
        show ¬(r = p.2 ∧ c = p.1) from fun h ↦ hne (Prod.ext h.2.symm h.1.symm)]
  rw [hS_eq]
  exact U.add_mem (U.sum_mem fun i _ ↦ U.smul_mem _ (hmem_diag i))
    (U.sum_mem fun p hp ↦ U.smul_mem _ (hmem_sym_pair (Finset.mem_filter.mp hp).2))

/-- Exact outer-product characterization via `canonicalPSDBasis`: for any symmetric
`X : Matrix (Fin n) (Fin n) ℝ` and any `x : Fin n → ℝ`, `X = Matrix.vecMulVec x x` holds if and
only if `(canonicalPSDBasis n ℓ * (X - Matrix.vecMulVec x x)).trace = 0` for all
`ℓ : Fin (1 + n * (n + 1) / 2)`. -/
theorem eq_vecMulVec_self_iff_trace_canonicalPSDBasis_eq_zero {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (x : Fin n → ℝ) :
    X = Matrix.vecMulVec x x ↔
      ∀ ℓ : Fin (1 + n * (n + 1) / 2),
        (canonicalPSDBasis n ℓ * (X - Matrix.vecMulVec x x)).trace = 0 :=
  ⟨by rintro rfl; simp, fun htr ↦
    sub_eq_zero.mp (eq_zero_of_trace_canonicalPSDBasis_eq_zero
      (hX.sub (Matrix.transpose_vecMulVec x x)) htr)⟩

section PolyTime
open Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encNat encPair encBool

/-- `triPair` is computable in polynomial time on binary naturals. -/
@[fun_prop]
theorem computableInPolyTime_triPair :
    ComputableInPolyTime triPair encNat (encPair encNat encNat) := by
  have hj : ComputableInPolyTime (fun t : ℕ ↦ (Nat.sqrt (8 * t + 1) + 1) / 2) encNat encNat := by
    fun_prop
  have h1 : ComputableInPolyTime
      (fun t : ℕ ↦
        t - ((Nat.sqrt (8 * t + 1) + 1) / 2) * (((Nat.sqrt (8 * t + 1) + 1) / 2) - 1) / 2)
      encNat encNat :=
    binary_sub' id' (binary_div' (binary_mul' hj (binary_sub' hj (const 1))) (const 2))
  exact h1.prod hj

/-- Polynomial-time computability of `canonicalPSDFactorBit` on binary natural tuples. -/
@[fun_prop]
theorem computableInPolyTime_canonicalPSDFactorBit :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ canonicalPSDFactorBit p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encBool := by
  let enc4 := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hbounds : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      decide (p.1.2 < 1 + p.1.1 * (p.1.1 + 1) / 2) && decide (p.2.1 < p.1.1) &&
        decide (p.2.2 < p.1.1)) enc4 encBool := by fun_prop
  have hpair : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ triPair (p.1.2 - (p.1.1 + 1)))
      enc4 (encPair encNat encNat) :=
    computableInPolyTime_triPair.comp (by fun_prop)
  have heq3 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
        decide (q.1.2 = 0) && (decide (q.1.1 = q.2.1) || decide (q.1.1 = q.2.2)))
      enc4 encBool := by fun_prop
  have hrc : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2)
      enc4 (encPair encNat encNat) := by fun_prop
  have hbranch3 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      decide (p.2.2 = 0) &&
        (decide (p.2.1 = (triPair (p.1.2 - (p.1.1 + 1))).1) ||
          decide (p.2.1 = (triPair (p.1.2 - (p.1.1 + 1))).2))) enc4 encBool :=
    heq3.comp (hrc.prod hpair)
  have hbranch2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      decide (p.2.1 = p.1.2 - 1) && decide (p.2.2 = p.1.2 - 1)) enc4 encBool := by fun_prop
  have hbranch1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      decide (p.2.1 = p.2.2)) enc4 encBool := by fun_prop
  have hcond2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      decide (p.1.2 ≤ p.1.1)) enc4 encBool := by fun_prop
  have hcond1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      decide (p.1.2 = 0)) enc4 encBool := by fun_prop
  have hinner : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      if decide (p.1.2 ≤ p.1.1) then decide (p.2.1 = p.1.2 - 1) && decide (p.2.2 = p.1.2 - 1)
      else decide (p.2.2 = 0) &&
        (decide (p.2.1 = (triPair (p.1.2 - (p.1.1 + 1))).1) ||
          decide (p.2.1 = (triPair (p.1.2 - (p.1.1 + 1))).2))) enc4 encBool :=
    hcond2.ite' hbranch2 hbranch3
  have houter : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      if decide (p.1.2 = 0) then decide (p.2.1 = p.2.2)
      else if decide (p.1.2 ≤ p.1.1) then decide (p.2.1 = p.1.2 - 1) && decide (p.2.2 = p.1.2 - 1)
      else decide (p.2.2 = 0) &&
        (decide (p.2.1 = (triPair (p.1.2 - (p.1.1 + 1))).1) ||
          decide (p.2.1 = (triPair (p.1.2 - (p.1.1 + 1))).2))) enc4 encBool :=
    hcond1.ite' hbranch1 hinner
  exact (bool_and' hbounds houter).of_enc_eq fun p ↦ congrArg encBool <| by
    simp only [canonicalPSDFactorBit]
    by_cases h1 : p.1.2 = 0
    · simp [h1]
    · by_cases h2 : p.1.2 ≤ p.1.1 <;> simp [h1, h2]

end PolyTime

end Papers.arxiv_2207_11299
