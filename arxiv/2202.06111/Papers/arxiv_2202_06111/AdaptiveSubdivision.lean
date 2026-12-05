module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Benjamin Decardi-Nelson and Jinfeng Liu, "An efficient implementation of graph-based invariant
set algorithm for constrained nonlinear dynamical systems", arXiv:2202.06111 (v1),
https://arxiv.org/abs/2202.06111. Original paper copyright (c) 2022 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_06111.SymbolicImage

/-!
# Adaptive Cell Subdivision, GPU Parallel Graph Construction, and Convergence

Formalization of Section 3 of Benjamin Decardi-Nelson and Jinfeng Liu, *An efficient
implementation of graph-based invariant set algorithm for constrained nonlinear dynamical systems*
(`arXiv:2202.06111v1`):

1. **Boundary selection (`boundaryCells`)**:
   box enlargement `enlargeBox B δ hδ` around `boxCenter B`, vertex evaluation `boxVertex`,
   `boundaryCells C δ hδ` selecting cells whose enlarged vertices do not all meet `coveringUnion C`,
   topological interiority when `coveringUnion C` is convex, concrete verification on the 24-cell
   `5 × 5 \ {B₂₅}` grid (confirming `B₁, B₁₉ ∈ B(C)` and `B₉ ∉ B(C)`), and verification of the
   missing-neighbor edge case when `B₄` is removed (`B₉ ∉ B(C \ {B₄})`).
2. **`N`-nearest neighbor boundary neighborhood (`nNearestNeighbors`) and adaptive subdivision**:
   relational specification `IsNNearestNeighbors` and canonical selection `nNearestNeighbors`,
   exact verification of the `N = 3` (`{B₂, B₆, B₇}`) and `N = 7` (`{B₂, B₆, B₇, B₃, B₈, B₁₂, B₁₁}`)
   neighborhoods around `B₁`, and `adaptiveSubdivide` preserving `coveringUnion` and
   `R_X ⊆ coveringUnion (I⁺(G))` with cell growth `|C'| ≤ |C| + |C ∩ S|`.
3. **Parallel batch graph construction (`workerSubgraph`)**:
   one-step neighbor sets `forwardAdjacentCells`, per-worker batch subdigraphs `workerSubgraph`,
   exact supremum equality `⨆ i, workerSubgraph f U C (batch i) = symbolicImage f U C`, pairwise
   arc-set disjointness on disjoint batches, and exact arc count summation
   `arcCount_symbolicImage_eq_sum_workerSubgraph`.
4. **Convergence to `R_X`**:
   nested outer-approximation sequence `gisSubdivideIter`, exact intersection convergence
   `⋂ k, coveringUnion (gisSubdivideIter hn f U C₀ k) = largestControlInvariantSet f X U`,
   open-neighborhood convergence `exists_coveringUnion_gisSubdivideIter_subset_of_isOpen`, and
   adaptive GIS iteration `adaptiveGisIter` (see `AdaptiveCounterexample.lean` for the `N = 0`
   counterexample).

## Main declarations

- **Boundary selection & witnesses**: `enlargeBox`, `boxVertex`, `boundaryCells`,
  `mem_boundaryCells_iff`, `subset_interior_coveringUnion_of_not_mem_boundaryCells`,
  `grid24Cell`, `grid24Covering`, `boundaryCells_grid24_witnesses`,
  `boundaryCells_grid24_missing4_edge_case`.
- **`N`-nearest neighbors & adaptive subdivision**: `IsNNearestNeighbors`, `nNearestNeighbors`,
  `isNNearestNeighbors_nNearestNeighbors`, `eq_of_isNNearestNeighbors_of_strict_gap`,
  `nNearestNeighbors_grid24_three`, `nNearestNeighbors_grid24_seven`,
  `adaptiveSubdivisionTargets`, `adaptiveSubdivide`, `coveringUnion_adaptiveSubdivide`,
  `card_adaptiveSubdivide_le`, `subset_coveringUnion_nonLeavingCells_adaptive`.
- **Parallel graph construction**: `forwardAdjacentCells`, `workerSubgraph`,
  `iSup_workerSubgraph_eq`, `pairwise_disjoint_arcSet_workerSubgraph`,
  `arcCount_symbolicImage_eq_sum_workerSubgraph`.
- **Convergence & adaptive iteration**: `gisSubdivideIter`,
  `coveringUnion_gisSubdivideIter_antitone`, `largestControlInvariantSet_subset_gisSubdivideIter`,
  `iInter_coveringUnion_gisSubdivideIter_eq`,
  `exists_coveringUnion_gisSubdivideIter_subset_of_isOpen`, `tendsto_coveringDiam_gisSubdivideIter`,
  `adaptiveGisIter`.

## Source correspondence

- `main.tex` (`arXiv:2202.06111v1`):
  - Section 3.1.1 (, ,
    Remark 1, lines 321–360).
  - Section 3.1.2 (, Remark 2, lines 361–402).
  - Section 3.2 (, lines 404–427).
  - Section 3.3 (lines 428–433).

## Formalization Notes

- Section 3.3 (lines 430–433) asserts that adaptive subdivision affects only the rate of
  convergence and not convergence to `R_X` itself even when only boundary cells (`N = 0`) are
  subdivided; formalized with an explicit 2D `C^∞` counterexample in `AdaptiveCounterexample.lean`.
-/

@[expose] public section

noncomputable section

open Filter Function Relation Set
open scoped Topology

namespace Papers.arxiv_2202_06111

/-! ### 1. Cell Enlargement, Boundary Selection, and `N`-Nearest Neighbors -/

section BoundaryAndNeighbors

variable {n : ℕ}

/-- Box obtained by scaling `B` about `boxCenter B` by factor `1 + δ` for `δ > 0`. -/
def enlargeBox (B : BoxIntegral.Box (Fin n)) (δ : ℝ) (hδ : 0 < δ) :
    BoxIntegral.Box (Fin n) where
  lower := fun i ↦ boxCenter B i - (1 + δ) * ((B.upper i - B.lower i) / 2)
  upper := fun i ↦ boxCenter B i + (1 + δ) * ((B.upper i - B.lower i) / 2)
  lower_lt_upper i := by
    have hside : 0 < B.upper i - B.lower i := sub_pos.mpr (B.lower_lt_upper i)
    have hpos : 0 < (1 + δ) * ((B.upper i - B.lower i) / 2) := by positivity
    linarith

@[simp]
theorem enlargeBox_lower (B : BoxIntegral.Box (Fin n)) (δ : ℝ) (hδ : 0 < δ) (i : Fin n) :
    (enlargeBox B δ hδ).lower i =
      B.lower i - (δ / 2) * (B.upper i - B.lower i) := by
  simp only [enlargeBox, boxCenter_apply]
  ring

@[simp]
theorem enlargeBox_upper (B : BoxIntegral.Box (Fin n)) (δ : ℝ) (hδ : 0 < δ) (i : Fin n) :
    (enlargeBox B δ hδ).upper i =
      B.upper i + (δ / 2) * (B.upper i - B.lower i) := by
  simp only [enlargeBox, boxCenter_apply]
  ring

/-- Vertex of a box `B` indexed by a sign assignment `s : Fin n → Bool` (`false` selects `lower`,
`true` selects `upper`). -/
def boxVertex (B : BoxIntegral.Box (Fin n)) (s : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if s i then B.upper i else B.lower i

/-- Definitional characterization of `boxVertex`. -/
theorem boxVertex_def (B : BoxIntegral.Box (Fin n)) (s : Fin n → Bool) :
    boxVertex B s = WithLp.toLp 2 fun i ↦ if s i then B.upper i else B.lower i :=
  rfl

/-- Coordinate evaluation of `boxVertex`. -/
@[simp, grind =]
theorem boxVertex_apply (B : BoxIntegral.Box (Fin n)) (s : Fin n → Bool) (i : Fin n) :
    boxVertex B s i = if s i then B.upper i else B.lower i :=
  rfl

/-- Every vertex `boxVertex B s` belongs to `closedBoxSet B`. -/
theorem boxVertex_mem_closedBoxSet (B : BoxIntegral.Box (Fin n)) (s : Fin n → Bool) :
    boxVertex B s ∈ closedBoxSet B := by
  intro i
  rw [boxVertex_apply]
  cases s i
  · exact ⟨le_rfl, B.lower_le_upper i⟩
  · exact ⟨B.lower_le_upper i, le_rfl⟩

/-- Boundary cells `B(C)` selected with enlargement factor `δ > 0`: cells `B ∈ C` for which at
least one vertex of `enlargeBox B δ hδ` does not belong to `coveringUnion C`. -/
def boundaryCells (C : Finset (BoxIntegral.Box (Fin n))) (δ : ℝ) (hδ : 0 < δ) :
    Finset (BoxIntegral.Box (Fin n)) := by
  classical
  exact C.filter fun B ↦ ¬ ∀ s : Fin n → Bool, boxVertex (enlargeBox B δ hδ) s ∈ coveringUnion C

/-- Definitional characterization of `boundaryCells`. -/
theorem boundaryCells_def (C : Finset (BoxIntegral.Box (Fin n))) (δ : ℝ) (hδ : 0 < δ) :
    boundaryCells C δ hδ = by
      classical
      exact C.filter fun B ↦
        ¬ ∀ s : Fin n → Bool, boxVertex (enlargeBox B δ hδ) s ∈ coveringUnion C :=
  rfl

/-- Membership characterization for `boundaryCells`. -/
@[simp, grind =]
theorem mem_boundaryCells_iff {C : Finset (BoxIntegral.Box (Fin n))} {δ : ℝ} {hδ : 0 < δ}
    {B : BoxIntegral.Box (Fin n)} :
    B ∈ boundaryCells C δ hδ ↔
      B ∈ C ∧ ∃ s : Fin n → Bool, boxVertex (enlargeBox B δ hδ) s ∉ coveringUnion C := by
  classical
  simp [boundaryCells]

/-- Every boundary cell belongs to `C`. -/
theorem boundaryCells_subset (C : Finset (BoxIntegral.Box (Fin n))) (δ : ℝ) (hδ : 0 < δ) :
    boundaryCells C δ hδ ⊆ C := by
  classical
  exact Finset.filter_subset _ C

private lemma sum_piFinBool_split {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → ℝ) :
    (∑ s : Fin n → Bool, g s) =
      ∑ s₀ : {s : Fin n → Bool // s j = false},
        (g (Function.update s₀.1 j false) + g (Function.update s₀.1 j true)) := by
  let e : (Fin n → Bool) ≃ Bool × {s : Fin n → Bool // s j = false} :=
    { toFun := fun s ↦ (s j, ⟨Function.update s j false, Function.update_self j false s⟩)
      invFun := fun p ↦ Function.update p.2.1 j p.1
      left_inv := fun s ↦ by
        ext i; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      right_inv := fun p ↦ by
        rcases p with ⟨b, ⟨s, hs⟩⟩
        ext1
        · simp
        · ext i; by_cases hij : i = j
          · subst hij; simp [hs]
          · simp [hij] }
  rw [Fintype.sum_equiv e _ (fun p ↦ g (Function.update p.2.1 j p.1)) fun s ↦ ?_]
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, add_comm, ← Finset.sum_add_distrib]
  · have heq : Function.update (Function.update s j false) j (s j) = s := by
      ext i; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp [e, heq]

private lemma update_eq_of_eq_false {n : ℕ} {j : Fin n} (s₀ : {s : Fin n → Bool // s j = false})
    (b : Bool) : Function.update (Function.update s₀.1 j b) j false = s₀.1 := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [s₀.2]
  · simp [hij]

private lemma sum_piFinBool_sub_eq {n : ℕ} (j : Fin n) (w f : (Fin n → Bool) → ℝ)
    (hw_zero : ∀ s, s j = true → w s = 0) :
    (∑ s₀ : {s : Fin n → Bool // s j = false}, w s₀.1 * f s₀.1) = ∑ s, w s * f s := by
  rw [sum_piFinBool_split j (fun s ↦ w s * f s)]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  have h1 : Function.update s₀.1 j false = s₀.1 := by
    ext i; by_cases hij : i = j <;> simp [hij, s₀.2]
  have h2 : w (Function.update s₀.1 j true) = 0 :=
    hw_zero _ (Function.update_self j true s₀.1)
  rw [h1, h2, zero_mul, add_zero]

private lemma mem_convexHull_boxVertex_aux (B : BoxIntegral.Box (Fin n)) (k : ℕ) (hk : k ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBoxSet B) :
    ∃ (w : (Fin n → Bool) → ℝ),
      (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
      (∀ s (i : Fin n), k ≤ i.val → s i = true → w s = 0) ∧
      ∀ i : Fin n, i.val < k → (∑ s, w s * boxVertex B s i) = x i := by
  induction k with
  | zero =>
    refine ⟨fun s ↦ if s = fun _ ↦ false then 1 else 0,
      fun s ↦ ?_, ?_, fun s i _ hi ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · simp
    · have hne : s ≠ fun _ ↦ false := fun h ↦ by simp [h] at hi
      simp [hne]
    · omega
  | succ k ih =>
    obtain ⟨w, hw0, hw1, hw_supp, hcoords⟩ := ih (by omega)
    let j : Fin n := ⟨k, hk⟩
    have hj_len : 0 < B.upper j - B.lower j := sub_pos.mpr (B.lower_lt_upper j)
    let t : ℝ := (x j - B.lower j) / (B.upper j - B.lower j)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx j).1) hj_len.le
    have ht1 : t ≤ 1 := (div_le_one hj_len).mpr (sub_le_sub_right (hx j).2 (B.lower j))
    let w' : (Fin n → Bool) → ℝ := fun s ↦
      (if s j then t else 1 - t) * w (Function.update s j false)
    refine ⟨w', fun s ↦ ?_, ?_, fun s i hik hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hfac : 0 ≤ (if s j then t else 1 - t) := by
        cases s j <;> simp [ht0, sub_nonneg.mpr ht1]
      exact mul_nonneg hfac (hw0 _)
    · rw [sum_piFinBool_split j w']
      have hterm : ∀ s₀ : {s : Fin n → Bool // s j = false},
          w' (Function.update s₀.1 j false) + w' (Function.update s₀.1 j true) = w s₀.1 := by
        intro s₀
        simp only [w', Function.update_self, update_eq_of_eq_false, Bool.false_eq_true, ↓reduceIte]
        ring
      simp_rw [hterm]
      have hsub := sum_piFinBool_sub_eq j w (fun _ ↦ 1) (fun s hs ↦ hw_supp s j le_rfl hs)
      simpa using hsub.trans (by simpa using hw1)
    · have hij : i ≠ j := fun heq ↦ by
        have : i.val = k := congrArg Fin.val heq
        omega
      have hupd : Function.update s j false i = true := by simp [hij, hi]
      have hw_val : w (Function.update s j false) = 0 :=
        hw_supp (Function.update s j false) i (by omega) hupd
      simp [w', hw_val]
    · by_cases hik : i.val < k
      · have hij : i ≠ j := fun heq ↦ by
          have : i.val = k := congrArg Fin.val heq
          omega
        rw [sum_piFinBool_split j fun s ↦ w' s * boxVertex B s i]
        have hterm : ∀ s₀ : {s : Fin n → Bool // s j = false},
            w' (Function.update s₀.1 j false) * boxVertex B (Function.update s₀.1 j false) i +
            w' (Function.update s₀.1 j true) * boxVertex B (Function.update s₀.1 j true) i =
            w s₀.1 * boxVertex B s₀.1 i := by
          intro s₀
          have hv1 : boxVertex B (Function.update s₀.1 j false) i = boxVertex B s₀.1 i := by
            simp [boxVertex_apply, hij]
          have hv2 : boxVertex B (Function.update s₀.1 j true) i = boxVertex B s₀.1 i := by
            simp [boxVertex_apply, hij]
          simp only [w', Function.update_self, update_eq_of_eq_false,
            Bool.false_eq_true, ↓reduceIte, hv1, hv2]
          ring
        simp_rw [hterm]
        exact (sum_piFinBool_sub_eq j w (fun s ↦ boxVertex B s i)
          (fun s hs ↦ hw_supp s j le_rfl hs)).trans (hcoords i hik)
      · obtain rfl : j = i := Fin.ext (by dsimp [j]; omega)
        rw [sum_piFinBool_split j fun s ↦ w' s * boxVertex B s j]
        have hterm : ∀ s₀ : {s : Fin n → Bool // s j = false},
            w' (Function.update s₀.1 j false) * boxVertex B (Function.update s₀.1 j false) j +
            w' (Function.update s₀.1 j true) * boxVertex B (Function.update s₀.1 j true) j =
            w s₀.1 * ((1 - t) * B.lower j + t * B.upper j) := by
          intro s₀
          simp only [w', boxVertex_apply, Function.update_self, update_eq_of_eq_false,
            Bool.false_eq_true, ↓reduceIte]
          ring
        have hbase_sum : (∑ s₀ : {s : Fin n → Bool // s j = false}, w s₀.1) = 1 := by
          have hsub := sum_piFinBool_sub_eq j w (fun _ ↦ 1) (fun s hs ↦ hw_supp s j le_rfl hs)
          simpa using hsub.trans (by simpa using hw1)
        simp_rw [hterm, ← Finset.sum_mul, hbase_sum, one_mul]
        dsimp [t]
        field_simp [hj_len.ne']
        ring

/-- Every closed box `closedBoxSet B` is contained in the convex hull of its `2^n` vertices
`Set.range (boxVertex B)`. -/
theorem closedBoxSet_subset_convexHull_boxVertex (B : BoxIntegral.Box (Fin n)) :
    closedBoxSet B ⊆ convexHull ℝ (Set.range (boxVertex B)) := by
  intro x hx
  obtain ⟨w, hw0, hw1, _, hcoords⟩ := mem_convexHull_boxVertex_aux B n le_rfl hx
  rw [convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, w, fun s _ ↦ hw0 s, hw1, ?_⟩
  ext i
  rw [Finset.univ.affineCombination_eq_linear_combination (boxVertex B) w hw1]
  simpa [smul_eq_mul] using hcoords i i.isLt

/-- Topological interiority of non-boundary cells on convex coverings: if `coveringUnion C` is
convex and `B ∈ C \ boundaryCells C δ hδ` (so every vertex of `enlargeBox B δ hδ` meets
`coveringUnion C`), then `closedBoxSet B ⊆ interior (coveringUnion C)`. -/
theorem subset_interior_coveringUnion_of_not_mem_boundaryCells
    {C : Finset (BoxIntegral.Box (Fin n))} {δ : ℝ} {hδ : 0 < δ}
    (hconv : Convex ℝ (coveringUnion C))
    {B : BoxIntegral.Box (Fin n)} (hBC : B ∈ C) (hnot : B ∉ boundaryCells C δ hδ) :
    closedBoxSet B ⊆ interior (coveringUnion C) := by
  have hverts : Set.range (boxVertex (enlargeBox B δ hδ)) ⊆ coveringUnion C := by
    rintro _ ⟨s, rfl⟩
    by_contra hmiss
    exact hnot (mem_boundaryCells_iff.mpr ⟨hBC, s, hmiss⟩)
  have henl_sub : closedBoxSet (enlargeBox B δ hδ) ⊆ coveringUnion C :=
    (closedBoxSet_subset_convexHull_boxVertex (enlargeBox B δ hδ)).trans
      (hconv.convexHull_subset_iff.mpr hverts)
  let openEnl : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
      Set.Ioo ((enlargeBox B δ hδ).lower i) ((enlargeBox B δ hδ).upper i)
  have hopen : IsOpen openEnl :=
    isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
  have hsub_open : closedBoxSet B ⊆ openEnl := by
    intro x hx
    rw [Set.mem_iInter]
    intro i
    simp only [Set.mem_preimage, Set.mem_Ioo, enlargeBox_lower, enlargeBox_upper]
    have hside : 0 < (δ / 2) * (B.upper i - B.lower i) := by
      have h1 : 0 < B.upper i - B.lower i := sub_pos.mpr (B.lower_lt_upper i)
      positivity
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hopen_sub : openEnl ⊆ coveringUnion C := by
    intro x hx
    refine henl_sub fun i ↦ ?_
    have hxi := (Set.mem_iInter.mp hx) i
    exact Set.Ioo_subset_Icc_self hxi
  exact hsub_open.trans (interior_maximal hopen_sub hopen)

/-- Relational specification of `N`-nearest neighbors of cell `B` inside `C \ {B}` measured by
Euclidean distance between `boxCenter` points. -/
def IsNNearestNeighbors (C : Finset (BoxIntegral.Box (Fin n)))
    (B : BoxIntegral.Box (Fin n)) (N : ℕ) (S : Finset (BoxIntegral.Box (Fin n))) : Prop :=
  S ⊆ C ∧ B ∉ S ∧
    (B ∈ C → S.card = min N (C.card - 1)) ∧ (B ∉ C → S.card = min N C.card) ∧
    ∀ B₁ ∈ S, ∀ B₂ ∈ C, B₂ ≠ B → B₂ ∉ S →
      dist (boxCenter B₁) (boxCenter B) ≤ dist (boxCenter B₂) (boxCenter B)

/-- Canonical `N`-nearest neighbor selection `nNearestNeighbors C B N` obtained by sorting
`C \ {B}` in nondecreasing order of Euclidean distance from `boxCenter B` and taking the first `N`
cells. -/
def nNearestNeighbors (C : Finset (BoxIntegral.Box (Fin n)))
    (B : BoxIntegral.Box (Fin n)) (N : ℕ) : Finset (BoxIntegral.Box (Fin n)) := by
  classical
  exact (((C.erase B).toList.mergeSort
    (fun B₁ B₂ ↦
      decide (dist (boxCenter B₁) (boxCenter B) ≤ dist (boxCenter B₂) (boxCenter B)))).take
      N).toFinset

/-- For `N = 0`, `nNearestNeighbors C B 0` is empty. -/
@[simp]
theorem nNearestNeighbors_zero (C : Finset (BoxIntegral.Box (Fin n)))
    (B : BoxIntegral.Box (Fin n)) :
    nNearestNeighbors C B 0 = ∅ := by
  classical
  simp [nNearestNeighbors]

/-- `nNearestNeighbors C B N` satisfies `IsNNearestNeighbors C B N`. -/
theorem isNNearestNeighbors_nNearestNeighbors (C : Finset (BoxIntegral.Box (Fin n)))
    (B : BoxIntegral.Box (Fin n)) (N : ℕ) :
    IsNNearestNeighbors C B N (nNearestNeighbors C B N) := by
  classical
  let le : BoxIntegral.Box (Fin n) → BoxIntegral.Box (Fin n) → Bool :=
    fun B₁ B₂ ↦ decide (dist (boxCenter B₁) (boxCenter B) ≤ dist (boxCenter B₂) (boxCenter B))
  let L : List (BoxIntegral.Box (Fin n)) := (C.erase B).toList.mergeSort le
  have hperm : L.Perm (C.erase B).toList := List.mergeSort_perm _ _
  have hL_nodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hL_sorted : L.Pairwise (fun a b ↦ le a b = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b ↦ by
        simp only [decide_eq_true_eq, Bool.or_eq_true]
        exact le_total _ _)
      _
  have htake_nodup : (L.take N).Nodup := hL_nodup.take
  have hS_eq : nNearestNeighbors C B N = (L.take N).toFinset := rfl
  have hmem_take_erase : ∀ B', B' ∈ L.take N → B' ∈ C.erase B := fun B' hB' ↦
    Finset.mem_toList.mp (hperm.mem_iff.mp (List.mem_of_mem_take hB'))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B' hB'
    rw [hS_eq, List.mem_toFinset] at hB'
    exact Finset.mem_of_mem_erase (hmem_take_erase B' hB')
  · intro hB_in
    rw [hS_eq, List.mem_toFinset] at hB_in
    exact (Finset.mem_erase.mp (hmem_take_erase B hB_in)).1 rfl
  · intro hBC
    rw [hS_eq, List.toFinset_card_of_nodup htake_nodup, List.length_take,
      hperm.length_eq, Finset.length_toList, Finset.card_erase_of_mem hBC]
  · intro hBC
    rw [hS_eq, List.toFinset_card_of_nodup htake_nodup, List.length_take,
      hperm.length_eq, Finset.length_toList, Finset.erase_eq_of_notMem hBC]
  · intro B₁ hB₁ B₂ hB₂C hB₂ne hB₂S
    rw [hS_eq, List.mem_toFinset] at hB₁ hB₂S
    have hB₂L : B₂ ∈ L :=
      hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hB₂ne, hB₂C⟩))
    obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem hB₁
    have hi_N : i < N := by
      have := List.length_take_le N L
      omega
    have hi_L : i < L.length := by
      have := List.length_take_le' N L
      omega
    have hi_L_eq : L[i] = B₁ := by simpa using hi_eq
    obtain ⟨j, hj_L, hj_eq⟩ := List.getElem_of_mem hB₂L
    have hj_ge : N ≤ j := by
      by_contra hlt
      have hj_N : j < N := Nat.lt_of_not_ge hlt
      have hmem_take : B₂ ∈ L.take N := by
        rw [List.mem_take_iff_getElem]
        exact ⟨j, Nat.lt_min.mpr ⟨hj_N, hj_L⟩, hj_eq⟩
      exact hB₂S hmem_take
    have hij : i < j := lt_of_lt_of_le hi_N hj_ge
    have hrel := (List.pairwise_iff_getElem.mp hL_sorted) i j hi_L hj_L hij
    simp only [le, hi_L_eq, hj_eq, decide_eq_true_eq] at hrel
    exact hrel

/-- Uniqueness of `IsNNearestNeighbors` under strict distance gap: if `S` has size `N` in `C \ {B}`
and every cell in `S` is strictly closer to `boxCenter B` than every cell in `(C \ {B}) \ S`, then
every `N`-nearest neighbor set `S'` equals `S`. -/
theorem eq_of_isNNearestNeighbors_of_strict_gap
    {C : Finset (BoxIntegral.Box (Fin n))} {B : BoxIntegral.Box (Fin n)} {N : ℕ}
    {S S' : Finset (BoxIntegral.Box (Fin n))}
    (hS : IsNNearestNeighbors C B N S) (hS' : IsNNearestNeighbors C B N S')
    (hgap : ∀ B₁ ∈ S, ∀ B₂ ∈ C, B₂ ≠ B → B₂ ∉ S →
      dist (boxCenter B₁) (boxCenter B) < dist (boxCenter B₂) (boxCenter B)) :
    S' = S := by
  classical
  have hcard : S.card = S'.card := by
    by_cases hBC : B ∈ C
    · exact (hS.2.2.1 hBC).trans (hS'.2.2.1 hBC).symm
    · exact (hS.2.2.2.1 hBC).trans (hS'.2.2.2.1 hBC).symm
  have hsub : S' ⊆ S := by
    intro x hx
    by_contra hxS
    have hxC : x ∈ C := hS'.1 hx
    have hxB : x ≠ B := fun h ↦ hS'.2.1 (h ▸ hx)
    have hnot_sub : ¬ (S ⊆ S') := by
      intro hSS'
      have heq : S = S' := Finset.eq_of_subset_of_card_le hSS' hcard.ge
      exact hxS (heq ▸ hx)
    obtain ⟨y, hyS, hyS'⟩ := Finset.not_subset.mp hnot_sub
    have hyC : y ∈ C := hS.1 hyS
    have hyB : y ≠ B := fun h ↦ hS.2.1 (h ▸ hyS)
    have hlt : dist (boxCenter y) (boxCenter B) < dist (boxCenter x) (boxCenter B) :=
      hgap y hyS x hxC hxB hxS
    have hle : dist (boxCenter x) (boxCenter B) ≤ dist (boxCenter y) (boxCenter B) :=
      hS'.2.2.2.2 x hx y hyC hyB hyS'
    linarith
  exact Finset.eq_of_subset_of_card_le hsub hcard.le

end BoundaryAndNeighbors

/-! ### 2. Concrete 24-Cell Grid Witnesses for Boundary Selection and `N`-Nearest Neighbors -/

section Grid24Witnesses

private def grid24Box (col row : ℕ) : BoxIntegral.Box (Fin 2) where
  lower := fun i ↦ if i = 0 then (col : ℝ) else (4 - row : ℝ)
  upper := fun i ↦ if i = 0 then (col + 1 : ℝ) else (5 - row : ℝ)
  lower_lt_upper i := by
    fin_cases i <;> simp ; norm_num

private lemma grid24Box_inj : Function.Injective2 grid24Box := by
  intro c₁ c₂ r₁ r₂ h
  have hc : (grid24Box c₁ r₁).lower 0 = (grid24Box c₂ r₂).lower 0 :=
    congrFun (congrArg BoxIntegral.Box.lower h) 0
  have hr : (grid24Box c₁ r₁).lower 1 = (grid24Box c₂ r₂).lower 1 :=
    congrFun (congrArg BoxIntegral.Box.lower h) 1
  simp only [grid24Box, ↓reduceIte, Fin.reduceEq] at hc hr
  have hc_eq : c₁ = c₂ := Nat.cast_injective hc
  have hr_eq : r₁ = r₂ := by
    have : (4 : ℝ) - (r₁ : ℝ) = (4 : ℝ) - (r₂ : ℝ) := hr
    have : (r₁ : ℝ) = (r₂ : ℝ) := by linarith
    exact Nat.cast_injective this
  exact ⟨hc_eq, hr_eq⟩

/-- Cell `B_k` (`1 ≤ k ≤ 24`) in the 24-cell `5 × 5 \ {B₂₅}` grid. -/
def grid24Cell (k : Fin 24) : BoxIntegral.Box (Fin 2) where
  lower := fun i ↦ if i = 0 then ((k.val % 5 : ℕ) : ℝ) else (4 - (k.val / 5 : ℕ) : ℝ)
  upper := fun i ↦ if i = 0 then ((k.val % 5 : ℕ) + 1 : ℝ) else (5 - (k.val / 5 : ℕ) : ℝ)
  lower_lt_upper i := by
    fin_cases i <;> simp ; norm_num

private lemma grid24Cell_eq_grid24Box (k : Fin 24) :
    grid24Cell k = grid24Box (k.val % 5) (k.val / 5) := rfl

/-- The 24-cell finite covering `{B₁, ..., B₂₄}` obtained by removing the bottom-right corner
cell `B₂₅` from a `5 × 5` unit square grid. -/
def grid24Covering : Finset (BoxIntegral.Box (Fin 2)) := by
  classical
  exact Finset.univ.image grid24Cell

/-- Injectivity of the 24-cell indexing map `grid24Cell`. -/
theorem grid24Cell_inj : Function.Injective grid24Cell := by
  intro a b hab
  obtain ⟨hmod, hdiv⟩ := grid24Box_inj hab
  ext
  omega

private lemma mem_closedBoxSet_grid24Box_iff {c r : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closedBoxSet (grid24Box c r) ↔
      (c : ℝ) ≤ x 0 ∧ x 0 ≤ (c : ℝ) + 1 ∧
      (4 : ℝ) - (r : ℝ) ≤ x 1 ∧ x 1 ≤ (5 : ℝ) - (r : ℝ) := by
  rw [mem_closedBoxSet_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [grid24Box, ↓reduceIte, Fin.reduceEq] at h0 h1
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  · rintro ⟨h0a, h0b, h1a, h1b⟩ i
    fin_cases i
    · simp only [grid24Box]; exact ⟨h0a, h0b⟩
    · simp only [grid24Box]; exact ⟨h1a, h1b⟩

private lemma mem_coveringUnion_grid24Covering_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ coveringUnion grid24Covering ↔
      ∃ k : Fin 24, x ∈ closedBoxSet (grid24Cell k) := by
  classical
  rw [mem_coveringUnion_iff]
  simp only [grid24Covering, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨B, ⟨k, rfl⟩, hx⟩
    exact ⟨k, hx⟩
  · rintro ⟨k, hx⟩
    exact ⟨grid24Cell k, ⟨k, rfl⟩, hx⟩

private lemma boxVertex_enlargeBox_grid24Box (c r : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (s : Fin 2 → Bool) :
    boxVertex (enlargeBox (grid24Box c r) δ hδ) s 0 =
        (if s 0 then (c : ℝ) + 1 + δ / 2 else (c : ℝ) - δ / 2) ∧
      boxVertex (enlargeBox (grid24Box c r) δ hδ) s 1 =
        (if s 1 then (5 : ℝ) - (r : ℝ) + δ / 2 else (4 : ℝ) - (r : ℝ) - δ / 2) := by
  constructor
  · rw [boxVertex_apply]
    cases s 0
    · simp [grid24Box]
    · simp [grid24Box]
  · rw [boxVertex_apply]
    cases s 1
    · simp [grid24Box]; ring
    · simp [grid24Box]; ring

private lemma grid24Cell8_enlargeVertex_mem {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 2)
    (s : Fin 2 → Bool) :
    ∃ k : Fin 24, k ≠ 3 ∧
      boxVertex (enlargeBox (grid24Cell 8) δ hδ₀) s ∈ closedBoxSet (grid24Cell k) := by
  have hv8 : grid24Cell 8 = grid24Box 3 1 := rfl
  rw [hv8]
  have hxy := boxVertex_enlargeBox_grid24Box 3 1 δ hδ₀ s
  cases hb0 : s 0 <;> cases hb1 : s 1 <;>
    simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte] at hxy
  · refine ⟨⟨12, by decide⟩, by decide, ?_⟩
    have hv12 : grid24Cell ⟨12, by decide⟩ = grid24Box 2 2 := rfl
    rw [hv12, mem_closedBoxSet_grid24Box_iff, hxy.1, hxy.2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> { norm_num; linarith }
  · refine ⟨⟨2, by decide⟩, by decide, ?_⟩
    have hv2 : grid24Cell ⟨2, by decide⟩ = grid24Box 2 0 := rfl
    rw [hv2, mem_closedBoxSet_grid24Box_iff, hxy.1, hxy.2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> { norm_num; linarith }
  · refine ⟨⟨14, by decide⟩, by decide, ?_⟩
    have hv14 : grid24Cell ⟨14, by decide⟩ = grid24Box 4 2 := rfl
    rw [hv14, mem_closedBoxSet_grid24Box_iff, hxy.1, hxy.2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> { norm_num; linarith }
  · refine ⟨⟨4, by decide⟩, by decide, ?_⟩
    have hv4 : grid24Cell ⟨4, by decide⟩ = grid24Box 4 0 := rfl
    rw [hv4, mem_closedBoxSet_grid24Box_iff, hxy.1, hxy.2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> { norm_num; linarith }

/-- Exact boundary-cell classification on the 24-cell `5 × 5 \ {B₂₅}` grid (for any `0 < δ < 2`):
corner cell `B₁` (index `0`) and hole-adjacent cell `B₁₉` (index `18`) are boundary cells,
whereas interior cell `B₉` (index `8`) is not selected as a boundary cell. -/
theorem boundaryCells_grid24_witnesses {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 2) :
    grid24Cell 0 ∈ boundaryCells grid24Covering δ hδ₀ ∧
      grid24Cell 18 ∈ boundaryCells grid24Covering δ hδ₀ ∧
      grid24Cell 8 ∉ boundaryCells grid24Covering δ hδ₀ := by
  classical
  have hmem : ∀ k : Fin 24, grid24Cell k ∈ grid24Covering :=
    fun k ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_boundaryCells_iff]
    refine ⟨hmem 0, fun _ ↦ false, ?_⟩
    rw [mem_coveringUnion_grid24Covering_iff]
    rintro ⟨k, hk⟩
    have hv0 : grid24Cell 0 = grid24Box 0 0 := rfl
    rw [hv0] at hk
    have hv := (boxVertex_enlargeBox_grid24Box 0 0 δ hδ₀ (fun _ ↦ false)).1
    rw [grid24Cell_eq_grid24Box] at hk
    have hx := (mem_closedBoxSet_grid24Box_iff.mp hk).1
    simp only [Bool.false_eq_true, ↓reduceIte, CharP.cast_eq_zero, zero_sub] at hv
    have hk0 : (0 : ℝ) ≤ (k.val % 5 : ℕ) := Nat.cast_nonneg _
    linarith
  · rw [mem_boundaryCells_iff]
    refine ⟨hmem 18, fun i ↦ if i = 0 then true else false, ?_⟩
    rw [mem_coveringUnion_grid24Covering_iff]
    rintro ⟨k, hk⟩
    have hv18 : grid24Cell 18 = grid24Box 3 3 := rfl
    rw [hv18] at hk
    have hxy := boxVertex_enlargeBox_grid24Box 3 3 δ hδ₀ (fun i ↦ if i = 0 then true else false)
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.reduceEq] at hxy
    rw [grid24Cell_eq_grid24Box] at hk
    have hx := mem_closedBoxSet_grid24Box_iff.mp hk
    have h3x : (3 : ℝ) + 1 + δ / 2 ≤ ((k.val % 5 : ℕ) : ℝ) + 1 := by linarith [hxy.1, hx.2.1]
    have h3y : (4 : ℝ) - ((k.val / 5 : ℕ) : ℝ) ≤ (4 : ℝ) - 3 - δ / 2 := by
      linarith [hxy.2, hx.2.2.1]
    have hmod_ge : 4 ≤ k.val % 5 := by
      have : (3 : ℝ) < ((k.val % 5 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have hdiv_ge : 4 ≤ k.val / 5 := by
      have : (3 : ℝ) < ((k.val / 5 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    omega
  · rw [mem_boundaryCells_iff, not_and]
    intro _
    push Not
    intro s
    rw [mem_coveringUnion_grid24Covering_iff]
    obtain ⟨k, _, hk⟩ := grid24Cell8_enlargeVertex_mem hδ₀ hδ₂ s
    exact ⟨k, hk⟩

/-- Missing-neighbor edge case: if cell `B₄` (index `3`) is removed from the 24-cell grid, then
cell `B₉` (index `8`, directly adjacent to `B₄`) is still not selected by `boundaryCells`,
whereas `B₈` (index `7`, directly adjacent to `B₉`) is selected as a boundary cell and has `B₉`
as a nearest neighbor. -/
theorem boundaryCells_grid24_missing4_edge_case {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ < 2) :
    let C' := by
      classical
      exact grid24Covering.erase (grid24Cell 3)
    grid24Cell 8 ∉ boundaryCells C' δ hδ₀ ∧
      grid24Cell 7 ∈ boundaryCells C' δ hδ₀ := by
  classical
  intro C'
  have hmemC' : ∀ k : Fin 24, k ≠ 3 → grid24Cell k ∈ C' := fun k hk ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hk (grid24Cell_inj heq),
      Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  have hcovC' : ∀ {x : EuclideanSpace ℝ (Fin 2)} (k : Fin 24),
      k ≠ 3 → x ∈ closedBoxSet (grid24Cell k) → x ∈ coveringUnion C' :=
    fun k hk hx ↦ mem_coveringUnion_iff.mpr ⟨grid24Cell k, hmemC' k hk, hx⟩
  refine ⟨?_, ?_⟩
  · rw [mem_boundaryCells_iff, not_and]
    intro _
    push Not
    intro s
    obtain ⟨k, hk3, hk⟩ := grid24Cell8_enlargeVertex_mem hδ₀ hδ₂ s
    exact hcovC' k hk3 hk
  · rw [mem_boundaryCells_iff]
    refine ⟨hmemC' 7 (by decide), fun _ ↦ true, ?_⟩
    rw [mem_coveringUnion_iff]
    rintro ⟨B, hBC', hvB⟩
    rw [Finset.mem_erase] at hBC'
    rcases Finset.mem_image.mp hBC'.2 with ⟨k, _, rfl⟩
    have hv7 : grid24Cell 7 = grid24Box 2 1 := rfl
    rw [hv7] at hvB
    have hxy := boxVertex_enlargeBox_grid24Box 2 1 δ hδ₀ (fun _ ↦ true)
    simp only [↓reduceIte] at hxy
    rw [grid24Cell_eq_grid24Box] at hvB
    have hx := mem_closedBoxSet_grid24Box_iff.mp hvB
    have hk_mod_ge : 3 ≤ k.val % 5 := by
      have : (2 : ℝ) < ((k.val % 5 : ℕ) : ℝ) := by linarith [hxy.1, hx.2.1]
      exact_mod_cast this
    have hk_mod_lt : k.val % 5 < 4 := by
      have : ((k.val % 5 : ℕ) : ℝ) < 4 := by linarith [hxy.1, hx.1]
      exact_mod_cast this
    have hk_div_lt : k.val / 5 < 1 := by
      have : ((k.val / 5 : ℕ) : ℝ) < 1 := by linarith [hxy.2, hx.2.2.2]
      exact_mod_cast this
    have hk_eq : k = 3 := by
      ext
      omega
    exact hBC'.1 (congrArg grid24Cell hk_eq)

private lemma dist_sq_boxCenter_grid24Box (c₁ r₁ c₂ r₂ : ℕ) :
    dist (boxCenter (grid24Box c₁ r₁)) (boxCenter (grid24Box c₂ r₂)) ^ 2 =
      ((c₁ : ℝ) - (c₂ : ℝ)) ^ 2 + ((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, boxCenter_apply, grid24Box,
    ↓reduceIte, Fin.reduceEq]
  ring

private lemma fin24_grid_dist_three {k : Fin 24} (hk : k ∉ ({0, 1, 5, 6} : Finset (Fin 24))) :
    4 ≤ (k.val % 5) ^ 2 + (k.val / 5) ^ 2 := by
  decide +revert

private lemma fin24_grid_dist_seven {k : Fin 24}
    (hk : k ∉ ({0, 1, 5, 6, 2, 7, 11, 10} : Finset (Fin 24))) :
    8 ≤ (k.val % 5) ^ 2 + (k.val / 5) ^ 2 := by
  decide +revert

/-- Exact `3`-nearest neighbor verification around cell `B₁` (index `0`) on the 24-cell grid:
`nNearestNeighbors grid24Covering (grid24Cell 0) 3 = {B₂, B₆, B₇}`. -/
theorem nNearestNeighbors_grid24_three :
    nNearestNeighbors grid24Covering (grid24Cell 0) 3 =
      ({1, 5, 6} : Finset (Fin 24)).map ⟨grid24Cell, grid24Cell_inj⟩ := by
  classical
  let S : Finset (BoxIntegral.Box (Fin 2)) :=
    ({1, 5, 6} : Finset (Fin 24)).map ⟨grid24Cell, grid24Cell_inj⟩
  have hS_sub : S ⊆ grid24Covering := by
    intro B hB
    rcases Finset.mem_map.mp hB with ⟨k, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have h0_not : grid24Cell 0 ∉ S := by
    rw [Finset.mem_map]
    rintro ⟨k, hk, heq⟩
    have hk0 : k = 0 := grid24Cell_inj heq
    subst hk0
    revert hk
    decide
  have hS_card : S.card = 3 := by
    rw [Finset.card_map]
    decide
  have hcov_card : grid24Covering.card = 24 := by
    rw [grid24Covering, Finset.card_image_of_injective _ grid24Cell_inj, Finset.card_fin]
  have h0_mem : grid24Cell 0 ∈ grid24Covering :=
    Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 24))
  have hgap : ∀ B₁ ∈ S, ∀ B₂ ∈ grid24Covering, B₂ ≠ grid24Cell 0 → B₂ ∉ S →
      dist (boxCenter B₁) (boxCenter (grid24Cell 0)) <
        dist (boxCenter B₂) (boxCenter (grid24Cell 0)) := by
    intro B₁ hB₁ B₂ hB₂ hne0 hnotS
    rcases Finset.mem_map.mp hB₁ with ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨k, _, rfl⟩
    have hk_set : k ∉ ({0, 1, 5, 6} : Finset (Fin 24)) := by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hne0 rfl
      · exact hnotS (Finset.mem_map.mpr ⟨1, by decide, rfl⟩)
      · exact hnotS (Finset.mem_map.mpr ⟨5, by decide, rfl⟩)
      · exact hnotS (Finset.mem_map.mpr ⟨6, by decide, rfl⟩)
    have h4_le : 4 ≤ (k.val % 5) ^ 2 + (k.val / 5) ^ 2 := fin24_grid_dist_three hk_set
    have hd₂ : 4 ≤ dist (boxCenter (grid24Cell k)) (boxCenter (grid24Cell 0)) ^ 2 := by
      rw [grid24Cell_eq_grid24Box, grid24Cell_eq_grid24Box, dist_sq_boxCenter_grid24Box]
      simp only [Fin.val_zero, Nat.zero_mod, CharP.cast_eq_zero, sub_zero, Nat.zero_div]
      exact_mod_cast h4_le
    have hd₁ : dist (boxCenter (grid24Cell j)) (boxCenter (grid24Cell 0)) ^ 2 ≤ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;>
        · rw [grid24Cell_eq_grid24Box, grid24Cell_eq_grid24Box, dist_sq_boxCenter_grid24Box]
          norm_num
    have hsq_lt : dist (boxCenter (grid24Cell j)) (boxCenter (grid24Cell 0)) ^ 2 <
        dist (boxCenter (grid24Cell k)) (boxCenter (grid24Cell 0)) ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq_lt
  have hS_is : IsNNearestNeighbors grid24Covering (grid24Cell 0) 3 S := by
    refine ⟨hS_sub, h0_not, fun _ ↦ ?_, fun h ↦ False.elim (h h0_mem),
      fun B₁ hB₁ B₂ hB₂ hne0 hnotS ↦ (hgap B₁ hB₁ B₂ hB₂ hne0 hnotS).le⟩
    rw [hS_card, hcov_card]
    decide
  exact eq_of_isNNearestNeighbors_of_strict_gap hS_is
    (isNNearestNeighbors_nNearestNeighbors grid24Covering (grid24Cell 0) 3) hgap

/-- Exact `7`-nearest neighbor verification around cell `B₁` (index `0`) on the 24-cell grid:
`nNearestNeighbors grid24Covering (grid24Cell 0) 7 = {B₂, B₆, B₇, B₃, B₈, B₁₂, B₁₁}`. -/
theorem nNearestNeighbors_grid24_seven :
    nNearestNeighbors grid24Covering (grid24Cell 0) 7 =
      ({1, 5, 6, 2, 7, 11, 10} : Finset (Fin 24)).map ⟨grid24Cell, grid24Cell_inj⟩ := by
  classical
  let S : Finset (BoxIntegral.Box (Fin 2)) :=
    ({1, 5, 6, 2, 7, 11, 10} : Finset (Fin 24)).map ⟨grid24Cell, grid24Cell_inj⟩
  have hS_sub : S ⊆ grid24Covering := by
    intro B hB
    rcases Finset.mem_map.mp hB with ⟨k, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have h0_not : grid24Cell 0 ∉ S := by
    rw [Finset.mem_map]
    rintro ⟨k, hk, heq⟩
    have hk0 : k = 0 := grid24Cell_inj heq
    subst hk0
    revert hk
    decide
  have hS_card : S.card = 7 := by
    rw [Finset.card_map]
    decide
  have hcov_card : grid24Covering.card = 24 := by
    rw [grid24Covering, Finset.card_image_of_injective _ grid24Cell_inj, Finset.card_fin]
  have h0_mem : grid24Cell 0 ∈ grid24Covering :=
    Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 24))
  have hgap : ∀ B₁ ∈ S, ∀ B₂ ∈ grid24Covering, B₂ ≠ grid24Cell 0 → B₂ ∉ S →
      dist (boxCenter B₁) (boxCenter (grid24Cell 0)) <
        dist (boxCenter B₂) (boxCenter (grid24Cell 0)) := by
    intro B₁ hB₁ B₂ hB₂ hne0 hnotS
    rcases Finset.mem_map.mp hB₁ with ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨k, _, rfl⟩
    have hk_set : k ∉ ({0, 1, 5, 6, 2, 7, 11, 10} : Finset (Fin 24)) := by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hne0 rfl
      · exact hnotS (Finset.mem_map.mpr ⟨1, by decide, rfl⟩)
      · exact hnotS (Finset.mem_map.mpr ⟨5, by decide, rfl⟩)
      · exact hnotS (Finset.mem_map.mpr ⟨6, by decide, rfl⟩)
      · exact hnotS (Finset.mem_map.mpr ⟨2, by decide, rfl⟩)
      · exact hnotS (Finset.mem_map.mpr ⟨7, by decide, rfl⟩)
      · exact hnotS (Finset.mem_map.mpr ⟨11, by decide, rfl⟩)
      · exact hnotS (Finset.mem_map.mpr ⟨10, by decide, rfl⟩)
    have h8_le : 8 ≤ (k.val % 5) ^ 2 + (k.val / 5) ^ 2 := fin24_grid_dist_seven hk_set
    have hd₂ : 8 ≤ dist (boxCenter (grid24Cell k)) (boxCenter (grid24Cell 0)) ^ 2 := by
      rw [grid24Cell_eq_grid24Box, grid24Cell_eq_grid24Box, dist_sq_boxCenter_grid24Box]
      simp only [Fin.val_zero, Nat.zero_mod, CharP.cast_eq_zero, sub_zero, Nat.zero_div]
      exact_mod_cast h8_le
    have hd₁ : dist (boxCenter (grid24Cell j)) (boxCenter (grid24Cell 0)) ^ 2 ≤ 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [grid24Cell_eq_grid24Box, grid24Cell_eq_grid24Box, dist_sq_boxCenter_grid24Box]
          norm_num
    have hsq_lt : dist (boxCenter (grid24Cell j)) (boxCenter (grid24Cell 0)) ^ 2 <
        dist (boxCenter (grid24Cell k)) (boxCenter (grid24Cell 0)) ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq_lt
  have hS_is : IsNNearestNeighbors grid24Covering (grid24Cell 0) 7 S := by
    refine ⟨hS_sub, h0_not, fun _ ↦ ?_, fun h ↦ False.elim (h h0_mem),
      fun B₁ hB₁ B₂ hB₂ hne0 hnotS ↦ (hgap B₁ hB₁ B₂ hB₂ hne0 hnotS).le⟩
    rw [hS_card, hcov_card]
    decide
  exact eq_of_isNNearestNeighbors_of_strict_gap hS_is
    (isNNearestNeighbors_nNearestNeighbors grid24Covering (grid24Cell 0) 7) hgap

end Grid24Witnesses

/-! ### 3. Adaptive Subdivision and Parallel Batch Graph Construction -/

section AdaptiveAndParallel

variable {n m : ℕ}

/-- Cells selected for adaptive subdivision: the union of `boundaryCells C δ hδ` and their
`N`-nearest neighbors `nNearestNeighbors C B N`. -/
def adaptiveSubdivisionTargets (C : Finset (BoxIntegral.Box (Fin n)))
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) : Finset (BoxIntegral.Box (Fin n)) := by
  classical
  exact boundaryCells C δ hδ ∪ (boundaryCells C δ hδ).biUnion fun B ↦ nNearestNeighbors C B N

/-- Definitional characterization of `adaptiveSubdivisionTargets`. -/
theorem adaptiveSubdivisionTargets_def (C : Finset (BoxIntegral.Box (Fin n)))
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    adaptiveSubdivisionTargets C δ hδ N = by
      classical
      exact boundaryCells C δ hδ ∪
        (boundaryCells C δ hδ).biUnion fun B ↦ nNearestNeighbors C B N :=
  rfl

/-- Adaptive subdivision step: bisects each cell `B ∈ C ∩ targets` along coordinate `i₀` and
retains each cell `B ∈ C \ targets` unsubdivided. -/
def adaptiveSubdivide (C : Finset (BoxIntegral.Box (Fin n))) (i₀ : Fin n)
    (targets : Finset (BoxIntegral.Box (Fin n))) : Finset (BoxIntegral.Box (Fin n)) := by
  classical
  exact subdivideCovering (C ∩ targets) i₀ ∪ (C \ targets)

/-- Definitional characterization of `adaptiveSubdivide`. -/
theorem adaptiveSubdivide_def (C : Finset (BoxIntegral.Box (Fin n))) (i₀ : Fin n)
    (targets : Finset (BoxIntegral.Box (Fin n))) :
    adaptiveSubdivide C i₀ targets = by
      classical
      exact subdivideCovering (C ∩ targets) i₀ ∪ (C \ targets) :=
  rfl

/-- Membership characterization for `adaptiveSubdivide`. -/
@[simp, grind =]
theorem mem_adaptiveSubdivide_iff {C : Finset (BoxIntegral.Box (Fin n))} {i₀ : Fin n}
    {targets : Finset (BoxIntegral.Box (Fin n))} {B' : BoxIntegral.Box (Fin n)} :
    B' ∈ adaptiveSubdivide C i₀ targets ↔
      (∃ B ∈ C, B ∈ targets ∧ (B' = bisectBoxLower B i₀ ∨ B' = bisectBoxUpper B i₀)) ∨
      (B' ∈ C ∧ B' ∉ targets) := by
  classical
  simp only [adaptiveSubdivide, Finset.mem_union, mem_subdivideCovering_iff, Finset.mem_inter,
    Finset.mem_sdiff]
  aesop

/-- Adaptive subdivision preserves the covered subset of `EuclideanSpace ℝ (Fin n)`:
`coveringUnion (adaptiveSubdivide C i₀ targets) = coveringUnion C`. -/
theorem coveringUnion_adaptiveSubdivide (C : Finset (BoxIntegral.Box (Fin n))) (i₀ : Fin n)
    (targets : Finset (BoxIntegral.Box (Fin n))) :
    coveringUnion (adaptiveSubdivide C i₀ targets) = coveringUnion C := by
  ext x
  simp only [mem_coveringUnion_iff, mem_adaptiveSubdivide_iff]
  constructor
  · rintro ⟨B', (⟨B, hBC, _, rfl | rfl⟩ | ⟨hB', _⟩), hxB'⟩
    · refine ⟨B, hBC, ?_⟩
      rw [← closedBoxSet_bisectBoxLower_union_upper B i₀]
      exact Set.mem_union_left _ hxB'
    · refine ⟨B, hBC, ?_⟩
      rw [← closedBoxSet_bisectBoxLower_union_upper B i₀]
      exact Set.mem_union_right _ hxB'
    · exact ⟨B', hB', hxB'⟩
  · rintro ⟨B, hBC, hxB⟩
    by_cases hBt : B ∈ targets
    · rw [← closedBoxSet_bisectBoxLower_union_upper B i₀] at hxB
      rcases hxB with hxB | hxB
      · exact ⟨bisectBoxLower B i₀, .inl ⟨B, hBC, hBt, .inl rfl⟩, hxB⟩
      · exact ⟨bisectBoxUpper B i₀, .inl ⟨B, hBC, hBt, .inr rfl⟩, hxB⟩
    · exact ⟨B, .inr ⟨hBC, hBt⟩, hxB⟩

/-- Cell count bound under adaptive subdivision:
`|(adaptiveSubdivide C i₀ targets)| ≤ |C| + |(C ∩ targets)|`. -/
theorem card_adaptiveSubdivide_le (C : Finset (BoxIntegral.Box (Fin n))) (i₀ : Fin n)
    (targets : Finset (BoxIntegral.Box (Fin n))) :
    (adaptiveSubdivide C i₀ targets).card ≤
      C.card + by
        classical
        exact (C ∩ targets).card := by
  classical
  calc
    (adaptiveSubdivide C i₀ targets).card
      ≤ (subdivideCovering (C ∩ targets) i₀).card + (C \ targets).card :=
        Finset.card_union_le _ _
    _ ≤ 2 * (C ∩ targets).card + (C \ targets).card :=
        Nat.add_le_add_right (card_subdivideCovering_le (C ∩ targets) i₀) _
    _ = ((C ∩ targets).card + (C \ targets).card) + (C ∩ targets).card := by omega
    _ = C.card + (C ∩ targets).card := by rw [Finset.card_inter_add_card_sdiff]

private lemma exists_trajectory_in_largestControlInvariantSet
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ largestControlInvariantSet f X U) :
    ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (uSeq : ℕ → EuclideanSpace ℝ (Fin m)),
      xSeq 0 = x ∧
      ∀ k : ℕ, xSeq k ∈ largestControlInvariantSet f X U ∧
        uSeq k ∈ U ∧ xSeq (k + 1) = f (xSeq k) (uSeq k) := by
  have hinv := isControlInvariantSet_largestControlInvariantSet f X U
  exact (mem_largestControlInvariantSet_iff_exists_trajectory
    f (largestControlInvariantSet f X U) U).mp
    (subset_largestControlInvariantSet_of_isControlInvariantSet
      f (largestControlInvariantSet f X U) U ⟨Set.Subset.rfl, hinv.2⟩ hx)

/-- Outer approximation preservation under arbitrary refinement: if `R_X ⊆ coveringUnion C`, then
`R_X ⊆ coveringUnion (nonLeavingCells f U C)`. -/
theorem largestControlInvariantSet_subset_coveringUnion_nonLeavingCells
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {C : Finset (BoxIntegral.Box (Fin n))}
    (hRC : largestControlInvariantSet f X U ⊆ coveringUnion C) :
    largestControlInvariantSet f X U ⊆ coveringUnion (nonLeavingCells f U C) := by
  classical
  intro x hx
  obtain ⟨xSeq, uSeq, hx0, htraj⟩ :=
    exists_trajectory_in_largestControlInvariantSet f X U hx
  have hcov : ∀ k : ℕ, ∃ B : C, xSeq k ∈ closedBoxSet B.1 := by
    intro k
    obtain ⟨B, hBC, hxB⟩ := mem_coveringUnion_iff.mp (hRC (htraj k).1)
    exact ⟨⟨B, hBC⟩, hxB⟩
  let z : ℕ → C := fun k ↦ Classical.choose (hcov k)
  have hz_mem : ∀ k : ℕ, xSeq k ∈ closedBoxSet (z k).1 := fun k ↦ Classical.choose_spec (hcov k)
  have hz_path : IsAdmissiblePath (symbolicImage f U C) z := by
    intro k
    rw [symbolicImage_adj_iff]
    exact ⟨xSeq k, hz_mem k, uSeq k, (htraj k).2.1, (htraj k).2.2 ▸ hz_mem (k + 1)⟩
  refine mem_coveringUnion_iff.mpr ⟨(z 0).1, ?_, hx0 ▸ hz_mem 0⟩
  exact mem_nonLeavingCells_iff.mpr ⟨(z 0).2, z, rfl, hz_path⟩

/-- Outer approximation preservation under adaptive subdivision: whenever
`R_X ⊆ coveringUnion C`, subdividing any target subset `targets` and filtering to non-leaving
cells preserves `R_X ⊆ coveringUnion (nonLeavingCells f U (adaptiveSubdivide C i₀ targets))`. -/
theorem subset_coveringUnion_nonLeavingCells_adaptive
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {C : Finset (BoxIntegral.Box (Fin n))} (i₀ : Fin n)
    (targets : Finset (BoxIntegral.Box (Fin n)))
    (hRC : largestControlInvariantSet f X U ⊆ coveringUnion C) :
    largestControlInvariantSet f X U ⊆
      coveringUnion (nonLeavingCells f U (adaptiveSubdivide C i₀ targets)) := by
  refine largestControlInvariantSet_subset_coveringUnion_nonLeavingCells f X U ?_
  rw [coveringUnion_adaptiveSubdivide]
  exact hRC

/-- Forward adjacent cell set `B_i⁺ = {B_j ∈ C | B_j ∩ F(B_i) ≠ ∅}` computed by a worker for
cell `B_i`. -/
def forwardAdjacentCells
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C : Finset (BoxIntegral.Box (Fin n)))
    (B : BoxIntegral.Box (Fin n)) : Finset (BoxIntegral.Box (Fin n)) := by
  classical
  exact C.filter fun B' ↦ (closedBoxSet B' ∩ cellImage f U B).Nonempty

/-- Membership characterization for `forwardAdjacentCells`: for `B, B' ∈ C`, `B' ∈ B⁺` iff
`(symbolicImage f U C).Adj ⟨B, _⟩ ⟨B', _⟩`. -/
theorem mem_forwardAdjacentCells_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {C : Finset (BoxIntegral.Box (Fin n))} {B B' : C} :
    B'.1 ∈ forwardAdjacentCells f U C B.1 ↔ (symbolicImage f U C).Adj B B' := by
  classical
  rw [forwardAdjacentCells, Finset.mem_filter, symbolicImage_adj_def]
  exact and_iff_right B'.2

/-- Worker subdigraph `G_i` constructed by a parallel subprocess responsible for cell batch
`batch : Finset C`. -/
def workerSubgraph
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C : Finset (BoxIntegral.Box (Fin n)))
    (batch : Finset C) : Digraph C where
  Adj B₁ B₂ := B₁ ∈ batch ∧ B₂.1 ∈ forwardAdjacentCells f U C B₁.1

@[simp]
theorem workerSubgraph_adj_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {C : Finset (BoxIntegral.Box (Fin n))} {batch : Finset C} {B₁ B₂ : C} :
    (workerSubgraph f U C batch).Adj B₁ B₂ ↔
      B₁ ∈ batch ∧ (symbolicImage f U C).Adj B₁ B₂ := by
  simp only [workerSubgraph, mem_forwardAdjacentCells_iff]

/-- Merging worker subdigraphs over any family of batches covering `C` recovers
`symbolicImage f U C` identically. -/
theorem iSup_workerSubgraph_eq {ι : Type*}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C : Finset (BoxIntegral.Box (Fin n)))
    (batch : ι → Finset C) (hcover : ∀ B : C, ∃ i : ι, B ∈ batch i) :
    (⨆ i : ι, workerSubgraph f U C (batch i)) = symbolicImage f U C := by
  ext B₁ B₂
  simp only [Digraph.iSup_adj, workerSubgraph_adj_iff]
  constructor
  · rintro ⟨i, _, hadj⟩
    exact hadj
  · intro hadj
    obtain ⟨i, hi⟩ := hcover B₁
    exact ⟨i, hi, hadj⟩

/-- Pairwise disjoint batches yield pairwise disjoint worker arc sets (race-free parallel edge
assembly). -/
theorem pairwise_disjoint_arcSet_workerSubgraph {ι : Type*}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C : Finset (BoxIntegral.Box (Fin n)))
    (batch : ι → Finset C) (hdisj : Pairwise (Disjoint on batch)) :
    Pairwise (Disjoint on fun i ↦ (workerSubgraph f U C (batch i)).arcSet) := by
  intro i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro ⟨B₁, B₂⟩ hi hj
  simp only [Digraph.mem_arcSet_iff, workerSubgraph_adj_iff] at hi hj
  exact Finset.disjoint_left.mp (hdisj hij) hi.1 hj.1

/-- Total arc count of `symbolicImage f U C` equals the sum of worker subdigraph arc counts over
any finite partition of `C` into batches. -/
theorem arcCount_symbolicImage_eq_sum_workerSubgraph {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C : Finset (BoxIntegral.Box (Fin n)))
    (batch : ι → Finset C)
    (hcover : ∀ B : C, ∃ i : ι, B ∈ batch i)
    (hdisj : Pairwise (Disjoint on batch)) :
    (symbolicImage f U C).arcCount =
      ∑ i : ι, (workerSubgraph f U C (batch i)).arcCount := by
  classical
  have huniv : (Finset.univ : Finset C) = Finset.univ.biUnion batch := by
    ext B
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    exact hcover B
  rw [← (symbolicImage f U C).sum_outDegree_eq_arcCount, huniv, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (workerSubgraph f U C (batch i)).sum_outDegree_eq_arcCount]
    have hzero : ∀ B ∈ (Finset.univ \ batch i),
        (workerSubgraph f U C (batch i)).outDegree B = 0 := by
      intro B hB
      rw [Finset.mem_sdiff] at hB
      rw [Digraph.outDegree_eq_zero_iff]
      intro B' hadj
      exact hB.2 (workerSubgraph_adj_iff.mp hadj).1
    have hsplit := Finset.sum_inter_add_sum_sdiff (Finset.univ : Finset C) (batch i)
      (fun B ↦ (workerSubgraph f U C (batch i)).outDegree B)
    rw [Finset.univ_inter, Finset.sum_eq_zero hzero, add_zero] at hsplit
    rw [← hsplit]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard]
    congr 1
    ext B'
    simp only [Digraph.mem_outNeighborSet_iff, workerSubgraph_adj_iff, hB, true_and]
  · intro i _ j _ hij
    exact hdisj hij

end AdaptiveAndParallel

/-! ### 4. Convergence to `R_X` and Counterexample for `N = 0` -/

section Convergence

/-- Standard GIS subdivision-and-selection sequence `C_k` starting from `C₀` (with `0 < n`):
`C_{k+1} = nonLeavingCells f U (subdivideCovering C_k ⟨k % n, ...⟩)`. -/
def gisSubdivideIter {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C₀ : Finset (BoxIntegral.Box (Fin n))) : ℕ → Finset (BoxIntegral.Box (Fin n))
  | 0 => C₀
  | k + 1 =>
    nonLeavingCells f U (subdivideCovering (gisSubdivideIter hn f U C₀ k) ⟨k % n, Nat.mod_lt k hn⟩)

@[simp]
theorem gisSubdivideIter_zero {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (C₀ : Finset (BoxIntegral.Box (Fin n))) :
    gisSubdivideIter hn f U C₀ 0 = C₀ :=
  rfl

@[simp]
theorem gisSubdivideIter_succ {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (C₀ : Finset (BoxIntegral.Box (Fin n))) (k : ℕ) :
    gisSubdivideIter hn f U C₀ (k + 1) =
      nonLeavingCells f U
        (subdivideCovering (gisSubdivideIter hn f U C₀ k) ⟨k % n, Nat.mod_lt k hn⟩) :=
  rfl

/-- Nestedness of the GIS covering sequence: `R_{k+1} ⊆ R_k` for all `k ∈ ℕ`. -/
theorem coveringUnion_gisSubdivideIter_antitone {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (C₀ : Finset (BoxIntegral.Box (Fin n))) :
    Antitone (fun k ↦ coveringUnion (gisSubdivideIter hn f U C₀ k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [gisSubdivideIter_succ]
  calc
    coveringUnion (nonLeavingCells f U
        (subdivideCovering (gisSubdivideIter hn f U C₀ k) ⟨k % n, Nat.mod_lt k hn⟩))
      ⊆ coveringUnion (subdivideCovering (gisSubdivideIter hn f U C₀ k) ⟨k % n, Nat.mod_lt k hn⟩) :=
        coveringUnion_mono (nonLeavingCells_subset _ _ _)
    _ = coveringUnion (gisSubdivideIter hn f U C₀ k) :=
        coveringUnion_subdivideCovering _ _

/-- Every cell of `gisSubdivideIter hn f U C₀ k` belongs to `cyclicSubdivide hn C₀ k`. -/
theorem gisSubdivideIter_subset_cyclicSubdivide {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (C₀ : Finset (BoxIntegral.Box (Fin n))) (k : ℕ) :
    gisSubdivideIter hn f U C₀ k ⊆ cyclicSubdivide hn C₀ k := by
  classical
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [gisSubdivideIter_succ, cyclicSubdivide_succ]
    refine (nonLeavingCells_subset _ _ _).trans ?_
    intro B' hB'
    rcases mem_subdivideCovering_iff.mp hB' with ⟨B, hB, hbr⟩
    exact mem_subdivideCovering_iff.mpr ⟨B, ih hB, hbr⟩

/-- Covering diameter `d_k = coveringDiam (gisSubdivideIter hn f U C₀ k)` converges to `0` as
`k → ∞`. -/
theorem tendsto_coveringDiam_gisSubdivideIter {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (C₀ : Finset (BoxIntegral.Box (Fin n))) :
    Tendsto (fun k ↦ coveringDiam (gisSubdivideIter hn f U C₀ k)) atTop (𝓝 0) := by
  have hle : ∀ k : ℕ,
      coveringDiam (gisSubdivideIter hn f U C₀ k) ≤ coveringDiam (cyclicSubdivide hn C₀ k) := by
    intro k
    by_cases hk : (gisSubdivideIter hn f U C₀ k).Nonempty
    · obtain ⟨B, hB, hmax⟩ := exists_mem_coveringDiam_eq hk
      rw [← hmax]
      exact diam_le_coveringDiam (gisSubdivideIter_subset_cyclicSubdivide hn f U C₀ k hB)
    · simp only [coveringDiam_def, hk, ↓reduceDIte]
      exact coveringDiam_nonneg _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_coveringDiam_cyclicSubdivide hn C₀)
    (fun k ↦ coveringDiam_nonneg _) hle

/-- Outer-approximation invariant along `gisSubdivideIter`: if `R_X ⊆ coveringUnion C₀`, then
`R_X ⊆ coveringUnion (gisSubdivideIter hn f U C₀ k)` for all `k ∈ ℕ`. -/
theorem largestControlInvariantSet_subset_gisSubdivideIter {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {C₀ : Finset (BoxIntegral.Box (Fin n))}
    (hRC₀ : largestControlInvariantSet f X U ⊆ coveringUnion C₀) (k : ℕ) :
    largestControlInvariantSet f X U ⊆ coveringUnion (gisSubdivideIter hn f U C₀ k) := by
  induction k with
  | zero => exact hRC₀
  | succ k ih =>
    rw [gisSubdivideIter_succ]
    refine largestControlInvariantSet_subset_coveringUnion_nonLeavingCells f X U ?_
    rw [coveringUnion_subdivideCovering]
    exact ih

/-- Exact set-theoretic convergence of the GIS algorithm: when `U` is compact, `f` is continuous on
`X × U`, and `C₀` is an exact finite covering of `X` (`coveringUnion C₀ = X`, which automatically
makes `X` compact and closed), the nested intersection `⋂ k : ℕ, R_k` equals
`largestControlInvariantSet f X U`. -/
theorem iInter_coveringUnion_gisSubdivideIter_eq {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU : IsCompact U)
    (hf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ f p.1 p.2)
      (X ×ˢ U))
    {C₀ : Finset (BoxIntegral.Box (Fin n))} (hC₀ : coveringUnion C₀ = X) :
    (⋂ k : ℕ, coveringUnion (gisSubdivideIter hn f U C₀ k)) =
      largestControlInvariantSet f X U := by
  let R : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ coveringUnion (gisSubdivideIter hn f U C₀ k)
  let K : Set (EuclideanSpace ℝ (Fin n)) := ⋂ k : ℕ, R k
  have hR_anti : Antitone R := coveringUnion_gisSubdivideIter_antitone hn f U C₀
  have hsub_X : K ⊆ X := by
    intro x hx
    have hx0 : x ∈ R 0 := Set.mem_iInter.mp hx 0
    simpa [R, hC₀] using hx0
  have hK_inv : Dynamics.IsControlInvariantSet f X U K := by
    refine ⟨hsub_X, fun x hx ↦ ?_⟩
    have hstep_k : ∀ k : ℕ, ∃ (xk : EuclideanSpace ℝ (Fin n)) (uk : EuclideanSpace ℝ (Fin m)),
        xk ∈ X ∧ uk ∈ U ∧ dist xk x ≤ coveringDiam (gisSubdivideIter hn f U C₀ (k + 1)) ∧
        f xk uk ∈ R (k + 1) := by
      intro k
      have hxk1 : x ∈ R (k + 1) := Set.mem_iInter.mp hx (k + 1)
      rw [mem_coveringUnion_iff] at hxk1
      obtain ⟨B, hBSk1, hxB⟩ := hxk1
      have hB_nl : B ∈ nonLeavingCells f U
          (subdivideCovering (gisSubdivideIter hn f U C₀ k) ⟨k % n, Nat.mod_lt k hn⟩) := hBSk1
      obtain ⟨hBhat, z, hz0, hzpath⟩ := mem_nonLeavingCells_iff.mp hB_nl
      have hadj0 := hzpath 0
      rw [hz0] at hadj0
      obtain ⟨xk, hxkB, uk, hukU, hfxB'⟩ := symbolicImage_adj_iff.mp hadj0
      have hB'_nl : (z 1).1 ∈ nonLeavingCells f U
          (subdivideCovering (gisSubdivideIter hn f U C₀ k) ⟨k % n, Nat.mod_lt k hn⟩) :=
        mem_nonLeavingCells_iff.mpr ⟨(z 1).2, fun t ↦ z (1 + t), rfl, hzpath.shift 1⟩
      have hxk_R : xk ∈ R (k + 1) :=
        mem_coveringUnion_iff.mpr ⟨B, hBSk1, hxkB⟩
      have hxk_X : xk ∈ X := hC₀ ▸ hR_anti (Nat.zero_le (k + 1)) hxk_R
      have hdist : dist xk x ≤ coveringDiam (gisSubdivideIter hn f U C₀ (k + 1)) :=
        (Metric.dist_le_diam_of_mem (isBounded_closedBoxSet B) hxkB hxB).trans
          (diam_le_coveringDiam hBSk1)
      have hfx_R : f xk uk ∈ R (k + 1) :=
        mem_coveringUnion_iff.mpr ⟨(z 1).1, hB'_nl, hfxB'⟩
      exact ⟨xk, uk, hxk_X, hukU, hdist, hfx_R⟩
    let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ Classical.choose (hstep_k k)
    let uSeq : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦
      Classical.choose (Classical.choose_spec (hstep_k k))
    have hxSeq_X : ∀ k, xSeq k ∈ X := fun k ↦
      (Classical.choose_spec (Classical.choose_spec (hstep_k k))).1
    have huSeq_U : ∀ k, uSeq k ∈ U := fun k ↦
      (Classical.choose_spec (Classical.choose_spec (hstep_k k))).2.1
    have hxSeq_dist : ∀ k, dist (xSeq k) x ≤ coveringDiam (gisSubdivideIter hn f U C₀ (k + 1)) :=
      fun k ↦ (Classical.choose_spec (Classical.choose_spec (hstep_k k))).2.2.1
    have hfxSeq_R : ∀ k, f (xSeq k) (uSeq k) ∈ R (k + 1) := fun k ↦
      (Classical.choose_spec (Classical.choose_spec (hstep_k k))).2.2.2
    obtain ⟨u, huU, φ, hφ_mono, hu_lim⟩ := hU.tendsto_subseq huSeq_U
    have hx_lim : Tendsto (fun j ↦ xSeq (φ j)) atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hdiam_sub : Tendsto (fun j ↦ coveringDiam (gisSubdivideIter hn f U C₀ (φ j + 1)))
          atTop (𝓝 0) :=
        (tendsto_coveringDiam_gisSubdivideIter hn f U C₀).comp
          (tendsto_add_atTop_nat 1 |>.comp hφ_mono.tendsto_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiam_sub
        (fun _ ↦ dist_nonneg) (fun j ↦ hxSeq_dist (φ j))
    have hpair_mem : ∀ j, (xSeq (φ j), uSeq (φ j)) ∈ X ×ˢ U :=
      fun j ↦ ⟨hxSeq_X (φ j), huSeq_U (φ j)⟩
    have hfx_lim : Tendsto (fun j ↦ f (xSeq (φ j)) (uSeq (φ j))) atTop (𝓝 (f x u)) :=
      (hf (x, u) ⟨hsub_X hx, huU⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hx_lim.prodMk_nhds hu_lim) (Filter.Eventually.of_forall hpair_mem))
    refine ⟨u, huU, Set.mem_iInter.mpr fun m ↦ ?_⟩
    have hev : ∀ᶠ j in atTop, f (xSeq (φ j)) (uSeq (φ j)) ∈ R m := by
      refine Filter.eventually_atTop.mpr ⟨m, fun j hj ↦ ?_⟩
      have hle_j : j ≤ φ j := hφ_mono.id_le j
      have hle_m : m ≤ φ j + 1 := by omega
      exact hR_anti hle_m (hfxSeq_R (φ j))
    exact (isClosed_coveringUnion _).mem_of_tendsto hfx_lim hev
  refine Set.Subset.antisymm ?_ (Set.subset_iInter fun k ↦
    largestControlInvariantSet_subset_gisSubdivideIter hn f X U
      (hC₀ ▸ largestControlInvariantSet_subset f X U) k)
  exact subset_largestControlInvariantSet_of_isControlInvariantSet f X U hK_inv

/-- Neighborhood convergence of the GIS algorithm: under the hypotheses of
`iInter_coveringUnion_gisSubdivideIter_eq`, every open set `W` containing
`largestControlInvariantSet f X U` contains `coveringUnion (gisSubdivideIter hn f U C₀ k)` for
all sufficiently large `k`. -/
theorem exists_coveringUnion_gisSubdivideIter_subset_of_isOpen {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU : IsCompact U)
    (hf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ f p.1 p.2)
      (X ×ˢ U))
    {C₀ : Finset (BoxIntegral.Box (Fin n))} (hC₀ : coveringUnion C₀ = X)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    (hRW : largestControlInvariantSet f X U ⊆ W) :
    ∃ K : ℕ, ∀ k ≥ K, coveringUnion (gisSubdivideIter hn f U C₀ k) ⊆ W := by
  let R : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ coveringUnion (gisSubdivideIter hn f U C₀ k)
  have hinter_empty : (⋂ k : ℕ, R k \ W) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxR : x ∈ largestControlInvariantSet f X U := by
      rw [← iInter_coveringUnion_gisSubdivideIter_eq hn f X U hU hf hC₀]
      exact Set.mem_iInter.mpr fun i ↦ (hx i).1
    exact (hx 0).2 (hRW hxR)
  have hcomp0 : IsCompact (R 0 \ W) := (isCompact_coveringUnion _).diff hW
  have hclosed : ∀ k : ℕ, IsClosed (R k \ W) := fun k ↦ (isClosed_coveringUnion _).sdiff hW
  have hinter_disj : Disjoint (R 0 \ W) (⋂ k : ℕ, R k \ W) := by
    rw [hinter_empty]
    exact disjoint_bot_right
  obtain ⟨t, ht⟩ := hcomp0.elim_finite_subfamily_closed (fun k ↦ R k \ W) hclosed hinter_disj
  let K : ℕ := if hne : t.Nonempty then t.max' hne else 0
  refine ⟨K, fun k hk x hxR ↦ ?_⟩
  by_contra hxW
  have hx_in_t : ∀ i ∈ t, x ∈ R i \ W := fun i hi ↦ by
    have hik : i ≤ k := by
      have hiK : i ≤ K := by
        have hne : t.Nonempty := ⟨i, hi⟩
        simpa [K, hne] using Finset.le_max' t i hi
      exact hiK.trans hk
    exact ⟨coveringUnion_gisSubdivideIter_antitone hn f U C₀ hik hxR, hxW⟩
  have hx0 : x ∈ R 0 \ W :=
    ⟨coveringUnion_gisSubdivideIter_antitone hn f U C₀ (Nat.zero_le k) hxR, hxW⟩
  rw [Set.disjoint_left] at ht
  exact ht hx0 (Set.mem_iInter₂.mpr hx_in_t)

/-- Adaptive GIS iteration with fixed neighbor count `N`: at step `k + 1`, selects
`adaptiveSubdivisionTargets C_k δ hδ N`, applies `adaptiveSubdivide`, and retains
`nonLeavingCells`. -/
def adaptiveGisIter {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (C₀ : Finset (BoxIntegral.Box (Fin n))) (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ℕ → Finset (BoxIntegral.Box (Fin n))
  | 0 => C₀
  | k + 1 =>
    let Ck := adaptiveGisIter hn f U C₀ δ hδ N k
    let targets := adaptiveSubdivisionTargets Ck δ hδ N
    nonLeavingCells f U (adaptiveSubdivide Ck ⟨k % n, Nat.mod_lt k hn⟩ targets)

@[simp]
theorem adaptiveGisIter_zero {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (C₀ : Finset (BoxIntegral.Box (Fin n)))
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    adaptiveGisIter hn f U C₀ δ hδ N 0 = C₀ :=
  rfl

@[simp]
theorem adaptiveGisIter_succ {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (C₀ : Finset (BoxIntegral.Box (Fin n)))
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (k : ℕ) :
    adaptiveGisIter hn f U C₀ δ hδ N (k + 1) =
      let Ck := adaptiveGisIter hn f U C₀ δ hδ N k
      nonLeavingCells f U
        (adaptiveSubdivide Ck ⟨k % n, Nat.mod_lt k hn⟩ (adaptiveSubdivisionTargets Ck δ hδ N)) :=
  rfl

end Convergence

end Papers.arxiv_2202_06111
