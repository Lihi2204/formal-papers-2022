module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Polytopes, polyhedra,
   and the Farkas lemma", arXiv:2212.00221, https://arxiv.org/abs/2212.00221. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Notation, Convex Sets, Half-Spaces, Polyhedra, and Cones

Formalizes Sections 1 and 2 of Melvyn B. Nathanson, *"Polytopes, polyhedra, and the Farkas lemma"*
(`arXiv:2212.00221`), together with the core definitions of coordinate projections, cones, conic
hulls, finitely generated cones, matrix cones, polyhedral cones, and polytopes used across
Sections 3–6, wired directly to canonical upstream carriers (`Convex`, `convexHull`,
`Convexity.StdSimplex`, `PointedCone.hull`, `TauCeti.IsConvexPolyhedron`,
`Matrix.halfspacePolyhedron`, and `Convex.IsPolytope`).

## Main declarations

- `Papers.arxiv_2212_00221.IsNonnegMatrix`, `Papers.arxiv_2212_00221.IsNonposMatrix`,
  `Papers.arxiv_2212_00221.dotProduct_nonpos_of_nonpos_of_nonneg`,
  `Papers.arxiv_2212_00221.mulVec_nonpos_of_isNonposMatrix_of_nonneg`:
  entrywise nonnegative/nonpositive real matrices and inner-product/matrix-vector sign rules
  (`main.tex` Section 1, lines 213–221).
- `Papers.arxiv_2212_00221.simplexSet`: the standard simplex $\Delta_k \subseteq \mathbb{R}^k$
  bridged to `Convexity.StdSimplex` (`main.tex` lines 233–252).
- `Papers.arxiv_2212_00221.convex_iff_forall_simplexSet_sum_mem`: characterization of convex
  sets via finite convex combinations weighted by $\Delta_k$ (`main.tex` lines 238–242).
- `Papers.arxiv_2212_00221.simplexSet_eq_convexHull_basis`: $\Delta_k$ equals the convex hull of
  the standard basis vectors (`main.tex` line 252).
- `Papers.arxiv_2212_00221.nathansonConv`: convex hull following Nathanson's empty-set
  convention $\mathrm{conv}(\emptyset) = \{0\}$ (`main.tex` line 253).
- `Papers.arxiv_2212_00221.closedHalfSpace`: closed half-spaces
  $H(\mathbf{a}, b) = \{\mathbf{x} \in \mathbb{R}^n : \mathbf{a}^t \mathbf{x} \le b\}$ and their
  convexity and boundary properties (`main.tex` lines 256–272).
- `Papers.arxiv_2212_00221.isConvexPolyhedron_iff_exists_halfspacePolyhedron`: equivalence
  between `TauCeti.IsConvexPolyhedron` on `Fin n → ℝ` and matrix systems
  $A\mathbf{x} \le \mathbf{b}$ (`main.tex` lines 274–291).
- `Papers.arxiv_2212_00221.isConvexPolyhedron_mixed_constraints`: solution sets of finite
  systems of `≤`, `≥`, and `=` linear constraints are polyhedra (`main.tex` lines 295–305).
- `Papers.arxiv_2212_00221.coordProj`: coordinate projections
  $\pi_{n,k} : \mathbb{R}^n \to \mathbb{R}^{n-k}$ (`main.tex` lines 310–314).
- `Papers.arxiv_2212_00221.IsCone`, `Papers.arxiv_2212_00221.IsConvexCone`,
  `Papers.arxiv_2212_00221.conicHull`, `Papers.arxiv_2212_00221.IsFinitelyGeneratedCone`,
  `Papers.arxiv_2212_00221.matrixCone`, `Papers.arxiv_2212_00221.conicalPolyhedron`,
  `Papers.arxiv_2212_00221.IsPolyhedralCone`, `Papers.arxiv_2212_00221.IsNathansonPolytope`.

## Source correspondence

- Section 1 (*Notation*): `main.tex`, lines 197–223.
- Section 2 (*Convex sets and polyhedra*): `main.tex`,
  lines 225–305.
- Shared projection, cone, and polytope definitions: `main.tex`,
  lines 310–314, 437–535, and 885.

## Formalization Notes

Section 2 (`main.tex` line 253) sets $\mathrm{conv}(\emptyset) = \{\mathbf{0}\}$, whereas standard
convex geometry (and Mathlib's `convexHull ℝ`) sets $\mathrm{conv}(\emptyset) = \emptyset$. Both
`convexHull ℝ` / `Convex.IsPolytope` and `nathansonConv` / `IsNathansonPolytope` are provided here
so Section 6 (`StructureOfPolyhedra.lean`) can establish the unconditional Minkowski–Weyl theorem
on `Convex.IsPolytope` as well as the empty-polyhedron counterexample and sharp nonempty
characterization for `IsNathansonPolytope`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_00221

open Function Matrix Set BigOperators

/-! ### Section 1: Vector and Matrix Order Notation -/

/-- A real matrix $A$ is entrywise nonnegative ($A \ge \mathbf{0}$) if $a_{i,j} \ge 0$ for all
indices $i$ and $j$. -/
def IsNonnegMatrix {m n : Type*} (A : Matrix m n ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j

/-- Definitional unfolding of `IsNonnegMatrix`. -/
lemma isNonnegMatrix_def {m n : Type*} (A : Matrix m n ℝ) :
    IsNonnegMatrix A = (∀ i j, 0 ≤ A i j) :=
  id rfl

@[simp, grind =]
lemma isNonnegMatrix_iff {m n : Type*} {A : Matrix m n ℝ} :
    IsNonnegMatrix A ↔ ∀ i j, 0 ≤ A i j :=
  Iff.rfl

/-- A real matrix $A$ is entrywise nonpositive ($A \le \mathbf{0}$) if $a_{i,j} \le 0$ for all
indices $i$ and $j$. -/
def IsNonposMatrix {m n : Type*} (A : Matrix m n ℝ) : Prop :=
  ∀ i j, A i j ≤ 0

/-- Definitional unfolding of `IsNonposMatrix`. -/
lemma isNonposMatrix_def {m n : Type*} (A : Matrix m n ℝ) :
    IsNonposMatrix A = (∀ i j, A i j ≤ 0) :=
  id rfl

@[simp, grind =]
lemma isNonposMatrix_iff {m n : Type*} {A : Matrix m n ℝ} :
    IsNonposMatrix A ↔ ∀ i j, A i j ≤ 0 :=
  Iff.rfl

/-- Entrywise nonpositivity of a matrix is preserved under transposition. -/
theorem IsNonposMatrix.transpose {m n : Type*} {A : Matrix m n ℝ} (hA : IsNonposMatrix A) :
    IsNonposMatrix Aᵀ :=
  fun i j ↦ hA j i

/-- If $\mathbf{u} \le \mathbf{0}$ and $\mathbf{v} \ge \mathbf{0}$ in $\mathbb{R}^n$, then
$\mathbf{u}^t \mathbf{v} \le 0$. -/
theorem dotProduct_nonpos_of_nonpos_of_nonneg {n : Type*} [Fintype n]
    {u v : n → ℝ} (hu : u ≤ 0) (hv : 0 ≤ v) :
    u ⬝ᵥ v ≤ 0 :=
  Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hu i) (hv i)

/-- If $A \le \mathbf{0}$ entrywise and $\mathbf{v} \ge \mathbf{0}$, then
$A\mathbf{v} \le \mathbf{0}$. -/
theorem mulVec_nonpos_of_isNonposMatrix_of_nonneg {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {v : n → ℝ} (hA : IsNonposMatrix A) (hv : 0 ≤ v) :
    A *ᵥ v ≤ 0 :=
  fun i ↦ Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hA i j) (hv j)

/-! ### Section 2: Convex Sets, Standard Simplex, and Convex Hulls -/

/-- The standard simplex $\Delta_k = \{\boldsymbol{\lambda} \in \mathbb{R}^k :
\boldsymbol{\lambda} \ge \mathbf{0} \text{ and } \sum_{i=1}^k \lambda_i = 1\}$. -/
def simplexSet (k : ℕ) : Set (Fin k → ℝ) :=
  {w | 0 ≤ w ∧ ∑ i : Fin k, w i = 1}

/-- Definitional unfolding of `simplexSet`. -/
lemma simplexSet_def (k : ℕ) :
    simplexSet k = {w | 0 ≤ w ∧ ∑ i : Fin k, w i = 1} :=
  id rfl

@[simp, grind =]
lemma mem_simplexSet_iff {k : ℕ} {w : Fin k → ℝ} :
    w ∈ simplexSet k ↔ 0 ≤ w ∧ ∑ i : Fin k, w i = 1 :=
  Iff.rfl

/-- `simplexSet k` coincides with the weight-vector image of Mathlib's `Convexity.StdSimplex`. -/
theorem simplexSet_eq_range_stdSimplex (k : ℕ) :
    simplexSet k =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin k) ↦ (t.weights : Fin k → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext w
  simp [Pi.le_def]

/-- For every $k$, the standard simplex $\Delta_k \subseteq \mathbb{R}^k$ is convex. -/
theorem convex_simplexSet (k : ℕ) : Convex ℝ (simplexSet k) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hu.2, hv.2, mul_one, hab]

/-- The standard simplex $\Delta_k$ is the convex hull of the standard basis vectors
$\{\mathbf{e}_1, \ldots, \mathbf{e}_k\}$ in $\mathbb{R}^k$. -/
theorem simplexSet_eq_convexHull_basis (k : ℕ) :
    simplexSet k = convexHull ℝ (Set.range fun j : Fin k ↦ Pi.single j (1 : ℝ)) := by
  apply Subset.antisymm
  · intro w hw
    rcases Nat.eq_zero_or_pos k with rfl | _
    · exfalso
      have hsum := hw.2
      simp at hsum
    · have hw_eq : ∑ j : Fin k, w j • (Pi.single j (1 : ℝ) : Fin k → ℝ) = w := by
        ext i
        simp [Pi.single_apply]
      rw [← hw_eq]
      exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hw.1 j) hw.2
        (fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩)
  · refine convexHull_min ?_ (convex_simplexSet k)
    rintro _ ⟨j, rfl⟩
    refine ⟨fun i ↦ ?_, by simp⟩
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]

section ConvexSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A subset $X$ of a real vector space $V$ is convex if and only if every convex combination
$\sum_{i=1}^k \lambda_i \mathbf{x}_i$ with $k \ge 1$, $\mathbf{x}_i \in X$, and
$\boldsymbol{\lambda} \in \Delta_k$ belongs to $X$. -/
theorem convex_iff_forall_simplexSet_sum_mem {X : Set V} :
    Convex ℝ X ↔
      ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → V) (w : Fin k → ℝ),
        (∀ i, x i ∈ X) → w ∈ simplexSet k → ∑ i : Fin k, w i • x i ∈ X := by
  constructor
  · intro hX k _ x w hx hw
    exact hX.sum_mem (fun i _ ↦ hw.1 i) hw.2 (fun i _ ↦ hx i)
  · intro h x₁ hx₁ x₂ hx₂ l₁ l₂ hl₁ hl₂ hl
    have hw : ![l₁, l₂] ∈ simplexSet 2 := by
      refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_two, hl]⟩
      fin_cases i <;> assumption
    have hx : ∀ i : Fin 2, ![x₁, x₂] i ∈ X := by
      intro i; fin_cases i <;> assumption
    simpa [Fin.sum_univ_two] using h 2 (by omega) ![x₁, x₂] ![l₁, l₂] hx hw

/-- For any subset $W \subseteq V$, `convexHull ℝ W` is the set of all convex combinations
of $k$-tuples of elements of $W$ weighted by $\Delta_k$ for $k \ge 1$. -/
theorem mem_convexHull_iff_exists_simplexSet {W : Set V} {v : V} :
    v ∈ convexHull ℝ W ↔
      ∃ (k : ℕ) (_ : 0 < k) (x : Fin k → V) (w : Fin k → ℝ),
        (∀ i, x i ∈ W) ∧ w ∈ simplexSet k ∧ ∑ i : Fin k, w i • x i = v := by
  constructor
  · intro hv
    have hset :
        W ⊆ {u : V | ∃ (k : ℕ) (_ : 0 < k) (x : Fin k → V) (w : Fin k → ℝ),
          (∀ i, x i ∈ W) ∧ w ∈ simplexSet k ∧ ∑ i : Fin k, w i • x i = u} := by
      intro u hu
      exact ⟨1, Nat.one_pos, fun _ ↦ u, fun _ ↦ 1, fun _ ↦ hu,
        ⟨fun _ ↦ zero_le_one, by simp⟩, by simp⟩
    have hconv :
        Convex ℝ {u : V | ∃ (k : ℕ) (_ : 0 < k) (x : Fin k → V) (w : Fin k → ℝ),
          (∀ i, x i ∈ W) ∧ w ∈ simplexSet k ∧ ∑ i : Fin k, w i • x i = u} := by
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      rcases hu₁ with ⟨k₁, hk₁, x₁, w₁, hx₁, hw₁, rfl⟩
      rcases hu₂ with ⟨k₂, hk₂, x₂, w₂, hx₂, hw₂, rfl⟩
      refine ⟨k₁ + k₂, by omega, Fin.append x₁ x₂,
        Fin.append (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j), ?_, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
        · simpa [Fin.append_left] using hx₁ i₁
        · simpa [Fin.append_right] using hx₂ i₂
      · refine ⟨fun i ↦ ?_, ?_⟩
        · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
          · simpa [Fin.append_left] using mul_nonneg ha (hw₁.1 i₁)
          · simpa [Fin.append_right] using mul_nonneg hb (hw₂.1 i₂)
        · rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, ← Finset.mul_sum, hw₁.2, hw₂.2,
            mul_one, hab]
      · rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, mul_smul, ← Finset.smul_sum]
    exact convexHull_min hset hconv hv
  · rintro ⟨k, _, x, w, hx, hw, rfl⟩
    exact (convex_convexHull ℝ W).sum_mem (fun i _ ↦ hw.1 i) hw.2
      (fun i _ ↦ subset_convexHull ℝ W (hx i))

/-- Convex hull with Nathanson's empty-set convention $\mathrm{conv}(\emptyset) = \{0\}$:
equals `convexHull ℝ W` when $W$ is nonempty and $\{0\}$ when $W = \emptyset$. -/
noncomputable def nathansonConv (W : Set V) : Set V :=
  by classical exact if W.Nonempty then convexHull ℝ W else {0}

/-- Definitional unfolding of `nathansonConv`. -/
lemma nathansonConv_def (W : Set V) :
    nathansonConv W = (by classical exact if W.Nonempty then convexHull ℝ W else {0}) :=
  id rfl

@[simp]
lemma nathansonConv_empty : nathansonConv (∅ : Set V) = {0} := by
  classical simp [nathansonConv_def]

lemma nathansonConv_of_nonempty {W : Set V} (hW : W.Nonempty) :
    nathansonConv W = convexHull ℝ W := by
  classical simp [nathansonConv_def, hW]

/-- Under Nathanson's convention $\mathrm{conv}(\emptyset) = \{0\}$, `nathansonConv W` is always
nonempty. -/
theorem nathansonConv_nonempty (W : Set V) : (nathansonConv W).Nonempty := by
  classical
  by_cases hW : W.Nonempty
  · rw [nathansonConv_of_nonempty hW]
    exact hW.convexHull
  · have hemp : W = ∅ := Set.not_nonempty_iff_eq_empty.mp hW
    rw [hemp, nathansonConv_empty]
    exact Set.singleton_nonempty 0

/-- `nathansonConv W` is always a convex subset of $V$. -/
theorem convex_nathansonConv (W : Set V) : Convex ℝ (nathansonConv W) := by
  classical
  by_cases hW : W.Nonempty
  · rw [nathansonConv_of_nonempty hW]
    exact convex_convexHull ℝ W
  · have hemp : W = ∅ := Set.not_nonempty_iff_eq_empty.mp hW
    rw [hemp, nathansonConv_empty]
    exact convex_singleton 0

end ConvexSpace

/-! ### Section 2: Closed Half-Spaces and Polyhedra in $\mathbb{R}^n$ -/

/-- The closed half-space $H(\mathbf{a}, b) = \{\mathbf{x} \in \mathbb{R}^n :
\mathbf{a}^t \mathbf{x} \le b\}$ defined by $\mathbf{a} \in \mathbb{R}^n$ and $b \in \mathbb{R}$. -/
def closedHalfSpace {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) :=
  {x | a ⬝ᵥ x ≤ b}

/-- Definitional unfolding of `closedHalfSpace`. -/
lemma closedHalfSpace_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    closedHalfSpace a b = {x | a ⬝ᵥ x ≤ b} :=
  id rfl

@[simp, grind =]
lemma mem_closedHalfSpace_iff {n : ℕ} {a x : Fin n → ℝ} {b : ℝ} :
    x ∈ closedHalfSpace a b ↔ a ⬝ᵥ x ≤ b :=
  Iff.rfl

/-- Every closed half-space $H(\mathbf{a}, b)$ in $\mathbb{R}^n$ is convex. -/
theorem convex_closedHalfSpace {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    Convex ℝ (closedHalfSpace a b) := by
  intro x hx y hy l₁ l₂ hl₁ hl₂ hl
  simp only [mem_closedHalfSpace_iff, dotProduct_add, dotProduct_smul, smul_eq_mul] at hx hy ⊢
  have h1 : l₁ * (a ⬝ᵥ x) ≤ l₁ * b := mul_le_mul_of_nonneg_left hx hl₁
  have h2 : l₂ * (a ⬝ᵥ y) ≤ l₂ * b := mul_le_mul_of_nonneg_left hy hl₂
  calc l₁ * (a ⬝ᵥ x) + l₂ * (a ⬝ᵥ y) ≤ l₁ * b + l₂ * b := add_le_add h1 h2
    _ = (l₁ + l₂) * b := (add_mul l₁ l₂ b).symm
    _ = b := by rw [hl, one_mul]

/-- If $\mathbf{a} \ne \mathbf{0}$, then $H(\mathbf{a}, b) \ne \{\mathbf{0}\}$. -/
theorem closedHalfSpace_ne_singleton_zero {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) (b : ℝ) :
    closedHalfSpace a b ≠ {0} := by
  intro h
  have h0 : (0 : Fin n → ℝ) ∈ closedHalfSpace a b := h ▸ Set.mem_singleton 0
  simp only [mem_closedHalfSpace_iff, dotProduct_zero] at h0
  have hpos : 0 < a ⬝ᵥ a := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (a i))
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  have hna : -a ∈ closedHalfSpace a b := by
    simp only [mem_closedHalfSpace_iff, dotProduct_neg]
    linarith
  have hna0 : -a = 0 := Set.mem_singleton_iff.mp (h ▸ hna)
  exact ha (neg_eq_zero.mp hna0)

/-- If $\mathbf{a} \ne \mathbf{0}$, then $H(\mathbf{a}, b) \ne \mathbb{R}^n$. -/
theorem closedHalfSpace_ne_univ {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) (b : ℝ) :
    closedHalfSpace a b ≠ Set.univ := by
  intro h
  have hpos : 0 < a ⬝ᵥ a := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (a i))
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  let c : ℝ := (b + 1) / (a ⬝ᵥ a)
  have hc_mem : c • a ∈ closedHalfSpace a b := h ▸ Set.mem_univ _
  simp only [mem_closedHalfSpace_iff, dotProduct_smul, smul_eq_mul] at hc_mem
  have hca : c * (a ⬝ᵥ a) = b + 1 := div_mul_cancel₀ (b + 1) (ne_of_gt hpos)
  linarith

/-- For the zero normal vector, $H(\mathbf{0}, b) = \emptyset$ whenever $b < 0$. -/
theorem closedHalfSpace_zero_of_neg {n : ℕ} {b : ℝ} (hb : b < 0) :
    closedHalfSpace (0 : Fin n → ℝ) b = ∅ := by
  ext x
  simp [hb.not_ge]

/-- For the zero normal vector, $H(\mathbf{0}, b) = \mathbb{R}^n$ whenever $b \ge 0$. -/
theorem closedHalfSpace_zero_of_nonneg {n : ℕ} {b : ℝ} (hb : 0 ≤ b) :
    closedHalfSpace (0 : Fin n → ℝ) b = Set.univ := by
  ext x
  simp [hb]

/-- Every matrix polyhedron $\{\mathbf{x} \in \mathbb{R}^n : A\mathbf{x} \le \mathbf{b}\}$ equals
the finite intersection $\bigcap_{i=1}^m H(\mathbf{a}_i, b_i)$ of the closed half-spaces defined
by the rows of $A$. -/
theorem halfspacePolyhedron_eq_iInter_closedHalfSpace {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    A.halfspacePolyhedron b = ⋂ i : Fin m, closedHalfSpace (A i) (b i) := by
  ext x
  simp [Pi.le_def, mulVec]

/-- Every matrix half-space polyhedron $A\mathbf{x} \le \mathbf{b}$ in $\mathbb{R}^n$ satisfies
`TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_halfspacePolyhedron {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron (A.halfspacePolyhedron b) := by
  let ℓ : Fin m → ((Fin n → ℝ) →L[ℝ] ℝ) := fun i ↦
    (LinearMap.proj i ∘ₗ A.mulVecLin).toContinuousLinearMap
  let g : Fin m → ((Fin n → ℝ) →ᴬ[ℝ] ℝ) := fun i ↦
    (ℓ i).toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin n → ℝ) (b i)
  refine TauCeti.isConvexPolyhedron_iff.mpr ⟨m, g, ?_⟩
  ext x
  simp [g, ℓ, Pi.le_def]

/-- A subset $P \subseteq \mathbb{R}^n$ satisfies `TauCeti.IsConvexPolyhedron P` if and only if
$P = \{\mathbf{x} \in \mathbb{R}^n : A\mathbf{x} \le \mathbf{b}\}$ for some $m \in \mathbb{N}$,
$A \in \mathbb{R}^{m \times n}$, and $\mathbf{b} \in \mathbb{R}^m$. -/
theorem isConvexPolyhedron_iff_exists_halfspacePolyhedron {n : ℕ} {P : Set (Fin n → ℝ)} :
    TauCeti.IsConvexPolyhedron P ↔
      ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
        P = A.halfspacePolyhedron b := by
  constructor
  · intro hP
    obtain ⟨m, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ (g i).contLinear (Pi.single j 1)
    let b : Fin m → ℝ := fun i ↦ -(g i 0)
    refine ⟨m, A, b, ?_⟩
    ext x
    simp only [mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    have hgx : g i x = (A *ᵥ x) i - b i := by
      have hdecomp : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
        ext k
        simp [Pi.single_apply]
      have haff : (g i).contLinear x = g i x - g i 0 := by
        simpa using (g i).contLinear_apply_vsub x 0
      have hlin : (g i).contLinear x = (A *ᵥ x) i := by
        conv_lhs => rw [hdecomp, map_sum]
        simp [A, mulVec, dotProduct, mul_comm]
      linarith [haff, hlin]
    rw [hgx]
    exact sub_nonpos
  · rintro ⟨m, A, b, rfl⟩
    exact isConvexPolyhedron_halfspacePolyhedron A b

/-- Every polyhedron in $\mathbb{R}^n$ can equivalently be presented by $m \ge 1$ linear
inequalities $A\mathbf{x} \le \mathbf{b}$. -/
theorem isConvexPolyhedron_iff_exists_pos_halfspacePolyhedron {n : ℕ} {P : Set (Fin n → ℝ)} :
    TauCeti.IsConvexPolyhedron P ↔
      ∃ (m : ℕ) (_ : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
        P = A.halfspacePolyhedron b := by
  rw [isConvexPolyhedron_iff_exists_halfspacePolyhedron]
  constructor
  · rintro ⟨m, A, b, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨1, Nat.one_pos, 0, 0, ?_⟩
      ext x
      simp
    · exact ⟨m, hm, A, b, rfl⟩
  · rintro ⟨m, _, A, b, rfl⟩
    exact ⟨m, A, b, rfl⟩

/-- A subset $P \subseteq \mathbb{R}^n$ is a polyhedron if and only if it is the intersection of a
finite family of closed half-spaces. -/
theorem isConvexPolyhedron_iff_exists_iInter_closedHalfSpace {n : ℕ} {P : Set (Fin n → ℝ)} :
    TauCeti.IsConvexPolyhedron P ↔
      ∃ (m : ℕ) (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
        P = ⋂ i : Fin m, closedHalfSpace (a i) (b i) := by
  rw [isConvexPolyhedron_iff_exists_halfspacePolyhedron]
  constructor
  · rintro ⟨m, A, b, rfl⟩
    exact ⟨m, fun i ↦ A i, b, halfspacePolyhedron_eq_iInter_closedHalfSpace A b⟩
  · rintro ⟨m, a, b, rfl⟩
    refine ⟨m, Matrix.of a, b, ?_⟩
    exact (halfspacePolyhedron_eq_iInter_closedHalfSpace (Matrix.of a) b).symm

/-- The set of vectors in $\mathbb{R}^n$ satisfying finitely many `≤` linear inequalities,
finitely many `≥` linear inequalities, and finitely many linear equations is a polyhedron. -/
theorem isConvexPolyhedron_mixed_constraints {n m₁ m₂ m₃ : ℕ}
    (a₁ : Fin m₁ → Fin n → ℝ) (b₁ : Fin m₁ → ℝ)
    (a₂ : Fin m₂ → Fin n → ℝ) (b₂ : Fin m₂ → ℝ)
    (a₃ : Fin m₃ → Fin n → ℝ) (b₃ : Fin m₃ → ℝ) :
    TauCeti.IsConvexPolyhedron
      {x : Fin n → ℝ |
        (∀ i, a₁ i ⬝ᵥ x ≤ b₁ i) ∧
        (∀ j, b₂ j ≤ a₂ j ⬝ᵥ x) ∧
        (∀ k, a₃ k ⬝ᵥ x = b₃ k)} := by
  have h₁ : TauCeti.IsConvexPolyhedron {x : Fin n → ℝ | ∀ i, a₁ i ⬝ᵥ x ≤ b₁ i} := by
    rw [isConvexPolyhedron_iff_exists_iInter_closedHalfSpace]
    exact ⟨m₁, a₁, b₁, by ext x; simp⟩
  have h₂ : TauCeti.IsConvexPolyhedron {x : Fin n → ℝ | ∀ j, b₂ j ≤ a₂ j ⬝ᵥ x} := by
    rw [isConvexPolyhedron_iff_exists_iInter_closedHalfSpace]
    refine ⟨m₂, fun j ↦ -a₂ j, fun j ↦ -b₂ j, ?_⟩
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_closedHalfSpace_iff, neg_dotProduct]
    exact forall_congr' fun j ↦ ⟨fun h ↦ neg_le_neg h, fun h ↦ by linarith⟩
  have h₃a : TauCeti.IsConvexPolyhedron {x : Fin n → ℝ | ∀ k, a₃ k ⬝ᵥ x ≤ b₃ k} := by
    rw [isConvexPolyhedron_iff_exists_iInter_closedHalfSpace]
    exact ⟨m₃, a₃, b₃, by ext x; simp⟩
  have h₃b : TauCeti.IsConvexPolyhedron {x : Fin n → ℝ | ∀ k, -a₃ k ⬝ᵥ x ≤ -b₃ k} := by
    rw [isConvexPolyhedron_iff_exists_iInter_closedHalfSpace]
    exact ⟨m₃, fun k ↦ -a₃ k, fun k ↦ -b₃ k, by ext x; simp⟩
  have heq :
      {x : Fin n → ℝ |
        (∀ i, a₁ i ⬝ᵥ x ≤ b₁ i) ∧ (∀ j, b₂ j ≤ a₂ j ⬝ᵥ x) ∧ (∀ k, a₃ k ⬝ᵥ x = b₃ k)} =
      {x : Fin n → ℝ | ∀ i, a₁ i ⬝ᵥ x ≤ b₁ i} ∩
        ({x : Fin n → ℝ | ∀ j, b₂ j ≤ a₂ j ⬝ᵥ x} ∩
          ({x : Fin n → ℝ | ∀ k, a₃ k ⬝ᵥ x ≤ b₃ k} ∩
            {x : Fin n → ℝ | ∀ k, -a₃ k ⬝ᵥ x ≤ -b₃ k})) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, neg_dotProduct]
    constructor
    · rintro ⟨hx₁, hx₂, hx₃⟩
      exact ⟨hx₁, hx₂, fun k ↦ (hx₃ k).le, fun k ↦ neg_le_neg (hx₃ k).ge⟩
    · rintro ⟨hx₁, hx₂, hx₃a, hx₃b⟩
      exact ⟨hx₁, hx₂, fun k ↦ le_antisymm (hx₃a k) (by linarith [hx₃b k])⟩
  rw [heq]
  exact h₁.inter (h₂.inter (h₃a.inter h₃b))

/-! ### Shared Definitions for Sections 3–6: Projections, Cones, and Polytopes -/

/-- The coordinate projection $\pi_{n,k} : \mathbb{R}^n \to \mathbb{R}^{n-k}$ dropping the first
$k$ coordinates: $\pi_{n,k}(x_1, \ldots, x_n) = (x_{k+1}, \ldots, x_n)$. -/
def coordProj (n k : ℕ) (h : k ≤ n) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - k) → ℝ) where
  toFun x i := x ⟨k + i.1, by omega⟩
  map_add' x y := by ext i; rfl
  map_smul' r x := by ext i; rfl

@[simp, grind =]
lemma coordProj_apply {n k : ℕ} (h : k ≤ n) (x : Fin n → ℝ) (i : Fin (n - k)) :
    coordProj n k h x i = x ⟨k + i.1, by omega⟩ :=
  id rfl

section ConeDefs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A cone in a real vector space $V$ is a nonempty subset $C \subseteq V$ closed under
multiplication by nonnegative real scalars. Note that a cone is not required to be convex. -/
def IsCone (C : Set V) : Prop :=
  C.Nonempty ∧ ∀ w ∈ C, ∀ r : ℝ, 0 ≤ r → r • w ∈ C

/-- Definitional unfolding of `IsCone`. -/
lemma isCone_def (C : Set V) :
    IsCone C = (C.Nonempty ∧ ∀ w ∈ C, ∀ r : ℝ, 0 ≤ r → r • w ∈ C) :=
  id rfl

@[simp, grind =]
lemma isCone_iff {C : Set V} :
    IsCone C ↔ C.Nonempty ∧ ∀ w ∈ C, ∀ r : ℝ, 0 ≤ r → r • w ∈ C :=
  Iff.rfl

/-- A convex cone in a real vector space $V$ is a cone that is convex. -/
def IsConvexCone (C : Set V) : Prop :=
  IsCone C ∧ Convex ℝ C

/-- Definitional unfolding of `IsConvexCone`. -/
lemma isConvexCone_def (C : Set V) :
    IsConvexCone C = (IsCone C ∧ Convex ℝ C) :=
  id rfl

@[simp, grind =]
lemma isConvexCone_iff {C : Set V} :
    IsConvexCone C ↔ IsCone C ∧ Convex ℝ C :=
  Iff.rfl

/-- Equivalence between `IsConvexCone C` and Mathlib's bundled `PointedCone ℝ V`. -/
theorem isConvexCone_iff_exists_pointedCone {C : Set V} :
    IsConvexCone C ↔ ∃ K : PointedCone ℝ V, (K : Set V) = C := by
  constructor
  · rintro ⟨⟨⟨w₀, hw₀⟩, hsmul⟩, hconv⟩
    refine ⟨PointedCone.ofConeComb C ⟨w₀, hw₀⟩ ?_, rfl⟩
    intro x hx y hy a ha b hb
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      subst ha0 hb0
      simpa using hsmul w₀ hw₀ 0 le_rfl
    · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
      have hmem : (a / (a + b)) • x + (b / (a + b)) • y ∈ C :=
        hconv hx hy (div_nonneg ha hpos.le) (div_nonneg hb hpos.le)
          (by rw [← add_div, div_self hab])
      have hscale := hsmul _ hmem (a + b) hpos.le
      rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ a hab, mul_div_cancel₀ b hab] at hscale
  · rintro ⟨K, rfl⟩
    exact ⟨⟨⟨0, K.zero_mem⟩,
      fun w hw r hr ↦ Submodule.smul_mem K (⟨r, hr⟩ : Nonneg ℝ) hw⟩, K.convex⟩

/-- The cone $\mathrm{cone}(\mathcal{W})$ generated by a subset $\mathcal{W} \subseteq V$, defined
on top of Mathlib's canonical `PointedCone.hull ℝ W`. -/
def conicHull (W : Set V) : Set V :=
  (PointedCone.hull ℝ W : Set V)

/-- Definitional unfolding of `conicHull`. -/
lemma conicHull_def (W : Set V) :
    conicHull W = (PointedCone.hull ℝ W : Set V) :=
  id rfl

@[simp, grind =]
lemma mem_conicHull_iff_mem_hull {W : Set V} {v : V} :
    v ∈ conicHull W ↔ v ∈ PointedCone.hull ℝ W :=
  Iff.rfl

/-- The empty set of vectors conically generates the zero cone $\{0\}$. -/
@[simp]
theorem conicHull_empty : conicHull (∅ : Set V) = {0} := by
  ext x
  simp [conicHull_def]

/-- Every generator in $\mathcal{W}$ belongs to $\mathrm{cone}(\mathcal{W})$. -/
theorem subset_conicHull (W : Set V) : W ⊆ conicHull W :=
  PointedCone.subset_hull

/-- Membership in $\mathrm{cone}(\mathcal{W})$ holds if and only if the vector is a finite conic
combination $\sum_{j=1}^m \lambda_j \mathbf{w}_j$ with $\mathbf{w}_j \in \mathcal{W}$ and
$\lambda_j \ge 0$. -/
theorem mem_conicHull_iff_exists_fin_conicComb {W : Set V} {v : V} :
    v ∈ conicHull W ↔
      ∃ (m : ℕ) (w : Fin m → V) (r : Fin m → ℝ),
        (∀ j, w j ∈ W) ∧ (∀ j, 0 ≤ r j) ∧ ∑ j : Fin m, r j • w j = v := by
  rw [mem_conicHull_iff_mem_hull]
  constructor
  · intro hv
    rw [PointedCone.mem_hull_set] at hv
    rcases hv with ⟨c, hsupp, hnonneg, rfl⟩
    let e := c.support.equivFin
    refine ⟨c.support.card, fun j ↦ (e.symm j).1, fun j ↦ c (e.symm j).1,
      fun j ↦ hsupp (e.symm j).2, fun j ↦ hnonneg _, ?_⟩
    rw [Finsupp.sum]
    refine Finset.sum_bij (fun j _ ↦ (e.symm j).1) (fun j _ ↦ (e.symm j).2)
      (fun j₁ _ j₂ _ h ↦ e.symm.injective (Subtype.ext h))
      (fun x hx ↦ ⟨e ⟨x, hx⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
  · rintro ⟨m, w, r, hw, hr, rfl⟩
    exact sum_mem fun j _ ↦
      Submodule.smul_mem (PointedCone.hull ℝ W) (⟨r j, hr j⟩ : Nonneg ℝ)
        (PointedCone.subset_hull (hw j))

/-- A cone $C \subseteq V$ is finitely generated if it is the conic hull of a finite set of
vectors. -/
def IsFinitelyGeneratedCone (C : Set V) : Prop :=
  ∃ S : Finset V, C = conicHull (S : Set V)

/-- Definitional unfolding of `IsFinitelyGeneratedCone`. -/
lemma isFinitelyGeneratedCone_def (C : Set V) :
    IsFinitelyGeneratedCone C = (∃ S : Finset V, C = conicHull (S : Set V)) :=
  id rfl

@[simp, grind =]
lemma isFinitelyGeneratedCone_iff {C : Set V} :
    IsFinitelyGeneratedCone C ↔ ∃ S : Finset V, C = conicHull (S : Set V) :=
  Iff.rfl

/-- Equivalence between `IsFinitelyGeneratedCone` and Mathlib's `Submodule.FG` on
`PointedCone ℝ V`. -/
theorem isFinitelyGeneratedCone_iff_exists_fg_pointedCone {C : Set V} :
    IsFinitelyGeneratedCone C ↔ ∃ K : PointedCone ℝ V, K.FG ∧ (K : Set V) = C := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨PointedCone.hull ℝ (S : Set V), ⟨S, rfl⟩, rfl⟩
  · rintro ⟨K, ⟨S, rfl⟩, rfl⟩
    exact ⟨S, rfl⟩

/-- A polytope under the convention $\mathrm{conv}(\emptyset) = \{0\}$ (`nathansonConv`). -/
def IsNathansonPolytope (Q : Set V) : Prop :=
  ∃ S : Finset V, Q = nathansonConv (S : Set V)

/-- Definitional unfolding of `IsNathansonPolytope`. -/
lemma isNathansonPolytope_def (Q : Set V) :
    IsNathansonPolytope Q = (∃ S : Finset V, Q = nathansonConv (S : Set V)) :=
  id rfl

@[simp, grind =]
lemma isNathansonPolytope_iff {Q : Set V} :
    IsNathansonPolytope Q ↔ ∃ S : Finset V, Q = nathansonConv (S : Set V) :=
  Iff.rfl

/-- A subset $Q \subseteq V$ satisfies `IsNathansonPolytope Q` if and only if it is a nonempty
canonical polytope (`Convex.IsPolytope Q ∧ Q.Nonempty`). -/
theorem isNathansonPolytope_iff_isPolytope_and_nonempty {Q : Set V} :
    IsNathansonPolytope Q ↔ Convex.IsPolytope Q ∧ Q.Nonempty := by
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨?_, nathansonConv_nonempty (S : Set V)⟩
    by_cases hS : (S : Set V).Nonempty
    · rw [nathansonConv_of_nonempty hS]
      exact ⟨S, rfl⟩
    · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by simpa using hS)
      rw [hemp, Finset.coe_empty, nathansonConv_empty]
      exact Convex.isPolytope_singleton 0
  · rintro ⟨⟨S, rfl⟩, hne⟩
    have hS : (S : Set V).Nonempty := convexHull_nonempty_iff.mp hne
    exact ⟨S, (nathansonConv_of_nonempty hS).symm⟩

end ConeDefs

/-- The matrix cone $C(W) = \{W\mathbf{y} : \mathbf{y} \in \mathbb{R}^m \text{ and }
\mathbf{y} \ge \mathbf{0}\}$ generated by the columns of an $n \times m$ matrix $W$. -/
def matrixCone {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ y : Fin m → ℝ, 0 ≤ y ∧ W *ᵥ y = x}

/-- Definitional unfolding of `matrixCone`. -/
lemma matrixCone_def {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    matrixCone W = {x | ∃ y : Fin m → ℝ, 0 ≤ y ∧ W *ᵥ y = x} :=
  id rfl

@[simp, grind =]
lemma mem_matrixCone_iff {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ} {x : Fin n → ℝ} :
    x ∈ matrixCone W ↔ ∃ y : Fin m → ℝ, 0 ≤ y ∧ W *ᵥ y = x :=
  Iff.rfl

/-- The homogeneous polyhedron $P(A) = \{\mathbf{x} \in \mathbb{R}^n :
A\mathbf{x} \le \mathbf{0}\}$ associated to an $m \times n$ matrix $A$. -/
def conicalPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  A.halfspacePolyhedron 0

/-- Definitional unfolding of `conicalPolyhedron`. -/
lemma conicalPolyhedron_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    conicalPolyhedron A = A.halfspacePolyhedron 0 :=
  id rfl

@[simp, grind =]
lemma mem_conicalPolyhedron_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} :
    x ∈ conicalPolyhedron A ↔ A *ᵥ x ≤ 0 :=
  Iff.rfl

/-- A polyhedral cone in $\mathbb{R}^n$ is a polyhedron that is also a cone. -/
def IsPolyhedralCone {n : ℕ} (C : Set (Fin n → ℝ)) : Prop :=
  TauCeti.IsConvexPolyhedron C ∧ IsCone C

/-- Definitional unfolding of `IsPolyhedralCone`. -/
lemma isPolyhedralCone_def {n : ℕ} (C : Set (Fin n → ℝ)) :
    IsPolyhedralCone C = (TauCeti.IsConvexPolyhedron C ∧ IsCone C) :=
  id rfl

@[simp, grind =]
lemma isPolyhedralCone_iff {n : ℕ} {C : Set (Fin n → ℝ)} :
    IsPolyhedralCone C ↔ TauCeti.IsConvexPolyhedron C ∧ IsCone C :=
  Iff.rfl

end Papers.arxiv_2212_00221
