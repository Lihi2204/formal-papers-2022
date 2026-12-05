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

public import Mathlib.Analysis.Convex.Between
public import Papers.arxiv_2212_00221.ConvexCones

/-!
# Polytopes, Triangles, and Worked Polyhedron Decompositions

Formalizes the polytope definitions, planar triangle convex-hull examples, Minkowski sum
characterization, and worked polyhedron decompositions $P_1 = Q_1 + C_1$ and $P_2 = Q_2 + C_2$ in
Section 6 (*Structure of polyhedra*, lines 883–985) of Melvyn B. Nathanson, *"Polytopes,
polyhedra, and the Farkas lemma"* (`arXiv:2212.00221`).

## Main declarations

- `Papers.arxiv_2212_00221.isPolytope_simplexSet`,
  `Papers.arxiv_2212_00221.isNathansonPolytope_simplexSet`,
  `Papers.arxiv_2212_00221.IsTriangle`,
  `Papers.arxiv_2212_00221.IsTriangle.isPolytope`,
  `Papers.arxiv_2212_00221.IsTriangle.isNathansonPolytope`:
  the standard simplex $\Delta_k$ and triangles in $\mathbb{R}^k$ as polytopes.
- `Papers.arxiv_2212_00221.triangleT`,
  `Papers.arxiv_2212_00221.convex_triangleT`,
  `Papers.arxiv_2212_00221.convexHull_three_vertices_eq_triangleT`,
  `Papers.arxiv_2212_00221.not_collinear_triangleT_vertices`,
  `Papers.arxiv_2212_00221.isTriangle_triangleT`,
  `Papers.arxiv_2212_00221.convexHull_five_points_eq_triangleT`,
  `Papers.arxiv_2212_00221.convexHull_segment_union_apex_eq_triangleT`:
  the planar triangle $T \subseteq \mathbb{R}^2$ and its three convex generating sets.
- `Papers.arxiv_2212_00221.structureExampleP₁`,
  `Papers.arxiv_2212_00221.structureExampleC₁`,
  `Papers.arxiv_2212_00221.structureExampleQ₁`,
  `Papers.arxiv_2212_00221.structureExampleP₁_eq_add`,
  `Papers.arxiv_2212_00221.structureExampleP₁_eq_cone_add`:
  worked decomposition $P_1 = Q_1 + C_1 = C_1 + Q_1$ in $\mathbb{R}^2$.
- `Papers.arxiv_2212_00221.structureExampleP₂`,
  `Papers.arxiv_2212_00221.structureExampleC₂`,
  `Papers.arxiv_2212_00221.structureExampleQ₂`,
  `Papers.arxiv_2212_00221.structureExampleQ₂_eq_convexHull`,
  `Papers.arxiv_2212_00221.structureExampleP₂_eq_add`,
  `Papers.arxiv_2212_00221.structureExampleP₂_eq_cone_add`:
  worked decomposition $P_2 = Q_2 + C_2 = C_2 + Q_2$ in $\mathbb{R}^2$.

## Source correspondence

- Standard simplex and triangles as polytopes: `main.tex`,
  lines 885–887.
- Planar triangle $T$ and its three convex generating sets:
  `main.tex`, lines 888–897.
- Minkowski sum of subsets in $\mathbb{R}^k$: `main.tex`,
  lines 899–904.
- Worked polyhedron decomposition $P_1 = Q_1 + C_1$ (Figure 2):
  `main.tex`, lines 908–939.
- Worked polyhedron decomposition $P_2 = Q_2 + C_2$ (Figure 3):
  `main.tex`, lines 943–984.

## Formalization Notes

None. (On `main.tex` line 946, `\mbb_1` is a harmless subscript slip for `\mbb_2`, immediately
used as `\mbb_2` in the definition of $P_2$ on line 952.)
-/

public section

namespace Papers.arxiv_2212_00221

open Function Matrix Set BigOperators
open scoped Pointwise

/-! ### Standard Simplex and Triangles as Polytopes -/

/-- For every $k \in \mathbb{N}$, the standard simplex $\Delta_k \subseteq \mathbb{R}^k$ is a
polytope. -/
theorem isPolytope_simplexSet (k : ℕ) : Convex.IsPolytope (simplexSet k) := by
  classical
  rw [simplexSet_eq_convexHull_basis]
  refine Convex.isPolytope_iff.mpr ⟨Finset.univ.image fun j : Fin k ↦ Pi.single j (1 : ℝ), ?_⟩
  simp

/-- For $k \ge 1$, the standard simplex $\Delta_k \subseteq \mathbb{R}^k$ is nonempty. -/
theorem simplexSet_nonempty {k : ℕ} (hk : 0 < k) : (simplexSet k).Nonempty := by
  refine ⟨Pi.single ⟨0, hk⟩ (1 : ℝ), mem_simplexSet_iff.mpr ⟨fun i ↦ ?_, by simp⟩⟩
  by_cases hi : i = ⟨0, hk⟩
  · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]

/-- For $k \ge 1$, the standard simplex $\Delta_k \subseteq \mathbb{R}^k$ satisfies
`IsNathansonPolytope`. -/
theorem isNathansonPolytope_simplexSet {k : ℕ} (hk : 0 < k) :
    IsNathansonPolytope (simplexSet k) :=
  isNathansonPolytope_iff_isPolytope_and_nonempty.mpr
    ⟨isPolytope_simplexSet k, simplexSet_nonempty hk⟩

/-- A subset $T \subseteq \mathbb{R}^k$ is a triangle if it is the convex hull of three
non-collinear points in $\mathbb{R}^k$. -/
def IsTriangle {k : ℕ} (T : Set (Fin k → ℝ)) : Prop :=
  ∃ p₁ p₂ p₃ : Fin k → ℝ,
    ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (Fin k → ℝ)) ∧
      T = convexHull ℝ ({p₁, p₂, p₃} : Set (Fin k → ℝ))

/-- Definitional unfolding of `IsTriangle`. -/
lemma isTriangle_def {k : ℕ} (T : Set (Fin k → ℝ)) :
    IsTriangle T =
      (∃ p₁ p₂ p₃ : Fin k → ℝ,
        ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (Fin k → ℝ)) ∧
          T = convexHull ℝ ({p₁, p₂, p₃} : Set (Fin k → ℝ))) :=
  id rfl

@[simp, grind =]
lemma isTriangle_iff {k : ℕ} {T : Set (Fin k → ℝ)} :
    IsTriangle T ↔
      ∃ p₁ p₂ p₃ : Fin k → ℝ,
        ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (Fin k → ℝ)) ∧
          T = convexHull ℝ ({p₁, p₂, p₃} : Set (Fin k → ℝ)) :=
  Iff.rfl

/-- Every triangle in $\mathbb{R}^k$ is a polytope. -/
theorem IsTriangle.isPolytope {k : ℕ} {T : Set (Fin k → ℝ)} (hT : IsTriangle T) :
    Convex.IsPolytope T := by
  classical
  rcases isTriangle_iff.mp hT with ⟨p₁, p₂, p₃, _, rfl⟩
  refine Convex.isPolytope_iff.mpr ⟨{p₁, p₂, p₃}, ?_⟩
  simp

/-- Every triangle in $\mathbb{R}^k$ is nonempty. -/
theorem IsTriangle.nonempty {k : ℕ} {T : Set (Fin k → ℝ)} (hT : IsTriangle T) :
    T.Nonempty := by
  rcases isTriangle_iff.mp hT with ⟨p₁, p₂, p₃, _, rfl⟩
  exact ⟨p₁, subset_convexHull ℝ _ (by simp)⟩

/-- Every triangle in $\mathbb{R}^k$ satisfies `IsNathansonPolytope`. -/
theorem IsTriangle.isNathansonPolytope {k : ℕ} {T : Set (Fin k → ℝ)} (hT : IsTriangle T) :
    IsNathansonPolytope T :=
  isNathansonPolytope_iff_isPolytope_and_nonempty.mpr ⟨hT.isPolytope, hT.nonempty⟩

/-! ### Worked Planar Triangle $T$ and Its Three Generating Sets -/

/-- The planar triangle
$T = \{(x_1, x_2) \in \mathbb{R}^2 : 0 \le x_1 \le 2 \text{ and } 0 \le x_2 \le 2 - x_1\}$. -/
def triangleT : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 - x 0}

/-- Definitional unfolding of `triangleT`. -/
lemma triangleT_def :
    triangleT = {x | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 - x 0} :=
  id rfl

@[simp, grind =]
lemma mem_triangleT_iff {x : Fin 2 → ℝ} :
    x ∈ triangleT ↔ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 - x 0 :=
  Iff.rfl

/-- The planar region `triangleT` is convex. -/
theorem convex_triangleT : Convex ℝ triangleT := by
  intro x hx y hy a b ha hb hab
  rcases mem_triangleT_iff.mp hx with ⟨hx₀, hx₂, hx₁, hsumx⟩
  rcases mem_triangleT_iff.mp hy with ⟨hy₀, hy₂, hy₁, hsumy⟩
  rw [mem_triangleT_iff]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The convex hull of $\{(0, 0), (2, 0), (0, 2)\}$ in $\mathbb{R}^2$ equals `triangleT`. -/
theorem convexHull_three_vertices_eq_triangleT :
    convexHull ℝ ({![0, 0], ![2, 0], ![0, 2]} : Set (Fin 2 → ℝ)) = triangleT := by
  apply Subset.antisymm
  · refine convexHull_min ?_ convex_triangleT
    rintro x (rfl | rfl | rfl) <;> simp [mem_triangleT_iff]
  · intro x hx
    rcases mem_triangleT_iff.mp hx with ⟨hx₀, _, hx₁, hsum⟩
    let w : Fin 3 → ℝ := ![1 - (x 0 + x 1) / 2, x 0 / 2, x 1 / 2]
    let p : Fin 3 → (Fin 2 → ℝ) := ![![0, 0], ![2, 0], ![0, 2]]
    have hw_nonneg : ∀ i : Fin 3, 0 ≤ w i := by
      intro i
      fin_cases i <;> simp [w] <;> linarith
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      simp [Fin.sum_univ_three, w]
      ring
    have hp_mem : ∀ i : Fin 3,
        p i ∈ convexHull ℝ ({![0, 0], ![2, 0], ![0, 2]} : Set (Fin 2 → ℝ)) := by
      intro i
      apply subset_convexHull ℝ
      fin_cases i <;> simp [p]
    have hx_eq : ∑ i : Fin 3, w i • p i = x := by
      ext j
      fin_cases j <;> simp [Fin.sum_univ_three, w, p]
    rw [← hx_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nonneg i) hw_sum (fun i _ ↦ hp_mem i)

/-- The three vertices $(0, 0)$, $(2, 0)$, and $(0, 2)$ in $\mathbb{R}^2$ are not collinear. -/
theorem not_collinear_triangleT_vertices :
    ¬ Collinear ℝ ({![0, 0], ![2, 0], ![0, 2]} : Set (Fin 2 → ℝ)) := by
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := (![0, 0] : Fin 2 → ℝ)) (by simp)).mp hcol
  obtain ⟨r₁, hr₁⟩ := hv ![2, 0] (by simp)
  obtain ⟨r₂, hr₂⟩ := hv ![0, 2] (by simp)
  have hr₁0 : (2 : ℝ) = r₁ * v 0 := by
    simpa using congr_fun hr₁ 0
  have hr₁1 : (0 : ℝ) = r₁ * v 1 := by
    simpa using congr_fun hr₁ 1
  have hr₂1 : (2 : ℝ) = r₂ * v 1 := by
    simpa using congr_fun hr₂ 1
  have hr₁_ne : r₁ ≠ 0 := by
    rintro rfl
    norm_num at hr₁0
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hr₁1.symm).resolve_left hr₁_ne
  rw [hv1, mul_zero] at hr₂1
  norm_num at hr₂1

/-- The planar set `triangleT` is a triangle in $\mathbb{R}^2$. -/
theorem isTriangle_triangleT : IsTriangle triangleT :=
  isTriangle_iff.mpr
    ⟨![0, 0], ![2, 0], ![0, 2], not_collinear_triangleT_vertices,
      convexHull_three_vertices_eq_triangleT.symm⟩

/-- The five-point set $\{(0, 0), (2, 0), (1, 1), (1, 1/2), (0, 2)\}$ convexly generates
`triangleT`. -/
theorem convexHull_five_points_eq_triangleT :
    convexHull ℝ ({![0, 0], ![2, 0], ![1, 1], ![1, 1 / 2], ![0, 2]} : Set (Fin 2 → ℝ)) =
      triangleT := by
  apply Subset.antisymm
  · refine convexHull_min ?_ convex_triangleT
    rintro x (rfl | rfl | rfl | rfl | rfl) <;> simp [mem_triangleT_iff] <;> norm_num
  · rw [← convexHull_three_vertices_eq_triangleT]
    refine convexHull_mono ?_
    rintro x (rfl | rfl | rfl) <;> simp

/-- The union $\{(t, 0) : 0 \le t \le 2\} \cup \{(0, 2)\}$ of the base segment and apex convexly
generates `triangleT`. -/
theorem convexHull_segment_union_apex_eq_triangleT :
    convexHull ℝ ({x : Fin 2 → ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧ x = ![t, 0]} ∪ {![0, 2]}) =
      triangleT := by
  apply Subset.antisymm
  · refine convexHull_min ?_ convex_triangleT
    rintro x (⟨t, ht₀, ht₂, rfl⟩ | rfl)
    · rw [mem_triangleT_iff]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨ht₀, ht₂, le_rfl, by linarith⟩
    · simp [mem_triangleT_iff]
  · rw [← convexHull_three_vertices_eq_triangleT]
    refine convexHull_mono ?_
    rintro x (rfl | rfl | rfl)
    · exact Or.inl ⟨0, le_rfl, by norm_num, rfl⟩
    · exact Or.inl ⟨2, by norm_num, le_rfl, rfl⟩
    · exact Or.inr rfl

/-- The base set $\{(t, 0) : 0 \le t \le 2\}$ coincides with `segment ℝ ![0, 0] ![2, 0]`. -/
theorem baseSegment_eq_segment :
    {x : Fin 2 → ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧ x = ![t, 0]} = segment ℝ ![0, 0] ![2, 0] := by
  ext x
  rw [mem_ofPred_eq, segment_eq_image]
  constructor
  · rintro ⟨t, ht₀, ht₂, rfl⟩
    refine ⟨t / 2, ⟨by linarith, by linarith⟩, ?_⟩
    ext i
    fin_cases i <;> simp
  · rintro ⟨s, ⟨hs₀, hs₁⟩, rfl⟩
    refine ⟨2 * s, by linarith, by linarith, ?_⟩
    ext i
    (fin_cases i <;> simp); ring

/-! ### Minkowski Sum Characterization -/

/-- Elementwise characterization of the Minkowski sum $C + Q = \{\mathbf{u} + \mathbf{v} :
\mathbf{u} \in C \text{ and } \mathbf{v} \in Q\}$ of subsets of $\mathbb{R}^k$. -/
theorem minkowskiSum_eq {k : ℕ} (C Q : Set (Fin k → ℝ)) :
    C + Q = {x : Fin k → ℝ | ∃ u ∈ C, ∃ v ∈ Q, u + v = x} := by
  ext x
  simp [Set.mem_add]

/-! ### Worked Polyhedron Decomposition $P_1 = Q_1 + C_1$ -/

/-- Constraint matrix $A_1 = \begin{pmatrix} -1 & 0 \\ 0 & -1 \\ -1 & -1 \end{pmatrix}$ for the
first planar polyhedron decomposition example. -/
def structureExampleA₁ : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![-1, 0], ![0, -1], ![-1, -1]]

/-- Definitional unfolding of `structureExampleA₁`. -/
lemma structureExampleA₁_def :
    structureExampleA₁ = Matrix.of ![![-1, 0], ![0, -1], ![-1, -1]] :=
  id rfl

/-- Right-hand side vector $\mathbf{b}_1 = (0, 0, -1)^t$ for the first planar polyhedron
decomposition example. -/
def structureExampleB₁ : Fin 3 → ℝ :=
  ![0, 0, -1]

/-- Definitional unfolding of `structureExampleB₁`. -/
lemma structureExampleB₁_def :
    structureExampleB₁ = ![0, 0, -1] :=
  id rfl

/-- The polyhedron $P_1 = \{\mathbf{x} \in \mathbb{R}^2 : A_1 \mathbf{x} \le \mathbf{b}_1\}$. -/
def structureExampleP₁ : Set (Fin 2 → ℝ) :=
  structureExampleA₁.halfspacePolyhedron structureExampleB₁

/-- Definitional unfolding of `structureExampleP₁`. -/
lemma structureExampleP₁_def :
    structureExampleP₁ = structureExampleA₁.halfspacePolyhedron structureExampleB₁ :=
  id rfl

@[simp, grind =]
lemma mem_structureExampleP₁_iff {x : Fin 2 → ℝ} :
    x ∈ structureExampleP₁ ↔ structureExampleA₁ *ᵥ x ≤ structureExampleB₁ :=
  Matrix.mem_halfspacePolyhedron_iff

/-- Explicit coordinate description
$P_1 = \{(x_1, x_2) \in \mathbb{R}^2 : x_1 \ge 0,\; x_2 \ge 0,\; x_1 + x_2 \ge 1\}$. -/
theorem structureExampleP₁_eq :
    structureExampleP₁ = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1} := by
  ext x
  rw [mem_structureExampleP₁_iff, Pi.le_def, mem_ofPred_eq]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp only [mulVec, dotProduct, Fin.sum_univ_two, structureExampleA₁, structureExampleB₁,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h₀ h₁ h₂
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx₀, hx₁, hsum⟩ i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, structureExampleA₁, structureExampleB₁] <;>
      linarith

/-- The nonnegative quadrant cone $C_1 = \{I_2 \mathbf{x} : \mathbf{x} \ge \mathbf{0}\}$ in
$\mathbb{R}^2$. -/
def structureExampleC₁ : Set (Fin 2 → ℝ) :=
  matrixCone (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional unfolding of `structureExampleC₁`. -/
lemma structureExampleC₁_def :
    structureExampleC₁ = matrixCone (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  id rfl

@[simp, grind =]
lemma mem_structureExampleC₁_iff {x : Fin 2 → ℝ} :
    x ∈ structureExampleC₁ ↔ ∃ y : Fin 2 → ℝ, 0 ≤ y ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y = x :=
  mem_matrixCone_iff

/-- Explicit coordinate description
$C_1 = \{(x_1, x_2) \in \mathbb{R}^2 : x_1 \ge 0 \text{ and } x_2 \ge 0\}$. -/
theorem structureExampleC₁_eq :
    structureExampleC₁ = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} := by
  ext x
  rw [mem_structureExampleC₁_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [one_mulVec] using ⟨hy 0, hy 1⟩
  · rintro ⟨hx₀, hx₁⟩
    refine ⟨x, fun i ↦ ?_, one_mulVec x⟩
    fin_cases i <;> assumption

/-- The standard one-dimensional simplex $Q_1 = \Delta_2 \subseteq \mathbb{R}^2$ in the first
polyhedron decomposition example. -/
def structureExampleQ₁ : Set (Fin 2 → ℝ) :=
  simplexSet 2

/-- Definitional unfolding of `structureExampleQ₁`. -/
lemma structureExampleQ₁_def :
    structureExampleQ₁ = simplexSet 2 :=
  id rfl

@[simp, grind =]
lemma mem_structureExampleQ₁_iff {x : Fin 2 → ℝ} :
    x ∈ structureExampleQ₁ ↔ x ∈ simplexSet 2 :=
  Iff.rfl

/-- `structureExampleQ₁` is a polytope in $\mathbb{R}^2$. -/
theorem isPolytope_structureExampleQ₁ : Convex.IsPolytope structureExampleQ₁ :=
  isPolytope_simplexSet 2

/-- `structureExampleQ₁` satisfies `IsNathansonPolytope`. -/
theorem isNathansonPolytope_structureExampleQ₁ : IsNathansonPolytope structureExampleQ₁ :=
  isNathansonPolytope_simplexSet (by decide)

/-- Decomposition $P_1 = Q_1 + C_1$ of the polyhedron $P_1$ as the Minkowski sum of the polytope
$Q_1 = \Delta_2$ and the finitely generated convex cone $C_1$. -/
theorem structureExampleP₁_eq_add :
    structureExampleP₁ = structureExampleQ₁ + structureExampleC₁ := by
  apply Subset.antisymm
  · intro x hx
    rw [structureExampleP₁_eq, mem_ofPred_eq] at hx
    rcases hx with ⟨hx₀, hx₁, hsum⟩
    let s : ℝ := x 0 + x 1
    have hs_pos : 0 < s := by linarith
    have hs_inv_nonneg : 0 ≤ s⁻¹ := inv_nonneg.mpr hs_pos.le
    have hs_inv_le_one : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsum
    refine Set.mem_add.mpr ⟨s⁻¹ • x, ?_, (1 - s⁻¹) • x, ?_, ?_⟩
    · rw [mem_structureExampleQ₁_iff, mem_simplexSet_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> exact mul_nonneg hs_inv_nonneg (by assumption)
      · simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        rw [← mul_add, inv_mul_cancel₀ hs_pos.ne']
    · rw [structureExampleC₁_eq, mem_ofPred_eq]
      have h1 : 0 ≤ 1 - s⁻¹ := sub_nonneg.mpr hs_inv_le_one
      exact ⟨mul_nonneg h1 hx₀, mul_nonneg h1 hx₁⟩
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · rintro x ⟨q, hq, c, hc, rfl⟩
    rw [mem_structureExampleQ₁_iff, mem_simplexSet_iff] at hq
    rw [structureExampleC₁_eq, mem_ofPred_eq] at hc
    rw [structureExampleP₁_eq, mem_ofPred_eq]
    have hq₀ : 0 ≤ q 0 := hq.1 0
    have hq₁ : 0 ≤ q 1 := hq.1 1
    have hqsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
    simp only [Pi.add_apply]
    exact ⟨by linarith [hc.1], by linarith [hc.2], by linarith [hc.1, hc.2]⟩

/-- Commuted Minkowski sum decomposition $P_1 = C_1 + Q_1$. -/
theorem structureExampleP₁_eq_cone_add :
    structureExampleP₁ = structureExampleC₁ + structureExampleQ₁ := by
  rw [add_comm, structureExampleP₁_eq_add]

/-! ### Worked Polyhedron Decomposition $P_2 = Q_2 + C_2$ -/

/-- Constraint matrix
$A_2 = \begin{pmatrix} -1 & 1 \\ 1 & -1 \\ -1 & -1 \\ -2 & -1 \\ -1 & -2 \end{pmatrix}$ for the
second planar polyhedron decomposition example. -/
def structureExampleA₂ : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of ![![-1, 1], ![1, -1], ![-1, -1], ![-2, -1], ![-1, -2]]

/-- Definitional unfolding of `structureExampleA₂`. -/
lemma structureExampleA₂_def :
    structureExampleA₂ = Matrix.of ![![-1, 1], ![1, -1], ![-1, -1], ![-2, -1], ![-1, -2]] :=
  id rfl

/-- Right-hand side vector $\mathbf{b}_2 = (4, 4, -3, -4, -4)^t$ for the second planar polyhedron
decomposition example. -/
def structureExampleB₂ : Fin 5 → ℝ :=
  ![4, 4, -3, -4, -4]

/-- Definitional unfolding of `structureExampleB₂`. -/
lemma structureExampleB₂_def :
    structureExampleB₂ = ![4, 4, -3, -4, -4] :=
  id rfl

/-- The polyhedron $P_2 = \{\mathbf{x} \in \mathbb{R}^2 : A_2 \mathbf{x} \le \mathbf{b}_2\}$. -/
def structureExampleP₂ : Set (Fin 2 → ℝ) :=
  structureExampleA₂.halfspacePolyhedron structureExampleB₂

/-- Definitional unfolding of `structureExampleP₂`. -/
lemma structureExampleP₂_def :
    structureExampleP₂ = structureExampleA₂.halfspacePolyhedron structureExampleB₂ :=
  id rfl

@[simp, grind =]
lemma mem_structureExampleP₂_iff {x : Fin 2 → ℝ} :
    x ∈ structureExampleP₂ ↔ structureExampleA₂ *ᵥ x ≤ structureExampleB₂ :=
  Matrix.mem_halfspacePolyhedron_iff

/-- Explicit coordinate description of $P_2$ by its five defining linear inequalities. -/
theorem structureExampleP₂_eq :
    structureExampleP₂ =
      {x : Fin 2 → ℝ |
        -4 ≤ x 0 - x 1 ∧ x 0 - x 1 ≤ 4 ∧ 3 ≤ x 0 + x 1 ∧
          4 ≤ 2 * x 0 + x 1 ∧ 4 ≤ x 0 + 2 * x 1} := by
  ext x
  rw [mem_structureExampleP₂_iff, Pi.le_def, mem_ofPred_eq]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    have h₄ := h 4
    simp only [mulVec, dotProduct, Fin.sum_univ_two, structureExampleA₂, structureExampleB₂,
      Matrix.of_apply, Fin.isValue] at h₀ h₁ h₂ h₃ h₄
    norm_num at h₀ h₁ h₂ h₃ h₄
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hd₁, hd₂, hs, h₂₁, h₁₂⟩ i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, structureExampleA₂, structureExampleB₂] <;>
      linarith

/-- The ray cone $C_2 = \left\{\begin{pmatrix} 1 \\ 1 \end{pmatrix} (t) : t \ge 0\right\}$ in
$\mathbb{R}^2$. -/
def structureExampleC₂ : Set (Fin 2 → ℝ) :=
  matrixCone (Matrix.of ![![1], ![1]] : Matrix (Fin 2) (Fin 1) ℝ)

/-- Definitional unfolding of `structureExampleC₂`. -/
lemma structureExampleC₂_def :
    structureExampleC₂ = matrixCone (Matrix.of ![![1], ![1]] : Matrix (Fin 2) (Fin 1) ℝ) :=
  id rfl

@[simp, grind =]
lemma mem_structureExampleC₂_iff {x : Fin 2 → ℝ} :
    x ∈ structureExampleC₂ ↔
      ∃ y : Fin 1 → ℝ, 0 ≤ y ∧ (Matrix.of ![![1], ![1]] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ y = x :=
  mem_matrixCone_iff

/-- Explicit parametric description
$C_2 = \{(t, t) \in \mathbb{R}^2 : t \ge 0\}$. -/
theorem structureExampleC₂_eq :
    structureExampleC₂ = {x : Fin 2 → ℝ | ∃ t : ℝ, 0 ≤ t ∧ x = ![t, t]} := by
  ext x
  rw [mem_structureExampleC₂_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y 0, hy 0, ?_⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨![t], fun j ↦ ?_, ?_⟩
    · fin_cases j
      exact ht
    · ext i
      fin_cases i <;> simp [mulVec, dotProduct]

/-- The four-vertex polytope
$Q_2 = \{\lambda_1 (0, 4) + \lambda_2 (1, 2) + \lambda_3 (2, 1) + \lambda_4 (4, 0) :
\boldsymbol{\lambda} \in \Delta_4\} \subseteq \mathbb{R}^2$. -/
def structureExampleQ₂ : Set (Fin 2 → ℝ) :=
  {x | ∃ w ∈ simplexSet 4, w 0 • ![0, 4] + w 1 • ![1, 2] + w 2 • ![2, 1] + w 3 • ![4, 0] = x}

/-- Definitional unfolding of `structureExampleQ₂`. -/
lemma structureExampleQ₂_def :
    structureExampleQ₂ =
      {x | ∃ w ∈ simplexSet 4,
        w 0 • ![0, 4] + w 1 • ![1, 2] + w 2 • ![2, 1] + w 3 • ![4, 0] = x} :=
  id rfl

@[simp, grind =]
lemma mem_structureExampleQ₂_iff {x : Fin 2 → ℝ} :
    x ∈ structureExampleQ₂ ↔
      ∃ w ∈ simplexSet 4,
        w 0 • ![0, 4] + w 1 • ![1, 2] + w 2 • ![2, 1] + w 3 • ![4, 0] = x :=
  Iff.rfl

private lemma convex_structureExampleQ₂ : Convex ℝ structureExampleQ₂ := by
  rintro x ⟨w₁, hw₁, rfl⟩ y ⟨w₂, hw₂, rfl⟩ a b ha hb hab
  refine ⟨a • w₁ + b • w₂, convex_simplexSet 4 hw₁ hw₂ ha hb hab, ?_⟩
  ext j
  fin_cases j <;> simp <;> ring

/-- `structureExampleQ₂` equals the convex hull of $\{(0, 4), (1, 2), (2, 1), (4, 0)\}$. -/
theorem structureExampleQ₂_eq_convexHull :
    structureExampleQ₂ =
      convexHull ℝ ({![0, 4], ![1, 2], ![2, 1], ![4, 0]} : Set (Fin 2 → ℝ)) := by
  apply Subset.antisymm
  · rintro x ⟨w, hw, rfl⟩
    rw [mem_simplexSet_iff] at hw
    let p : Fin 4 → (Fin 2 → ℝ) := ![![0, 4], ![1, 2], ![2, 1], ![4, 0]]
    have hp : ∀ i : Fin 4,
        p i ∈ convexHull ℝ ({![0, 4], ![1, 2], ![2, 1], ![4, 0]} : Set (Fin 2 → ℝ)) := by
      intro i
      apply subset_convexHull ℝ
      fin_cases i <;> simp [p]
    have hsum : ∑ i : Fin 4, w i • p i =
        w 0 • ![0, 4] + w 1 • ![1, 2] + w 2 • ![2, 1] + w 3 • ![4, 0] := by
      simp [Fin.sum_univ_four, p, add_assoc]
    rw [← hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw.1 i) hw.2 (fun i _ ↦ hp i)
  · refine convexHull_min ?_ convex_structureExampleQ₂
    rintro x (rfl | rfl | rfl | rfl)
    · refine ⟨![1, 0, 0, 0], mem_simplexSet_iff.mpr ⟨fun i ↦ ?_, by simp [Fin.sum_univ_four]⟩, ?_⟩
      · fin_cases i <;> simp
      · ext j; fin_cases j <;> simp
    · refine ⟨![0, 1, 0, 0], mem_simplexSet_iff.mpr ⟨fun i ↦ ?_, by simp [Fin.sum_univ_four]⟩, ?_⟩
      · fin_cases i <;> simp
      · ext j; fin_cases j <;> simp
    · refine ⟨![0, 0, 1, 0], mem_simplexSet_iff.mpr ⟨fun i ↦ ?_, by simp [Fin.sum_univ_four]⟩, ?_⟩
      · fin_cases i <;> simp
      · ext j; fin_cases j <;> simp
    · refine ⟨![0, 0, 0, 1], mem_simplexSet_iff.mpr ⟨fun i ↦ ?_, by simp [Fin.sum_univ_four]⟩, ?_⟩
      · fin_cases i <;> simp
      · ext j; fin_cases j <;> simp

/-- `structureExampleQ₂` is a polytope in $\mathbb{R}^2$. -/
theorem isPolytope_structureExampleQ₂ : Convex.IsPolytope structureExampleQ₂ := by
  classical
  rw [structureExampleQ₂_eq_convexHull]
  refine Convex.isPolytope_iff.mpr ⟨{![0, 4], ![1, 2], ![2, 1], ![4, 0]}, ?_⟩
  simp

/-- `structureExampleQ₂` satisfies `IsNathansonPolytope`. -/
theorem isNathansonPolytope_structureExampleQ₂ : IsNathansonPolytope structureExampleQ₂ := by
  refine isNathansonPolytope_iff_isPolytope_and_nonempty.mpr ⟨isPolytope_structureExampleQ₂, ?_⟩
  rw [structureExampleQ₂_eq_convexHull]
  exact ⟨![0, 4], subset_convexHull ℝ _ (by simp)⟩

/-- Decomposition $P_2 = Q_2 + C_2$ of the polyhedron $P_2$ as the Minkowski sum of the polytope
$Q_2$ and the finitely generated convex cone $C_2$. -/
theorem structureExampleP₂_eq_add :
    structureExampleP₂ = structureExampleQ₂ + structureExampleC₂ := by
  apply Subset.antisymm
  · intro x hx
    rw [structureExampleP₂_eq, mem_ofPred_eq] at hx
    rcases hx with ⟨hd_low, hd_high, hsum, h₂₁, h₁₂⟩
    set d : ℝ := x 0 - x 1
    by_cases hd₁ : d ≤ -1
    · let w : Fin 4 → ℝ := ![(-1 - d) / 3, (d + 4) / 3, 0, 0]
      let t : ℝ := (2 * x 0 + x 1 - 4) / 3
      let q : Fin 2 → ℝ := w 0 • ![0, 4] + w 1 • ![1, 2] + w 2 • ![2, 1] + w 3 • ![4, 0]
      have hw : w ∈ simplexSet 4 := by
        rw [mem_simplexSet_iff]
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i <;> simp [w] <;> linarith
        · simp [Fin.sum_univ_four, w]
          ring
      have ht : 0 ≤ t := by
        dsimp [t]
        linarith
      refine Set.mem_add.mpr ⟨q, ⟨w, hw, rfl⟩, ![t, t], ?_, ?_⟩
      · rw [structureExampleC₂_eq, mem_ofPred_eq]
        exact ⟨t, ht, rfl⟩
      · ext j
        fin_cases j <;> simp [q, w, t, d] <;> ring
    · push Not at hd₁
      by_cases hd₂ : d ≤ 1
      · let w : Fin 4 → ℝ := ![0, (1 - d) / 2, (1 + d) / 2, 0]
        let t : ℝ := (x 0 + x 1 - 3) / 2
        let q : Fin 2 → ℝ := w 0 • ![0, 4] + w 1 • ![1, 2] + w 2 • ![2, 1] + w 3 • ![4, 0]
        have hw : w ∈ simplexSet 4 := by
          rw [mem_simplexSet_iff]
          refine ⟨fun i ↦ ?_, ?_⟩
          · fin_cases i <;> simp [w] <;> linarith
          · simp [Fin.sum_univ_four, w]
            ring
        have ht : 0 ≤ t := by
          dsimp [t]
          linarith
        refine Set.mem_add.mpr ⟨q, ⟨w, hw, rfl⟩, ![t, t], ?_, ?_⟩
        · rw [structureExampleC₂_eq, mem_ofPred_eq]
          exact ⟨t, ht, rfl⟩
        · ext j
          fin_cases j <;> simp [q, w, t, d] <;> ring
      · push Not at hd₂
        let w : Fin 4 → ℝ := ![0, 0, (4 - d) / 3, (d - 1) / 3]
        let t : ℝ := (x 0 + 2 * x 1 - 4) / 3
        let q : Fin 2 → ℝ := w 0 • ![0, 4] + w 1 • ![1, 2] + w 2 • ![2, 1] + w 3 • ![4, 0]
        have hw : w ∈ simplexSet 4 := by
          rw [mem_simplexSet_iff]
          refine ⟨fun i ↦ ?_, ?_⟩
          · fin_cases i <;> simp [w] <;> linarith
          · simp [Fin.sum_univ_four, w]
            ring
        have ht : 0 ≤ t := by
          dsimp [t]
          linarith
        refine Set.mem_add.mpr ⟨q, ⟨w, hw, rfl⟩, ![t, t], ?_, ?_⟩
        · rw [structureExampleC₂_eq, mem_ofPred_eq]
          exact ⟨t, ht, rfl⟩
        · ext j
          fin_cases j <;> simp [q, w, t, d] <;> ring
  · rintro x ⟨q, ⟨w, hw, rfl⟩, c, hc, rfl⟩
    rw [mem_simplexSet_iff] at hw
    rw [structureExampleC₂_eq, mem_ofPred_eq] at hc
    rcases hc with ⟨t, ht, rfl⟩
    have hw₀ : 0 ≤ w 0 := hw.1 0
    have hw₁ : 0 ≤ w 1 := hw.1 1
    have hw₂ : 0 ≤ w 2 := hw.1 2
    have hw₃ : 0 ≤ w 3 := hw.1 3
    have hwsum : w 0 + w 1 + w 2 + w 3 = 1 := by
      simpa [Fin.sum_univ_four, add_assoc] using hw.2
    rw [structureExampleP₂_eq, mem_ofPred_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Commuted Minkowski sum decomposition $P_2 = C_2 + Q_2$. -/
theorem structureExampleP₂_eq_cone_add :
    structureExampleP₂ = structureExampleC₂ + structureExampleQ₂ := by
  rw [add_comm, structureExampleP₂_eq_add]

end Papers.arxiv_2212_00221
