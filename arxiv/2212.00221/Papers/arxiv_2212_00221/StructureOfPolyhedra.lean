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

public import Papers.arxiv_2212_00221.Duality

/-!
# Structure of Polyhedra: The Minkowski–Weyl Decomposition

Formalizes the proof of the Minkowski–Weyl decomposition theorem in Section 6 (*Structure of
polyhedra*) of Melvyn B. Nathanson, *"Polytopes, polyhedra, and the Farkas lemma"*
(`arXiv:2212.00221`) under standard Lean axioms, establishing that a subset
$P \subseteq \mathbb{R}^n$ is a convex polyhedron if and only if it is the Minkowski sum $Q + C$
of a polytope $Q$ and a finitely generated convex cone $C$.

## Main declarations

- `Papers.arxiv_2212_00221.existsUnique_snoc_eq`,
  `Papers.arxiv_2212_00221.augmentMatrix`,
  `Papers.arxiv_2212_00221.existsUnique_augmentMatrix_eq`,
  `Papers.arxiv_2212_00221.augmentMatrix_mulVec_snoc`,
  `Papers.arxiv_2212_00221.augmentMatrix_mulVec_snoc_nonpos_iff`:
  unique block decomposition of vectors in $\mathbb{R}^{n+1}$ and $\ell \times (n + 1)$ augmented
  matrices $(A \mid \mathbf{b})$, together with the homogeneous inequality equivalence
  $(A \mid \mathbf{b})\binom{\mathbf{x}}{t} \le \mathbf{0} \iff A\mathbf{x} \le -t\mathbf{b}$.
- `Papers.arxiv_2212_00221.colOffset`,
  `Papers.arxiv_2212_00221.colConcatEquiv`,
  `Papers.arxiv_2212_00221.concatMatrices`,
  `Papers.arxiv_2212_00221.concatMatrices_colOffset_apply`,
  `Papers.arxiv_2212_00221.concatMatrices_col_colOffset`:
  horizontal concatenation $(A_1 \mid \cdots \mid A_\ell)$ of $\ell$ matrices with column-index
  offsets $\sum_{r < k} n_r + j$.
- `Papers.arxiv_2212_00221.isConvexPolyhedron_of_isPolytope_add_fgCone`:
  every Minkowski sum $Q + C$ of a polytope and a finitely generated cone in $\mathbb{R}^n$ is a
  polyhedron, proved via Weyl's theorem on the lifted cone $\widehat{P} \subseteq \mathbb{R}^{n+1}$.
- `Papers.arxiv_2212_00221.homogenizeMatrix`,
  `Papers.arxiv_2212_00221.mem_conicalPolyhedron_homogenizeMatrix_iff`,
  `Papers.arxiv_2212_00221.matrixCone_scaleCols_of_pos`,
  `Papers.arxiv_2212_00221.exists_isPolytope_add_fgCone_of_isConvexPolyhedron`:
  every polyhedron $P = \{\mathbf{x} \in \mathbb{R}^n : A\mathbf{x} \le \mathbf{b}\}$ decomposes as
  $Q + C$, proved via Minkowski's theorem on the homogenized cone $\widehat{P}$ and positive
  scaling of generator columns.
- `Papers.arxiv_2212_00221.isConvexPolyhedron_iff_exists_isPolytope_add_fgCone`,
  `Papers.arxiv_2212_00221.isConvexPolyhedron_iff_exists_fgCone_add_isPolytope`:
  the Minkowski–Weyl decomposition theorem for polyhedra.
- `Papers.arxiv_2212_00221.empty_closedHalfSpace_counterexample_nathansonPolytope` and
`Papers.arxiv_2212_00221.isConvexPolyhedron_and_nonempty_iff_exists_nathansonPolytope_add_fgCone`
  (empty-polyhedron counterexample and sharp nonempty characterization under the convention
  $\mathrm{conv}(\emptyset) = \{\mathbf{0}\}$).

## Source correspondence

- Augmented matrices and Eq. `\label{Farkas:Phat}`:
  `main.tex`, lines 995–1014.
- Horizontal concatenation $(A_1 \mid \cdots \mid A_\ell)$:
  `main.tex`, lines 1016–1030.
- Sufficiency ($Q + C$ is a polyhedron, Eq. `\label{Farkas:Phat-2}`):
  `main.tex`, lines 1032–1115.
- Necessity ($P = Q + C$, Eq. `\label{Farkas:definePCQ}`):
  `main.tex`, lines 1117–1219.
- Theorem 8:
  `main.tex`, lines 989–992.

## Formalization Notes

In `arXiv:2212.00221`, Section 2 (`main.tex`, line 253) and the proof of Theorem 8 (`main.tex`,
line 1176) adopt the convention $\mathrm{conv}(\emptyset) = \{\mathbf{0}\}$, under which every
polytope $Q$ is nonempty; because every cone $C$ contains $\mathbf{0}$ (`main.tex`, lines 437–440),
every sum $Q + C$ is then nonempty, whereas the empty half-space $H(\mathbf{0}, -1) = \emptyset$ is
a polyhedron (`main.tex`, lines 272 and 274–284). On canonical `Convex.IsPolytope` (where
$\mathrm{conv}(\emptyset) = \emptyset$), Theorem 8 holds unconditionally
(`isConvexPolyhedron_iff_exists_isPolytope_add_fgCone`); for `IsNathansonPolytope`,
`empty_closedHalfSpace_counterexample_nathansonPolytope` exhibits the empty-polyhedron
counterexample and
`isConvexPolyhedron_and_nonempty_iff_exists_nathansonPolytope_add_fgCone` proves the sharp nonempty
characterization. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_00221

open Function Matrix Set BigOperators
open scoped Pointwise

/-! ### Vector and Matrix Augmentation -/

/-- Every vector $\mathbf{z} \in \mathbb{R}^{n+1}$ can be written uniquely in block form
$\binom{\mathbf{x}}{t}$ with $\mathbf{x} \in \mathbb{R}^n$ and $t \in \mathbb{R}$. -/
theorem existsUnique_snoc_eq {n : ℕ} (z : Fin (n + 1) → ℝ) :
    ∃! p : (Fin n → ℝ) × ℝ, Fin.snoc p.1 p.2 = z := by
  refine ⟨(Fin.init z, z (Fin.last n)), Fin.snoc_init_self z, ?_⟩
  rintro ⟨x, t⟩ hxt
  refine Prod.ext ?_ ?_
  · ext j
    have hj := congrFun hxt (Fin.castSucc j)
    simpa [Fin.init] using hj
  · have hl := congrFun hxt (Fin.last n)
    simpa using hl

/-- The $\ell \times (n + 1)$ augmented matrix $(A \mid \mathbf{b})$ obtained by appending the
column vector $\mathbf{b} \in \mathbb{R}^\ell$ to an $\ell \times n$ matrix $A$. -/
def augmentMatrix {l n : ℕ} (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) :
    Matrix (Fin l) (Fin (n + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.snoc (A i) (b i)

/-- Definitional unfolding of `augmentMatrix`. -/
lemma augmentMatrix_def {l n : ℕ} (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) :
    augmentMatrix A b = Matrix.of fun i ↦ Fin.snoc (A i) (b i) :=
  id rfl

@[simp, grind =]
lemma augmentMatrix_apply {l n : ℕ} (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ)
    (i : Fin l) (j : Fin (n + 1)) :
    augmentMatrix A b i j = (Fin.snoc (A i) (b i) : Fin (n + 1) → ℝ) j :=
  id rfl

/-- Every $\ell \times (n + 1)$ real matrix $\widehat{A}$ decomposes uniquely as
$(A \mid \mathbf{b})$ for an $\ell \times n$ matrix $A$ and vector
$\mathbf{b} \in \mathbb{R}^\ell$. -/
theorem existsUnique_augmentMatrix_eq {l n : ℕ} (M : Matrix (Fin l) (Fin (n + 1)) ℝ) :
    ∃! p : Matrix (Fin l) (Fin n) ℝ × (Fin l → ℝ), augmentMatrix p.1 p.2 = M := by
  refine ⟨(Matrix.of (fun i j ↦ M i (Fin.castSucc j)), fun i ↦ M i (Fin.last n)), ?_, ?_⟩
  · ext i k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp
  · rintro ⟨A, b⟩ hAB
    refine Prod.ext ?_ ?_
    · ext i j
      have hij := congrArg (fun N ↦ N i (Fin.castSucc j)) hAB
      simpa using hij
    · ext i
      have hi := congrArg (fun N ↦ N i (Fin.last n)) hAB
      simpa using hi

/-- The $i$th coordinate of $(A \mid \mathbf{b})\binom{\mathbf{x}}{t}$ equals
$\sum_{j=1}^n a_{i,j} x_j + b_i t$. -/
theorem augmentMatrix_mulVec_snoc_apply {l n : ℕ} (A : Matrix (Fin l) (Fin n) ℝ)
    (b : Fin l → ℝ) (x : Fin n → ℝ) (t : ℝ) (i : Fin l) :
    (augmentMatrix A b *ᵥ Fin.snoc x t) i = ∑ j : Fin n, A i j * x j + b i * t := by
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- Block matrix–vector product identity
$(A \mid \mathbf{b})\binom{\mathbf{x}}{t} = A\mathbf{x} + t\mathbf{b}$. -/
theorem augmentMatrix_mulVec_snoc {l n : ℕ} (A : Matrix (Fin l) (Fin n) ℝ)
    (b : Fin l → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    augmentMatrix A b *ᵥ Fin.snoc x t = A *ᵥ x + t • b := by
  ext i
  rw [augmentMatrix_mulVec_snoc_apply]
  simp [mulVec, dotProduct, mul_comm]

/-- Homogeneous inequality characterization for an augmented matrix:
$(A \mid \mathbf{b})\binom{\mathbf{x}}{t} \le \mathbf{0}$ holds if and only if
$A\mathbf{x} \le -t\mathbf{b}$. -/
theorem augmentMatrix_mulVec_snoc_nonpos_iff {l n : ℕ} (A : Matrix (Fin l) (Fin n) ℝ)
    (b : Fin l → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    augmentMatrix A b *ᵥ Fin.snoc x t ≤ 0 ↔ A *ᵥ x ≤ (-t) • b := by
  rw [augmentMatrix_mulVec_snoc, Pi.le_def, Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul]
  constructor <;> intro h <;> linarith

/-! ### Horizontal Concatenation of Matrices -/

/-- The cumulative column offset $\sum_{r < k} n_r$ preceding block $k$ in an $\ell$-fold
horizontal matrix concatenation with block widths $n_0, \ldots, n_{\ell - 1}$. -/
def colOffset {l : ℕ} (colCount : Fin l → ℕ) (k : Fin l) : ℕ :=
  ∑ r ∈ Finset.univ.filter (· < k), colCount r

/-- Definitional unfolding of `colOffset`. -/
lemma colOffset_def {l : ℕ} (colCount : Fin l → ℕ) (k : Fin l) :
    colOffset colCount k = ∑ r ∈ Finset.univ.filter (· < k), colCount r :=
  id rfl

/-- If $k_1 < k_2$, the $k_1$th block ends at or before the start of the $k_2$th block:
$\sum_{r < k_1} n_r + n_{k_1} \le \sum_{r < k_2} n_r$. -/
theorem colOffset_add_colCount_le {l : ℕ} (colCount : Fin l → ℕ) {k₁ k₂ : Fin l}
    (hk : k₁ < k₂) :
    colOffset colCount k₁ + colCount k₁ ≤ colOffset colCount k₂ := by
  rw [colOffset_def, colOffset_def]
  have hk₁_mem : k₁ ∈ Finset.univ.filter (· < k₂) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  have hsub : Finset.univ.filter (· < k₁) ⊆ (Finset.univ.filter (· < k₂)).erase k₁ := by
    intro r hr
    have hr_lt : r < k₁ := (Finset.mem_filter.mp hr).2
    exact Finset.mem_erase.mpr ⟨ne_of_lt hr_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hr_lt hk⟩⟩
  calc
    (∑ r ∈ Finset.univ.filter (· < k₁), colCount r) + colCount k₁
        ≤ (∑ r ∈ (Finset.univ.filter (· < k₂)).erase k₁, colCount r) + colCount k₁ :=
          Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) (colCount k₁)
    _ = ∑ r ∈ Finset.univ.filter (· < k₂), colCount r :=
          Finset.sum_erase_add _ _ hk₁_mem

/-- Every local column index $j$ in block $k$ shifts into the global column range
$\{0, \ldots, \sum_{r=0}^{\ell-1} n_r - 1\}$. -/
theorem colOffset_add_lt {l : ℕ} (colCount : Fin l → ℕ) (k : Fin l)
    (j : Fin (colCount k)) :
    colOffset colCount k + j.1 < ∑ r : Fin l, colCount r := by
  have hsub : Finset.univ.filter (· < k) ⊆ Finset.univ.erase k := by
    intro r hr
    exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hr).2, Finset.mem_univ _⟩
  have hle : colOffset colCount k + colCount k ≤ ∑ r : Fin l, colCount r := by
    rw [colOffset_def]
    calc
      (∑ r ∈ Finset.univ.filter (· < k), colCount r) + colCount k
          ≤ (∑ r ∈ Finset.univ.erase k, colCount r) + colCount k :=
            Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) (colCount k)
      _ = ∑ r : Fin l, colCount r :=
            Finset.sum_erase_add _ _ (Finset.mem_univ k)
  omega

private lemma colOffset_sigma_injective {l : ℕ} (colCount : Fin l → ℕ) :
    Function.Injective
      (fun p : Σ k : Fin l, Fin (colCount k) ↦
        (⟨colOffset colCount p.1 + p.2.1, colOffset_add_lt colCount p.1 p.2⟩ :
          Fin (∑ r : Fin l, colCount r))) := by
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
  have hval : colOffset colCount k₁ + j₁.1 = colOffset colCount k₂ + j₂.1 :=
    congrArg Fin.val heq
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hle := colOffset_add_colCount_le colCount hlt
    omega
  · have hj : j₁ = j₂ := Fin.ext (by omega)
    subst hj
    rfl
  · have hle := colOffset_add_colCount_le colCount hgt
    omega

/-- Canonical equivalence between block-column pairs `(k, j)` (`k : Fin l`, `j : Fin (colCount k)`)
and global column indices `Fin (∑ r, colCount r)` via `colOffset colCount k + j`. -/
noncomputable def colConcatEquiv {l : ℕ} (colCount : Fin l → ℕ) :
    (Σ k : Fin l, Fin (colCount k)) ≃ Fin (∑ r : Fin l, colCount r) :=
  Equiv.ofBijective
    (fun p ↦ ⟨colOffset colCount p.1 + p.2.1, colOffset_add_lt colCount p.1 p.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨colOffset_sigma_injective colCount, by simp⟩)

@[simp, grind =]
lemma colConcatEquiv_apply {l : ℕ} (colCount : Fin l → ℕ) (k : Fin l)
    (j : Fin (colCount k)) :
    colConcatEquiv colCount ⟨k, j⟩ =
      ⟨colOffset colCount k + j.1, colOffset_add_lt colCount k j⟩ :=
  id rfl

/-- Every global column index $c < \sum_r n_r$ decomposes uniquely as $\sum_{r < k} n_r + j$ for
a block index $k$ and local column index $j < n_k$. -/
theorem existsUnique_colOffset_add_eq {l : ℕ} (colCount : Fin l → ℕ)
    (c : Fin (∑ r : Fin l, colCount r)) :
    ∃! p : Σ k : Fin l, Fin (colCount k),
      colOffset colCount p.1 + p.2.1 = c.1 := by
  refine ⟨(colConcatEquiv colCount).symm c, ?_, ?_⟩
  · have happ := (colConcatEquiv colCount).apply_symm_apply c
    exact congrArg Fin.val happ
  · intro p hp
    have heq : colConcatEquiv colCount p = c := Fin.ext hp
    exact ((Equiv.symm_apply_eq (colConcatEquiv colCount)).mpr heq.symm).symm

/-- The $m \times (\sum_{k=0}^{\ell-1} n_k)$ matrix $(A_1 \mid \cdots \mid A_\ell)$ obtained by
horizontally concatenating $\ell$ matrices $A_k \in \mathbb{R}^{m \times n_k}$. -/
noncomputable def concatMatrices {m l : ℕ} {colCount : Fin l → ℕ}
    (blocks : ∀ k : Fin l, Matrix (Fin m) (Fin (colCount k)) ℝ) :
    Matrix (Fin m) (Fin (∑ k : Fin l, colCount k)) ℝ :=
  Matrix.of fun i c ↦
    blocks ((colConcatEquiv colCount).symm c).1 i ((colConcatEquiv colCount).symm c).2

/-- Definitional unfolding of `concatMatrices`. -/
lemma concatMatrices_def {m l : ℕ} {colCount : Fin l → ℕ}
    (blocks : ∀ k : Fin l, Matrix (Fin m) (Fin (colCount k)) ℝ) :
    concatMatrices blocks =
      Matrix.of fun i c ↦
        blocks ((colConcatEquiv colCount).symm c).1 i ((colConcatEquiv colCount).symm c).2 :=
  id rfl

/-- The entry of $(A_1 \mid \cdots \mid A_\ell)$ in row $i$ and column
$\sum_{r < k} n_r + j$ is $a_{i,j}^{(k)}$. -/
@[simp, grind =]
theorem concatMatrices_colOffset_apply {m l : ℕ} {colCount : Fin l → ℕ}
    (blocks : ∀ k : Fin l, Matrix (Fin m) (Fin (colCount k)) ℝ)
    (i : Fin m) (k : Fin l) (j : Fin (colCount k)) :
    concatMatrices blocks i ⟨colOffset colCount k + j.1, colOffset_add_lt colCount k j⟩ =
      blocks k i j := by
  have hc : (⟨colOffset colCount k + j.1, colOffset_add_lt colCount k j⟩ :
      Fin (∑ r : Fin l, colCount r)) = colConcatEquiv colCount ⟨k, j⟩ := rfl
  rw [hc, concatMatrices_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Column $\sum_{r < k} n_r + j$ of $(A_1 \mid \cdots \mid A_\ell)$ equals the $j$th column
$\mathrm{col}_j(A_k)$ of $A_k$. -/
theorem concatMatrices_col_colOffset {m l : ℕ} {colCount : Fin l → ℕ}
    (blocks : ∀ k : Fin l, Matrix (Fin m) (Fin (colCount k)) ℝ)
    (k : Fin l) (j : Fin (colCount k)) :
    (concatMatrices blocks).col ⟨colOffset colCount k + j.1, colOffset_add_lt colCount k j⟩ =
      (blocks k).col j := by
  ext i
  exact concatMatrices_colOffset_apply blocks i k j

/-- Multiplying the horizontal concatenation $(A_1 \mid \cdots \mid A_\ell)$ by a vector
$\mathbf{y}$ sums the block products $A_k \mathbf{y}^{(k)}$ across $k \in \{1, \ldots, \ell\}$. -/
theorem concatMatrices_mulVec {m l : ℕ} {colCount : Fin l → ℕ}
    (blocks : ∀ k : Fin l, Matrix (Fin m) (Fin (colCount k)) ℝ)
    (y : Fin (∑ k : Fin l, colCount k) → ℝ) :
    concatMatrices blocks *ᵥ y =
      ∑ k : Fin l, blocks k *ᵥ fun j ↦
        y ⟨colOffset colCount k + j.1, colOffset_add_lt colCount k j⟩ := by
  ext i
  simp only [mulVec, dotProduct, Finset.sum_apply]
  rw [← (colConcatEquiv colCount).sum_comp]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-! ### Sufficiency: Every Sum of a Polytope and a Finitely Generated Cone is a Polyhedron -/

private lemma sum_smul_snoc {ι : Type*} {n : ℕ} (s : Finset ι) (r : ι → ℝ)
    (x : ι → Fin n → ℝ) (t : ι → ℝ) :
    ∑ i ∈ s, r i • (Fin.snoc (x i) (t i) : Fin (n + 1) → ℝ) =
      Fin.snoc (∑ i ∈ s, r i • x i) (∑ i ∈ s, r i * t i) := by
  ext k
  refine Fin.lastCases ?_ (fun p ↦ ?_) k <;> simp

private lemma snoc_add_snoc {n : ℕ} (x₁ x₂ : Fin n → ℝ) (t₁ t₂ : ℝ) :
    (Fin.snoc x₁ t₁ : Fin (n + 1) → ℝ) + Fin.snoc x₂ t₂ =
      Fin.snoc (x₁ + x₂) (t₁ + t₂) := by
  ext k
  refine Fin.lastCases ?_ (fun p ↦ ?_) k <;> simp

/-- A vector belongs to `convexHull ℝ (Set.range w)` for a finite tuple `w : Fin k → V` if and
only if it is a convex combination `∑ j, μ j • w j` weighted by `μ ∈ simplexSet k`. -/
theorem mem_convexHull_range_iff_exists_simplexSet {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (w : Fin k → V) (v : V) :
    v ∈ convexHull ℝ (Set.range w) ↔
      ∃ μ : Fin k → ℝ, μ ∈ simplexSet k ∧ ∑ j : Fin k, μ j • w j = v := by
  constructor
  · intro hv
    obtain ⟨m, _, x, r, hx, hr, rfl⟩ := mem_convexHull_iff_exists_simplexSet.mp hv
    obtain ⟨hr_nonneg, hr_sum⟩ := mem_simplexSet_iff.mp hr
    choose idx hidx using hx
    classical
    let μ : Fin k → ℝ := fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), r i
    refine ⟨μ, mem_simplexSet_iff.mpr ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ hr_nonneg i, ?_⟩, ?_⟩
    · calc
        ∑ j : Fin k, ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), r i
            = ∑ i : Fin m, r i := by
              simpa using
                (Finset.sum_fiberwise_of_maps_to (g := idx)
                  (fun i _ ↦ Finset.mem_univ (idx i)) r)
        _ = 1 := hr_sum
    · calc
        ∑ j : Fin k, (∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), r i) • w j
            = ∑ j : Fin k, ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), r i • w (idx i) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [(Finset.mem_filter.mp hi).2]
        _ = ∑ i : Fin m, r i • w (idx i) := by
              simpa using
                (Finset.sum_fiberwise_of_maps_to (g := idx)
                  (fun i _ ↦ Finset.mem_univ (idx i)) (fun i ↦ r i • w (idx i)))
        _ = ∑ i : Fin m, r i • x i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hidx i]
  · rintro ⟨μ, hμ, rfl⟩
    obtain ⟨hμ_nonneg, hμ_sum⟩ := mem_simplexSet_iff.mp hμ
    exact (convex_convexHull ℝ (Set.range w)).sum_mem (fun j _ ↦ hμ_nonneg j) hμ_sum
      (fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩)

/-- The $(n + 1) \times (k + r)$ homogenized generator matrix whose first $k$ columns are
$\binom{\mathbf{w}_j}{1}$ ($j < k$) and whose remaining $r$ columns are
$\binom{\mathbf{w}'_j}{0}$ ($j < r$). -/
private def liftedGeneratorMatrix {n k r : ℕ} (wQ : Fin k → Fin n → ℝ)
    (wC : Fin r → Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (k + r)) ℝ :=
  Matrix.of fun row col ↦
    Fin.addCases
      (fun j : Fin k ↦ (Fin.snoc (wQ j) (1 : ℝ) : Fin (n + 1) → ℝ) row)
      (fun j : Fin r ↦ (Fin.snoc (wC j) (0 : ℝ) : Fin (n + 1) → ℝ) row)
      col

private lemma liftedGeneratorMatrix_mulVec_append {n k r : ℕ} (wQ : Fin k → Fin n → ℝ)
    (wC : Fin r → Fin n → ℝ) (yQ : Fin k → ℝ) (yC : Fin r → ℝ) :
    liftedGeneratorMatrix wQ wC *ᵥ Fin.append yQ yC =
      Fin.snoc ((∑ j : Fin k, yQ j • wQ j) + (∑ j : Fin r, yC j • wC j))
        (∑ j : Fin k, yQ j) := by
  ext row
  refine Fin.lastCases ?_ (fun i ↦ ?_) row
  · simp [liftedGeneratorMatrix, mulVec, dotProduct, Fin.sum_univ_add]
  · simp [liftedGeneratorMatrix, mulVec, dotProduct, Fin.sum_univ_add, mul_comm]

private lemma snoc_one_mem_liftedGeneratorMatrix_iff {n k r : ℕ} (wQ : Fin k → Fin n → ℝ)
    (wC : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    Fin.snoc x 1 ∈ matrixCone (liftedGeneratorMatrix wQ wC) ↔
      x ∈ convexHull ℝ (Set.range wQ) + conicHull (Set.range wC) := by
  rw [mem_matrixCone_iff, Set.mem_add]
  constructor
  · rintro ⟨y, hy, hy_eq⟩
    let yQ : Fin k → ℝ := fun j ↦ y (Fin.castAdd r j)
    let yC : Fin r → ℝ := fun j ↦ y (Fin.natAdd k j)
    have hy_split : Fin.append yQ yC = y := by
      ext col
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) col <;> simp [yQ, yC]
    rw [← hy_split, liftedGeneratorMatrix_mulVec_append] at hy_eq
    have hsum1 : ∑ j : Fin k, yQ j = 1 := by
      have hl := congrFun hy_eq (Fin.last n)
      simpa using hl
    have hx_eq : (∑ j : Fin k, yQ j • wQ j) + (∑ j : Fin r, yC j • wC j) = x := by
      ext i
      have hi := congrFun hy_eq (Fin.castSucc i)
      simpa using hi
    have hyQ_nonneg : 0 ≤ yQ := fun j ↦ hy (Fin.castAdd r j)
    have hyC_nonneg : 0 ≤ yC := fun j ↦ hy (Fin.natAdd k j)
    refine ⟨∑ j : Fin k, yQ j • wQ j, ?_, ∑ j : Fin r, yC j • wC j, ?_, hx_eq⟩
    · exact (mem_convexHull_range_iff_exists_simplexSet wQ _).mpr
        ⟨yQ, mem_simplexSet_iff.mpr ⟨hyQ_nonneg, hsum1⟩, rfl⟩
    · exact mem_conicHull_iff_exists_fin_conicComb.mpr
        ⟨r, wC, yC, fun j ↦ ⟨j, rfl⟩, hyC_nonneg, rfl⟩
  · rintro ⟨xQ, hxQ, xC, hxC, rfl⟩
    obtain ⟨yQ, hyQ, rfl⟩ := (mem_convexHull_range_iff_exists_simplexSet wQ xQ).mp hxQ
    obtain ⟨hyQ_nonneg, hyQ_sum⟩ := mem_simplexSet_iff.mp hyQ
    have hxC_mc : xC ∈ matrixCone (Matrix.of fun i j ↦ wC j i) := by
      have hcol : (Matrix.of fun i j ↦ wC j i).col = wC := by
        ext j i
        simp [Matrix.col]
      rwa [matrixCone_eq_conicHull_cols, hcol]
    obtain ⟨yC, hyC_nonneg, rfl⟩ := mem_matrixCone_iff.mp hxC_mc
    refine ⟨Fin.append yQ yC, ?_, ?_⟩
    · intro col
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) col
      · simpa using hyQ_nonneg j
      · simpa using hyC_nonneg j
    · rw [liftedGeneratorMatrix_mulVec_append, hyQ_sum]
      have hmc : (Matrix.of fun i j ↦ wC j i) *ᵥ yC = ∑ j : Fin r, yC j • wC j := by
        ext i
        simp [mulVec, dotProduct, mul_comm]
      rw [hmc]

/-- The Minkowski sum $Q + C$ of a polytope $Q \subseteq \mathbb{R}^n$ and a finitely generated
convex cone $C \subseteq \mathbb{R}^n$ is a polyhedron. -/
theorem isConvexPolyhedron_of_isPolytope_add_fgCone {n : ℕ} {Q C : Set (Fin n → ℝ)}
    (hQ : Convex.IsPolytope Q) (hC : IsFinitelyGeneratedCone C) :
    TauCeti.IsConvexPolyhedron (Q + C) := by
  obtain ⟨SQ, rfl⟩ := Convex.isPolytope_iff.mp hQ
  obtain ⟨r, WC, rfl⟩ := isFinitelyGeneratedCone_iff_exists_matrixCone.mp hC
  let eQ := SQ.equivFin
  let wQ : Fin SQ.card → Fin n → ℝ := fun j ↦ (eQ.symm j).1
  have hrangeQ : Set.range wQ = (SQ : Set (Fin n → ℝ)) := by
    ext v
    simp only [mem_range, Finset.mem_coe, wQ]
    exact ⟨by rintro ⟨j, rfl⟩; exact (eQ.symm j).2, fun hv ↦ ⟨eQ ⟨v, hv⟩, by simp⟩⟩
  let wC : Fin r → Fin n → ℝ := WC.col
  have hpoly_hat : IsPolyhedralCone (matrixCone (liftedGeneratorMatrix wQ wC)) :=
    weyl_isPolyhedralCone_of_isFinitelyGeneratedCone
      (isFinitelyGeneratedCone_matrixCone (liftedGeneratorMatrix wQ wC))
  obtain ⟨l, _, M, hM⟩ := exists_pos_conicalPolyhedron_of_isPolyhedralCone hpoly_hat
  obtain ⟨⟨A, b⟩, hAb, -⟩ := existsUnique_augmentMatrix_eq M
  have hQC_eq : convexHull ℝ (SQ : Set (Fin n → ℝ)) + matrixCone WC =
      A.halfspacePolyhedron (-b) := by
    rw [← hrangeQ, matrixCone_eq_conicHull_cols]
    ext x
    rw [← snoc_one_mem_liftedGeneratorMatrix_iff wQ wC x, hM, ← hAb,
      mem_conicalPolyhedron_iff, augmentMatrix_mulVec_snoc_nonpos_iff, neg_one_smul,
      Matrix.mem_halfspacePolyhedron_iff]
  rw [hQC_eq]
  exact isConvexPolyhedron_halfspacePolyhedron A (-b)

/-! ### Necessity: Every Polyhedron is a Sum of a Polytope and a Finitely Generated Cone -/

/-- The $(m + 1) \times (n + 1)$ homogenization matrix
$\widehat{A} = \begin{pmatrix} A & -\mathbf{b} \\ \mathbf{0}^t & -1 \end{pmatrix}$ associated to
an $m \times n$ matrix $A$ and vector $\mathbf{b} \in \mathbb{R}^m$. -/
def homogenizeMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun row ↦
    Fin.lastCases (Fin.snoc 0 (-1)) (fun i ↦ Fin.snoc (A i) (-b i)) row

/-- Definitional unfolding of `homogenizeMatrix`. -/
lemma homogenizeMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    homogenizeMatrix A b =
      Matrix.of fun row ↦
        Fin.lastCases (Fin.snoc 0 (-1)) (fun i ↦ Fin.snoc (A i) (-b i)) row :=
  id rfl

@[simp, grind =]
lemma homogenizeMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (row : Fin (m + 1)) (col : Fin (n + 1)) :
    homogenizeMatrix A b row col =
      Fin.lastCases (Fin.snoc 0 (-1)) (fun i ↦ Fin.snoc (A i) (-b i)) row col :=
  id rfl

/-- Membership of a block vector $\binom{\mathbf{x}}{t} \in \mathbb{R}^{n+1}$ in the homogeneous
polyhedral cone $P(\widehat{A})$ holds iff $t \ge 0$ and $A\mathbf{x} \le t\mathbf{b}$. -/
theorem mem_conicalPolyhedron_homogenizeMatrix_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    Fin.snoc x t ∈ conicalPolyhedron (homogenizeMatrix A b) ↔
      0 ≤ t ∧ A *ᵥ x ≤ t • b := by
  rw [mem_conicalPolyhedron_iff, Pi.le_def, Pi.le_def]
  constructor
  · intro h
    refine ⟨?_, fun i ↦ ?_⟩
    · have hl := h (Fin.last m)
      simp only [Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_castSucc,
        homogenizeMatrix_apply, Fin.lastCases_last, Fin.snoc_last, Fin.snoc_castSucc,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hl
      linarith
    · have hi := h (Fin.castSucc i)
      simp only [Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_castSucc,
        homogenizeMatrix_apply, Fin.lastCases_castSucc, Fin.snoc_last, Fin.snoc_castSucc,
        Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
  · rintro ⟨ht, hAx⟩ row
    simp only [Pi.zero_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) row
    · simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, homogenizeMatrix_apply,
        Fin.lastCases_last, Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add]
      linarith
    · have hi := hAx i
      simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, homogenizeMatrix_apply,
        Fin.lastCases_castSucc, Fin.snoc_last, Fin.snoc_castSucc, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      linarith

/-- Explicit set description of the homogenized polyhedral cone
$\widehat{P} = \{\binom{\mathbf{x}}{t} \in \mathbb{R}^{n+1} : t \ge 0 \wedge
A\mathbf{x} \le t\mathbf{b}\}$. -/
theorem conicalPolyhedron_homogenizeMatrix_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    conicalPolyhedron (homogenizeMatrix A b) =
      {z : Fin (n + 1) → ℝ |
        ∃ (x : Fin n → ℝ) (t : ℝ), 0 ≤ t ∧ A *ᵥ x ≤ t • b ∧ Fin.snoc x t = z} := by
  ext z
  rw [mem_ofPred_eq]
  constructor
  · intro hz
    have hz' : Fin.snoc (Fin.init z) (z (Fin.last n)) ∈
        conicalPolyhedron (homogenizeMatrix A b) := by
      rwa [Fin.snoc_init_self]
    obtain ⟨ht, hAx⟩ := (mem_conicalPolyhedron_homogenizeMatrix_iff A b _ _).mp hz'
    exact ⟨Fin.init z, z (Fin.last n), ht, hAx, Fin.snoc_init_self z⟩
  · rintro ⟨x, t, ht, hAx, rfl⟩
    exact (mem_conicalPolyhedron_homogenizeMatrix_iff A b x t).mpr ⟨ht, hAx⟩

/-- Slice characterization $A\mathbf{x} \le \mathbf{b} \iff \binom{\mathbf{x}}{1} \in
P(\widehat{A})$. -/
theorem mem_halfspacePolyhedron_iff_snoc_one_mem {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    x ∈ A.halfspacePolyhedron b ↔
      Fin.snoc x 1 ∈ conicalPolyhedron (homogenizeMatrix A b) := by
  rw [mem_conicalPolyhedron_homogenizeMatrix_iff, one_smul, Matrix.mem_halfspacePolyhedron_iff]
  exact ⟨fun h ↦ ⟨zero_le_one, h⟩, fun h ↦ h.2⟩

/-- Multiplying each column `j` of a matrix `W` by a positive scalar `c j > 0` preserves the
conically generated matrix cone `matrixCone`. -/
theorem matrixCone_scaleCols_of_pos {d h : ℕ} (W : Matrix (Fin d) (Fin h) ℝ)
    (c : Fin h → ℝ) (hc : ∀ j, 0 < c j) :
    matrixCone (Matrix.of fun i j ↦ c j * W i j) = matrixCone W := by
  ext x
  rw [mem_matrixCone_iff, mem_matrixCone_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun j ↦ c j * y j, fun j ↦ mul_nonneg (hc j).le (hy j), ?_⟩
    ext i
    simp only [mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun j ↦ (c j)⁻¹ * y j, fun j ↦ mul_nonneg (inv_nonneg.mpr (hc j).le) (hy j), ?_⟩
    ext i
    simp only [mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj : c j ≠ 0 := (hc j).ne'
    calc
      c j * W i j * ((c j)⁻¹ * y j) = (c j * (c j)⁻¹) * (W i j * y j) := by ring
      _ = W i j * y j := by rw [mul_inv_cancel₀ hcj, one_mul]

/-- Every convex polyhedron $P \subseteq \mathbb{R}^n$ can be written as $Q + C$ for a polytope
$Q \subseteq \mathbb{R}^n$ and a finitely generated cone $C \subseteq \mathbb{R}^n$. -/
theorem exists_isPolytope_add_fgCone_of_isConvexPolyhedron {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : TauCeti.IsConvexPolyhedron P) :
    ∃ Q C : Set (Fin n → ℝ),
      Convex.IsPolytope Q ∧ IsFinitelyGeneratedCone C ∧ P = Q + C := by
  classical
  obtain ⟨m, A, b, rfl⟩ := isConvexPolyhedron_iff_exists_halfspacePolyhedron.mp hP
  have hfg_hat : IsFinitelyGeneratedCone (conicalPolyhedron (homogenizeMatrix A b)) :=
    (minkowski_isFinitelyGeneratedCone_of_isPolyhedralCone
      (isPolyhedralCone_conicalPolyhedron (homogenizeMatrix A b))).2
  obtain ⟨h, W, hW_eq⟩ := isFinitelyGeneratedCone_iff_exists_matrixCone.mp hfg_hat
  let t : Fin h → ℝ := fun j ↦ W (Fin.last n) j
  have ht_nonneg : ∀ j : Fin h, 0 ≤ t j := by
    intro j
    have hcol_mem : W.col j ∈ conicalPolyhedron (homogenizeMatrix A b) := by
      rw [hW_eq, mem_matrixCone_iff]
      refine ⟨Pi.single j 1, fun k ↦ by by_cases hkj : k = j <;> simp [hkj], ?_⟩
      ext row
      simp [mulVec, dotProduct, Pi.single_apply, Matrix.col]
    have hcol_snoc : Fin.snoc (Fin.init (W.col j)) (W.col j (Fin.last n)) ∈
        conicalPolyhedron (homogenizeMatrix A b) := by
      rwa [Fin.snoc_init_self]
    exact ((mem_conicalPolyhedron_homogenizeMatrix_iff A b _ _).mp hcol_snoc).1
  let c : Fin h → ℝ := fun j ↦ if 0 < t j then (t j)⁻¹ else 1
  have hc_pos : ∀ j : Fin h, 0 < c j := by
    intro j
    dsimp only [c]
    split_ifs with hpos
    · exact inv_pos.mpr hpos
    · exact zero_lt_one
  let W' : Matrix (Fin (n + 1)) (Fin h) ℝ := Matrix.of fun row j ↦ c j * W row j
  have hW'_eq : conicalPolyhedron (homogenizeMatrix A b) = matrixCone W' := by
    rw [hW_eq, ← matrixCone_scaleCols_of_pos W c hc_pos]
  let w' : Fin h → Fin n → ℝ := fun j i ↦ W' (Fin.castSucc i) j
  let ε : Fin h → ℝ := fun j ↦ W' (Fin.last n) j
  have hW'_col : ∀ j : Fin h, W'.col j = Fin.snoc (w' j) (ε j) := by
    intro j
    ext row
    refine Fin.lastCases ?_ (fun i ↦ ?_) row <;> simp [w', ε, Matrix.col]
  have hε_dichotomy : ∀ j : Fin h, ε j = 1 ∨ ε j = 0 := by
    intro j
    dsimp only [ε, W', c]
    rw [Matrix.of_apply]
    split_ifs with hpos
    · exact Or.inl (inv_mul_cancel₀ hpos.ne')
    · have ht0 : t j = 0 := le_antisymm (not_lt.mp hpos) (ht_nonneg j)
      change 1 * t j = 1 ∨ 1 * t j = 0
      rw [ht0, mul_zero]
      exact Or.inr rfl
  let J₁ : Finset (Fin h) := Finset.univ.filter (fun j ↦ ε j = 1)
  let J₀ : Finset (Fin h) := Finset.univ.filter (fun j ↦ ε j = 0)
  have hdisj : Disjoint J₁ J₀ := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h0
    linarith
  have hunion : J₁ ∪ J₀ = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, J₁, J₀]
    exact hε_dichotomy j
  let SQ : Finset (Fin n → ℝ) := J₁.image w'
  let SC : Finset (Fin n → ℝ) := J₀.image w'
  let Q : Set (Fin n → ℝ) := convexHull ℝ (SQ : Set (Fin n → ℝ))
  let C : Set (Fin n → ℝ) := conicHull (SC : Set (Fin n → ℝ))
  refine ⟨Q, C, Convex.isPolytope_convexHull_finset SQ,
    isFinitelyGeneratedCone_iff.mpr ⟨SC, rfl⟩, ?_⟩
  apply Subset.antisymm
  · intro x hx
    rw [mem_halfspacePolyhedron_iff_snoc_one_mem, hW'_eq, mem_matrixCone_iff] at hx
    obtain ⟨μ, hμ_nonneg, hμ_eq⟩ := hx
    have hsum_one : ∑ j ∈ J₁, μ j = 1 := by
      have hl := congrFun hμ_eq (Fin.last n)
      simp only [mulVec, dotProduct, Fin.snoc_last] at hl
      rw [← hunion, Finset.sum_union hdisj] at hl
      have hsum1 : ∑ j ∈ J₁, W' (Fin.last n) j * μ j = ∑ j ∈ J₁, μ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : ε j = 1 := (Finset.mem_filter.mp hj).2
        change ε j * μ j = μ j
        rw [hj1, one_mul]
      have hsum0 : ∑ j ∈ J₀, W' (Fin.last n) j * μ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj0 : ε j = 0 := (Finset.mem_filter.mp hj).2
        change ε j * μ j = 0
        rw [hj0, zero_mul]
      linarith
    have hx_decomp : (∑ j ∈ J₁, μ j • w' j) + (∑ j ∈ J₀, μ j • w' j) = x := by
      ext i
      have hi := congrFun hμ_eq (Fin.castSucc i)
      simp only [mulVec, dotProduct, Fin.snoc_castSucc, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [← hunion, Finset.sum_union hdisj] at hi
      simpa [w', mul_comm] using hi
    have hxQ : ∑ j ∈ J₁, μ j • w' j ∈ Q :=
      (convex_convexHull ℝ (SQ : Set (Fin n → ℝ))).sum_mem
        (fun j _ ↦ hμ_nonneg j) hsum_one
        (fun j hj ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem w' hj)))
    have hxC : ∑ j ∈ J₀, μ j • w' j ∈ C := by
      rw [mem_conicHull_iff_mem_hull]
      exact sum_mem fun j hj ↦
        Submodule.smul_mem (PointedCone.hull ℝ (SC : Set (Fin n → ℝ)))
          (⟨μ j, hμ_nonneg j⟩ : Nonneg ℝ)
          (PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem w' hj)))
    exact Set.mem_add.mpr ⟨_, hxQ, _, hxC, hx_decomp⟩
  · intro x hx
    obtain ⟨xQ, hxQ, xC, hxC, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨k₁, _, u, muQ, hu, hmuQ, rfl⟩ := mem_convexHull_iff_exists_simplexSet.mp hxQ
    obtain ⟨hmuQ_nonneg, hmuQ_sum⟩ := mem_simplexSet_iff.mp hmuQ
    obtain ⟨k₀, v, muC, hv, hmuC_nonneg, rfl⟩ := mem_conicHull_iff_exists_fin_conicComb.mp hxC
    have hu_mem : ∀ i : Fin k₁, ∃ j ∈ J₁, w' j = u i := by
      intro i
      simpa [SQ] using hu i
    have hv_mem : ∀ i : Fin k₀, ∃ j ∈ J₀, w' j = v i := by
      intro i
      simpa [SC] using hv i
    choose j₁ hj₁_mem hj₁_eq using hu_mem
    choose j₀ hj₀_mem hj₀_eq using hv_mem
    let μ : Fin h → ℝ := fun j ↦
      (∑ i ∈ Finset.univ.filter (fun i ↦ j₁ i = j), muQ i) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ j₀ i = j), muC i)
    have hμ_nonneg : 0 ≤ μ := fun j ↦
      add_nonneg (Finset.sum_nonneg fun i _ ↦ hmuQ_nonneg i)
        (Finset.sum_nonneg fun i _ ↦ hmuC_nonneg i)
    rw [mem_halfspacePolyhedron_iff_snoc_one_mem, hW'_eq, mem_matrixCone_iff]
    refine ⟨μ, hμ_nonneg, ?_⟩
    have hmul : W' *ᵥ μ =
        (∑ i : Fin k₁, muQ i • W'.col (j₁ i)) + (∑ i : Fin k₀, muC i • W'.col (j₀ i)) := by
      ext row
      simp only [mulVec, dotProduct, μ, mul_add, Finset.sum_add_distrib, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
      congr 1
      · calc
          ∑ j : Fin h, W' row j * ∑ i ∈ Finset.univ.filter (fun i ↦ j₁ i = j), muQ i
              = ∑ j : Fin h, ∑ i ∈ Finset.univ.filter (fun i ↦ j₁ i = j),
                  muQ i * W' row (j₁ i) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [(Finset.mem_filter.mp hi).2, mul_comm]
          _ = ∑ i : Fin k₁, muQ i * W' row (j₁ i) := by
                simpa using
                  (Finset.sum_fiberwise_of_maps_to (g := j₁)
                    (fun i _ ↦ Finset.mem_univ (j₁ i))
                    (fun i ↦ muQ i * W' row (j₁ i)))
      · calc
          ∑ j : Fin h, W' row j * ∑ i ∈ Finset.univ.filter (fun i ↦ j₀ i = j), muC i
              = ∑ j : Fin h, ∑ i ∈ Finset.univ.filter (fun i ↦ j₀ i = j),
                  muC i * W' row (j₀ i) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [(Finset.mem_filter.mp hi).2, mul_comm]
          _ = ∑ i : Fin k₀, muC i * W' row (j₀ i) := by
                simpa using
                  (Finset.sum_fiberwise_of_maps_to (g := j₀)
                    (fun i _ ↦ Finset.mem_univ (j₀ i))
                    (fun i ↦ muC i * W' row (j₀ i)))
    rw [hmul]
    have hterm1 : ∑ i : Fin k₁, muQ i • W'.col (j₁ i) =
        Fin.snoc (∑ i : Fin k₁, muQ i • u i) 1 := by
      have hcols : ∑ i : Fin k₁, muQ i • W'.col (j₁ i) =
          ∑ i : Fin k₁, muQ i • (Fin.snoc (u i) (1 : ℝ) : Fin (n + 1) → ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hW'_col (j₁ i), hj₁_eq i, (Finset.mem_filter.mp (hj₁_mem i)).2]
      rw [hcols, sum_smul_snoc]
      simp [hmuQ_sum]
    have hterm0 : ∑ i : Fin k₀, muC i • W'.col (j₀ i) =
        Fin.snoc (∑ i : Fin k₀, muC i • v i) 0 := by
      have hcols : ∑ i : Fin k₀, muC i • W'.col (j₀ i) =
          ∑ i : Fin k₀, muC i • (Fin.snoc (v i) (0 : ℝ) : Fin (n + 1) → ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hW'_col (j₀ i), hj₀_eq i, (Finset.mem_filter.mp (hj₀_mem i)).2]
      rw [hcols, sum_smul_snoc]
      simp
    rw [hterm1, hterm0, snoc_add_snoc, add_zero]

/-! ### The Minkowski–Weyl Decomposition Theorem and Empty-Polyhedron Boundary Analysis -/

/-- **Minkowski–Weyl decomposition theorem for polyhedra**: a subset $P \subseteq \mathbb{R}^n$ is
a polyhedron if and only if there exist a polytope $Q \subseteq \mathbb{R}^n$ and a finitely
generated convex cone $C \subseteq \mathbb{R}^n$ such that $P = Q + C$. -/
theorem isConvexPolyhedron_iff_exists_isPolytope_add_fgCone {n : ℕ}
    {P : Set (Fin n → ℝ)} :
    TauCeti.IsConvexPolyhedron P ↔
      ∃ Q C : Set (Fin n → ℝ),
        Convex.IsPolytope Q ∧ IsFinitelyGeneratedCone C ∧ P = Q + C :=
  ⟨exists_isPolytope_add_fgCone_of_isConvexPolyhedron,
    by rintro ⟨Q, C, hQ, hC, rfl⟩; exact isConvexPolyhedron_of_isPolytope_add_fgCone hQ hC⟩

/-- Commutative $C + Q$ formulation of the Minkowski–Weyl decomposition theorem for polyhedra. -/
theorem isConvexPolyhedron_iff_exists_fgCone_add_isPolytope {n : ℕ}
    {P : Set (Fin n → ℝ)} :
    TauCeti.IsConvexPolyhedron P ↔
      ∃ C Q : Set (Fin n → ℝ),
        IsFinitelyGeneratedCone C ∧ Convex.IsPolytope Q ∧ P = C + Q := by
  rw [isConvexPolyhedron_iff_exists_isPolytope_add_fgCone]
  exact ⟨by rintro ⟨Q, C, hQ, hC, rfl⟩; exact ⟨C, Q, hC, hQ, add_comm Q C⟩,
    by rintro ⟨C, Q, hC, hQ, rfl⟩; exact ⟨Q, C, hQ, hC, add_comm C Q⟩⟩

/-- **Empty-polyhedron counterexample under $\mathrm{conv}(\emptyset) = \{\mathbf{0}\}$**: the
closed half-space $P = H(\mathbf{0}, -1) \subseteq \mathbb{R}^n$ is empty and is a polyhedron, yet
cannot be written as $Q + C$ for any `IsNathansonPolytope Q` and `IsFinitelyGeneratedCone C`. -/
theorem empty_closedHalfSpace_counterexample_nathansonPolytope (n : ℕ) :
    let P : Set (Fin n → ℝ) := closedHalfSpace (0 : Fin n → ℝ) (-1)
    P = ∅ ∧ TauCeti.IsConvexPolyhedron P ∧
      ¬ ∃ Q C : Set (Fin n → ℝ),
        IsNathansonPolytope Q ∧ IsFinitelyGeneratedCone C ∧ P = Q + C := by
  intro P
  have hP_empty : P = ∅ := closedHalfSpace_zero_of_neg (by norm_num : (-1 : ℝ) < 0)
  have hP_poly : TauCeti.IsConvexPolyhedron P :=
    isConvexPolyhedron_iff_exists_iInter_closedHalfSpace.mpr
      ⟨1, fun _ ↦ 0, fun _ ↦ -1, by ext x; simp [P]⟩
  refine ⟨hP_empty, hP_poly, ?_⟩
  rintro ⟨Q, C, hQ, hC, hPQC⟩
  have hQ_ne : Q.Nonempty := (isNathansonPolytope_iff_isPolytope_and_nonempty.mp hQ).2
  have hC_ne : C.Nonempty := ⟨0, hC.isConvexCone.isCone.zero_mem⟩
  have hQC_ne : (Q + C).Nonempty := hQ_ne.add hC_ne
  rw [← hPQC, hP_empty] at hQC_ne
  exact Set.not_nonempty_empty hQC_ne

/-- **Sharp nonempty Minkowski–Weyl characterization under $\mathrm{conv}(\emptyset) =
\{\mathbf{0}\}$**: a subset $P \subseteq \mathbb{R}^n$ is a nonempty polyhedron if and only if
$P = Q + C$ for some `IsNathansonPolytope Q` and `IsFinitelyGeneratedCone C`. -/
theorem isConvexPolyhedron_and_nonempty_iff_exists_nathansonPolytope_add_fgCone {n : ℕ}
    {P : Set (Fin n → ℝ)} :
    TauCeti.IsConvexPolyhedron P ∧ P.Nonempty ↔
      ∃ Q C : Set (Fin n → ℝ),
        IsNathansonPolytope Q ∧ IsFinitelyGeneratedCone C ∧ P = Q + C := by
  constructor
  · rintro ⟨hP, hP_ne⟩
    obtain ⟨Q, C, hQ, hC, rfl⟩ := isConvexPolyhedron_iff_exists_isPolytope_add_fgCone.mp hP
    obtain ⟨_, hmem⟩ := hP_ne
    obtain ⟨xQ, hxQ, _, _, _⟩ := Set.mem_add.mp hmem
    exact ⟨Q, C, isNathansonPolytope_iff_isPolytope_and_nonempty.mpr ⟨hQ, ⟨xQ, hxQ⟩⟩, hC, rfl⟩
  · rintro ⟨Q, C, hQ, hC, rfl⟩
    obtain ⟨hQ_poly, hQ_ne⟩ := isNathansonPolytope_iff_isPolytope_and_nonempty.mp hQ
    exact ⟨isConvexPolyhedron_of_isPolytope_add_fgCone hQ_poly hC,
      hQ_ne.add ⟨0, hC.isConvexCone.isCone.zero_mem⟩⟩

end Papers.arxiv_2212_00221
