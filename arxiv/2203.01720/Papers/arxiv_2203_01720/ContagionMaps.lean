module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Klimm, "Topological data analysis
   of truncated contagion maps", arXiv:2203.01720 (v1), https://arxiv.org/abs/2203.01720, DOI:
   https://doi.org/10.1063/5.0090114. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01720.NoisyGeometricNetworks
public import Papers.arxiv_2203_01720.WattsThresholdModel
public import PaperLib.Topology.MetricSpace.RegularSemimetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full and Truncated Contagion Maps

Formalizes full and truncated contagion maps from Florian Klimm, *Topological data analysis of
truncated contagion maps*, `arXiv:2203.01720v1`, Sections II.C and II.D, Algorithms 1–2, and
Equation (1), under standard Lean axioms.

## Main declarations

- **Cluster seeding** (Sec. II.C, Alg. 1): `clusterSeed`, `mem_clusterSeed_iff`,
  `mem_clusterSeed_ringLattice_iff`, `wtmActivationTime_clusterSeed_self`,
  `wtmActivationTime_clusterSeed_of_adj`.
- **Full contagion maps** (Sec. II.C, Alg. 1): `fullContagionEntry`, `fullContagionMatrix`,
  `symmFullContagionMatrix`, `fullContagionEmbedding`, `fullContagionEntry_eq_two_mul_card_iff`.
- **Truncated contagion maps & Algorithm 2** (Sec. II.D, Eq. (1), Alg. 2):
  `truncatedContagionEntry`, `truncatedContagionMatrix`, `symmTruncatedContagionMatrix`,
  `truncatedContagionEmbedding`, `wtmBoundedActivationTime`,
  `truncatedContagionEntry_eq_wtmBoundedActivationTime`, `truncatedContagionMatrix_card_eq_full`,
  `truncatedContagionEntry_eq_full_of_steadyState`,
  `truncatedContagionMatrix_eq_full_of_globalCascade`.
- **Premetric, semimetric, triangle inequality & ring-lattice distances**:
  `symmTruncatedContagionDist`, `symmFullContagionDist`, `IsSymmetricPremetric`,
  `isSemimetric_symmTruncatedContagionDist_iff`, `symmTruncatedContagionDist_triangle_iff`,
  `not_isSemimetric_symmTruncatedContagionDist_ringLattice_fifty`,
  `not_triangle_symmTruncatedContagionDist_ringLattice_fifty`, `truncatedContagionPseudoMetric`,
  `wtmActiveSet_ringLattice_one`, `wtmActivationTime_ringLattice_one`, and the `ringLattice 6 1`
  Euclidean distance identities `2`, $\sqrt{10}$, and $\sqrt{12}$.

## Source correspondence

- `topologicalAnalysisTruncated.tex`, Sections II.C & II.D,
  Algorithms 1–2, Equation (1): `clusterSeed` ($S_j = \{j\} \cup \mathcal{N}(j)$);
  `fullContagionEntry`, `fullContagionMatrix` ($\mathbf{X}$), `symmFullContagionMatrix`
  ($\mathbf{X} + \mathbf{X}^\top$), `fullContagionEmbedding` ($\mathbf{x}^{(i)}$);
  `truncatedContagionEntry` (Eq. (1)), `wtmBoundedActivationTime` (Alg. 2),
  `truncatedContagionMatrix_card_eq_full` ($s = N$),
  `truncatedContagionEntry_eq_full_of_steadyState`, `IsSymmetricPremetric`,
  `isSemimetric_symmTruncatedContagionDist_iff`, `symmTruncatedContagionDist_triangle_iff`,
  `wtmActivationTime_ringLattice_one`, and
  `dist_truncatedContagionEmbedding_ringLattice_six_of_cyclicDist_{one,two,three}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_01720

open scoped Matrix

/-! ### 1. Cluster seeding -/

section ClusterSeed

/-- **Cluster seed set** $S_j = \{j\} \cup \mathcal{N}(j)$ of node `j` and its neighbors. -/
noncomputable def clusterSeed {V : Type*} [Fintype V] (G : SimpleGraph V) (j : V) : Finset V := by
  classical exact insert j (G.neighborFinset j)

/-- Decidability-free characterization of `clusterSeed`. -/
theorem clusterSeed_def {V : Type*} [Fintype V] (G : SimpleGraph V) (j : V) :
    clusterSeed G j = (insert j (G.neighborSet j)).toFinite.toFinset := by
  ext i; classical simp [clusterSeed]

/-- Membership criterion for `clusterSeed G j`. -/
@[simp, grind =]
theorem mem_clusterSeed_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {i j : V} :
    i ∈ clusterSeed G j ↔ i = j ∨ G.Adj j i := by
  classical simp only [clusterSeed, Finset.mem_insert, SimpleGraph.mem_neighborFinset]

/-- Symmetry of cluster-seed membership (`i ∈ clusterSeed G j ↔ j ∈ clusterSeed G i`). -/
theorem mem_clusterSeed_comm {V : Type*} [Fintype V] {G : SimpleGraph V} {i j : V} :
    i ∈ clusterSeed G j ↔ j ∈ clusterSeed G i := by
  simp only [mem_clusterSeed_iff, eq_comm, G.adj_comm]

/-- Every vertex `j` belongs to its own cluster seed `clusterSeed G j`. -/
theorem self_mem_clusterSeed {V : Type*} [Fintype V] (G : SimpleGraph V) (j : V) :
    j ∈ clusterSeed G j := mem_clusterSeed_iff.mpr (Or.inl rfl)

/-- Every cluster seed `clusterSeed G j` is nonempty. -/
theorem clusterSeed_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) (j : V) :
    (clusterSeed G j).Nonempty := ⟨j, self_mem_clusterSeed G j⟩

/-- Explicit `insert` formula for `clusterSeed` under decidability instances. -/
theorem clusterSeed_eq_insert_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    clusterSeed G j = insert j (G.neighborFinset j) := by ext i; simp [mem_clusterSeed_iff]

/-- Cluster seed membership on `ringLattice N k` is characterized by `cyclicDist i j ≤ k`. -/
theorem mem_clusterSeed_ringLattice_iff {N k : ℕ} {i j : Fin N} :
    i ∈ clusterSeed (ringLattice N k) j ↔ cyclicDist i j ≤ k := by
  rw [mem_clusterSeed_iff, ringLattice_adj]
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro (rfl | ⟨_, hle⟩)
    · simp
    · rwa [cyclicDist_comm] at hle
  · by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr ⟨Ne.symm hij, by rwa [cyclicDist_comm]⟩

/-- Every vertex `j` activates at time `0` under its own cluster seed. -/
theorem wtmActivationTime_clusterSeed_self {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (j : V) : wtmActivationTime G T (clusterSeed G j) j = 0 :=
  wtmActivationTime_eq_zero_iff.mpr (self_mem_clusterSeed G j)

/-- Every neighbor `i` of `j` activates at time `0` under `clusterSeed G j`. -/
theorem wtmActivationTime_clusterSeed_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V} (T : ℝ)
    {i j : V} (h : G.Adj i j) : wtmActivationTime G T (clusterSeed G j) i = 0 :=
  wtmActivationTime_eq_zero_iff.mpr (mem_clusterSeed_iff.mpr (Or.inr h.symm))

end ClusterSeed

/-! ### 2. Full contagion maps -/

section FullContagionMaps

/-- Entry `(i, j)` of the **full contagion matrix**: activation time of `i` from `clusterSeed G j`,
with unactivated nodes (`⊤`) assigned the sentinel `2 * Fintype.card V`. -/
noncomputable def fullContagionEntry {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (i j : V) : ℕ :=
  WithTop.recTopCoe (2 * Fintype.card V) (fun n : ℕ ↦ n)
    (wtmActivationTime G T (clusterSeed G j) i)

/-- Definitional unfolding of `fullContagionEntry`. -/
theorem fullContagionEntry_def {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (i j : V) :
    fullContagionEntry G T i j =
      WithTop.recTopCoe (2 * Fintype.card V) (fun n : ℕ ↦ n)
        (wtmActivationTime G T (clusterSeed G j) i) := by rfl

private lemma fullContagionEntry_eq_of_eq_coe {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ}
    {i j : V} {n : ℕ} (h : wtmActivationTime G T (clusterSeed G j) i = (n : ℕ∞)) :
    fullContagionEntry G T i j = n := by rw [fullContagionEntry_def, h]; rfl

private lemma fullContagionEntry_eq_two_mul_card_of_eq_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} {T : ℝ} {i j : V} (h : wtmActivationTime G T (clusterSeed G j) i = ⊤) :
    fullContagionEntry G T i j = 2 * Fintype.card V := by rw [fullContagionEntry_def, h]; rfl

/-- Diagonal entries of the full contagion matrix vanish. -/
@[simp, grind =]
theorem fullContagionEntry_self {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (i : V) :
    fullContagionEntry G T i i = 0 :=
  fullContagionEntry_eq_of_eq_coe (wtmActivationTime_clusterSeed_self G T i)

/-- Adjacent vertices yield `fullContagionEntry G T i j = 0`. -/
theorem fullContagionEntry_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V} (T : ℝ) {i j : V}
    (h : G.Adj i j) : fullContagionEntry G T i j = 0 :=
  fullContagionEntry_eq_of_eq_coe (wtmActivationTime_clusterSeed_of_adj T h)

/-- Whenever `0 ≤ T` and `i` activates in finite time, `fullContagionEntry G T i j < 2N`. -/
theorem fullContagionEntry_lt_two_mul_card_of_ne_top {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T : ℝ} (hT : 0 ≤ T) (i j : V) (hne : wtmActivationTime G T (clusterSeed G j) i ≠ ⊤) :
    fullContagionEntry G T i j < 2 * Fintype.card V := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  have hlt := wtmActivationTime_lt_two_mul_card G hT (clusterSeed G j) i hne
  rw [← hn, Nat.cast_lt] at hlt
  rwa [fullContagionEntry_eq_of_eq_coe hn.symm]

/-- For `0 ≤ T`, every entry of the full contagion matrix is at most `2 * Fintype.card V`. -/
theorem fullContagionEntry_le_two_mul_card {V : Type*} [Fintype V] (G : SimpleGraph V) {T : ℝ}
    (hT : 0 ≤ T) (i j : V) : fullContagionEntry G T i j ≤ 2 * Fintype.card V := by
  by_cases htop : wtmActivationTime G T (clusterSeed G j) i = ⊤
  · rw [fullContagionEntry_eq_two_mul_card_of_eq_top htop]
  · exact (fullContagionEntry_lt_two_mul_card_of_ne_top G hT i j htop).le

/-- For `0 ≤ T`, an entry equals `2N` iff vertex `i` never activates from `clusterSeed G j`. -/
theorem fullContagionEntry_eq_two_mul_card_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T : ℝ} (hT : 0 ≤ T) (i j : V) :
    fullContagionEntry G T i j = 2 * Fintype.card V ↔
      wtmActivationTime G T (clusterSeed G j) i = ⊤ := by
  refine ⟨fun h ↦ ?_, fullContagionEntry_eq_two_mul_card_of_eq_top⟩
  by_contra hne; exact (fullContagionEntry_lt_two_mul_card_of_ne_top G hT i j hne).ne h

/-- **Full contagion matrix** $\mathbf{X} \in \mathbb{N}^{V \times V}$. -/
noncomputable def fullContagionMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) :
    Matrix V V ℕ := fun i j ↦ fullContagionEntry G T i j

/-- **Symmetric full contagion matrix** $\mathbf{X} + \mathbf{X}^\top$. -/
noncomputable def symmFullContagionMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) :
    Matrix V V ℕ := fullContagionMatrix G T + (fullContagionMatrix G T)ᵀ

/-- **Full contagion map embedding** $V \to \mathbb{R}^V$ in `EuclideanSpace ℝ V`. -/
noncomputable def fullContagionEmbedding {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (i : V) : EuclideanSpace ℝ V := WithLp.toLp 2 (fun j : V ↦ (fullContagionEntry G T i j : ℝ))

/-- Entry evaluation for `fullContagionMatrix`. -/
theorem fullContagionMatrix_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (i j : V) :
    fullContagionMatrix G T i j = fullContagionEntry G T i j := by rfl

/-- Entry evaluation for `symmFullContagionMatrix`. -/
theorem symmFullContagionMatrix_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (i j : V) :
    symmFullContagionMatrix G T i j = fullContagionEntry G T i j + fullContagionEntry G T j i := by
  rfl

/-- Symmetry of `symmFullContagionMatrix` entries. -/
theorem symmFullContagionMatrix_comm {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (i j : V) : symmFullContagionMatrix G T i j = symmFullContagionMatrix G T j i := by
  rw [symmFullContagionMatrix_apply, symmFullContagionMatrix_apply, add_comm]

/-- Transpose invariance `(symmFullContagionMatrix G T)ᵀ = symmFullContagionMatrix G T`. -/
theorem symmFullContagionMatrix_symm {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) :
    (symmFullContagionMatrix G T)ᵀ = symmFullContagionMatrix G T := by
  ext i j; exact symmFullContagionMatrix_comm G T j i

/-- Diagonal entries of `symmFullContagionMatrix` vanish. -/
@[simp]
theorem symmFullContagionMatrix_diag {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (i : V) : symmFullContagionMatrix G T i i = 0 := by
  rw [symmFullContagionMatrix_apply, fullContagionEntry_self]

/-- Coordinate evaluation of `fullContagionEmbedding`. -/
@[simp]
theorem fullContagionEmbedding_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (i j : V) : fullContagionEmbedding G T i j = (fullContagionEntry G T i j : ℝ) := by rfl

end FullContagionMaps

/-! ### 3. Truncated contagion maps and Algorithm 2 equivalence -/

section TruncatedContagionMaps

/-- Entry `(i, j)` of the **$s$-step truncated contagion matrix** (Equation (1)): equal to
$a_j^{(i)}$ if $a_j^{(i)} \le s$, and to $2s$ otherwise. -/
noncomputable def truncatedContagionEntry {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i j : V) : ℕ :=
  if wtmActivationTime G T (clusterSeed G j) i ≤ (s : ℕ∞) then
    (wtmActivationTime G T (clusterSeed G j) i).toNat
  else 2 * s

/-- Definitional unfolding of `truncatedContagionEntry`. -/
theorem truncatedContagionEntry_def {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (s : ℕ)
    (i j : V) :
    truncatedContagionEntry G T s i j =
      if wtmActivationTime G T (clusterSeed G j) i ≤ (s : ℕ∞) then
        (wtmActivationTime G T (clusterSeed G j) i).toNat
      else 2 * s := by rfl

/-- When `i` activates by step `s`, `truncatedContagionEntry` returns its activation time. -/
theorem truncatedContagionEntry_eq_of_le {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ}
    {s : ℕ} {i j : V} (h : wtmActivationTime G T (clusterSeed G j) i ≤ (s : ℕ∞)) :
    truncatedContagionEntry G T s i j = (wtmActivationTime G T (clusterSeed G j) i).toNat := by
  simp only [truncatedContagionEntry_def, h, ↓reduceIte]

/-- When `i` has not activated by step `s`, `truncatedContagionEntry` returns `2 * s`. -/
theorem truncatedContagionEntry_eq_two_mul_of_gt {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ}
    {s : ℕ} {i j : V} (h : (s : ℕ∞) < wtmActivationTime G T (clusterSeed G j) i) :
    truncatedContagionEntry G T s i j = 2 * s := by
  simp only [truncatedContagionEntry_def, not_le.mpr h, ↓reduceIte]

private lemma truncatedContagionEntry_eq_of_eq_coe {V : Type*} [Fintype V] {G : SimpleGraph V}
    {T : ℝ} {s : ℕ} {i j : V} {n : ℕ}
    (h : wtmActivationTime G T (clusterSeed G j) i = (n : ℕ∞)) (hle : n ≤ s) :
    truncatedContagionEntry G T s i j = n := by
  have hle' : wtmActivationTime G T (clusterSeed G j) i ≤ (s : ℕ∞) := by
    rw [h, Nat.cast_le]; exact hle
  rw [truncatedContagionEntry_eq_of_le hle', h, ENat.toNat_natCast]

/-- Diagonal entries of the truncated contagion matrix vanish. -/
@[simp, grind =]
theorem truncatedContagionEntry_self {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (s : ℕ)
    (i : V) : truncatedContagionEntry G T s i i = 0 :=
  truncatedContagionEntry_eq_of_eq_coe (wtmActivationTime_clusterSeed_self G T i) (Nat.zero_le s)

/-- Adjacent vertices yield `truncatedContagionEntry G T s i j = 0`. -/
theorem truncatedContagionEntry_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V} (T : ℝ)
    (s : ℕ) {i j : V} (h : G.Adj i j) : truncatedContagionEntry G T s i j = 0 :=
  truncatedContagionEntry_eq_of_eq_coe (wtmActivationTime_clusterSeed_of_adj T h) (Nat.zero_le s)

/-- Every entry of the `s`-step truncated contagion matrix is bounded by `2 * s`. -/
theorem truncatedContagionEntry_le_two_mul {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i j : V) : truncatedContagionEntry G T s i j ≤ 2 * s := by
  rw [truncatedContagionEntry_def]; split_ifs with hle
  · exact (ENat.toNat_le_of_le_natCast hle).trans (by omega)
  · exact le_rfl

/-- For `0 < s`, a truncated contagion entry vanishes iff `i = j` or `i` and `j` are adjacent. -/
theorem truncatedContagionEntry_eq_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V} (T : ℝ)
    {s : ℕ} (hs : 0 < s) {i j : V} :
    truncatedContagionEntry G T s i j = 0 ↔ i = j ∨ G.Adj i j := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ ?_⟩
  · rw [truncatedContagionEntry_def] at h0; split_ifs at h0 with hle
    · have hne : wtmActivationTime G T (clusterSeed G j) i ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top s) hle
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hn, ENat.toNat_natCast] at h0; subst h0
      have hi : i ∈ clusterSeed G j := wtmActivationTime_eq_zero_iff.mp hn.symm
      rwa [mem_clusterSeed_iff, G.adj_comm] at hi
    · omega
  · rcases h with rfl | hadj
    · exact truncatedContagionEntry_self G T s i
    · exact truncatedContagionEntry_of_adj T s hadj

/-- **Truncated contagion matrix** $\mathbf{X} \in \mathbb{N}^{V \times V}$ at step bound `s`. -/
noncomputable def truncatedContagionMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) : Matrix V V ℕ := fun i j ↦ truncatedContagionEntry G T s i j

/-- **Symmetric truncated contagion matrix** $\mathbf{X} + \mathbf{X}^\top$. -/
noncomputable def symmTruncatedContagionMatrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : ℝ) (s : ℕ) : Matrix V V ℕ :=
  truncatedContagionMatrix G T s + (truncatedContagionMatrix G T s)ᵀ

/-- **Truncated contagion map embedding** $V \to \mathbb{R}^V$ in `EuclideanSpace ℝ V`. -/
noncomputable def truncatedContagionEmbedding {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i : V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun j : V ↦ (truncatedContagionEntry G T s i j : ℝ))

/-- Entry evaluation for `truncatedContagionMatrix`. -/
theorem truncatedContagionMatrix_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i j : V) :
    truncatedContagionMatrix G T s i j = truncatedContagionEntry G T s i j := by rfl

/-- Entry evaluation for `symmTruncatedContagionMatrix`. -/
theorem symmTruncatedContagionMatrix_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i j : V) :
    symmTruncatedContagionMatrix G T s i j =
      truncatedContagionEntry G T s i j + truncatedContagionEntry G T s j i := by rfl

/-- Symmetry of `symmTruncatedContagionMatrix` entries. -/
theorem symmTruncatedContagionMatrix_comm {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i j : V) :
    symmTruncatedContagionMatrix G T s i j = symmTruncatedContagionMatrix G T s j i := by
  rw [symmTruncatedContagionMatrix_apply, symmTruncatedContagionMatrix_apply, add_comm]

/-- Transpose invariance `(symmTruncatedContagionMatrix G T s)ᵀ =
symmTruncatedContagionMatrix G T s`. -/
theorem symmTruncatedContagionMatrix_symm {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) : (symmTruncatedContagionMatrix G T s)ᵀ = symmTruncatedContagionMatrix G T s := by
  ext i j; exact symmTruncatedContagionMatrix_comm G T s j i

/-- Diagonal entries of `symmTruncatedContagionMatrix` vanish. -/
@[simp]
theorem symmTruncatedContagionMatrix_diag {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i : V) : symmTruncatedContagionMatrix G T s i i = 0 := by
  rw [symmTruncatedContagionMatrix_apply, truncatedContagionEntry_self]

/-- Coordinate evaluation of `truncatedContagionEmbedding`. -/
@[simp]
theorem truncatedContagionEmbedding_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i j : V) :
    truncatedContagionEmbedding G T s i j = (truncatedContagionEntry G T s i j : ℝ) := by rfl

/-- Algorithm 2 bounded-step evaluator: runs WTM up to step `s`, returning the earliest
activation time `≤ s` if `i ∈ wtmActiveSet G T S s` and `2 * s` otherwise. -/
noncomputable def wtmBoundedActivationTime {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (s : ℕ) (i : V) : ℕ := by
  classical
  exact if h : i ∈ wtmActiveSet G T S s then
    Nat.find (⟨s, h⟩ : ∃ t, i ∈ wtmActiveSet G T S t)
  else 2 * s

/-- When `i ∈ wtmActiveSet G T S s`, `wtmBoundedActivationTime G T S s i` is characterized as
the unique earliest step `t` at which `i` is active. -/
theorem wtmBoundedActivationTime_eq_iff_of_mem {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (s : ℕ) {i : V} (h : i ∈ wtmActiveSet G T S s) (t : ℕ) :
    wtmBoundedActivationTime G T S s i = t ↔
      i ∈ wtmActiveSet G T S t ∧ ∀ k < t, i ∉ wtmActiveSet G T S k := by
  classical
  dsimp only [wtmBoundedActivationTime]
  split_ifs
  exact Nat.find_eq_iff ⟨s, h⟩

/-- When `i ∉ wtmActiveSet G T S s`, `wtmBoundedActivationTime` returns the sentinel `2 * s`. -/
theorem wtmBoundedActivationTime_eq_of_notMem {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (s : ℕ) {i : V} (h : i ∉ wtmActiveSet G T S s) :
    wtmBoundedActivationTime G T S s i = 2 * s := by
  classical
  dsimp only [wtmBoundedActivationTime]
  split_ifs
  rfl

/-- **Algorithm 2 equivalence**: the truncated contagion entry defined by Equation (1) coincides
with the bounded-step evaluator `wtmBoundedActivationTime`. -/
theorem truncatedContagionEntry_eq_wtmBoundedActivationTime {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : ℝ) (s : ℕ) (i j : V) :
    truncatedContagionEntry G T s i j = wtmBoundedActivationTime G T (clusterSeed G j) s i := by
  rw [truncatedContagionEntry_def]
  by_cases hmem : i ∈ wtmActiveSet G T (clusterSeed G j) s
  · have hle : wtmActivationTime G T (clusterSeed G j) i ≤ (s : ℕ∞) :=
      wtmActivationTime_le_coe_iff.mpr hmem
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot)]
    set n := wtmBoundedActivationTime G T (clusterSeed G j) s i
    have hspec := (wtmBoundedActivationTime_eq_iff_of_mem G T (clusterSeed G j) s hmem n).mp rfl
    have hact : wtmActivationTime G T (clusterSeed G j) i = (n : ℕ∞) :=
      wtmActivationTime_eq_coe_iff.mpr hspec
    rw [hact, ENat.toNat_natCast]
  · have hnot : ¬ (wtmActivationTime G T (clusterSeed G j) i ≤ (s : ℕ∞)) := by
      rwa [wtmActivationTime_le_coe_iff]
    rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle hnot),
      wtmBoundedActivationTime_eq_of_notMem G T (clusterSeed G j) s hmem]

/-- **Full-map recovery at `s = N`**: for `0 ≤ T`, the truncated contagion entry at
`Fintype.card V` equals the full contagion entry. -/
theorem truncatedContagionEntry_card_eq_full {V : Type*} [Fintype V] (G : SimpleGraph V) {T : ℝ}
    (hT : 0 ≤ T) (i j : V) :
    truncatedContagionEntry G T (Fintype.card V) i j = fullContagionEntry G T i j := by
  by_cases htop : wtmActivationTime G T (clusterSeed G j) i = ⊤
  · have hgt : ((Fintype.card V : ℕ) : ℕ∞) < wtmActivationTime G T (clusterSeed G j) i := by
      rw [htop]; exact ENat.natCast_lt_top _
    rw [truncatedContagionEntry_eq_two_mul_of_gt hgt,
      fullContagionEntry_eq_two_mul_card_of_eq_top htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    have hle_sub := wtmActivationTime_le_card_sub_one G hT (clusterSeed G j) i htop
    rw [← hn, Nat.cast_le] at hle_sub
    rw [truncatedContagionEntry_eq_of_eq_coe hn.symm (hle_sub.trans (Nat.sub_le _ 1)),
      fullContagionEntry_eq_of_eq_coe hn.symm]

/-- For `0 ≤ T`, `truncatedContagionMatrix G T (Fintype.card V) = fullContagionMatrix G T`. -/
theorem truncatedContagionMatrix_card_eq_full {V : Type*} [Fintype V] (G : SimpleGraph V) {T : ℝ}
    (hT : 0 ≤ T) : truncatedContagionMatrix G T (Fintype.card V) = fullContagionMatrix G T := by
  ext i j; exact truncatedContagionEntry_card_eq_full G hT i j

/-- For `0 ≤ T`, `symmTruncatedContagionMatrix` at `s = N` equals `symmFullContagionMatrix`. -/
theorem symmTruncatedContagionMatrix_card_eq_full {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T : ℝ} (hT : 0 ≤ T) :
    symmTruncatedContagionMatrix G T (Fintype.card V) = symmFullContagionMatrix G T := by
  ext i j
  rw [symmTruncatedContagionMatrix_apply, symmFullContagionMatrix_apply,
    truncatedContagionEntry_card_eq_full G hT i j, truncatedContagionEntry_card_eq_full G hT j i]

/-- For `0 ≤ T`, `truncatedContagionEmbedding` at `s = N` equals `fullContagionEmbedding`. -/
theorem truncatedContagionEmbedding_card_eq_full {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T : ℝ} (hT : 0 ≤ T) :
    truncatedContagionEmbedding G T (Fintype.card V) = fullContagionEmbedding G T := by
  ext i j
  simp only [truncatedContagionEmbedding_apply, fullContagionEmbedding_apply,
    truncatedContagionEntry_card_eq_full G hT]

/-- If the WTM seeded at `clusterSeed G j` reaches a steady state by `s₀ ≤ s` and `i` activates,
its truncated entry at `s` agrees with its full contagion entry. -/
theorem truncatedContagionEntry_eq_full_of_steadyState {V : Type*} [Fintype V] {G : SimpleGraph V}
    {T : ℝ} {s₀ s : ℕ} {i j : V}
    (hsteady : wtmStep G T (wtmActiveSet G T (clusterSeed G j) s₀) =
      wtmActiveSet G T (clusterSeed G j) s₀)
    (hs : s₀ ≤ s) (hne : wtmActivationTime G T (clusterSeed G j) i ≠ ⊤) :
    truncatedContagionEntry G T s i j = fullContagionEntry G T i j := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  have hi_n : i ∈ wtmActiveSet G T (clusterSeed G j) n :=
    wtmActivationTime_le_coe_iff.mp hn.symm.le
  have hi_s₀ : i ∈ wtmActiveSet G T (clusterSeed G j) s₀ := by
    rcases le_or_gt n s₀ with hle | hgt
    · exact wtmActiveSet_mono G T (clusterSeed G j) hle hi_n
    · rwa [← wtmActiveSet_eq_of_wtmStep_eq hsteady (Nat.le_of_lt hgt)]
  have hle_s : wtmActivationTime G T (clusterSeed G j) i ≤ (s : ℕ∞) :=
    wtmActivationTime_le_coe_iff.mpr (wtmActiveSet_mono G T (clusterSeed G j) hs hi_s₀)
  rw [← hn, Nat.cast_le] at hle_s
  rw [truncatedContagionEntry_eq_of_eq_coe hn.symm hle_s, fullContagionEntry_eq_of_eq_coe hn.symm]

/-- If every cluster-seeded contagion reaches a global cascade by `s₀ ≤ s`, then
`truncatedContagionMatrix G T s = fullContagionMatrix G T`. -/
theorem truncatedContagionMatrix_eq_full_of_globalCascade {V : Type*} [Fintype V]
    {G : SimpleGraph V} {T : ℝ} {s₀ s : ℕ}
    (hgc : ∀ j : V, wtmActiveSet G T (clusterSeed G j) s₀ = Finset.univ) (hs : s₀ ≤ s) :
    truncatedContagionMatrix G T s = fullContagionMatrix G T := by
  ext i j
  have hsteady : wtmStep G T (wtmActiveSet G T (clusterSeed G j) s₀) =
      wtmActiveSet G T (clusterSeed G j) s₀ := by rw [hgc j, wtmStep_univ]
  have hne : wtmActivationTime G T (clusterSeed G j) i ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top s₀)
      (wtmActivationTime_le_coe_iff.mpr (by rw [hgc j]; exact Finset.mem_univ i))
  exact truncatedContagionEntry_eq_full_of_steadyState hsteady hs hne

end TruncatedContagionMaps

/-! ### 4. Premetric, semimetric, triangle inequality, and ring-lattice distances -/

section PremetricSemimetricAndRingLattice

/-- Real-valued symmetric distance function induced by `symmTruncatedContagionMatrix`. -/
noncomputable def symmTruncatedContagionDist {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i j : V) : ℝ := (symmTruncatedContagionMatrix G T s i j : ℝ)

/-- Real-valued symmetric distance function induced by `symmFullContagionMatrix`. -/
noncomputable def symmFullContagionDist {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (i j : V) : ℝ := (symmFullContagionMatrix G T i j : ℝ)

/-- Definitional unfolding of `symmTruncatedContagionDist`. -/
theorem symmTruncatedContagionDist_def {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i j : V) :
    symmTruncatedContagionDist G T s i j = (symmTruncatedContagionMatrix G T s i j : ℝ) := by rfl

/-- Definitional unfolding of `symmFullContagionDist`. -/
theorem symmFullContagionDist_def {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (i j : V) : symmFullContagionDist G T i j = (symmFullContagionMatrix G T i j : ℝ) := by rfl

/-- Nonnegativity of `symmTruncatedContagionDist`. -/
theorem symmTruncatedContagionDist_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i j : V) : 0 ≤ symmTruncatedContagionDist G T s i j := Nat.cast_nonneg _

/-- Diagonal vanishing of `symmTruncatedContagionDist`. -/
@[simp, grind =]
theorem symmTruncatedContagionDist_self {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i : V) : symmTruncatedContagionDist G T s i i = 0 := by
  simp [symmTruncatedContagionDist_def]

/-- Symmetry of `symmTruncatedContagionDist`. -/
theorem symmTruncatedContagionDist_comm {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i j : V) :
    symmTruncatedContagionDist G T s i j = symmTruncatedContagionDist G T s j i := by
  simp only [symmTruncatedContagionDist_def, symmTruncatedContagionMatrix_comm]

/-- A function `d : V → V → ℝ` is a **symmetric premetric** if it is nonnegative, vanishes on the
diagonal, and is symmetric (without requiring positivity off the diagonal). -/
def IsSymmetricPremetric {V : Type*} (d : V → V → ℝ) : Prop :=
  (∀ i j, 0 ≤ d i j) ∧ (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i)

/-- Equational unfolding of `IsSymmetricPremetric`. -/
theorem isSymmetricPremetric_def {V : Type*} (d : V → V → ℝ) :
    IsSymmetricPremetric d =
      ((∀ i j, 0 ≤ d i j) ∧ (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i)) := by rfl

/-- Logical characterization of `IsSymmetricPremetric`. -/
@[simp, grind =]
theorem isSymmetricPremetric_iff {V : Type*} {d : V → V → ℝ} :
    IsSymmetricPremetric d ↔ (∀ i j, 0 ≤ d i j) ∧ (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) := by
  rfl

/-- `symmTruncatedContagionDist` is always a symmetric premetric. -/
theorem isSymmetricPremetric_symmTruncatedContagionDist {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : ℝ) (s : ℕ) :
    IsSymmetricPremetric (symmTruncatedContagionDist G T s) :=
  ⟨symmTruncatedContagionDist_nonneg G T s, symmTruncatedContagionDist_self G T s,
    symmTruncatedContagionDist_comm G T s⟩

/-- `symmFullContagionDist` is always a symmetric premetric. -/
theorem isSymmetricPremetric_symmFullContagionDist {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : ℝ) : IsSymmetricPremetric (symmFullContagionDist G T) :=
  ⟨fun _ _ ↦ Nat.cast_nonneg _, fun i ↦ by simp [symmFullContagionDist_def],
    fun i j ↦ by simp only [symmFullContagionDist_def, symmFullContagionMatrix_comm]⟩

private lemma symmTruncatedContagionDist_eq_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : ℝ) {s : ℕ} (hs : 0 < s) {i j : V} :
    symmTruncatedContagionDist G T s i j = 0 ↔ i = j ∨ G.Adj i j := by
  rw [symmTruncatedContagionDist_def, Nat.cast_eq_zero, symmTruncatedContagionMatrix_apply,
    Nat.add_eq_zero_iff, truncatedContagionEntry_eq_zero_iff T hs,
    truncatedContagionEntry_eq_zero_iff T hs, eq_comm, G.adj_comm, and_self]

private lemma symmTruncatedContagionDist_eq_zero_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : ℝ) (s : ℕ) {i j : V} (h : G.Adj i j) : symmTruncatedContagionDist G T s i j = 0 := by
  rw [symmTruncatedContagionDist_def, symmTruncatedContagionMatrix_apply,
    truncatedContagionEntry_of_adj T s h, truncatedContagionEntry_of_adj T s h.symm]; simp

/-- For `0 ≤ T` and `0 < s`, `symmTruncatedContagionDist G T s` is a semimetric (vanishing
exclusively on the diagonal) if and only if `G = ⊥` is edgeless. -/
theorem isSemimetric_symmTruncatedContagionDist_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T : ℝ} (_ : 0 ≤ T) {s : ℕ} (hs : 0 < s) :
    Metric.IsSemimetric (symmTruncatedContagionDist G T s) ↔ G = ⊥ := by
  rw [Metric.isSemimetric_iff]
  refine ⟨fun ⟨_, hzero, _⟩ ↦ ?_, fun hbot ↦ ?_⟩
  · ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
    exact hadj.ne ((hzero u v).mp (symmTruncatedContagionDist_eq_zero_of_adj T s hadj))
  · subst hbot
    refine ⟨symmTruncatedContagionDist_nonneg _ T s, fun i j ↦ ?_,
      symmTruncatedContagionDist_comm _ T s⟩
    rw [symmTruncatedContagionDist_eq_zero_iff T hs]; simp

/-- **Cluster-graph characterization of the triangle inequality**: for `0 ≤ T` and `0 < s`,
`symmTruncatedContagionDist G T s` satisfies the triangle inequality iff `G` is a cluster graph. -/
theorem symmTruncatedContagionDist_triangle_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 0 < s) :
    (∀ i j k, symmTruncatedContagionDist G T s i k ≤
      symmTruncatedContagionDist G T s i j + symmTruncatedContagionDist G T s j k) ↔
      ∀ u v w, G.Adj u v → G.Adj v w → u = w ∨ G.Adj u w := by
  refine ⟨fun htri u v w huv hvw ↦ ?_, fun hclus i j k ↦ ?_⟩
  · have h1 := htri u v w
    rw [symmTruncatedContagionDist_eq_zero_of_adj T s huv,
      symmTruncatedContagionDist_eq_zero_of_adj T s hvw, add_zero] at h1
    exact (symmTruncatedContagionDist_eq_zero_iff T hs).mp
      (le_antisymm h1 (symmTruncatedContagionDist_nonneg G T s u w))
  · classical
    have hstep : ∀ q : V, wtmStep G T (clusterSeed G q) = clusterSeed G q := by
      intro q; ext x; rw [mem_wtmStep_iff]
      refine ⟨fun hx ↦ hx.elim id fun hact ↦ ?_, Or.inl⟩
      by_contra hnot
      have hcnt0 : activeNeighborCount G (clusterSeed G q) x = 0 := by
        by_contra hpos
        obtain ⟨y, hy, hadj⟩ := activeNeighborCount_pos_iff.mp (Nat.pos_of_ne_zero hpos)
        rw [mem_clusterSeed_iff] at hy
        rcases hy with rfl | hqy
        · exact hnot (mem_clusterSeed_iff.mpr (Or.inr hadj.symm))
        · rcases hclus q y x hqy hadj.symm with rfl | hqx
          · exact hnot (self_mem_clusterSeed G q)
          · exact hnot (mem_clusterSeed_iff.mpr (Or.inr hqx))
      have hmul := (activatesAt_iff_mul_lt hT).mp hact
      rw [hcnt0, Nat.cast_zero] at hmul
      linarith [mul_nonneg hT (Nat.cast_nonneg ((G.neighborSet x).ncard))]
    have hval : ∀ a b : V, symmTruncatedContagionDist G T s a b =
        if a = b ∨ G.Adj a b then 0 else ((2 * s + 2 * s : ℕ) : ℝ) := by
      intro a b; split_ifs with h
      · exact (symmTruncatedContagionDist_eq_zero_iff T hs).mpr h
      · have hab : a ∉ clusterSeed G b := by
          rw [mem_clusterSeed_iff, not_or]
          exact ⟨fun h' ↦ h (Or.inl h'), fun h' ↦ h (Or.inr h'.symm)⟩
        have hba : b ∉ clusterSeed G a := by
          rw [mem_clusterSeed_iff, not_or]
          exact ⟨fun h' ↦ h (Or.inl h'.symm), fun h' ↦ h (Or.inr h')⟩
        have hstep' : ∀ q : V, wtmStep G T (wtmActiveSet G T (clusterSeed G q) 0) =
            wtmActiveSet G T (clusterSeed G q) 0 := fun q ↦ by rw [wtmActiveSet_zero]; exact hstep q
        have htop1 : wtmActivationTime G T (clusterSeed G b) a = ⊤ :=
          wtmActivationTime_eq_top_iff.mpr fun t ht ↦ by
            rw [wtmActiveSet_eq_of_wtmStep_eq (hstep' b) (Nat.zero_le t), wtmActiveSet_zero] at ht
            exact hab ht
        have htop2 : wtmActivationTime G T (clusterSeed G a) b = ⊤ :=
          wtmActivationTime_eq_top_iff.mpr fun t ht ↦ by
            rw [wtmActiveSet_eq_of_wtmStep_eq (hstep' a) (Nat.zero_le t), wtmActiveSet_zero] at ht
            exact hba ht
        rw [symmTruncatedContagionDist_def, symmTruncatedContagionMatrix_apply,
          truncatedContagionEntry_eq_two_mul_of_gt (htop1 ▸ ENat.natCast_lt_top s),
          truncatedContagionEntry_eq_two_mul_of_gt (htop2 ▸ ENat.natCast_lt_top s)]
    by_cases hik : i = k ∨ G.Adj i k
    · simp only [hval i k, hik, ↓reduceIte]
      exact add_nonneg (symmTruncatedContagionDist_nonneg G T s i j)
        (symmTruncatedContagionDist_nonneg G T s j k)
    · have hnot_both : ¬ ((i = j ∨ G.Adj i j) ∧ (j = k ∨ G.Adj j k)) := by
        rintro ⟨hij, hjk⟩; apply hik
        rcases hij with rfl | hij <;> rcases hjk with rfl | hjk
        · exact Or.inl rfl
        · exact Or.inr hjk
        · exact Or.inr hij
        · exact hclus i j k hij hjk
      rw [hval i k, ite_eq_right_iff.mpr fun h ↦ absurd h hik]
      by_cases hij : i = j ∨ G.Adj i j
      · have hjk : ¬ (j = k ∨ G.Adj j k) := fun h ↦ hnot_both ⟨hij, h⟩
        rw [hval j k, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
        linarith [symmTruncatedContagionDist_nonneg G T s i j]
      · rw [hval i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        linarith [symmTruncatedContagionDist_nonneg G T s j k]

/-- On `ringLattice 50 1`, `symmTruncatedContagionDist` is not a semimetric. -/
theorem not_isSemimetric_symmTruncatedContagionDist_ringLattice_fifty (T : ℝ) (s : ℕ) :
    ¬ Metric.IsSemimetric (symmTruncatedContagionDist (ringLattice 50 1) T s) := by
  intro hsem
  have hadj : (ringLattice 50 1).Adj 0 1 := by rw [ringLattice_adj, cyclicDist_def]; decide
  exact absurd (hsem.eq_of_eq_zero (symmTruncatedContagionDist_eq_zero_of_adj T s hadj))
    (by decide)

/-- On `ringLattice 50 1`, `symmTruncatedContagionDist` fails the triangle inequality on
`(0, 1, 2)` for every `0 ≤ T` and `0 < s`. -/
theorem not_triangle_symmTruncatedContagionDist_ringLattice_fifty {T : ℝ} (_ : 0 ≤ T) {s : ℕ}
    (hs : 0 < s) :
    symmTruncatedContagionDist (ringLattice 50 1) T s 0 1 +
        symmTruncatedContagionDist (ringLattice 50 1) T s 1 2 <
      symmTruncatedContagionDist (ringLattice 50 1) T s 0 2 := by
  have h01 : (ringLattice 50 1).Adj 0 1 := by rw [ringLattice_adj, cyclicDist_def]; decide
  have h12 : (ringLattice 50 1).Adj 1 2 := by rw [ringLattice_adj, cyclicDist_def]; decide
  have h02 : ¬ ((0 : Fin 50) = 2 ∨ (ringLattice 50 1).Adj 0 2) := by
    rw [ringLattice_adj, cyclicDist_def]; decide
  rw [symmTruncatedContagionDist_eq_zero_of_adj T s h01,
    symmTruncatedContagionDist_eq_zero_of_adj T s h12, add_zero]
  have hne0 : symmTruncatedContagionDist (ringLattice 50 1) T s 0 2 ≠ 0 := by
    rwa [ne_eq, symmTruncatedContagionDist_eq_zero_iff T hs]
  exact lt_of_le_of_ne (symmTruncatedContagionDist_nonneg _ T s 0 2) hne0.symm

/-- At `s = N`, `symmTruncatedContagionDist` coincides with `symmFullContagionDist`. -/
theorem symmTruncatedContagionDist_card_eq_full {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T : ℝ} (hT : 0 ≤ T) :
    symmTruncatedContagionDist G T (Fintype.card V) = symmFullContagionDist G T := by
  ext i j
  simp only [symmTruncatedContagionDist_def, symmFullContagionDist_def,
    symmTruncatedContagionMatrix_card_eq_full G hT]

/-- Induced `PseudoMetricSpace V` obtained by pulling back the Euclidean metric along
`truncatedContagionEmbedding G T s` (registered as a `def`, not a global instance). -/
@[instance_reducible]
noncomputable def truncatedContagionPseudoMetric {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : ℝ) (s : ℕ) : PseudoMetricSpace V :=
  PseudoMetricSpace.induced (truncatedContagionEmbedding G T s) inferInstance

/-- Distance in `truncatedContagionPseudoMetric` equals Euclidean embedding distance. -/
theorem dist_truncatedContagionPseudoMetric {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s : ℕ) (i j : V) :
    @dist V (truncatedContagionPseudoMetric G T s).toDist i j =
      dist (truncatedContagionEmbedding G T s i) (truncatedContagionEmbedding G T s j) := by rfl

private lemma fin_val_one_of_lt {N : ℕ} [NeZero N] (hN : 1 < N) : (1 : Fin N).val = 1 := by
  simp [Nat.mod_eq_of_lt hN]

private lemma ringLattice_one_adj_sub_one {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    have : NeZero N := ⟨by omega⟩
    (ringLattice N 1).Adj i (i - 1) := by
  have : NeZero N := ⟨by omega⟩
  have h1_val : (1 : Fin N).val = 1 := fin_val_one_of_lt (by omega)
  have h1_ne : (1 : Fin N) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [h1_val, Fin.val_zero] at hv; omega
  rw [ringLattice_adj]
  refine ⟨fun h ↦ h1_ne ?_, ?_⟩
  · have h' := (congrArg (i - ·) h).symm; rwa [sub_sub_cancel, sub_self] at h'
  · rw [cyclicDist_eq_cyclicDist_sub_zero, sub_sub_cancel, cyclicDist_def]
    exact (min_le_left _ _).trans (by rw [sub_zero, h1_val])

private lemma ringLattice_one_adj_add_one {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    have : NeZero N := ⟨by omega⟩
    (ringLattice N 1).Adj i (i + 1) := by
  have : NeZero N := ⟨by omega⟩
  have h1_val : (1 : Fin N).val = 1 := fin_val_one_of_lt (by omega)
  have h1_ne : (1 : Fin N) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [h1_val, Fin.val_zero] at hv; omega
  rw [ringLattice_adj]
  refine ⟨fun h ↦ h1_ne ?_, ?_⟩
  · have h' := congrArg (· - i) h.symm; rwa [add_sub_cancel_left, sub_self] at h'
  · rw [cyclicDist_comm, cyclicDist_eq_cyclicDist_sub_zero, add_sub_cancel_left, cyclicDist_def]
    exact (min_le_left _ _).trans (by rw [sub_zero, h1_val])

/-- **Exact contagion wavefront on `ringLattice N 1`**: for `3 ≤ N` and `0 ≤ T < 1 / 2`, at step
`t` from `clusterSeed (ringLattice N 1) j`, active vertices are those with `cyclicDist i j ≤ t + 1`.
-/
theorem wtmActiveSet_ringLattice_one {N : ℕ} (hN : 3 ≤ N) {T : ℝ} (hT₀ : 0 ≤ T)
    (hT₁ : T < 1 / 2) (j : Fin N) (t : ℕ) :
    wtmActiveSet (ringLattice N 1) T (clusterSeed (ringLattice N 1) j) t =
      Finset.univ.filter (fun i : Fin N ↦ cyclicDist i j ≤ t + 1) := by
  have : NeZero N := ⟨by omega⟩
  induction t with
  | zero =>
    ext i
    simp only [wtmActiveSet_zero, mem_clusterSeed_ringLattice_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, zero_add]
  | succ t ih =>
    rw [wtmActiveSet_succ, ih]; ext i
    simp only [mem_wtmStep_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases le_or_gt (cyclicDist i j) (t + 1) with hle | hgt
    · exact ⟨fun _ ↦ Nat.le_succ_of_le hle, fun _ ↦ Or.inl hle⟩
    · refine ⟨?_, fun hle_succ ↦ Or.inr ?_⟩
      · rintro (hle | hact)
        · omega
        · have hmul := (activatesAt_iff_mul_lt hT₀).mp hact
          have hpos : 0 < activeNeighborCount (ringLattice N 1)
              (Finset.univ.filter (fun m : Fin N ↦ cyclicDist m j ≤ t + 1)) i := by
            have h0 : 0 ≤ T * (((ringLattice N 1).neighborSet i).ncard : ℝ) :=
              mul_nonneg hT₀ (Nat.cast_nonneg _)
            exact Nat.cast_pos.mp (lt_of_le_of_lt h0 hmul)
          obtain ⟨m, hm, hadj⟩ := activeNeighborCount_pos_iff.mp hpos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rw [ringLattice_adj] at hadj
          exact (cyclicDist_triangle i m j).trans (by omega)
      · have hcyc : cyclicDist i j = t + 2 := by omega
        have h1_val : (1 : Fin N).val = 1 := fin_val_one_of_lt (by omega)
        have hnb : ∃ m ∈ Finset.univ.filter (fun m : Fin N ↦ cyclicDist m j ≤ t + 1),
            (ringLattice N 1).Adj i m := by
          rcases le_total (i - j).val (j - i).val with hij | hji
          · have hij_eq : (i - j).val = t + 2 := by
              rw [cyclicDist_def, min_eq_left hij] at hcyc; exact hcyc
            refine ⟨i - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              ringLattice_one_adj_sub_one hN i⟩
            have hsub : (i - 1 - j).val = t + 1 := by
              rw [sub_right_comm i 1 j,
                Fin.sub_val_of_le (by omega : (1 : Fin N).val ≤ (i - j).val), hij_eq, h1_val]; omega
            rw [cyclicDist_def]; exact (min_le_left _ _).trans (by omega)
          · have hji_eq : (j - i).val = t + 2 := by
              rw [cyclicDist_def, min_eq_right hji] at hcyc; exact hcyc
            refine ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              ringLattice_one_adj_add_one hN i⟩
            have hsub : (j - (i + 1)).val = t + 1 := by
              rw [sub_add_eq_sub_sub j i 1,
                Fin.sub_val_of_le (by omega : (1 : Fin N).val ≤ (j - i).val), hji_eq, h1_val]; omega
            rw [cyclicDist_def]; exact (min_le_right _ _).trans (by omega)
        have hcnt : 1 ≤ activeNeighborCount (ringLattice N 1)
            (Finset.univ.filter (fun m : Fin N ↦ cyclicDist m j ≤ t + 1)) i :=
          activeNeighborCount_pos_iff.mpr hnb
        have hdeg : ((ringLattice N 1).neighborSet i).ncard = 2 := by
          rw [SimpleGraph.ncard_neighborSet]; exact degree_ringLattice (by omega : 2 * 1 < N) i
        rw [activatesAt_iff_mul_lt hT₀, hdeg, Nat.cast_ofNat]
        have hcntR : (1 : ℝ) ≤ (activeNeighborCount (ringLattice N 1)
            (Finset.univ.filter (fun m : Fin N ↦ cyclicDist m j ≤ t + 1)) i : ℝ) := by
          exact_mod_cast hcnt
        linarith

/-- **Exact activation time on `ringLattice N 1`**: for `3 ≤ N` and `0 ≤ T < 1 / 2`, node `i`
activates from `clusterSeed (ringLattice N 1) j` at time `cyclicDist i j - 1`. -/
theorem wtmActivationTime_ringLattice_one {N : ℕ} (hN : 3 ≤ N) {T : ℝ} (hT₀ : 0 ≤ T)
    (hT₁ : T < 1 / 2) (i j : Fin N) :
    wtmActivationTime (ringLattice N 1) T (clusterSeed (ringLattice N 1) j) i =
      ((cyclicDist i j - 1 : ℕ) : ℕ∞) := by
  rw [wtmActivationTime_eq_coe_iff]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · simp [wtmActiveSet_ringLattice_one hN hT₀ hT₁ j (cyclicDist i j - 1)]; omega
  · simp [wtmActiveSet_ringLattice_one hN hT₀ hT₁ j k]; omega

private lemma truncatedContagionEntry_ringLattice_six {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1 / 2)
    {s : ℕ} (hs : 2 ≤ s) (i j : Fin 6) :
    truncatedContagionEntry (ringLattice 6 1) T s i j = cyclicDist i j - 1 := by
  have hact := wtmActivationTime_ringLattice_one (by omega : 3 ≤ 6) hT₀ hT₁ i j
  have h2 := two_mul_cyclicDist_le i j
  exact truncatedContagionEntry_eq_of_eq_coe hact (by omega)

private def ringSixContagionSq (i j : Fin 6) : ℤ :=
  ∑ k : Fin 6, (((cyclicDist i k - 1 : ℕ) : ℤ) - ((cyclicDist j k - 1 : ℕ) : ℤ)) ^ 2

private lemma dist_truncatedContagionEmbedding_ringLattice_six_eq {T : ℝ} (hT₀ : 0 ≤ T)
    (hT₁ : T < 1 / 2) {s : ℕ} (hs : 2 ≤ s) (i j : Fin 6) :
    dist (truncatedContagionEmbedding (ringLattice 6 1) T s i)
      (truncatedContagionEmbedding (ringLattice 6 1) T s j) =
        Real.sqrt (ringSixContagionSq i j : ℝ) := by
  rw [PiLp.dist_eq_of_L2]; congr 1
  simp only [truncatedContagionEmbedding_apply,
    truncatedContagionEntry_ringLattice_six hT₀ hT₁ hs, Real.dist_eq, sq_abs, ringSixContagionSq]
  push_cast; rfl

private lemma ringSixContagionSq_of_cyclicDist_one :
    ∀ i j : Fin 6, cyclicDist i j = 1 → ringSixContagionSq i j = 4 := by
  simp only [ringSixContagionSq, cyclicDist_def]; decide

private lemma ringSixContagionSq_of_cyclicDist_two :
    ∀ i j : Fin 6, cyclicDist i j = 2 → ringSixContagionSq i j = 10 := by
  simp only [ringSixContagionSq, cyclicDist_def]; decide

private lemma ringSixContagionSq_of_cyclicDist_three :
    ∀ i j : Fin 6, cyclicDist i j = 3 → ringSixContagionSq i j = 12 := by
  simp only [ringSixContagionSq, cyclicDist_def]; decide

/-- On `ringLattice 6 1` (`0 ≤ T < 1 / 2`, `2 ≤ s`), adjacent nodes (`cyclicDist i j = 1`) have
Euclidean contagion-embedding distance `2`. -/
theorem dist_truncatedContagionEmbedding_ringLattice_six_of_cyclicDist_one {T : ℝ} (hT₀ : 0 ≤ T)
    (hT₁ : T < 1 / 2) {s : ℕ} (hs : 2 ≤ s) {i j : Fin 6} (hd : cyclicDist i j = 1) :
    dist (truncatedContagionEmbedding (ringLattice 6 1) T s i)
      (truncatedContagionEmbedding (ringLattice 6 1) T s j) = 2 := by
  rw [dist_truncatedContagionEmbedding_ringLattice_six_eq hT₀ hT₁ hs i j,
    ringSixContagionSq_of_cyclicDist_one i j hd]
  rw [show ((4 : ℤ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- On `ringLattice 6 1` (`0 ≤ T < 1 / 2`, `2 ≤ s`), nodes at cyclic distance `2` have Euclidean
contagion-embedding distance `Real.sqrt 10`. -/
theorem dist_truncatedContagionEmbedding_ringLattice_six_of_cyclicDist_two {T : ℝ} (hT₀ : 0 ≤ T)
    (hT₁ : T < 1 / 2) {s : ℕ} (hs : 2 ≤ s) {i j : Fin 6} (hd : cyclicDist i j = 2) :
    dist (truncatedContagionEmbedding (ringLattice 6 1) T s i)
      (truncatedContagionEmbedding (ringLattice 6 1) T s j) = Real.sqrt 10 := by
  rw [dist_truncatedContagionEmbedding_ringLattice_six_eq hT₀ hT₁ hs i j,
    ringSixContagionSq_of_cyclicDist_two i j hd]
  norm_num

/-- On `ringLattice 6 1` (`0 ≤ T < 1 / 2`, `2 ≤ s`), antipodal nodes (`cyclicDist i j = 3`) have
Euclidean contagion-embedding distance `Real.sqrt 12`. -/
theorem dist_truncatedContagionEmbedding_ringLattice_six_of_cyclicDist_three {T : ℝ} (hT₀ : 0 ≤ T)
    (hT₁ : T < 1 / 2) {s : ℕ} (hs : 2 ≤ s) {i j : Fin 6} (hd : cyclicDist i j = 3) :
    dist (truncatedContagionEmbedding (ringLattice 6 1) T s i)
      (truncatedContagionEmbedding (ringLattice 6 1) T s j) = Real.sqrt 12 := by
  rw [dist_truncatedContagionEmbedding_ringLattice_six_eq hT₀ hT₁ hs i j,
    ringSixContagionSq_of_cyclicDist_three i j hd]
  norm_num

end PremetricSemimetricAndRingLattice

end Papers.arxiv_2203_01720
