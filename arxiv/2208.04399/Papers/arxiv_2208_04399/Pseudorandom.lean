module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Michael Tait, Vu
   Thi Huong Thu, "Geometric structures in pseudo-random graphs", arXiv:2208.04399,
   https://arxiv.org/abs/2208.04399, DOI: https://doi.org/10.4153/s0008414x24000245. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Jumbled
public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander

/-!
# Pseudo-Random `(n, d, λ)`-Graphs and Directed Spectral Expansion Bridges

This module defines `(n, d, λ)`-graphs (`IsNdlGraph`) without connectedness assumptions, proves
top-eigenvalue and degree bounds for `d`-regular and `(n, d, λ)`-graphs, and establishes the
exact equivalence between `IsNdlGraph G n d lam` and directed singular-value expansion
`Digraph.IsSpectralExpander G.toDigraph d lam` alongside spectral bridges to
`SimpleGraph.IsSpectralExpander`.

## Main declarations

* `Papers.arxiv_2208_04399.IsNdlGraph`, `isNdlGraph_def`, `isNdlGraph_iff`,
  `IsNdlGraph.card_eq`, `IsNdlGraph.lam_nonneg`, `IsNdlGraph.isRegularOfDegree`,
  `IsNdlGraph.abs_adjEigenvalues_le`, `IsNdlGraph.mono`, `iso_isNdlGraph_iff`:
  `(n, d, λ)`-graph API.
* `Papers.arxiv_2208_04399.isRegularOfDegree_abs_adjEigenvalues_le`,
  `isRegularOfDegree_adjEigenvalues_zero_eq`, `IsNdlGraph.adjEigenvalues_zero_eq`,
  `IsNdlGraph.degree_lt_card`, `IsNdlGraph.degree_le_card_sub_one`,
  `isNdlGraph_of_isSpectralExpander`, `IsNdlGraph.toDigraph_isSpectralExpander`,
  `isNdlGraph_iff_toDigraph_isSpectralExpander`, `IsNdlGraph.one_le_lam`,
  `IsNdlGraph.one_lt_lam_mul_div`: eigenvalue bounds and spectral expander bridges.
* `Papers.arxiv_2208_04399.isNdlGraph_top`, `not_isNdlGraph_bot_fin_five`:
  complete-graph benchmark and negative non-tautology witness.

## Source correspondence

* `main.tex`:
  * Lines 100–101: `IsNdlGraph`, `IsNdlGraph.toDigraph_isSpectralExpander`.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset SimpleGraph
open scoped Matrix RealInnerProductSpace

/-! ### 1. `(n, d, λ)`-Graphs and Basic API -/

private lemma adjEigenvalues_congr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel G.Adj) :
    @SimpleGraph.adjEigenvalues V _ d₁ G r₁ = @SimpleGraph.adjEigenvalues V _ d₂ G r₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hr : r₁ = r₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd hr; rfl

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (d : ℕ) :
    @SimpleGraph.IsRegularOfDegree V G l₁ d ↔ @SimpleGraph.IsRegularOfDegree V G l₂ d := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _
  subst hl; rfl

private lemma exists_orthonormalBasis_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V),
      ∀ i : Fin (Fintype.card V),
        (G.adjMatrix ℝ).toEuclideanLin (b i) = G.adjEigenvalues i • b i ∧
          G.adjMatrix ℝ *ᵥ (b i).ofLp = G.adjEigenvalues i • (b i).ofLp := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let hH := G.isHermitian_adjMatrix_real
  refine ⟨hH.eigenvectorBasis.reindex e.symm, fun i ↦ ?_⟩
  have heig_val : hH.eigenvalues (e i) = G.adjEigenvalues i := by
    simp [Matrix.IsHermitian.eigenvalues, e, SimpleGraph.adjEigenvalues_def]
  have hmul : G.adjMatrix ℝ *ᵥ ((hH.eigenvectorBasis.reindex e.symm) i).ofLp =
      G.adjEigenvalues i • ((hH.eigenvectorBasis.reindex e.symm) i).ofLp := by
    simpa [OrthonormalBasis.reindex_apply, heig_val] using hH.mulVec_eigenvectorBasis (e i)
  exact ⟨WithLp.ofLp_injective 2 hmul, hmul⟩

private lemma dotProduct_self_eq_norm_sq {V : Type*} [Fintype V] (f : V → ℝ) :
    f ⬝ᵥ f = ‖(WithLp.toLp 2 f : EuclideanSpace ℝ V)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

section PredicateAndAPI

/-- A finite simple graph `G` on `V` is an `(n, d, λ)`-graph if `Fintype.card V = n`, `0 ≤ lam`,
`G` is `d`-regular, and every nontrivial real adjacency eigenvalue `G.adjEigenvalues i` (`0 < i`)
satisfies `|G.adjEigenvalues i| ≤ lam`. -/
def IsNdlGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (n d : ℕ) (lam : ℝ) : Prop := by
  classical
  exact Fintype.card V = n ∧ 0 ≤ lam ∧ G.IsRegularOfDegree d ∧
    ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ lam

/-- Characterization of `IsNdlGraph` under explicit decidability instances. -/
@[simp, grind =]
theorem isNdlGraph_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d : ℕ} {lam : ℝ} :
    IsNdlGraph G n d lam ↔
      Fintype.card V = n ∧ 0 ≤ lam ∧ G.IsRegularOfDegree d ∧
        ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ lam := by
  classical
  simp only [IsNdlGraph, isRegularOfDegree_congr inferInstance _,
    adjEigenvalues_congr inferInstance _ inferInstance _]

/-- Definitional equality for `IsNdlGraph` under explicit decidability instances. -/
theorem isNdlGraph_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n d : ℕ) (lam : ℝ) :
    IsNdlGraph G n d lam =
      (Fintype.card V = n ∧ 0 ≤ lam ∧ G.IsRegularOfDegree d ∧
        ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ lam) :=
  propext isNdlGraph_iff

section Accessors

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ}

/-- The vertex cardinality of an `(n, d, λ)`-graph equals `n`. -/
theorem IsNdlGraph.card_eq (h : IsNdlGraph G n d lam) : Fintype.card V = n := by
  classical exact (isNdlGraph_iff.mp h).1

/-- The spectral bound `lam` of an `(n, d, λ)`-graph is nonnegative. -/
theorem IsNdlGraph.lam_nonneg (h : IsNdlGraph G n d lam) : 0 ≤ lam := by
  classical exact (isNdlGraph_iff.mp h).2.1

/-- An `(n, d, λ)`-graph is `d`-regular. -/
theorem IsNdlGraph.isRegularOfDegree [LocallyFinite G] (h : IsNdlGraph G n d lam) :
    G.IsRegularOfDegree d := by
  classical exact (isRegularOfDegree_congr _ _ d).mpr (isNdlGraph_iff.mp h).2.2.1

/-- Every nontrivial real adjacency eigenvalue (`0 < i`) of an `(n, d, λ)`-graph has absolute value
at most `lam`. -/
theorem IsNdlGraph.abs_adjEigenvalues_le [DecidableEq V] [DecidableRel G.Adj]
    (h : IsNdlGraph G n d lam) {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    |G.adjEigenvalues i| ≤ lam :=
  (isNdlGraph_iff.mp h).2.2.2 i hi

/-- Monotonicity of `IsNdlGraph` in the spectral bound `lam`. -/
theorem IsNdlGraph.mono {lam' : ℝ} (h : IsNdlGraph G n d lam) (hle : lam ≤ lam') :
    IsNdlGraph G n d lam' := by
  classical
  exact isNdlGraph_iff.mpr ⟨h.card_eq, h.lam_nonneg.trans hle, h.isRegularOfDegree,
    fun _ hi ↦ (h.abs_adjEigenvalues_le hi).trans hle⟩

end Accessors

/-- Graph isomorphisms preserve and reflect `IsNdlGraph`. -/
theorem iso_isNdlGraph_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {n d : ℕ} {lam : ℝ} :
    IsNdlGraph G n d lam ↔ IsNdlGraph H n d lam := by
  classical
  rw [isNdlGraph_iff, isNdlGraph_iff]
  have hcard : Fintype.card V = n ↔ Fintype.card W = n := by rw [Fintype.card_congr e.toEquiv]
  have hreg : G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d :=
    ⟨fun h w ↦ by rw [← e.apply_symm_apply w, e.degree_eq]; exact h (e.symm w),
      fun h v ↦ by rw [← e.degree_eq v]; exact h (e v)⟩
  have heig :
      (∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ lam) ↔
        ∀ j : Fin (Fintype.card W), 0 < (j : ℕ) → |H.adjEigenvalues j| ≤ lam := by
    let c := finCongr (Fintype.card_congr e.toEquiv)
    have hfun : G.adjEigenvalues = H.adjEigenvalues ∘ c := e.adjEigenvalues_eq
    refine ⟨fun h j hj ↦ ?_, fun h i hi ↦ ?_⟩
    · have hc : G.adjEigenvalues (c.symm j) = H.adjEigenvalues j := by
        simpa [c] using congrFun hfun (c.symm j)
      exact hc ▸ h (c.symm j) (by simpa [c] using hj)
    · exact congrFun hfun i ▸ h (c i) (by simpa [c] using hi)
  exact and_congr hcard (and_congr_right fun _ ↦ and_congr hreg heig)

end PredicateAndAPI

/-! ### 2. Eigenvalue Bounds, Degree Bounds, and Directed Spectral Expansion Bridges -/

section EigenvaluesAndDegrees

/-- In any finite `d`-regular simple graph `G`, every real adjacency eigenvalue satisfies
`|G.adjEigenvalues i| ≤ d`. -/
theorem isRegularOfDegree_abs_adjEigenvalues_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ (d : ℝ) := by
  have hV : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_adjEigenvalues G
  let v : V → ℝ := (b i).ofLp
  have hv_ne : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (b.orthonormal.ne_zero i)
  obtain ⟨x₀, -, hx₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun x ↦ |v x|) Finset.univ_nonempty
  have hvx₀_pos : 0 < |v x₀| := by
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hv_ne
    exact (abs_pos.mpr hy).trans_le (hx₀_max y (Finset.mem_univ y))
  have hmul : |G.adjEigenvalues i| * |v x₀| ≤ (d : ℝ) * |v x₀| := by
    calc |G.adjEigenvalues i| * |v x₀|
        = |(G.adjEigenvalues i • v) x₀| := by rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      _ = |(G.adjMatrix ℝ *ᵥ v) x₀| := by rw [(hb i).2]
      _ = |∑ y ∈ G.neighborFinset x₀, v y| := by rw [adjMatrix_mulVec_apply]
      _ ≤ ∑ y ∈ G.neighborFinset x₀, |v y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ G.neighborFinset x₀, |v x₀| :=
          Finset.sum_le_sum fun y _ ↦ hx₀_max y (Finset.mem_univ y)
      _ = (d : ℝ) * |v x₀| := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg.degree_eq x₀, nsmul_eq_mul]
  exact le_of_mul_le_mul_right hmul hvx₀_pos

private lemma toEuclideanLin_ones {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (G.adjMatrix ℝ).toEuclideanLin (WithLp.toLp 2 (Function.const V (1 : ℝ))) =
      (d : ℝ) • WithLp.toLp 2 (Function.const V (1 : ℝ)) := by
  apply WithLp.ofLp_injective 2
  ext v; simp [Matrix.toLpLin_apply, hreg.degree_eq v]

/-- In any finite `d`-regular simple graph on a nonempty vertex type, the top real adjacency
eigenvalue `G.adjEigenvalues ⟨0, Fintype.card_pos⟩` equals `d` (without assuming connectedness). -/
theorem isRegularOfDegree_adjEigenvalues_zero_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (d : ℝ) := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  refine le_antisymm ((le_abs_self _).trans (isRegularOfDegree_abs_adjEigenvalues_le hreg i₀)) ?_
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_adjEigenvalues G
  let T := (G.adjMatrix ℝ).toEuclideanLin
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 (Function.const V (1 : ℝ))
  have hones_ne : onesE ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact fun h0 ↦ by simpa [onesE] using congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp v₀) h0
  have hex : ∃ j : Fin (Fintype.card V), ⟪b j, onesE⟫ ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hones_ne
    rw [← b.sum_repr' onesE]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hnone j]
  obtain ⟨j, hj⟩ := hex
  have hmul : G.adjEigenvalues j * ⟪b j, onesE⟫ = (d : ℝ) * ⟪b j, onesE⟫ := by
    calc G.adjEigenvalues j * ⟪b j, onesE⟫
        = ⟪T (b j), onesE⟫ := by rw [(hb j).1, inner_smul_left]; simp
      _ = ⟪b j, T onesE⟫ := hT_symm (b j) onesE
      _ = (d : ℝ) * ⟪b j, onesE⟫ := by rw [toEuclideanLin_ones hreg, inner_smul_right]
  exact (mul_right_cancel₀ hj hmul) ▸ G.adjEigenvalues_antitone (Fin.zero_le j)

/-- In any `(n, d, λ)`-graph on a nonempty vertex type, the top real adjacency eigenvalue equals
`d`. -/
theorem IsNdlGraph.adjEigenvalues_zero_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n d : ℕ} {lam : ℝ}
    (hG : IsNdlGraph G n d lam) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (d : ℝ) :=
  isRegularOfDegree_adjEigenvalues_zero_eq hG.isRegularOfDegree

/-- Every `(n, d, λ)`-graph on a nonempty vertex type satisfies `d < n`. -/
theorem IsNdlGraph.degree_lt_card {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) : d < n := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [← hG.card_eq, ← hG.isRegularOfDegree.degree_eq v₀]
  exact G.degree_lt_card_verts v₀

/-- Every `(n, d, λ)`-graph on a nonempty vertex type satisfies `d ≤ n - 1`. -/
theorem IsNdlGraph.degree_le_card_sub_one {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) : d ≤ n - 1 := by
  have hlt := hG.degree_lt_card; omega

/-- Every undirected `(d, λ)`-spectral expander on `n` vertices is an `(n, d, λ)`-graph. -/
theorem isNdlGraph_of_isSpectralExpander {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} {lam : ℝ} (h : G.IsSpectralExpander d lam) (hn : Fintype.card V = n) :
    IsNdlGraph G n d lam := by
  classical
  exact isNdlGraph_iff.mpr
    ⟨hn, h.nonneg, h.isRegularOfDegree, fun _ hi ↦ h.abs_adjEigenvalues_le hi⟩

/-- Degree regularity of `G.toDigraph` is equivalent to degree regularity of `G`. -/
theorem toDigraph_isRegularOfDegree_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [LocallyFinite G] {d : ℕ} :
    G.toDigraph.IsRegularOfDegree d ↔ G.IsRegularOfDegree d := by
  classical
  have hout : ∀ v : V, G.toDigraph.outDegree v = G.degree v := fun v ↦ by
    rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [G.mem_neighborFinset]
  have hin : ∀ v : V, G.toDigraph.inDegree v = G.degree v := fun v ↦ by
    rw [Digraph.inDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [G.mem_neighborFinset, G.adj_comm]
  simp only [Digraph.isRegularOfDegree_iff, IsRegularOfDegree, hout, hin, and_self]

/-- The adjacency matrix of `G.toDigraph` equals `G.adjMatrix R`. -/
theorem toDigraph_adjMatrix_eq {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] :
    G.toDigraph.adjMatrix R = G.adjMatrix R := by
  classical ext u v; simp [SimpleGraph.adjMatrix_apply]

/-- Every `(n, d, λ)`-graph `G` induces a directed `(d, λ)`-spectral expander `G.toDigraph` in the
sense of `Digraph.IsSpectralExpander` (without assuming `G.Connected`). -/
theorem IsNdlGraph.toDigraph_isSpectralExpander {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) :
    G.toDigraph.IsSpectralExpander d lam := by
  classical
  rw [Digraph.isSpectralExpander_iff_mulVec]
  refine ⟨hG.lam_nonneg, toDigraph_isRegularOfDegree_iff.mpr hG.isRegularOfDegree, fun g hg ↦ ?_⟩
  rw [toDigraph_adjMatrix_eq]
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · by_cases hcard1 : Fintype.card V = 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      obtain ⟨v₀⟩ := hV
      have hg0 : g = 0 := funext fun v ↦ by
        have hsum_eq : ∑ u : V, g u = g v₀ :=
          Finset.sum_eq_single v₀ (fun u _ hu ↦ absurd (Subsingleton.elim u v₀) hu)
            (fun h ↦ absurd (Finset.mem_univ v₀) h)
        rw [Subsingleton.elim v v₀, ← hsum_eq, hg]; rfl
      simp [hg0]
    · have hcard : 1 < Fintype.card V := Nat.lt_of_le_of_ne Fintype.card_pos (Ne.symm hcard1)
      obtain ⟨b, hb⟩ := exists_orthonormalBasis_adjEigenvalues G
      let μ : Fin (Fintype.card V) → ℝ := G.adjEigenvalues
      let T := (G.adjMatrix ℝ).toEuclideanLin
      have hT_symm : T.IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
      let gE : EuclideanSpace ℝ V := WithLp.toLp 2 g
      have hnorm_g : g ⬝ᵥ g = ∑ i : Fin (Fintype.card V), (⟪b i, gE⟫) ^ 2 := by
        rw [dotProduct_self_eq_norm_sq g, ← b.sum_sq_norm_inner_right gE]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
      have hnorm_Ag : (G.adjMatrix ℝ *ᵥ g) ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) =
          ∑ i : Fin (Fintype.card V), (μ i) ^ 2 * (⟪b i, gE⟫) ^ 2 := by
        rw [dotProduct_self_eq_norm_sq (G.adjMatrix ℝ *ᵥ g)]
        change ‖T gE‖ ^ 2 = _
        rw [← b.sum_sq_norm_inner_right (T gE)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinn : ⟪b i, T gE⟫ = μ i * ⟪b i, gE⟫ := by
          rw [← hT_symm (b i) gE, (hb i).1, inner_smul_left]; simp [μ]
        rw [hinn, Real.norm_eq_abs, sq_abs, mul_pow]
      rw [hnorm_Ag, hnorm_g, Finset.mul_sum]
      let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
      let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
      by_cases hμ1 : μ i₁ = (d : ℝ)
      · have hd_le : (d : ℝ) ≤ lam := by
          have h1 := hG.abs_adjEigenvalues_le (i := i₁) (by simp [i₁])
          change |μ i₁| ≤ lam at h1
          rwa [hμ1, abs_of_nonneg (Nat.cast_nonneg d)] at h1
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have habs : |μ i| ≤ lam := by
          by_cases hi0 : (i : ℕ) = 0
          · rw [show i = i₀ from Fin.ext hi0]
            change |G.adjEigenvalues i₀| ≤ lam
            rwa [hG.adjEigenvalues_zero_eq, abs_of_nonneg (Nat.cast_nonneg d)]
          · exact hG.abs_adjEigenvalues_le (Nat.pos_of_ne_zero hi0)
        exact mul_le_mul_of_nonneg_right
          (sq_abs (μ i) ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg _)
      · have hμ0 : μ i₀ = (d : ℝ) := hG.adjEigenvalues_zero_eq
        have hμ1_lt : μ i₁ < (d : ℝ) :=
          lt_of_le_of_ne (hμ0 ▸ G.adjEigenvalues_antitone (Fin.zero_le i₁)) hμ1
        have hne_d : ∀ i : Fin (Fintype.card V), i ≠ i₀ → μ i ≠ (d : ℝ) := fun i hi0 ↦ by
          have hi1 : i₁ ≤ i := Fin.le_def.mpr (Nat.succ_le_of_lt
            (Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)))
          exact ((G.adjEigenvalues_antitone hi1).trans_lt hμ1_lt).ne
        let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 (Function.const V (1 : ℝ))
        have hones_orth : ∀ i : Fin (Fintype.card V), i ≠ i₀ → ⟪b i, onesE⟫ = 0 := fun i hi0 ↦ by
          have h1 : μ i * ⟪b i, onesE⟫ = (d : ℝ) * ⟪b i, onesE⟫ := by
            calc μ i * ⟪b i, onesE⟫
                = ⟪T (b i), onesE⟫ := by rw [(hb i).1, inner_smul_left]; simp [μ]
              _ = ⟪b i, T onesE⟫ := hT_symm (b i) onesE
              _ = (d : ℝ) * ⟪b i, onesE⟫ := by
                  rw [toEuclideanLin_ones hG.isRegularOfDegree, inner_smul_right]
          exact (mul_eq_zero.mp (show (μ i - (d : ℝ)) * ⟪b i, onesE⟫ = 0 by linarith)).resolve_left
            (sub_ne_zero.mpr (hne_d i hi0))
        have hones_repr : onesE = ⟪b i₀, onesE⟫ • b i₀ := by
          conv_lhs => rw [← b.sum_repr' onesE]
          exact Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hones_orth i hi, zero_smul])
            (fun h ↦ absurd (Finset.mem_univ i₀) h)
        have hones_inn_ne : ⟪b i₀, onesE⟫ ≠ 0 := fun h0 ↦ by
          obtain ⟨v₀⟩ := hV
          have hzero : onesE = 0 := by rw [hones_repr, h0, zero_smul]
          simpa [onesE] using congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp v₀) hzero
        have hbg0 : ⟪b i₀, gE⟫ = 0 := by
          have h0 : ⟪onesE, gE⟫ = 0 := by
            simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, onesE,
              Function.const_apply, mul_one, gE] using hg
          have h1 : ⟪onesE, gE⟫ = ⟪b i₀, onesE⟫ * ⟪b i₀, gE⟫ := by
            conv_lhs => rw [hones_repr, inner_smul_left]
            simp
          exact (mul_eq_zero.mp (h1 ▸ h0)).resolve_left hones_inn_ne
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi0 : i = i₀
        · subst hi0; simp [hbg0]
        · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)
          exact mul_le_mul_of_nonneg_right
            (sq_abs (μ i) ▸ pow_le_pow_left₀ (abs_nonneg _) (hG.abs_adjEigenvalues_le hi_pos) 2)
            (sq_nonneg _)

/-- Exact equivalence between `IsNdlGraph G n d lam` and directed spectral expansion of
`G.toDigraph` on a vertex type of cardinality `n`. -/
theorem isNdlGraph_iff_toDigraph_isSpectralExpander {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} :
    IsNdlGraph G n d lam ↔ Fintype.card V = n ∧ G.toDigraph.IsSpectralExpander d lam := by
  refine ⟨fun h ↦ ⟨h.card_eq, h.toDigraph_isSpectralExpander⟩, ?_⟩
  rintro ⟨hn, hD⟩
  classical
  rcases Digraph.isSpectralExpander_iff_mulVec.mp hD with ⟨hlam, hregD, hmul⟩
  have hreg : G.IsRegularOfDegree d := toDigraph_isRegularOfDegree_iff.mp hregD
  rw [isNdlGraph_iff]
  refine ⟨hn, hlam, hreg, fun i hi ↦ ?_⟩
  have hV : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hi_ne : i ≠ i₀ := fun h0 ↦ by simp [h0, i₀] at hi
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_adjEigenvalues G
  let μ : Fin (Fintype.card V) → ℝ := G.adjEigenvalues
  have hdot_eq : ∀ x y : EuclideanSpace ℝ V, x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫ := fun x y ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hμi_sq_le : μ i ^ 2 ≤ μ i₀ ^ 2 := by
    rw [show μ i₀ = (d : ℝ) from isRegularOfDegree_adjEigenvalues_zero_eq hreg, ← sq_abs (μ i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (isRegularOfDegree_abs_adjEigenvalues_le hreg i) 2
  let s₀ : ℝ := ∑ v : V, (b i₀).ofLp v
  let sᵢ : ℝ := ∑ v : V, (b i).ofLp v
  by_cases hs : sᵢ = 0
  · have hbd := hmul (b i).ofLp hs
    rw [toDigraph_adjMatrix_eq, (hb i).2, dotProduct_smul, smul_dotProduct, hdot_eq,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i] at hbd
    simp only [smul_eq_mul, one_pow, mul_one] at hbd
    exact (sq_le_sq₀ (abs_nonneg _) hlam).mp (by rw [sq_abs]; linarith)
  · let w : EuclideanSpace ℝ V := sᵢ • b i₀ - s₀ • b i
    have hw_sum : ∑ v : V, w.ofLp v = 0 := by
      simp only [w, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, s₀, sᵢ]; ring
    have horth₁ : ⟪b i₀, b i⟫ = 0 := b.orthonormal.2 hi_ne.symm
    have horth₂ : ⟪b i, b i₀⟫ = 0 := b.orthonormal.2 hi_ne
    have hww : w.ofLp ⬝ᵥ w.ofLp = sᵢ ^ 2 + s₀ ^ 2 := by
      rw [hdot_eq]
      simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        horth₁, horth₂, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, b.orthonormal.1 i]
      simp [sq]
    have hAw : G.adjMatrix ℝ *ᵥ w.ofLp =
        ((sᵢ * μ i₀) • b i₀ - (s₀ * μ i) • b i).ofLp := by
      simp only [w, μ, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
        (hb i₀).2, (hb i).2, smul_smul]
    have hAAw : (G.adjMatrix ℝ *ᵥ w.ofLp) ⬝ᵥ (G.adjMatrix ℝ *ᵥ w.ofLp) =
        sᵢ ^ 2 * μ i₀ ^ 2 + s₀ ^ 2 * μ i ^ 2 := by
      rw [hAw, hdot_eq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        horth₁, horth₂, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, b.orthonormal.1 i]
      simp only [starRingEnd_apply, star_trivial, mul_zero, sub_zero]; ring
    have hbd := hmul w.ofLp hw_sum
    rw [toDigraph_adjMatrix_eq, hAAw, hww] at hbd
    have hpos : 0 < sᵢ ^ 2 + s₀ ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg _)
    have hAw_ge : μ i ^ 2 * (sᵢ ^ 2 + s₀ ^ 2) ≤ sᵢ ^ 2 * μ i₀ ^ 2 + s₀ ^ 2 * μ i ^ 2 := by
      nlinarith [sq_nonneg sᵢ]
    exact (sq_le_sq₀ (abs_nonneg _) hlam).mp
      (sq_abs (μ i) ▸ le_of_mul_le_mul_right (hAw_ge.trans hbd) hpos)

/-- Every `(n, d, λ)`-graph on a nonempty vertex type with `0 < d` satisfies `1 ≤ lam`. -/
theorem IsNdlGraph.one_le_lam {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) (hd : 0 < d) :
    1 ≤ lam := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hn : Fintype.card V = n := hG.card_eq
  have hd_lt_n : d < n := hG.degree_lt_card
  have hD := (Digraph.isSpectralExpander_iff_mulVec.mp hG.toDigraph_isSpectralExpander).2.2
  let δ : V → ℝ := fun v ↦ if v = v₀ then 1 else 0
  let g : V → ℝ := fun v ↦ (n : ℝ) * δ v - 1
  have hsum_δ : ∑ v : V, δ v = 1 := by simp [δ]
  have hg_sum : ∑ v : V, g v = 0 := by
    simp [g, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_δ, hn]
  have hgg : g ⬝ᵥ g = (n : ℝ) * ((n : ℝ) - 1) := by
    have hpt : ∀ v : V, g v * g v = ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * δ v + 1 := fun v ↦ by
      dsimp only [g, δ]; split_ifs <;> ring
    simp only [dotProduct, hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_δ,
      Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]; ring
  have hAg : ∀ u : V, (G.adjMatrix ℝ *ᵥ g) u = (n : ℝ) * G.adjMatrix ℝ u v₀ - (d : ℝ) := fun u ↦ by
    have h1 : (G.adjMatrix ℝ *ᵥ δ) u = G.adjMatrix ℝ u v₀ := by simp [Matrix.mulVec, dotProduct, δ]
    have h2 : (G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ)) u = (d : ℝ) := by
      rw [adjMatrix_mulVec_const_apply, hG.isRegularOfDegree.degree_eq u, mul_one]
    have hg_eq : g = (n : ℝ) • δ - Function.const V (1 : ℝ) := rfl
    rw [hg_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, h1, h2]
  have hsum_A : ∑ u : V, G.adjMatrix ℝ u v₀ = (d : ℝ) := by
    have hsymm : ∀ u : V, G.adjMatrix ℝ u v₀ = G.adjMatrix ℝ v₀ u :=
      fun u ↦ (G.isSymm_adjMatrix (α := ℝ)).apply v₀ u
    simp_rw [hsymm]
    have hmv := adjMatrix_mulVec_const_apply (G := G) (α := ℝ) (a := (1 : ℝ)) (v := v₀)
    rw [hG.isRegularOfDegree.degree_eq v₀, mul_one] at hmv
    simpa [Matrix.mulVec, dotProduct] using hmv
  have hAAg : (G.adjMatrix ℝ *ᵥ g) ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) =
      (n : ℝ) * (d : ℝ) * ((n : ℝ) - (d : ℝ)) := by
    have hidem : ∀ u : V, G.adjMatrix ℝ u v₀ * G.adjMatrix ℝ u v₀ = G.adjMatrix ℝ u v₀ :=
      fun u ↦ by simp only [adjMatrix_apply]; split_ifs <;> norm_num
    have hpt : ∀ u : V, (G.adjMatrix ℝ *ᵥ g) u * (G.adjMatrix ℝ *ᵥ g) u =
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * (d : ℝ)) * G.adjMatrix ℝ u v₀ + (d : ℝ) ^ 2 := fun u ↦ by
      rw [hAg u]; linear_combination (n : ℝ) ^ 2 * hidem u
    simp only [dotProduct, hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_A,
      Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]; ring
  have hbd := hD g hg_sum
  rw [toDigraph_adjMatrix_eq, hAAg, hgg] at hbd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdn1 : (d : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show d + 1 ≤ n from hd_lt_n)
  have hprod : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) * (d : ℝ) * ((n : ℝ) - (d : ℝ)) := by
    have hnn : 0 ≤ ((d : ℝ) - 1) * ((n : ℝ) - 1 - (d : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hpos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  exact (sq_le_sq₀ zero_le_one hG.lam_nonneg).mp (by nlinarith [hprod.trans hbd])

/-- Every `(n, d, λ)`-graph on a nonempty vertex type with `0 < d` satisfies
`1 < lam * n / d`. -/
theorem IsNdlGraph.one_lt_lam_mul_div {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) (hd : 0 < d) :
    1 < lam * (n : ℝ) / (d : ℝ) := by
  have hlam1 : 1 ≤ lam := hG.one_le_lam hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdn : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hG.degree_lt_card
  rw [lt_div_iff₀ hd_pos, one_mul]; nlinarith

end EigenvaluesAndDegrees

/-! ### 3. Complete-Graph Benchmark and Negative Non-Tautology Witness -/

section Benchmarks

/-- The complete graph `⊤ : SimpleGraph V` on any finite vertex type is a
`(|V|, |V| - 1, 1)`-graph. -/
theorem isNdlGraph_top {V : Type*} [Fintype V] :
    IsNdlGraph (⊤ : SimpleGraph V) (Fintype.card V) (Fintype.card V - 1) 1 := by
  classical
  rw [isNdlGraph_iff_toDigraph_isSpectralExpander]
  refine ⟨rfl, Digraph.isSpectralExpander_iff_mulVec.mpr
    ⟨by positivity, toDigraph_isRegularOfDegree_iff.mpr IsRegularOfDegree.top, fun g hg ↦ ?_⟩⟩
  rw [toDigraph_adjMatrix_eq]
  have hAg : ∀ u : V, ((⊤ : SimpleGraph V).adjMatrix ℝ *ᵥ g) u = -g u := fun u ↦ by
    have hsplit := (Finset.add_sum_erase univ g (mem_univ u)).symm
    have hne : ((⊤ : SimpleGraph V).adjMatrix ℝ *ᵥ g) u = ∑ v ∈ univ.erase u, g v := by
      rw [adjMatrix_mulVec_apply]; congr 1; ext v; simp [ne_comm]
    linarith
  have hdot : ((⊤ : SimpleGraph V).adjMatrix ℝ *ᵥ g) ⬝ᵥ
      ((⊤ : SimpleGraph V).adjMatrix ℝ *ᵥ g) = g ⬝ᵥ g := by
    simp only [dotProduct, hAg, neg_mul_neg]
  linarith

/-- Negative non-tautology witness on `Fin 5`: the edgeless graph `⊥` is not a `(5, 2, 2)`-graph. -/
theorem not_isNdlGraph_bot_fin_five :
    ¬ IsNdlGraph (⊥ : SimpleGraph (Fin 5)) 5 2 2 := fun h ↦ by
  have hdeg : (⊥ : SimpleGraph (Fin 5)).degree 0 = 2 := h.isRegularOfDegree 0
  simp at hdeg

end Benchmarks

end Papers.arxiv_2208_04399
