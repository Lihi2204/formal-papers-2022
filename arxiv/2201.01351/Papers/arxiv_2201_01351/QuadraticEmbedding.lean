/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Młotkowski, "Quadratic embedding
   constants of path graphs", arXiv:2201.01351, https://arxiv.org/abs/2201.01351, DOI:
   https://doi.org/10.1016/j.laa.2022.02.037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.EuclideanEmbedding

import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Real Distance Spectra and Obata's Quadratic Embedding Constant (`arXiv:2201.01351`)

Paper-local general distance-spectrum and quadratic-embedding foundations for Wojciech Młotkowski,
*Quadratic embedding constants of path graphs* (`arXiv:2201.01351`,
`qecforpathscorrectedtry.tex`, , lines 52–74),
extending PaperLib's finite-graph `SimpleGraph.qec`
(`PaperLib.Combinatorics.DistanceSpectrum.EuclideanEmbedding`) to arbitrary (finite or infinite)
simple graphs via finitely supported zero-sum unit-norm functions (`zeroOneFinsupp`,
corresponding to $\mathcal{F}_{0,1}(V)$ in eq. ).

## Main declarations

* **Real distance spectrum (`Papers.arxiv_2201_01351`)**: `trace_distanceMatrix`,
  `iso_det_distanceMatrix_eq`, `iso_charpoly_distanceMatrix_eq`, `distEigenvalues`,
  `distEigenvalues_def`, `distEigenvalues_antitone`, `iso_distEigenvalues_eq`,
  `sum_distEigenvalues_eq_zero`, `det_distanceMatrix_real_eq_prod_distEigenvalues`,
  `exists_eigenvector_distEigenvalues`, `exists_eq_distEigenvalues_of_mulVec_eq_smul`,
  `le_distEigenvalues_zero_of_mulVec_eq_smul`, `le_distEigenvalues_one_of_mulVec_eq_smul_of_lt`,
  `dotProduct_distanceMatrix_mulVec_le_distEigenvalues_zero`.
* **Zero-sum unit sphere & quadratic form (`Papers.arxiv_2201_01351`)**: `zeroOneFinsupp`,
  `zeroOneFinsupp_def`, `mem_zeroOneFinsupp_iff`, `nonempty_zeroOneFinsupp`,
  `zeroOneFinsupp_eq_empty_of_subsingleton`, `embDomain_mem_zeroOneFinsupp`, `distQuadForm`,
  `distQuadForm_def`, `distQuadForm_zero`, `distQuadForm_smul`, `distQuadForm_eq_sum_fintype`,
  `distQuadForm_eq_dotProduct_mulVec`, `distQuadForm_embDomain_of_dist_eq`, `qecSet`,
  `qecSet_def`, `mem_qecSet_iff`, `nonempty_qecSet`, `qecSet_eq_empty_of_subsingleton`,
  `bddAbove_qecSet_of_forall_le`, `bddAbove_qecSet_of_fintype`.
* **Quadratic embedding constants & bridge (`Papers.arxiv_2201_01351`)**:
  `erealQuadraticEmbeddingConstant`, `erealQuadraticEmbeddingConstant_def`,
  `quadraticEmbeddingConstant`, `quadraticEmbeddingConstant_def`,
  `erealQuadraticEmbeddingConstant_eq_bot_of_subsingleton`, `coe_quadraticEmbeddingConstant_eq`,
  `distQuadForm_le_erealQuadraticEmbeddingConstant`, `erealQuadraticEmbeddingConstant_le_iff`,
  `erealQuadraticEmbeddingConstant_le_coe_iff`, `distQuadForm_le_quadraticEmbeddingConstant`,
  `distQuadForm_le_quadraticEmbeddingConstant_of_fintype`, `quadraticEmbeddingConstant_le_iff`,
  `quadraticEmbeddingConstant_le_iff_of_fintype`,
  `quadraticEmbeddingConstant_le_iff_forall_sum_eq_zero`, `qecSet_subset_of_dist_eq`,
  `erealQuadraticEmbeddingConstant_le_of_dist_eq`, `bddAbove_qecSet_of_dist_eq`,
  `quadraticEmbeddingConstant_le_of_dist_eq`,
  `quadraticEmbeddingConstant_le_of_dist_eq_of_fintype`, `iso_qecSet_eq`,
  `iso_erealQuadraticEmbeddingConstant_eq`, `iso_quadraticEmbeddingConstant_eq`,
  `quadraticEmbeddingConstant_eq_qec`.
* **Schoenberg–Obata & Obata–Zakiyyah theorems (`Papers.arxiv_2201_01351`)**:
  `isConditionallyNegDef_distanceMatrix_iff_exists_hilbert_embedding`,
  `isConditionallyNegDef_distanceMatrix_iff_erealQuadraticEmbeddingConstant_nonpos`,
  `isConditionallyNegDef_distanceMatrix_iff_bddAbove_and_nonpos`,
  `isConditionallyNegDef_distanceMatrix_iff_quadraticEmbeddingConstant_nonpos`,
  `isConditionallyNegDef_distanceMatrix_iff_nonpos_of_fintype`,
  `erealQuadraticEmbeddingConstant_nonpos_iff_exists_hilbert_embedding`,
  `quadraticEmbeddingConstant_nonpos_iff_exists_hilbert_embedding_of_fintype`,
  `exists_mem_zeroOneFinsupp_distQuadForm_eq_quadraticEmbeddingConstant`,
  `distEigenvalues_one_le_quadraticEmbeddingConstant`,
  `quadraticEmbeddingConstant_le_distEigenvalues_zero`,
  `connected_quadraticEmbeddingConstant_lt_distEigenvalues_zero`.

## Source correspondence

Corresponds to Section 1 of `qecforpathscorrectedtry.tex`:
* Lines 52–67: `zeroOneFinsupp`, `distQuadForm`, `qecSet`,
  `erealQuadraticEmbeddingConstant`, `quadraticEmbeddingConstant`,
  `isConditionallyNegDef_distanceMatrix_iff_exists_hilbert_embedding`,
  `isConditionallyNegDef_distanceMatrix_iff_erealQuadraticEmbeddingConstant_nonpos`,
  `isConditionallyNegDef_distanceMatrix_iff_quadraticEmbeddingConstant_nonpos`.
* Lines 69–74: `distEigenvalues`, `distEigenvalues_one_le_quadraticEmbeddingConstant`,
  `quadraticEmbeddingConstant_le_distEigenvalues_zero`,
  `connected_quadraticEmbeddingConstant_lt_distEigenvalues_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace
open SimpleGraph

namespace Papers.arxiv_2201_01351

/-! ### 1. Real Distance Spectrum of Finite Graphs -/

section RealDistanceSpectrum

variable {V : Type*} [Fintype V]

/-- The trace of the all-pairs distance matrix `G.distanceMatrix R` is `0`. -/
@[simp]
theorem trace_distanceMatrix (G : SimpleGraph V) (R : Type*) [AddCommMonoidWithOne R] :
    Matrix.trace (G.distanceMatrix R) = 0 := by
  simp [Matrix.trace]

/-- Isomorphic finite simple graphs have equal distance-matrix determinants over any commutative
ring `R`. -/
theorem iso_det_distanceMatrix_eq {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (R : Type*) [CommRing R] :
    (G.distanceMatrix R).det = (H.distanceMatrix R).det := by
  rw [← e.reindex_distanceMatrix R, Matrix.det_reindex_self]

/-- Isomorphic finite simple graphs have equal distance-matrix characteristic polynomials over any
commutative ring `R`. -/
theorem iso_charpoly_distanceMatrix_eq {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (R : Type*) [CommRing R] :
    (G.distanceMatrix R).charpoly = (H.distanceMatrix R).charpoly := by
  rw [← e.reindex_distanceMatrix R, Matrix.charpoly_reindex]

variable [DecidableEq V]

/-- The real distance eigenvalues of a finite simple graph `G`, indexed in nonincreasing order by
`Fin (Fintype.card V)` via `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def distEigenvalues (G : SimpleGraph V) : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_distanceMatrix ℝ).eigenvalues₀

/-- Definitional unfolding of `distEigenvalues`. -/
theorem distEigenvalues_def (G : SimpleGraph V) :
    distEigenvalues G = (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ := rfl

/-- The real distance eigenvalue tuple `distEigenvalues G` is antitone (nonincreasing). -/
theorem distEigenvalues_antitone (G : SimpleGraph V) : Antitone (distEigenvalues G) :=
  (G.isHermitian_distanceMatrix ℝ).eigenvalues₀_antitone

/-- Isomorphic finite simple graphs have identical ordered real distance eigenvalue tuples up to
`finCongr` along the cardinality equivalence. -/
theorem iso_distEigenvalues_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    distEigenvalues G = distEigenvalues H ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist : List.ofFn (distEigenvalues G) = List.ofFn (distEigenvalues H) := by
    rw [distEigenvalues_def, distEigenvalues_def,
      ← (G.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      iso_charpoly_distanceMatrix_eq e ℝ]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (distEigenvalues H) (Fin.ext rfl))

/-- The sum of the real distance eigenvalues of any finite simple graph is `0`. -/
theorem sum_distEigenvalues_eq_zero (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), distEigenvalues G i = 0 := by
  have hsum : ∑ i : Fin (Fintype.card V), distEigenvalues G i =
      ∑ v : V, (G.isHermitian_distanceMatrix ℝ).eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  rw [hsum]
  simpa [trace_distanceMatrix G ℝ] using
    (G.isHermitian_distanceMatrix ℝ).trace_eq_sum_eigenvalues.symm

/-- The determinant of `G.distanceMatrix ℝ` equals the product of its real distance eigenvalues. -/
theorem det_distanceMatrix_real_eq_prod_distEigenvalues (G : SimpleGraph V) :
    (G.distanceMatrix ℝ).det = ∏ i : Fin (Fintype.card V), distEigenvalues G i := by
  rw [(G.isHermitian_distanceMatrix ℝ).det_eq_prod_eigenvalues]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- Every ordered real distance eigenvalue `distEigenvalues G k` admits a nonzero real eigenvector
of `G.distanceMatrix ℝ`. -/
theorem exists_eigenvector_distEigenvalues (G : SimpleGraph V) (k : Fin (Fintype.card V)) :
    ∃ v : V → ℝ, v ≠ 0 ∧ G.distanceMatrix ℝ *ᵥ v = distEigenvalues G k • v := by
  let hH := G.isHermitian_distanceMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨⇑(hH.eigenvectorBasis (e k)),
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero (e k)), ?_⟩
  have heig := hH.mulVec_eigenvectorBasis (e k)
  have hval : hH.eigenvalues (e k) = distEigenvalues G k := by
    simp [Matrix.IsHermitian.eigenvalues, distEigenvalues_def, e]
  rwa [hval] at heig

/-- Any real scalar `μ` admitting a nonzero real eigenvector `v` of `G.distanceMatrix ℝ` appears in
`distEigenvalues G`. -/
theorem exists_eq_distEigenvalues_of_mulVec_eq_smul (G : SimpleGraph V) {μ : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (heig : G.distanceMatrix ℝ *ᵥ v = μ • v) :
    ∃ i : Fin (Fintype.card V), μ = distEigenvalues G i := by
  let hH := G.isHermitian_distanceMatrix ℝ
  let b := hH.eigenvectorBasis
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 v
  have hx : x ≠ 0 := (WithLp.toLp_eq_zero 2).ne.2 hv
  have hrepr_ne : (b.repr x).ofLp ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (b.repr.map_ne_zero_iff.mpr hx)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hrepr_ne
  have hj' : (b j).ofLp ⬝ᵥ v ≠ 0 := by
    have hinner : (b.repr x).ofLp j = (b j).ofLp ⬝ᵥ v := by
      rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
    rwa [← hinner]
  have h1 : (b j).ofLp ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) = μ * ((b j).ofLp ⬝ᵥ v) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have h2 : (b j).ofLp ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) = hH.eigenvalues j * ((b j).ofLp ⬝ᵥ v) := by
    rw [(G.isSymm_distanceMatrix ℝ).dotProduct_mulVec_comm, hH.mulVec_eigenvectorBasis j,
      dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hμ : μ = hH.eigenvalues j := mul_right_cancel₀ hj' (h1.symm.trans h2)
  exact ⟨(Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm j, hμ⟩

/-- Any real eigenvalue `μ` of `G.distanceMatrix ℝ` with a nonzero real eigenvector is bounded
above by the largest distance eigenvalue `distEigenvalues G ⟨0, h0⟩`. -/
theorem le_distEigenvalues_zero_of_mulVec_eq_smul (G : SimpleGraph V) (h0 : 0 < Fintype.card V)
    {μ : ℝ} {v : V → ℝ} (hv : v ≠ 0) (heig : G.distanceMatrix ℝ *ᵥ v = μ • v) :
    μ ≤ distEigenvalues G ⟨0, h0⟩ := by
  obtain ⟨i, rfl⟩ := exists_eq_distEigenvalues_of_mulVec_eq_smul G hv heig
  exact distEigenvalues_antitone G (Fin.mk_le_mk.mpr (Nat.zero_le i.val))

/-- On a finite graph with at least `2` vertices, any real eigenvalue `μ` of `G.distanceMatrix ℝ`
strictly smaller than `distEigenvalues G ⟨0, _⟩` is bounded above by the second distance eigenvalue
`distEigenvalues G ⟨1, h2⟩`. -/
theorem le_distEigenvalues_one_of_mulVec_eq_smul_of_lt (G : SimpleGraph V)
    (h2 : 2 ≤ Fintype.card V) {μ : ℝ} {v : V → ℝ} (hv : v ≠ 0)
    (heig : G.distanceMatrix ℝ *ᵥ v = μ • v)
    (hlt : μ < distEigenvalues G ⟨0, by omega⟩) :
    μ ≤ distEigenvalues G ⟨1, h2⟩ := by
  obtain ⟨i, rfl⟩ := exists_eq_distEigenvalues_of_mulVec_eq_smul G hv heig
  have hi0 : i.val ≠ 0 := fun h0 ↦ hlt.ne (congrArg (distEigenvalues G) (Fin.ext h0))
  exact distEigenvalues_antitone G (Fin.mk_le_mk.mpr (by omega))

/-- Rayleigh upper bound for the real all-pairs distance matrix: for `0 < Fintype.card V` and any
`c : V → ℝ`, `c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c) ≤ distEigenvalues G ⟨0, h0⟩ * (c ⬝ᵥ c)`. -/
theorem dotProduct_distanceMatrix_mulVec_le_distEigenvalues_zero (G : SimpleGraph V)
    (h0 : 0 < Fintype.card V) (c : V → ℝ) :
    c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c) ≤ distEigenvalues G ⟨0, h0⟩ * (c ⬝ᵥ c) := by
  have : Nonempty V := Fintype.card_pos_iff.mp h0
  have hle := (G.isSymm_distanceMatrix ℝ).dotProduct_mulVec_le_maxEigenvalue_mul c
  rwa [(G.isSymm_distanceMatrix ℝ).maxEigenvalue_eq_eigenvalues₀_zero] at hle

end RealDistanceSpectrum

/-! ### 2. Zero-Sum Unit-Norm Finitely Supported Functions and Distance Quadratic Form -/

section ZeroOneFinsuppAndQuadForm

/-- The set `\mathcal{F}_{0,1}(V)` of finitely supported real-valued functions `f : V →₀ ℝ`
satisfying `∑ x, f x = 0` and `∑ x, (f x) ^ 2 = 1`. Defined for arbitrary vertex types `V` without
decidable equality. -/
def zeroOneFinsupp (V : Type*) : Set (V →₀ ℝ) :=
  {f : V →₀ ℝ | (f.sum fun _ c ↦ c) = 0 ∧ (f.sum fun _ c ↦ c ^ 2) = 1}

/-- Definitional unfolding of `zeroOneFinsupp`. -/
theorem zeroOneFinsupp_def (V : Type*) :
    zeroOneFinsupp V = {f : V →₀ ℝ | (f.sum fun _ c ↦ c) = 0 ∧ (f.sum fun _ c ↦ c ^ 2) = 1} := rfl

@[simp, grind =]
theorem mem_zeroOneFinsupp_iff {V : Type*} {f : V →₀ ℝ} :
    f ∈ zeroOneFinsupp V ↔ (f.sum fun _ c ↦ c) = 0 ∧ (f.sum fun _ c ↦ c ^ 2) = 1 := Iff.rfl

private lemma sum_eq_zero_of_mem_zeroOneFinsupp {V : Type*} [Fintype V] {f : V →₀ ℝ}
    (hf : f ∈ zeroOneFinsupp V) : ∑ x : V, f x = 0 := by
  have h := hf.1
  rwa [Finsupp.sum_fintype f (fun _ c ↦ c) (fun _ ↦ rfl)] at h

private lemma sum_sq_eq_one_of_mem_zeroOneFinsupp {V : Type*} [Fintype V] {f : V →₀ ℝ}
    (hf : f ∈ zeroOneFinsupp V) : ∑ x : V, f x ^ 2 = 1 := by
  have h := hf.2
  rwa [Finsupp.sum_fintype f (fun _ c ↦ c ^ 2) (fun _ ↦ by norm_num)] at h

/-- On any nontrivial vertex type `V`, `zeroOneFinsupp V` is nonempty. -/
theorem nonempty_zeroOneFinsupp {V : Type*} [Nontrivial V] : (zeroOneFinsupp V).Nonempty := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let c : ℝ := 1 / Real.sqrt 2
  let f : V →₀ ℝ := Finsupp.single u c + Finsupp.single v (-c)
  have hsub : f.support ⊆ {u, v} := Finsupp.support_add.trans <|
    Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
      (Finsupp.support_single_subset.trans (by simp))
  have hfu : f u = c := by simp [f, huv]
  have hfv : f v = -c := by simp [f, huv.symm]
  refine ⟨f, ?_, ?_⟩
  · rw [Finsupp.sum_of_support_subset f hsub _ (fun _ _ ↦ rfl), Finset.sum_pair huv, hfu, hfv,
      add_neg_cancel]
  · rw [Finsupp.sum_of_support_subset f hsub _ (fun _ _ ↦ by norm_num), Finset.sum_pair huv, hfu,
      hfv]
    have hsq : c ^ 2 = 1 / 2 := by simp [c, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [neg_sq, hsq]
    norm_num

/-- On a subsingleton vertex type `V`, `zeroOneFinsupp V` is empty. -/
@[simp]
theorem zeroOneFinsupp_eq_empty_of_subsingleton {V : Type*} [Subsingleton V] :
    zeroOneFinsupp V = ∅ := by
  ext f
  simp only [mem_zeroOneFinsupp_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hsum0 hsum2
  rcases f.support.eq_empty_or_nonempty with hemp | ⟨u, hu⟩
  · simp [Finsupp.sum, hemp] at hsum2
  · have hsup : f.support = {u} := by ext x; simp [Subsingleton.elim x u, hu]
    have hfu : f u = 0 := by simpa [Finsupp.sum, hsup] using hsum0
    exact (Finsupp.mem_support_iff.mp hu) hfu

/-- Extension by zero along an embedding `e : V ↪ W` maps `zeroOneFinsupp V` into
`zeroOneFinsupp W`. -/
theorem embDomain_mem_zeroOneFinsupp {V W : Type*} (e : V ↪ W) {f : V →₀ ℝ}
    (hf : f ∈ zeroOneFinsupp V) : f.embDomain e ∈ zeroOneFinsupp W := by
  rw [mem_zeroOneFinsupp_iff] at hf ⊢
  rwa [Finsupp.sum_embDomain, Finsupp.sum_embDomain]

/-- The *distance quadratic form* `𝒬_G(f) = ∑ x, ∑ y, d_G(x, y) * f x * f y` of a simple graph `G`
evaluated at a finitely supported function `f : V →₀ ℝ`. -/
noncomputable def distQuadForm {V : Type*} (G : SimpleGraph V) (f : V →₀ ℝ) : ℝ :=
  f.sum fun x fx ↦ f.sum fun y fy ↦ (G.dist x y : ℝ) * fx * fy

/-- Definitional unfolding of `distQuadForm`. -/
theorem distQuadForm_def {V : Type*} (G : SimpleGraph V) (f : V →₀ ℝ) :
    distQuadForm G f = f.sum fun x fx ↦ f.sum fun y fy ↦ (G.dist x y : ℝ) * fx * fy := rfl

@[simp]
theorem distQuadForm_zero {V : Type*} (G : SimpleGraph V) : distQuadForm G 0 = 0 := by
  simp [distQuadForm_def]

/-- Scalar homogeneity `𝒬_G(r • f) = r ^ 2 * 𝒬_G(f)` of the distance quadratic form. -/
theorem distQuadForm_smul {V : Type*} (G : SimpleGraph V) (r : ℝ) (f : V →₀ ℝ) :
    distQuadForm G (r • f) = r ^ 2 * distQuadForm G f := by
  rw [distQuadForm_def, distQuadForm_def, Finsupp.sum_smul_index' (fun _ ↦ by simp),
    Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by dsimp only; simp only [smul_eq_mul]; ring

/-- On a finite vertex type `V`, `distQuadForm G f` equals the double sum over all pairs in `V`. -/
theorem distQuadForm_eq_sum_fintype {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V →₀ ℝ) :
    distQuadForm G f = ∑ x : V, ∑ y : V, (G.dist x y : ℝ) * f x * f y := by
  rw [distQuadForm_def, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  exact Finset.sum_congr rfl fun x _ ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)

/-- On a finite vertex type `V`, `distQuadForm G f` coincides with the matrix quadratic form
`f ⬝ᵥ (G.distanceMatrix ℝ *ᵥ f)`. -/
theorem distQuadForm_eq_dotProduct_mulVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V →₀ ℝ) :
    distQuadForm G f = (⇑f) ⬝ᵥ (G.distanceMatrix ℝ *ᵥ ⇑f) := by
  rw [distQuadForm_eq_sum_fintype, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Isometric embeddings preserve the distance quadratic form under `Finsupp.embDomain`. -/
theorem distQuadForm_embDomain_of_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {e : V ↪ W} (he : ∀ u v, H.dist (e u) (e v) = G.dist u v) (f : V →₀ ℝ) :
    distQuadForm H (f.embDomain e) = distQuadForm G f := by
  rw [distQuadForm_def, distQuadForm_def, Finsupp.sum_embDomain]
  refine Finsupp.sum_congr fun x _ ↦ ?_
  rw [Finsupp.sum_embDomain]
  exact Finsupp.sum_congr fun y _ ↦ by rw [he x y]

/-- The image set `E_QEC(G) = {𝒬_G(f) | f ∈ zeroOneFinsupp V}` of values of the distance quadratic
form on the zero-sum unit sphere. -/
noncomputable def qecSet {V : Type*} (G : SimpleGraph V) : Set ℝ :=
  distQuadForm G '' zeroOneFinsupp V

/-- Definitional unfolding of `qecSet`. -/
theorem qecSet_def {V : Type*} (G : SimpleGraph V) :
    qecSet G = distQuadForm G '' zeroOneFinsupp V := rfl

@[simp, grind =]
theorem mem_qecSet_iff {V : Type*} {G : SimpleGraph V} {r : ℝ} :
    r ∈ qecSet G ↔ ∃ f ∈ zeroOneFinsupp V, distQuadForm G f = r := Iff.rfl

/-- On any nontrivial vertex type `V`, `qecSet G` is nonempty. -/
theorem nonempty_qecSet {V : Type*} [Nontrivial V] (G : SimpleGraph V) : (qecSet G).Nonempty :=
  (nonempty_zeroOneFinsupp (V := V)).image (distQuadForm G)

/-- On a subsingleton vertex type `V`, `qecSet G` is empty. -/
@[simp]
theorem qecSet_eq_empty_of_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V) :
    qecSet G = ∅ := by
  simp [qecSet_def]

/-- Pointwise upper bounds on `zeroOneFinsupp V` witness `BddAbove (qecSet G)`. -/
theorem bddAbove_qecSet_of_forall_le {V : Type*} {G : SimpleGraph V} {B : ℝ}
    (h : ∀ f ∈ zeroOneFinsupp V, distQuadForm G f ≤ B) : BddAbove (qecSet G) :=
  ⟨B, by rintro _ ⟨f, hf, rfl⟩; exact h f hf⟩

/-- On any finite vertex type `V`, `qecSet G` is bounded above. -/
theorem bddAbove_qecSet_of_fintype {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove (qecSet G) := by
  cases nonempty_fintype V
  refine bddAbove_qecSet_of_forall_le (B := ∑ x : V, ∑ y : V, (G.dist x y : ℝ)) fun f hf ↦ ?_
  have hnorm := sum_sq_eq_one_of_mem_zeroOneFinsupp hf
  have habs : ∀ x : V, |f x| ≤ 1 := fun x ↦ by
    have hx : f x ^ 2 ≤ 1 := hnorm ▸
      Finset.single_le_sum (f := fun z : V ↦ f z ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)
    exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hx)
  rw [distQuadForm_eq_sum_fintype]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  calc (G.dist x y : ℝ) * f x * f y
      ≤ (G.dist x y : ℝ) * |f x * f y| := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    _ = (G.dist x y : ℝ) * (|f x| * |f y|) := by rw [abs_mul]
    _ ≤ (G.dist x y : ℝ) * (1 * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (habs x) (habs y) (abs_nonneg _) zero_le_one) (Nat.cast_nonneg _)
    _ = (G.dist x y : ℝ) := by ring

end ZeroOneFinsuppAndQuadForm

/-! ### 3. Obata's Quadratic Embedding Constant (`EReal` and `ℝ`) -/

section QuadraticEmbeddingConstant

/-- Obata's *extended quadratic embedding constant* `QEC(G) ∈ EReal` of an arbitrary simple graph
`G`, defined as the supremum in `[-∞, +∞]` of `qecSet G` (taking `-∞` when `|V| ≤ 1`). -/
noncomputable def erealQuadraticEmbeddingConstant {V : Type*} (G : SimpleGraph V) : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) '' qecSet G)

/-- Definitional unfolding of `erealQuadraticEmbeddingConstant`. -/
theorem erealQuadraticEmbeddingConstant_def {V : Type*} (G : SimpleGraph V) :
    erealQuadraticEmbeddingConstant G = sSup ((fun r : ℝ ↦ (r : EReal)) '' qecSet G) := rfl

/-- Obata's *real quadratic embedding constant* `QEC(G) ∈ ℝ` of a simple graph `G` (finite or
infinite), defined as `sSup (qecSet G)`. -/
noncomputable def quadraticEmbeddingConstant {V : Type*} (G : SimpleGraph V) : ℝ :=
  sSup (qecSet G)

/-- Definitional unfolding of `quadraticEmbeddingConstant`. -/
theorem quadraticEmbeddingConstant_def {V : Type*} (G : SimpleGraph V) :
    quadraticEmbeddingConstant G = sSup (qecSet G) := rfl

@[simp]
theorem erealQuadraticEmbeddingConstant_eq_bot_of_subsingleton {V : Type*} [Subsingleton V]
    (G : SimpleGraph V) : erealQuadraticEmbeddingConstant G = ⊥ := by
  simp [erealQuadraticEmbeddingConstant_def]

/-- When `[Nontrivial V]` and `BddAbove (qecSet G)`, the coercion of
`quadraticEmbeddingConstant G` into `EReal` equals `erealQuadraticEmbeddingConstant G`. -/
theorem coe_quadraticEmbeddingConstant_eq {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hbdd : BddAbove (qecSet G)) :
    (quadraticEmbeddingConstant G : EReal) = erealQuadraticEmbeddingConstant G := by
  rw [quadraticEmbeddingConstant_def, erealQuadraticEmbeddingConstant_def]
  refine le_antisymm ?_ (sSup_le ?_)
  · set z : EReal := sSup ((fun r : ℝ ↦ (r : EReal)) '' qecSet G)
    obtain ⟨r₀, hr₀⟩ := nonempty_qecSet G
    obtain ⟨B, hB⟩ := hbdd
    have hz_bot : z ≠ ⊥ := fun hbot ↦
      EReal.coe_ne_bot r₀ (le_bot_iff.mp (hbot ▸ le_sSup ⟨r₀, hr₀, rfl⟩))
    have hz_top : z ≠ ⊤ := by
      have hle : z ≤ (B : EReal) := sSup_le <| by
        rintro _ ⟨r, hr, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hB hr)
      exact fun htop ↦ EReal.coe_ne_top B (top_le_iff.mp (htop ▸ hle))
    have hle_toReal : sSup (qecSet G) ≤ z.toReal := csSup_le (nonempty_qecSet G) fun r hr ↦ by
      have hle : (r : EReal) ≤ (z.toReal : EReal) := by
        rw [EReal.coe_toReal hz_top hz_bot]; exact le_sSup ⟨r, hr, rfl⟩
      exact EReal.coe_le_coe_iff.mp hle
    exact (EReal.coe_le_coe_iff.mpr hle_toReal).trans_eq (EReal.coe_toReal hz_top hz_bot)
  · rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd hr)

/-- Every `f ∈ zeroOneFinsupp V` satisfies
`(distQuadForm G f : EReal) ≤ erealQuadraticEmbeddingConstant G`. -/
theorem distQuadForm_le_erealQuadraticEmbeddingConstant {V : Type*} (G : SimpleGraph V)
    {f : V →₀ ℝ} (hf : f ∈ zeroOneFinsupp V) :
    (distQuadForm G f : EReal) ≤ erealQuadraticEmbeddingConstant G :=
  le_sSup ⟨distQuadForm G f, ⟨f, hf, rfl⟩, rfl⟩

/-- Upper-bound characterization of `erealQuadraticEmbeddingConstant G` in `EReal`. -/
theorem erealQuadraticEmbeddingConstant_le_iff {V : Type*} (G : SimpleGraph V) {z : EReal} :
    erealQuadraticEmbeddingConstant G ≤ z ↔
      ∀ f ∈ zeroOneFinsupp V, (distQuadForm G f : EReal) ≤ z := by
  rw [erealQuadraticEmbeddingConstant_def, sSup_le_iff]
  exact ⟨fun h f hf ↦ h _ ⟨distQuadForm G f, ⟨f, hf, rfl⟩, rfl⟩,
    by rintro h _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact h f hf⟩

private lemma finsupp_eq_zero_of_sum_sq_eq_zero {V : Type*} {f : V →₀ ℝ}
    (h : (f.sum fun _ c ↦ c ^ 2) = 0) : f = 0 := by
  ext x
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hx
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := f.support) (f := fun z ↦ f z ^ 2)
    fun _ _ ↦ sq_nonneg _).mp h x (Finsupp.mem_support_iff.mpr hx)
  exact hx (sq_eq_zero_iff.mp h0)

/-- Homogeneous zero-sum characterization of `erealQuadraticEmbeddingConstant G ≤ (t : EReal)` on
arbitrary vertex types (finite or infinite). -/
theorem erealQuadraticEmbeddingConstant_le_coe_iff {V : Type*} (G : SimpleGraph V) (t : ℝ) :
    erealQuadraticEmbeddingConstant G ≤ (t : EReal) ↔
      ∀ f : V →₀ ℝ, (f.sum fun _ c ↦ c) = 0 →
        distQuadForm G f ≤ t * (f.sum fun _ c ↦ c ^ 2) := by
  rw [erealQuadraticEmbeddingConstant_le_iff]
  constructor
  · intro h f hf0
    set S : ℝ := f.sum fun _ c ↦ c ^ 2
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
    · rw [← hS0, mul_zero, finsupp_eq_zero_of_sum_sq_eq_zero hS0.symm, distQuadForm_zero]
    · let r : ℝ := (Real.sqrt S)⁻¹
      have hr_sq : r ^ 2 = S⁻¹ := by rw [inv_pow, Real.sq_sqrt hS_nonneg]
      let g : V →₀ ℝ := r • f
      have hg : g ∈ zeroOneFinsupp V := by
        refine ⟨?_, ?_⟩
        · rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
          simp only [smul_eq_mul, ← Finsupp.mul_sum, hf0, mul_zero]
        · have hsmul2 : (g.sum fun _ c ↦ c ^ 2) = r ^ 2 * S := by
            rw [Finsupp.sum_smul_index' (fun _ ↦ by norm_num), Finsupp.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2
          rw [hsmul2, hr_sq, inv_mul_cancel₀ hS_pos.ne']
      have hle : distQuadForm G g ≤ t := EReal.coe_le_coe_iff.mp (h g hg)
      rw [distQuadForm_smul, hr_sq] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hS_nonneg
      rwa [mul_inv_cancel_left₀ hS_pos.ne', mul_comm S t] at hmul
  · intro h f hf
    exact EReal.coe_le_coe_iff.mpr (by simpa [hf.2] using h f hf.1)

/-- When `BddAbove (qecSet G)`, every `f ∈ zeroOneFinsupp V` satisfies
`distQuadForm G f ≤ quadraticEmbeddingConstant G`. -/
theorem distQuadForm_le_quadraticEmbeddingConstant {V : Type*} {G : SimpleGraph V}
    (hbdd : BddAbove (qecSet G)) {f : V →₀ ℝ} (hf : f ∈ zeroOneFinsupp V) :
    distQuadForm G f ≤ quadraticEmbeddingConstant G :=
  le_csSup hbdd ⟨f, hf, rfl⟩

/-- On a finite vertex type `V`, every `f ∈ zeroOneFinsupp V` satisfies
`distQuadForm G f ≤ quadraticEmbeddingConstant G`. -/
theorem distQuadForm_le_quadraticEmbeddingConstant_of_fintype {V : Type*} [Finite V]
    (G : SimpleGraph V) {f : V →₀ ℝ} (hf : f ∈ zeroOneFinsupp V) :
    distQuadForm G f ≤ quadraticEmbeddingConstant G :=
  distQuadForm_le_quadraticEmbeddingConstant (bddAbove_qecSet_of_fintype G) hf

/-- Upper-bound characterization of `quadraticEmbeddingConstant G` when `[Nontrivial V]` and
`BddAbove (qecSet G)`. -/
theorem quadraticEmbeddingConstant_le_iff {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hbdd : BddAbove (qecSet G)) {t : ℝ} :
    quadraticEmbeddingConstant G ≤ t ↔ ∀ f ∈ zeroOneFinsupp V, distQuadForm G f ≤ t := by
  rw [quadraticEmbeddingConstant_def, csSup_le_iff hbdd (nonempty_qecSet G)]
  exact ⟨fun h f hf ↦ h _ ⟨f, hf, rfl⟩, by rintro h _ ⟨f, hf, rfl⟩; exact h f hf⟩

/-- Upper-bound characterization of `quadraticEmbeddingConstant G` on nontrivial finite graphs. -/
theorem quadraticEmbeddingConstant_le_iff_of_fintype {V : Type*} [Finite V] [Nontrivial V]
    (G : SimpleGraph V) {t : ℝ} :
    quadraticEmbeddingConstant G ≤ t ↔ ∀ f ∈ zeroOneFinsupp V, distQuadForm G f ≤ t :=
  quadraticEmbeddingConstant_le_iff (bddAbove_qecSet_of_fintype G)

/-- Homogeneous zero-sum characterization of `quadraticEmbeddingConstant G ≤ t` on nontrivial
finite graphs. -/
theorem quadraticEmbeddingConstant_le_iff_forall_sum_eq_zero {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) {t : ℝ} :
    quadraticEmbeddingConstant G ≤ t ↔
      ∀ f : V → ℝ, ∑ x : V, f x = 0 →
        ∑ x : V, ∑ y : V, (G.dist x y : ℝ) * f x * f y ≤ t * ∑ x : V, f x ^ 2 := by
  have hcoe : quadraticEmbeddingConstant G ≤ t ↔
      erealQuadraticEmbeddingConstant G ≤ (t : EReal) := by
    rw [← coe_quadraticEmbeddingConstant_eq (bddAbove_qecSet_of_fintype G), EReal.coe_le_coe_iff]
  rw [hcoe, erealQuadraticEmbeddingConstant_le_coe_iff]
  constructor
  · intro h f hf0
    classical
    let g : V →₀ ℝ := Finsupp.equivFunOnFinite.symm f
    have hg0 : (g.sum fun _ c ↦ c) = 0 := by
      rw [Finsupp.sum_fintype g (fun _ c ↦ c) (fun _ ↦ rfl)]
      exact hf0
    have hle := h g hg0
    rw [distQuadForm_eq_sum_fintype,
      Finsupp.sum_fintype g (fun _ c ↦ c ^ 2) (fun _ ↦ by norm_num)] at hle
    exact hle
  · intro h g hg0
    rw [Finsupp.sum_fintype g (fun _ c ↦ c) (fun _ ↦ rfl)] at hg0
    rw [distQuadForm_eq_sum_fintype, Finsupp.sum_fintype g (fun _ c ↦ c ^ 2) (fun _ ↦ by norm_num)]
    exact h (⇑g) hg0

/-- On a finite simple graph `G`, `quadraticEmbeddingConstant G` coincides with PaperLib's
`SimpleGraph.qec G`. -/
theorem quadraticEmbeddingConstant_eq_qec {V : Type*} [Fintype V] (G : SimpleGraph V) :
    quadraticEmbeddingConstant G = G.qec := by
  have hqecSet : qecSet G =
      (fun f : V → ℝ ↦ dotProduct f ((G.distanceMatrix ℝ) *ᵥ f)) '' SimpleGraph.qecSphere V := by
    ext r
    simp only [mem_qecSet_iff, Set.mem_image, SimpleGraph.mem_qecSphere_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⇑f, ⟨sum_sq_eq_one_of_mem_zeroOneFinsupp hf, sum_eq_zero_of_mem_zeroOneFinsupp hf⟩,
        (distQuadForm_eq_dotProduct_mulVec G f).symm⟩
    · rintro ⟨f, ⟨hsq, hsum⟩, rfl⟩
      classical
      let g : V →₀ ℝ := Finsupp.equivFunOnFinite.symm f
      have hg_mem : g ∈ zeroOneFinsupp V := by
        rw [mem_zeroOneFinsupp_iff, Finsupp.sum_fintype g (fun _ c ↦ c) (fun _ ↦ rfl),
          Finsupp.sum_fintype g (fun _ c ↦ c ^ 2) (fun _ ↦ by norm_num)]
        exact ⟨hsum, hsq⟩
      exact ⟨g, hg_mem, distQuadForm_eq_dotProduct_mulVec G g⟩
  rw [quadraticEmbeddingConstant_def, hqecSet, SimpleGraph.qec_def]

/-- An isometric embedding `e : V ↪ W` from `G` into `H` (`∀ u v, H.dist (e u) (e v) = G.dist u v`)
includes `qecSet G` inside `qecSet H`. -/
theorem qecSet_subset_of_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {e : V ↪ W} (he : ∀ u v, H.dist (e u) (e v) = G.dist u v) :
    qecSet G ⊆ qecSet H := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f.embDomain e, embDomain_mem_zeroOneFinsupp e hf,
    distQuadForm_embDomain_of_dist_eq he f⟩

/-- Isometric subgraph monotonicity of `erealQuadraticEmbeddingConstant`. -/
theorem erealQuadraticEmbeddingConstant_le_of_dist_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {e : V ↪ W} (he : ∀ u v, H.dist (e u) (e v) = G.dist u v) :
    erealQuadraticEmbeddingConstant G ≤ erealQuadraticEmbeddingConstant H :=
  sSup_le_sSup (Set.image_mono (qecSet_subset_of_dist_eq he))

/-- Boundedness above of `qecSet H` pulls back along any isometric embedding into `H`. -/
theorem bddAbove_qecSet_of_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {e : V ↪ W} (he : ∀ u v, H.dist (e u) (e v) = G.dist u v) (hbdd : BddAbove (qecSet H)) :
    BddAbove (qecSet G) :=
  hbdd.mono (qecSet_subset_of_dist_eq he)

/-- Isometric subgraph monotonicity of `quadraticEmbeddingConstant` when `[Nontrivial V]` and
`BddAbove (qecSet H)`. -/
theorem quadraticEmbeddingConstant_le_of_dist_eq {V W : Type*} [Nontrivial V] {G : SimpleGraph V}
    {H : SimpleGraph W} {e : V ↪ W} (he : ∀ u v, H.dist (e u) (e v) = G.dist u v)
    (hbdd : BddAbove (qecSet H)) :
    quadraticEmbeddingConstant G ≤ quadraticEmbeddingConstant H :=
  csSup_le_csSup hbdd (nonempty_qecSet G) (qecSet_subset_of_dist_eq he)

/-- Isometric subgraph monotonicity of `quadraticEmbeddingConstant` into a finite graph `H`. -/
theorem quadraticEmbeddingConstant_le_of_dist_eq_of_fintype {V W : Type*} [Nontrivial V]
    [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} {e : V ↪ W}
    (he : ∀ u v, H.dist (e u) (e v) = G.dist u v) :
    quadraticEmbeddingConstant G ≤ quadraticEmbeddingConstant H :=
  quadraticEmbeddingConstant_le_of_dist_eq he (bddAbove_qecSet_of_fintype H)

/-- Graph isomorphisms preserve `qecSet` identically. -/
theorem iso_qecSet_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    qecSet G = qecSet H :=
  Set.Subset.antisymm (qecSet_subset_of_dist_eq (e := e.toEquiv.toEmbedding) e.dist_eq)
    (qecSet_subset_of_dist_eq (e := e.symm.toEquiv.toEmbedding) e.symm.dist_eq)

/-- Graph isomorphisms preserve `erealQuadraticEmbeddingConstant`. -/
theorem iso_erealQuadraticEmbeddingConstant_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    erealQuadraticEmbeddingConstant G = erealQuadraticEmbeddingConstant H := by
  rw [erealQuadraticEmbeddingConstant_def, erealQuadraticEmbeddingConstant_def, iso_qecSet_eq e]

/-- Graph isomorphisms preserve `quadraticEmbeddingConstant`. -/
theorem iso_quadraticEmbeddingConstant_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    quadraticEmbeddingConstant G = quadraticEmbeddingConstant H := by
  rw [quadraticEmbeddingConstant_def, quadraticEmbeddingConstant_def, iso_qecSet_eq e]

end QuadraticEmbeddingConstant

/-! ### 4. Schoenberg–Obata Hilbert-Space Quadratic Embedding Theorem -/

section SchoenbergObata

universe u

private lemma posSemidef_gromov_distanceMatrix {V : Type u} {G : SimpleGraph V}
    (hG : TauCeti.IsConditionallyNegDef (G.distanceMatrix ℝ)) (x₀ : V) :
    Matrix.PosSemidef (Matrix.of fun x y : V ↦
      -(1 / 2 : ℝ) * ((G.dist x y : ℝ) - (G.dist x x₀ : ℝ) - (G.dist x₀ y : ℝ))) := by
  refine ⟨?_, fun f ↦ ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
      G.dist_comm (u := y) (v := x), G.dist_comm (u := y) (v := x₀),
      G.dist_comm (u := x₀) (v := x)]
    ring
  · classical
    let e : Fin (Fintype.card f.support) ≃ f.support := (Fintype.equivFin f.support).symm
    set n := Fintype.card f.support
    let x : Fin n → V := fun i ↦ (e i).1
    let a : Fin n → ℝ := fun i ↦ f (e i).1
    let S : ℝ := ∑ i : Fin n, a i
    let x' : Fin (n + 1) → V := Fin.cons x₀ x
    let a' : Fin (n + 1) → ℝ := Fin.cons (-S) a
    have ha' : ∑ p : Fin (n + 1), a' p = 0 := by
      simp only [Fin.sum_univ_succ, a', Fin.cons_zero, Fin.cons_succ, S, neg_add_cancel]
    have hnonpos := hG.fin_sum_nonpos x' ha'
    have hlhs : (∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
          a' p * a' q * G.distanceMatrix ℝ (x' p) (x' q)) =
        -S * (∑ j : Fin n, a j * (G.dist x₀ (x j) : ℝ)) -
          S * (∑ i : Fin n, a i * (G.dist (x i) x₀ : ℝ)) +
          ∑ i : Fin n, ∑ j : Fin n, a i * a j * (G.dist (x i) (x j) : ℝ) := by
      simp only [Fin.sum_univ_succ, x', a', Fin.cons_zero, Fin.cons_succ, distanceMatrix_apply,
        dist_self, Nat.cast_zero, mul_zero, zero_add, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin n, a i * -S * (G.dist (x i) x₀ : ℝ)) =
          -S * ∑ i : Fin n, a i * (G.dist (x i) x₀ : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : (∑ j : Fin n, -S * a j * (G.dist x₀ (x j) : ℝ)) =
          -S * ∑ j : Fin n, a j * (G.dist x₀ (x j) : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]
      ring
    have hrhs : (-2 * ∑ i : Fin n, ∑ j : Fin n, a i * a j *
          (-(1 / 2 : ℝ) *
            ((G.dist (x i) (x j) : ℝ) - (G.dist (x i) x₀ : ℝ) - (G.dist x₀ (x j) : ℝ)))) =
        (∑ i : Fin n, ∑ j : Fin n, a i * a j * (G.dist (x i) (x j) : ℝ)) -
          S * (∑ i : Fin n, a i * (G.dist (x i) x₀ : ℝ)) -
          S * (∑ j : Fin n, a j * (G.dist x₀ (x j) : ℝ)) := by
      have hterm (i j : Fin n) : -2 * (a i * a j *
            (-(1 / 2 : ℝ) *
              ((G.dist (x i) (x j) : ℝ) - (G.dist (x i) x₀ : ℝ) - (G.dist x₀ (x j) : ℝ)))) =
          a i * a j * (G.dist (x i) (x j) : ℝ) - (a i * (G.dist (x i) x₀ : ℝ)) * a j -
            a i * (a j * (G.dist x₀ (x j) : ℝ)) := by ring
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [S]
      ring
    have hfin : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j *
        (-(1 / 2 : ℝ) *
          ((G.dist (x i) (x j) : ℝ) - (G.dist (x i) x₀ : ℝ) - (G.dist x₀ (x j) : ℝ))) := by
      linarith
    refine hfin.trans_eq ?_
    rw [Finsupp.sum, ← Finset.sum_coe_sort f.support]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    rw [Finsupp.sum, ← Finset.sum_coe_sort f.support]
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    simp only [star_trivial, Matrix.of_apply, x, a]
    ring

/-- **Schoenberg's Hilbert-space quadratic embedding theorem for graphs**: the real distance matrix
`G.distanceMatrix ℝ` of a simple graph `G` on `V : Type u` is conditionally negative definite if
and only if `G` admits a map `φ : V → H` into a real Hilbert space `H : Type u` satisfying
`(G.dist x y : ℝ) = ‖φ x - φ y‖ ^ 2` for all `x, y : V`. -/
theorem isConditionallyNegDef_distanceMatrix_iff_exists_hilbert_embedding {V : Type u}
    (G : SimpleGraph V) :
    TauCeti.IsConditionallyNegDef (G.distanceMatrix ℝ) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (φ : V → H), ∀ x y : V, (G.dist x y : ℝ) = ‖φ x - φ y‖ ^ 2 := by
  constructor
  · intro hG
    rcases isEmpty_or_nonempty V with hEmpty | ⟨⟨x₀⟩⟩
    · let h0 : (0 : Matrix V V ℝ).PosSemidef := Matrix.PosSemidef.zero
      let : Fact (TauCeti.positiveDefiniteKernelOperator (0 : Matrix V V ℝ)).PosSemidef :=
        ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator h0⟩
      exact ⟨h0.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
        fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
    · let K : Matrix V V ℝ := Matrix.of fun x y : V ↦
        -(1 / 2 : ℝ) * ((G.dist x y : ℝ) - (G.dist x x₀ : ℝ) - (G.dist x₀ y : ℝ))
      have hK : K.PosSemidef := posSemidef_gromov_distanceMatrix hG x₀
      let : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
        ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
      refine ⟨hK.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
        hK.kolmogorovFeature, fun x y ↦ ?_⟩
      rw [hK.norm_kolmogorovFeature_sub_sq x y]
      simp only [RCLike.re_to_real, K, Matrix.of_apply, dist_self, Nat.cast_zero,
        G.dist_comm (u := x₀) (v := x), G.dist_comm (u := y) (v := x₀)]
      ring
  · rintro ⟨H, _, _, _, φ, hφ⟩
    exact (TauCeti.isConditionallyNegDef_norm_sub_sq.comp φ).congr fun x y ↦ by
      rw [distanceMatrix_apply, hφ x y]

private lemma finsupp_sum_finset_sum_linear {V : Type*} {ι : Type*} (s : Finset ι)
    (g : ι → V →₀ ℝ) (w : V → ℝ) :
    ((∑ i ∈ s, g i).sum fun u c ↦ w u * c) = ∑ i ∈ s, (g i).sum fun u c ↦ w u * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
      Finset.sum_insert ha, ih]

private lemma isConditionallyNegDef_distanceMatrix_iff_forall_zero_sum {V : Type*}
    (G : SimpleGraph V) :
    TauCeti.IsConditionallyNegDef (G.distanceMatrix ℝ) ↔
      ∀ f : V →₀ ℝ, (f.sum fun _ c ↦ c) = 0 → distQuadForm G f ≤ 0 := by
  constructor
  · intro hG f hf0
    have hc : ∑ a : f.support, f a.1 = 0 := by
      simpa [Finsupp.sum] using (Finset.sum_coe_sort f.support (fun u ↦ f u)).trans hf0
    have hle := hG.sum_nonpos (fun a : f.support ↦ a.1) hc
    have heq : distQuadForm G f =
        ∑ a : f.support, ∑ b : f.support, f a.1 * f b.1 * G.distanceMatrix ℝ a.1 b.1 := by
      rw [distQuadForm_def, Finsupp.sum, ← Finset.sum_coe_sort f.support]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finsupp.sum, ← Finset.sum_coe_sort f.support]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [distanceMatrix_apply]; ring
    exact heq.trans_le hle
  · intro h
    refine TauCeti.isConditionallyNegDef_iff.mpr
      ⟨fun x y ↦ by simp [G.dist_comm], fun n x c hc ↦ ?_⟩
    let f : V →₀ ℝ := ∑ i : Fin n, Finsupp.single (x i) (c i)
    have hf0 : (f.sum fun _ r ↦ r) = 0 := by
      have hlin := finsupp_sum_finset_sum_linear Finset.univ
        (fun i : Fin n ↦ Finsupp.single (x i) (c i)) (fun _ ↦ (1 : ℝ))
      simpa [f, hc] using hlin
    have hqf : distQuadForm G f =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * G.distanceMatrix ℝ (x i) (x j) := by
      have h1 : distQuadForm G f =
          f.sum fun u fu ↦ (f.sum fun v fv ↦ (G.dist u v : ℝ) * fv) * fu := by
        rw [distQuadForm_def]
        refine Finsupp.sum_congr fun u _ ↦ ?_
        rw [Finsupp.sum_mul]
        exact Finsupp.sum_congr fun v _ ↦ by ring
      rw [h1, finsupp_sum_finset_sum_linear Finset.univ
        (fun i : Fin n ↦ Finsupp.single (x i) (c i))
        (fun u ↦ f.sum fun v fv ↦ (G.dist u v : ℝ) * fv)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_single_index (by simp), finsupp_sum_finset_sum_linear Finset.univ
        (fun j : Fin n ↦ Finsupp.single (x j) (c j)) (fun v ↦ (G.dist (x i) v : ℝ)),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.sum_single_index (by simp), distanceMatrix_apply]
      ring
    exact hqf ▸ h f hf0

/-- **Obata's quadratic embedding criterion (general extended form)**: for any simple graph `G`
(finite or infinite), `G.distanceMatrix ℝ` is conditionally negative definite if and only if
`erealQuadraticEmbeddingConstant G ≤ 0`. -/
theorem isConditionallyNegDef_distanceMatrix_iff_erealQuadraticEmbeddingConstant_nonpos {V : Type*}
    (G : SimpleGraph V) :
    TauCeti.IsConditionallyNegDef (G.distanceMatrix ℝ) ↔
      erealQuadraticEmbeddingConstant G ≤ 0 := by
  have h0 : (0 : EReal) = ((0 : ℝ) : EReal) := rfl
  rw [isConditionallyNegDef_distanceMatrix_iff_forall_zero_sum, h0,
    erealQuadraticEmbeddingConstant_le_coe_iff]
  simp only [zero_mul]

/-- On any nontrivial vertex type `V`, `G.distanceMatrix ℝ` is conditionally negative definite if
and only if `qecSet G` is bounded above in `ℝ` and `quadraticEmbeddingConstant G ≤ 0`. -/
theorem isConditionallyNegDef_distanceMatrix_iff_bddAbove_and_nonpos
    {V : Type*} [Nontrivial V] (G : SimpleGraph V) :
    TauCeti.IsConditionallyNegDef (G.distanceMatrix ℝ) ↔
      BddAbove (qecSet G) ∧ quadraticEmbeddingConstant G ≤ 0 := by
  rw [isConditionallyNegDef_distanceMatrix_iff_erealQuadraticEmbeddingConstant_nonpos]
  constructor
  · intro hle
    have hforall : ∀ f ∈ zeroOneFinsupp V, distQuadForm G f ≤ 0 := fun f hf ↦
      EReal.coe_le_coe_iff.mp ((erealQuadraticEmbeddingConstant_le_iff G).mp hle f hf)
    have hbdd : BddAbove (qecSet G) := bddAbove_qecSet_of_forall_le hforall
    exact ⟨hbdd, (quadraticEmbeddingConstant_le_iff hbdd).mpr hforall⟩
  · rintro ⟨hbdd, hle⟩
    rw [← coe_quadraticEmbeddingConstant_eq hbdd]
    exact EReal.coe_le_coe_iff.mpr hle

/-- Under `BddAbove (qecSet G)` on a nontrivial vertex type, `G.distanceMatrix ℝ` is conditionally
negative definite if and only if `quadraticEmbeddingConstant G ≤ 0`. -/
theorem isConditionallyNegDef_distanceMatrix_iff_quadraticEmbeddingConstant_nonpos
    {V : Type*} [Nontrivial V] {G : SimpleGraph V} (hbdd : BddAbove (qecSet G)) :
    TauCeti.IsConditionallyNegDef (G.distanceMatrix ℝ) ↔ quadraticEmbeddingConstant G ≤ 0 := by
  rw [isConditionallyNegDef_distanceMatrix_iff_bddAbove_and_nonpos]
  exact and_iff_right hbdd

/-- On a nontrivial finite simple graph `G`, `G.distanceMatrix ℝ` is conditionally negative
definite if and only if `quadraticEmbeddingConstant G ≤ 0`. -/
theorem isConditionallyNegDef_distanceMatrix_iff_nonpos_of_fintype
    {V : Type*} [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    TauCeti.IsConditionallyNegDef (G.distanceMatrix ℝ) ↔ quadraticEmbeddingConstant G ≤ 0 :=
  isConditionallyNegDef_distanceMatrix_iff_quadraticEmbeddingConstant_nonpos
    (bddAbove_qecSet_of_fintype G)

/-- **Obata's Hilbert-space quadratic embedding criterion (general form)**: an arbitrary simple
graph `G` on `V : Type u` admits a Hilbert-space quadratic embedding if and only if
`erealQuadraticEmbeddingConstant G ≤ 0`. -/
theorem erealQuadraticEmbeddingConstant_nonpos_iff_exists_hilbert_embedding {V : Type u}
    (G : SimpleGraph V) :
    erealQuadraticEmbeddingConstant G ≤ 0 ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (φ : V → H), ∀ x y : V, (G.dist x y : ℝ) = ‖φ x - φ y‖ ^ 2 :=
  (isConditionallyNegDef_distanceMatrix_iff_erealQuadraticEmbeddingConstant_nonpos G).symm.trans
    (isConditionallyNegDef_distanceMatrix_iff_exists_hilbert_embedding G)

/-- **Obata's Hilbert-space quadratic embedding criterion (finite graphs)**: a nontrivial finite
simple graph `G` on `V : Type u` admits a Hilbert-space quadratic embedding if and only if
`quadraticEmbeddingConstant G ≤ 0`. -/
theorem quadraticEmbeddingConstant_nonpos_iff_exists_hilbert_embedding_of_fintype {V : Type u}
    [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    quadraticEmbeddingConstant G ≤ 0 ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (φ : V → H), ∀ x y : V, (G.dist x y : ℝ) = ‖φ x - φ y‖ ^ 2 :=
  (isConditionallyNegDef_distanceMatrix_iff_nonpos_of_fintype G).symm.trans
    (isConditionallyNegDef_distanceMatrix_iff_exists_hilbert_embedding G)

end SchoenbergObata

/-! ### 5. Attainment and the Obata–Zakiyyah Distance Eigenvalue Sandwich -/

section EigenvalueSandwich

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- On any nontrivial finite simple graph `G`, the supremum `quadraticEmbeddingConstant G` is
attained at some `f ∈ zeroOneFinsupp V`. -/
theorem exists_mem_zeroOneFinsupp_distQuadForm_eq_quadraticEmbeddingConstant {V : Type*}
    [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    ∃ f ∈ zeroOneFinsupp V, distQuadForm G f = quadraticEmbeddingConstant G := by
  cases nonempty_fintype V
  classical
  let S : Set (EuclideanSpace ℝ V) :=
    Metric.sphere 0 1 ∩ {x : EuclideanSpace ℝ V | ∑ v : V, x v = 0}
  have hclosed_zero : IsClosed {x : EuclideanSpace ℝ V | ∑ v : V, x v = 0} :=
    isClosed_eq (continuous_sum_finset Finset.univ fun v _ ↦ PiLp.continuous_apply 2 _ v)
      continuous_const
  have hS_compact : IsCompact S := (isCompact_sphere 0 1).inter_right hclosed_zero
  have hmem_S : ∀ g : V →₀ ℝ, g ∈ zeroOneFinsupp V → WithLp.toLp 2 (⇑g) ∈ S := fun g hg ↦ by
    refine ⟨Metric.mem_sphere.mpr ?_, sum_eq_zero_of_mem_zeroOneFinsupp hg⟩
    rw [dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (⇑g)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact sum_sq_eq_one_of_mem_zeroOneFinsupp hg
    exact (sq_eq_one_iff.mp hsq).resolve_right fun hneg ↦ by
      linarith [norm_nonneg (WithLp.toLp 2 (⇑g))]
  obtain ⟨f₀, hf₀⟩ := nonempty_zeroOneFinsupp (V := V)
  let Q : EuclideanSpace ℝ V → ℝ := fun x ↦ ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * x u * x v
  have hQ_cont : Continuous Q :=
    continuous_sum_finset Finset.univ fun u _ ↦
      continuous_sum_finset Finset.univ fun v _ ↦
        ((continuous_const.mul (PiLp.continuous_apply 2 _ u)).mul (PiLp.continuous_apply 2 _ v))
  obtain ⟨x, hxS, hxMax⟩ := hS_compact.exists_isMaxOn ⟨WithLp.toLp 2 (⇑f₀), hmem_S f₀ hf₀⟩
    hQ_cont.continuousOn
  let f : V →₀ ℝ := Finsupp.equivFunOnFinite.symm x.ofLp
  have hf_coe : (⇑f : V → ℝ) = x.ofLp := Finsupp.equivFunOnFinite.apply_symm_apply x.ofLp
  have hf_mem : f ∈ zeroOneFinsupp V := by
    refine ⟨?_, ?_⟩
    · rw [Finsupp.sum_fintype f (fun _ c ↦ c) (fun _ ↦ rfl), hf_coe]; exact hxS.2
    · rw [Finsupp.sum_fintype f (fun _ c ↦ c ^ 2) (fun _ ↦ by norm_num), hf_coe]
      have hnorm1 : ‖x‖ = 1 := by simpa using Metric.mem_sphere.mp hxS.1
      simpa [hnorm1] using (EuclideanSpace.real_norm_sq_eq x).symm
  refine ⟨f, hf_mem, le_antisymm (distQuadForm_le_quadraticEmbeddingConstant_of_fintype G hf_mem)
    (quadraticEmbeddingConstant_le_iff_of_fintype G |>.mpr fun g hg ↦ ?_)⟩
  have hle : Q (WithLp.toLp 2 (⇑g)) ≤ Q x := hxMax (hmem_S g hg)
  simpa only [Q, distQuadForm_eq_sum_fintype, hf_coe] using hle

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Obata–Zakiyyah lower bound**: for any finite simple graph `G` with `2 ≤ Fintype.card V`,
the second distance eigenvalue satisfies
`distEigenvalues G ⟨1, h2⟩ ≤ quadraticEmbeddingConstant G`. -/
theorem distEigenvalues_one_le_quadraticEmbeddingConstant (G : SimpleGraph V)
    (h2 : 2 ≤ Fintype.card V) :
    distEigenvalues G ⟨1, h2⟩ ≤ quadraticEmbeddingConstant G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let hH := G.isHermitian_distanceMatrix ℝ
  let b := hH.eigenvectorBasis
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, h2⟩
  have hi : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let v₀ : V → ℝ := (b (e i₀)).ofLp
  let v₁ : V → ℝ := (b (e i₁)).ofLp
  have hv₀₀ : v₀ ⬝ᵥ v₀ = 1 := by
    have h1 : ‖b (e i₀)‖ ^ 2 = 1 := by rw [b.orthonormal.1 (e i₀), one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h1
    simpa [dotProduct, sq, v₀] using h1
  have hv₁₁ : v₁ ⬝ᵥ v₁ = 1 := by
    have h1 : ‖b (e i₁)‖ ^ 2 = 1 := by rw [b.orthonormal.1 (e i₁), one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h1
    simpa [dotProduct, sq, v₁] using h1
  have hv₀₁ : v₀ ⬝ᵥ v₁ = 0 := by
    have h0 : ⟪b (e i₀), b (e i₁)⟫ = 0 := b.orthonormal.2 (e.injective.ne hi)
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h0
  have hv₁₀ : v₁ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm, hv₀₁]
  have heig₀ : G.distanceMatrix ℝ *ᵥ v₀ = distEigenvalues G i₀ • v₀ := by
    have hm := hH.mulVec_eigenvectorBasis (e i₀)
    have hval : hH.eigenvalues (e i₀) = distEigenvalues G i₀ := by
      simp [Matrix.IsHermitian.eigenvalues, distEigenvalues_def, e]
    rwa [hval] at hm
  have heig₁ : G.distanceMatrix ℝ *ᵥ v₁ = distEigenvalues G i₁ • v₁ := by
    have hm := hH.mulVec_eigenvectorBasis (e i₁)
    have hval : hH.eigenvalues (e i₁) = distEigenvalues G i₁ := by
      simp [Matrix.IsHermitian.eigenvalues, distEigenvalues_def, e]
    rwa [hval] at hm
  have hle_eig : distEigenvalues G i₁ ≤ distEigenvalues G i₀ :=
    distEigenvalues_antitone G (Fin.mk_le_mk.mpr (Nat.zero_le _))
  let s₀ : ℝ := ∑ x : V, v₀ x
  let s₁ : ℝ := ∑ x : V, v₁ x
  have hhom := (quadraticEmbeddingConstant_le_iff_forall_sum_eq_zero G).mp le_rfl
  by_cases hs₁ : s₁ = 0
  · have hq := hhom v₁ hs₁
    have hdot : (∑ x : V, ∑ y : V, (G.dist x y : ℝ) * v₁ x * v₁ y) = distEigenvalues G i₁ := by
      have hmv : v₁ ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v₁) =
          ∑ x : V, ∑ y : V, (G.dist x y : ℝ) * v₁ x * v₁ y := by
        simp only [dotProduct, Matrix.mulVec, distanceMatrix_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [← hmv, heig₁, dotProduct_smul, smul_eq_mul, hv₁₁, mul_one]
    have hnorm1 : ∑ x : V, v₁ x ^ 2 = 1 := by simpa [dotProduct, sq] using hv₁₁
    rw [hdot, hnorm1, mul_one] at hq
    exact hq
  · let w : V → ℝ := s₁ • v₀ - s₀ • v₁
    have hw_sum : ∑ x : V, w x = 0 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, s₀, s₁]
      ring
    have hw_sq : ∑ x : V, w x ^ 2 = s₁ ^ 2 + s₀ ^ 2 := by
      have hww : w ⬝ᵥ w = ∑ x : V, w x ^ 2 := by simp [dotProduct, sq]
      rw [← hww]
      simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv₀₀, hv₁₁, hv₀₁, hv₁₀]
      ring
    have hw_pos : 0 < s₁ ^ 2 + s₀ ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs₁) (sq_nonneg s₀)
    have hw_quad : (∑ x : V, ∑ y : V, (G.dist x y : ℝ) * w x * w y) =
        s₁ ^ 2 * distEigenvalues G i₀ + s₀ ^ 2 * distEigenvalues G i₁ := by
      have hmv : w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ w) =
          ∑ x : V, ∑ y : V, (G.dist x y : ℝ) * w x * w y := by
        simp only [dotProduct, Matrix.mulVec, distanceMatrix_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [← hmv]
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, heig₀, heig₁, sub_dotProduct,
        dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv₀₀, hv₁₁, hv₀₁, hv₁₀]
      ring
    have hq := hhom w hw_sum
    rw [hw_quad, hw_sq] at hq
    have hlow : distEigenvalues G i₁ * (s₁ ^ 2 + s₀ ^ 2) ≤
        s₁ ^ 2 * distEigenvalues G i₀ + s₀ ^ 2 * distEigenvalues G i₁ := by
      nlinarith [sq_nonneg s₁]
    exact le_of_mul_le_mul_right (hlow.trans hq) hw_pos

/-- General Rayleigh upper bound `quadraticEmbeddingConstant G ≤ distEigenvalues G ⟨0, _⟩` for any
(not necessarily connected) finite simple graph with `2 ≤ Fintype.card V`. -/
theorem quadraticEmbeddingConstant_le_distEigenvalues_zero (G : SimpleGraph V)
    (h2 : 2 ≤ Fintype.card V) :
    quadraticEmbeddingConstant G ≤ distEigenvalues G ⟨0, by omega⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine (quadraticEmbeddingConstant_le_iff_of_fintype G).mpr fun f hf ↦ ?_
  rw [distQuadForm_eq_dotProduct_mulVec]
  have h1 : (⇑f) ⬝ᵥ (⇑f) = 1 := by
    simpa [dotProduct, sq] using sum_sq_eq_one_of_mem_zeroOneFinsupp hf
  simpa only [h1, mul_one] using
    dotProduct_distanceMatrix_mulVec_le_distEigenvalues_zero G (by omega) (⇑f)

/-- **Obata–Zakiyyah strict upper bound**: for any *connected* finite simple graph `G` with
`2 ≤ Fintype.card V`, `quadraticEmbeddingConstant G < distEigenvalues G ⟨0, _⟩`. -/
theorem connected_quadraticEmbeddingConstant_lt_distEigenvalues_zero {G : SimpleGraph V}
    (hG : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    quadraticEmbeddingConstant G < distEigenvalues G ⟨0, by omega⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨f, hf, hf_eq⟩ := exists_mem_zeroOneFinsupp_distQuadForm_eq_quadraticEmbeddingConstant G
  have hsum0 := sum_eq_zero_of_mem_zeroOneFinsupp hf
  have hsum2 := sum_sq_eq_one_of_mem_zeroOneFinsupp hf
  have hex_ne : ∃ w : V, f w ≠ 0 := by by_contra! hall; simp [hall] at hsum2
  obtain ⟨w, hfw⟩ := hex_ne
  have hex_pos : ∃ u : V, 0 < f u := by
    by_contra! hnonpos
    have hneg_zero : ∑ x : V, -f x = 0 := by rw [Finset.sum_neg_distrib, hsum0, neg_zero]
    have hw0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun x : V ↦ -f x)
      fun x _ ↦ neg_nonneg.mpr (hnonpos x)).mp hneg_zero w (Finset.mem_univ w)
    exact hfw (neg_eq_zero.mp hw0)
  have hex_neg : ∃ v : V, f v < 0 := by
    by_contra! hnonneg
    have hw0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun x : V ↦ f x)
      fun x _ ↦ hnonneg x).mp hsum0 w (Finset.mem_univ w)
    exact hfw hw0
  obtain ⟨u, hfu⟩ := hex_pos
  obtain ⟨v, hfv⟩ := hex_neg
  have huv : u ≠ v := fun h ↦ by linarith [h ▸ hfu]
  have hdist_pos : 0 < (G.dist u v : ℝ) := Nat.cast_pos.mpr (hG.pos_dist_of_ne huv)
  let g : V → ℝ := fun x ↦ |f x|
  have hterm_le : ∀ x y : V, (G.dist x y : ℝ) * f x * f y ≤ (G.dist x y : ℝ) * g x * g y :=
    fun x y ↦ by
      have habs : f x * f y ≤ g x * g y := (le_abs_self (f x * f y)).trans_eq (abs_mul _ _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg _)
  have hterm_lt : (G.dist u v : ℝ) * f u * f v < (G.dist u v : ℝ) * g u * g v := by
    have hprod_lt : f u * f v < g u * g v :=
      (mul_neg_of_pos_of_neg hfu hfv).trans (mul_pos (abs_pos.mpr hfu.ne') (abs_pos.mpr hfv.ne))
    simpa only [mul_assoc] using mul_lt_mul_of_pos_left hprod_lt hdist_pos
  have hrow_lt : ∑ y : V, (G.dist u y : ℝ) * f u * f y <
      ∑ y : V, (G.dist u y : ℝ) * g u * g y :=
    Finset.sum_lt_sum (fun y _ ↦ hterm_le u y) ⟨v, Finset.mem_univ v, hterm_lt⟩
  have hsum_lt : distQuadForm G f < g ⬝ᵥ (G.distanceMatrix ℝ *ᵥ g) := by
    rw [distQuadForm_eq_sum_fintype]
    have hmv : g ⬝ᵥ (G.distanceMatrix ℝ *ᵥ g) = ∑ x : V, ∑ y : V, (G.dist x y : ℝ) * g x * g y := by
      simp only [dotProduct, Matrix.mulVec, distanceMatrix_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hmv]
    exact Finset.sum_lt_sum (fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hterm_le x y)
      ⟨u, Finset.mem_univ u, hrow_lt⟩
  have hg_norm : g ⬝ᵥ g = 1 :=
    (Finset.sum_congr rfl fun x _ ↦ by simp [g, ← sq, sq_abs]).trans hsum2
  have hray := dotProduct_distanceMatrix_mulVec_le_distEigenvalues_zero G (by omega) g
  rw [hg_norm, mul_one] at hray
  exact (hf_eq ▸ hsum_lt).trans_le hray

end EigenvalueSandwich

end Papers.arxiv_2201_01351
