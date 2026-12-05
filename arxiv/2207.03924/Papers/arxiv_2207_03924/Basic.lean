module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stewart Fabila-Carrasco, Fernando
   Lledó, Olaf Post, "Isospectral graphs via spectral bracketing", arXiv:2207.03924,
   https://arxiv.org/abs/2207.03924, DOI: https://doi.org/10.1016/j.laa.2024.04.027. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedContraction
public import PaperLib.Combinatorics.SpectralGraph.NormalizedSignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.NormalizedSubdivision

/-!
# Discrete Graphs and Their Standard Laplacians

Formalizes Section 2 of Fabila-Carrasco, Lledó, and Post
(`arXiv:2207.03924v1`): simple finite graphs without isolated vertices, degree lists as isomorphism
invariants, vertex contractions, the degree-weighted inner product space
$\ell^2(V, \deg)$, the standard and signless standard Laplacians $\Delta_G$ and $\Delta_{G^+}$,
their matrix representations in the normalized vertex basis, and their ordered spectra
$\sigma(G)$ and $\sigma(G^+)$ in $[0, 2]$.

## Main declarations

- `Papers.arxiv_2207_03924.graphOrder`, `Papers.arxiv_2207_03924.vertexDegree`,
  `Papers.arxiv_2207_03924.HasNoIsolatedVertices`, `Papers.arxiv_2207_03924.degreeList`,
  `Papers.arxiv_2207_03924.isEmpty_iso_of_degreeList_ne`
- `Papers.arxiv_2207_03924.contractGraph`, `Papers.arxiv_2207_03924.shrinkingNumber`,
  `Papers.arxiv_2207_03924.IsAdmissibleContraction`
- `Papers.arxiv_2207_03924.degreeInner`, `Papers.arxiv_2207_03924.degreeNormSq`,
  `Papers.arxiv_2207_03924.degreeInner_self_eq_degreeNormSq`,
  `Papers.arxiv_2207_03924.degreeInner_comm`,
  `Papers.arxiv_2207_03924.degreeInner_nonneg`,
  `Papers.arxiv_2207_03924.standardLaplacian`,
  `Papers.arxiv_2207_03924.signlessStandardLaplacian`,
  `Papers.arxiv_2207_03924.standardLaplacian_const`,
  `Papers.arxiv_2207_03924.signlessStandardLaplacian_const`,
  `Papers.arxiv_2207_03924.degreeInner_standardLaplacian_symm`,
  `Papers.arxiv_2207_03924.degreeInner_signlessStandardLaplacian_symm`,
  `Papers.arxiv_2207_03924.degreeBasisVec`,
  `Papers.arxiv_2207_03924.degreeInner_degreeBasisVec_standardLaplacian`,
  `Papers.arxiv_2207_03924.degreeInner_degreeBasisVec_signlessStandardLaplacian`
- `Papers.arxiv_2207_03924.laplacianSpectrum`, `Papers.arxiv_2207_03924.signlessSpectrum`,
  `Papers.arxiv_2207_03924.laplacianSpectrum_mem_Icc`,
  `Papers.arxiv_2207_03924.signlessSpectrum_mem_Icc`,
  `Papers.arxiv_2207_03924.count_zero_laplacianSpectrum_eq_one_iff`,
  `Papers.arxiv_2207_03924.two_mem_signlessSpectrum`,
  `Papers.arxiv_2207_03924.two_mem_laplacianSpectrum_iff_isBipartite`,
  `Papers.arxiv_2207_03924.mem_laplacianSpectrum_iff_exists_eigenfunction`,
  `Papers.arxiv_2207_03924.mem_signlessSpectrum_iff_exists_eigenfunction`

## Source correspondence

Corresponds to `main.tex` Section 2: `\label{def:contraction}`, Eq. `\eqref{eq:DML}`, Eq.
`\eqref{eq:DML+}`,
and Eq. `\eqref{eq:DML'}`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_03924

open Finset Matrix SimpleGraph

/-! ### 2.1 Discrete Graphs, Degree Lists, and Vertex Contraction -/

section DiscreteGraphs

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Order `|G| := |V|` of a finite simple graph `G`. -/
def graphOrder (_G : SimpleGraph V) : ℕ := Fintype.card V

omit [Fintype V] in
/-- Definitional expansion of `graphOrder`. -/
lemma graphOrder_def [Fintype V] : graphOrder G = Fintype.card V := rfl

/-- Degree `deg_G v` of a vertex `v` in a finite simple graph `G`. -/
def vertexDegree [DecidableRel G.Adj] (v : V) : ℕ := G.degree v

/-- Standing assumption of Section 2.1: `G` has no isolated vertices (`deg_G v > 0` for all
`v ∈ V`). -/
def HasNoIsolatedVertices [DecidableRel G.Adj] : Prop := ∀ v : V, 0 < G.degree v

/-- Definitional expansion of `HasNoIsolatedVertices`. -/
lemma hasNoIsolatedVertices_def [DecidableRel G.Adj] :
    HasNoIsolatedVertices G = ∀ v : V, 0 < G.degree v := rfl

/-- Nondecreasing sorted degree list `deg G = (deg v_1, ..., deg v_n)` of a finite simple graph
`G`. -/
def degreeList [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v ↦ G.degree v).sort (· ≤ ·)

/-- Definitional expansion of `degreeList`. -/
lemma degreeList_def [DecidableRel G.Adj] :
    degreeList G = (Finset.univ.val.map fun v ↦ G.degree v).sort (· ≤ ·) := rfl

/-- The length of `degreeList G` equals `graphOrder G`. -/
@[simp] lemma degreeList_length [DecidableRel G.Adj] :
    (degreeList G).length = graphOrder G := by
  simp [degreeList_def, graphOrder_def]

omit [Fintype V] in
/-- `degreeList G` is sorted in nondecreasing order. -/
lemma degreeList_pairwise_le [Finite V] [DecidableRel G.Adj] :
    let _ : Fintype V := Fintype.ofFinite V
    (degreeList G).Pairwise (· ≤ ·) := by
  let _ : Fintype V := Fintype.ofFinite V
  exact Multiset.pairwise_sort (Finset.univ.val.map fun v ↦ G.degree v) (· ≤ ·)

/-- The underlying multiset of `degreeList G` equals `Finset.univ.val.map G.degree`. -/
@[simp] lemma coe_degreeList [DecidableRel G.Adj] :
    ((degreeList G : List ℕ) : Multiset ℕ) = Finset.univ.val.map fun v ↦ G.degree v :=
  Multiset.sort_eq (Finset.univ.val.map fun v ↦ G.degree v) (· ≤ ·)

omit [Fintype V] in
/-- Graph isomorphisms preserve `degreeList`. -/
theorem Iso.degreeList_eq [Finite V] {W : Type*} [Finite W] {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : G₁ ≃g G₂) :
    let _ : Fintype V := Fintype.ofFinite V
    let _ : Fintype W := Fintype.ofFinite W
    degreeList G₁ = degreeList G₂ := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  change (Finset.univ.val.map fun v ↦ G₁.degree v).sort (· ≤ ·) =
    (Finset.univ.val.map fun w ↦ G₂.degree w).sort (· ≤ ·)
  congr 1
  have huniv : (Finset.univ : Finset W).val = Finset.univ.val.map φ := by
    have hmap : (Finset.univ.map φ.toEquiv.toEmbedding : Finset W) = Finset.univ :=
      Finset.eq_univ_of_forall fun w ↦ Finset.mem_map.mpr
        ⟨φ.symm w, Finset.mem_univ _, φ.apply_symm_apply w⟩
    exact (congrArg Finset.val hmap).symm
  rw [huniv, Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ ↦ (φ.degree_eq v).symm

omit [Fintype V] in
/-- Two graphs with different sorted degree lists cannot be isomorphic. -/
theorem isEmpty_iso_of_degreeList_ne [Finite V] {W : Type*} [Finite W] {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hne : let _ : Fintype V := Fintype.ofFinite V
      let _ : Fintype W := Fintype.ofFinite W
      degreeList G₁ ≠ degreeList G₂) : IsEmpty (G₁ ≃g G₂) :=
  ⟨fun φ ↦ hne (Iso.degreeList_eq φ)⟩

/-- Quotient graph `G / ~` obtained by contracting vertices along an equivalence relation
`r : Setoid V`. -/
def contractGraph (r : Setoid V) : SimpleGraph (Quotient r) :=
  G.contractVertices r

omit [Fintype V] in
/-- Definitional expansion of `contractGraph`. -/
lemma contractGraph_def (r : Setoid V) :
    contractGraph G r = G.contractVertices r := rfl

/-- Shrinking number `|G| - |G / ~|` of a vertex contraction. -/
def shrinkingNumber (r : Setoid V) [Fintype (Quotient r)] : ℕ :=
  graphOrder G - graphOrder (contractGraph G r)

/-- Definitional expansion of `shrinkingNumber`. -/
lemma shrinkingNumber_def (r : Setoid V) [Fintype (Quotient r)] :
    shrinkingNumber G r = Fintype.card V - Fintype.card (Quotient r) := rfl

/-- Admissibility condition that `r` respects simple graphs (no adjacent vertices are identified,
so `contractGraph G r` has no loops and preserves edge count). -/
def IsAdmissibleContraction (r : Setoid V) : Prop :=
  G.IsSimpleContraction r

omit [Fintype V] in
/-- Definitional expansion of `IsAdmissibleContraction`. -/
lemma isAdmissibleContraction_def (r : Setoid V) :
    IsAdmissibleContraction G r = G.IsSimpleContraction r := rfl

end DiscreteGraphs

/-! ### 2.2 Standard Laplacians and Orthonormal Basis Representation -/

section StandardLaplacians

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree-weighted inner product `⟪f, g⟫_{ℓ²(V, deg)} = ∑_{v ∈ V} f(v) g(v) deg v`. -/
def degreeInner (f g : V → ℝ) : ℝ :=
  ∑ v : V, f v * g v * (G.degree v : ℝ)

/-- Degree-weighted squared norm `‖f‖²_{ℓ²(V, deg)} = ∑_{v ∈ V} f(v)² deg v`. -/
def degreeNormSq (f : V → ℝ) : ℝ :=
  ∑ v : V, (f v) ^ 2 * (G.degree v : ℝ)

/-- The degree-weighted inner product of `f` with itself equals `degreeNormSq G f`. -/
theorem degreeInner_self_eq_degreeNormSq (f : V → ℝ) :
    degreeInner G f f = degreeNormSq G f := by
  simp only [degreeInner, degreeNormSq, sq]

/-- Symmetry of the degree-weighted inner product on `ℓ²(V, deg)`. -/
theorem degreeInner_comm (f g : V → ℝ) :
    degreeInner G f g = degreeInner G g f := by
  simp only [degreeInner]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- Nonnegativity of the degree-weighted inner product on `ℓ²(V, deg)`. -/
theorem degreeInner_nonneg (f : V → ℝ) : 0 ≤ degreeInner G f f := by
  rw [degreeInner_self_eq_degreeNormSq]
  exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg (f v)) (Nat.cast_nonneg _)

/-- Standard (normalized) discrete Laplacian `Δ_G` acting on `V → ℝ` (`\label{def:DML}`,
Eq. `\eqref{eq:DML}`). -/
noncomputable def standardLaplacian (f : V → ℝ) (v : V) : ℝ :=
  f v - (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, f u

/-- Signless standard discrete Laplacian `Δ_{G^+}` acting on `V → ℝ` (`\label{def:DML}`,
Eq. `\eqref{eq:DML+}`). -/
noncomputable def signlessStandardLaplacian (f : V → ℝ) (v : V) : ℝ :=
  f v + (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, f u

/-- Difference-sum formula `(Δ_G f)(v) = (deg v)⁻¹ ∑_{u ∈ N_v} (f(v) - f(u))` at any vertex of
positive degree (`\eqref{eq:DML}`). -/
theorem standardLaplacian_eq_one_div_degree_mul_sum {v : V} (hv : 0 < G.degree v) (f : V → ℝ) :
    standardLaplacian G f v =
      (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (f v - f u) := by
  have hdv : (G.degree v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv).ne'
  rw [standardLaplacian, Finset.sum_sub_distrib, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_sub]
  congr 1
  field_simp [hdv]

/-- Sum formula `(Δ_{G^+} f)(v) = (deg v)⁻¹ ∑_{u ∈ N_v} (f(v) + f(u))` at any vertex of
positive degree (`\eqref{eq:DML+}`). -/
theorem signlessStandardLaplacian_eq_one_div_degree_mul_sum {v : V} (hv : 0 < G.degree v)
    (f : V → ℝ) :
    signlessStandardLaplacian G f v =
      (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (f v + f u) := by
  have hdv : (G.degree v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv).ne'
  rw [signlessStandardLaplacian, Finset.sum_add_distrib, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_add]
  congr 1
  field_simp [hdv]

/-- Constant functions are `0`-eigenfunctions of `Δ_G` when `G` has no isolated vertices
(`\label{rem:DML}` item (b)). -/
theorem standardLaplacian_const (hdeg : HasNoIsolatedVertices G) (c : ℝ) :
    standardLaplacian G (fun _ ↦ c) = 0 := by
  ext v
  rw [standardLaplacian_eq_one_div_degree_mul_sum G (hdeg v)]
  simp

/-- Constant functions are `2`-eigenfunctions of `Δ_{G^+}` when `G` has no isolated vertices
(`\label{rem:DML}` item (b)). -/
theorem signlessStandardLaplacian_const (hdeg : HasNoIsolatedVertices G) (c : ℝ) :
    signlessStandardLaplacian G (fun _ ↦ c) = fun _ ↦ 2 * c := by
  ext v
  have hdv : (G.degree v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg v)).ne'
  rw [signlessStandardLaplacian_eq_one_div_degree_mul_sum G (hdeg v)]
  simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  field_simp [hdv]
  ring

private lemma sum_neighborFinset_mul_comm (f g : V → ℝ) :
    (∑ v : V, ∑ u ∈ G.neighborFinset v, f u * g v) =
      ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * g u := by
  classical
  have hL : (∑ v : V, ∑ u ∈ G.neighborFinset v, f u * g v) =
      ∑ v : V, ∑ u : V, if G.Adj v u then f u * g v else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  have hR : (∑ v : V, ∑ u ∈ G.neighborFinset v, f v * g u) =
      ∑ v : V, ∑ u : V, if G.Adj v u then f v * g u else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : G.Adj u v
  · simp [huv, huv.symm]
  · have hvu : ¬G.Adj v u := fun h ↦ huv h.symm
    simp [huv, hvu]

/-- Self-adjointness of `Δ_G` on `ℓ²(V, deg)`. -/
theorem degreeInner_standardLaplacian_symm (hdeg : HasNoIsolatedVertices G) (f g : V → ℝ) :
    degreeInner G (standardLaplacian G f) g = degreeInner G f (standardLaplacian G g) := by
  have hL : degreeInner G (standardLaplacian G f) g =
      (∑ v : V, f v * g v * (G.degree v : ℝ)) -
        ∑ v : V, ∑ u ∈ G.neighborFinset v, f u * g v := by
    simp only [degreeInner, standardLaplacian]
    have hterm : ∀ v : V, (f v - (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, f u) *
        g v * (G.degree v : ℝ) =
        f v * g v * (G.degree v : ℝ) - ∑ u ∈ G.neighborFinset v, f u * g v := fun v ↦ by
      have hdv : (G.degree v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg v)).ne'
      rw [sub_mul, sub_mul]
      congr 1
      calc
        (1 / (G.degree v : ℝ) * ∑ u ∈ G.neighborFinset v, f u) * g v * (G.degree v : ℝ)
            = ((G.degree v : ℝ) / (G.degree v : ℝ)) *
                ((∑ u ∈ G.neighborFinset v, f u) * g v) := by ring
        _ = (∑ u ∈ G.neighborFinset v, f u) * g v := by rw [div_self hdv, one_mul]
        _ = ∑ u ∈ G.neighborFinset v, f u * g v := Finset.sum_mul _ _ _
    simp_rw [hterm, Finset.sum_sub_distrib]
  have hR : degreeInner G f (standardLaplacian G g) =
      (∑ v : V, f v * g v * (G.degree v : ℝ)) -
        ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * g u := by
    simp only [degreeInner, standardLaplacian]
    have hterm : ∀ v : V, f v * (g v - (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, g u) *
        (G.degree v : ℝ) =
        f v * g v * (G.degree v : ℝ) - ∑ u ∈ G.neighborFinset v, f v * g u := fun v ↦ by
      have hdv : (G.degree v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg v)).ne'
      rw [mul_sub, sub_mul]
      congr 1
      calc
        f v * (1 / (G.degree v : ℝ) * ∑ u ∈ G.neighborFinset v, g u) * (G.degree v : ℝ)
            = ((G.degree v : ℝ) / (G.degree v : ℝ)) *
                (f v * ∑ u ∈ G.neighborFinset v, g u) := by ring
        _ = f v * ∑ u ∈ G.neighborFinset v, g u := by rw [div_self hdv, one_mul]
        _ = ∑ u ∈ G.neighborFinset v, f v * g u := Finset.mul_sum _ _ _
    simp_rw [hterm, Finset.sum_sub_distrib]
  rw [hL, hR, sum_neighborFinset_mul_comm]

/-- Self-adjointness of `Δ_{G^+}` on `ℓ²(V, deg)`. -/
theorem degreeInner_signlessStandardLaplacian_symm (hdeg : HasNoIsolatedVertices G)
    (f g : V → ℝ) :
    degreeInner G (signlessStandardLaplacian G f) g =
      degreeInner G f (signlessStandardLaplacian G g) := by
  have hL : degreeInner G (signlessStandardLaplacian G f) g =
      (∑ v : V, f v * g v * (G.degree v : ℝ)) +
        ∑ v : V, ∑ u ∈ G.neighborFinset v, f u * g v := by
    simp only [degreeInner, signlessStandardLaplacian]
    have hterm : ∀ v : V, (f v + (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, f u) *
        g v * (G.degree v : ℝ) =
        f v * g v * (G.degree v : ℝ) + ∑ u ∈ G.neighborFinset v, f u * g v := fun v ↦ by
      have hdv : (G.degree v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg v)).ne'
      rw [add_mul, add_mul]
      congr 1
      calc
        (1 / (G.degree v : ℝ) * ∑ u ∈ G.neighborFinset v, f u) * g v * (G.degree v : ℝ)
            = ((G.degree v : ℝ) / (G.degree v : ℝ)) *
                ((∑ u ∈ G.neighborFinset v, f u) * g v) := by ring
        _ = (∑ u ∈ G.neighborFinset v, f u) * g v := by rw [div_self hdv, one_mul]
        _ = ∑ u ∈ G.neighborFinset v, f u * g v := Finset.sum_mul _ _ _
    simp_rw [hterm, Finset.sum_add_distrib]
  have hR : degreeInner G f (signlessStandardLaplacian G g) =
      (∑ v : V, f v * g v * (G.degree v : ℝ)) +
        ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * g u := by
    simp only [degreeInner, signlessStandardLaplacian]
    have hterm : ∀ v : V, f v * (g v + (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, g u) *
        (G.degree v : ℝ) =
        f v * g v * (G.degree v : ℝ) + ∑ u ∈ G.neighborFinset v, f v * g u := fun v ↦ by
      have hdv : (G.degree v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg v)).ne'
      rw [mul_add, add_mul]
      congr 1
      calc
        f v * (1 / (G.degree v : ℝ) * ∑ u ∈ G.neighborFinset v, g u) * (G.degree v : ℝ)
            = ((G.degree v : ℝ) / (G.degree v : ℝ)) *
                (f v * ∑ u ∈ G.neighborFinset v, g u) := by ring
        _ = f v * ∑ u ∈ G.neighborFinset v, g u := by rw [div_self hdv, one_mul]
        _ = ∑ u ∈ G.neighborFinset v, f v * g u := Finset.mul_sum _ _ _
    simp_rw [hterm, Finset.sum_add_distrib]
  rw [hL, hR, sum_neighborFinset_mul_comm]

/-- Orthonormal basis vector `δ_v(u) = (deg v)^{-1/2}` if `u = v` and `0` otherwise
(`\label{rem:DML}` item (c)). -/
noncomputable def degreeBasisVec [DecidableEq V] (v u : V) : ℝ :=
  if u = v then (Real.sqrt (G.degree v))⁻¹ else 0

/-- Orthonormality of `{δ_v : v ∈ V}` in `ℓ²(V, deg)` when `G` has no isolated vertices. -/
theorem degreeInner_degreeBasisVec [DecidableEq V] (hdeg : HasNoIsolatedVertices G) (u v : V) :
    degreeInner G (degreeBasisVec G u) (degreeBasisVec G v) = if u = v then 1 else 0 := by
  dsimp only [degreeInner, degreeBasisVec]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte]
      have hdu : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hdeg u)
      have hsu : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr hdu).ne'
      have hsq : Real.sqrt (G.degree u) * Real.sqrt (G.degree u) = G.degree u :=
        Real.mul_self_sqrt hdu.le
      calc
        (Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree u))⁻¹ * (G.degree u : ℝ)
            = ((Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree u))⁻¹) *
                (Real.sqrt (G.degree u) * Real.sqrt (G.degree u)) := by rw [hsq]
        _ = 1 := by field_simp [hsu]
    · intro w _ hwu; simp [hwu]
    · intro hm; exact absurd (Finset.mem_univ u) hm
  · simp only [huv, ↓reduceIte]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hwu : w = u
    · subst hwu; simp [huv]
    · simp [hwu]

/-- Matrix representation of `Δ_G` in the orthonormal basis `{δ_v}` coincides with
`G.normLapMatrix` (`\label{rem:DML}` item (c), Eq. `\eqref{eq:DML'}`). -/
theorem degreeInner_degreeBasisVec_standardLaplacian [DecidableEq V]
    (hdeg : HasNoIsolatedVertices G) (u v : V) :
    degreeInner G (degreeBasisVec G u) (standardLaplacian G (degreeBasisVec G v)) =
      G.normLapMatrix u v := by
  have hdu : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hdeg u)
  have hdv : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (hdeg v)
  have hsu : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr hdu).ne'
  have hsv : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
  have hsqu : Real.sqrt (G.degree u) * Real.sqrt (G.degree u) = G.degree u :=
    Real.mul_self_sqrt hdu.le
  dsimp only [degreeInner]
  rw [Finset.sum_eq_single u]
  · dsimp only [degreeBasisVec, standardLaplacian]
    simp only [↓reduceIte]
    by_cases huv : u = v
    · subst huv
      rw [G.normLapMatrix_apply_self_of_degree_pos (hdeg u)]
      have hnsum : ∑ w ∈ G.neighborFinset u,
          (if w = u then (Real.sqrt (G.degree u))⁻¹ else 0) = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          have hne : w ≠ u := (G.ne_of_adj ((G.mem_neighborFinset u w).mp hw)).symm
          simp [hne]
      simp only [↓reduceIte, hnsum, mul_zero, sub_zero]
      calc
        (Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree u))⁻¹ * (G.degree u : ℝ)
            = ((Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree u))⁻¹) *
                (Real.sqrt (G.degree u) * Real.sqrt (G.degree u)) := by rw [hsqu]
        _ = 1 := by field_simp [hsu]
    · by_cases hadj : G.Adj u v
      · rw [G.normLapMatrix_apply_of_adj hadj]
        simp only [huv, ↓reduceIte]
        have hvmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
        have hnsum : ∑ w ∈ G.neighborFinset u,
            (if w = v then (Real.sqrt (G.degree v))⁻¹ else 0) =
            (Real.sqrt (G.degree v))⁻¹ := by
          rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hwv; simp [hwv]
          · intro hm; exact absurd hvmem hm
        rw [hnsum, Real.sqrt_mul hdu.le, mul_inv]
        calc
          (Real.sqrt (G.degree u))⁻¹ *
              (0 - (1 / (G.degree u : ℝ)) * (Real.sqrt (G.degree v))⁻¹) * (G.degree u : ℝ)
              = -(((Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree v))⁻¹) *
                  ((G.degree u : ℝ) / (G.degree u : ℝ))) := by ring
          _ = -((Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree v))⁻¹) := by
                rw [div_self (Nat.cast_ne_zero.mpr (hdeg u).ne'), mul_one]
      · rw [G.normLapMatrix_apply_of_ne_not_adj huv hadj]
        simp only [huv, ↓reduceIte]
        have hnsum : ∑ w ∈ G.neighborFinset u,
            (if w = v then (Real.sqrt (G.degree v))⁻¹ else 0) = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by
            have hwv : w ≠ v := fun h ↦ hadj (h ▸ (G.mem_neighborFinset u w).mp hw)
            simp [hwv]
        simp [hnsum]
  · intro w _ hwu; simp [degreeBasisVec, hwu]
  · intro hm; exact absurd (Finset.mem_univ u) hm

/-- Matrix representation of `Δ_{G^+}` in the orthonormal basis `{δ_v}` coincides with
`G.normSignlessLapMatrix` (`\label{rem:DML}` item (c), Eq. `\eqref{eq:DML'}`). -/
theorem degreeInner_degreeBasisVec_signlessStandardLaplacian [DecidableEq V]
    (hdeg : HasNoIsolatedVertices G) (u v : V) :
    degreeInner G (degreeBasisVec G u) (signlessStandardLaplacian G (degreeBasisVec G v)) =
      G.normSignlessLapMatrix u v := by
  have hdu : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hdeg u)
  have hdv : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (hdeg v)
  have hsu : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr hdu).ne'
  have hsqu : Real.sqrt (G.degree u) * Real.sqrt (G.degree u) = G.degree u :=
    Real.mul_self_sqrt hdu.le
  dsimp only [degreeInner]
  rw [Finset.sum_eq_single u]
  · dsimp only [degreeBasisVec, signlessStandardLaplacian]
    simp only [↓reduceIte]
    by_cases huv : u = v
    · subst huv
      rw [G.normSignlessLapMatrix_apply_self_of_degree_pos (hdeg u)]
      have hnsum : ∑ w ∈ G.neighborFinset u,
          (if w = u then (Real.sqrt (G.degree u))⁻¹ else 0) = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          have hne : w ≠ u := (G.ne_of_adj ((G.mem_neighborFinset u w).mp hw)).symm
          simp [hne]
      simp only [↓reduceIte, hnsum, mul_zero, add_zero]
      calc
        (Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree u))⁻¹ * (G.degree u : ℝ)
            = ((Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree u))⁻¹) *
                (Real.sqrt (G.degree u) * Real.sqrt (G.degree u)) := by rw [hsqu]
        _ = 1 := by field_simp [hsu]
    · by_cases hadj : G.Adj u v
      · rw [G.normSignlessLapMatrix_apply_of_adj hadj]
        simp only [huv, ↓reduceIte]
        have hvmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
        have hnsum : ∑ w ∈ G.neighborFinset u,
            (if w = v then (Real.sqrt (G.degree v))⁻¹ else 0) =
            (Real.sqrt (G.degree v))⁻¹ := by
          rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hwv; simp [hwv]
          · intro hm; exact absurd hvmem hm
        rw [hnsum, Real.sqrt_mul hdu.le, mul_inv]
        calc
          (Real.sqrt (G.degree u))⁻¹ *
              (0 + (1 / (G.degree u : ℝ)) * (Real.sqrt (G.degree v))⁻¹) * (G.degree u : ℝ)
              = (((Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree v))⁻¹) *
                  ((G.degree u : ℝ) / (G.degree u : ℝ))) := by ring
          _ = (Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree v))⁻¹ := by
                rw [div_self (Nat.cast_ne_zero.mpr (hdeg u).ne'), mul_one]
      · rw [G.normSignlessLapMatrix_apply_of_ne_not_adj huv hadj]
        simp only [huv, ↓reduceIte]
        have hnsum : ∑ w ∈ G.neighborFinset u,
            (if w = v then (Real.sqrt (G.degree v))⁻¹ else 0) = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by
            have hwv : w ≠ v := fun h ↦ hadj (h ▸ (G.mem_neighborFinset u w).mp hw)
            simp [hwv]
        simp [hnsum]
  · intro w _ hwu; simp [degreeBasisVec, hwu]
  · intro hm; exact absurd (Finset.mem_univ u) hm

/-! ### 2.3 Ordered Spectra `σ(G)` and `σ(G^+)` in `[0, 2]` -/

/-- Ordered spectrum `σ(G) = (λ_1(G), ..., λ_n(G))` of the standard Laplacian in ascending order
repeated according to multiplicity. -/
noncomputable def laplacianSpectrum [DecidableEq V] : List ℝ :=
  List.ofFn G.isHermitian_normLapMatrix.eigenvaluesInc

/-- Ordered spectrum `σ(G^+) = (λ_1(G^+), ..., λ_n(G^+))` of the signless standard Laplacian in
ascending order repeated according to multiplicity. -/
noncomputable def signlessSpectrum [DecidableEq V] : List ℝ :=
  List.ofFn G.isHermitian_normSignlessLapMatrix.eigenvaluesInc

/-- Definitional expansion of `laplacianSpectrum`. -/
lemma laplacianSpectrum_def [DecidableEq V] :
    laplacianSpectrum G = List.ofFn G.isHermitian_normLapMatrix.eigenvaluesInc := rfl

/-- Definitional expansion of `signlessSpectrum`. -/
lemma signlessSpectrum_def [DecidableEq V] :
    signlessSpectrum G = List.ofFn G.isHermitian_normSignlessLapMatrix.eigenvaluesInc := rfl

/-- Length of `laplacianSpectrum G` equals `graphOrder G`. -/
@[simp] lemma laplacianSpectrum_length [DecidableEq V] :
    (laplacianSpectrum G).length = graphOrder G := by
  simp [laplacianSpectrum, graphOrder_def]

/-- Length of `signlessSpectrum G` equals `graphOrder G`. -/
@[simp] lemma signlessSpectrum_length [DecidableEq V] :
    (signlessSpectrum G).length = graphOrder G := by
  simp [signlessSpectrum, graphOrder_def]

/-- Every eigenvalue in `σ(G)` lies in `[0, 2]` (`\label{rem:DML}` item (b)). -/
theorem laplacianSpectrum_mem_Icc [DecidableEq V] {lam : ℝ} (hlam : lam ∈ laplacianSpectrum G) :
    lam ∈ Set.Icc (0 : ℝ) 2 := by
  rw [laplacianSpectrum, List.mem_ofFn] at hlam
  obtain ⟨i, rfl⟩ := hlam
  exact ⟨G.eigenvaluesInc_normLapMatrix_nonneg i, G.eigenvaluesInc_normLapMatrix_le_two i⟩

/-- Every eigenvalue in `σ(G^+)` lies in `[0, 2]` (`\label{rem:DML}` item (b)). -/
theorem signlessSpectrum_mem_Icc [DecidableEq V] {lam : ℝ} (hlam : lam ∈ signlessSpectrum G) :
    lam ∈ Set.Icc (0 : ℝ) 2 := by
  rw [signlessSpectrum, List.mem_ofFn] at hlam
  obtain ⟨i, rfl⟩ := hlam
  exact ⟨G.eigenvaluesInc_normSignlessLapMatrix_nonneg i,
    G.eigenvaluesInc_normSignlessLapMatrix_le_two i⟩

/-- `0 ∈ σ(G)` for every nonempty finite simple graph (`\label{rem:DML}` item (b)). -/
theorem zero_mem_laplacianSpectrum [DecidableEq V] [Nonempty V] :
    (0 : ℝ) ∈ laplacianSpectrum G := by
  rw [laplacianSpectrum, List.mem_ofFn]
  exact ⟨⟨0, Fintype.card_pos⟩, G.eigenvaluesInc_zero_normLapMatrix_eq_zero⟩

/-- `0` is a simple eigenvalue in `σ(G)` if and only if `G` is connected (`\label{rem:DML}`
item (b)). -/
theorem count_zero_laplacianSpectrum_eq_one_iff [DecidableEq V] :
    (laplacianSpectrum G).count 0 = 1 ↔ G.Connected := by
  rw [← Multiset.coe_count]
  exact SimpleGraph.count_zero_eigenvaluesInc_normLapMatrix_eq_one_iff_connected G

/-- `2 ∈ σ(G^+)` for every nonempty graph without isolated vertices (`\label{rem:DML}`
item (b)). -/
theorem two_mem_signlessSpectrum [DecidableEq V] [Nonempty V] (hdeg : HasNoIsolatedVertices G) :
    (2 : ℝ) ∈ signlessSpectrum G := by
  rw [signlessSpectrum, List.mem_ofFn]
  exact ⟨⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
    G.eigenvaluesInc_last_normSignlessLapMatrix_eq_two hdeg⟩

/-- For a connected graph `G` with at least two vertices, `2 ∈ σ(G)` if and only if `G` is
bipartite (`\label{rem:DML}` item (b)). -/
theorem two_mem_laplacianSpectrum_iff_isBipartite [DecidableEq V] (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    (2 : ℝ) ∈ laplacianSpectrum G ↔ G.IsBipartite := by
  rw [laplacianSpectrum, List.mem_ofFn]
  exact hconn.two_mem_range_eigenvaluesInc_normLapMatrix_iff_isBipartite hn

/-- Multiset of `laplacianSpectrum G` equals `G.normLapMatrix.charpoly.roots`. -/
theorem coe_laplacianSpectrum_eq_roots_charpoly [DecidableEq V] :
    ((laplacianSpectrum G : List ℝ) : Multiset ℝ) = G.normLapMatrix.charpoly.roots :=
  G.isHermitian_normLapMatrix.multiset_ofFn_eigenvaluesInc_eq_roots_charpoly

/-- Multiset of `signlessSpectrum G` equals `G.normSignlessLapMatrix.charpoly.roots`. -/
theorem coe_signlessSpectrum_eq_roots_charpoly [DecidableEq V] :
    ((signlessSpectrum G : List ℝ) : Multiset ℝ) = G.normSignlessLapMatrix.charpoly.roots :=
  G.isHermitian_normSignlessLapMatrix.multiset_ofFn_eigenvaluesInc_eq_roots_charpoly

private lemma mem_roots_charpoly_iff_exists_mulVec {U : Type*} [Fintype U] [DecidableEq U]
    {A : Matrix U U ℝ} (hA : A.IsHermitian) (lam : ℝ) :
    lam ∈ A.charpoly.roots ↔ ∃ y : U → ℝ, y ≠ 0 ∧ A *ᵥ y = lam • y := by
  have hr : A.charpoly.roots = Multiset.map hA.eigenvalues Finset.univ.val := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.roots_charpoly_eq_eigenvalues
  constructor
  · intro hmem
    rw [hr, Multiset.mem_map] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    refine ⟨⇑(hA.eigenvectorBasis j),
      (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero j), ?_⟩
    simpa only [hj] using hA.mulVec_eigenvectorBasis j
  · rintro ⟨y, hy0, heig⟩
    have hmem : lam ∈ spectrum ℝ A := by
      rw [← Matrix.spectrum_toLin']
      exact (Module.End.hasEigenvalue_of_hasEigenvector (x := y)
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact heig),
          hy0⟩).mem_spectrum
    rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [hr, Multiset.mem_map]
    exact ⟨j, Finset.mem_univ j, hj⟩

private lemma normLapMatrix_mulVec_sqrtDeg_mul [DecidableEq V]
    (hdeg : HasNoIsolatedVertices G) (f : V → ℝ) (v : V) :
    (G.normLapMatrix *ᵥ (fun u ↦ Real.sqrt (G.degree u) * f u)) v =
      Real.sqrt (G.degree v) * standardLaplacian G f v := by
  have hdv_pos : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (hdeg v)
  have hsv : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr hdv_pos).ne'
  have hsqv : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) :=
    Real.mul_self_sqrt hdv_pos.le
  rw [Matrix.mulVec_apply_eq_sum]
  have hterm : ∀ u : V,
      G.normLapMatrix v u * (Real.sqrt (G.degree u) * f u) =
        (if u = v then Real.sqrt (G.degree v) * f v else 0) -
          (if u ∈ G.neighborFinset v then (Real.sqrt (G.degree v))⁻¹ * f u else 0) := by
    intro u
    by_cases huv : u = v
    · subst huv
      rw [G.normLapMatrix_apply_self_of_degree_pos (hdeg u)]
      have hnot : u ∉ G.neighborFinset u := G.notMem_neighborFinset_self u
      simp [hnot]
    · by_cases hadj : G.Adj v u
      · rw [G.normLapMatrix_apply_of_adj_eq_inv_mul hadj]
        have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
        have hdu_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hdeg u)
        have hsu : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr hdu_pos).ne'
        simp only [huv, ↓reduceIte, hmem]
        calc
          -(Real.sqrt (G.degree v) * Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree u) * f u)
              = -((Real.sqrt (G.degree v))⁻¹ *
                  ((Real.sqrt (G.degree u))⁻¹ * Real.sqrt (G.degree u)) * f u) := by
                rw [mul_inv]; ring
          _ = -((Real.sqrt (G.degree v))⁻¹ * f u) := by rw [inv_mul_cancel₀ hsu, mul_one]
          _ = 0 - (Real.sqrt (G.degree v))⁻¹ * f u := by ring
      · rw [G.normLapMatrix_apply_of_ne_not_adj (Ne.symm huv) hadj]
        have hnot : u ∉ G.neighborFinset v := fun h ↦ hadj ((G.mem_neighborFinset v u).mp h)
        simp [huv, hnot]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_sub_distrib,
    Finset.sum_ite_eq_of_mem' Finset.univ v _ (Finset.mem_univ v),
    Finset.sum_ite_mem Finset.univ (G.neighborFinset v) _, Finset.univ_inter,
    ← Finset.mul_sum]
  have hinv_eq : (Real.sqrt (G.degree v))⁻¹ = Real.sqrt (G.degree v) * (1 / (G.degree v : ℝ)) := by
    calc
      (Real.sqrt (G.degree v))⁻¹
          = (Real.sqrt (G.degree v) / Real.sqrt (G.degree v)) *
              (Real.sqrt (G.degree v))⁻¹ := by rw [div_self hsv, one_mul]
      _ = Real.sqrt (G.degree v) *
            (1 / (Real.sqrt (G.degree v) * Real.sqrt (G.degree v))) := by ring
      _ = Real.sqrt (G.degree v) * (1 / (G.degree v : ℝ)) := by rw [hsqv]
  rw [standardLaplacian, mul_sub]
  congr 1
  rw [hinv_eq, mul_assoc]

private lemma normSignlessLapMatrix_mulVec_sqrtDeg_mul [DecidableEq V]
    (hdeg : HasNoIsolatedVertices G) (f : V → ℝ) (v : V) :
    (G.normSignlessLapMatrix *ᵥ (fun u ↦ Real.sqrt (G.degree u) * f u)) v =
      Real.sqrt (G.degree v) * signlessStandardLaplacian G f v := by
  have hdv_pos : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (hdeg v)
  have hsv : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr hdv_pos).ne'
  have hsqv : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) :=
    Real.mul_self_sqrt hdv_pos.le
  rw [Matrix.mulVec_apply_eq_sum]
  have hterm : ∀ u : V,
      G.normSignlessLapMatrix v u * (Real.sqrt (G.degree u) * f u) =
        (if u = v then Real.sqrt (G.degree v) * f v else 0) +
          (if u ∈ G.neighborFinset v then (Real.sqrt (G.degree v))⁻¹ * f u else 0) := by
    intro u
    by_cases huv : u = v
    · subst huv
      rw [G.normSignlessLapMatrix_apply_self_of_degree_pos (hdeg u)]
      have hnot : u ∉ G.neighborFinset u := G.notMem_neighborFinset_self u
      simp [hnot]
    · by_cases hadj : G.Adj v u
      · rw [G.normSignlessLapMatrix_apply_of_adj_eq_inv_mul hadj]
        have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
        have hdu_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hdeg u)
        have hsu : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr hdu_pos).ne'
        simp only [huv, ↓reduceIte, hmem, zero_add]
        calc
          (Real.sqrt (G.degree v) * Real.sqrt (G.degree u))⁻¹ * (Real.sqrt (G.degree u) * f u)
              = (Real.sqrt (G.degree v))⁻¹ *
                  ((Real.sqrt (G.degree u))⁻¹ * Real.sqrt (G.degree u)) * f u := by
                rw [mul_inv]; ring
          _ = (Real.sqrt (G.degree v))⁻¹ * f u := by rw [inv_mul_cancel₀ hsu, mul_one]
      · rw [G.normSignlessLapMatrix_apply_of_ne_not_adj (Ne.symm huv) hadj]
        have hnot : u ∉ G.neighborFinset v := fun h ↦ hadj ((G.mem_neighborFinset v u).mp h)
        simp [huv, hnot]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_add_distrib,
    Finset.sum_ite_eq_of_mem' Finset.univ v _ (Finset.mem_univ v),
    Finset.sum_ite_mem Finset.univ (G.neighborFinset v) _, Finset.univ_inter,
    ← Finset.mul_sum]
  have hinv_eq : (Real.sqrt (G.degree v))⁻¹ = Real.sqrt (G.degree v) * (1 / (G.degree v : ℝ)) := by
    calc
      (Real.sqrt (G.degree v))⁻¹
          = (Real.sqrt (G.degree v) / Real.sqrt (G.degree v)) *
              (Real.sqrt (G.degree v))⁻¹ := by rw [div_self hsv, one_mul]
      _ = Real.sqrt (G.degree v) *
            (1 / (Real.sqrt (G.degree v) * Real.sqrt (G.degree v))) := by ring
      _ = Real.sqrt (G.degree v) * (1 / (G.degree v : ℝ)) := by rw [hsqv]
  rw [signlessStandardLaplacian, mul_add]
  congr 1
  rw [hinv_eq, mul_assoc]

private lemma exists_mulVec_iff_exists_eigenfunction
    (hdeg : HasNoIsolatedVertices G) (A : Matrix V V ℝ) (op : (V → ℝ) → V → ℝ)
    (hconj : ∀ f v, (A *ᵥ (fun u ↦ Real.sqrt (G.degree u) * f u)) v =
      Real.sqrt (G.degree v) * op f v)
    (lam : ℝ) :
    (∃ y : V → ℝ, y ≠ 0 ∧ A *ᵥ y = lam • y) ↔
      ∃ f : V → ℝ, f ≠ 0 ∧ op f = fun v ↦ lam * f v := by
  constructor
  · rintro ⟨y, hy0, heig⟩
    refine ⟨fun v ↦ (Real.sqrt (G.degree v))⁻¹ * y v, ?_, ?_⟩
    · intro hf0
      apply hy0
      ext v
      have hfv : (Real.sqrt (G.degree v))⁻¹ * y v = 0 := congrFun hf0 v
      have hsv : Real.sqrt (G.degree v) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
      exact (mul_eq_zero.mp hfv).resolve_left (inv_ne_zero hsv)
    · ext v
      have hsv : Real.sqrt (G.degree v) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
      have hyf : (fun u ↦ Real.sqrt (G.degree u) * ((Real.sqrt (G.degree u))⁻¹ * y u)) = y := by
        ext u
        have hsu : Real.sqrt (G.degree u) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u))).ne'
        rw [← mul_assoc, mul_inv_cancel₀ hsu, one_mul]
      have hmul := hconj (fun u ↦ (Real.sqrt (G.degree u))⁻¹ * y u) v
      rw [hyf, heig, Pi.smul_apply, smul_eq_mul] at hmul
      refine mul_left_cancel₀ hsv ?_
      dsimp only
      rw [← hmul]
      calc
        lam * y v
            = lam * ((Real.sqrt (G.degree v) * (Real.sqrt (G.degree v))⁻¹) * y v) := by
              rw [mul_inv_cancel₀ hsv, one_mul]
        _ = Real.sqrt (G.degree v) * (lam * ((Real.sqrt (G.degree v))⁻¹ * y v)) := by ring
  · rintro ⟨f, hf0, heig⟩
    refine ⟨fun v ↦ Real.sqrt (G.degree v) * f v, ?_, ?_⟩
    · intro hy0
      apply hf0
      ext v
      have hyv : Real.sqrt (G.degree v) * f v = 0 := congrFun hy0 v
      have hsv : Real.sqrt (G.degree v) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
      exact (mul_eq_zero.mp hyv).resolve_left hsv
    · ext v
      have heigv : op f v = lam * f v := congrFun heig v
      rw [hconj f v, heigv, Pi.smul_apply, smul_eq_mul]
      ring

/-- Characterization of `σ(G)` by eigenfunctions of `Δ_G` when `G` has no isolated vertices. -/
theorem mem_laplacianSpectrum_iff_exists_eigenfunction [DecidableEq V]
    (hdeg : HasNoIsolatedVertices G) (lam : ℝ) :
    lam ∈ laplacianSpectrum G ↔
      ∃ f : V → ℝ, f ≠ 0 ∧ standardLaplacian G f = fun v ↦ lam * f v := by
  rw [← Multiset.mem_coe, coe_laplacianSpectrum_eq_roots_charpoly,
    mem_roots_charpoly_iff_exists_mulVec G.isHermitian_normLapMatrix]
  exact exists_mulVec_iff_exists_eigenfunction G hdeg G.normLapMatrix (standardLaplacian G)
    (normLapMatrix_mulVec_sqrtDeg_mul G hdeg) lam

/-- Characterization of `σ(G^+)` by eigenfunctions of `Δ_{G^+}` when `G` has no isolated
vertices. -/
theorem mem_signlessSpectrum_iff_exists_eigenfunction [DecidableEq V]
    (hdeg : HasNoIsolatedVertices G) (lam : ℝ) :
    lam ∈ signlessSpectrum G ↔
      ∃ f : V → ℝ, f ≠ 0 ∧ signlessStandardLaplacian G f = fun v ↦ lam * f v := by
  rw [← Multiset.mem_coe, coe_signlessSpectrum_eq_roots_charpoly,
    mem_roots_charpoly_iff_exists_mulVec G.isHermitian_normSignlessLapMatrix]
  exact exists_mulVec_iff_exists_eigenfunction G hdeg G.normSignlessLapMatrix
    (signlessStandardLaplacian G) (normSignlessLapMatrix_mulVec_sqrtDeg_mul G hdeg) lam

end StandardLaplacians

section IsospectralCharpoly

private lemma charpoly_eq_prod_roots_of_isHermitian {U : Type*} [Fintype U] [DecidableEq U]
    {M : Matrix U U ℝ} (hM : M.IsHermitian) :
    M.charpoly = (M.charpoly.roots.map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod := by
  have hr : M.charpoly.roots = Multiset.map hM.eigenvalues Finset.univ.val := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hM.roots_charpoly_eq_eigenvalues
  rw [hr, Multiset.map_map, hM.charpoly_eq]
  rfl

/-- Two graphs are `Δ`-isospectral (`laplacianSpectrum G₁ = laplacianSpectrum G₂`) if and only if
`G₁.normLapMatrix.charpoly = G₂.normLapMatrix.charpoly`. -/
theorem laplacianSpectrum_eq_iff_charpoly_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    laplacianSpectrum G₁ = laplacianSpectrum G₂ ↔
      G₁.normLapMatrix.charpoly = G₂.normLapMatrix.charpoly := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hroots : G₁.normLapMatrix.charpoly.roots = G₂.normLapMatrix.charpoly.roots := by
      rw [← coe_laplacianSpectrum_eq_roots_charpoly, ← coe_laplacianSpectrum_eq_roots_charpoly, h]
    rw [charpoly_eq_prod_roots_of_isHermitian G₁.isHermitian_normLapMatrix,
      charpoly_eq_prod_roots_of_isHermitian G₂.isHermitian_normLapMatrix, hroots]
  · have hroots : ((laplacianSpectrum G₁ : List ℝ) : Multiset ℝ) =
        ((laplacianSpectrum G₂ : List ℝ) : Multiset ℝ) := by
      rw [coe_laplacianSpectrum_eq_roots_charpoly, coe_laplacianSpectrum_eq_roots_charpoly, h]
    have hs1 : (laplacianSpectrum G₁).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦ G₁.isHermitian_normLapMatrix.eigenvaluesInc_mono hij.le
    have hs2 : (laplacianSpectrum G₂).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦ G₂.isHermitian_normLapMatrix.eigenvaluesInc_mono hij.le
    exact (Multiset.coe_eq_coe.mp hroots).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hs1 hs2

/-- Two graphs are `Δ^+`-isospectral (`signlessSpectrum G₁ = signlessSpectrum G₂`) if and only if
`G₁.normSignlessLapMatrix.charpoly = G₂.normSignlessLapMatrix.charpoly`. -/
theorem signlessSpectrum_eq_iff_charpoly_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    signlessSpectrum G₁ = signlessSpectrum G₂ ↔
      G₁.normSignlessLapMatrix.charpoly = G₂.normSignlessLapMatrix.charpoly := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hroots : G₁.normSignlessLapMatrix.charpoly.roots =
        G₂.normSignlessLapMatrix.charpoly.roots := by
      rw [← coe_signlessSpectrum_eq_roots_charpoly, ← coe_signlessSpectrum_eq_roots_charpoly, h]
    rw [charpoly_eq_prod_roots_of_isHermitian G₁.isHermitian_normSignlessLapMatrix,
      charpoly_eq_prod_roots_of_isHermitian G₂.isHermitian_normSignlessLapMatrix, hroots]
  · have hroots : ((signlessSpectrum G₁ : List ℝ) : Multiset ℝ) =
        ((signlessSpectrum G₂ : List ℝ) : Multiset ℝ) := by
      rw [coe_signlessSpectrum_eq_roots_charpoly, coe_signlessSpectrum_eq_roots_charpoly, h]
    have hs1 : (signlessSpectrum G₁).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦
        G₁.isHermitian_normSignlessLapMatrix.eigenvaluesInc_mono hij.le
    have hs2 : (signlessSpectrum G₂).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦
        G₂.isHermitian_normSignlessLapMatrix.eigenvaluesInc_mono hij.le
    exact (Multiset.coe_eq_coe.mp hroots).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hs1 hs2

end IsospectralCharpoly

end Papers.arxiv_2207_03924

end
