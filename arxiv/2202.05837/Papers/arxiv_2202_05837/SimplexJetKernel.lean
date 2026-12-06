module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shangyou Zhang, "The nodal basis of
   $C^m$-$P_{k}^{(3)}$ and $C^m$-$P_{k}^{(4)}$ finite elements on tetrahedral and 4D simplicial
   grids", arXiv:2202.05837, https://arxiv.org/abs/2202.05837. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_05837.SimplexJetPeeling

import Papers.arxiv_2202_05837.JetCalculus
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Edge-Normal Jet Spaces, Truncated Simplicial Jet Kernels, and 1D Weights

General `n`-dimensional (`2 ≤ n`) edge-normal jet constraints `simplexJetLM` on `stdSimplex n`,
rank-nullity lower bounds on `LinearMap.ker (simplexJetLM ...)`, facet-restriction and
bubble-peeling invariance of `LinearMap.ker (simplexJetLM ...)`, and symmetric 1D edge weights
`edgeWeights1D` for `main.tex`.

## Main declarations

* `Papers.arxiv_2202_05837.edgeWeights1D`, `polyFunSubmodule_edge_eq_zero`: symmetric 1D
  interior edge weights and two-endpoint Hermite–Lagrange vanishing along an edge.
* `Papers.arxiv_2202_05837.SimplexEdge`, `edgeNormalSubspace`, `edgeNormalBasis`,
  `edgeNodePoint`: intrinsic edge-normal subspaces, bases, and symmetric interior edge nodes.
* `Papers.arxiv_2202_05837.SimplexJetIdx`, `simplexJetLM`, `card_simplexJetIdx`: vertex +
  edge-normal jet constraints on `Module.polyFunSubmodule (Fin n → ℝ) d` and exact count.
* `Papers.arxiv_2202_05837.mem_ker_simplexJetLM_iff`, `finrank_ker_simplexJetLM_ge`,
  `comp_simplexParamMap_mem_ker_simplexJetLM`, `bubble_mem_ker_simplexJetLM`: characterization,
  dimension bound, facet restriction, and bubble peeling for truncated jet kernels.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function Metric Set
open scoped ContDiff Topology

/-! ### 1. Symmetric 1D Interior Edge Weights and Vanishing -/

section EdgeOneD

/-- Symmetric strictly interior barycentric weights on a 1-simplex for `N + 1` interior nodes
from `a : Fin 2 → ℕ` with `a 0 + a 1 = N`. -/
@[nolint defsWithUnderscore]
noncomputable def edgeWeights1D (N : ℕ) (a : Fin 2 → ℕ) : Fin 2 → ℝ :=
  fun j ↦ ((a j : ℝ) + 1) / ((N : ℝ) + 2)

theorem edgeWeights1D_def (N : ℕ) (a : Fin 2 → ℕ) (j : Fin 2) :
    edgeWeights1D N a j = ((a j : ℝ) + 1) / ((N : ℝ) + 2) := by rfl

theorem edgeWeights1D_pos (N : ℕ) (a : Fin 2 → ℕ) (j : Fin 2) : 0 < edgeWeights1D N a j := by
  unfold edgeWeights1D; positivity

theorem sum_edgeWeights1D {N : ℕ} {a : Fin 2 → ℕ} (ha : ∑ j : Fin 2, a j = N) :
    ∑ j : Fin 2, edgeWeights1D N a j = 1 := by
  have hsum : a 0 + a 1 = N := by simpa [Fin.sum_univ_two] using ha
  have hden : ((N : ℝ) + 2) ≠ 0 := by positivity
  simp only [Fin.sum_univ_two, edgeWeights1D]
  field_simp
  exact_mod_cast (by omega : a 0 + 1 + (a 1 + 1) = N + 2)

theorem edgeWeights1D_perm (N : ℕ) (σ : Equiv.Perm (Fin 2)) (a : Fin 2 → ℕ) (j : Fin 2) :
    edgeWeights1D N (a ∘ σ) j = edgeWeights1D N a (σ j) := by
  simp [edgeWeights1D]

/-- Line-segment Hermite–Lagrange vanishing along `(1 - t) • p₀ + t • p₁` using orders `< c₀`
at `t = 0`, `< c₁` at `t = 1`, and `M` distinct interior points `(r + 1) / (M + 1)`. -/
theorem polyFunSubmodule_segment_eq_zero_of_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {f : E → ℝ}
    (hf : f ∈ Module.polyFunSubmodule E k) (p₀ p₁ : E) (c₀ c₁ M : ℕ) (hcard : k < c₀ + c₁ + M)
    (h₀ : ∀ j < c₀, TauCeti.iteratedFDerivAlong ℝ (List.replicate j (p₁ - p₀)) f p₀ = 0)
    (h₁ : ∀ j < c₁, TauCeti.iteratedFDerivAlong ℝ (List.replicate j (p₁ - p₀)) f p₁ = 0)
    (hint : ∀ r : Fin M,
      f ((1 - ((r : ℝ) + 1) / ((M : ℝ) + 1)) • p₀ +
        (((r : ℝ) + 1) / ((M : ℝ) + 1)) • p₁) = 0) :
    ∀ t : ℝ, f ((1 - t) • p₀ + t • p₁) = 0 := by
  classical
  let pt : Fin M → ℝ := fun r ↦ ((r : ℝ) + 1) / ((M : ℝ) + 1)
  have hpt_inj : Function.Injective pt := fun r₁ r₂ h ↦ by
    have hden : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hnum : (r₁ : ℝ) + 1 = (r₂ : ℝ) + 1 := (div_left_inj₀ hden.ne').mp h
    exact Fin.ext (Nat.cast_injective (add_right_cancel hnum))
  have hpt_Ioo : ∀ r : Fin M, pt r ∈ Set.Ioo (0 : ℝ) 1 := fun r ↦ by
    have hden : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hlt : (r : ℝ) + 1 < (M : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ r.isLt
    exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr hlt⟩
  let pts : Finset ℝ := Finset.univ.image pt
  have hpts_card : pts.card = M := by
    rw [Finset.card_image_of_injective Finset.univ hpt_inj, Finset.card_fin]
  have h0_not : (0 : ℝ) ∉ pts := fun h ↦ by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
    exact (hpt_Ioo r).1.ne' hr
  have h1_not : (1 : ℝ) ∉ pts := fun h ↦ by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
    exact (hpt_Ioo r).2.ne hr
  let s : Finset ℝ := insert 0 (insert 1 pts)
  let mult : ℝ → ℕ := fun t ↦ if t = 0 then c₀ else if t = 1 then c₁ else 1
  have hmult_pts : ∀ t ∈ pts, mult t = 1 := fun t ht ↦ by
    have ht0 : t ≠ 0 := fun h ↦ h0_not (h ▸ ht)
    have ht1 : t ≠ 1 := fun h ↦ h1_not (h ▸ ht)
    simp [mult, ht0, ht1]
  have hsum_mult : ∑ t ∈ s, mult t = c₀ + c₁ + M := by
    rw [Finset.sum_insert (by simp [h0_not]), Finset.sum_insert h1_not,
      Finset.sum_congr rfl hmult_pts, Finset.sum_const, hpts_card, smul_eq_mul, mul_one]
    simp only [mult, ↓reduceIte, one_ne_zero]; ring
  have hline_eq : ∀ t : ℝ, p₀ + t • (p₁ - p₀) = (1 - t) • p₀ + t • p₁ := fun t ↦ by
    simp only [sub_smul, one_smul, smul_sub]; abel_nf
  have hvan : ∀ t ∈ s, ∀ j < mult t,
      TauCeti.iteratedFDerivAlong ℝ (List.replicate j (p₁ - p₀)) f (p₀ + t • (p₁ - p₀)) = 0 := by
    intro t ht j hj
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · simp only [zero_smul, add_zero]
      exact h₀ j (by simpa [mult] using hj)
    · rcases Finset.mem_insert.mp ht' with rfl | ht''
      · rw [hline_eq 1, sub_self, zero_smul, zero_add, one_smul]
        exact h₁ j (by simpa [mult, one_ne_zero] using hj)
      · obtain rfl : j = 0 := by rw [hmult_pts t ht''] at hj; exact Nat.lt_one_iff.mp hj
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht''
        rw [hline_eq (pt r)]
        simpa [pt] using hint r
  have hzero := polyFunSubmodule_line_eq_zero_of_hermiteLagrange hf p₀ (p₁ - p₀) s mult
    (hsum_mult.symm ▸ hcard) hvan
  intro t
  rw [← hline_eq t]
  exact hzero t

end EdgeOneD

/-! ### 2. Intrinsic Edge-Normal Subspaces and Bases on `stdSimplex` -/

section EdgeNormal

/-- Unordered edges of an `n`-simplex (`2`-element subsets of `Fin (n + 1)`). -/
@[nolint defsWithUnderscore]
abbrev SimplexEdge (n : ℕ) : Type := {e : Finset (Fin (n + 1)) // e.card = 2}

/-- Ordered pair of vertices of an edge `e : SimplexEdge n`. -/
@[nolint defsWithUnderscore]
def SimplexEdge.endpoints {n : ℕ} (e : SimplexEdge n) : Fin (n + 1) × Fin (n + 1) :=
  (e.1.orderEmbOfFin e.2 0, e.1.orderEmbOfFin e.2 1)

theorem SimplexEdge.endpoints_fst {n : ℕ} (e : SimplexEdge n) :
    e.endpoints.1 = e.1.orderEmbOfFin e.2 0 := by rfl

theorem SimplexEdge.endpoints_snd {n : ℕ} (e : SimplexEdge n) :
    e.endpoints.2 = e.1.orderEmbOfFin e.2 1 := by rfl

theorem SimplexEdge.fst_mem {n : ℕ} (e : SimplexEdge n) : e.endpoints.1 ∈ e.1 :=
  Finset.orderEmbOfFin_mem e.1 e.2 0

theorem SimplexEdge.snd_mem {n : ℕ} (e : SimplexEdge n) : e.endpoints.2 ∈ e.1 :=
  Finset.orderEmbOfFin_mem e.1 e.2 1

theorem SimplexEdge.fst_ne_snd {n : ℕ} (e : SimplexEdge n) : e.endpoints.1 ≠ e.endpoints.2 :=
  fun h ↦ absurd ((e.1.orderEmbOfFin e.2).injective h) (by decide)

theorem SimplexEdge.eq_pair {n : ℕ} (e : SimplexEdge n) :
    e.1 = {e.endpoints.1, e.endpoints.2} := by
  symm
  refine Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨e.fst_mem, Finset.singleton_subset_iff.mpr e.snd_mem⟩) ?_
  rw [Finset.card_pair e.fst_ne_snd, e.2]

/-- Linear 1-form `(baryCoord v).linear - (baryCoord u).linear` along edge `e = {u, v}`. -/
@[nolint defsWithUnderscore]
noncomputable def edgeCoordLM (n : ℕ) (e : SimplexEdge n) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) e.endpoints.2).linear -
    (baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) e.endpoints.1).linear

theorem edgeCoordLM_apply (n : ℕ) (e : SimplexEdge n) (w : Fin n → ℝ) :
    edgeCoordLM n e w =
      (baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) e.endpoints.2).linear w -
        (baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) e.endpoints.1).linear w := by rfl

private lemma baryCoord_linear_vsub_stdSimplex (n : ℕ) (i a b : Fin (n + 1)) :
    (baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) i).linear
        (stdSimplexPts n a - stdSimplexPts n b) =
      (if i = a then 1 else 0) - (if i = b then 1 else 0) := by
  classical
  have h := (baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) i).linear_apply_vsub
    (stdSimplexPts n a) (stdSimplexPts n b)
  rw [vsub_eq_sub] at h
  rw [h, ← stdSimplex_points n]
  simp only [vsub_eq_sub, baryCoord_apply_vertex]

theorem edgeCoordLM_surjective (n : ℕ) (e : SimplexEdge n) :
    Function.Surjective (edgeCoordLM n e) := fun y ↦ by
  classical
  refine ⟨(y / 2) • (stdSimplexPts n e.endpoints.2 - stdSimplexPts n e.endpoints.1), ?_⟩
  rw [edgeCoordLM_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    baryCoord_linear_vsub_stdSimplex, baryCoord_linear_vsub_stdSimplex]
  simp only [e.fst_ne_snd, e.fst_ne_snd.symm, ↓reduceIte]
  ring

/-- Subspace of directions in `Fin n → ℝ` normal to the edge `e` (dimension `n - 1`). -/
@[nolint defsWithUnderscore]
noncomputable def edgeNormalSubspace (n : ℕ) (e : SimplexEdge n) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (edgeCoordLM n e)

theorem mem_edgeNormalSubspace_iff {n : ℕ} {e : SimplexEdge n} {w : Fin n → ℝ} :
    w ∈ edgeNormalSubspace n e ↔
      (baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) e.endpoints.2).linear w -
        (baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) e.endpoints.1).linear w = 0 :=
  Iff.rfl

theorem finrank_edgeNormalSubspace {n : ℕ} (hn : 2 ≤ n) (e : SimplexEdge n) :
    Module.finrank ℝ (edgeNormalSubspace n e) = (n - 2) + 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (edgeCoordLM n e)
  have h1 : Module.finrank ℝ (LinearMap.range (edgeCoordLM n e)) = 1 := by
    rw [LinearMap.range_eq_top.mpr (edgeCoordLM_surjective n e), finrank_top, Module.finrank_self]
  have h2 : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  rw [h1, h2] at hrk
  change Module.finrank ℝ (LinearMap.ker (edgeCoordLM n e)) = (n - 2) + 1
  omega

/-- Canonical basis of `(n - 2) + 1` vectors for `edgeNormalSubspace n e`. -/
@[nolint defsWithUnderscore]
noncomputable def edgeNormalBasis (n : ℕ) (hn : 2 ≤ n) (e : SimplexEdge n) :
    Module.Basis (Fin ((n - 2) + 1)) ℝ (edgeNormalSubspace n e) :=
  (Module.finBasis ℝ (edgeNormalSubspace n e)).reindex
    (finCongr (finrank_edgeNormalSubspace hn e))

/-- Interior edge node on `e : SimplexEdge n` for `M` total points and index `r : Fin M`. -/
@[nolint defsWithUnderscore]
noncomputable def edgeNodePoint (n : ℕ) (e : SimplexEdge n) (M : ℕ) (r : Fin M) : Fin n → ℝ :=
  (1 - ((r : ℝ) + 1) / ((M : ℝ) + 1)) • stdSimplexPts n e.endpoints.1 +
    (((r : ℝ) + 1) / ((M : ℝ) + 1)) • stdSimplexPts n e.endpoints.2

theorem edgeNodePoint_def (n : ℕ) (e : SimplexEdge n) (M : ℕ) (r : Fin M) :
    edgeNodePoint n e M r =
      (1 - ((r : ℝ) + 1) / ((M : ℝ) + 1)) • stdSimplexPts n e.endpoints.1 +
        (((r : ℝ) + 1) / ((M : ℝ) + 1)) • stdSimplexPts n e.endpoints.2 := by rfl

/-- Under a vertex permutation `σ` mapping `e₁` to `e₂`, the set of `edgeNodePoint`s of `e₁`
bijects to that of `e₂`. -/
theorem simplexPermEquiv_edgeNodePoint {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (e₁ e₂ : SimplexEdge n) (hmap : e₁.1.map σ.toEmbedding = e₂.1) (M : ℕ) (r : Fin M) :
    ∃ r' : Fin M, simplexPermEquiv n σ (edgeNodePoint n e₁ M r) = edgeNodePoint n e₂ M r' := by
  have h_in : ∀ x ∈ e₁.1, σ x ∈ e₂.1 := fun x hx ↦ hmap ▸ Finset.mem_map_of_mem σ.toEmbedding hx
  have h1 : σ e₁.endpoints.1 ∈ ({e₂.endpoints.1, e₂.endpoints.2} : Finset (Fin (n + 1))) :=
    e₂.eq_pair ▸ h_in _ e₁.fst_mem
  have h2 : σ e₁.endpoints.2 ∈ ({e₂.endpoints.1, e₂.endpoints.2} : Finset (Fin (n + 1))) :=
    e₂.eq_pair ▸ h_in _ e₁.snd_mem
  have hne : σ e₁.endpoints.1 ≠ σ e₁.endpoints.2 := fun h ↦ e₁.fst_ne_snd (σ.injective h)
  have hmap_pt : ∀ (t : ℝ) (u v : Fin (n + 1)),
      simplexPermEquiv n σ ((1 - t) • stdSimplexPts n u + t • stdSimplexPts n v) =
        (1 - t) • stdSimplexPts n (σ u) + t • stdSimplexPts n (σ v) := fun t u v ↦ by
    rw [show (1 - t) • stdSimplexPts n u + t • stdSimplexPts n v =
        AffineMap.lineMap (stdSimplexPts n u) (stdSimplexPts n v) t by
      rw [AffineMap.lineMap_apply_module]]
    rw [AffineEquiv.apply_lineMap, simplexPermEquiv_points, simplexPermEquiv_points,
      AffineMap.lineMap_apply_module]
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
  · exact absurd (h1a.trans h2a.symm) hne
  · refine ⟨r, ?_⟩
    rw [edgeNodePoint, hmap_pt, h1a, h2b]; rfl
  · refine ⟨Fin.rev r, ?_⟩
    rw [edgeNodePoint, hmap_pt, h1b, h2a, edgeNodePoint]
    have hrev : 1 - ((r : ℝ) + 1) / ((M : ℝ) + 1) =
        (((Fin.rev r : ℕ) : ℝ) + 1) / ((M : ℝ) + 1) := by
      have hsub : (Fin.rev r : ℕ) = M - (r.1 + 1) := Fin.val_rev r
      have hr : (r : ℕ) + 1 ≤ M := r.isLt
      have hden : ((M : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      rw [hsub, Nat.cast_sub hr, Nat.cast_add, Nat.cast_one]
      ring
    have hrev2 : ((r : ℝ) + 1) / ((M : ℝ) + 1) =
        1 - (((Fin.rev r : ℕ) : ℝ) + 1) / ((M : ℝ) + 1) := by linarith
    rw [hrev, hrev2, add_comm]
  · exact absurd (h1b.trans h2b.symm) hne

end EdgeNormal

/-! ### 3. Truncated Simplicial Jet Constraints and Kernel Calculus -/

section SimplexJetKernel

/-- Vertex multi-index set of total order `< c` in dimension `n`. -/
@[nolint defsWithUnderscore]
abbrev VertexJetMulti (n c : ℕ) : Type := {α : Fin n → ℕ // ∑ j : Fin n, α j < c}

/-- Finite set of multi-indices in `Fin n → ℕ` with total sum strictly less than `c`. -/
@[nolint defsWithUnderscore]
def vertexJetMultiFinset (n c : ℕ) : Finset (Fin n → ℕ) :=
  {α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range c) | ∑ j : Fin n, α j < c}

theorem mem_vertexJetMultiFinset_iff {n c : ℕ} {α : Fin n → ℕ} :
    α ∈ vertexJetMultiFinset n c ↔ ∑ j : Fin n, α j < c := by
  simp only [vertexJetMultiFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum j
  have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j) (f := α)
  omega

@[nolint defsWithUnderscore]
instance instFintypeVertexJetMulti (n c : ℕ) : Fintype (VertexJetMulti n c) :=
  Fintype.ofFinset (p := {α : Fin n → ℕ | ∑ j : Fin n, α j < c})
    (vertexJetMultiFinset n c) fun _ ↦ mem_vertexJetMultiFinset_iff

theorem card_vertexJetMulti (n c : ℕ) :
    Fintype.card (VertexJetMulti n c) = dimPoly n ((c : ℤ) - 1) := by
  rcases c with _ | c
  · rw [dimPoly_of_neg (by omega), Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨_, h⟩ ↦ absurd h (Nat.not_lt_zero _)⟩
  · rw [show ((c + 1 : ℕ) : ℤ) - 1 = (c : ℤ) by push_cast; ring, dimPoly_natCast,
      ← MvPolynomial.card_principalLattice n c]
    refine Fintype.card_congr
      { toFun := fun ⟨α, h⟩ ↦ ⟨α, Nat.lt_succ_iff.mp h⟩
        invFun := fun ⟨α, h⟩ ↦ ⟨α, Nat.lt_succ_iff.mpr h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

/-- Index type for vertex jets (`< c`) and edge normal jets (`< w`) on `stdSimplex n`. -/
@[nolint defsWithUnderscore]
abbrev SimplexJetIdx (n d c w : ℕ) : Type :=
  (Fin (n + 1) × VertexJetMulti n c) ⊕
    Σ (_e : SimplexEdge n) (j' : Fin w),
      SimplexBaryIndex (n - 2) j' × Fin (Int.toNat ((d : ℤ) - 2 * c + 1 + j'))

theorem card_simplexJetIdx (n d c w : ℕ) :
    Fintype.card (SimplexJetIdx n d c w) =
      (n + 1) * dimPoly n ((c : ℤ) - 1) +
        (n + 1).choose 2 * ∑ j' ∈ Finset.range w,
          dimPoly (n - 2) j' * Int.toNat ((d : ℤ) - 2 * c + 1 + j') := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_vertexJetMulti]
  congr 1
  rw [Fintype.card_sigma]
  have he_card : Fintype.card (SimplexEdge n) = (n + 1).choose 2 := by
    let s2 := (Finset.univ : Finset (Fin (n + 1))).powersetCard 2
    have heq : Fintype.card (SimplexEdge n) = Fintype.card s2 :=
      Fintype.card_congr
        { toFun := fun ⟨e, h⟩ ↦ ⟨e, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h⟩⟩
          invFun := fun ⟨e, h⟩ ↦ ⟨e, (Finset.mem_powersetCard.mp h).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hconst : ∀ _e : SimplexEdge n,
      Fintype.card (Σ j' : Fin w,
          SimplexBaryIndex (n - 2) j' × Fin (Int.toNat ((d : ℤ) - 2 * c + 1 + j'))) =
        ∑ j' ∈ Finset.range w,
          dimPoly (n - 2) j' * Int.toNat ((d : ℤ) - 2 * c + 1 + j') := fun _ ↦ by
    rw [Fintype.card_sigma]
    have hterm : ∀ j' : Fin w,
        Fintype.card
            (SimplexBaryIndex (n - 2) j'.1 × Fin (Int.toNat ((d : ℤ) - 2 * c + 1 + j'.1))) =
          dimPoly (n - 2) j'.1 * Int.toNat ((d : ℤ) - 2 * c + 1 + j'.1) := fun j' ↦ by
      rw [Fintype.card_prod, card_simplexBaryIndex, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun j' _ ↦ hterm j',
      Fin.sum_univ_eq_sum_range
        (fun m ↦ dimPoly (n - 2) m * Int.toNat ((d : ℤ) - 2 * c + 1 + m)) w]
  rw [Finset.sum_congr rfl fun e _ ↦ hconst e, Finset.sum_const, Finset.card_univ, he_card,
    smul_eq_mul]

/-- Linear constraint map extracting vertex jets (`< c`) and edge normal jets (`< w`) on
`Module.polyFunSubmodule (Fin n → ℝ) d`. -/
@[nolint defsWithUnderscore]
noncomputable def simplexJetLM (n : ℕ) (hn : 2 ≤ n) (d c w : ℕ) :
    Module.polyFunSubmodule (Fin n → ℝ) d →ₗ[ℝ] (SimplexJetIdx n d c w → ℝ) :=
  LinearMap.pi fun idx ↦ match idx with
    | Sum.inl ⟨v, α⟩ =>
        polyDirJetLM d (stdSimplexPts n v) (axisDirList (Pi.basisFun ℝ (Fin n)) α.1)
    | Sum.inr ⟨e, j', β, r⟩ =>
        let N := Int.toNat ((d : ℤ) - 2 * c + 1 + j')
        let n_basis : Fin ((n - 2) + 1) → (Fin n → ℝ) :=
          fun t ↦ (edgeNormalBasis n hn e t : Fin n → ℝ)
        polyDirJetLM d (edgeNodePoint n e N r) (axisDirList n_basis β.1)

theorem mem_ker_simplexJetLM_iff {n : ℕ} (hn : 2 ≤ n) {d c w : ℕ}
    {f : Module.polyFunSubmodule (Fin n → ℝ) d} :
    f ∈ LinearMap.ker (simplexJetLM n hn d c w) ↔
      VanishesAtVertices (stdSimplex n) c f.1 ∧
        ∀ (e : SimplexEdge n) (j' : Fin w) (r : Fin (Int.toNat ((d : ℤ) - 2 * c + 1 + j')))
          (ws : List (Fin n → ℝ)), ws.length = j'.1 → (∀ u ∈ ws, u ∈ edgeNormalSubspace n e) →
          TauCeti.iteratedFDerivAlong ℝ ws f.1
            (edgeNodePoint n e (Int.toNat ((d : ℤ) - 2 * c + 1 + j')) r) = 0 := by
  have hf_cd : ContDiff ℝ (∞ : ℕ∞ω) f.1 := contDiff_of_mem_polyFunSubmodule f.2 ∞
  simp only [LinearMap.mem_ker, simplexJetLM, funext_iff, LinearMap.pi_apply, Pi.zero_apply]
  constructor
  · intro h
    refine ⟨?_, fun e j' r ws hwslen hws ↦ ?_⟩
    · rw [vanishesAtVertices_iff_axisDirList (stdSimplex n) (Pi.basisFun ℝ (Fin n)) c hf_cd]
      intro i α hsum
      rw [stdSimplex_points]
      simpa [polyDirJetLM_apply] using h (Sum.inl ⟨i, ⟨α, hsum⟩⟩)
    · let bK := edgeNormalBasis n hn e
      let n_basis : Fin ((n - 2) + 1) → (Fin n → ℝ) := fun t ↦ (bK t : Fin n → ℝ)
      have hspan_mem : ∀ u ∈ ws, u ∈ Submodule.span ℝ (Set.range n_basis) := fun u hu ↦ by
        let u' : edgeNormalSubspace n e := ⟨u, hws u hu⟩
        have hu_eq : u = ∑ t : Fin ((n - 2) + 1), bK.repr u' t • n_basis t := by
          have hrepr := congrArg Subtype.val (bK.sum_repr u').symm
          simpa only [Submodule.coe_sum, SetLike.val_smul, n_basis] using hrepr
        rw [hu_eq]
        exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      refine iteratedFDerivAlong_eq_zero_of_span hf_cd (WithTop.coe_le_coe.mpr le_top)
        (Set.range n_basis) (fun us huslen hus ↦ ?_) hwslen hspan_mem
      obtain ⟨γ, hγ⟩ := exists_perm_axisDirList n_basis us hus
      have hsum_γ : ∑ t : Fin ((n - 2) + 1), γ t = j'.1 := by
        rw [← length_axisDirList n_basis γ, ← hγ.length_eq, huslen]
      rw [hγ.iteratedFDerivAlong_eq hf_cd (WithTop.coe_le_coe.mpr le_top)]
      simpa [polyDirJetLM_apply, bK, n_basis] using h (Sum.inr ⟨e, j', ⟨γ, hsum_γ⟩, r⟩)
  · rintro ⟨hv, he⟩ idx
    rcases idx with ⟨v, α⟩ | ⟨e, j', β, r⟩
    · have hv0 := (vanishesAtVertices_iff.mp hv) v (axisDirList (Pi.basisFun ℝ (Fin n)) α.1)
        ((length_axisDirList (Pi.basisFun ℝ (Fin n)) α.1).trans_lt α.2)
      rw [stdSimplex_points] at hv0
      simpa [polyDirJetLM_apply] using hv0
    · simpa [polyDirJetLM_apply] using he e j' r _ (by rw [length_axisDirList]; exact β.2)
        fun u hu ↦ by
          obtain ⟨t, rfl⟩ := mem_axisDirList_subset _ β.1 hu
          exact (edgeNormalBasis n hn e t).2

/-! ### 4. Rank-Nullity, Edge Vanishing, Facet Restriction, and Bubble Invariance -/

theorem finrank_ker_simplexJetLM_ge (n : ℕ) (hn : 2 ≤ n) (d c w : ℕ) :
    dimPoly n d - Fintype.card (SimplexJetIdx n d c w) ≤
      Module.finrank ℝ (LinearMap.ker (simplexJetLM n hn d c w)) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (simplexJetLM n hn d c w)
  have hdom : Module.finrank ℝ (Module.polyFunSubmodule (Fin n → ℝ) d) = dimPoly n d := by
    rw [Module.finrank_polyFunSubmodule, Module.finrank_fin_fun, dimPoly_natCast]
  have hrng : Module.finrank ℝ (LinearMap.range (simplexJetLM n hn d c w)) ≤
      Fintype.card (SimplexJetIdx n d c w) :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_pi ℝ)
  omega

/-- An element of `ker (simplexJetLM n hn d c w)` with `w ≥ 1` and `2 * c ≤ d + 1` vanishes
along the affine line of every edge `e : SimplexEdge n`. -/
theorem polyFunSubmodule_edge_vanish_of_mem_ker {n : ℕ} (hn : 2 ≤ n) {d c w : ℕ}
    (hw : 1 ≤ w) (hcd : 2 * c ≤ d + 1) {f : Module.polyFunSubmodule (Fin n → ℝ) d}
    (hf : f ∈ LinearMap.ker (simplexJetLM n hn d c w)) (e : SimplexEdge n) :
    ∀ t : ℝ,
      f.1 ((1 - t) • stdSimplexPts n e.endpoints.1 + t • stdSimplexPts n e.endpoints.2) = 0 := by
  have hker := (mem_ker_simplexJetLM_iff hn).mp hf
  let M : ℕ := Int.toNat ((d : ℤ) - 2 * c + 1 + ((⟨0, hw⟩ : Fin w) : ℕ))
  have hM : M = d + 1 - 2 * c := by dsimp [M]; omega
  refine polyFunSubmodule_segment_eq_zero_of_interior f.2 (stdSimplexPts n e.endpoints.1)
    (stdSimplexPts n e.endpoints.2) c c M (by omega)
    (fun j hj ↦ by
      simpa [stdSimplex_points] using
        (vanishesAtVertices_iff.mp hker.1) e.endpoints.1 (List.replicate j _) (by simp [hj]))
    (fun j hj ↦ by
      simpa [stdSimplex_points] using
        (vanishesAtVertices_iff.mp hker.1) e.endpoints.2 (List.replicate j _) (by simp [hj]))
    (fun r ↦ ?_)
  have h0 := hker.2 e ⟨0, hw⟩ r [] rfl (fun _ h ↦ by simp at h)
  simpa only [TauCeti.iteratedFDerivAlong_nil, edgeNodePoint_def] using h0

private lemma simplexParamMap_face_stdSimplex_pts {n m' : ℕ} {F : Finset (Fin (n + 1))}
    (hF : F.card = m' + 1) (i : Fin (m' + 1)) :
    simplexParamMap ((stdSimplex n).face hF) (stdSimplexPts m' i) =
      stdSimplexPts n (F.orderEmbOfFin hF i) := by
  cases i using Fin.lastCases with
  | last =>
    rw [stdSimplexPts_last, simplexParamMap_apply, Affine.Simplex.face_points, stdSimplex_points]
    simp
  | cast t =>
    rw [stdSimplexPts_castSucc, simplexParamMap_apply]
    simp only [Affine.Simplex.face_points, stdSimplex_points, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    abel

private lemma baryCoord_simplexParamMap_stdSimplex {n m' : ℕ} {F : Finset (Fin (n + 1))}
    (hF : F.card = m' + 1) (j : Fin (m' + 1)) (y : Fin m' → ℝ) :
    baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) (F.orderEmbOfFin hF j)
        (simplexParamMap ((stdSimplex n).face hF) y) =
      baryCoord (stdSimplex m') (Module.finrank_fin_fun ℝ) j y := by
  let b := baryCoord (stdSimplex m') (Module.finrank_fin_fun ℝ)
  have hsum_y := sum_baryCoord (stdSimplex m') (Module.finrank_fin_fun ℝ) y
  have hy_eq := affineCombination_baryCoord_eq_self (stdSimplex m') (Module.finrank_fin_fun ℝ) y
  let A := (simplexParamMap ((stdSimplex n).face hF)).toAffineMap
  have hAy : simplexParamMap ((stdSimplex n).face hF) y =
      Finset.univ.affineCombination ℝ (fun i ↦ stdSimplexPts n (F.orderEmbOfFin hF i))
        (fun i ↦ b i y) := by
    calc A y = A (Finset.univ.affineCombination ℝ (stdSimplex m').points (fun i ↦ b i y)) :=
          congrArg A hy_eq.symm
      _ = Finset.univ.affineCombination ℝ (⇑A ∘ (stdSimplex m').points) (fun i ↦ b i y) :=
          Finset.univ.map_affineCombination (stdSimplex m').points _ hsum_y A
      _ = _ := by
          have hfun : (⇑A ∘ (stdSimplex m').points) =
              fun i ↦ stdSimplexPts n (F.orderEmbOfFin hF i) :=
            funext fun i ↦ by
              dsimp [A]; rw [stdSimplex_points]
              exact simplexParamMap_face_stdSimplex_pts hF i
          rw [hfun]
  let w : Fin (n + 1) → ℝ :=
    fun v ↦ if hv : v ∈ F then b ((F.orderIsoOfFin hF).symm ⟨v, hv⟩) y else 0
  have hsymm_emb : ∀ i : Fin (m' + 1), (F.orderIsoOfFin hF).symm
      ⟨F.orderEmbOfFin hF i, Finset.orderEmbOfFin_mem F hF i⟩ = i := fun i ↦
    (F.orderIsoOfFin hF).symm_apply_apply i
  have hw_sum : ∑ v : Fin (n + 1), w v = 1 := by
    calc ∑ v : Fin (n + 1), w v = ∑ v ∈ F, w v :=
          (Finset.sum_subset (Finset.subset_univ F) fun v _ hv ↦ by simp [w, hv]).symm
      _ = ∑ i : Fin (m' + 1), w (F.orderEmbOfFin hF i) :=
          Finset.sum_bij (fun i _ ↦ F.orderEmbOfFin hF i)
            (fun i _ ↦ Finset.orderEmbOfFin_mem F hF i)
            (fun _ _ _ _ h ↦ (F.orderEmbOfFin hF).injective h)
            (fun v hv ↦ ⟨(F.orderIsoOfFin hF).symm ⟨v, hv⟩, Finset.mem_univ _,
              congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply ⟨v, hv⟩)⟩)
            (fun _ _ ↦ rfl) |>.symm
      _ = ∑ i : Fin (m' + 1), b i y := Finset.sum_congr rfl fun i _ ↦ by
          have hi : F.orderEmbOfFin hF i ∈ F := Finset.orderEmbOfFin_mem F hF i
          simp only [w, hi, ↓reduceDIte, hsymm_emb]
      _ = 1 := hsum_y
  have hcomb_n : simplexParamMap ((stdSimplex n).face hF) y =
      Finset.univ.affineCombination ℝ (stdSimplex n).points w := by
    rw [hAy, Finset.univ.affineCombination_eq_linear_combination _ _ hsum_y,
      Finset.univ.affineCombination_eq_linear_combination _ _ hw_sum]
    calc ∑ i : Fin (m' + 1), b i y • stdSimplexPts n (F.orderEmbOfFin hF i)
        = ∑ i : Fin (m' + 1), w (F.orderEmbOfFin hF i) • stdSimplexPts n (F.orderEmbOfFin hF i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hi : F.orderEmbOfFin hF i ∈ F := Finset.orderEmbOfFin_mem F hF i
            simp only [w, hi, ↓reduceDIte, hsymm_emb]
      _ = ∑ v ∈ F, w v • stdSimplexPts n v :=
          Finset.sum_bij (fun i _ ↦ F.orderEmbOfFin hF i)
            (fun i _ ↦ Finset.orderEmbOfFin_mem F hF i)
            (fun _ _ _ _ h ↦ (F.orderEmbOfFin hF).injective h)
            (fun v hv ↦ ⟨(F.orderIsoOfFin hF).symm ⟨v, hv⟩, Finset.mem_univ _,
              congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply ⟨v, hv⟩)⟩)
            (fun _ _ ↦ rfl)
      _ = ∑ v : Fin (n + 1), w v • (stdSimplex n).points v := by
          rw [stdSimplex_points]
          exact Finset.sum_subset (Finset.subset_univ F) fun v _ hv ↦ by simp [w, hv]
  have hcoord : baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) (F.orderEmbOfFin hF j)
      (Finset.univ.affineCombination ℝ (stdSimplex n).points w) = w (F.orderEmbOfFin hF j) :=
    baryCoord_affineCombination_of_mem (stdSimplex n) (Module.finrank_fin_fun ℝ)
      hw_sum (F.orderEmbOfFin hF j)
  rw [← hcomb_n] at hcoord
  have hj_mem : F.orderEmbOfFin hF j ∈ F := Finset.orderEmbOfFin_mem F hF j
  rw [hcoord]
  simp only [w, hj_mem, ↓reduceDIte, hsymm_emb, b]

private lemma orderEmbOfFin_map_orderEmbOfFin {n m' k' : ℕ} {F : Finset (Fin (n + 1))}
    (hF : F.card = m' + 1) {s : Finset (Fin (m' + 1))} (hs : s.card = k')
    (hmap : (s.map (F.orderEmbOfFin hF).toEmbedding).card = k') (i : Fin k') :
    (s.map (F.orderEmbOfFin hF).toEmbedding).orderEmbOfFin hmap i =
      F.orderEmbOfFin hF (s.orderEmbOfFin hs i) := by
  let φ : Fin k' ↪o Fin (n + 1) := (s.orderEmbOfFin hs).trans (F.orderEmbOfFin hF)
  have hmem : ∀ t : Fin k', φ t ∈ s.map (F.orderEmbOfFin hF).toEmbedding := fun t ↦
    Finset.mem_map.mpr ⟨s.orderEmbOfFin hs t, Finset.orderEmbOfFin_mem s hs t, rfl⟩
  have heq := Finset.orderEmbOfFin_unique' hmap hmem
  exact (DFunLike.congr_fun heq i).symm

/-- Restricting `f ∈ ker (simplexJetLM n hn d c w)` to any sub-simplex `F` of dimension
`m' ≥ 2` via `simplexParamMap` stays in `ker (simplexJetLM m' hm' d c w)`. -/
theorem comp_simplexParamMap_mem_ker_simplexJetLM {n m' : ℕ} (hn : 2 ≤ n) (hm' : 2 ≤ m')
    {F : Finset (Fin (n + 1))} (hF : F.card = m' + 1) {d c w : ℕ}
    {f : Module.polyFunSubmodule (Fin n → ℝ) d}
    (hf : f ∈ LinearMap.ker (simplexJetLM n hn d c w)) :
    (⟨fun y ↦ f.1 (simplexParamMap ((stdSimplex n).face hF) y),
      comp_simplexParamMap_mem_polyFunSubmodule ((stdSimplex n).face hF) f.2⟩ :
        Module.polyFunSubmodule (Fin m' → ℝ) d) ∈
      LinearMap.ker (simplexJetLM m' hm' d c w) := by
  have hker := (mem_ker_simplexJetLM_iff hn).mp hf
  have hf_cd : ContDiff ℝ (∞ : ℕ∞ω) f.1 := contDiff_of_mem_polyFunSubmodule f.2 ∞
  let A := simplexParamMap ((stdSimplex n).face hF)
  have hA_pts : ∀ i : Fin (m' + 1), A (stdSimplexPts m' i) =
      stdSimplexPts n (F.orderEmbOfFin hF i) := simplexParamMap_face_stdSimplex_pts hF
  rw [mem_ker_simplexJetLM_iff hm', vanishesAtVertices_iff]
  refine ⟨fun i vs hlen ↦ ?_, fun e j' r ws hwslen hws ↦ ?_⟩
  · change TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ f.1 (A y)) ((stdSimplex m').points i) = 0
    rw [stdSimplex_points, TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ A.hasFDerivAt)
      hf_cd vs (WithTop.coe_le_coe.mpr le_top), hA_pts i, ← stdSimplex_points]
    exact (vanishesAtVertices_iff.mp hker.1) (F.orderEmbOfFin hF i) (vs.map A.contLinear)
      (by simpa using hlen)
  · let e_n : SimplexEdge n := ⟨e.1.map (F.orderEmbOfFin hF).toEmbedding, by simp [e.2]⟩
    have h0 : e_n.endpoints.1 = F.orderEmbOfFin hF e.endpoints.1 :=
      orderEmbOfFin_map_orderEmbOfFin hF e.2 e_n.2 0
    have h1 : e_n.endpoints.2 = F.orderEmbOfFin hF e.endpoints.2 :=
      orderEmbOfFin_map_orderEmbOfFin hF e.2 e_n.2 1
    let N := Int.toNat ((d : ℤ) - 2 * c + 1 + j')
    have hA_node : A (edgeNodePoint m' e N r) = edgeNodePoint n e_n N r := by
      let t : ℝ := ((r : ℝ) + 1) / ((N : ℝ) + 1)
      have hline1 : (1 - t) • stdSimplexPts m' e.endpoints.1 +
            t • stdSimplexPts m' e.endpoints.2 =
          AffineMap.lineMap (stdSimplexPts m' e.endpoints.1)
            (stdSimplexPts m' e.endpoints.2) t := by
        rw [AffineMap.lineMap_apply_module]
      have hline2 : (1 - t) • stdSimplexPts n e_n.endpoints.1 +
            t • stdSimplexPts n e_n.endpoints.2 =
          AffineMap.lineMap (stdSimplexPts n e_n.endpoints.1)
            (stdSimplexPts n e_n.endpoints.2) t := by
        rw [AffineMap.lineMap_apply_module]
      change A.toAffineMap ((1 - t) • stdSimplexPts m' e.endpoints.1 +
          t • stdSimplexPts m' e.endpoints.2) =
        (1 - t) • stdSimplexPts n e_n.endpoints.1 + t • stdSimplexPts n e_n.endpoints.2
      rw [hline1, hline2, AffineMap.apply_lineMap]
      change AffineMap.lineMap (A (stdSimplexPts m' e.endpoints.1))
          (A (stdSimplexPts m' e.endpoints.2)) t = _
      rw [hA_pts, hA_pts, ← h0, ← h1]
    have hws_n : ∀ u ∈ ws.map A.contLinear, u ∈ edgeNormalSubspace n e_n := by
      intro u hu
      rw [List.mem_map] at hu; obtain ⟨z, hz, rfl⟩ := hu
      have hz' := mem_edgeNormalSubspace_iff.mp (hws z hz)
      rw [mem_edgeNormalSubspace_iff, h0, h1]
      have hlin : ∀ (i : Fin (m' + 1)),
          (baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ)
            (F.orderEmbOfFin hF i)).linear (A.contLinear z) =
            (baryCoord (stdSimplex m') (Module.finrank_fin_fun ℝ) i).linear z := fun i ↦ by
        have ha := (baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ)
          (F.orderEmbOfFin hF i)).map_vadd (A 0) (A.contLinear z)
        have hAz : A.contLinear z +ᵥ A 0 = A z := by
          change A.toAffineMap.linear z +ᵥ A.toAffineMap 0 = A.toAffineMap z
          rw [← A.toAffineMap.map_vadd 0 z, vadd_eq_add, add_zero]
        rw [hAz, vadd_eq_add, baryCoord_simplexParamMap_stdSimplex,
          baryCoord_simplexParamMap_stdSimplex] at ha
        have hm := (baryCoord (stdSimplex m') (Module.finrank_fin_fun ℝ) i).map_vadd 0 z
        rw [vadd_eq_add, vadd_eq_add, add_zero] at hm
        linarith
      rw [hlin e.endpoints.2, hlin e.endpoints.1]
      exact hz'
    change TauCeti.iteratedFDerivAlong ℝ ws (fun y ↦ f.1 (A y)) (edgeNodePoint m' e N r) = 0
    rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ A.hasFDerivAt) hf_cd ws
      (WithTop.coe_le_coe.mpr le_top), hA_node]
    exact hker.2 e_n j' r (ws.map A.contLinear) (by simpa using hwslen) hws_n

/-- If `f ∈ ker (simplexJetLM n hn d c w)` and `w ≤ c ∧ 2 * c ≤ d + 1`, then EVERY directional
derivative of `f` of order `< w` vanishes along the entire affine line of every edge `e`! -/
theorem polyFunSubmodule_edge_fullJet_vanish_of_mem_ker {n : ℕ} (hn : 2 ≤ n) {d c w : ℕ}
    (hcdw : w ≤ c ∧ 2 * c ≤ d + 1) {f : Module.polyFunSubmodule (Fin n → ℝ) d}
    (hf : f ∈ LinearMap.ker (simplexJetLM n hn d c w)) (e : SimplexEdge n) :
    ∀ ws : List (Fin n → ℝ), ws.length < w → ∀ t : ℝ,
      TauCeti.iteratedFDerivAlong ℝ ws f.1
        ((1 - t) • stdSimplexPts n e.endpoints.1 + t • stdSimplexPts n e.endpoints.2) = 0 := by
  classical
  have hker := (mem_ker_simplexJetLM_iff hn).mp hf
  have hf_cd : ContDiff ℝ (∞ : ℕ∞ω) f.1 := contDiff_of_mem_polyFunSubmodule f.2 ∞
  let v_e : Fin n → ℝ := stdSimplexPts n e.endpoints.2 - stdSimplexPts n e.endpoints.1
  have hv_e_coord : edgeCoordLM n e v_e = 2 := by
    rw [edgeCoordLM_apply, baryCoord_linear_vsub_stdSimplex, baryCoord_linear_vsub_stdSimplex]
    simp only [e.fst_ne_snd, e.fst_ne_snd.symm, ↓reduceIte]; ring
  let S : Set (Fin n → ℝ) := {v_e} ∪ (edgeNormalSubspace n e : Set (Fin n → ℝ))
  have hspan_S : Submodule.span ℝ S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let α : ℝ := edgeCoordLM n e x / 2
    have hx_sub : x - α • v_e ∈ edgeNormalSubspace n e := by
      change edgeCoordLM n e (x - α • v_e) = 0
      rw [map_sub, map_smul, hv_e_coord, smul_eq_mul]; dsimp [α]; ring
    have hsplit : x = α • v_e + (x - α • v_e) := by abel
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.subset_span (Or.inr hx_sub))
  have hnormal_line : ∀ us : List (Fin n → ℝ), us.length < w →
      (∀ u ∈ us, u ∈ edgeNormalSubspace n e) →
      ∀ t : ℝ, TauCeti.iteratedFDerivAlong ℝ us f.1
        ((1 - t) • stdSimplexPts n e.endpoints.1 + t • stdSimplexPts n e.endpoints.2) = 0 := by
    intro us hus hu
    let q : (Fin n → ℝ) → ℝ := TauCeti.iteratedFDerivAlong ℝ us f.1
    have hq_mem : q ∈ Module.polyFunSubmodule (Fin n → ℝ) (d - us.length) :=
      (iteratedFDerivAlong_mem_polyFunSubmodule f.2 us).1
    let j' : Fin w := ⟨us.length, hus⟩
    let M : ℕ := Int.toNat ((d : ℤ) - 2 * c + 1 + j'.1)
    have hcard : d - us.length < (c - us.length) + (c - us.length) + M := by
      dsimp [M, j']; omega
    refine polyFunSubmodule_segment_eq_zero_of_interior hq_mem
      (stdSimplexPts n e.endpoints.1) (stdSimplexPts n e.endpoints.2)
      (c - us.length) (c - us.length) M hcard (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun r ↦ ?_)
    · rw [← TauCeti.iteratedFDerivAlong_append, ← stdSimplex_points]
      exact (vanishesAtVertices_iff.mp hker.1) e.endpoints.1 _
        (by rw [List.length_append, List.length_replicate]; omega)
    · rw [← TauCeti.iteratedFDerivAlong_append, ← stdSimplex_points]
      exact (vanishesAtVertices_iff.mp hker.1) e.endpoints.2 _
        (by rw [List.length_append, List.length_replicate]; omega)
    · simpa [q, edgeNodePoint_def, M, j'] using hker.2 e j' r us rfl hu
  have hS_line : ∀ k < w, ∀ vs : List (Fin n → ℝ), vs.length = k → (∀ v ∈ vs, v ∈ S) →
      ∀ t : ℝ, TauCeti.iteratedFDerivAlong ℝ vs f.1
        ((1 - t) • stdSimplexPts n e.endpoints.1 + t • stdSimplexPts n e.endpoints.2) = 0 := by
    intro k hk vs hvslen hvs t
    let p : (Fin n → ℝ) → Bool := fun v ↦ decide (v = v_e)
    let ts := vs.filter p
    let ns := vs.filter (fun v ↦ !p v)
    have hperm : vs.Perm (ts ++ ns) := by
      have hp : ∀ l : List (Fin n → ℝ), l.Perm (l.filter p ++ l.filter (fun a ↦ !p a)) := by
        intro l; induction l with
        | nil => exact List.Perm.refl []
        | cons a l ih =>
          cases hpa : p a
          · exact (List.Perm.cons a ih).trans (by simpa [hpa] using List.perm_middle.symm)
          · simpa [hpa] using List.Perm.cons a ih
      exact hp vs
    have hlen_sum := hperm.length_eq; rw [List.length_append] at hlen_sum
    have hns_len : ns.length < w := by omega
    have hns_norm : ∀ u ∈ ns, u ∈ edgeNormalSubspace n e := fun u hu ↦ by
      have hm := hvs u (List.mem_filter.mp hu).1
      have hne : u ≠ v_e := by simpa [p] using (List.mem_filter.mp hu).2
      exact hm.resolve_left hne
    have hts_eq : ts = List.replicate ts.length v_e :=
      List.eq_replicate_iff.mpr ⟨rfl, fun u hu ↦ by simpa [p] using (List.mem_filter.mp hu).2⟩
    rw [hperm.iteratedFDerivAlong_eq hf_cd (WithTop.coe_le_coe.mpr le_top),
      TauCeti.iteratedFDerivAlong_append, hts_eq]
    have hq_cd : ContDiff ℝ (∞ : ℕ∞ω) (TauCeti.iteratedFDerivAlong ℝ ns f.1) :=
      hf_cd.iteratedFDerivAlong ns (by simp)
    have hline_pt : (1 - t) • stdSimplexPts n e.endpoints.1 + t • stdSimplexPts n e.endpoints.2 =
        stdSimplexPts n e.endpoints.1 + t • v_e := by
      simp only [v_e, sub_smul, one_smul, smul_sub]; abel
    rw [hline_pt, iteratedFDerivAlong_replicate_eq_iteratedDeriv hq_cd
      (WithTop.coe_le_coe.mpr le_top)]
    have hfun0 : (fun s : ℝ ↦ TauCeti.iteratedFDerivAlong ℝ ns f.1
        (stdSimplexPts n e.endpoints.1 + s • v_e)) = fun _ ↦ 0 := funext fun s ↦ by
      rw [show stdSimplexPts n e.endpoints.1 + s • v_e =
          (1 - s) • stdSimplexPts n e.endpoints.1 + s • stdSimplexPts n e.endpoints.2 by
        simp only [v_e, sub_smul, one_smul, smul_sub]; abel]
      exact hnormal_line ns hns_len hns_norm s
    rw [hfun0]
    rcases ts.length with _ | m' <;> simp
  intro ws hwslen t
  have hfull := iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hf_cd
    (r := ws.length) (WithTop.coe_le_coe.mpr le_top) hspan_S
    (fun vs hvslen hvs ↦ hS_line ws.length hwslen vs hvslen hvs t)
  rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
      List.ofFn (fun i : Fin ws.length ↦ ws[i]) = ws),
    TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
      (hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)) _ _, hfull]
  simp

/-- Dividing an element of `ker (simplexJetLM n hn d c w)` by the full bubble
`(∏ i, baryCoord i ^ r)` maps into `ker (simplexJetLM n hn (d - (n + 1) * r) (c - n * r)
(w - (n - 1) * r))`. -/
theorem bubble_mem_ker_simplexJetLM {n : ℕ} (hn : 2 ≤ n) {d c w r : ℕ}
    (hcdw : w ≤ c ∧ 2 * c ≤ d + 1)
    {f : Module.polyFunSubmodule (Fin n → ℝ) d}
    (hf : f ∈ LinearMap.ker (simplexJetLM n hn d c w))
    {g : (Fin n → ℝ) → ℝ} (hg : g ∈ Module.polyFunSubmodule (Fin n → ℝ) (d - (n + 1) * r))
    (hcr : 0 < w - (n - 1) * r → n * r ≤ c)
    (hcd : 0 < w - (n - 1) * r → (n + 1) * r ≤ d)
    (hfg : ∀ x, f.1 x = (∏ i : Fin (n + 1),
      (baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) i x) ^ r) * g x) :
    (⟨g, hg⟩ : Module.polyFunSubmodule (Fin n → ℝ) (d - (n + 1) * r)) ∈
      LinearMap.ker (simplexJetLM n hn (d - (n + 1) * r) (c - n * r) (w - (n - 1) * r)) := by
  have hker := (mem_ker_simplexJetLM_iff hn).mp hf
  rw [mem_ker_simplexJetLM_iff hn]
  refine ⟨vanishesAtVertices_of_bubble_mul hg hfg hker.1, fun e j' s ws hwslen _ ↦ ?_⟩
  have hpos : 0 < w - (n - 1) * r := lt_of_le_of_lt (Nat.zero_le _) j'.isLt
  have hnr : n * r ≤ c := hcr hpos
  have hdr : (n + 1) * r ≤ d := hcd hpos
  let j : Fin w := ⟨j'.1 + (n - 1) * r, by have := j'.isLt; omega⟩
  let N' := Int.toNat (((d - (n + 1) * r : ℕ) : ℤ) - 2 * ((c - n * r : ℕ) : ℤ) + 1 + j'.1)
  let N := Int.toNat ((d : ℤ) - 2 * c + 1 + j.1)
  have hN : N' = N := by
    have h1 : (n + 1) * r = n * r + r := by ring
    have h2 : (n - 1) * r + r = n * r := by
      have : 1 ≤ n := by omega
      calc (n - 1) * r + r = (n - 1 + 1) * r := by ring
        _ = n * r := by rw [Nat.sub_add_cancel this]
    dsimp only [N', N, j]
    congr 1
    omega
  let t : ℝ := ((s.1 : ℝ) + 1) / ((N : ℝ) + 1)
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have ht0 : 0 < t := div_pos (by positivity) hden
  have hs_lt : s.1 < N := hN ▸ s.isLt
  have ht1 : t < 1 := (div_lt_one hden).mpr (by exact_mod_cast Nat.succ_lt_succ hs_lt)
  have hpt : edgeNodePoint n e N' s =
      (1 - t) • stdSimplexPts n e.endpoints.1 + t • stdSimplexPts n e.endpoints.2 := by
    unfold edgeNodePoint
    rw [show (N' : ℝ) = (N : ℝ) from congrArg Nat.cast hN]
  change TauCeti.iteratedFDerivAlong ℝ ws g (edgeNodePoint n e N' s) = 0
  rw [hpt]
  exact vanishesFullJet_of_bubble_mul_edge hn hg hfg e.fst_ne_snd ht0 ht1
    (fun us hus ↦ polyFunSubmodule_edge_fullJet_vanish_of_mem_ker hn hcdw hf e us hus t)
    ws (by omega)

end SimplexJetKernel

end Papers.arxiv_2202_05837

end
