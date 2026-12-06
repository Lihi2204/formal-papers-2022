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

public import Papers.arxiv_2202_05837.TruncatedLattice2D
public import Papers.arxiv_2202_05837.JetCalculus
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Intrinsic Euclidean Sub-Simplex Normal Bases, Edge Jet Transport, and 4D Grid Witness

Intrinsic Euclidean normal subspaces and bases `subsimplexNormalBasis` on
`EuclideanSpace ℝ (Fin d)` depending solely on vertex sets `S : Set (EuclideanSpace ℝ (Fin d))`,
$S_2$-equivariant interior edge indexing `EdgeInteriorIdx` and weights `edgeInteriorWeights`,
transport of Euclidean vertex and edge-normal jet constraints to `LinearMap.ker (simplexJetLM ...)`,
equivariant matching across shared sub-simplices (`sharedFacePerm`,
`baryPoint_face_sharedFacePerm`), and a 4D two-simplex conforming grid non-vacuity witness
(`witnessSimplex4D`) for `main.tex`.

## Main declarations

* `Papers.arxiv_2202_05837.subsimplexNormalSubspace`, `subsimplexNormalBasis`,
  `finrank_subsimplexNormalSubspace_face`,
  `baryCoord_linear_subsimplexNormalBasis_faceOpposite_ne_zero`: intrinsic orthogonal normal
  subspaces, canonical normal bases, dimensions, and facet transversality.
* `Papers.arxiv_2202_05837.EdgeInteriorIdx`, `edgeInteriorEquivFin`, `edgeInteriorWeights`:
  $S_2$-equivariant interior edge index carrier and strictly interior barycentric weights.
* `Papers.arxiv_2202_05837.vanishesAtVertices_of_euclidean_vertexJets`,
  `edge_fullJet_vanish_of_euclidean_jets`, `pullback_mem_ker_simplexJetLM_of_euclidean_jets`:
  Euclidean vertex and edge jet vanishing and reference-chart pullback into `ker simplexJetLM`.
* `Papers.arxiv_2202_05837.sharedFacePerm`, `baryPoint_face_sharedFacePerm`: vertex-permutation
  alignment and equivariant barycentric node matching across shared sub-simplices.
* `Papers.arxiv_2202_05837.witnessSimplex4D`, `witnessSimplex4D_isSimplicialGrid`,
  `exists_nonempty_isSimplicialGrid_euclidean_four`: 4D conforming simplicial grid witness.

## Source correspondence

* `main.tex`: Section 2 (`(2.1)`--`(2.4)`, Lemma 2.1, Theorems 2.1--2.2) and
  Section 3 (`(3.1)`--`(3.5)`, Theorems 3.1--3.2).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Intrinsic Sub-Simplex Normal Subspaces and Bases on `EuclideanSpace ℝ (Fin d)` -/

section NormalSubspace

/-- Orthogonal complement `(vectorSpan ℝ S)ᗮ` in `EuclideanSpace ℝ (Fin d)` of the affine
direction space of `S`. -/
@[nolint defsWithUnderscore]
noncomputable def subsimplexNormalSubspace (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (vectorSpan ℝ S)ᗮ

theorem subsimplexNormalSubspace_def (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    subsimplexNormalSubspace d S = (vectorSpan ℝ S)ᗮ := by rfl

@[simp, grind =] theorem mem_subsimplexNormalSubspace_iff {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ subsimplexNormalSubspace d S ↔ v ∈ (vectorSpan ℝ S)ᗮ := by rfl

/-- For every `S : Set (EuclideanSpace ℝ (Fin d))`, `vectorSpan ℝ S` and
`subsimplexNormalSubspace d S` span `EuclideanSpace ℝ (Fin d)`. -/
theorem vectorSpan_sup_subsimplexNormalSubspace_eq_top (d : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    vectorSpan ℝ S ⊔ subsimplexNormalSubspace d S = ⊤ :=
  Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- The vertex range of `K.face hI` equals `K.points '' (I : Set (Fin (d + 1)))`. -/
theorem range_face_points {E : Type*} [AddCommGroup E] [Module ℝ E] {d m' : ℕ}
    (K : Affine.Simplex ℝ E d) {I : Finset (Fin (d + 1))} (hI : I.card = m' + 1) :
    Set.range (K.face hI).points = K.points '' (I : Set (Fin (d + 1))) := by
  ext x; simp only [Set.mem_range, Affine.Simplex.face_points, Set.mem_image, Finset.mem_coe]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨I.orderEmbOfFin hI j, Finset.orderEmbOfFin_mem I hI j, hj⟩,
    fun ⟨v, hv, hvx⟩ ↦ ⟨(I.orderIsoOfFin hI).symm ⟨v, hv⟩,
      (congrArg K.points (congrArg Subtype.val
        ((I.orderIsoOfFin hI).apply_symm_apply ⟨v, hv⟩))).trans hvx⟩⟩

/-- The vector span of an `m'`-dimensional face `K.points '' I` (`I.card = m' + 1`) of `K` has
dimension `m'`. -/
theorem finrank_vectorSpan_face {d m' : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {I : Finset (Fin (d + 1))} (hI : I.card = m' + 1) :
    Module.finrank ℝ (vectorSpan ℝ (K.points '' (I : Set (Fin (d + 1))))) = m' := by
  rw [← range_face_points K hI]
  exact (K.face hI).independent.finrank_vectorSpan (Fintype.card_fin (m' + 1))

/-- The orthogonal normal subspace to an `m'`-dimensional face `K.points '' I` (`I.card = m' + 1`)
of `K` in `EuclideanSpace ℝ (Fin d)` has dimension `d - m'`. -/
theorem finrank_subsimplexNormalSubspace_face {d m' : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {I : Finset (Fin (d + 1))} (hI : I.card = m' + 1) :
    Module.finrank ℝ (subsimplexNormalSubspace d (K.points '' (I : Set (Fin (d + 1))))) =
      d - m' := by
  have horth := Submodule.finrank_add_finrank_orthogonal
    (vectorSpan ℝ (K.points '' (I : Set (Fin (d + 1)))))
  rw [finrank_vectorSpan_face K hI, finrank_euclideanSpace_fin] at horth
  rw [subsimplexNormalSubspace_def]; omega

/-- For `2 ≤ d`, the normal subspace to any edge `e : SimplexEdge d` of `K` has dimension
`(d - 2) + 1`. -/
theorem finrank_subsimplexNormalSubspace_edge {d : ℕ} (hn : 2 ≤ d)
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (e : SimplexEdge d) :
    Module.finrank ℝ (subsimplexNormalSubspace d (K.points '' (e.1 : Set (Fin (d + 1))))) =
      (d - 2) + 1 := by
  rw [finrank_subsimplexNormalSubspace_face K (m' := 1) e.2]; omega

/-- Canonical family of `k'` vectors spanning `subsimplexNormalSubspace d S` when its dimension
equals `k'`; depends solely on `d`, `k'`, and the point set `S`. -/
@[nolint defsWithUnderscore]
noncomputable def subsimplexNormalBasis (d k' : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    Fin k' → EuclideanSpace ℝ (Fin d) :=
  if h : Module.finrank ℝ (subsimplexNormalSubspace d S) = k' then
    fun t ↦ ((Module.finBasis ℝ (subsimplexNormalSubspace d S)).reindex (finCongr h) t :
      EuclideanSpace ℝ (Fin d))
  else 0

theorem subsimplexNormalBasis_def (d k' : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    subsimplexNormalBasis d k' S =
      if h : Module.finrank ℝ (subsimplexNormalSubspace d S) = k' then
        fun t ↦ ((Module.finBasis ℝ (subsimplexNormalSubspace d S)).reindex (finCongr h) t :
          EuclideanSpace ℝ (Fin d))
      else 0 := by rfl

/-- Each vector of `subsimplexNormalBasis d k' S` lies in `subsimplexNormalSubspace d S` when
`Module.finrank ℝ (subsimplexNormalSubspace d S) = k'`. -/
theorem subsimplexNormalBasis_mem {d k' : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (h : Module.finrank ℝ (subsimplexNormalSubspace d S) = k') (t : Fin k') :
    subsimplexNormalBasis d k' S t ∈ subsimplexNormalSubspace d S := by
  rw [subsimplexNormalBasis_def, dite_eq_left h]
  exact ((Module.finBasis ℝ (subsimplexNormalSubspace d S)).reindex (finCongr h) t).2

/-- When `Module.finrank ℝ (subsimplexNormalSubspace d S) = k'`, `subsimplexNormalBasis d k' S`
is linearly independent over `ℝ`. -/
theorem linearIndependent_subsimplexNormalBasis {d k' : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (h : Module.finrank ℝ (subsimplexNormalSubspace d S) = k') :
    LinearIndependent ℝ (subsimplexNormalBasis d k' S) := by
  rw [subsimplexNormalBasis_def, dite_eq_left h]
  exact ((Module.finBasis ℝ (subsimplexNormalSubspace d S)).reindex
    (finCongr h)).linearIndependent.map' (subsimplexNormalSubspace d S).subtype
    (Submodule.ker_subtype _)

/-- When `Module.finrank ℝ (subsimplexNormalSubspace d S) = k'`, the range of
`subsimplexNormalBasis d k' S` spans `subsimplexNormalSubspace d S`. -/
theorem span_range_subsimplexNormalBasis {d k' : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (h : Module.finrank ℝ (subsimplexNormalSubspace d S) = k') :
    Submodule.span ℝ (Set.range (subsimplexNormalBasis d k' S)) =
      subsimplexNormalSubspace d S := by
  rw [subsimplexNormalBasis_def, dite_eq_left h]
  let W := subsimplexNormalSubspace d S; let b := (Module.finBasis ℝ W).reindex (finCongr h)
  have hrng : Set.range (fun t : Fin k' ↦ (b t : EuclideanSpace ℝ (Fin d))) =
      W.subtype '' Set.range b := by ext x; simp [Set.mem_range]
  rw [hrng, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]

/-- When `Module.finrank ℝ (subsimplexNormalSubspace d S) = k'`, `(affineSpan ℝ S).direction`
and `Set.range (subsimplexNormalBasis d k' S)` span `EuclideanSpace ℝ (Fin d)`. -/
theorem direction_affineSpan_sup_span_subsimplexNormalBasis_eq_top {d k' : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (h : Module.finrank ℝ (subsimplexNormalSubspace d S) = k') :
    (affineSpan ℝ S).direction ⊔
      Submodule.span ℝ (Set.range (subsimplexNormalBasis d k' S)) = ⊤ := by
  rw [direction_affineSpan, span_range_subsimplexNormalBasis h,
    vectorSpan_sup_subsimplexNormalSubspace_eq_top]

/-- Vanishing of `iteratedFDerivAlong` on all `axisDirList (subsimplexNormalBasis d (c' + 1) S) β.1`
(`β : SimplexBaryIndex c' r`) implies vanishing on every list of `r` vectors in
`subsimplexNormalSubspace d S`. -/
theorem iteratedFDerivAlong_eq_zero_of_subsimplexNormalBasis {d c' r : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hdim : Module.finrank ℝ (subsimplexNormalSubspace d S) = c' + 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (∞ : ℕ∞ω) f)
    {x : EuclideanSpace ℝ (Fin d)}
    (hbasis : ∀ β : SimplexBaryIndex c' r,
      TauCeti.iteratedFDerivAlong ℝ (axisDirList (subsimplexNormalBasis d (c' + 1) S) β.1) f x = 0)
    {ws : List (EuclideanSpace ℝ (Fin d))} (hwslen : ws.length = r)
    (hws : ∀ u ∈ ws, u ∈ subsimplexNormalSubspace d S) :
    TauCeti.iteratedFDerivAlong ℝ ws f x = 0 := by
  let nb := subsimplexNormalBasis d (c' + 1) S
  refine iteratedFDerivAlong_eq_zero_of_span hf (WithTop.coe_le_coe.mpr le_top) (Set.range nb)
    (fun us huslen hus ↦ ?_) hwslen fun u hu ↦ by
      rw [span_range_subsimplexNormalBasis hdim]; exact hws u hu
  obtain ⟨γ, hγ⟩ := exists_perm_axisDirList nb us hus
  have hsum_γ : ∑ t : Fin (c' + 1), γ t = r := by
    rw [← length_axisDirList nb γ, ← hγ.length_eq, huslen]
  rw [hγ.iteratedFDerivAlong_eq hf (WithTop.coe_le_coe.mpr le_top)]
  exact hbasis ⟨γ, hsum_γ⟩

/-- For any facet `{i}ᶜ` of `K` (`[NeZero d]`), the normal basis vector is transverse to
`baryCoord K finrank_euclideanSpace_fin i`. -/
theorem baryCoord_linear_subsimplexNormalBasis_faceOpposite_ne_zero {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    (baryCoord K finrank_euclideanSpace_fin i).linear
      (subsimplexNormalBasis d 1
        (K.points '' (({i}ᶜ : Finset (Fin (d + 1))) : Set (Fin (d + 1)))) 0) ≠ 0 := by
  classical
  let I : Finset (Fin (d + 1)) := {i}ᶜ
  have hd_pos : 1 ≤ d := NeZero.one_le
  have hI : I.card = (d - 1) + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]; omega
  let S : Set (EuclideanSpace ℝ (Fin d)) := K.points '' (I : Set (Fin (d + 1)))
  have hfin_v : Module.finrank ℝ (vectorSpan ℝ S) = d - 1 := finrank_vectorSpan_face K hI
  have hfin_n : Module.finrank ℝ (subsimplexNormalSubspace d S) = 1 := by
    rw [finrank_subsimplexNormalSubspace_face K hI]; omega
  let v := subsimplexNormalBasis d 1 S 0
  have hv_ne : v ≠ 0 := (linearIndependent_subsimplexNormalBasis hfin_n).ne_zero 0
  have hv_orth : v ∈ (vectorSpan ℝ S)ᗮ := subsimplexNormalBasis_mem hfin_n 0
  let ℓ := (baryCoord K finrank_euclideanSpace_fin i).linear
  have hℓ_ne : ℓ ≠ 0 := baryCoord_linear_ne_zero K finrank_euclideanSpace_fin i
  have hℓ_surj : Function.Surjective ℓ := fun y ↦ by
    obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by by_contra! hall; exact hℓ_ne (LinearMap.ext hall)
    exact ⟨(y / ℓ u) • u, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]⟩
  have hfin_ker : Module.finrank ℝ (LinearMap.ker ℓ) = d - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [LinearMap.range_eq_top.mpr hℓ_surj, finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at hrk; omega
  have hvspan_le : vectorSpan ℝ S ≤ LinearMap.ker ℓ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro w ⟨p₁, ⟨j₁, hj₁, rfl⟩, p₂, ⟨j₂, hj₂, rfl⟩, rfl⟩
    have hj₁i : i ≠ j₁ := fun h ↦ by have hm : j₁ ∈ I := hj₁; simp [I, h] at hm
    have hj₂i : i ≠ j₂ := fun h ↦ by have hm : j₂ ∈ I := hj₂; simp [I, h] at hm
    change (baryCoord K finrank_euclideanSpace_fin i).linear (K.points j₁ -ᵥ K.points j₂) = 0
    rw [(baryCoord K finrank_euclideanSpace_fin i).linear_apply_vsub, vsub_eq_sub,
      baryCoord_apply_vertex, baryCoord_apply_vertex]; simp [hj₁i, hj₂i]
  have hvspan_eq : vectorSpan ℝ S = LinearMap.ker ℓ :=
    Submodule.eq_of_le_of_finrank_eq hvspan_le (hfin_v.trans hfin_ker.symm)
  exact fun hzero ↦ hv_ne (inner_self_eq_zero.mp (hv_orth v (hvspan_eq.symm ▸ hzero)))

end NormalSubspace

/-! ### 2. $S_2$-Equivariant Interior Edge Indexing (`EdgeInteriorIdx`) -/

section EdgeInterior

/-- Finset of strictly positive integer barycentric pairs `(a 0, a 1)` summing to `N + 1`. -/
@[nolint defsWithUnderscore]
def edgeInteriorFinset (N : ℕ) : Finset (Fin 2 → ℕ) :=
  (simplexBaryIndexFinset 1 (N + 1)).filter fun a ↦ 1 ≤ a 0 ∧ 1 ≤ a 1

theorem edgeInteriorFinset_def (N : ℕ) :
    edgeInteriorFinset N =
      (simplexBaryIndexFinset 1 (N + 1)).filter fun a ↦ 1 ≤ a 0 ∧ 1 ≤ a 1 := by rfl

theorem mem_edgeInteriorFinset_iff {N : ℕ} {a : Fin 2 → ℕ} :
    a ∈ edgeInteriorFinset N ↔ a 0 + a 1 = N + 1 ∧ 1 ≤ a 0 ∧ 1 ≤ a 1 := by
  simp [edgeInteriorFinset, mem_simplexBaryIndexFinset_iff, Fin.sum_univ_two]

/-- $S_2$-equivariant carrier of `N` strictly interior barycentric indices on an edge. -/
@[nolint defsWithUnderscore]
abbrev EdgeInteriorIdx (N : ℕ) : Type :=
  {a : Fin 2 → ℕ // a 0 + a 1 = N + 1 ∧ 1 ≤ a 0 ∧ 1 ≤ a 1}

/-- Finite type instance on `EdgeInteriorIdx N`. -/
@[nolint defsWithUnderscore]
instance instFintypeEdgeInteriorIdx (N : ℕ) : Fintype (EdgeInteriorIdx N) :=
  Fintype.ofFinset (p := {a : Fin 2 → ℕ | a 0 + a 1 = N + 1 ∧ 1 ≤ a 0 ∧ 1 ≤ a 1})
    (edgeInteriorFinset N) fun _ ↦ mem_edgeInteriorFinset_iff

/-- Canonical bijection between `EdgeInteriorIdx N` and `Fin N` sending `a` to `a 1 - 1`. -/
@[nolint defsWithUnderscore]
def edgeInteriorEquivFin (N : ℕ) : EdgeInteriorIdx N ≃ Fin N where
  toFun a := ⟨a.1 1 - 1, by have := a.2; omega⟩
  invFun r := ⟨fun j ↦ if j = 0 then N - r.1 else r.1 + 1, by
    have hr := r.isLt; simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]; omega⟩
  left_inv a := Subtype.ext <| funext fun j ↦ by have := a.2; fin_cases j <;> (dsimp; omega)
  right_inv r := Fin.ext <| by dsimp

@[simp] theorem edgeInteriorEquivFin_apply_val (N : ℕ) (a : EdgeInteriorIdx N) :
    (edgeInteriorEquivFin N a : ℕ) = a.1 1 - 1 := by rfl
@[simp] theorem edgeInteriorEquivFin_symm_apply_zero (N : ℕ) (r : Fin N) :
    ((edgeInteriorEquivFin N).symm r).1 0 = N - r.1 := by rfl
@[simp] theorem edgeInteriorEquivFin_symm_apply_one (N : ℕ) (r : Fin N) :
    ((edgeInteriorEquivFin N).symm r).1 1 = r.1 + 1 := by rfl
@[simp] theorem card_edgeInteriorIdx (N : ℕ) : Fintype.card (EdgeInteriorIdx N) = N := by
  rw [Fintype.card_congr (edgeInteriorEquivFin N), Fintype.card_fin]

/-- Action of `Equiv.Perm (Fin 2)` on `EdgeInteriorIdx N` by precomposition. -/
@[nolint defsWithUnderscore]
def EdgeInteriorIdx.perm {N : ℕ} (σ : Equiv.Perm (Fin 2)) (a : EdgeInteriorIdx N) :
    EdgeInteriorIdx N :=
  ⟨a.1 ∘ σ, by
    have hsum : a.1 (σ 0) + a.1 (σ 1) = a.1 0 + a.1 1 := by
      simpa only [Fin.sum_univ_two] using Equiv.sum_comp σ a.1
    refine ⟨hsum.trans a.2.1, ?_, ?_⟩
    · change 1 ≤ a.1 (σ 0); generalize σ 0 = k; fin_cases k <;> [exact a.2.2.1; exact a.2.2.2]
    · change 1 ≤ a.1 (σ 1); generalize σ 1 = k; fin_cases k <;> [exact a.2.2.1; exact a.2.2.2]⟩

@[simp] theorem EdgeInteriorIdx.coe_perm {N : ℕ} (σ : Equiv.Perm (Fin 2)) (a : EdgeInteriorIdx N) :
    (EdgeInteriorIdx.perm σ a).1 = a.1 ∘ σ := by rfl

/-- Equivariant barycentric weights `a j / (N + 1)` on a 1-simplex for `EdgeInteriorIdx N`. -/
@[nolint defsWithUnderscore]
noncomputable def edgeInteriorWeights (N : ℕ) (a : Fin 2 → ℕ) : Fin 2 → ℝ :=
  fun j ↦ (a j : ℝ) / ((N : ℝ) + 1)

theorem edgeInteriorWeights_def (N : ℕ) (a : Fin 2 → ℕ) (j : Fin 2) :
    edgeInteriorWeights N a j = (a j : ℝ) / ((N : ℝ) + 1) := by rfl

/-- For every `a : EdgeInteriorIdx N`, `edgeInteriorWeights N a.1 j` is strictly positive. -/
theorem edgeInteriorWeights_pos {N : ℕ} (a : EdgeInteriorIdx N) (j : Fin 2) :
    0 < edgeInteriorWeights N a.1 j := by
  rw [edgeInteriorWeights_def]
  have hj : 1 ≤ a.1 j := by fin_cases j <;> [exact a.2.2.1; exact a.2.2.2]
  exact div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)

/-- For every `a : EdgeInteriorIdx N`, `edgeInteriorWeights N a.1` sums to `1`. -/
theorem sum_edgeInteriorWeights {N : ℕ} (a : EdgeInteriorIdx N) :
    ∑ j : Fin 2, edgeInteriorWeights N a.1 j = 1 := by
  have hden : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [Fin.sum_univ_two, edgeInteriorWeights_def, edgeInteriorWeights_def, ← add_div,
    ← Nat.cast_add, a.2.1, Nat.cast_add, Nat.cast_one, div_self hden]

/-- $S_2$-equivariance of `edgeInteriorWeights`. -/
theorem edgeInteriorWeights_perm (N : ℕ) (σ : Equiv.Perm (Fin 2)) (a : Fin 2 → ℕ) (j : Fin 2) :
    edgeInteriorWeights N (a ∘ σ) j = edgeInteriorWeights N a (σ j) := by rfl

/-- Explicit segment expansion of `baryPoint (K.face e.2)` at `(edgeInteriorEquivFin N).symm r`. -/
theorem baryPoint_face_edgeInteriorWeights_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d N : ℕ} (K : Affine.Simplex ℝ E d) (e : SimplexEdge d) (r : Fin N) :
    baryPoint (K.face e.2) (edgeInteriorWeights N ((edgeInteriorEquivFin N).symm r).1) =
      (1 - ((r : ℝ) + 1) / ((N : ℝ) + 1)) • K.points e.endpoints.1 +
        (((r : ℝ) + 1) / ((N : ℝ) + 1)) • K.points e.endpoints.2 := by
  let a := (edgeInteriorEquivFin N).symm r
  rw [baryPoint_eq_sum_smul (K.face e.2) _ (sum_edgeInteriorWeights a), Fin.sum_univ_two]
  have hp0 : (K.face e.2).points 0 = K.points e.endpoints.1 := by
    rw [Affine.Simplex.face_points, ← SimplexEdge.endpoints_fst]
  have hp1 : (K.face e.2).points 1 = K.points e.endpoints.2 := by
    rw [Affine.Simplex.face_points, ← SimplexEdge.endpoints_snd]
  have hw0 : edgeInteriorWeights N a.1 0 = 1 - ((r : ℝ) + 1) / ((N : ℝ) + 1) := by
    have hden : ((N : ℝ) + 1) ≠ 0 := by positivity
    rw [edgeInteriorWeights_def, edgeInteriorEquivFin_symm_apply_zero, Nat.cast_sub r.isLt.le]
    field_simp; ring
  have hw1 : edgeInteriorWeights N a.1 1 = ((r : ℝ) + 1) / ((N : ℝ) + 1) := by
    rw [edgeInteriorWeights_def, edgeInteriorEquivFin_symm_apply_one, Nat.cast_add, Nat.cast_one]
  rw [hp0, hp1, hw0, hw1]

end EdgeInterior

/-! ### 3. Euclidean Vertex + Edge Normal Jet Vanishing and Pullback to `ker simplexJetLM` -/

section EuclideanJetPullback

/-- Pulling back `f ∈ Module.polyFunSubmodule E k` along `K.refAffineEquiv hdim` lands in
`Module.polyFunSubmodule (Fin d → ℝ) k`. -/
theorem comp_refAffineEquiv_mem_polyFunSubmodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d k : ℕ} (K : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k) :
    (fun y ↦ f (K.refAffineEquiv hdim y)) ∈ Module.polyFunSubmodule (Fin d → ℝ) k := by
  obtain ⟨P, hP, hfP⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv
    (K.refAffineEquiv hdim).symm).mp hf
  exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv (AffineEquiv.refl ℝ (Fin d → ℝ))).mpr
    ⟨P, hP, fun y ↦ by rw [hfP (K.refAffineEquiv hdim y), AffineEquiv.symm_apply_apply,
      AffineEquiv.refl_apply]⟩

/-- `K.refAffineEquiv hdim` sends `stdSimplexPts d v` to `K.points v`. -/
theorem refAffineEquiv_stdSimplexPts {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (K : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (v : Fin (d + 1)) :
    K.refAffineEquiv hdim (stdSimplexPts d v) = K.points v := by
  cases v using Fin.lastCases with
  | last => rw [stdSimplexPts_last, K.refAffineEquiv_zero hdim]
  | cast j => rw [stdSimplexPts_castSucc, K.refAffineEquiv_single hdim j]

/-- Vanishing of Euclidean coordinate partial derivatives of order `< c` at all vertices of `K`
implies `VanishesAtVertices K c p.1`. -/
theorem vanishesAtVertices_of_euclidean_vertexJets {d k c : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k}
    (hvert : ∀ (v : Fin (d + 1)) (α : VertexJetMulti d c),
      polyDirJetLM k (K.points v) (axisDirList (EuclideanSpace.basisFun (Fin d) ℝ) α.1) p = 0) :
    VanishesAtVertices K c p.1 := by
  have hp_cd : ContDiff ℝ (∞ : ℕ∞ω) p.1 := contDiff_of_mem_polyFunSubmodule p.2 ∞
  rw [vanishesAtVertices_iff_axisDirList K (EuclideanSpace.basisFun (Fin d) ℝ).toBasis c hp_cd]
  intro v α hα; rw [OrthonormalBasis.coe_toBasis (EuclideanSpace.basisFun (Fin d) ℝ)]
  simpa only [polyDirJetLM_apply] using hvert v ⟨α, hα⟩

/-- Vanishing of Euclidean vertex jets (`< c`) at the two endpoints of `e` and edge-normal jets
(`< w`) along `e` (`2 ≤ d`, `w ≤ c`, `2 * c ≤ k + 1`) forces all directional derivatives of order
`< w` to vanish along the entire affine line of `e` and on `(K.face e.2).closedInterior`, hence all
full Fréchet jets of order `≤ w - 1` (`1 ≤ w`) vanish on `(K.face e.2).closedInterior`. -/
theorem single_edge_fullJet_vanish_of_euclidean_jets {d k c w : ℕ} (hn : 2 ≤ d)
    (hwc : w ≤ c) (hck : 2 * c ≤ k + 1) (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k} (e : SimplexEdge d)
    (hvert : ∀ v ∈ e.1, ∀ α : VertexJetMulti d c,
      polyDirJetLM k (K.points v) (axisDirList (EuclideanSpace.basisFun (Fin d) ℝ) α.1) p = 0)
    (hedge : ∀ (j' : Fin w) (β : SimplexBaryIndex (d - 2) j')
      (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 2 * c + 1 + j'))),
      polyDirJetLM k
        (baryPoint (K.face e.2) (edgeInteriorWeights (Int.toNat ((k : ℤ) - 2 * c + 1 + j')) a.1))
        (axisDirList
          (subsimplexNormalBasis d ((d - 2) + 1) (K.points '' (e.1 : Set (Fin (d + 1))))) β.1)
        p = 0) :
    (∀ ws : List (EuclideanSpace ℝ (Fin d)), ws.length < w →
      ∀ t : ℝ, TauCeti.iteratedFDerivAlong ℝ ws p.1
        ((1 - t) • K.points e.endpoints.1 + t • K.points e.endpoints.2) = 0) ∧
    (∀ ws : List (EuclideanSpace ℝ (Fin d)), ws.length < w →
      ∀ x ∈ (K.face e.2).closedInterior, TauCeti.iteratedFDerivAlong ℝ ws p.1 x = 0) ∧
    (∀ r ≤ w - 1, 1 ≤ w → ∀ x ∈ (K.face e.2).closedInterior, iteratedFDeriv ℝ r p.1 x = 0) := by
  classical
  have hp_cd : ContDiff ℝ (∞ : ℕ∞ω) p.1 := contDiff_of_mem_polyFunSubmodule p.2 ∞
  have hv_end : ∀ v ∈ e.1, ∀ vs : List (EuclideanSpace ℝ (Fin d)), vs.length < c →
      TauCeti.iteratedFDerivAlong ℝ vs p.1 (K.points v) = 0 := by
    intro v hv vs hlen
    let bas := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    have hzero : ∀ ws : List (EuclideanSpace ℝ (Fin d)), ws.length = vs.length →
        (∀ u ∈ ws, u ∈ Set.range bas) →
        TauCeti.iteratedFDerivAlong ℝ ws p.1 (K.points v) = 0 := fun ws hwslen hws ↦ by
      obtain ⟨β, hβ⟩ := exists_perm_axisDirList bas ws hws
      have hsum_β : ∑ j : Fin d, β j < c := by
        rw [← length_axisDirList bas β, ← hβ.length_eq, hwslen]; exact hlen
      rw [hβ.iteratedFDerivAlong_eq hp_cd (WithTop.coe_le_coe.mpr le_top)]
      simpa only [bas, OrthonormalBasis.coe_toBasis, polyDirJetLM_apply] using
        hvert v hv ⟨β, hsum_β⟩
    have hfull := iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hp_cd
      (r := vs.length) (WithTop.coe_le_coe.mpr le_top) bas.span_eq hzero
    rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
        List.ofFn (fun t : Fin vs.length ↦ vs[t]) = vs),
      TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
        (hp_cd.of_le (WithTop.coe_le_coe.mpr le_top)) _ (K.points v), hfull]
    simp
  let S_e : Set (EuclideanSpace ℝ (Fin d)) := K.points '' (e.1 : Set (Fin (d + 1)))
  have hfin_e : Module.finrank ℝ (subsimplexNormalSubspace d S_e) = (d - 2) + 1 :=
    finrank_subsimplexNormalSubspace_edge hn K e
  let p₀ := K.points e.endpoints.1; let p₁ := K.points e.endpoints.2; let v_e := p₁ - p₀
  have hS_pair : S_e = {p₁, p₀} := by
    have heq : (e.1 : Set (Fin (d + 1))) = {e.endpoints.2, e.endpoints.1} := by
      rw [e.eq_pair, Finset.coe_insert, Finset.coe_singleton, Set.pair_comm]
    rw [show S_e = K.points '' (e.1 : Set (Fin (d + 1))) from rfl, heq, Set.image_pair]
  have hvspan_eq :
      vectorSpan ℝ S_e = Submodule.span ℝ ({v_e} : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hS_pair, vectorSpan_pair, vsub_eq_sub]
  let S_full : Set (EuclideanSpace ℝ (Fin d)) :=
    {v_e} ∪ (subsimplexNormalSubspace d S_e : Set (EuclideanSpace ℝ (Fin d)))
  have hspan_full : Submodule.span ℝ S_full = ⊤ := by
    rw [Submodule.span_union, Submodule.span_coe_eq_restrictScalars,
      Submodule.restrictScalars_self, ← hvspan_eq, vectorSpan_sup_subsimplexNormalSubspace_eq_top]
  have hnormal_line : ∀ us : List (EuclideanSpace ℝ (Fin d)), us.length < w →
      (∀ u ∈ us, u ∈ subsimplexNormalSubspace d S_e) →
      ∀ t : ℝ, TauCeti.iteratedFDerivAlong ℝ us p.1 ((1 - t) • p₀ + t • p₁) = 0 := by
    intro us hus hu
    let q : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.iteratedFDerivAlong ℝ us p.1
    have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (k - us.length) :=
      (iteratedFDerivAlong_mem_polyFunSubmodule p.2 us).1
    let j' : Fin w := ⟨us.length, hus⟩
    let M : ℕ := Int.toNat ((k : ℤ) - 2 * c + 1 + j'.1)
    refine polyFunSubmodule_segment_eq_zero_of_interior hq_mem p₀ p₁
      (c - us.length) (c - us.length) M (by dsimp [M, j']; omega)
      (fun j hj ↦ by
        rw [← TauCeti.iteratedFDerivAlong_append]
        exact hv_end e.endpoints.1 e.fst_mem _
          (by rw [List.length_append, List.length_replicate]; omega))
      (fun j hj ↦ by
        rw [← TauCeti.iteratedFDerivAlong_append]
        exact hv_end e.endpoints.2 e.snd_mem _
          (by rw [List.length_append, List.length_replicate]; omega))
      (fun r ↦ ?_)
    change TauCeti.iteratedFDerivAlong ℝ us p.1
      ((1 - ((r : ℝ) + 1) / ((M : ℝ) + 1)) • K.points e.endpoints.1 +
        (((r : ℝ) + 1) / ((M : ℝ) + 1)) • K.points e.endpoints.2) = 0
    rw [← baryPoint_face_edgeInteriorWeights_symm K e r]
    exact iteratedFDerivAlong_eq_zero_of_subsimplexNormalBasis hfin_e hp_cd
      (fun β ↦ (polyDirJetLM_apply _ _ _ p).symm.trans
        (hedge j' β ((edgeInteriorEquivFin M).symm r))) rfl hu
  have hS_line : ∀ m' < w, ∀ vs : List (EuclideanSpace ℝ (Fin d)), vs.length = m' →
      (∀ v ∈ vs, v ∈ S_full) →
      ∀ t : ℝ, TauCeti.iteratedFDerivAlong ℝ vs p.1 ((1 - t) • p₀ + t • p₁) = 0 := by
    intro m' hm' vs hvslen hvs t
    let pred : EuclideanSpace ℝ (Fin d) → Bool := fun v ↦ decide (v = v_e)
    let ts := vs.filter pred; let ns := vs.filter (fun v ↦ !pred v)
    have hperm : vs.Perm (ts ++ ns) := by
      have hp : ∀ l : List (EuclideanSpace ℝ (Fin d)),
          l.Perm (l.filter pred ++ l.filter (fun a ↦ !pred a)) := fun l ↦ by
        induction l with
        | nil => exact List.Perm.refl []
        | cons a l ih =>
          cases hpa : pred a
          · exact (List.Perm.cons a ih).trans (by simpa [hpa] using List.perm_middle.symm)
          · simpa [hpa] using List.Perm.cons a ih
      exact hp vs
    have hlen_sum := hperm.length_eq; rw [List.length_append] at hlen_sum
    have hns_len : ns.length < w := by omega
    have hns_norm : ∀ u ∈ ns, u ∈ subsimplexNormalSubspace d S_e := fun u hu ↦
      (hvs u (List.mem_filter.mp hu).1).resolve_left
        (by simpa [pred] using (List.mem_filter.mp hu).2)
    have hts_eq : ts = List.replicate ts.length v_e :=
      List.eq_replicate_iff.mpr ⟨rfl, fun u hu ↦ by simpa [pred] using (List.mem_filter.mp hu).2⟩
    rw [hperm.iteratedFDerivAlong_eq hp_cd (WithTop.coe_le_coe.mpr le_top),
      TauCeti.iteratedFDerivAlong_append, hts_eq]
    have hq_cd : ContDiff ℝ (∞ : ℕ∞ω) (TauCeti.iteratedFDerivAlong ℝ ns p.1) :=
      hp_cd.iteratedFDerivAlong ns (by simp)
    rw [show (1 - t) • p₀ + t • p₁ = p₀ + t • v_e by
        simp only [v_e, sub_smul, one_smul, smul_sub]; abel,
      iteratedFDerivAlong_replicate_eq_iteratedDeriv hq_cd (WithTop.coe_le_coe.mpr le_top),
      show (fun s : ℝ ↦ TauCeti.iteratedFDerivAlong ℝ ns p.1 (p₀ + s • v_e)) = fun _ ↦ 0 from
        funext fun s ↦ by
          rw [show p₀ + s • v_e = (1 - s) • p₀ + s • p₁ by
            simp only [v_e, sub_smul, one_smul, smul_sub]; abel]
          exact hnormal_line ns hns_len hns_norm s]
    rcases ts.length with _ | _ <;> simp
  have hline_all : ∀ ws : List (EuclideanSpace ℝ (Fin d)), ws.length < w →
      ∀ t : ℝ, TauCeti.iteratedFDerivAlong ℝ ws p.1 ((1 - t) • p₀ + t • p₁) = 0 := by
    intro ws hwslen t
    have hfull := iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hp_cd
      (r := ws.length) (WithTop.coe_le_coe.mpr le_top) hspan_full
      (fun vs hvslen hvs ↦ hS_line ws.length hwslen vs hvslen hvs t)
    rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
        List.ofFn (fun i : Fin ws.length ↦ ws[i]) = ws),
      TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
        (hp_cd.of_le (WithTop.coe_le_coe.mpr le_top)) _ _, hfull]; simp
  have hface_all : ∀ ws : List (EuclideanSpace ℝ (Fin d)), ws.length < w →
      ∀ x ∈ (K.face e.2).closedInterior, TauCeti.iteratedFDerivAlong ℝ ws p.1 x = 0 := by
    intro ws hwslen x hx; rcases hx with ⟨u, hu1, _, rfl⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ u hu1, Fin.sum_univ_two]
    have hu0 : u 0 = 1 - u 1 := by rw [Fin.sum_univ_two] at hu1; linarith
    have hp0_eq : (K.face e.2).points 0 = p₀ := by
      rw [Affine.Simplex.face_points, ← SimplexEdge.endpoints_fst]
    have hp1_eq : (K.face e.2).points 1 = p₁ := by
      rw [Affine.Simplex.face_points, ← SimplexEdge.endpoints_snd]
    rw [hu0, hp0_eq, hp1_eq]; exact hline_all ws hwslen (u 1)
  exact ⟨hline_all, hface_all, fun r hr hw1 x hx ↦
    iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hp_cd
      (WithTop.coe_le_coe.mpr le_top) Submodule.span_univ fun ws hwslen _ ↦
        hface_all ws (by omega) x hx⟩

/-- Vanishing of Euclidean vertex jets (`< c`) and edge-normal jets (`< w`) on `K` (`2 ≤ d`,
`w ≤ c`, `2 * c ≤ k + 1`) forces all directional derivatives of order `< w` to vanish along the
entire affine line of every edge `e` and on `(K.face e.2).closedInterior`, hence all full Fréchet
jets of order `≤ w - 1` (`1 ≤ w`) vanish on `(K.face e.2).closedInterior`. -/
theorem edge_fullJet_vanish_of_euclidean_jets {d k c w : ℕ} (hn : 2 ≤ d)
    (hwc : w ≤ c) (hck : 2 * c ≤ k + 1) (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k}
    (hvert : ∀ (v : Fin (d + 1)) (α : VertexJetMulti d c),
      polyDirJetLM k (K.points v) (axisDirList (EuclideanSpace.basisFun (Fin d) ℝ) α.1) p = 0)
    (hedge : ∀ (e : SimplexEdge d) (j' : Fin w) (β : SimplexBaryIndex (d - 2) j')
      (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 2 * c + 1 + j'))),
      polyDirJetLM k
        (baryPoint (K.face e.2) (edgeInteriorWeights (Int.toNat ((k : ℤ) - 2 * c + 1 + j')) a.1))
        (axisDirList
          (subsimplexNormalBasis d ((d - 2) + 1) (K.points '' (e.1 : Set (Fin (d + 1))))) β.1)
        p = 0)
    (e : SimplexEdge d) :
    (∀ ws : List (EuclideanSpace ℝ (Fin d)), ws.length < w →
      ∀ t : ℝ, TauCeti.iteratedFDerivAlong ℝ ws p.1
        ((1 - t) • K.points e.endpoints.1 + t • K.points e.endpoints.2) = 0) ∧
    (∀ ws : List (EuclideanSpace ℝ (Fin d)), ws.length < w →
      ∀ x ∈ (K.face e.2).closedInterior, TauCeti.iteratedFDerivAlong ℝ ws p.1 x = 0) ∧
    (∀ r ≤ w - 1, 1 ≤ w → ∀ x ∈ (K.face e.2).closedInterior, iteratedFDeriv ℝ r p.1 x = 0) :=
  single_edge_fullJet_vanish_of_euclidean_jets hn hwc hck K e
    (fun v _ ↦ hvert v) (hedge e)

/-- Pulling back `p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k` along
`K.refAffineEquiv finrank_euclideanSpace_fin` maps into `LinearMap.ker (simplexJetLM d hn k c w)`
whenever all Euclidean vertex jets (`< c`) and edge-normal jets (`< w`) vanish on `K`. -/
theorem pullback_mem_ker_simplexJetLM_of_euclidean_jets {d k c w : ℕ} (hn : 2 ≤ d)
    (hwc : w ≤ c) (hck : 2 * c ≤ k + 1) (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k}
    (hvert : ∀ (v : Fin (d + 1)) (α : VertexJetMulti d c),
      polyDirJetLM k (K.points v) (axisDirList (EuclideanSpace.basisFun (Fin d) ℝ) α.1) p = 0)
    (hedge : ∀ (e : SimplexEdge d) (j' : Fin w) (β : SimplexBaryIndex (d - 2) j')
      (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 2 * c + 1 + j'))),
      polyDirJetLM k
        (baryPoint (K.face e.2) (edgeInteriorWeights (Int.toNat ((k : ℤ) - 2 * c + 1 + j')) a.1))
        (axisDirList
          (subsimplexNormalBasis d ((d - 2) + 1) (K.points '' (e.1 : Set (Fin (d + 1))))) β.1)
        p = 0) :
    (⟨fun y ↦ p.1 (K.refAffineEquiv finrank_euclideanSpace_fin y),
      comp_refAffineEquiv_mem_polyFunSubmodule K finrank_euclideanSpace_fin p.2⟩ :
        Module.polyFunSubmodule (Fin d → ℝ) k) ∈
      LinearMap.ker (simplexJetLM d hn k c w) := by
  let A := K.refAffineEquiv finrank_euclideanSpace_fin
  let Ac : (Fin d → ℝ) →ᴬ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ⟨A.toAffineMap, A.continuous_of_finiteDimensional⟩
  have hp_cd : ContDiff ℝ (∞ : ℕ∞ω) p.1 := contDiff_of_mem_polyFunSubmodule p.2 ∞
  have hmap_K : K.map A.symm.toAffineMap A.symm.injective = stdSimplex d := by
    ext v : 1; rw [stdSimplex_points]
    change A.symm (K.points v) = stdSimplexPts d v
    rw [← refAffineEquiv_stdSimplexPts K finrank_euclideanSpace_fin v]
    exact A.symm_apply_apply (stdSimplexPts d v)
  rw [mem_ker_simplexJetLM_iff hn]
  refine ⟨?_, fun e j' r ws hwslen _ ↦ ?_⟩
  · rw [← hmap_K, vanishesAtVertices_comp_affineEquiv K A c hp_cd]
    exact vanishesAtVertices_of_euclidean_vertexJets K hvert
  · let N := Int.toNat ((k : ℤ) - 2 * c + 1 + j')
    let t : ℝ := ((r : ℝ) + 1) / ((N : ℝ) + 1)
    have hA_node : A (edgeNodePoint d e N r) =
        (1 - t) • K.points e.endpoints.1 + t • K.points e.endpoints.2 := by
      have hl1 : edgeNodePoint d e N r =
          AffineMap.lineMap (stdSimplexPts d e.endpoints.1) (stdSimplexPts d e.endpoints.2) t := by
        rw [AffineMap.lineMap_apply_module, edgeNodePoint_def]
      rw [hl1, AffineEquiv.apply_lineMap,
        refAffineEquiv_stdSimplexPts K finrank_euclideanSpace_fin,
        refAffineEquiv_stdSimplexPts K finrank_euclideanSpace_fin, AffineMap.lineMap_apply_module]
    change TauCeti.iteratedFDerivAlong ℝ ws (fun y ↦ p.1 (Ac y)) (edgeNodePoint d e N r) = 0
    rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ Ac.hasFDerivAt) hp_cd ws
      (WithTop.coe_le_coe.mpr le_top)]
    change TauCeti.iteratedFDerivAlong ℝ (ws.map Ac.contLinear) p.1 (A (edgeNodePoint d e N r)) = 0
    rw [hA_node]
    exact (edge_fullJet_vanish_of_euclidean_jets hn hwc hck K hvert hedge e).1
      (ws.map Ac.contLinear) (by rw [List.length_map, hwslen]; exact j'.isLt) t

end EuclideanJetPullback

/-! ### 4. Shared Sub-Simplex Equivariant Matching and 4D Grid Non-Vacuity Witness -/

section SharedFaceAndWitness4D

private lemma exists_shared_face_point {E : Type*} [AddCommGroup E] [Module ℝ E] {d m' : ℕ}
    {K₁ K₂ : Affine.Simplex ℝ E d} {I₁ I₂ : Finset (Fin (d + 1))}
    (h₁ : I₁.card = m' + 1) (h₂ : I₂.card = m' + 1)
    (hpts : K₁.points '' (I₁ : Set (Fin (d + 1))) = K₂.points '' (I₂ : Set (Fin (d + 1))))
    (j : Fin (m' + 1)) :
    ∃ i : Fin (m' + 1), (K₁.face h₁).points i = (K₂.face h₂).points j := by
  have hrng : Set.range (K₁.face h₁).points = Set.range (K₂.face h₂).points := by
    rw [range_face_points K₁ h₁, range_face_points K₂ h₂, hpts]
  have hm : (K₂.face h₂).points j ∈ Set.range (K₁.face h₁).points := hrng ▸ ⟨j, rfl⟩
  exact hm

/-- Unique vertex permutation `Equiv.Perm (Fin (m' + 1))` aligning `(K₁.face h₁).points` with
`(K₂.face h₂).points` when `K₁.points '' I₁ = K₂.points '' I₂`. -/
@[nolint defsWithUnderscore]
noncomputable def sharedFacePerm {E : Type*} [AddCommGroup E] [Module ℝ E] {d m' : ℕ}
    {K₁ K₂ : Affine.Simplex ℝ E d} {I₁ I₂ : Finset (Fin (d + 1))}
    (h₁ : I₁.card = m' + 1) (h₂ : I₂.card = m' + 1)
    (hpts : K₁.points '' (I₁ : Set (Fin (d + 1))) = K₂.points '' (I₂ : Set (Fin (d + 1)))) :
    Equiv.Perm (Fin (m' + 1)) where
  toFun j := (exists_shared_face_point h₁ h₂ hpts j).choose
  invFun i := (exists_shared_face_point h₂ h₁ hpts.symm i).choose
  left_inv j := (K₂.face h₂).independent.injective <|
    ((exists_shared_face_point h₂ h₁ hpts.symm _).choose_spec).trans
      ((exists_shared_face_point h₁ h₂ hpts j).choose_spec)
  right_inv i := (K₁.face h₁).independent.injective <|
    ((exists_shared_face_point h₁ h₂ hpts _).choose_spec).trans
      ((exists_shared_face_point h₂ h₁ hpts.symm i).choose_spec)

@[simp, grind =] theorem face_points_sharedFacePerm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d m' : ℕ} {K₁ K₂ : Affine.Simplex ℝ E d} {I₁ I₂ : Finset (Fin (d + 1))}
    (h₁ : I₁.card = m' + 1) (h₂ : I₂.card = m' + 1)
    (hpts : K₁.points '' (I₁ : Set (Fin (d + 1))) = K₂.points '' (I₂ : Set (Fin (d + 1))))
    (j : Fin (m' + 1)) :
    (K₁.face h₁).points (sharedFacePerm h₁ h₂ hpts j) = (K₂.face h₂).points j := by
  exact (exists_shared_face_point h₁ h₂ hpts j).choose_spec

@[simp, grind =] theorem face_points_sharedFacePerm_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d m' : ℕ} {K₁ K₂ : Affine.Simplex ℝ E d} {I₁ I₂ : Finset (Fin (d + 1))}
    (h₁ : I₁.card = m' + 1) (h₂ : I₂.card = m' + 1)
    (hpts : K₁.points '' (I₁ : Set (Fin (d + 1))) = K₂.points '' (I₂ : Set (Fin (d + 1))))
    (i : Fin (m' + 1)) :
    (K₂.face h₂).points ((sharedFacePerm h₁ h₂ hpts).symm i) = (K₁.face h₁).points i := by
  exact (exists_shared_face_point h₂ h₁ hpts.symm i).choose_spec

/-- Shared sub-simplices with `K₁.points '' I₁ = K₂.points '' I₂` have identical
`closedInterior`. -/
theorem closedInterior_face_eq_of_points_image_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d m' : ℕ} {K₁ K₂ : Affine.Simplex ℝ E d} {I₁ I₂ : Finset (Fin (d + 1))}
    (h₁ : I₁.card = m' + 1) (h₂ : I₂.card = m' + 1)
    (hpts : K₁.points '' (I₁ : Set (Fin (d + 1))) = K₂.points '' (I₂ : Set (Fin (d + 1)))) :
    (K₁.face h₁).closedInterior = (K₂.face h₂).closedInterior := by
  rw [← (K₁.face h₁).convexHull_eq_closedInterior, ← (K₂.face h₂).convexHull_eq_closedInterior,
    range_face_points K₁ h₁, range_face_points K₂ h₂, hpts]

/-- Reindexing any weight vector `u` (`∑ u = 1`) by `(sharedFacePerm h₁ h₂ hpts).symm` identifies
`baryPoint (K₁.face h₁)` and `baryPoint (K₂.face h₂)`. -/
theorem baryPoint_face_comp_sharedFacePerm_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d m' : ℕ} {K₁ K₂ : Affine.Simplex ℝ E d} {I₁ I₂ : Finset (Fin (d + 1))}
    (h₁ : I₁.card = m' + 1) (h₂ : I₂.card = m' + 1)
    (hpts : K₁.points '' (I₁ : Set (Fin (d + 1))) = K₂.points '' (I₂ : Set (Fin (d + 1))))
    {u : Fin (m' + 1) → ℝ} (hu : ∑ j : Fin (m' + 1), u j = 1) :
    baryPoint (K₁.face h₁) (u ∘ (sharedFacePerm h₁ h₂ hpts).symm) =
      baryPoint (K₂.face h₂) u := by
  let σ := sharedFacePerm h₁ h₂ hpts
  have hu_symm : ∑ i : Fin (m' + 1), (u ∘ σ.symm) i = 1 := (Equiv.sum_comp σ.symm u).trans hu
  rw [baryPoint_eq_sum_smul (K₁.face h₁) _ hu_symm, baryPoint_eq_sum_smul (K₂.face h₂) u hu,
    ← Equiv.sum_comp σ (fun i ↦ (u ∘ σ.symm) i • (K₁.face h₁).points i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, σ, Equiv.symm_apply_apply, face_points_sharedFacePerm]

/-- Equivariant barycentric weight families `w_fn` map `a ∘ (sharedFacePerm h₁ h₂ hpts).symm` on
`K₁.face h₁` to the exact same geometric point as `a` on `K₂.face h₂`. -/
theorem baryPoint_face_sharedFacePerm {E : Type*} [AddCommGroup E] [Module ℝ E] {d m' : ℕ}
    {K₁ K₂ : Affine.Simplex ℝ E d} {I₁ I₂ : Finset (Fin (d + 1))}
    (h₁ : I₁.card = m' + 1) (h₂ : I₂.card = m' + 1)
    (hpts : K₁.points '' (I₁ : Set (Fin (d + 1))) = K₂.points '' (I₂ : Set (Fin (d + 1))))
    (w_fn : (Fin (m' + 1) → ℕ) → Fin (m' + 1) → ℝ)
    (hw_perm : ∀ (τ : Equiv.Perm (Fin (m' + 1))) (b : Fin (m' + 1) → ℕ) (j : Fin (m' + 1)),
      w_fn (b ∘ τ) j = w_fn b (τ j))
    {a : Fin (m' + 1) → ℕ} (ha : ∑ j : Fin (m' + 1), w_fn a j = 1) :
    baryPoint (K₁.face h₁) (w_fn (a ∘ (sharedFacePerm h₁ h₂ hpts).symm)) =
      baryPoint (K₂.face h₂) (w_fn a) := by
  rw [show w_fn (a ∘ (sharedFacePerm h₁ h₂ hpts).symm) =
      w_fn a ∘ (sharedFacePerm h₁ h₂ hpts).symm from
    funext fun i ↦ hw_perm (sharedFacePerm h₁ h₂ hpts).symm a i]
  exact baryPoint_face_comp_sharedFacePerm_symm h₁ h₂ hpts ha

/-- Vertices of the 4D simplex witness with apex `(0, 0, 0, s)`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessSimplex4DPts (s : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 4)
  | 0 => 0 | 1 => EuclideanSpace.single 0 (1 : ℝ) | 2 => EuclideanSpace.single 1 (1 : ℝ)
  | 3 => EuclideanSpace.single 2 (1 : ℝ) | 4 => EuclideanSpace.single 3 s

/-- Affine independence of `witnessSimplex4DPts s` for `s ≠ 0`. -/
theorem witnessSimplex4DIndep {s : ℝ} (hs : s ≠ 0) :
    AffineIndependent ℝ (witnessSimplex4DPts s) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (witnessSimplex4DPts s) 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 5))]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have hj := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u j) hg; rw [Fin.sum_univ_four] at hj
  simp only [Function.comp_apply, finSuccAboveEquiv_apply, vsub_eq_sub, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, witnessSimplex4DPts, sub_zero,
    EuclideanSpace.single, WithLp.ofLp_zero, Pi.zero_apply] at hj
  fin_cases j <;> [simpa using hj; simpa using hj; simpa using hj;
    exact (mul_eq_zero.mp (by simpa using hj : g 3 * s = 0)).resolve_right hs]

/-- Reflection-symmetric 4D two-simplex family `witnessSimplex4D` sharing `{x | x 3 = 0}`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessSimplex4D (b : Bool) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4 :=
  if b then ⟨witnessSimplex4DPts 1, witnessSimplex4DIndep one_ne_zero⟩
  else ⟨witnessSimplex4DPts (-1), witnessSimplex4DIndep (neg_ne_zero.mpr one_ne_zero)⟩

@[simp] theorem witnessSimplex4D_points_zero (b : Bool) : (witnessSimplex4D b).points 0 = 0 := by
  cases b <;> rfl
@[simp] theorem witnessSimplex4D_points_one (b : Bool) :
    (witnessSimplex4D b).points 1 = EuclideanSpace.single 0 (1 : ℝ) := by cases b <;> rfl
@[simp] theorem witnessSimplex4D_points_two (b : Bool) :
    (witnessSimplex4D b).points 2 = EuclideanSpace.single 1 (1 : ℝ) := by cases b <;> rfl
@[simp] theorem witnessSimplex4D_points_three (b : Bool) :
    (witnessSimplex4D b).points 3 = EuclideanSpace.single 2 (1 : ℝ) := by cases b <;> rfl
@[simp] theorem witnessSimplex4D_points_four (b : Bool) :
    (witnessSimplex4D b).points 4 = EuclideanSpace.single 3 (if b then (1 : ℝ) else -1) := by
  cases b <;> rfl

private lemma witnessSimplex4D_points_ne_four {b₁ b₂ : Bool} {j : Fin 5} (hj : j ≠ 4) :
    (witnessSimplex4D b₁).points j = (witnessSimplex4D b₂).points j := by
  fin_cases j <;> [skip; skip; skip; skip; exact absurd rfl hj] <;> cases b₁ <;> cases b₂ <;> rfl

/-- Coordinate characterization of `(witnessSimplex4D b).closedInterior`. -/
theorem mem_witnessSimplex4D_closedInterior_iff {b : Bool} {y : EuclideanSpace ℝ (Fin 4)} :
    y ∈ (witnessSimplex4D b).closedInterior ↔
      0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ (if b then 0 ≤ y 3 else y 3 ≤ 0) ∧
        y 0 + y 1 + y 2 + (if b then y 3 else -y 3) ≤ 1 := by
  constructor
  · rintro ⟨w, hw1, hw01, hy⟩
    have hlin : Finset.univ.affineCombination ℝ (witnessSimplex4D b).points w =
        ∑ i : Fin 5, w i • (witnessSimplex4D b).points i :=
      Finset.univ.affineCombination_eq_linear_combination (w := w) _ hw1
    have hy0 : y 0 = w 1 := by
      rw [← hy, hlin, Fin.sum_univ_five]
      cases b <;> simp [witnessSimplex4D, witnessSimplex4DPts, EuclideanSpace.single]
    have hy1 : y 1 = w 2 := by
      rw [← hy, hlin, Fin.sum_univ_five]
      cases b <;> simp [witnessSimplex4D, witnessSimplex4DPts, EuclideanSpace.single]
    have hy2 : y 2 = w 3 := by
      rw [← hy, hlin, Fin.sum_univ_five]
      cases b <;> simp [witnessSimplex4D, witnessSimplex4DPts, EuclideanSpace.single]
    have hy3 : y 3 = if b then w 4 else -w 4 := by
      rw [← hy, hlin, Fin.sum_univ_five]
      cases b <;> simp [witnessSimplex4D, witnessSimplex4DPts, EuclideanSpace.single]
    have h0 := (hw01 0).1; have h1 := (hw01 1).1; have h2 := (hw01 2).1
    have h3 := (hw01 3).1; have h4 := (hw01 4).1; rw [Fin.sum_univ_five] at hw1
    cases b <;> simp only [hy0, hy1, hy2, hy3, ↓reduceIte, Bool.false_eq_true] <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, hs⟩
    let z : ℝ := if b then y 3 else -y 3
    let w : Fin 5 → ℝ := ![1 - y 0 - y 1 - y 2 - z, y 0, y 1, y 2, z]
    have hz : 0 ≤ z := by cases b <;> simp [z] at h3 ⊢ <;> linarith
    have hzs : y 0 + y 1 + y 2 + z ≤ 1 := by cases b <;> simp [z] at hs ⊢ <;> linarith
    have hw1 : ∑ i : Fin 5, w i = 1 := by simp [w, Fin.sum_univ_five]; ring
    refine ⟨w, hw1, fun i ↦ by fin_cases i <;> simp [w] <;> constructor <;> linarith, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination (w := w) _ hw1]; ext i
    fin_cases i <;> cases b <;>
      simp [witnessSimplex4D, witnessSimplex4DPts, w, z, Fin.sum_univ_five, EuclideanSpace.single]

/-- Apex barycentric coordinate `baryCoord (witnessSimplex4D b) _ 4 y` equals `± y 3`. -/
theorem baryCoord_four_witnessSimplex4D (b : Bool) (y : EuclideanSpace ℝ (Fin 4)) :
    baryCoord (witnessSimplex4D b) finrank_euclideanSpace_fin 4 y =
      if b then y 3 else -y 3 := by
  let z : ℝ := if b then y 3 else -y 3
  let w : Fin 5 → ℝ := ![1 - y 0 - y 1 - y 2 - z, y 0, y 1, y 2, z]
  have hw1 : ∑ i : Fin 5, w i = 1 := by simp [w, Fin.sum_univ_five]; ring
  have hy_eq : baryPoint (witnessSimplex4D b) w = y := by
    rw [baryPoint_eq_sum_smul _ w hw1]; ext i
    fin_cases i <;> cases b <;>
      simp [witnessSimplex4D, witnessSimplex4DPts, w, z, Fin.sum_univ_five, EuclideanSpace.single]
  conv_lhs => rw [← hy_eq, baryCoord_baryPoint _ _ hw1 4]
  rfl

/-- The open ball of radius `1 / 16` around `(1 / 8, 1 / 8, 1 / 8, 0)` lies inside the open grid
domain of `witnessSimplex4D`. -/
theorem witnessSimplex4D_ball_subset_interior :
    Metric.ball (WithLp.toLp 2 ![(1 : ℝ) / 8, 1 / 8, 1 / 8, 0]) (1 / 16) ⊆
      interior
        ((witnessSimplex4D true).closedInterior ∪ (witnessSimplex4D false).closedInterior) := by
  let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 8, 1 / 8, 1 / 8, 0]
  refine interior_maximal (fun y hy ↦ ?_) Metric.isOpen_ball
  have hd : ∀ i : Fin 4, |y i - x₀ i| < 1 / 16 := fun i ↦
    (PiLp.norm_apply_le (y - x₀) i).trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hy)
  obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 0)
  obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 1)
  obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 2)
  obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 3)
  by_cases hy3 : 0 ≤ y 3
  · exact Or.inl <| mem_witnessSimplex4D_closedInterior_iff.mpr
      ⟨by linarith, by linarith, by linarith, by simp [hy3], by simp; linarith⟩
  · exact Or.inr <| mem_witnessSimplex4D_closedInterior_iff.mpr
      ⟨by linarith, by linarith, by linarith, by simp; linarith, by simp; linarith⟩

/-- `witnessSimplex4D` forms a conforming 4D simplicial grid on the interior of its union. -/
theorem witnessSimplex4D_isSimplicialGrid :
    IsSimplicialGrid
      (interior ((witnessSimplex4D true).closedInterior ∪ (witnessSimplex4D false).closedInterior))
      witnessSimplex4D := by
  let I : Finset (Fin 5) := {0, 1, 2, 3}; have hI : I.card = 3 + 1 := by decide
  have hface_pts :
      ((witnessSimplex4D true).face hI).points = ((witnessSimplex4D false).face hI).points := by
    ext i : 1; simp only [Affine.Simplex.face_points]
    exact witnessSimplex4D_points_ne_four fun h ↦ by
      have hm := Finset.orderEmbOfFin_mem I hI i; rw [h] at hm; simp [I] at hm
  have hinter : (witnessSimplex4D true).closedInterior ∩ (witnessSimplex4D false).closedInterior =
      ((witnessSimplex4D true).face hI).closedInterior := by
    refine Set.Subset.antisymm (fun y ⟨hyT, hyF⟩ ↦ ?_) (fun y hy ↦ ?_)
    · have hy3 : y 3 = 0 := le_antisymm
        (by simpa using (mem_witnessSimplex4D_closedInterior_iff.mp hyF).2.2.2.1)
        (by simpa using (mem_witnessSimplex4D_closedInterior_iff.mp hyT).2.2.2.1)
      rcases hyT with ⟨w, hw1, hw01, rfl⟩
      have hw4 : w 4 = 0 := by
        rw [Finset.univ.affineCombination_eq_linear_combination (w := w) _ hw1] at hy3
        simpa [witnessSimplex4D, witnessSimplex4DPts, Fin.sum_univ_five,
          EuclideanSpace.single] using hy3
      rw [(witnessSimplex4D true).affineCombination_mem_closedInterior_face_iff_mem_Icc hI hw1]
      exact ⟨fun i _ ↦ hw01 i, fun i hi ↦ by fin_cases i <;> simp_all [I]⟩
    · refine ⟨(witnessSimplex4D true).closedInterior_face_subset_closedInterior _ hy, ?_⟩
      rcases hy with ⟨w, hw1, hw01, rfl⟩; rw [hface_pts]
      exact (witnessSimplex4D false).closedInterior_face_subset_closedInterior _ ⟨w, hw1, hw01, rfl⟩
  refine IsSimplicialGrid.of_finite _ witnessSimplex4D isOpen_interior
    (interior_subset.trans fun _ h ↦
      h.elim (fun hT ↦ ⟨_, ⟨true, rfl⟩, hT⟩) (fun hF ↦ ⟨_, ⟨false, rfl⟩, hF⟩))
    fun b₁ b₂ hne ↦ Or.inr ⟨3, by decide, I, I, hI, hI, ?_, ?_⟩
  · ext z; exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h ▸ (witnessSimplex4D_points_ne_four
        (by intro e; subst e; simp [I] at hj)).symm⟩,
      fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h ▸ witnessSimplex4D_points_ne_four
        (by intro e; subst e; simp [I] at hj)⟩⟩
  · have hf_eq : (witnessSimplex4D true).face hI = (witnessSimplex4D false).face hI :=
      Affine.Simplex.ext (fun i ↦ congrFun hface_pts i)
    cases b₁ <;> cases b₂ <;> [exact absurd rfl hne; rw [Set.inter_comm, hinter, hf_eq];
      exact hinter; exact absurd rfl hne]

/-- Nonemptiness of the open 4D two-simplex grid domain. -/
theorem witnessSimplex4D_nonempty :
    (interior ((witnessSimplex4D true).closedInterior ∪
      (witnessSimplex4D false).closedInterior)).Nonempty :=
  ⟨WithLp.toLp 2 ![(1 : ℝ) / 8, 1 / 8, 1 / 8, 0],
    witnessSimplex4D_ball_subset_interior (Metric.mem_ball_self (by norm_num))⟩

/-- **4D two-simplex simplicial grid non-vacuity witness** on `EuclideanSpace ℝ (Fin 4)`. -/
theorem exists_nonempty_isSimplicialGrid_euclidean_four :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 4)))
      (T : Bool → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4),
      Ω.Nonempty ∧ IsSimplicialGrid Ω T :=
  ⟨_, witnessSimplex4D, witnessSimplex4D_nonempty, witnessSimplex4D_isSimplicialGrid⟩

end SharedFaceAndWitness4D

end Papers.arxiv_2202_05837
