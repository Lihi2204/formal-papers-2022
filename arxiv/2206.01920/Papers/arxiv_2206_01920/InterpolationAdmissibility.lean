module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Prasad, S. Verma, "Fractal
   Interpolation Function On Products of the Sierpi\'nski Gaskets", arXiv:2206.01920,
   https://arxiv.org/abs/2206.01920, DOI: https://doi.org/10.1016/j.chaos.2022.112988. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01920.GasketBarycentric

import Mathlib.Topology.TietzeExtension

/-!
# Admissible Parameters and Skew-Product IFS Operators for Product Gasket FIFs

This module formalizes the boundary geometry, skew-product iterated function system operators,
vertical scaling suprema, join-up compatibility conditions, and $\alpha$-fractal parameter
admissibility on the product $SG(p) \times SG(q) \subseteq \mathbb{R}^2 \times \mathbb{R}^2$ of two
Sierpiński gaskets:

1. **Product gasket boundary, graph carrier, and skew-product IFS operators**: outer vertex-slice
   boundary `Papers.arxiv_2206_01920.prodBoundary`, vertex-cell characterization
   `Papers.arxiv_2206_01920.mem_gasketCell_vertex_iff`, graph carrier
   `Papers.arxiv_2206_01920.prodGraph`, vertical affine coupling
   `Papers.arxiv_2206_01920.fifVerticalMap`, spatial branch maps
   `Papers.arxiv_2206_01920.fifSpatialMap`,
   and the set-level Hutchinson union operator `Papers.arxiv_2206_01920.fifHutchinsonOp`.
2. **Vertical scaling suprema, join-up compatibility, and $\alpha$-fractal admissibility**: branch
   and maximum scaling suprema `Papers.arxiv_2206_01920.fifBranchScale` and
   `Papers.arxiv_2206_01920.fifMaxScale` (`Papers.arxiv_2206_01920.fifMaxScale_lt_one_iff`),
   common-$(N-1)$-prefix join-up `Papers.arxiv_2206_01920.IsPrefixJoined`, full cell-overlap
   join-up `Papers.arxiv_2206_01920.IsOverlapJoined` (with level-$1$ equivalence
   `Papers.arxiv_2206_01920.isOverlapJoined_iff_isPrefixJoined_one`), admissible parameter tuples
   `Papers.arxiv_2206_01920.IsAdmissibleFIFParams`, the canonical $\alpha$-fractal perturbation
   `Papers.arxiv_2206_01920.alphaFractalH`
   (`Papers.arxiv_2206_01920.isAdmissibleFIFParams_alphaFractalH`), and Tietze interpolation
   existence `Papers.arxiv_2206_01920.exists_continuousOn_interp_of_z_boundary_zero`.

## Main declarations

- `Papers.arxiv_2206_01920.prodBoundary`, `Papers.arxiv_2206_01920.mem_gasketCell_vertex_iff`,
  `Papers.arxiv_2206_01920.prodGraph`, `Papers.arxiv_2206_01920.fifVerticalMap`,
  `Papers.arxiv_2206_01920.fifSpatialMap`, `Papers.arxiv_2206_01920.fifHutchinsonOp`
- `Papers.arxiv_2206_01920.fifBranchScale`, `Papers.arxiv_2206_01920.fifMaxScale`,
  `Papers.arxiv_2206_01920.fifMaxScale_lt_one_iff`, `Papers.arxiv_2206_01920.IsPrefixJoined`,
  `Papers.arxiv_2206_01920.IsOverlapJoined`,
  `Papers.arxiv_2206_01920.isOverlapJoined_iff_isPrefixJoined_one`,
  `Papers.arxiv_2206_01920.IsAdmissibleFIFParams`, `Papers.arxiv_2206_01920.alphaFractalH`,
  `Papers.arxiv_2206_01920.isAdmissibleFIFParams_alphaFractalH`,
  `Papers.arxiv_2206_01920.exists_continuousOn_interp_of_z_boundary_zero`

## Source correspondence

Formalizes the skew-product IFS and parameter admissibility setup in Section `sec:constr`
(lines 136–146) of `arXiv:2206.01920v1` (`main.tex`):
`prodBoundary`, `prodGraph`, `fifVerticalMap`, `fifSpatialMap`, `fifHutchinsonOp`,
`fifBranchScale`, `fifMaxScale`, `IsPrefixJoined`, `IsOverlapJoined`, `IsAdmissibleFIFParams`,
`alphaFractalH`, `isAdmissibleFIFParams_alphaFractalH`, and
`exists_continuousOn_interp_of_z_boundary_zero`.

## Formalization Notes

In Section `sec:constr` of `arXiv:2206.01920v1` (`main.tex` lines 136–146 and line 165), two
implicit conditions accompany the join-up specification on
$h_{\boldsymbol{\omega}\boldsymbol{\eta}}$:
1. Lines 139–146 state interface compatibility on $h_{\boldsymbol{\omega}\boldsymbol{\eta}}$ without
   explicitly recording corner vertex interpolation
   $h_{\boldsymbol{\omega}\boldsymbol{\eta}}(p_i, q_j) =
   z_{(L_{\boldsymbol{\omega}}(p_i), K_{\boldsymbol{\eta}}(q_j))}$ or outer-boundary vanishing
   $h_{i^N\boldsymbol{\eta}}(p_i, s) = 0$ and $h_{\boldsymbol{\omega}j^N}(t, q_j) = 0$.
2. Lines 141–143 and line 165 restrict cell overlaps $L_{\boldsymbol{\omega}}(SG') \cap
   L_{\boldsymbol{\tau}}(SG')$ to words sharing their first $N - 1$ symbols (`IsPrefixJoined`).
   While exhaustive when $N = 1$ (`isOverlapJoined_iff_isPrefixJoined_one`), for $N \ge 2$ cells
   with distinct $(N - 1)$-prefixes also intersect at corner vertices (`IsOverlapJoined`). Both
   conditions are combined in `IsAdmissibleFIFParams`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01920

section BoundaryAndSpatialIFS

open Set

/-- Outer vertex-slice boundary of $SG(p) \times SG(q)$: points $(t, s) \in SG(p) \times SG(q)$
where $t = p_i$ for some $i \in \mathrm{Fin}\,3$ or $s = q_j$ for some $j \in \mathrm{Fin}\,3$. -/
def prodBoundary (p q : Fin 3 → Plane) : Set PlaneProd :=
  {u ∈ sierpinskiProd p q | (∃ i : Fin 3, u.fst = p i) ∨ (∃ j : Fin 3, u.snd = q j)}

lemma prodBoundary_def (p q : Fin 3 → Plane) :
    prodBoundary p q =
      {u ∈ sierpinskiProd p q | (∃ i : Fin 3, u.fst = p i) ∨ (∃ j : Fin 3, u.snd = q j)} :=
  rfl

@[simp, grind =]
lemma mem_prodBoundary_iff {p q : Fin 3 → Plane} {u : PlaneProd} :
    u ∈ prodBoundary p q ↔
      u ∈ sierpinskiProd p q ∧ ((∃ i : Fin 3, u.fst = p i) ∨ (∃ j : Fin 3, u.snd = q j)) :=
  Iff.rfl

/-- Every point of `Papers.arxiv_2206_01920.prodBoundary p q` belongs to `sierpinskiProd p q`. -/
theorem prodBoundary_subset_sierpinskiProd (p q : Fin 3 → Plane) :
    prodBoundary p q ⊆ sierpinskiProd p q :=
  fun _ hu ↦ hu.1

/-- The boundary `Papers.arxiv_2206_01920.prodBoundary p q` is closed in `PlaneProd`. -/
theorem isClosed_prodBoundary (p q : Fin 3 → Plane) : IsClosed (prodBoundary p q) := by
  have hEq : prodBoundary p q = sierpinskiProd p q ∩
      ((⋃ i : Fin 3, {u : PlaneProd | u.fst = p i}) ∪
        (⋃ j : Fin 3, {u : PlaneProd | u.snd = q j})) := by
    ext u
    simp [prodBoundary_def]
  rw [hEq]
  refine (isClosed_sierpinskiProd p q).inter ((isClosed_iUnion_of_finite fun i ↦ ?_).union
    (isClosed_iUnion_of_finite fun j ↦ ?_))
  · exact isClosed_eq (WithLp.continuous_fst 2 Plane Plane) continuous_const
  · exact isClosed_eq (WithLp.continuous_snd 2 Plane Plane) continuous_const

/-- Any pair $(p_i, s)$ with $s \in SG(q)$ lies on `Papers.arxiv_2206_01920.prodBoundary p q`. -/
theorem mkPlaneProd_vertex_left_mem_prodBoundary (p q : Fin 3 → Plane) (i : Fin 3) {s : Plane}
    (hs : s ∈ sierpinskiGasket q) : mkPlaneProd (p i) s ∈ prodBoundary p q :=
  ⟨⟨vertex_mem_sierpinskiGasket p i, hs⟩, Or.inl ⟨i, rfl⟩⟩

/-- Any pair $(t, q_j)$ with $t \in SG(p)$ lies on `Papers.arxiv_2206_01920.prodBoundary p q`. -/
theorem mkPlaneProd_vertex_right_mem_prodBoundary (p q : Fin 3 → Plane) {t : Plane}
    (ht : t ∈ sierpinskiGasket p) (j : Fin 3) : mkPlaneProd t (q j) ∈ prodBoundary p q :=
  ⟨⟨ht, vertex_mem_sierpinskiGasket q j⟩, Or.inr ⟨j, rfl⟩⟩

/-- For an equilateral triangle $p$, a triangle vertex $p_i$ belongs to the level-$N$ symbolic cell
$L_{\boldsymbol{\omega}}(SG(p))$ if and only if $\boldsymbol{\omega}$ is the constant word $i^N$. -/
theorem mem_gasketCell_vertex_iff {p : Fin 3 → Plane} {ℓ : ℝ} (hp : IsEquilateralTriangle p ℓ)
    {N : ℕ} (ω : WordN N) (i : Fin 3) :
    p i ∈ gasketCell p ω.1 ↔ ω = ⟨List.replicate N i, List.length_replicate⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_gasketCell_iff.mp h with ⟨t, ht, hmap⟩
    have hbary := baryCoord_wordGasketMap hp ω.1 t i
    rw [hmap, baryCoord_vertex hp i i, ite_eq_left rfl] at hbary
    have hmul : (2 : ℝ) ^ ω.1.length * (1 / 2 : ℝ) ^ ω.1.length = 1 := by
      rw [← mul_pow]; norm_num
    have hsum_eq : (wordBaryBase ω.1 i : ℝ) + baryCoord p ℓ t i = (2 : ℝ) ^ ω.1.length := by
      calc (wordBaryBase ω.1 i : ℝ) + baryCoord p ℓ t i
          = ((2 : ℝ) ^ ω.1.length * (1 / 2 : ℝ) ^ ω.1.length) *
              ((wordBaryBase ω.1 i : ℝ) + baryCoord p ℓ t i) := by rw [hmul, one_mul]
        _ = (2 : ℝ) ^ ω.1.length *
              ((1 / 2 : ℝ) ^ ω.1.length * ((wordBaryBase ω.1 i : ℝ) + baryCoord p ℓ t i)) := by
            ring
        _ = (2 : ℝ) ^ ω.1.length := by rw [← hbary, mul_one]
    have hbase_nat : wordBaryBase ω.1 i ≤ 2 ^ ω.1.length - 1 := by
      rw [← sum_wordBaryBase ω.1]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hpow_pos : (1 : ℕ) ≤ 2 ^ ω.1.length := Nat.one_le_two_pow
    have hbase_real : (wordBaryBase ω.1 i : ℝ) ≤ (2 : ℝ) ^ ω.1.length - 1 := by
      have hcast : ((wordBaryBase ω.1 i : ℕ) : ℝ) ≤ ((2 ^ ω.1.length - 1 : ℕ) : ℝ) := by
        exact_mod_cast hbase_nat
      rwa [Nat.cast_sub hpow_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    have htb : baryCoord p ℓ t i ≤ 1 := (sierpinskiGasket_subset_barySimplex hp t ht).2 i |>.2
    have ht_eq1 : baryCoord p ℓ t i = 1 := by linarith
    have ht_vert : t = p i := (mem_sierpinskiGasket_eq_vertex_iff hp ht i).mpr ht_eq1
    rw [ht_vert] at hmap
    have hrep := ((wordGasketMap_vertex_eq_vertex_iff hp ω.1 i i).mp hmap).2
    exact Subtype.ext (hrep.trans (by rw [ω.2]))
  · rw [h]
    exact ⟨p i, vertex_mem_sierpinskiGasket p i, wordGasketMap_replicate_self p N i⟩

/-- Graph $\mathrm{Gr}(f) = \{(u, f(u)) : u \in SG(p) \times SG(q)\} \subseteq
\mathrm{AmbientSpace}$ of a function $f : \mathrm{PlaneProd} \to \mathbb{R}$ over the product
Sierpiński gasket. -/
noncomputable def prodGraph (p q : Fin 3 → Plane) (f : PlaneProd → ℝ) : Set AmbientSpace :=
  (fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q

lemma prodGraph_def (p q : Fin 3 → Plane) (f : PlaneProd → ℝ) :
    prodGraph p q f = (fun u ↦ mkAmbient u (f u)) '' sierpinskiProd p q :=
  rfl

@[simp, grind =]
lemma mem_prodGraph_iff {p q : Fin 3 → Plane} {f : PlaneProd → ℝ} {w : AmbientSpace} :
    w ∈ prodGraph p q f ↔ w.fst ∈ sierpinskiProd p q ∧ w.snd = f w.fst := by
  rw [prodGraph_def]
  refine ⟨?_, fun ⟨hfst, hsnd⟩ ↦ ⟨w.fst, hfst, by
    change mkAmbient w.fst (f w.fst) = w
    rw [← hsnd, mkAmbient_eta]⟩⟩
  rintro ⟨u, hu, rfl⟩
  exact ⟨hu, rfl⟩

/-- Vertical affine coupling $F(u, x) = \alpha(u) x + h(u)$ of a fractal interpolation branch. -/
def fifVerticalMap (α h : PlaneProd → ℝ) (u : PlaneProd) (x : ℝ) : ℝ :=
  α u * x + h u

lemma fifVerticalMap_def (α h : PlaneProd → ℝ) :
    fifVerticalMap α h = fun u x ↦ α u * x + h u :=
  rfl

@[simp, grind =]
lemma fifVerticalMap_apply (α h : PlaneProd → ℝ) (u : PlaneProd) (x : ℝ) :
    fifVerticalMap α h u x = α u * x + h u :=
  rfl

/-- Global continuity of `Papers.arxiv_2206_01920.fifVerticalMap` when $\alpha$ and $h$ are
continuous. -/
@[continuity]
theorem continuous_fifVerticalMap {α h : PlaneProd → ℝ} (hα : Continuous α) (hh : Continuous h) :
    Continuous (fun w : AmbientSpace ↦ fifVerticalMap α h w.fst w.snd) :=
  ((hα.comp (WithLp.continuous_fst 2 PlaneProd ℝ)).mul
    (WithLp.continuous_snd 2 PlaneProd ℝ)).add
    (hh.comp (WithLp.continuous_fst 2 PlaneProd ℝ))

/-- Relative continuity of `Papers.arxiv_2206_01920.fifVerticalMap` over $\{w \mid w.1 \in s\}$
when $\alpha$ and $h$ are continuous on $s \subseteq \mathrm{PlaneProd}$. -/
theorem continuousOn_fifVerticalMap {α h : PlaneProd → ℝ} {s : Set PlaneProd}
    (hα : ContinuousOn α s) (hh : ContinuousOn h s) :
    ContinuousOn (fun w : AmbientSpace ↦ fifVerticalMap α h w.fst w.snd)
      {w : AmbientSpace | w.fst ∈ s} := by
  have hmaps : MapsTo (fun w : AmbientSpace ↦ w.fst) {w : AmbientSpace | w.fst ∈ s} s :=
    fun _ hw ↦ hw
  exact ((hα.comp (WithLp.continuous_fst 2 PlaneProd ℝ).continuousOn hmaps).mul
    (WithLp.continuous_snd 2 PlaneProd ℝ).continuousOn).add
    (hh.comp (WithLp.continuous_fst 2 PlaneProd ℝ).continuousOn hmaps)

/-- Skew-product IFS branch $W_{\boldsymbol{\omega}\boldsymbol{\eta}}(t, s, x) =
(L_{\boldsymbol{\omega}}(t), K_{\boldsymbol{\eta}}(s), \alpha(t, s) x + h(t, s))$ on
`AmbientSpace`. -/
noncomputable def fifSpatialMap (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3))
    (α h : PlaneProd → ℝ) (w : AmbientSpace) : AmbientSpace :=
  mkAmbient (prodWordMap p q ω η w.fst) (fifVerticalMap α h w.fst w.snd)

lemma fifSpatialMap_def (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3))
    (α h : PlaneProd → ℝ) :
    fifSpatialMap p q ω η α h =
      fun w ↦ mkAmbient (prodWordMap p q ω η w.fst) (fifVerticalMap α h w.fst w.snd) :=
  rfl

lemma fifSpatialMap_apply (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3))
    (α h : PlaneProd → ℝ) (w : AmbientSpace) :
    fifSpatialMap p q ω η α h w =
      mkAmbient (prodWordMap p q ω η w.fst) (fifVerticalMap α h w.fst w.snd) :=
  rfl

@[simp, grind =]
lemma fifSpatialMap_fst (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3))
    (α h : PlaneProd → ℝ) (w : AmbientSpace) :
    (fifSpatialMap p q ω η α h w).fst = prodWordMap p q ω η w.fst :=
  rfl

@[simp, grind =]
lemma fifSpatialMap_snd (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3))
    (α h : PlaneProd → ℝ) (w : AmbientSpace) :
    (fifSpatialMap p q ω η α h w).snd = fifVerticalMap α h w.fst w.snd :=
  rfl

/-- Relative continuity of `Papers.arxiv_2206_01920.fifSpatialMap` over the cylinder
$\{w \in \mathrm{AmbientSpace} \mid w.1 \in SG(p) \times SG(q)\}$. -/
theorem continuousOn_fifSpatialMap (p q : Fin 3 → Plane) (ω η : Dynamics.Word (Fin 3))
    {α h : PlaneProd → ℝ} (hα : ContinuousOn α (sierpinskiProd p q))
    (hh : ContinuousOn h (sierpinskiProd p q)) :
    ContinuousOn (fifSpatialMap p q ω η α h)
      {w : AmbientSpace | w.fst ∈ sierpinskiProd p q} := by
  have hfun : fifSpatialMap p q ω η α h =
      (WithLp.toLp 2 : PlaneProd × ℝ → AmbientSpace) ∘
        fun w : AmbientSpace ↦ (prodWordMap p q ω η w.fst, fifVerticalMap α h w.fst w.snd) := by
    ext w
    rw [Function.comp_apply, fifSpatialMap_apply, mkAmbient_def]
  rw [hfun]
  exact (WithLp.prod_continuous_toLp 2 PlaneProd ℝ).comp_continuousOn
    (((continuous_prodWordMap p q ω η).comp (WithLp.continuous_fst 2 PlaneProd ℝ)).continuousOn
      |>.prodMk (continuousOn_fifVerticalMap hα hh))

/-- Set-level Hutchinson union operator $\mathcal{W}(K) = \bigcup_{\boldsymbol{\omega},
\boldsymbol{\eta} \in \{0, 1, 2\}^N} W_{\boldsymbol{\omega}\boldsymbol{\eta}}(K)$ on subsets of
`AmbientSpace`. -/
noncomputable def fifHutchinsonOp (p q : Fin 3 → Plane) (N : ℕ)
    (α h : WordN N → WordN N → PlaneProd → ℝ) (K : Set AmbientSpace) : Set AmbientSpace :=
  ⋃ (ω : WordN N) (η : WordN N), fifSpatialMap p q ω.1 η.1 (α ω η) (h ω η) '' K

lemma fifHutchinsonOp_def (p q : Fin 3 → Plane) (N : ℕ)
    (α h : WordN N → WordN N → PlaneProd → ℝ) (K : Set AmbientSpace) :
    fifHutchinsonOp p q N α h K =
      ⋃ (ω : WordN N) (η : WordN N), fifSpatialMap p q ω.1 η.1 (α ω η) (h ω η) '' K :=
  rfl

@[simp, grind =]
lemma mem_fifHutchinsonOp_iff {p q : Fin 3 → Plane} {N : ℕ}
    {α h : WordN N → WordN N → PlaneProd → ℝ} {K : Set AmbientSpace} {w : AmbientSpace} :
    w ∈ fifHutchinsonOp p q N α h K ↔
      ∃ (ω η : WordN N), ∃ v ∈ K, fifSpatialMap p q ω.1 η.1 (α ω η) (h ω η) v = w := by
  simp [fifHutchinsonOp_def]

/-- Forward invariance of the cylinder $\{w \in \mathrm{AmbientSpace} \mid w.1 \in SG(p) \times
SG(q)\}$ under `Papers.arxiv_2206_01920.fifHutchinsonOp`. -/
theorem fifHutchinsonOp_subset_cylinder {p q : Fin 3 → Plane} {N : ℕ}
    {α h : WordN N → WordN N → PlaneProd → ℝ} {K : Set AmbientSpace}
    (hK : K ⊆ {w : AmbientSpace | w.fst ∈ sierpinskiProd p q}) :
    fifHutchinsonOp p q N α h K ⊆ {w : AmbientSpace | w.fst ∈ sierpinskiProd p q} := by
  intro w hw
  rcases mem_fifHutchinsonOp_iff.mp hw with ⟨ω, η, v, hv, rfl⟩
  have hv_mem : v.fst ∈ sierpinskiProd p q := hK hv
  exact prodCell_subset_sierpinskiProd p q ω.1 η.1
    (by rw [prodCell_eq_image_prodWordMap]; exact ⟨v.fst, hv_mem, rfl⟩)

/-- `Papers.arxiv_2206_01920.fifHutchinsonOp` preserves nonemptiness of subsets of
`AmbientSpace`. -/
theorem fifHutchinsonOp_nonempty {p q : Fin 3 → Plane} {N : ℕ}
    {α h : WordN N → WordN N → PlaneProd → ℝ} {K : Set AmbientSpace} (hK : K.Nonempty) :
    (fifHutchinsonOp p q N α h K).Nonempty := by
  obtain ⟨v, hv⟩ := hK
  let ω₀ : WordN N := Classical.arbitrary (WordN N)
  exact ⟨fifSpatialMap p q ω₀.1 ω₀.1 (α ω₀ ω₀) (h ω₀ ω₀) v,
    mem_fifHutchinsonOp_iff.mpr ⟨ω₀, ω₀, v, hv, rfl⟩⟩

/-- `Papers.arxiv_2206_01920.fifHutchinsonOp` preserves compactness for subsets of the cylinder
$\{w \in \mathrm{AmbientSpace} \mid w.1 \in SG(p) \times SG(q)\}$ when all parameter functions
$\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}$ and $h_{\boldsymbol{\omega}\boldsymbol{\eta}}$ are
continuous on $SG(p) \times SG(q)$. -/
theorem isCompact_fifHutchinsonOp {p q : Fin 3 → Plane} {N : ℕ}
    {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hα : ∀ ω η : WordN N, ContinuousOn (α ω η) (sierpinskiProd p q))
    (hh : ∀ ω η : WordN N, ContinuousOn (h ω η) (sierpinskiProd p q))
    {K : Set AmbientSpace} (hK : IsCompact K)
    (hK_sub : K ⊆ {w : AmbientSpace | w.fst ∈ sierpinskiProd p q}) :
    IsCompact (fifHutchinsonOp p q N α h K) := by
  rw [fifHutchinsonOp_def]
  exact isCompact_iUnion fun ω ↦ isCompact_iUnion fun η ↦
    hK.image_of_continuousOn ((continuousOn_fifSpatialMap p q ω.1 η.1 (hα ω η) (hh ω η)).mono
      hK_sub)

end BoundaryAndSpatialIFS

section ScalingJoinUpAndAdmissibility

open Set

/-- Supremum vertical scaling $\|\alpha\|_\infty = \sup_{u \in SG(p) \times SG(q)} |\alpha(u)|$ of
a single branch over $SG(p) \times SG(q)$. -/
noncomputable def fifBranchScale (p q : Fin 3 → Plane) (α : PlaneProd → ℝ) : ℝ :=
  sSup ((fun u ↦ |α u|) '' sierpinskiProd p q)

lemma fifBranchScale_def (p q : Fin 3 → Plane) (α : PlaneProd → ℝ) :
    fifBranchScale p q α = sSup ((fun u ↦ |α u|) '' sierpinskiProd p q) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2206_01920.fifBranchScale`. -/
theorem fifBranchScale_nonneg (p q : Fin 3 → Plane) (α : PlaneProd → ℝ) :
    0 ≤ fifBranchScale p q α := by
  rw [fifBranchScale_def]
  by_cases hbdd : BddAbove ((fun u ↦ |α u|) '' sierpinskiProd p q)
  · obtain ⟨u₀, hu₀⟩ := sierpinskiProd_nonempty p q
    exact (abs_nonneg (α u₀)).trans (le_csSup hbdd ⟨u₀, hu₀, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise bound $|\alpha(u)| \le \mathrm{fifBranchScale}\;p\;q\;\alpha$ for $u \in SG(p)
\times SG(q)$ when $\alpha$ is continuous on $SG(p) \times SG(q)$. -/
theorem abs_le_fifBranchScale {p q : Fin 3 → Plane} {α : PlaneProd → ℝ}
    (hα : ContinuousOn α (sierpinskiProd p q)) {u : PlaneProd} (hu : u ∈ sierpinskiProd p q) :
    |α u| ≤ fifBranchScale p q α := by
  have hcomp : IsCompact ((fun v ↦ |α v|) '' sierpinskiProd p q) :=
    (isCompact_sierpinskiProd p q).image_of_continuousOn (continuous_abs.comp_continuousOn hα)
  exact le_csSup hcomp.bddAbove ⟨u, hu, rfl⟩

/-- Maximum vertical scaling factor $\|\alpha\|_\infty = \max_{\boldsymbol{\omega},
\boldsymbol{\eta} \in \{0, 1, 2\}^N} \|\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}\|_\infty$
across all level-$N$ word pairs. -/
noncomputable def fifMaxScale (p q : Fin 3 → Plane) (N : ℕ)
    (α : WordN N → WordN N → PlaneProd → ℝ) : ℝ :=
  (Finset.univ : Finset (WordN N × WordN N)).sup' Finset.univ_nonempty
    fun pair ↦ fifBranchScale p q (α pair.1 pair.2)

lemma fifMaxScale_def (p q : Fin 3 → Plane) (N : ℕ)
    (α : WordN N → WordN N → PlaneProd → ℝ) :
    fifMaxScale p q N α =
      (Finset.univ : Finset (WordN N × WordN N)).sup' Finset.univ_nonempty
        fun pair ↦ fifBranchScale p q (α pair.1 pair.2) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2206_01920.fifMaxScale`. -/
theorem fifMaxScale_nonneg (p q : Fin 3 → Plane) (N : ℕ)
    (α : WordN N → WordN N → PlaneProd → ℝ) : 0 ≤ fifMaxScale p q N α := by
  let ω₀ : WordN N := Classical.arbitrary (WordN N)
  exact (fifBranchScale_nonneg p q (α ω₀ ω₀)).trans
    (Finset.le_sup' (fun pair : WordN N × WordN N ↦ fifBranchScale p q (α pair.1 pair.2))
      (Finset.mem_univ (ω₀, ω₀)))

/-- Pointwise bound $|\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}(u)| \le
\mathrm{fifMaxScale}\;p\;q\;N\;\alpha$ on $SG(p) \times SG(q)$ when
$\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}$ is continuous on $SG(p) \times SG(q)$. -/
theorem abs_le_fifMaxScale {p q : Fin 3 → Plane} {N : ℕ}
    {α : WordN N → WordN N → PlaneProd → ℝ} {ω η : WordN N}
    (hα : ContinuousOn (α ω η) (sierpinskiProd p q)) {u : PlaneProd}
    (hu : u ∈ sierpinskiProd p q) : |α ω η u| ≤ fifMaxScale p q N α :=
  (abs_le_fifBranchScale hα hu).trans
    (Finset.le_sup' (fun pair : WordN N × WordN N ↦ fifBranchScale p q (α pair.1 pair.2))
      (Finset.mem_univ (ω, η)))

/-- For continuous branch scalings $\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}$ on $SG(p) \times
SG(q)$, `fifMaxScale p q N α < 1` holds if and only if $|\alpha_{\boldsymbol{\omega}
\boldsymbol{\eta}}(u)| < 1$ for every $\boldsymbol{\omega}, \boldsymbol{\eta} \in \{0, 1, 2\}^N$
and every $u \in SG(p) \times SG(q)$. -/
theorem fifMaxScale_lt_one_iff {p q : Fin 3 → Plane} {N : ℕ}
    {α : WordN N → WordN N → PlaneProd → ℝ}
    (hα : ∀ ω η : WordN N, ContinuousOn (α ω η) (sierpinskiProd p q)) :
    fifMaxScale p q N α < 1 ↔
      ∀ ω η : WordN N, ∀ u ∈ sierpinskiProd p q, |α ω η u| < 1 := by
  refine ⟨fun hlt ω η u hu ↦ (abs_le_fifMaxScale (hα ω η) hu).trans_lt hlt, fun hall ↦ ?_⟩
  rw [fifMaxScale_def, Finset.sup'_lt_iff]
  rintro ⟨ω, η⟩ _
  let S : Set ℝ := (fun u ↦ |α ω η u|) '' sierpinskiProd p q
  have hS_comp : IsCompact S :=
    (isCompact_sierpinskiProd p q).image_of_continuousOn
      (continuous_abs.comp_continuousOn (hα ω η))
  have hS_ne : S.Nonempty := (sierpinskiProd_nonempty p q).image _
  rcases hS_comp.sSup_mem hS_ne with ⟨u, hu, hsup⟩
  rw [fifBranchScale_def, ← hsup]
  exact hall ω η u hu

/-- Common-$(N-1)$-prefix join-up condition on perturbation maps
$h_{\boldsymbol{\omega}\boldsymbol{\eta}}$: words sharing their $(N-1)$-letter prefix satisfy the
first-factor, second-factor, and simultaneous vertex compatibility equations. -/
def IsPrefixJoined (p q : Fin 3 → Plane) (N : ℕ)
    (h : WordN N → WordN N → PlaneProd → ℝ) : Prop :=
  (∀ (ω τ η : WordN N) (v : Dynamics.Word (Fin 3)) (i j : Fin 3),
    ω.1 = v ++ [i] → τ.1 = v ++ [j] →
    ∀ s ∈ sierpinskiGasket q, h ω η (mkPlaneProd (p j) s) = h τ η (mkPlaneProd (p i) s)) ∧
  (∀ (ω η ξ : WordN N) (u : Dynamics.Word (Fin 3)) (k l : Fin 3),
    η.1 = u ++ [k] → ξ.1 = u ++ [l] →
    ∀ t ∈ sierpinskiGasket p, h ω η (mkPlaneProd t (q l)) = h ω ξ (mkPlaneProd t (q k))) ∧
  (∀ (ω τ η ξ : WordN N) (v u : Dynamics.Word (Fin 3)) (i j k l : Fin 3),
    ω.1 = v ++ [i] → τ.1 = v ++ [j] → η.1 = u ++ [k] → ξ.1 = u ++ [l] →
    h ω η (mkPlaneProd (p j) (q l)) = h τ ξ (mkPlaneProd (p i) (q k)))

lemma isPrefixJoined_def (p q : Fin 3 → Plane) (N : ℕ)
    (h : WordN N → WordN N → PlaneProd → ℝ) :
    IsPrefixJoined p q N h =
      ((∀ (ω τ η : WordN N) (v : Dynamics.Word (Fin 3)) (i j : Fin 3),
        ω.1 = v ++ [i] → τ.1 = v ++ [j] →
        ∀ s ∈ sierpinskiGasket q, h ω η (mkPlaneProd (p j) s) = h τ η (mkPlaneProd (p i) s)) ∧
      (∀ (ω η ξ : WordN N) (u : Dynamics.Word (Fin 3)) (k l : Fin 3),
        η.1 = u ++ [k] → ξ.1 = u ++ [l] →
        ∀ t ∈ sierpinskiGasket p, h ω η (mkPlaneProd t (q l)) = h ω ξ (mkPlaneProd t (q k))) ∧
      (∀ (ω τ η ξ : WordN N) (v u : Dynamics.Word (Fin 3)) (i j k l : Fin 3),
        ω.1 = v ++ [i] → τ.1 = v ++ [j] → η.1 = u ++ [k] → ξ.1 = u ++ [l] →
        h ω η (mkPlaneProd (p j) (q l)) = h τ ξ (mkPlaneProd (p i) (q k)))) :=
  rfl

@[simp, grind =]
lemma isPrefixJoined_iff {p q : Fin 3 → Plane} {N : ℕ}
    {h : WordN N → WordN N → PlaneProd → ℝ} :
    IsPrefixJoined p q N h ↔
      (∀ (ω τ η : WordN N) (v : Dynamics.Word (Fin 3)) (i j : Fin 3),
        ω.1 = v ++ [i] → τ.1 = v ++ [j] →
        ∀ s ∈ sierpinskiGasket q, h ω η (mkPlaneProd (p j) s) = h τ η (mkPlaneProd (p i) s)) ∧
      (∀ (ω η ξ : WordN N) (u : Dynamics.Word (Fin 3)) (k l : Fin 3),
        η.1 = u ++ [k] → ξ.1 = u ++ [l] →
        ∀ t ∈ sierpinskiGasket p, h ω η (mkPlaneProd t (q l)) = h ω ξ (mkPlaneProd t (q k))) ∧
      (∀ (ω τ η ξ : WordN N) (v u : Dynamics.Word (Fin 3)) (i j k l : Fin 3),
        ω.1 = v ++ [i] → τ.1 = v ++ [j] → η.1 = u ++ [k] → ξ.1 = u ++ [l] →
        h ω η (mkPlaneProd (p j) (q l)) = h τ ξ (mkPlaneProd (p i) (q k))) :=
  Iff.rfl

lemma IsPrefixJoined.fst_eq {p q : Fin 3 → Plane} {N : ℕ}
    {h : WordN N → WordN N → PlaneProd → ℝ} (hpj : IsPrefixJoined p q N h)
    {ω τ η : WordN N} {v : Dynamics.Word (Fin 3)} {i j : Fin 3}
    (hω : ω.1 = v ++ [i]) (hτ : τ.1 = v ++ [j]) {s : Plane} (hs : s ∈ sierpinskiGasket q) :
    h ω η (mkPlaneProd (p j) s) = h τ η (mkPlaneProd (p i) s) :=
  hpj.1 ω τ η v i j hω hτ s hs

lemma IsPrefixJoined.snd_eq {p q : Fin 3 → Plane} {N : ℕ}
    {h : WordN N → WordN N → PlaneProd → ℝ} (hpj : IsPrefixJoined p q N h)
    {ω η ξ : WordN N} {u : Dynamics.Word (Fin 3)} {k l : Fin 3}
    (hη : η.1 = u ++ [k]) (hξ : ξ.1 = u ++ [l]) {t : Plane} (ht : t ∈ sierpinskiGasket p) :
    h ω η (mkPlaneProd t (q l)) = h ω ξ (mkPlaneProd t (q k)) :=
  hpj.2.1 ω η ξ u k l hη hξ t ht

lemma IsPrefixJoined.both_eq {p q : Fin 3 → Plane} {N : ℕ}
    {h : WordN N → WordN N → PlaneProd → ℝ} (hpj : IsPrefixJoined p q N h)
    {ω τ η ξ : WordN N} {v u : Dynamics.Word (Fin 3)} {i j k l : Fin 3}
    (hω : ω.1 = v ++ [i]) (hτ : τ.1 = v ++ [j]) (hη : η.1 = u ++ [k]) (hξ : ξ.1 = u ++ [l]) :
    h ω η (mkPlaneProd (p j) (q l)) = h τ ξ (mkPlaneProd (p i) (q k)) :=
  hpj.2.2 ω τ η ξ v u i j k l hω hτ hη hξ

/-- Full cell-overlap join-up condition on perturbation maps $h_{\boldsymbol{\omega}
\boldsymbol{\eta}}$: whenever two level-$N$ images of vertices coincide
($L_{\boldsymbol{\omega}}(p_j) = L_{\boldsymbol{\tau}}(p_i)$ or
$K_{\boldsymbol{\eta}}(q_l) = K_{\boldsymbol{\xi}}(q_k)$), the corresponding boundary values
of $h$ agree across the transverse gasket factor. -/
def IsOverlapJoined (p q : Fin 3 → Plane) (N : ℕ)
    (h : WordN N → WordN N → PlaneProd → ℝ) : Prop :=
  (∀ (ω τ η : WordN N) (i j : Fin 3),
    wordGasketMap p ω.1 (p j) = wordGasketMap p τ.1 (p i) →
    ∀ s ∈ sierpinskiGasket q, h ω η (mkPlaneProd (p j) s) = h τ η (mkPlaneProd (p i) s)) ∧
  (∀ (ω η ξ : WordN N) (k l : Fin 3),
    wordGasketMap q η.1 (q l) = wordGasketMap q ξ.1 (q k) →
    ∀ t ∈ sierpinskiGasket p, h ω η (mkPlaneProd t (q l)) = h ω ξ (mkPlaneProd t (q k)))

lemma isOverlapJoined_def (p q : Fin 3 → Plane) (N : ℕ)
    (h : WordN N → WordN N → PlaneProd → ℝ) :
    IsOverlapJoined p q N h =
      ((∀ (ω τ η : WordN N) (i j : Fin 3),
        wordGasketMap p ω.1 (p j) = wordGasketMap p τ.1 (p i) →
        ∀ s ∈ sierpinskiGasket q, h ω η (mkPlaneProd (p j) s) = h τ η (mkPlaneProd (p i) s)) ∧
      (∀ (ω η ξ : WordN N) (k l : Fin 3),
        wordGasketMap q η.1 (q l) = wordGasketMap q ξ.1 (q k) →
        ∀ t ∈ sierpinskiGasket p, h ω η (mkPlaneProd t (q l)) = h ω ξ (mkPlaneProd t (q k)))) :=
  rfl

@[simp, grind =]
lemma isOverlapJoined_iff {p q : Fin 3 → Plane} {N : ℕ}
    {h : WordN N → WordN N → PlaneProd → ℝ} :
    IsOverlapJoined p q N h ↔
      (∀ (ω τ η : WordN N) (i j : Fin 3),
        wordGasketMap p ω.1 (p j) = wordGasketMap p τ.1 (p i) →
        ∀ s ∈ sierpinskiGasket q, h ω η (mkPlaneProd (p j) s) = h τ η (mkPlaneProd (p i) s)) ∧
      (∀ (ω η ξ : WordN N) (k l : Fin 3),
        wordGasketMap q η.1 (q l) = wordGasketMap q ξ.1 (q k) →
        ∀ t ∈ sierpinskiGasket p, h ω η (mkPlaneProd t (q l)) = h ω ξ (mkPlaneProd t (q k))) :=
  Iff.rfl

lemma IsOverlapJoined.fst_eq {p q : Fin 3 → Plane} {N : ℕ}
    {h : WordN N → WordN N → PlaneProd → ℝ} (hoj : IsOverlapJoined p q N h)
    {ω τ η : WordN N} {i j : Fin 3} (hmap : wordGasketMap p ω.1 (p j) = wordGasketMap p τ.1 (p i))
    {s : Plane} (hs : s ∈ sierpinskiGasket q) :
    h ω η (mkPlaneProd (p j) s) = h τ η (mkPlaneProd (p i) s) :=
  hoj.1 ω τ η i j hmap s hs

lemma IsOverlapJoined.snd_eq {p q : Fin 3 → Plane} {N : ℕ}
    {h : WordN N → WordN N → PlaneProd → ℝ} (hoj : IsOverlapJoined p q N h)
    {ω η ξ : WordN N} {k l : Fin 3} (hmap : wordGasketMap q η.1 (q l) = wordGasketMap q ξ.1 (q k))
    {t : Plane} (ht : t ∈ sierpinskiGasket p) :
    h ω η (mkPlaneProd t (q l)) = h ω ξ (mkPlaneProd t (q k)) :=
  hoj.2 ω η ξ k l hmap t ht

/-- Simultaneous corner join-up derived from `Papers.arxiv_2206_01920.IsOverlapJoined`: when
$L_{\boldsymbol{\omega}}(p_j) = L_{\boldsymbol{\tau}}(p_i)$ and
$K_{\boldsymbol{\eta}}(q_l) = K_{\boldsymbol{\xi}}(q_k)$, we have
$h_{\boldsymbol{\omega}\boldsymbol{\eta}}(p_j, q_l) =
h_{\boldsymbol{\tau}\boldsymbol{\xi}}(p_i, q_k)$. -/
theorem IsOverlapJoined.double_overlap {p q : Fin 3 → Plane} {N : ℕ}
    {h : WordN N → WordN N → PlaneProd → ℝ} (hoj : IsOverlapJoined p q N h)
    {ω τ η ξ : WordN N} {i j k l : Fin 3}
    (hp_eq : wordGasketMap p ω.1 (p j) = wordGasketMap p τ.1 (p i))
    (hq_eq : wordGasketMap q η.1 (q l) = wordGasketMap q ξ.1 (q k)) :
    h ω η (mkPlaneProd (p j) (q l)) = h τ ξ (mkPlaneProd (p i) (q k)) :=
  (hoj.fst_eq hp_eq (vertex_mem_sierpinskiGasket q l)).trans
    (hoj.snd_eq hq_eq (vertex_mem_sierpinskiGasket p i))

/-- Every full cell-overlap joined family `h` automatically satisfies the $(N-1)$-prefix join-up
conditions `Papers.arxiv_2206_01920.IsPrefixJoined`. -/
theorem IsOverlapJoined.isPrefixJoined {p q : Fin 3 → Plane} {N : ℕ}
    {h : WordN N → WordN N → PlaneProd → ℝ} (hoj : IsOverlapJoined p q N h) :
    IsPrefixJoined p q N h := by
  have hfst : ∀ (ω τ : WordN N) (v : Dynamics.Word (Fin 3)) (i j : Fin 3),
      ω.1 = v ++ [i] → τ.1 = v ++ [j] →
      wordGasketMap p ω.1 (p j) = wordGasketMap p τ.1 (p i) := by
    intro ω τ v i j hω hτ
    rw [hω, hτ, wordGasketMap_append, wordGasketMap_append, Function.comp_apply,
      Function.comp_apply]
    congr 1
    exact gasketMap_vertex_symm p i j
  have hsnd : ∀ (η ξ : WordN N) (u : Dynamics.Word (Fin 3)) (k l : Fin 3),
      η.1 = u ++ [k] → ξ.1 = u ++ [l] →
      wordGasketMap q η.1 (q l) = wordGasketMap q ξ.1 (q k) := by
    intro η ξ u k l hη hξ
    rw [hη, hξ, wordGasketMap_append, wordGasketMap_append, Function.comp_apply,
      Function.comp_apply]
    congr 1
    exact gasketMap_vertex_symm q k l
  refine ⟨fun ω τ η v i j hω hτ s hs ↦ hoj.fst_eq (hfst ω τ v i j hω hτ) hs,
    fun ω η ξ u k l hη hξ t ht ↦ hoj.snd_eq (hsnd η ξ u k l hη hξ) ht,
    fun ω τ η ξ v u i j k l hω hτ hη hξ ↦
      hoj.double_overlap (hfst ω τ v i j hω hτ) (hsnd η ξ u k l hη hξ)⟩

private lemma wordGasketMap_len1_vertex_eq_implies {p : Fin 3 → Plane} {ℓ : ℝ}
    (hp : IsEquilateralTriangle p ℓ) {ω τ : WordN 1} {i j : Fin 3}
    (hmap : wordGasketMap p ω.1 (p j) = wordGasketMap p τ.1 (p i)) :
    ∃ a b : Fin 3, ω.1 = [a] ∧ τ.1 = [b] ∧ ((a = b ∧ i = j) ∨ (a = i ∧ b = j)) := by
  rcases List.length_eq_one_iff.mp ω.2 with ⟨a, ha⟩
  rcases List.length_eq_one_iff.mp τ.2 with ⟨b, hb⟩
  refine ⟨a, b, ha, hb, ?_⟩
  rw [ha, hb, wordGasketMap_cons, wordGasketMap_nil, Function.comp_apply, id_eq,
    wordGasketMap_cons, wordGasketMap_nil, Function.comp_apply, id_eq] at hmap
  by_cases hab : a = b
  · subst hab
    exact Or.inl ⟨rfl, (hp.injective (gasketMap_injective p a hmap)).symm⟩
  · have hmem : gasketMap p a (p j) ∈ gasketCell p [a] ∩ gasketCell p [b] := by
      refine ⟨⟨p j, vertex_mem_sierpinskiGasket p j, ?_⟩, ?_⟩
      · rw [wordGasketMap_cons, Function.comp_apply, wordGasketMap_nil, id_eq]
      · rw [hmap]
        exact ⟨p i, vertex_mem_sierpinskiGasket p i, by
          rw [wordGasketMap_cons, Function.comp_apply, wordGasketMap_nil, id_eq]⟩
    rw [gasketCell_singleton_inter_eq hp hab, mem_singleton_iff] at hmem
    have hjb : j = b := hp.injective (gasketMap_injective p a hmem)
    have hcomm : gasketMap p b (p i) = gasketMap p b (p a) := by
      rw [← hmap, hjb, gasketMap_vertex_symm]
    have hia : i = a := hp.injective (gasketMap_injective p b hcomm)
    exact Or.inr ⟨hia.symm, hjb.symm⟩

/-- At level $N = 1$ over equilateral triangles $p, q$, full overlap join-up
`Papers.arxiv_2206_01920.IsOverlapJoined` is equivalent to the prefix join-up condition
`Papers.arxiv_2206_01920.IsPrefixJoined`. -/
theorem isOverlapJoined_iff_isPrefixJoined_one {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂)
    {h : WordN 1 → WordN 1 → PlaneProd → ℝ} :
    IsOverlapJoined p q 1 h ↔ IsPrefixJoined p q 1 h := by
  refine ⟨IsOverlapJoined.isPrefixJoined, fun hpj ↦ ⟨?_, ?_⟩⟩
  · intro ω τ η i j hmap s hs
    rcases wordGasketMap_len1_vertex_eq_implies hp hmap with
      ⟨a, b, ha, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hωτ : ω = τ := Subtype.ext (ha.trans hb.symm)
      rw [hωτ]
    · exact hpj.fst_eq (v := []) ha hb hs
  · intro ω η ξ k l hmap t ht
    rcases wordGasketMap_len1_vertex_eq_implies hq hmap with
      ⟨a, b, ha, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hηξ : η = ξ := Subtype.ext (ha.trans hb.symm)
      rw [hηξ]
    · exact hpj.snd_eq (u := []) ha hb ht

/-- Admissible parameter tuple $(p, q, N, z, \alpha, h)$ for constructing a continuous fractal
interpolation function on $SG(p) \times SG(q)$:
1. each $\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}$ is continuous on $SG(p) \times SG(q)$ and
   satisfies $|\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}(u)| < 1$ on $SG(p) \times SG(q)$;
2. each $h_{\boldsymbol{\omega}\boldsymbol{\eta}}$ is continuous on $SG(p) \times SG(q)$;
3. $h_{\boldsymbol{\omega}\boldsymbol{\eta}}(p_i, q_j) =
   z(L_{\boldsymbol{\omega}}(p_i), K_{\boldsymbol{\eta}}(q_j))$ at every corner vertex;
4. $h_{i^N\boldsymbol{\eta}}(p_i, s) = 0$ and $h_{\boldsymbol{\omega}j^N}(t, q_j) = 0$ on the
   outer boundary;
5. $h$ satisfies full overlap join-up `Papers.arxiv_2206_01920.IsOverlapJoined p q N h`. -/
def IsAdmissibleFIFParams (p q : Fin 3 → Plane) (N : ℕ) (z : PlaneProd → ℝ)
    (α h : WordN N → WordN N → PlaneProd → ℝ) : Prop :=
  (∀ ω η : WordN N, ContinuousOn (α ω η) (sierpinskiProd p q)) ∧
  (∀ ω η : WordN N, ∀ u ∈ sierpinskiProd p q, |α ω η u| < 1) ∧
  (∀ ω η : WordN N, ContinuousOn (h ω η) (sierpinskiProd p q)) ∧
  (∀ (ω η : WordN N) (i j : Fin 3),
    h ω η (mkPlaneProd (p i) (q j)) =
      z (mkPlaneProd (wordGasketMap p ω.1 (p i)) (wordGasketMap q η.1 (q j)))) ∧
  (∀ (i : Fin 3) (η : WordN N), ∀ s ∈ sierpinskiGasket q,
    h ⟨List.replicate N i, List.length_replicate⟩ η (mkPlaneProd (p i) s) = 0) ∧
  (∀ (ω : WordN N) (j : Fin 3), ∀ t ∈ sierpinskiGasket p,
    h ω ⟨List.replicate N j, List.length_replicate⟩ (mkPlaneProd t (q j)) = 0) ∧
  IsOverlapJoined p q N h

lemma isAdmissibleFIFParams_def (p q : Fin 3 → Plane) (N : ℕ) (z : PlaneProd → ℝ)
    (α h : WordN N → WordN N → PlaneProd → ℝ) :
    IsAdmissibleFIFParams p q N z α h =
      ((∀ ω η : WordN N, ContinuousOn (α ω η) (sierpinskiProd p q)) ∧
      (∀ ω η : WordN N, ∀ u ∈ sierpinskiProd p q, |α ω η u| < 1) ∧
      (∀ ω η : WordN N, ContinuousOn (h ω η) (sierpinskiProd p q)) ∧
      (∀ (ω η : WordN N) (i j : Fin 3),
        h ω η (mkPlaneProd (p i) (q j)) =
          z (mkPlaneProd (wordGasketMap p ω.1 (p i)) (wordGasketMap q η.1 (q j)))) ∧
      (∀ (i : Fin 3) (η : WordN N), ∀ s ∈ sierpinskiGasket q,
        h ⟨List.replicate N i, List.length_replicate⟩ η (mkPlaneProd (p i) s) = 0) ∧
      (∀ (ω : WordN N) (j : Fin 3), ∀ t ∈ sierpinskiGasket p,
        h ω ⟨List.replicate N j, List.length_replicate⟩ (mkPlaneProd t (q j)) = 0) ∧
      IsOverlapJoined p q N h) :=
  rfl

@[simp, grind =]
lemma isAdmissibleFIFParams_iff {p q : Fin 3 → Plane} {N : ℕ} {z : PlaneProd → ℝ}
    {α h : WordN N → WordN N → PlaneProd → ℝ} :
    IsAdmissibleFIFParams p q N z α h ↔
      (∀ ω η : WordN N, ContinuousOn (α ω η) (sierpinskiProd p q)) ∧
      (∀ ω η : WordN N, ∀ u ∈ sierpinskiProd p q, |α ω η u| < 1) ∧
      (∀ ω η : WordN N, ContinuousOn (h ω η) (sierpinskiProd p q)) ∧
      (∀ (ω η : WordN N) (i j : Fin 3),
        h ω η (mkPlaneProd (p i) (q j)) =
          z (mkPlaneProd (wordGasketMap p ω.1 (p i)) (wordGasketMap q η.1 (q j)))) ∧
      (∀ (i : Fin 3) (η : WordN N), ∀ s ∈ sierpinskiGasket q,
        h ⟨List.replicate N i, List.length_replicate⟩ η (mkPlaneProd (p i) s) = 0) ∧
      (∀ (ω : WordN N) (j : Fin 3), ∀ t ∈ sierpinskiGasket p,
        h ω ⟨List.replicate N j, List.length_replicate⟩ (mkPlaneProd t (q j)) = 0) ∧
      IsOverlapJoined p q N h :=
  Iff.rfl

namespace IsAdmissibleFIFParams

variable {p q : Fin 3 → Plane} {N : ℕ} {z : PlaneProd → ℝ}
  {α h : WordN N → WordN N → PlaneProd → ℝ}

lemma continuousOn_alpha (hadm : IsAdmissibleFIFParams p q N z α h) (ω η : WordN N) :
    ContinuousOn (α ω η) (sierpinskiProd p q) := hadm.1 ω η

lemma abs_alpha_lt_one (hadm : IsAdmissibleFIFParams p q N z α h) (ω η : WordN N) {u : PlaneProd}
    (hu : u ∈ sierpinskiProd p q) : |α ω η u| < 1 := hadm.2.1 ω η u hu

lemma fifMaxScale_lt_one (hadm : IsAdmissibleFIFParams p q N z α h) :
    fifMaxScale p q N α < 1 :=
  (fifMaxScale_lt_one_iff hadm.1).mpr hadm.2.1

lemma continuousOn_h (hadm : IsAdmissibleFIFParams p q N z α h) (ω η : WordN N) :
    ContinuousOn (h ω η) (sierpinskiProd p q) := hadm.2.2.1 ω η

lemma h_vertex_eq (hadm : IsAdmissibleFIFParams p q N z α h) (ω η : WordN N) (i j : Fin 3) :
    h ω η (mkPlaneProd (p i) (q j)) =
      z (mkPlaneProd (wordGasketMap p ω.1 (p i)) (wordGasketMap q η.1 (q j))) :=
  hadm.2.2.2.1 ω η i j

lemma h_boundary_fst (hadm : IsAdmissibleFIFParams p q N z α h) (i : Fin 3) (η : WordN N)
    {s : Plane} (hs : s ∈ sierpinskiGasket q) :
    h ⟨List.replicate N i, List.length_replicate⟩ η (mkPlaneProd (p i) s) = 0 :=
  hadm.2.2.2.2.1 i η s hs

lemma h_boundary_snd (hadm : IsAdmissibleFIFParams p q N z α h) (ω : WordN N) (j : Fin 3)
    {t : Plane} (ht : t ∈ sierpinskiGasket p) :
    h ω ⟨List.replicate N j, List.length_replicate⟩ (mkPlaneProd t (q j)) = 0 :=
  hadm.2.2.2.2.2.1 ω j t ht

lemma isOverlapJoined (hadm : IsAdmissibleFIFParams p q N z α h) :
    IsOverlapJoined p q N h := hadm.2.2.2.2.2.2

/-- Any admissible parameter tuple over equilateral triangles forces $z(y) = 0$ on
$V_N \cap \partial (SG(p) \times SG(q))$. -/
theorem z_eq_zero_of_mem_prodBoundary {ℓ₁ ℓ₂ : ℝ} (hp : IsEquilateralTriangle p ℓ₁)
    (hq : IsEquilateralTriangle q ℓ₂) (hadm : IsAdmissibleFIFParams p q N z α h)
    {y : PlaneProd} (hyV : y ∈ stageVertices p q N) (hyB : y ∈ prodBoundary p q) :
    z y = 0 := by
  rcases mem_stageVertices_iff.mp hyV with ⟨ω, η, i, j, rfl⟩
  have hvert := (hadm.h_vertex_eq ω η i j).symm
  rw [hvert]
  rcases hyB.2 with ⟨a, ha⟩ | ⟨b, hb⟩
  · have ha_mem : p a ∈ gasketCell p ω.1 := by
      rw [← ha]
      exact ⟨p i, vertex_mem_sierpinskiGasket p i, rfl⟩
    have hω_rep : ω = ⟨List.replicate N a, List.length_replicate⟩ :=
      (mem_gasketCell_vertex_iff hp ω a).mp ha_mem
    have hia : wordGasketMap p ω.1 (p i) = p a := ha
    rw [hω_rep] at hia
    have hi_eq : i = a := ((wordGasketMap_vertex_eq_vertex_iff hp _ i a).mp hia).1
    subst hi_eq
    rw [hω_rep]
    exact hadm.h_boundary_fst i η (vertex_mem_sierpinskiGasket q j)
  · have hb_mem : q b ∈ gasketCell q η.1 := by
      rw [← hb]
      exact ⟨q j, vertex_mem_sierpinskiGasket q j, rfl⟩
    have hη_rep : η = ⟨List.replicate N b, List.length_replicate⟩ :=
      (mem_gasketCell_vertex_iff hq η b).mp hb_mem
    have hjb : wordGasketMap q η.1 (q j) = q b := hb
    rw [hη_rep] at hjb
    have hj_eq : j = b := ((wordGasketMap_vertex_eq_vertex_iff hq _ j b).mp hjb).1
    subst hj_eq
    rw [hη_rep]
    exact hadm.h_boundary_snd ω j (vertex_mem_sierpinskiGasket p i)

end IsAdmissibleFIFParams

/-- Canonical $\alpha$-fractal perturbation map
$h_{\boldsymbol{\omega}\boldsymbol{\eta}}(u) = g_0(L_{\boldsymbol{\omega}}(u_1),
K_{\boldsymbol{\eta}}(u_2)) - \alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}(u) g_0(u)$
generated from a continuous base interpolant $g_0$. -/
noncomputable def alphaFractalH (p q : Fin 3 → Plane) {N : ℕ} (g₀ : PlaneProd → ℝ)
    (α : WordN N → WordN N → PlaneProd → ℝ) (ω η : WordN N) (u : PlaneProd) : ℝ :=
  g₀ (prodWordMap p q ω.1 η.1 u) - α ω η u * g₀ u

lemma alphaFractalH_def (p q : Fin 3 → Plane) {N : ℕ} (g₀ : PlaneProd → ℝ)
    (α : WordN N → WordN N → PlaneProd → ℝ) :
    alphaFractalH p q g₀ α =
      fun ω η u ↦ g₀ (prodWordMap p q ω.1 η.1 u) - α ω η u * g₀ u :=
  rfl

@[simp, grind =]
lemma alphaFractalH_apply (p q : Fin 3 → Plane) {N : ℕ} (g₀ : PlaneProd → ℝ)
    (α : WordN N → WordN N → PlaneProd → ℝ) (ω η : WordN N) (u : PlaneProd) :
    alphaFractalH p q g₀ α ω η u = g₀ (prodWordMap p q ω.1 η.1 u) - α ω η u * g₀ u :=
  rfl

/-- Whenever $g_0$ is continuous on $SG(p) \times SG(q)$, vanishes on
`Papers.arxiv_2206_01920.prodBoundary p q`, and interpolates $z$ on `stageVertices p q N`, and
$\alpha$ is continuous and sub-unit on $SG(p) \times SG(q)$, `alphaFractalH` yields an admissible
parameter tuple `IsAdmissibleFIFParams p q N z α (alphaFractalH p q g₀ α)`. -/
theorem isAdmissibleFIFParams_alphaFractalH {p q : Fin 3 → Plane} {N : ℕ} {z g₀ : PlaneProd → ℝ}
    {α : WordN N → WordN N → PlaneProd → ℝ}
    (hg₀_cont : ContinuousOn g₀ (sierpinskiProd p q))
    (hg₀_bd : ∀ u ∈ prodBoundary p q, g₀ u = 0)
    (hg₀_vert : ∀ y ∈ stageVertices p q N, g₀ y = z y)
    (hα_cont : ∀ ω η : WordN N, ContinuousOn (α ω η) (sierpinskiProd p q))
    (hα_lt : ∀ ω η : WordN N, ∀ u ∈ sierpinskiProd p q, |α ω η u| < 1) :
    IsAdmissibleFIFParams p q N z α (alphaFractalH p q g₀ α) := by
  refine ⟨hα_cont, hα_lt, fun ω η ↦ ?_, fun ω η i j ↦ ?_, fun i η s hs ↦ ?_,
    fun ω j t ht ↦ ?_, ⟨fun ω τ η i j hmap s hs ↦ ?_, fun ω η ξ k l hmap t ht ↦ ?_⟩⟩
  · have hmaps : MapsTo (prodWordMap p q ω.1 η.1) (sierpinskiProd p q) (sierpinskiProd p q) :=
      fun u hu ↦ prodCell_subset_sierpinskiProd p q ω.1 η.1
        (by rw [prodCell_eq_image_prodWordMap]; exact ⟨u, hu, rfl⟩)
    exact (hg₀_cont.comp (continuous_prodWordMap p q ω.1 η.1).continuousOn hmaps).sub
      ((hα_cont ω η).mul hg₀_cont)
  · rw [alphaFractalH_apply,
      hg₀_bd (mkPlaneProd (p i) (q j))
        (mkPlaneProd_vertex_left_mem_prodBoundary p q i (vertex_mem_sierpinskiGasket q j)),
      mul_zero, sub_zero, prodWordMap_apply, mkPlaneProd_fst, mkPlaneProd_snd]
    exact hg₀_vert _ (mem_stageVertices_iff.mpr ⟨ω, η, i, j, rfl⟩)
  · rw [alphaFractalH_apply,
      hg₀_bd (mkPlaneProd (p i) s) (mkPlaneProd_vertex_left_mem_prodBoundary p q i hs),
      mul_zero, sub_zero, prodWordMap_apply, mkPlaneProd_fst, mkPlaneProd_snd,
      wordGasketMap_replicate_self]
    exact hg₀_bd _ (mkPlaneProd_vertex_left_mem_prodBoundary p q i
      (wordGasketMap_mem_sierpinskiGasket q η.1 hs))
  · rw [alphaFractalH_apply,
      hg₀_bd (mkPlaneProd t (q j)) (mkPlaneProd_vertex_right_mem_prodBoundary p q ht j),
      mul_zero, sub_zero, prodWordMap_apply, mkPlaneProd_fst, mkPlaneProd_snd,
      wordGasketMap_replicate_self]
    exact hg₀_bd _ (mkPlaneProd_vertex_right_mem_prodBoundary p q
      (wordGasketMap_mem_sierpinskiGasket p ω.1 ht) j)
  · rw [alphaFractalH_apply, alphaFractalH_apply,
      hg₀_bd (mkPlaneProd (p j) s) (mkPlaneProd_vertex_left_mem_prodBoundary p q j hs),
      hg₀_bd (mkPlaneProd (p i) s) (mkPlaneProd_vertex_left_mem_prodBoundary p q i hs),
      mul_zero, mul_zero, sub_zero, sub_zero, prodWordMap_apply, prodWordMap_apply,
      mkPlaneProd_fst, mkPlaneProd_fst, mkPlaneProd_snd, mkPlaneProd_snd, hmap]
  · rw [alphaFractalH_apply, alphaFractalH_apply,
      hg₀_bd (mkPlaneProd t (q l)) (mkPlaneProd_vertex_right_mem_prodBoundary p q ht l),
      hg₀_bd (mkPlaneProd t (q k)) (mkPlaneProd_vertex_right_mem_prodBoundary p q ht k),
      mul_zero, mul_zero, sub_zero, sub_zero, prodWordMap_apply, prodWordMap_apply,
      mkPlaneProd_fst, mkPlaneProd_fst, mkPlaneProd_snd, mkPlaneProd_snd, hmap]

/-- Tietze extension existence of a continuous interpolant $g_0 : \mathrm{PlaneProd} \to
\mathbb{R}$ vanishing on `Papers.arxiv_2206_01920.prodBoundary p q` and matching $z$ on
`stageVertices p q N`, for every dataset $z$ that vanishes on
`stageVertices p q N ∩ prodBoundary p q`. -/
theorem exists_continuousOn_interp_of_z_boundary_zero (p q : Fin 3 → Plane) (N : ℕ)
    {z : PlaneProd → ℝ} (hz : ∀ y ∈ stageVertices p q N, y ∈ prodBoundary p q → z y = 0) :
    ∃ g₀ : PlaneProd → ℝ, Continuous g₀ ∧
      (∀ u ∈ prodBoundary p q, g₀ u = 0) ∧
      (∀ y ∈ stageVertices p q N, g₀ y = z y) := by
  classical
  let S : Set PlaneProd := prodBoundary p q ∪ stageVertices p q N
  have hS_closed : IsClosed S := (isClosed_prodBoundary p q).union (isClosed_stageVertices p q N)
  let phi : S → ℝ := fun u ↦ if u.1 ∈ prodBoundary p q then 0 else z u.1
  have hS_split : Continuous (fun u : S ↦ if u.1 ∈ prodBoundary p q then (0 : ℝ) else z u.1) := by
    let S₁ : Set S := {u : S | u.1 ∈ prodBoundary p q}
    let S₂ : Set S := {u : S | u.1 ∈ stageVertices p q N}
    have hS₁_closed : IsClosed S₁ := (isClosed_prodBoundary p q).preimage continuous_subtype_val
    have hS₂_closed : IsClosed S₂ :=
      (isClosed_stageVertices p q N).preimage continuous_subtype_val
    have hcov : S₁ ∪ S₂ = univ := by
      ext u
      simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      exact u.2
    have hf₁ : ContinuousOn phi S₁ := by
      refine (continuousOn_const (c := (0 : ℝ))).congr fun u hu ↦ ?_
      have huB : u.1 ∈ prodBoundary p q := hu
      exact (ite_eq_left (t := (0 : ℝ)) (e := z u.1) huB)
    have hf₂ : ContinuousOn phi S₂ :=
      ((stageVertices_finite p q N).preimage Subtype.coe_injective.injOn).continuousOn
        (f := phi)
    exact continuousOn_univ.mp (hcov ▸ hf₁.union_of_isClosed hf₂ hS₁_closed hS₂_closed)
  obtain ⟨g₀, hg₀⟩ := ContinuousMap.exists_restrict_eq hS_closed ⟨phi, hS_split⟩
  refine ⟨g₀, g₀.continuous, fun u hu ↦ ?_, fun y hy ↦ ?_⟩
  · have huS : u ∈ S := Or.inl hu
    have hval : g₀ u = phi ⟨u, huS⟩ := DFunLike.congr_fun hg₀ ⟨u, huS⟩
    have hphi : phi ⟨u, huS⟩ = 0 := ite_eq_left hu
    exact hval.trans hphi
  · have hyS : y ∈ S := Or.inr hy
    have hval : g₀ y = phi ⟨y, hyS⟩ := DFunLike.congr_fun hg₀ ⟨y, hyS⟩
    by_cases hyB : y ∈ prodBoundary p q
    · have hphi : phi ⟨y, hyS⟩ = 0 := ite_eq_left hyB
      exact hval.trans (hphi.trans (hz y hy hyB).symm)
    · have hphi : phi ⟨y, hyS⟩ = z y := ite_eq_right hyB
      exact hval.trans hphi

end ScalingJoinUpAndAdmissibility

end Papers.arxiv_2206_01920
