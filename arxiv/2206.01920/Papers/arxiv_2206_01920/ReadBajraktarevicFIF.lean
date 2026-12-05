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

public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import Papers.arxiv_2206_01920.InterpolationAdmissibility

import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Read–Bajraktarević Operator and Fractal Interpolation Functions on Product Gaskets

This module formalizes the piecewise Read–Bajraktarević contraction operator and its unique
continuous fractal interpolation fixed point on the product $SG(p) \times SG(q) \subseteq
\mathbb{R}^2 \times \mathbb{R}^2$ of two Sierpiński gaskets:

1. **Piecewise Read–Bajraktarević operator**: cell-glued operator
   `Papers.arxiv_2206_01920.rbProdOp` across level-$N$ product cells `prodCell p q ω.1 η.1`,
   local branch agreement `Papers.arxiv_2206_01920.rbProdOp_eq_branch`, forward contraction
   evaluation `Papers.arxiv_2206_01920.rbProdOp_prodWordMap_eq`, relative continuity
   `Papers.arxiv_2206_01920.continuousOn_rbProdOp`, stage-$N$ interpolation and outer-boundary
   preservation (`Papers.arxiv_2206_01920.rbProdOp_stageVertices`,
   `Papers.arxiv_2206_01920.rbProdOp_prodBoundary`), supremum contraction bound
   `Papers.arxiv_2206_01920.abs_rbProdOp_sub_le`, and the constant-scaling boundary weakening
   (`Papers.arxiv_2206_01920.rbProdOp_eq_branch_of_const_alpha`,
   `Papers.arxiv_2206_01920.continuousOn_rbProdOp_of_const_alpha`).
2. **Unique continuous fractal interpolation function**: Banach fixed point
   `Papers.arxiv_2206_01920.prodFIF`, continuity
   `Papers.arxiv_2206_01920.continuousOn_prodFIF`, stage-$N$ vertex interpolation
   `Papers.arxiv_2206_01920.prodFIF_stageVertices`, outer-boundary vanishing
   (`Papers.arxiv_2206_01920.prodFIF_prodBoundary`,
   `Papers.arxiv_2206_01920.prodFIF_vertex_fst`,
   `Papers.arxiv_2206_01920.prodFIF_vertex_snd`), Read–Bajraktarević fixed-point and functional
   equations (`Papers.arxiv_2206_01920.rbProdOp_prodFIF_eq`,
   `Papers.arxiv_2206_01920.prodFIF_prodWordMap_eq`,
   `Papers.arxiv_2206_01920.prodFIF_eq_on_prodCell`), uniqueness characterization
   `Papers.arxiv_2206_01920.eqOn_prodFIF_iff`, and supremum norm
   `Papers.arxiv_2206_01920.prodFIFSupNorm`.

## Main declarations

- `Papers.arxiv_2206_01920.rbProdOp`, `Papers.arxiv_2206_01920.rbProdOp_eq_branch`,
  `Papers.arxiv_2206_01920.rbProdOp_prodWordMap_eq`,
  `Papers.arxiv_2206_01920.continuousOn_rbProdOp`,
  `Papers.arxiv_2206_01920.rbProdOp_stageVertices`,
  `Papers.arxiv_2206_01920.rbProdOp_prodBoundary`,
  `Papers.arxiv_2206_01920.abs_rbProdOp_sub_le`,
  `Papers.arxiv_2206_01920.rbProdOp_eq_branch_of_const_alpha`,
  `Papers.arxiv_2206_01920.continuousOn_rbProdOp_of_const_alpha`
- `Papers.arxiv_2206_01920.prodFIF`, `Papers.arxiv_2206_01920.continuousOn_prodFIF`,
  `Papers.arxiv_2206_01920.prodFIF_stageVertices`,
  `Papers.arxiv_2206_01920.prodFIF_prodBoundary`,
  `Papers.arxiv_2206_01920.prodFIF_vertex_fst`,
  `Papers.arxiv_2206_01920.prodFIF_vertex_snd`,
  `Papers.arxiv_2206_01920.rbProdOp_prodFIF_eq`,
  `Papers.arxiv_2206_01920.prodFIF_prodWordMap_eq`,
  `Papers.arxiv_2206_01920.prodFIF_eq_on_prodCell`,
  `Papers.arxiv_2206_01920.eqOn_prodFIF_iff`,
  `Papers.arxiv_2206_01920.prodFIFSupNorm`,
  `Papers.arxiv_2206_01920.prodFIFSupNorm_nonneg`,
  `Papers.arxiv_2206_01920.abs_prodFIF_le_prodFIFSupNorm`

## Source correspondence

Formalizes the Read–Bajraktarević contraction construction in Section `sec:constr` of
`arXiv:2206.01920v1` (`main.tex`):
- Theorem `MTconstr1` and equation `functional` (lines 147–194): `rbProdOp`,
  `rbProdOp_eq_branch`, `continuousOn_rbProdOp`, `rbProdOp_stageVertices`,
  `rbProdOp_prodBoundary`, `abs_rbProdOp_sub_le`, `prodFIF`, `continuousOn_prodFIF`,
  `prodFIF_stageVertices`, `prodFIF_prodBoundary`, `rbProdOp_prodFIF_eq`,
  `prodFIF_prodWordMap_eq`, `prodFIF_eq_on_prodCell`, `eqOn_prodFIF_iff`, `prodFIFSupNorm`.
- Remark on lines 204–206: `rbProdOp_eq_branch_of_const_alpha`,
  `continuousOn_rbProdOp_of_const_alpha`.

## Formalization Notes

In the proof of Theorem `MTconstr1` in `arXiv:2206.01920v1` (`main.tex` lines 151–190),
well-definedness of $T : \mathcal{C}_*(SG' \times SG'') \to \mathcal{C}_*(SG' \times SG'')$ and
nonemptiness of $\mathcal{C}_*(SG' \times SG'')$ rely on `IsAdmissibleFIFParams` (full
cell-overlap compatibility `IsOverlapJoined`, corner vertex interpolation, and outer-boundary
vanishing of $h_{\boldsymbol{\omega}\boldsymbol{\eta}}$, which implies $z_y = 0$ on
$V_N \cap \partial(SG' \times SG'')$).
-/

@[expose] public section

namespace Papers.arxiv_2206_01920

section ReadBajraktarevicAndFIF

open Set BoundedContinuousFunction Filter
open scoped Topology

private lemma prodWordInv_mem_sierpinskiProd_of_mem_prodCell {p q : Fin 3 → Plane}
    {ω η : Dynamics.Word (Fin 3)} {u : PlaneProd} (hu : u ∈ prodCell p q ω η) :
    prodWordInv p q ω η u ∈ sierpinskiProd p q :=
  ⟨wordGasketInv_mem_sierpinskiGasket_of_mem_gasketCell hu.1,
    wordGasketInv_mem_sierpinskiGasket_of_mem_gasketCell hu.2⟩

private lemma prodCell_mem_of_prodWordMap {p q : Fin 3 → Plane}
    {ω η : Dynamics.Word (Fin 3)} {u : PlaneProd} (hu : u ∈ sierpinskiProd p q) :
    prodWordMap p q ω η u ∈ prodCell p q ω η := by
  rw [prodCell_eq_image_prodWordMap]
  exact ⟨u, hu, rfl⟩

/-- Piecewise cell-glued Read–Bajraktarević operator $(T g)(t, s)$ on `PlaneProd → ℝ`, gluing the
local branches $v \mapsto \alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}(L_{\boldsymbol{\omega}}^{-1}
(v_1), K_{\boldsymbol{\eta}}^{-1}(v_2)) \cdot g(L_{\boldsymbol{\omega}}^{-1}(v_1),
K_{\boldsymbol{\eta}}^{-1}(v_2)) + h_{\boldsymbol{\omega}\boldsymbol{\eta}}(L_{\boldsymbol{\omega}}
^{-1}(v_1), K_{\boldsymbol{\eta}}^{-1}(v_2))$ across all level-$N$ product cells
`prodCell p q ω.1 η.1` via `Set.piecewiseCover`. -/
noncomputable def rbProdOp (p q : Fin 3 → Plane) (N : ℕ)
    (α h : WordN N → WordN N → PlaneProd → ℝ) (g : PlaneProd → ℝ) (u : PlaneProd) : ℝ :=
  Set.piecewiseCover
    (fun pair : WordN N × WordN N ↦ prodCell p q pair.1.1 pair.2.1)
    (fun pair v ↦ fifVerticalMap (α pair.1 pair.2) (h pair.1 pair.2)
      (prodWordInv p q pair.1.1 pair.2.1 v) (g (prodWordInv p q pair.1.1 pair.2.1 v)))
    g u

lemma rbProdOp_def (p q : Fin 3 → Plane) (N : ℕ)
    (α h : WordN N → WordN N → PlaneProd → ℝ) (g : PlaneProd → ℝ) (u : PlaneProd) :
    rbProdOp p q N α h g u =
      Set.piecewiseCover
        (fun pair : WordN N × WordN N ↦ prodCell p q pair.1.1 pair.2.1)
        (fun pair v ↦ fifVerticalMap (α pair.1 pair.2) (h pair.1 pair.2)
          (prodWordInv p q pair.1.1 pair.2.1 v) (g (prodWordInv p q pair.1.1 pair.2.1 v)))
        g u :=
  rfl

private lemma rbProdOp_branch_overlap_of_const_alpha {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {α h : WordN N → WordN N → PlaneProd → ℝ} (hoj : IsOverlapJoined p q N h)
    {g : PlaneProd → ℝ}
    (hoverlap_g : ∀ (pair₁ pair₂ : WordN N × WordN N) (u : PlaneProd),
      u ∈ prodCell p q pair₁.1.1 pair₁.2.1 → u ∈ prodCell p q pair₂.1.1 pair₂.2.1 →
      α pair₁.1 pair₁.2 (prodWordInv p q pair₁.1.1 pair₁.2.1 u) *
          g (prodWordInv p q pair₁.1.1 pair₁.2.1 u) =
        α pair₂.1 pair₂.2 (prodWordInv p q pair₂.1.1 pair₂.2.1 u) *
          g (prodWordInv p q pair₂.1.1 pair₂.2.1 u))
    {pair₁ pair₂ : WordN N × WordN N} {u : PlaneProd}
    (hu₁ : u ∈ prodCell p q pair₁.1.1 pair₁.2.1)
    (hu₂ : u ∈ prodCell p q pair₂.1.1 pair₂.2.1) :
    fifVerticalMap (α pair₁.1 pair₁.2) (h pair₁.1 pair₁.2)
        (prodWordInv p q pair₁.1.1 pair₁.2.1 u) (g (prodWordInv p q pair₁.1.1 pair₁.2.1 u)) =
      fifVerticalMap (α pair₂.1 pair₂.2) (h pair₂.1 pair₂.2)
        (prodWordInv p q pair₂.1.1 pair₂.2.1 u) (g (prodWordInv p q pair₂.1.1 pair₂.2.1 u)) := by
  simp only [fifVerticalMap_apply]
  have hmul := hoverlap_g pair₁ pair₂ u hu₁ hu₂
  suffices hh : h pair₁.1 pair₁.2 (prodWordInv p q pair₁.1.1 pair₁.2.1 u) =
      h pair₂.1 pair₂.2 (prodWordInv p q pair₂.1.1 pair₂.2.1 u) by linarith
  rcases pair₁ with ⟨ω, η⟩
  rcases pair₂ with ⟨τ, ξ⟩
  have hfst_eq : ∀ (ω' τ' : WordN N) (η' : WordN N) {u' : PlaneProd},
      u' ∈ prodCell p q ω'.1 η'.1 → u' ∈ prodCell p q τ'.1 η'.1 →
      h ω' η' (prodWordInv p q ω'.1 η'.1 u') = h τ' η' (prodWordInv p q τ'.1 η'.1 u') := by
    intro ω' τ' η' u' hu'₁ hu'₂
    by_cases hωτ : ω' = τ'
    · subst hωτ; rfl
    · have hne : ω'.1 ≠ τ'.1 := fun heq ↦ hωτ (Subtype.ext heq)
      have hlen : ω'.1.length = τ'.1.length := ω'.2.trans τ'.2.symm
      rcases mem_gasketCell_inter_exists_vertices hp hlen hne hu'₁.1 hu'₂.1 with
        ⟨i, j, _, hu'_ω, hu'_τ⟩
      have hmap_eq : wordGasketMap p ω'.1 (p j) = wordGasketMap p τ'.1 (p i) :=
        hu'_ω.symm.trans hu'_τ
      have hinv₁ : wordGasketInv p ω'.1 u'.fst = p j := by
        rw [hu'_ω, wordGasketInv_wordGasketMap]
      have hinv₂ : wordGasketInv p τ'.1 u'.fst = p i := by
        rw [hu'_τ, wordGasketInv_wordGasketMap]
      have hs : wordGasketInv q η'.1 u'.snd ∈ sierpinskiGasket q :=
        wordGasketInv_mem_sierpinskiGasket_of_mem_gasketCell hu'₁.2
      rw [prodWordInv_apply, prodWordInv_apply, hinv₁, hinv₂]
      exact hoj.fst_eq hmap_eq hs
  have hsnd_eq : ∀ (ω' : WordN N) (η' ξ' : WordN N) {u' : PlaneProd},
      u' ∈ prodCell p q ω'.1 η'.1 → u' ∈ prodCell p q ω'.1 ξ'.1 →
      h ω' η' (prodWordInv p q ω'.1 η'.1 u') = h ω' ξ' (prodWordInv p q ω'.1 ξ'.1 u') := by
    intro ω' η' ξ' u' hu'₁ hu'₂
    by_cases hηξ : η' = ξ'
    · subst hηξ; rfl
    · have hne : η'.1 ≠ ξ'.1 := fun heq ↦ hηξ (Subtype.ext heq)
      have hlen : η'.1.length = ξ'.1.length := η'.2.trans ξ'.2.symm
      rcases mem_gasketCell_inter_exists_vertices hq hlen hne hu'₁.2 hu'₂.2 with
        ⟨k, l, _, hu'_η, hu'_ξ⟩
      have hmap_eq : wordGasketMap q η'.1 (q l) = wordGasketMap q ξ'.1 (q k) :=
        hu'_η.symm.trans hu'_ξ
      have hinv₁ : wordGasketInv q η'.1 u'.snd = q l := by
        rw [hu'_η, wordGasketInv_wordGasketMap]
      have hinv₂ : wordGasketInv q ξ'.1 u'.snd = q k := by
        rw [hu'_ξ, wordGasketInv_wordGasketMap]
      have ht : wordGasketInv p ω'.1 u'.fst ∈ sierpinskiGasket p :=
        wordGasketInv_mem_sierpinskiGasket_of_mem_gasketCell hu'₁.1
      rw [prodWordInv_apply, prodWordInv_apply, hinv₁, hinv₂]
      exact hoj.snd_eq hmap_eq ht
  have hum : u ∈ prodCell p q τ.1 η.1 := ⟨hu₂.1, hu₁.2⟩
  exact (hfst_eq ω τ η hu₁ hum).trans (hsnd_eq τ η ξ hum hu₂)

private lemma mul_eq_mul_on_prodCell_overlap_of_boundary_zero {p q : Fin 3 → Plane}
    {ℓ₁ ℓ₂ : ℝ} (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {α : WordN N → WordN N → PlaneProd → ℝ} {g : PlaneProd → ℝ}
    (hg_bd : ∀ u ∈ prodBoundary p q, g u = 0)
    (pair₁ pair₂ : WordN N × WordN N) (u : PlaneProd)
    (hu₁ : u ∈ prodCell p q pair₁.1.1 pair₁.2.1)
    (hu₂ : u ∈ prodCell p q pair₂.1.1 pair₂.2.1) :
    α pair₁.1 pair₁.2 (prodWordInv p q pair₁.1.1 pair₁.2.1 u) *
        g (prodWordInv p q pair₁.1.1 pair₁.2.1 u) =
      α pair₂.1 pair₂.2 (prodWordInv p q pair₂.1.1 pair₂.2.1 u) *
        g (prodWordInv p q pair₂.1.1 pair₂.2.1 u) := by
  by_cases hpair : pair₁ = pair₂
  · subst hpair; rfl
  · rcases pair₁ with ⟨ω, η⟩
    rcases pair₂ with ⟨τ, ξ⟩
    have hinv_bd : ∀ {ω' τ' η' : WordN N} {u' : PlaneProd},
        ω' ≠ τ' → u' ∈ prodCell p q ω'.1 η'.1 → u' ∈ prodCell p q τ'.1 η'.1 →
        prodWordInv p q ω'.1 η'.1 u' ∈ prodBoundary p q := by
      intro ω' τ' η' u' hne' hu'₁ hu'₂
      have hne : ω'.1 ≠ τ'.1 := fun heq ↦ hne' (Subtype.ext heq)
      have hlen : ω'.1.length = τ'.1.length := ω'.2.trans τ'.2.symm
      rcases mem_gasketCell_inter_exists_vertices hp hlen hne hu'₁.1 hu'₂.1 with
        ⟨_, j, _, hu'_ω, _⟩
      have hinv : wordGasketInv p ω'.1 u'.fst = p j := by
        rw [hu'_ω, wordGasketInv_wordGasketMap]
      have hs : wordGasketInv q η'.1 u'.snd ∈ sierpinskiGasket q :=
        wordGasketInv_mem_sierpinskiGasket_of_mem_gasketCell hu'₁.2
      rw [prodWordInv_apply, hinv]
      exact mkPlaneProd_vertex_left_mem_prodBoundary p q j hs
    have hinv_bd_snd : ∀ {ω' η' ξ' : WordN N} {u' : PlaneProd},
        η' ≠ ξ' → u' ∈ prodCell p q ω'.1 η'.1 → u' ∈ prodCell p q ω'.1 ξ'.1 →
        prodWordInv p q ω'.1 η'.1 u' ∈ prodBoundary p q := by
      intro ω' η' ξ' u' hne' hu'₁ hu'₂
      have hne : η'.1 ≠ ξ'.1 := fun heq ↦ hne' (Subtype.ext heq)
      have hlen : η'.1.length = ξ'.1.length := η'.2.trans ξ'.2.symm
      rcases mem_gasketCell_inter_exists_vertices hq hlen hne hu'₁.2 hu'₂.2 with
        ⟨_, l, _, hu'_η, _⟩
      have hinv : wordGasketInv q η'.1 u'.snd = q l := by
        rw [hu'_η, wordGasketInv_wordGasketMap]
      have ht : wordGasketInv p ω'.1 u'.fst ∈ sierpinskiGasket p :=
        wordGasketInv_mem_sierpinskiGasket_of_mem_gasketCell hu'₁.1
      rw [prodWordInv_apply, hinv]
      exact mkPlaneProd_vertex_right_mem_prodBoundary p q ht l
    have hm₁ : prodWordInv p q ω.1 η.1 u ∈ prodBoundary p q := by
      by_cases hωτ : ω = τ
      · have hηξ : η ≠ ξ := fun heq ↦ hpair (Prod.ext hωτ heq)
        exact hinv_bd_snd hηξ hu₁ (hωτ ▸ hu₂)
      · exact hinv_bd hωτ hu₁ ⟨hu₂.1, hu₁.2⟩
    have hm₂ : prodWordInv p q τ.1 ξ.1 u ∈ prodBoundary p q := by
      by_cases hωτ : ω = τ
      · have hηξ : η ≠ ξ := fun heq ↦ hpair (Prod.ext hωτ heq)
        exact hinv_bd_snd hηξ.symm hu₂ (hωτ ▸ hu₁)
      · exact hinv_bd (Ne.symm hωτ) hu₂ ⟨hu₁.1, hu₂.2⟩
    rw [hg_bd _ hm₁, hg_bd _ hm₂, mul_zero, mul_zero]

/-- On every level-$N$ cell `prodCell p q ω.1 η.1`, when `g` vanishes on
`Papers.arxiv_2206_01920.prodBoundary p q` and `h` satisfies
`Papers.arxiv_2206_01920.IsOverlapJoined`, `Papers.arxiv_2206_01920.rbProdOp` evaluates to the
`(ω, η)` local branch. -/
theorem rbProdOp_eq_branch {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ} (hp : IsEquilateralTriangle p ℓ₁)
    (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hoj : IsOverlapJoined p q N h) {g : PlaneProd → ℝ} (hg_bd : ∀ u ∈ prodBoundary p q, g u = 0)
    {ω η : WordN N} {u : PlaneProd} (hu : u ∈ prodCell p q ω.1 η.1) :
    rbProdOp p q N α h g u =
      fifVerticalMap (α ω η) (h ω η) (prodWordInv p q ω.1 η.1 u)
        (g (prodWordInv p q ω.1 η.1 u)) :=
  Set.piecewiseCover_of_mem
    (S := fun pair : WordN N × WordN N ↦ prodCell p q pair.1.1 pair.2.1)
    (g := fun pair v ↦ fifVerticalMap (α pair.1 pair.2) (h pair.1 pair.2)
      (prodWordInv p q pair.1.1 pair.2.1 v) (g (prodWordInv p q pair.1.1 pair.2.1 v)))
    (fun _ _ _ hv₁ hv₂ ↦
      rbProdOp_branch_overlap_of_const_alpha hp hq hoj
        (mul_eq_mul_on_prodCell_overlap_of_boundary_zero hp hq hg_bd) hv₁ hv₂)
    (i := (ω, η)) hu

/-- Evaluation of `Papers.arxiv_2206_01920.rbProdOp` at a contracted point
$(L_{\boldsymbol{\omega}}(u_1), K_{\boldsymbol{\eta}}(u_2))$ for $u \in SG(p) \times SG(q)$. -/
theorem rbProdOp_prodWordMap_eq {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {α h : WordN N → WordN N → PlaneProd → ℝ} (hoj : IsOverlapJoined p q N h)
    {g : PlaneProd → ℝ} (hg_bd : ∀ u ∈ prodBoundary p q, g u = 0) (ω η : WordN N) {u : PlaneProd}
    (hu : u ∈ sierpinskiProd p q) :
    rbProdOp p q N α h g (prodWordMap p q ω.1 η.1 u) = α ω η u * g u + h ω η u := by
  rw [rbProdOp_eq_branch hp hq hoj hg_bd (prodCell_mem_of_prodWordMap hu), prodWordInv_prodWordMap,
    fifVerticalMap_apply]

/-- Continuity of `Papers.arxiv_2206_01920.rbProdOp p q N α h g` on `sierpinskiProd p q` when
all branches $\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}$,
$h_{\boldsymbol{\omega}\boldsymbol{\eta}}$, and $g$ are continuous on `sierpinskiProd p q`, $g$
vanishes on `prodBoundary p q`, and $h$ is overlap-joined. -/
theorem continuousOn_rbProdOp {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hα : ∀ ω η : WordN N, ContinuousOn (α ω η) (sierpinskiProd p q))
    (hh : ∀ ω η : WordN N, ContinuousOn (h ω η) (sierpinskiProd p q))
    (hoj : IsOverlapJoined p q N h) {g : PlaneProd → ℝ}
    (hg_cont : ContinuousOn g (sierpinskiProd p q)) (hg_bd : ∀ u ∈ prodBoundary p q, g u = 0) :
    ContinuousOn (rbProdOp p q N α h g) (sierpinskiProd p q) := by
  have hcov : sierpinskiProd p q =
      ⋃ pair : WordN N × WordN N, prodCell p q pair.1.1 pair.2.1 := by
    rw [sierpinskiProd_eq_iUnion_prodCell p q N]
    ext u
    simp
  rw [hcov]
  refine (Set.continuousOn_piecewiseCover_iUnion
    (S := fun pair : WordN N × WordN N ↦ prodCell p q pair.1.1 pair.2.1)
    (g := fun pair v ↦ fifVerticalMap (α pair.1 pair.2) (h pair.1 pair.2)
      (prodWordInv p q pair.1.1 pair.2.1 v) (g (prodWordInv p q pair.1.1 pair.2.1 v)))
    (f₀ := g)
    (fun pair ↦ isClosed_prodCell p q pair.1.1 pair.2.1)
    (fun _ _ _ hv₁ hv₂ ↦
      rbProdOp_branch_overlap_of_const_alpha hp hq hoj
        (mul_eq_mul_on_prodCell_overlap_of_boundary_zero hp hq hg_bd) hv₁ hv₂)
    fun (pair : WordN N × WordN N) ↦ ?_).congr (fun _ _ ↦ rfl)
  have hmaps : MapsTo (prodWordInv p q pair.1.1 pair.2.1)
      (prodCell p q pair.1.1 pair.2.1) (sierpinskiProd p q) :=
    fun _ hv ↦ prodWordInv_mem_sierpinskiProd_of_mem_prodCell hv
  have hinv_cont : ContinuousOn (prodWordInv p q pair.1.1 pair.2.1)
      (prodCell p q pair.1.1 pair.2.1) :=
    (continuous_prodWordInv p q pair.1.1 pair.2.1).continuousOn
  exact (((hα pair.1 pair.2).comp hinv_cont hmaps).mul (hg_cont.comp hinv_cont hmaps)).add
    ((hh pair.1 pair.2).comp hinv_cont hmaps)

/-- Preservation of stage-$N$ interpolation values under `Papers.arxiv_2206_01920.rbProdOp`. -/
theorem rbProdOp_stageVertices {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {g : PlaneProd → ℝ}
    (hg_bd : ∀ u ∈ prodBoundary p q, g u = 0) {y : PlaneProd} (hy : y ∈ stageVertices p q N) :
    rbProdOp p q N α h g y = z y := by
  rcases mem_stageVertices_iff.mp hy with ⟨ω, η, i, j, rfl⟩
  have hij_mem : mkPlaneProd (p i) (q j) ∈ sierpinskiProd p q :=
    ⟨vertex_mem_sierpinskiGasket p i, vertex_mem_sierpinskiGasket q j⟩
  have hbd_mem : mkPlaneProd (p i) (q j) ∈ prodBoundary p q :=
    mkPlaneProd_vertex_left_mem_prodBoundary p q i (vertex_mem_sierpinskiGasket q j)
  have hprod : mkPlaneProd (wordGasketMap p ω.1 (p i)) (wordGasketMap q η.1 (q j)) =
      prodWordMap p q ω.1 η.1 (mkPlaneProd (p i) (q j)) := rfl
  rw [hprod, rbProdOp_prodWordMap_eq hp hq hadm.isOverlapJoined hg_bd ω η hij_mem, hg_bd _ hbd_mem,
    mul_zero, zero_add]
  exact hadm.h_vertex_eq ω η i j

/-- Preservation of outer-boundary vanishing under `Papers.arxiv_2206_01920.rbProdOp`. -/
theorem rbProdOp_prodBoundary {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {g : PlaneProd → ℝ}
    (hg_bd : ∀ u ∈ prodBoundary p q, g u = 0) {u : PlaneProd} (hu : u ∈ prodBoundary p q) :
    rbProdOp p q N α h g u = 0 := by
  rcases hu.2 with ⟨i, hfst⟩ | ⟨j, hsnd⟩
  · let ω : WordN N := ⟨List.replicate N i, List.length_replicate⟩
    have hu2 : u.snd ∈ sierpinskiGasket q := hu.1.2
    rw [sierpinskiGasket_eq_iUnion_wordN q N] at hu2
    rcases mem_iUnion.mp hu2 with ⟨η, hη⟩
    have hu_cell : u ∈ prodCell p q ω.1 η.1 := by
      refine ⟨?_, hη⟩
      rw [hfst]
      exact (mem_gasketCell_vertex_iff hp ω i).mpr rfl
    rw [rbProdOp_eq_branch hp hq hadm.isOverlapJoined hg_bd hu_cell, fifVerticalMap_apply]
    have hinv_fst : wordGasketInv p ω.1 u.fst = p i := by
      calc wordGasketInv p ω.1 u.fst
          = wordGasketInv p ω.1 (p i) := by rw [hfst]
        _ = wordGasketInv p ω.1 (wordGasketMap p ω.1 (p i)) := by
            rw [wordGasketMap_replicate_self p N i]
        _ = p i := wordGasketInv_wordGasketMap p ω.1 (p i)
    have hinv_snd : wordGasketInv q η.1 u.snd ∈ sierpinskiGasket q :=
      wordGasketInv_mem_sierpinskiGasket_of_mem_gasketCell hη
    have hinv_bd : prodWordInv p q ω.1 η.1 u ∈ prodBoundary p q := by
      rw [prodWordInv_apply, hinv_fst]
      exact mkPlaneProd_vertex_left_mem_prodBoundary p q i hinv_snd
    rw [hg_bd _ hinv_bd, mul_zero, zero_add, prodWordInv_apply, hinv_fst]
    exact hadm.h_boundary_fst i η hinv_snd
  · let η : WordN N := ⟨List.replicate N j, List.length_replicate⟩
    have hu1 : u.fst ∈ sierpinskiGasket p := hu.1.1
    rw [sierpinskiGasket_eq_iUnion_wordN p N] at hu1
    rcases mem_iUnion.mp hu1 with ⟨ω, hω⟩
    have hu_cell : u ∈ prodCell p q ω.1 η.1 := by
      refine ⟨hω, ?_⟩
      rw [hsnd]
      exact (mem_gasketCell_vertex_iff hq η j).mpr rfl
    rw [rbProdOp_eq_branch hp hq hadm.isOverlapJoined hg_bd hu_cell, fifVerticalMap_apply]
    have hinv_snd : wordGasketInv q η.1 u.snd = q j := by
      calc wordGasketInv q η.1 u.snd
          = wordGasketInv q η.1 (q j) := by rw [hsnd]
        _ = wordGasketInv q η.1 (wordGasketMap q η.1 (q j)) := by
            rw [wordGasketMap_replicate_self q N j]
        _ = q j := wordGasketInv_wordGasketMap q η.1 (q j)
    have hinv_fst : wordGasketInv p ω.1 u.fst ∈ sierpinskiGasket p :=
      wordGasketInv_mem_sierpinskiGasket_of_mem_gasketCell hω
    have hinv_bd : prodWordInv p q ω.1 η.1 u ∈ prodBoundary p q := by
      rw [prodWordInv_apply, hinv_snd]
      exact mkPlaneProd_vertex_right_mem_prodBoundary p q hinv_fst j
    rw [hg_bd _ hinv_bd, mul_zero, zero_add, prodWordInv_apply, hinv_snd]
    exact hadm.h_boundary_snd ω j hinv_fst

/-- Pointwise supremum-norm contraction bound for `Papers.arxiv_2206_01920.rbProdOp` on
$SG(p) \times SG(q)$. -/
theorem abs_rbProdOp_sub_le {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hα : ∀ ω η : WordN N, ContinuousOn (α ω η) (sierpinskiProd p q))
    (hoj : IsOverlapJoined p q N h) {g₁ g₂ : PlaneProd → ℝ}
    (hg₁_bd : ∀ u ∈ prodBoundary p q, g₁ u = 0)
    (hg₂_bd : ∀ u ∈ prodBoundary p q, g₂ u = 0)
    (hbdd : BddAbove ((fun v ↦ |g₁ v - g₂ v|) '' sierpinskiProd p q))
    {u : PlaneProd} (hu : u ∈ sierpinskiProd p q) :
    |rbProdOp p q N α h g₁ u - rbProdOp p q N α h g₂ u| ≤
      fifMaxScale p q N α * sSup ((fun v ↦ |g₁ v - g₂ v|) '' sierpinskiProd p q) := by
  rw [sierpinskiProd_eq_iUnion_prodCell p q N] at hu
  rcases mem_iUnion.mp hu with ⟨ω, hu'⟩
  rcases mem_iUnion.mp hu' with ⟨η, hu_cell⟩
  rw [rbProdOp_eq_branch hp hq hoj hg₁_bd hu_cell,
    rbProdOp_eq_branch hp hq hoj hg₂_bd hu_cell,
    fifVerticalMap_apply, fifVerticalMap_apply]
  have hinv_mem : prodWordInv p q ω.1 η.1 u ∈ sierpinskiProd p q :=
    prodWordInv_mem_sierpinskiProd_of_mem_prodCell hu_cell
  have hsub :
      (α ω η (prodWordInv p q ω.1 η.1 u) * g₁ (prodWordInv p q ω.1 η.1 u) +
          h ω η (prodWordInv p q ω.1 η.1 u)) -
        (α ω η (prodWordInv p q ω.1 η.1 u) * g₂ (prodWordInv p q ω.1 η.1 u) +
          h ω η (prodWordInv p q ω.1 η.1 u)) =
        α ω η (prodWordInv p q ω.1 η.1 u) *
          (g₁ (prodWordInv p q ω.1 η.1 u) - g₂ (prodWordInv p q ω.1 η.1 u)) := by
    ring
  rw [hsub, abs_mul]
  exact mul_le_mul (abs_le_fifMaxScale (hα ω η) hinv_mem)
    (le_csSup hbdd ⟨prodWordInv p q ω.1 η.1 u, hinv_mem, rfl⟩) (abs_nonneg _)
    (fifMaxScale_nonneg p q N α)

/-- Constant-scaling branch evaluation: when $\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}$ is
independent of $(\boldsymbol{\omega}, \boldsymbol{\eta})$ and constant on $SG(p) \times SG(q)$,
matching boundary values of $g$ along opposite edges ($g(p_i, s) = g(p_j, s)$ and
$g(t, q_i) = g(t, q_j)$) together with `Papers.arxiv_2206_01920.IsOverlapJoined` suffices for
`rbProdOp` branches to agree on all cell overlaps. -/
theorem rbProdOp_eq_branch_of_const_alpha {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {α₀ : ℝ} {h : WordN N → WordN N → PlaneProd → ℝ} (hoj : IsOverlapJoined p q N h)
    {g : PlaneProd → ℝ}
    (hg_fst : ∀ (i j : Fin 3), ∀ s ∈ sierpinskiGasket q,
      g (mkPlaneProd (p i) s) = g (mkPlaneProd (p j) s))
    (hg_snd : ∀ (k l : Fin 3), ∀ t ∈ sierpinskiGasket p,
      g (mkPlaneProd t (q k)) = g (mkPlaneProd t (q l)))
    {ω η : WordN N} {u : PlaneProd} (hu : u ∈ prodCell p q ω.1 η.1) :
    rbProdOp p q N (fun _ _ _ ↦ α₀) h g u =
      fifVerticalMap (fun _ ↦ α₀) (h ω η) (prodWordInv p q ω.1 η.1 u)
        (g (prodWordInv p q ω.1 η.1 u)) := by
  have hover_g : ∀ (pair₁ pair₂ : WordN N × WordN N) (v : PlaneProd),
      v ∈ prodCell p q pair₁.1.1 pair₁.2.1 → v ∈ prodCell p q pair₂.1.1 pair₂.2.1 →
      α₀ * g (prodWordInv p q pair₁.1.1 pair₁.2.1 v) =
        α₀ * g (prodWordInv p q pair₂.1.1 pair₂.2.1 v) := by
    rintro ⟨ω₁, η₁⟩ ⟨τ₁, ξ₁⟩ v hv₁ hv₂
    congr 1
    have hfst : ∀ (ω' τ' η' : WordN N) {v' : PlaneProd},
        v' ∈ prodCell p q ω'.1 η'.1 → v' ∈ prodCell p q τ'.1 η'.1 →
        g (prodWordInv p q ω'.1 η'.1 v') = g (prodWordInv p q τ'.1 η'.1 v') := by
      intro ω' τ' η' v' hv'₁ hv'₂
      by_cases hωτ : ω' = τ'
      · subst hωτ; rfl
      · rcases mem_gasketCell_inter_exists_vertices hp (ω'.2.trans τ'.2.symm)
            (fun heq ↦ hωτ (Subtype.ext heq)) hv'₁.1 hv'₂.1 with ⟨i, j, _, hv'_ω, hv'_τ⟩
        rw [prodWordInv_apply, prodWordInv_apply,
          show wordGasketInv p ω'.1 v'.fst = p j by rw [hv'_ω, wordGasketInv_wordGasketMap],
          show wordGasketInv p τ'.1 v'.fst = p i by rw [hv'_τ, wordGasketInv_wordGasketMap]]
        exact hg_fst j i _ (wordGasketInv_mem_sierpinskiGasket_of_mem_gasketCell hv'₁.2)
    have hsnd : ∀ (ω' η' ξ' : WordN N) {v' : PlaneProd},
        v' ∈ prodCell p q ω'.1 η'.1 → v' ∈ prodCell p q ω'.1 ξ'.1 →
        g (prodWordInv p q ω'.1 η'.1 v') = g (prodWordInv p q ω'.1 ξ'.1 v') := by
      intro ω' η' ξ' v' hv'₁ hv'₂
      by_cases hηξ : η' = ξ'
      · subst hηξ; rfl
      · rcases mem_gasketCell_inter_exists_vertices hq (η'.2.trans ξ'.2.symm)
            (fun heq ↦ hηξ (Subtype.ext heq)) hv'₁.2 hv'₂.2 with ⟨k, l, _, hv'_η, hv'_ξ⟩
        rw [prodWordInv_apply, prodWordInv_apply,
          show wordGasketInv q η'.1 v'.snd = q l by rw [hv'_η, wordGasketInv_wordGasketMap],
          show wordGasketInv q ξ'.1 v'.snd = q k by rw [hv'_ξ, wordGasketInv_wordGasketMap]]
        exact hg_snd l k _ (wordGasketInv_mem_sierpinskiGasket_of_mem_gasketCell hv'₁.1)
    exact (hfst ω₁ τ₁ η₁ hv₁ ⟨hv₂.1, hv₁.2⟩).trans (hsnd τ₁ η₁ ξ₁ ⟨hv₂.1, hv₁.2⟩ hv₂)
  exact Set.piecewiseCover_of_mem
    (S := fun pair : WordN N × WordN N ↦ prodCell p q pair.1.1 pair.2.1)
    (g := fun pair v ↦ fifVerticalMap (fun _ ↦ α₀) (h pair.1 pair.2)
      (prodWordInv p q pair.1.1 pair.2.1 v) (g (prodWordInv p q pair.1.1 pair.2.1 v)))
    (fun _ _ _ hv₁ hv₂ ↦
      rbProdOp_branch_overlap_of_const_alpha (α := fun _ _ _ ↦ α₀) hp hq hoj hover_g hv₁ hv₂)
    (i := (ω, η)) hu

/-- Continuity of `Papers.arxiv_2206_01920.rbProdOp` on $SG(p) \times SG(q)$ for a constant
scaling factor $\alpha_0$ when $h$ is continuous and overlap-joined and $g$ is continuous with
edge-invariant boundary values ($g(p_i, s) = g(p_j, s)$ and $g(t, q_k) = g(t, q_l)$). -/
theorem continuousOn_rbProdOp_of_const_alpha {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {α₀ : ℝ} {h : WordN N → WordN N → PlaneProd → ℝ}
    (hh : ∀ ω η : WordN N, ContinuousOn (h ω η) (sierpinskiProd p q))
    (hoj : IsOverlapJoined p q N h) {g : PlaneProd → ℝ}
    (hg_cont : ContinuousOn g (sierpinskiProd p q))
    (hg_fst : ∀ (i j : Fin 3), ∀ s ∈ sierpinskiGasket q,
      g (mkPlaneProd (p i) s) = g (mkPlaneProd (p j) s))
    (hg_snd : ∀ (k l : Fin 3), ∀ t ∈ sierpinskiGasket p,
      g (mkPlaneProd t (q k)) = g (mkPlaneProd t (q l))) :
    ContinuousOn (rbProdOp p q N (fun _ _ _ ↦ α₀) h g) (sierpinskiProd p q) := by
  have hover : ∀ ⦃pair₁ pair₂ : WordN N × WordN N⦄ ⦃v : PlaneProd⦄,
      v ∈ prodCell p q pair₁.1.1 pair₁.2.1 → v ∈ prodCell p q pair₂.1.1 pair₂.2.1 →
      fifVerticalMap (fun _ ↦ α₀) (h pair₁.1 pair₁.2)
          (prodWordInv p q pair₁.1.1 pair₁.2.1 v)
          (g (prodWordInv p q pair₁.1.1 pair₁.2.1 v)) =
        fifVerticalMap (fun _ ↦ α₀) (h pair₂.1 pair₂.2)
          (prodWordInv p q pair₂.1.1 pair₂.2.1 v)
          (g (prodWordInv p q pair₂.1.1 pair₂.2.1 v)) := by
    intro pair₁ pair₂ v hv₁ hv₂
    have h₁ := rbProdOp_eq_branch_of_const_alpha (α₀ := α₀) hp hq hoj hg_fst hg_snd hv₁
    have h₂ := rbProdOp_eq_branch_of_const_alpha (α₀ := α₀) hp hq hoj hg_fst hg_snd hv₂
    exact h₁.symm.trans h₂
  have hcov : sierpinskiProd p q =
      ⋃ pair : WordN N × WordN N, prodCell p q pair.1.1 pair.2.1 := by
    rw [sierpinskiProd_eq_iUnion_prodCell p q N]
    ext u
    simp
  rw [hcov]
  refine (Set.continuousOn_piecewiseCover_iUnion
    (S := fun pair : WordN N × WordN N ↦ prodCell p q pair.1.1 pair.2.1)
    (g := fun pair v ↦ fifVerticalMap (fun _ ↦ α₀) (h pair.1 pair.2)
      (prodWordInv p q pair.1.1 pair.2.1 v) (g (prodWordInv p q pair.1.1 pair.2.1 v)))
    (f₀ := g)
    (fun pair ↦ isClosed_prodCell p q pair.1.1 pair.2.1) hover
    fun (pair : WordN N × WordN N) ↦ ?_).congr (fun _ _ ↦ rfl)
  have hmaps : MapsTo (prodWordInv p q pair.1.1 pair.2.1)
      (prodCell p q pair.1.1 pair.2.1) (sierpinskiProd p q) :=
    fun _ hv ↦ prodWordInv_mem_sierpinskiProd_of_mem_prodCell hv
  have hinv_cont : ContinuousOn (prodWordInv p q pair.1.1 pair.2.1)
      (prodCell p q pair.1.1 pair.2.1) :=
    (continuous_prodWordInv p q pair.1.1 pair.2.1).continuousOn
  exact (continuousOn_const.mul (hg_cont.comp hinv_cont hmaps)).add
    ((hh pair.1 pair.2).comp hinv_cont hmaps)

private noncomputable def fifSpace (p q : Fin 3 → Plane) (N : ℕ) (z : PlaneProd → ℝ) :
    Set (sierpinskiProd p q →ᵇ ℝ) :=
  {g : sierpinskiProd p q →ᵇ ℝ |
    (∀ y : sierpinskiProd p q, y.1 ∈ stageVertices p q N → g y = z y.1) ∧
    (∀ u : sierpinskiProd p q, u.1 ∈ prodBoundary p q → g u = 0)}

private lemma isClosed_fifSpace (p q : Fin 3 → Plane) (N : ℕ) (z : PlaneProd → ℝ) :
    IsClosed (fifSpace p q N z) := by
  have hEq : fifSpace p q N z =
      (⋂ y ∈ {v : sierpinskiProd p q | v.1 ∈ stageVertices p q N},
        {g : sierpinskiProd p q →ᵇ ℝ | g y = z y.1}) ∩
      (⋂ u ∈ {v : sierpinskiProd p q | v.1 ∈ prodBoundary p q},
        {g : sierpinskiProd p q →ᵇ ℝ | g u = 0}) := by
    ext g
    simp only [fifSpace, mem_inter_iff, mem_iInter, mem_ofPred_eq, Subtype.forall]
  rw [hEq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_biInter fun y _ ↦
      isClosed_eq (BoundedContinuousFunction.lipschitz_eval_const y).continuous continuous_const
  · exact isClosed_biInter fun u _ ↦
      isClosed_eq (BoundedContinuousFunction.lipschitz_eval_const u).continuous continuous_const

private noncomputable def fifSpaceExtend (p q : Fin 3 → Plane) {N : ℕ} {z : PlaneProd → ℝ}
    (g : fifSpace p q N z) (u : PlaneProd) : ℝ := by
  classical exact if hu : u ∈ sierpinskiProd p q then g.1 ⟨u, hu⟩ else 0

private lemma fifSpaceExtend_of_mem {p q : Fin 3 → Plane} {N : ℕ} {z : PlaneProd → ℝ}
    (g : fifSpace p q N z) {u : PlaneProd} (hu : u ∈ sierpinskiProd p q) :
    fifSpaceExtend p q g u = g.1 ⟨u, hu⟩ := by
  classical simp [fifSpaceExtend, hu]

private lemma continuousOn_fifSpaceExtend {p q : Fin 3 → Plane} {N : ℕ} {z : PlaneProd → ℝ}
    (g : fifSpace p q N z) : ContinuousOn (fifSpaceExtend p q g) (sierpinskiProd p q) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (sierpinskiProd p q).domRestrict (fifSpaceExtend p q g) = fun u ↦ g.1 u :=
    funext fun u ↦ fifSpaceExtend_of_mem g u.2
  exact heq ▸ g.1.continuous

private lemma fifSpaceExtend_bd {p q : Fin 3 → Plane} {N : ℕ} {z : PlaneProd → ℝ}
    (g : fifSpace p q N z) {u : PlaneProd} (hu : u ∈ prodBoundary p q) :
    fifSpaceExtend p q g u = 0 := by
  have hu_mem : u ∈ sierpinskiProd p q := prodBoundary_subset_sierpinskiProd p q hu
  rw [fifSpaceExtend_of_mem g hu_mem]
  exact g.2.2 ⟨u, hu_mem⟩ hu

private noncomputable def fifSpaceMap {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) (g : fifSpace p q N z) : fifSpace p q N z :=
  let : CompactSpace (sierpinskiProd p q) := isCompact_iff_compactSpace.mp
    (isCompact_sierpinskiProd p q)
  ⟨BoundedContinuousFunction.mkOfCompact
    ⟨fun u : sierpinskiProd p q ↦ rbProdOp p q N α h (fifSpaceExtend p q g) u.1,
      (continuousOn_rbProdOp hp hq hadm.continuousOn_alpha hadm.continuousOn_h
        hadm.isOverlapJoined (continuousOn_fifSpaceExtend g)
        (fun _ hu ↦ fifSpaceExtend_bd g hu)).domRestrict⟩,
    ⟨fun _ hy ↦ rbProdOp_stageVertices hp hq hadm (fun _ hu ↦ fifSpaceExtend_bd g hu) hy,
     fun _ hu ↦ rbProdOp_prodBoundary hp hq hadm (fun _ hv ↦ fifSpaceExtend_bd g hv) hu⟩⟩

private lemma fifSpaceContract {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) :
    ContractingWith (⟨fifMaxScale p q N α, fifMaxScale_nonneg p q N α⟩ : NNReal)
      (fifSpaceMap hp hq hadm) := by
  refine ⟨Subtype.mk_lt_mk.mpr hadm.fifMaxScale_lt_one,
    LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  refine (BoundedContinuousFunction.dist_le (mul_nonneg (fifMaxScale_nonneg p q N α)
    dist_nonneg)).mpr fun u ↦ ?_
  have hcomp : IsCompact ((fun v ↦ |fifSpaceExtend p q g₁ v - fifSpaceExtend p q g₂ v|) ''
      sierpinskiProd p q) :=
    (isCompact_sierpinskiProd p q).image_of_continuousOn
      (continuous_abs.comp_continuousOn
        ((continuousOn_fifSpaceExtend g₁).sub (continuousOn_fifSpaceExtend g₂)))
  have hsup_le :
      sSup ((fun v ↦ |fifSpaceExtend p q g₁ v - fifSpaceExtend p q g₂ v|) '' sierpinskiProd p q) ≤
        dist g₁.1 g₂.1 := by
    refine csSup_le ((sierpinskiProd_nonempty p q).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [fifSpaceExtend_of_mem g₁ hv, fifSpaceExtend_of_mem g₂ hv, ← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist (⟨v, hv⟩ : sierpinskiProd p q)
  have hbound := abs_rbProdOp_sub_le hp hq hadm.continuousOn_alpha hadm.isOverlapJoined
    (fun _ hw ↦ fifSpaceExtend_bd g₁ hw) (fun _ hw ↦ fifSpaceExtend_bd g₂ hw) hcomp.bddAbove u.2
  rw [Real.dist_eq]
  exact hbound.trans (mul_le_mul_of_nonneg_left hsup_le (fifMaxScale_nonneg p q N α))

private noncomputable def fifFixedPoint {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) : fifSpace p q N z :=
  let : CompleteSpace (fifSpace p q N z) := (isClosed_fifSpace p q N z).completeSpace_coe
  let : Nonempty (fifSpace p q N z) := by
    let : CompactSpace (sierpinskiProd p q) := isCompact_iff_compactSpace.mp
      (isCompact_sierpinskiProd p q)
    obtain ⟨g₀, hg₀_cont, hg₀_bd, hg₀_vert⟩ :=
      exists_continuousOn_interp_of_z_boundary_zero p q N
        (fun _ hyV hyB ↦ hadm.z_eq_zero_of_mem_prodBoundary hp hq hyV hyB)
    exact ⟨⟨BoundedContinuousFunction.mkOfCompact
        ⟨fun u : sierpinskiProd p q ↦ g₀ u.1, hg₀_cont.continuousOn.domRestrict⟩,
      ⟨fun y hy ↦ hg₀_vert y.1 hy, fun u hu ↦ hg₀_bd u.1 hu⟩⟩⟩
  ContractingWith.fixedPoint (fifSpaceMap hp hq hadm) (fifSpaceContract hp hq hadm)

/-- The unique continuous fractal interpolation function $f : SG(p) \times SG(q) \to \mathbb{R}$
(extended by $0$ outside $SG(p) \times SG(q)$) associated with an admissible parameter tuple
$(p, q, N, z, \alpha, h)$. -/
@[no_expose] noncomputable def prodFIF {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) (u : PlaneProd) : ℝ :=
  fifSpaceExtend p q (fifFixedPoint hp hq hadm) u

/-- The fractal interpolation function `Papers.arxiv_2206_01920.prodFIF hp hq hadm` is continuous
on `sierpinskiProd p q`. -/
theorem continuousOn_prodFIF {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) :
    ContinuousOn (prodFIF hp hq hadm) (sierpinskiProd p q) := by
  unfold prodFIF
  exact continuousOn_fifSpaceExtend (fifFixedPoint hp hq hadm)

/-- Interpolation property: `prodFIF hp hq hadm y = z y` for every stage-$N$ vertex
$y \in V_N$. -/
theorem prodFIF_stageVertices {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {y : PlaneProd} (hy : y ∈ stageVertices p q N) :
    prodFIF hp hq hadm y = z y := by
  have hy_mem := stageVertices_subset_sierpinskiProd p q N hy
  unfold prodFIF
  rw [fifSpaceExtend_of_mem _ hy_mem]
  exact (fifFixedPoint hp hq hadm).2.1 ⟨y, hy_mem⟩ hy

/-- Boundary vanishing: `prodFIF hp hq hadm u = 0` for every $u \in \partial(SG(p) \times
SG(q))$. -/
theorem prodFIF_prodBoundary {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {u : PlaneProd} (hu : u ∈ prodBoundary p q) :
    prodFIF hp hq hadm u = 0 := by
  unfold prodFIF
  exact fifSpaceExtend_bd (fifFixedPoint hp hq hadm) hu

/-- Left outer-slice boundary vanishing: `prodFIF hp hq hadm (mkPlaneProd (p i) s) = 0` for
$s \in SG(q)$. -/
theorem prodFIF_vertex_fst {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) (i : Fin 3) {s : Plane}
    (hs : s ∈ sierpinskiGasket q) :
    prodFIF hp hq hadm (mkPlaneProd (p i) s) = 0 :=
  prodFIF_prodBoundary hp hq hadm (mkPlaneProd_vertex_left_mem_prodBoundary p q i hs)

/-- Right outer-slice boundary vanishing: `prodFIF hp hq hadm (mkPlaneProd t (q j)) = 0` for
$t \in SG(p)$. -/
theorem prodFIF_vertex_snd {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {t : Plane} (ht : t ∈ sierpinskiGasket p)
    (j : Fin 3) :
    prodFIF hp hq hadm (mkPlaneProd t (q j)) = 0 :=
  prodFIF_prodBoundary hp hq hadm (mkPlaneProd_vertex_right_mem_prodBoundary p q ht j)

/-- Read–Bajraktarević fixed-point identity for `Papers.arxiv_2206_01920.prodFIF` on
`sierpinskiProd p q`. -/
theorem rbProdOp_prodFIF_eq {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {u : PlaneProd} (hu : u ∈ sierpinskiProd p q) :
    rbProdOp p q N α h (prodFIF hp hq hadm) u = prodFIF hp hq hadm u := by
  let : CompleteSpace (fifSpace p q N z) := (isClosed_fifSpace p q N z).completeSpace_coe
  let : Nonempty (fifSpace p q N z) := ⟨fifFixedPoint hp hq hadm⟩
  have hpt : fifSpaceMap hp hq hadm (fifFixedPoint hp hq hadm) = fifFixedPoint hp hq hadm :=
    ContractingWith.fixedPoint_isFixedPt (fifSpaceContract hp hq hadm)
  have hval := congr_arg (fun g : fifSpace p q N z ↦ g.1 ⟨u, hu⟩) hpt
  change rbProdOp p q N α h (fifSpaceExtend p q (fifFixedPoint hp hq hadm)) u =
    (fifFixedPoint hp hq hadm).1 ⟨u, hu⟩ at hval
  have heq : prodFIF hp hq hadm = fifSpaceExtend p q (fifFixedPoint hp hq hadm) := by
    unfold prodFIF; rfl
  rw [heq]
  simpa only [fifSpaceExtend_of_mem _ hu] using hval

/-- Forward functional equation $f(L_{\boldsymbol{\omega}}(t), K_{\boldsymbol{\eta}}(s)) =
\alpha_{\boldsymbol{\omega}\boldsymbol{\eta}}(t, s) f(t, s) +
h_{\boldsymbol{\omega}\boldsymbol{\eta}}(t, s)$ on $SG(p) \times SG(q)$. -/
theorem prodFIF_prodWordMap_eq {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) (ω η : WordN N) {u : PlaneProd}
    (hu : u ∈ sierpinskiProd p q) :
    prodFIF hp hq hadm (prodWordMap p q ω.1 η.1 u) =
      α ω η u * prodFIF hp hq hadm u + h ω η u := by
  have hmem : prodWordMap p q ω.1 η.1 u ∈ sierpinskiProd p q :=
    prodCell_subset_sierpinskiProd p q ω.1 η.1 (prodCell_mem_of_prodWordMap hu)
  rw [← rbProdOp_prodFIF_eq hp hq hadm hmem]
  exact rbProdOp_prodWordMap_eq hp hq hadm.isOverlapJoined
    (fun _ hv ↦ prodFIF_prodBoundary hp hq hadm hv) ω η hu

/-- Cell-wise Read–Bajraktarević functional equation for `Papers.arxiv_2206_01920.prodFIF` on
every level-$N$ product cell $L_{\boldsymbol{\omega}}(SG(p)) \times K_{\boldsymbol{\eta}}(SG(q))$.
-/
theorem prodFIF_eq_on_prodCell {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {ω η : WordN N} {u : PlaneProd}
    (hu : u ∈ prodCell p q ω.1 η.1) :
    prodFIF hp hq hadm u =
      fifVerticalMap (α ω η) (h ω η) (prodWordInv p q ω.1 η.1 u)
        (prodFIF hp hq hadm (prodWordInv p q ω.1 η.1 u)) := by
  have hu_mem : u ∈ sierpinskiProd p q := prodCell_subset_sierpinskiProd p q ω.1 η.1 hu
  rw [← rbProdOp_prodFIF_eq hp hq hadm hu_mem]
  exact rbProdOp_eq_branch hp hq hadm.isOverlapJoined
    (fun _ hv ↦ prodFIF_prodBoundary hp hq hadm hv) hu

/-- Uniqueness characterization of `Papers.arxiv_2206_01920.prodFIF` on `sierpinskiProd p q`:
any continuous function $g$ on $SG(p) \times SG(q)$ vanishing on $\partial(SG(p) \times SG(q))$
and satisfying $T g = g$ on $SG(p) \times SG(q)$ coincides with `prodFIF hp hq hadm` on
$SG(p) \times SG(q)$. -/
theorem eqOn_prodFIF_iff {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {g : PlaneProd → ℝ}
    (hg_cont : ContinuousOn g (sierpinskiProd p q))
    (hg_bd : ∀ u ∈ prodBoundary p q, g u = 0) :
    EqOn g (prodFIF hp hq hadm) (sierpinskiProd p q) ↔
      EqOn (rbProdOp p q N α h g) g (sierpinskiProd p q) := by
  refine ⟨fun heq u hu ↦ ?_, fun hfix u hu ↦ ?_⟩
  · have heq_ext : ∀ v ∈ sierpinskiProd p q, g v = prodFIF hp hq hadm v := heq
    rw [sierpinskiProd_eq_iUnion_prodCell p q N] at hu
    rcases mem_iUnion.mp hu with ⟨ω, hu'⟩
    rcases mem_iUnion.mp hu' with ⟨η, hu_cell⟩
    rw [rbProdOp_eq_branch hp hq hadm.isOverlapJoined hg_bd hu_cell]
    have hinv_mem : prodWordInv p q ω.1 η.1 u ∈ sierpinskiProd p q :=
      prodWordInv_mem_sierpinskiProd_of_mem_prodCell hu_cell
    rw [heq_ext _ hinv_mem, ← prodFIF_eq_on_prodCell hp hq hadm hu_cell,
      heq_ext _ (prodCell_subset_sierpinskiProd p q ω.1 η.1 hu_cell)]
  · have hcomp : IsCompact ((fun v ↦ |g v - prodFIF hp hq hadm v|) '' sierpinskiProd p q) :=
      (isCompact_sierpinskiProd p q).image_of_continuousOn
        (continuous_abs.comp_continuousOn (hg_cont.sub (continuousOn_prodFIF hp hq hadm)))
    let M : ℝ := sSup ((fun v ↦ |g v - prodFIF hp hq hadm v|) '' sierpinskiProd p q)
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨v₀, hv₀⟩ := sierpinskiProd_nonempty p q
      exact (abs_nonneg _).trans (le_csSup hcomp.bddAbove ⟨v₀, hv₀, rfl⟩)
    have hM_le : M ≤ fifMaxScale p q N α * M := by
      refine csSup_le ((sierpinskiProd_nonempty p q).image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [← hfix hv, ← rbProdOp_prodFIF_eq hp hq hadm hv]
      exact abs_rbProdOp_sub_le hp hq hadm.continuousOn_alpha hadm.isOverlapJoined hg_bd
        (fun _ hw ↦ prodFIF_prodBoundary hp hq hadm hw) hcomp.bddAbove hv
    have hM0 : M = 0 := by
      by_contra hne
      have hpos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hne)
      have hlt : fifMaxScale p q N α * M < 1 * M :=
        mul_lt_mul_of_pos_right hadm.fifMaxScale_lt_one hpos
      linarith
    have hdiff0 : |g u - prodFIF hp hq hadm u| = 0 :=
      le_antisymm ((le_csSup hcomp.bddAbove ⟨u, hu, rfl⟩).trans_eq hM0) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hdiff0)

/-- Supremum norm $\|f\|_\infty = \sup_{u \in SG(p) \times SG(q)} |f(u)|$ of
`Papers.arxiv_2206_01920.prodFIF`. -/
noncomputable def prodFIFSupNorm {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) : ℝ :=
  sSup ((fun u ↦ |prodFIF hp hq hadm u|) '' sierpinskiProd p q)

lemma prodFIFSupNorm_def {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) :
    prodFIFSupNorm hp hq hadm =
      sSup ((fun u ↦ |prodFIF hp hq hadm u|) '' sierpinskiProd p q) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2206_01920.prodFIFSupNorm`. -/
theorem prodFIFSupNorm_nonneg {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) : 0 ≤ prodFIFSupNorm hp hq hadm := by
  have hcomp : IsCompact ((fun u ↦ |prodFIF hp hq hadm u|) '' sierpinskiProd p q) :=
    (isCompact_sierpinskiProd p q).image_of_continuousOn
      (continuous_abs.comp_continuousOn (continuousOn_prodFIF hp hq hadm))
  obtain ⟨u₀, hu₀⟩ := sierpinskiProd_nonempty p q
  exact (abs_nonneg _).trans (le_csSup hcomp.bddAbove ⟨u₀, hu₀, rfl⟩)

/-- Pointwise bound $|f(u)| \le \mathrm{prodFIFSupNorm}$ on $SG(p) \times SG(q)$. -/
theorem abs_prodFIF_le_prodFIFSupNorm {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {u : PlaneProd} (hu : u ∈ sierpinskiProd p q) :
    |prodFIF hp hq hadm u| ≤ prodFIFSupNorm hp hq hadm := by
  have hcomp : IsCompact ((fun v ↦ |prodFIF hp hq hadm v|) '' sierpinskiProd p q) :=
    (isCompact_sierpinskiProd p q).image_of_continuousOn
      (continuous_abs.comp_continuousOn (continuousOn_prodFIF hp hq hadm))
  exact le_csSup hcomp.bddAbove ⟨u, hu, rfl⟩

end ReadBajraktarevicAndFIF

end Papers.arxiv_2206_01920
