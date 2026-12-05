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

public import Papers.arxiv_2206_01920.ReadBajraktarevicFIF

/-!
# Compact Graph Attractor and Join-Up Sharpness for Product Gasket FIFs

This module establishes that the graph of the fractal interpolation function on the product
$SG(p) \times SG(q) \subseteq \mathbb{R}^2 \times \mathbb{R}^2$ is the unique nonempty compact
attractor of the associated skew-product iterated function system, and constructs explicit
counterexamples witnessing the necessity of the vertex-interpolation and full cell-overlap join-up
hypotheses:

1. **Compact graph attractor and Hausdorff iterate convergence**: compactness and nonemptiness of
   $\mathrm{Gr}(f)$ (`Papers.arxiv_2206_01920.isCompact_prodGraph_prodFIF`,
   `Papers.arxiv_2206_01920.prodGraph_prodFIF_nonempty`), Hutchinson invariance
   $\mathcal{W}(\mathrm{Gr}(f)) = \mathrm{Gr}(f)$
   (`Papers.arxiv_2206_01920.fifHutchinsonOp_prodGraph_prodFIF`), Hausdorff convergence of
   iterates $\mathcal{W}^{[n]}(K_0) \to \mathrm{Gr}(f)$
   (`Papers.arxiv_2206_01920.tendsto_hausdorffDist_iterate_fifHutchinsonOp`), and compact
   attractor uniqueness
   (`Papers.arxiv_2206_01920.eq_prodGraph_prodFIF_of_fifHutchinsonOp_eq`).
2. **Hypothesis-sharpness counterexamples**: failure of stage-$1$ vertex interpolation without
   linking $h$ to $z$ (`Papers.arxiv_2206_01920.counterexample_mtconstr1_missing_interp`) and
   insufficiency of $(N - 1)$-prefix join-up at level $N = 2$
   (`Papers.arxiv_2206_01920.counterexample_mtconstr1_prefix_joinup_N2`).

## Main declarations

- `Papers.arxiv_2206_01920.isCompact_prodGraph_prodFIF`,
  `Papers.arxiv_2206_01920.prodGraph_prodFIF_nonempty`,
  `Papers.arxiv_2206_01920.fifHutchinsonOp_prodGraph_prodFIF`,
  `Papers.arxiv_2206_01920.tendsto_hausdorffDist_iterate_fifHutchinsonOp`,
  `Papers.arxiv_2206_01920.eq_prodGraph_prodFIF_of_fifHutchinsonOp_eq`
- `Papers.arxiv_2206_01920.counterexample_mtconstr1_missing_interp`,
  `Papers.arxiv_2206_01920.counterexample_mtconstr1_prefix_joinup_N2`

## Source correspondence

Formalizes the compact graph attractor part of Theorem `MTconstr1` (lines 147–149 and 195–203) and
witnesses the parameter admissibility hypotheses of Section `sec:constr` (lines 136–178) in
`arXiv:2206.01920v1` (`main.tex`):
`isCompact_prodGraph_prodFIF`, `prodGraph_prodFIF_nonempty`, `fifHutchinsonOp_prodGraph_prodFIF`,
`tendsto_hausdorffDist_iterate_fifHutchinsonOp`, `eq_prodGraph_prodFIF_of_fifHutchinsonOp_eq`,
`counterexample_mtconstr1_missing_interp`, and `counterexample_mtconstr1_prefix_joinup_N2`.

## Formalization Notes

In Section `sec:constr` of `arXiv:2206.01920v1` (`main.tex` lines 136–178):
1. Omitting the corner-vertex interpolation condition
   $h_{\boldsymbol{\omega}\boldsymbol{\eta}}(p_i, q_j) =
   z_{(L_{\boldsymbol{\omega}}(p_i), K_{\boldsymbol{\eta}}(q_j))}$ allows $\alpha = 0$, $h = 0$
   with nonzero interior data $z$, whose unique invariant graph is identically zero
   (`counterexample_mtconstr1_missing_interp`).
2. At level $N = 2$, $(N - 1)$-prefix compatibility (`IsPrefixJoined`) does not cover corner
   overlaps such as $L_{01}(p_1) = L_{10}(p_0)$ (`counterexample_mtconstr1_prefix_joinup_N2`),
   motivating full cell-overlap compatibility (`IsOverlapJoined`) in `IsAdmissibleFIFParams`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01920

section GraphAttractor

open Set Filter Metric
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

/-- The graph `prodGraph p q (prodFIF hp hq hadm)` is compact. -/
theorem isCompact_prodGraph_prodFIF {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) :
    IsCompact (prodGraph p q (prodFIF hp hq hadm)) := by
  have hfun : (fun u : PlaneProd ↦ mkAmbient u (prodFIF hp hq hadm u)) =
      (WithLp.toLp 2 : PlaneProd × ℝ → AmbientSpace) ∘
        fun u ↦ (u, prodFIF hp hq hadm u) := by
    ext u
    rw [Function.comp_apply, mkAmbient_def]
  rw [prodGraph_def, hfun]
  exact (isCompact_sierpinskiProd p q).image_of_continuousOn
    ((WithLp.prod_continuous_toLp 2 PlaneProd ℝ).comp_continuousOn
      (continuousOn_id.prodMk (continuousOn_prodFIF hp hq hadm)))

/-- The graph `prodGraph p q (prodFIF hp hq hadm)` is nonempty. -/
theorem prodGraph_prodFIF_nonempty {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) :
    (prodGraph p q (prodFIF hp hq hadm)).Nonempty :=
  (sierpinskiProd_nonempty p q).image _

/-- Graph invariance: $\mathcal{W}(\mathrm{Gr}(f)) = \mathrm{Gr}(f)$ for the fractal
interpolation function $f = \mathrm{prodFIF}\;hp\;hq\;hadm$. -/
theorem fifHutchinsonOp_prodGraph_prodFIF {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) :
    fifHutchinsonOp p q N α h (prodGraph p q (prodFIF hp hq hadm)) =
      prodGraph p q (prodFIF hp hq hadm) := by
  ext w
  rw [mem_fifHutchinsonOp_iff, mem_prodGraph_iff]
  constructor
  · rintro ⟨ω, η, v, hv, rfl⟩
    rcases mem_prodGraph_iff.mp hv with ⟨hv1, hv2⟩
    refine ⟨prodCell_subset_sierpinskiProd p q ω.1 η.1 (prodCell_mem_of_prodWordMap hv1), ?_⟩
    rw [fifSpatialMap_fst, fifSpatialMap_snd, fifVerticalMap_apply, hv2]
    exact (prodFIF_prodWordMap_eq hp hq hadm ω η hv1).symm
  · rintro ⟨hw1, hw2⟩
    rw [sierpinskiProd_eq_iUnion_prodCell p q N] at hw1
    rcases mem_iUnion.mp hw1 with ⟨ω, hw'⟩
    rcases mem_iUnion.mp hw' with ⟨η, hw_cell⟩
    let u := prodWordInv p q ω.1 η.1 w.fst
    have hu_mem : u ∈ sierpinskiProd p q :=
      prodWordInv_mem_sierpinskiProd_of_mem_prodCell hw_cell
    refine ⟨ω, η, mkAmbient u (prodFIF hp hq hadm u),
      mem_prodGraph_iff.mpr ⟨hu_mem, rfl⟩, ?_⟩
    rw [fifSpatialMap_apply, mkAmbient_def, mkAmbient_def]
    congr 1
    ext
    · change prodWordMap p q ω.1 η.1 u = w.fst
      simp only [u, prodWordMap_prodWordInv]
    · change fifVerticalMap (α ω η) (h ω η) u (prodFIF hp hq hadm u) = w.snd
      rw [fifVerticalMap_apply, hw2, ← prodFIF_prodWordMap_eq hp hq hadm ω η hu_mem]
      simp only [u, prodWordMap_prodWordInv]

private lemma prodWordMap_hyperbolic {p q : Fin 3 → Plane} {N : ℕ} (hN : 1 ≤ N) :
    Dynamics.IsHyperbolicIFSWith (⟨(1 / 2 : ℝ) ^ N, by positivity⟩ : NNReal)
      (fun pair : WordN N × WordN N ↦ prodWordMap p q pair.1.1 pair.2.1) := by
  refine ⟨?_, fun pair ↦ LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  · change (1 / 2 : ℝ) ^ N < 1
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  · rw [dist_prodWordMap_same_length pair.1.2 pair.2.2 u v]
    exact le_rfl

private lemma prodWordMap_attractor_eq {p q : Fin 3 → Plane} {N : ℕ} (hN : 1 ≤ N) :
    ((prodWordMap_hyperbolic (p := p) (q := q) hN).attractor : Set PlaneProd) =
      sierpinskiProd p q := by
  let S : TopologicalSpace.NonemptyCompacts PlaneProd :=
    ⟨⟨sierpinskiProd p q, isCompact_sierpinskiProd p q⟩, sierpinskiProd_nonempty p q⟩
  have hS_eq : (⋃ pair : WordN N × WordN N,
      prodWordMap p q pair.1.1 pair.2.1 '' (S : Set PlaneProd)) = (S : Set PlaneProd) := by
    ext u
    have hmemS : ∀ v, v ∈ (S : Set PlaneProd) ↔ v ∈ sierpinskiProd p q := fun _ ↦ Iff.rfl
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨ω, η⟩, v, hv, rfl⟩
      exact prodCell_subset_sierpinskiProd p q ω.1 η.1 (prodCell_mem_of_prodWordMap hv)
    · intro hu
      have hu' : u ∈ sierpinskiProd p q := hu
      rw [sierpinskiProd_eq_iUnion_prodCell p q N] at hu'
      rcases mem_iUnion.mp hu' with ⟨ω, hu''⟩
      rcases mem_iUnion.mp hu'' with ⟨η, hu_cell⟩
      rw [prodCell_eq_image_prodWordMap] at hu_cell
      rcases hu_cell with ⟨v, hv, rfl⟩
      exact ⟨(ω, η), v, (hmemS v).mpr hv, rfl⟩
  have hcomp := Dynamics.eq_attractor_of_iUnion_image_eq
    (prodWordMap_hyperbolic (p := p) (q := q) hN).isHyperbolicIFS hS_eq
  rw [(prodWordMap_hyperbolic (p := p) (q := q) hN).attractor_eq]
  exact congr_arg SetLike.coe hcomp.symm

private lemma iterate_fst_image_eq {p q : Fin 3 → Plane} {N : ℕ}
    {α h : WordN N → WordN N → PlaneProd → ℝ} {K : Set AmbientSpace} (n : ℕ) :
    (fun w : AmbientSpace ↦ w.fst) '' ((fifHutchinsonOp p q N α h)^[n] K) =
      (Dynamics.setHutchinsonOp
        (fun pair : WordN N × WordN N ↦ prodWordMap p q pair.1.1 pair.2.1))^[n]
          ((fun w : AmbientSpace ↦ w.fst) '' K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, fifHutchinsonOp_def,
      Dynamics.setHutchinsonOp_apply]
    ext u
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨w, ⟨ω, η, v, hv, rfl⟩, rfl⟩
      exact ⟨(ω, η), v.fst, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨⟨ω, η⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨fifSpatialMap p q ω.1 η.1 (α ω η) (h ω η) v, ⟨ω, η, v, hv, rfl⟩, rfl⟩

private lemma iterate_fiber_error_bound {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h)
    {K₀ : Set AmbientSpace} (hK₀_sub : K₀ ⊆ {w : AmbientSpace | w.fst ∈ sierpinskiProd p q})
    {E₀ : ℝ} (hE₀ : ∀ w ∈ K₀, |w.snd - prodFIF hp hq hadm w.fst| ≤ E₀) (n : ℕ) :
    ∀ w ∈ (fifHutchinsonOp p q N α h)^[n] K₀,
      |w.snd - prodFIF hp hq hadm w.fst| ≤ (fifMaxScale p q N α) ^ n * E₀ := by
  induction n with
  | zero => simpa using hE₀
  | succ n ih =>
    intro w hw
    rw [Function.iterate_succ_apply'] at hw
    rcases mem_fifHutchinsonOp_iff.mp hw with ⟨ω, η, v, hv, rfl⟩
    have hK_sub : ∀ k : ℕ, (fifHutchinsonOp p q N α h)^[k] K₀ ⊆
        {w : AmbientSpace | w.fst ∈ sierpinskiProd p q} := by
      intro k
      induction k with
      | zero => exact hK₀_sub
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        exact fifHutchinsonOp_subset_cylinder ihk
    have hv_mem : v.fst ∈ sierpinskiProd p q := hK_sub n hv
    rw [fifSpatialMap_fst, fifSpatialMap_snd, fifVerticalMap_apply,
      prodFIF_prodWordMap_eq hp hq hadm ω η hv_mem]
    have hsub : (α ω η v.fst * v.snd + h ω η v.fst) -
        (α ω η v.fst * prodFIF hp hq hadm v.fst + h ω η v.fst) =
        α ω η v.fst * (v.snd - prodFIF hp hq hadm v.fst) := by ring
    rw [hsub, abs_mul, pow_succ', mul_assoc]
    exact mul_le_mul (abs_le_fifMaxScale (hadm.continuousOn_alpha ω η) hv_mem)
      (ih v hv) (abs_nonneg _) (fifMaxScale_nonneg p q N α)

private lemma iterate_nonempty_compact_sub {p q : Fin 3 → Plane} {N : ℕ}
    {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hα : ∀ ω η : WordN N, ContinuousOn (α ω η) (sierpinskiProd p q))
    (hh : ∀ ω η : WordN N, ContinuousOn (h ω η) (sierpinskiProd p q))
    {K₀ : Set AmbientSpace} (hK₀_ne : K₀.Nonempty) (hK₀_comp : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ {w : AmbientSpace | w.fst ∈ sierpinskiProd p q}) (n : ℕ) :
    ((fifHutchinsonOp p q N α h)^[n] K₀).Nonempty ∧
      IsCompact ((fifHutchinsonOp p q N α h)^[n] K₀) ∧
      (fifHutchinsonOp p q N α h)^[n] K₀ ⊆ {w : AmbientSpace | w.fst ∈ sierpinskiProd p q} := by
  induction n with
  | zero => exact ⟨hK₀_ne, hK₀_comp, hK₀_sub⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fifHutchinsonOp_nonempty ih.1, isCompact_fifHutchinsonOp hα hh ih.2.1 ih.2.2,
      fifHutchinsonOp_subset_cylinder ih.2.2⟩

private lemma hausdorffDist_prodGraph_le_of_fiber_and_base {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ}
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h)
    {K : Set AmbientSpace} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ {w : AmbientSpace | w.fst ∈ sierpinskiProd p q})
    {E δ : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hfib : ∀ w ∈ K, |w.snd - prodFIF hp hq hadm w.fst| ≤ E)
    (hbase : hausdorffDist ((fun w : AmbientSpace ↦ w.fst) '' K) (sierpinskiProd p q) ≤ δ)
    {η_mod : ℝ} (hη_nonneg : 0 ≤ η_mod)
    (hmod : ∀ u v : PlaneProd, u ∈ sierpinskiProd p q → v ∈ sierpinskiProd p q →
      dist u v ≤ δ → |prodFIF hp hq hadm u - prodFIF hp hq hadm v| ≤ η_mod) :
    hausdorffDist K (prodGraph p q (prodFIF hp hq hadm)) ≤ E + δ + η_mod := by
  let B : Set PlaneProd := (fun w : AmbientSpace ↦ w.fst) '' K
  have hB_comp : IsCompact B := hK_comp.image lipschitzWith_ambientFst.continuous
  have hB_ne : B.Nonempty := hK_ne.image _
  have hfin_BS : hausdorffEDist B (sierpinskiProd p q) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hB_ne (sierpinskiProd_nonempty p q)
      hB_comp.isBounded (isCompact_sierpinskiProd p q).isBounded
  refine hausdorffDist_le_of_mem_dist (by linarith) ?_ ?_
  · intro w hw
    refine ⟨mkAmbient w.fst (prodFIF hp hq hadm w.fst),
      mem_prodGraph_iff.mpr ⟨mkAmbient_fst w.fst _ ▸ hK_sub hw, rfl⟩, ?_⟩
    rw [dist_ambientSpace_eq_sqrt, mkAmbient_fst, mkAmbient_snd, dist_self, zero_pow two_ne_zero,
      zero_add, Real.sqrt_sq_eq_abs, Real.dist_eq]
    rw [abs_abs]
    have hfw := hfib w hw
    linarith
  · intro w₀ hw₀
    rcases mem_prodGraph_iff.mp hw₀ with ⟨hu_mem, hw₀_snd⟩
    have hinf_le : infDist w₀.fst B ≤ δ := by
      have h_le := infDist_le_hausdorffDist_of_mem (x := w₀.fst) hu_mem
        (hausdorffEDist_comm (s := B) (t := sierpinskiProd p q) ▸ hfin_BS)
      rw [hausdorffDist_comm] at hbase
      exact h_le.trans hbase
    obtain ⟨u, hu_B, hdist_u⟩ := hB_comp.exists_infDist_eq_dist hB_ne w₀.fst
    rcases hu_B with ⟨w, hw, rfl⟩
    have hdist_base : dist w₀.fst w.fst ≤ δ := hdist_u ▸ hinf_le
    have hmod_le : |prodFIF hp hq hadm w₀.fst - prodFIF hp hq hadm w.fst| ≤ η_mod :=
      hmod w₀.fst w.fst hu_mem (hK_sub hw) hdist_base
    have hvert_le : dist w₀.snd w.snd ≤ η_mod + E := by
      rw [hw₀_snd, Real.dist_eq]
      calc |prodFIF hp hq hadm w₀.fst - w.snd|
          = |(prodFIF hp hq hadm w₀.fst - prodFIF hp hq hadm w.fst) +
              (prodFIF hp hq hadm w.fst - w.snd)| := by ring_nf
        _ ≤ |prodFIF hp hq hadm w₀.fst - prodFIF hp hq hadm w.fst| +
              |prodFIF hp hq hadm w.fst - w.snd| := abs_add_le _ _
        _ = |prodFIF hp hq hadm w₀.fst - prodFIF hp hq hadm w.fst| +
              |w.snd - prodFIF hp hq hadm w.fst| := by rw [abs_sub_comm (prodFIF hp hq hadm w.fst)]
        _ ≤ η_mod + E := add_le_add hmod_le (hfib w hw)
    have hdist_total : dist w₀ w ≤ dist w₀.fst w.fst + dist w₀.snd w.snd := by
      rw [dist_ambientSpace_eq_sqrt]
      have ha : 0 ≤ dist w₀.fst w.fst := dist_nonneg
      have hb : 0 ≤ dist w₀.snd w.snd := dist_nonneg
      have hsq : dist w₀.fst w.fst ^ 2 + dist w₀.snd w.snd ^ 2 ≤
          (dist w₀.fst w.fst + dist w₀.snd w.snd) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg ha hb))
    exact ⟨w, hw, hdist_total.trans (by linarith)⟩

/-- Hausdorff iterate convergence: for $N \ge 1$ and every nonempty compact subset
$K_0 \subseteq \{w \in \mathrm{AmbientSpace} \mid w.1 \in SG(p) \times SG(q)\}$, the iterates
$\mathcal{W}^{[n]}(K_0)$ converge in the Hausdorff metric to $\mathrm{Gr}(f)$. -/
theorem tendsto_hausdorffDist_iterate_fifHutchinsonOp {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ} (hN : 1 ≤ N)
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {K₀ : Set AmbientSpace} (hK₀_ne : K₀.Nonempty)
    (hK₀_comp : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ {w : AmbientSpace | w.fst ∈ sierpinskiProd p q}) :
    Tendsto (fun n ↦ hausdorffDist ((fifHutchinsonOp p q N α h)^[n] K₀)
      (prodGraph p q (prodFIF hp hq hadm))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcomp_fib : IsCompact ((fun w : AmbientSpace ↦ |w.snd - prodFIF hp hq hadm w.fst|) '' K₀) :=
    hK₀_comp.image_of_continuousOn
      (continuous_abs.comp_continuousOn
        ((WithLp.continuous_snd 2 PlaneProd ℝ).continuousOn.sub
          ((continuousOn_prodFIF hp hq hadm).comp
            (WithLp.continuous_fst 2 PlaneProd ℝ).continuousOn fun _ hw ↦ hK₀_sub hw)))
  let E₀ : ℝ := sSup ((fun w : AmbientSpace ↦ |w.snd - prodFIF hp hq hadm w.fst|) '' K₀)
  have hE₀_nonneg : 0 ≤ E₀ := by
    obtain ⟨w₀, hw₀⟩ := hK₀_ne
    exact (abs_nonneg _).trans (le_csSup hcomp_fib.bddAbove ⟨w₀, hw₀, rfl⟩)
  have hE₀_bd : ∀ w ∈ K₀, |w.snd - prodFIF hp hq hadm w.fst| ≤ E₀ :=
    fun w hw ↦ le_csSup hcomp_fib.bddAbove ⟨w, hw, rfl⟩
  have huc : UniformContinuousOn (prodFIF hp hq hadm) (sierpinskiProd p q) :=
    (isCompact_sierpinskiProd p q).uniformContinuousOn_of_continuous
      (continuousOn_prodFIF hp hq hadm)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by linarith)
  let δ : ℝ := min (ε / 4) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have htend_fib : Tendsto (fun n ↦ (fifMaxScale p q N α) ^ n * E₀) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (fifMaxScale_nonneg p q N α)
      hadm.fifMaxScale_lt_one
    simpa using hpow.mul_const E₀
  have hEv_fib : ∀ᶠ n in atTop, (fifMaxScale p q N α) ^ n * E₀ ≤ ε / 4 :=
    htend_fib.eventually (Iic_mem_nhds (by linarith))
  let B₀_set : Set PlaneProd := (fun w : AmbientSpace ↦ w.fst) '' K₀
  have hB₀_comp : IsCompact B₀_set := hK₀_comp.image lipschitzWith_ambientFst.continuous
  have hB₀_ne : B₀_set.Nonempty := hK₀_ne.image _
  let B₀ : TopologicalSpace.NonemptyCompacts PlaneProd :=
    ⟨⟨B₀_set, hB₀_comp⟩, hB₀_ne⟩
  let hhyp := prodWordMap_hyperbolic (p := p) (q := q) hN
  have htend_base := Dynamics.tendsto_iterate_hutchinsonOp hhyp.isHyperbolicIFS B₀
  have hEv_base : ∀ᶠ n in atTop,
      dist ((Dynamics.hutchinsonOp _ hhyp.isHyperbolicIFS.continuous)^[n] B₀)
        hhyp.isHyperbolicIFS.attractor < δ :=
    (Metric.tendsto_nhds.mp htend_base) δ hδ_pos
  filter_upwards [hEv_fib, hEv_base] with n hn_fib hn_base
  have hiter_prop := iterate_nonempty_compact_sub hadm.continuousOn_alpha hadm.continuousOn_h
    hK₀_ne hK₀_comp hK₀_sub n
  have hbase_eq :
      ((Dynamics.hutchinsonOp _ hhyp.isHyperbolicIFS.continuous)^[n] B₀ : Set PlaneProd) =
        (fun w : AmbientSpace ↦ w.fst) '' ((fifHutchinsonOp p q N α h)^[n] K₀) := by
    rw [iterate_fst_image_eq]
    clear hn_fib hn_base hiter_prop
    induction n with
    | zero => rfl
    | succ k ihk =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Dynamics.coe_hutchinsonOp_eq_setHutchinsonOp, Dynamics.setHutchinsonOp_apply, ihk,
        Dynamics.setHutchinsonOp_apply]
  have hbase_le : hausdorffDist
      ((fun w : AmbientSpace ↦ w.fst) '' ((fifHutchinsonOp p q N α h)^[n] K₀))
      (sierpinskiProd p q) ≤ δ := by
    have hdist_eq :
        dist ((Dynamics.hutchinsonOp _ hhyp.isHyperbolicIFS.continuous)^[n] B₀)
          hhyp.isHyperbolicIFS.attractor =
        hausdorffDist
          ((fun w : AmbientSpace ↦ w.fst) '' ((fifHutchinsonOp p q N α h)^[n] K₀))
          (sierpinskiProd p q) := by
      rw [← hbase_eq, ← prodWordMap_attractor_eq (p := p) (q := q) hN, hhyp.attractor_eq]
      rfl
    exact hdist_eq ▸ hn_base.le
  have hfib_n := iterate_fiber_error_bound hp hq hadm hK₀_sub hE₀_bd n
  have hmod : ∀ u v : PlaneProd, u ∈ sierpinskiProd p q → v ∈ sierpinskiProd p q →
      dist u v ≤ δ → |prodFIF hp hq hadm u - prodFIF hp hq hadm v| ≤ ε / 4 := by
    intro u v hu hv huv
    have huv_lt : dist u v < δ₀ := huv.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₀_pos))
    exact (Real.dist_eq _ _ ▸ hδ₀_unif u hu v hv huv_lt).le
  have hdist_bd := hausdorffDist_prodGraph_le_of_fiber_and_base hp hq hadm
    hiter_prop.1 hiter_prop.2.1 hiter_prop.2.2
    (mul_nonneg (pow_nonneg (fifMaxScale_nonneg p q N α) n) hE₀_nonneg) hδ_pos.le hfib_n
    hbase_le (by linarith : 0 ≤ ε / 4) hmod
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  linarith

/-- Uniqueness of the compact graph attractor: for $N \ge 1$, the graph
$\mathrm{Gr}(\mathrm{prodFIF}\;hp\;hq\;hadm)$ is the unique nonempty compact subset
$K \subseteq \{w \in \mathrm{AmbientSpace} \mid w.1 \in SG(p) \times SG(q)\}$ satisfying
$\mathcal{W}(K) = K$. -/
theorem eq_prodGraph_prodFIF_of_fifHutchinsonOp_eq {p q : Fin 3 → Plane} {ℓ₁ ℓ₂ : ℝ}
    (hp : IsEquilateralTriangle p ℓ₁) (hq : IsEquilateralTriangle q ℓ₂) {N : ℕ} (hN : 1 ≤ N)
    {z : PlaneProd → ℝ} {α h : WordN N → WordN N → PlaneProd → ℝ}
    (hadm : IsAdmissibleFIFParams p q N z α h) {K : Set AmbientSpace} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ {w : AmbientSpace | w.fst ∈ sierpinskiProd p q})
    (hK_fix : fifHutchinsonOp p q N α h K = K) :
    K = prodGraph p q (prodFIF hp hq hadm) := by
  have htend := tendsto_hausdorffDist_iterate_fifHutchinsonOp hp hq hN hadm hK_ne hK_comp hK_sub
  have hconst : (fun n : ℕ ↦ hausdorffDist ((fifHutchinsonOp p q N α h)^[n] K)
      (prodGraph p q (prodFIF hp hq hadm))) =
      fun _ ↦ hausdorffDist K (prodGraph p q (prodFIF hp hq hadm)) := by
    funext n
    rw [Function.IsFixedPt.iterate hK_fix n]
  rw [hconst] at htend
  have hdist0 : hausdorffDist K (prodGraph p q (prodFIF hp hq hadm)) = 0 :=
    tendsto_const_nhds_iff.mp htend
  have hfin : hausdorffEDist K (prodGraph p q (prodFIF hp hq hadm)) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hK_ne
      (prodGraph_prodFIF_nonempty hp hq hadm) hK_comp.isBounded
      (isCompact_prodGraph_prodFIF hp hq hadm).isBounded
  exact (hK_comp.isClosed.hausdorffDist_zero_iff_eq
    (isCompact_prodGraph_prodFIF hp hq hadm).isClosed hfin).mp hdist0

end GraphAttractor

section Counterexamples

open Set

/-- Sharpness of the vertex-interpolation and boundary-vanishing hypotheses on $h$: at level
$N = 1$ on `stdEquilateral (1 / 2)`, there exist an interior stage-$1$ vertex
$y_0 \in V_1 \setminus \partial(SG(p) \times SG(q))$, boundary-vanishing data $z$, and continuous
sub-unit parameters $\alpha, h$ satisfying both `IsPrefixJoined` and `IsOverlapJoined`
($\alpha = 0$, $h = 0$, $z = \mathbf{1}_{\{y_0\}}$) such that every function $f$ whose graph is
invariant under `fifHutchinsonOp` fails the interpolation condition $f(y_0) = z(y_0)$. -/
theorem counterexample_mtconstr1_missing_interp :
    ∃ (p q : Fin 3 → Plane) (ℓ₁ ℓ₂ : ℝ)
      (z : PlaneProd → ℝ) (α h : WordN 1 → WordN 1 → PlaneProd → ℝ) (y₀ : PlaneProd),
      IsEquilateralTriangle p ℓ₁ ∧
      IsEquilateralTriangle q ℓ₂ ∧
      y₀ ∈ stageVertices p q 1 ∧
      y₀ ∉ prodBoundary p q ∧
      (∀ y ∈ prodBoundary p q, z y = 0) ∧
      (∀ ω η : WordN 1, ContinuousOn (α ω η) (sierpinskiProd p q)) ∧
      (∀ ω η : WordN 1, ContinuousOn (h ω η) (sierpinskiProd p q)) ∧
      fifMaxScale p q 1 α < 1 ∧
      IsPrefixJoined p q 1 h ∧
      IsOverlapJoined p q 1 h ∧
      (∀ f : PlaneProd → ℝ,
        fifHutchinsonOp p q 1 α h (prodGraph p q f) = prodGraph p q f → f y₀ ≠ z y₀) := by
  classical
  let p := stdEquilateral (1 / 2)
  have hp := isEquilateralTriangle_stdEquilateral (ℓ := 1 / 2) (by norm_num)
  let ω₀ : WordN 1 := ⟨[0], rfl⟩
  let y₀ : PlaneProd := mkPlaneProd (gasketMap p 0 (p 1)) (gasketMap p 0 (p 1))
  let z : PlaneProd → ℝ := fun y ↦ if y = y₀ then 1 else 0
  let α : WordN 1 → WordN 1 → PlaneProd → ℝ := fun _ _ _ ↦ 0
  let h : WordN 1 → WordN 1 → PlaneProd → ℝ := fun _ _ _ ↦ 0
  have hy₀V : y₀ ∈ stageVertices p p 1 :=
    mem_stageVertices_iff.mpr ⟨ω₀, ω₀, 1, 1, by
      simp [y₀, ω₀, wordGasketMap_cons, wordGasketMap_nil]⟩
  have hy₀_not_bd : y₀ ∉ prodBoundary p p := by
    intro hbd
    have hnot : ∀ i : Fin 3, gasketMap p 0 (p 1) ≠ p i := by
      intro i heq
      have hmap : wordGasketMap p [0] (p 1) = p i := by
        simpa [wordGasketMap_cons, wordGasketMap_nil] using heq
      have h1i := ((wordGasketMap_vertex_eq_vertex_iff hp [0] 1 i).mp hmap)
      rcases h1i with ⟨rfl, hrep⟩
      have h01 : (0 : Fin 3) = 1 := (List.cons.inj hrep).1
      exact (by decide : (0 : Fin 3) ≠ 1) h01
    rcases hbd.2 with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact hnot i (by simpa [y₀] using hi)
    · exact hnot j (by simpa [y₀] using hj)
  have hz_bd : ∀ y ∈ prodBoundary p p, z y = 0 := by
    intro y hy
    have hne : y ≠ y₀ := fun heq ↦ hy₀_not_bd (heq ▸ hy)
    simp [z, hne]
  have hα_max : fifMaxScale p p 1 α < 1 := by
    refine (fifMaxScale_lt_one_iff (fun _ _ ↦ continuousOn_const)).mpr ?_
    intro _ _ _ _
    norm_num [α]
  have hoj : IsOverlapJoined p p 1 h :=
    ⟨fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl⟩
  refine ⟨p, p, 1 / 2, 1 / 2, z, α, h, y₀, hp, hp, hy₀V, hy₀_not_bd, hz_bd,
    fun _ _ ↦ continuousOn_const, fun _ _ ↦ continuousOn_const, hα_max,
    hoj.isPrefixJoined, hoj, ?_⟩
  intro f hfix
  have hy₀_mem : y₀ ∈ sierpinskiProd p p := stageVertices_subset_sierpinskiProd p p 1 hy₀V
  have hw_mem : mkAmbient y₀ (f y₀) ∈ fifHutchinsonOp p p 1 α h (prodGraph p p f) := by
    rw [hfix]
    exact mem_prodGraph_iff.mpr ⟨hy₀_mem, rfl⟩
  rcases mem_fifHutchinsonOp_iff.mp hw_mem with ⟨_, _, v, _, hv_eq⟩
  have hfst : f y₀ = 0 := by
    have hsnd := congr_arg (fun w : AmbientSpace ↦ w.snd) hv_eq
    simpa [fifSpatialMap_snd, fifVerticalMap_apply, α, h] using hsnd.symm
  simp [z, hfst]

/-- Insufficiency of $(N-1)$-prefix join-up at level $N = 2$: on `p = q = stdEquilateral (1 / 2)`
with $\alpha = 0$ and $z = 0$, there exists a continuous family $h$ satisfying corner vertex
interpolation, outer boundary vanishing, and `IsPrefixJoined p q 2 h`, while the non-prefix cell
overlap $L_{[0, 1]}(p_1) = L_{[1, 0]}(p_0)$ violates `IsOverlapJoined p q 2 h` and precludes any
function $f$ satisfying $f(L_{\boldsymbol{\omega}}(u_1), K_{\boldsymbol{\eta}}(u_2)) =
h_{\boldsymbol{\omega}\boldsymbol{\eta}}(u)$ on $SG(p) \times SG(q)$. -/
theorem counterexample_mtconstr1_prefix_joinup_N2 :
    ∃ (p q : Fin 3 → Plane) (ℓ₁ ℓ₂ : ℝ)
      (h : WordN 2 → WordN 2 → PlaneProd → ℝ),
      IsEquilateralTriangle p ℓ₁ ∧
      IsEquilateralTriangle q ℓ₂ ∧
      wordGasketMap p [0, 1] (p 1) = wordGasketMap p [1, 0] (p 0) ∧
      wordGasketMap p [0, 1] (p 1) ∈ gasketCell p [0, 1] ∩ gasketCell p [1, 0] ∧
      (∀ ω η : WordN 2, ContinuousOn (h ω η) (sierpinskiProd p q)) ∧
      (∀ (ω η : WordN 2) (i j : Fin 3), h ω η (mkPlaneProd (p i) (q j)) = 0) ∧
      (∀ (i : Fin 3) (η : WordN 2), ∀ s ∈ sierpinskiGasket q,
        h ⟨List.replicate 2 i, List.length_replicate⟩ η (mkPlaneProd (p i) s) = 0) ∧
      (∀ (ω : WordN 2) (j : Fin 3), ∀ t ∈ sierpinskiGasket p,
        h ω ⟨List.replicate 2 j, List.length_replicate⟩ (mkPlaneProd t (q j)) = 0) ∧
      IsPrefixJoined p q 2 h ∧
      ¬IsOverlapJoined p q 2 h ∧
      ¬(∃ f : PlaneProd → ℝ, ∀ (ω η : WordN 2), ∀ u ∈ sierpinskiProd p q,
        f (prodWordMap p q ω.1 η.1 u) = h ω η u) := by
  classical
  let p := stdEquilateral (1 / 2)
  have hp := isEquilateralTriangle_stdEquilateral (ℓ := 1 / 2) (by norm_num)
  let h : WordN 2 → WordN 2 → PlaneProd → ℝ := fun ω _ u ↦
    if ω.1 = [0, 1] then
      baryCoord p (1 / 2) u.fst 1 * (baryCoord p (1 / 2) u.snd 0 * baryCoord p (1 / 2) u.snd 1)
    else 0
  have hmid : wordGasketMap p [0, 1] (p 1) = wordGasketMap p [1, 0] (p 0) := by
    rw [wordGasketMap_cons, wordGasketMap_cons, wordGasketMap_nil, Function.comp_apply,
      Function.comp_apply, id_eq, wordGasketMap_cons, wordGasketMap_cons, wordGasketMap_nil,
      Function.comp_apply, Function.comp_apply, id_eq, gasketMap_vertex_symm,
      gasketMap_apply, gasketMap_apply]
    simp only [gasketMap_apply, smul_add, ← two_smul ℝ]
    rw [smul_smul, smul_smul, smul_smul, smul_smul]
    norm_num
    abel
  have hmem_inter : wordGasketMap p [0, 1] (p 1) ∈ gasketCell p [0, 1] ∩ gasketCell p [1, 0] :=
    ⟨⟨p 1, vertex_mem_sierpinskiGasket p 1, rfl⟩,
      ⟨p 0, vertex_mem_sierpinskiGasket p 0, hmid.symm⟩⟩
  have hcont : ∀ ω η : WordN 2, ContinuousOn (h ω η) (sierpinskiProd p p) := by
    intro ω η
    dsimp [h]
    split_ifs
    · exact (((continuous_apply 1).comp (continuous_baryCoord p (1 / 2))).comp
        (WithLp.continuous_fst 2 Plane Plane)).continuousOn.mul
        ((((continuous_apply 0).comp (continuous_baryCoord p (1 / 2))).comp
          (WithLp.continuous_snd 2 Plane Plane)).continuousOn.mul
          (((continuous_apply 1).comp (continuous_baryCoord p (1 / 2))).comp
            (WithLp.continuous_snd 2 Plane Plane)).continuousOn)
    · exact continuousOn_const
  have hvert_j : ∀ j : Fin 3,
      baryCoord p (1 / 2) (p j) 0 * baryCoord p (1 / 2) (p j) 1 = 0 := fun j ↦ by
    rw [baryCoord_vertex hp j 0, baryCoord_vertex hp j 1]
    fin_cases j <;> norm_num
  have hvert : ∀ (ω η : WordN 2) (i j : Fin 3), h ω η (mkPlaneProd (p i) (p j)) = 0 := by
    intro ω η i j
    dsimp [h]
    split_ifs
    · change baryCoord p (1 / 2) (p i) 1 *
        (baryCoord p (1 / 2) (p j) 0 * baryCoord p (1 / 2) (p j) 1) = 0
      rw [hvert_j j, mul_zero]
    · rfl
  have hbd_fst : ∀ (i : Fin 3) (η : WordN 2), ∀ s ∈ sierpinskiGasket p,
      h ⟨List.replicate 2 i, List.length_replicate⟩ η (mkPlaneProd (p i) s) = 0 := by
    intro i η s _
    dsimp [h]
    have hne : List.replicate 2 i ≠ ([0, 1] : Dynamics.Word (Fin 3)) := by
      fin_cases i <;> decide
    exact ite_eq_right hne
  have hbd_snd : ∀ (ω : WordN 2) (j : Fin 3), ∀ t ∈ sierpinskiGasket p,
      h ω ⟨List.replicate 2 j, List.length_replicate⟩ (mkPlaneProd t (p j)) = 0 := by
    intro ω j t _
    dsimp [h]
    split_ifs
    · change baryCoord p (1 / 2) t 1 *
        (baryCoord p (1 / 2) (p j) 0 * baryCoord p (1 / 2) (p j) 1) = 0
      rw [hvert_j j, mul_zero]
    · rfl
  have hpj : IsPrefixJoined p p 2 h := by
    have hfst : ∀ (ω τ η : WordN 2) (v : Dynamics.Word (Fin 3)) (i j : Fin 3),
        ω.1 = v ++ [i] → τ.1 = v ++ [j] →
        ∀ s ∈ sierpinskiGasket p, h ω η (mkPlaneProd (p j) s) = h τ η (mkPlaneProd (p i) s) := by
      intro ω τ η v i j hω hτ s _
      have hv_len : v.length = 1 := by
        have hlen := congr_arg List.length hω
        rw [ω.2, List.length_append, List.length_singleton] at hlen
        omega
      rcases List.length_eq_one_iff.mp hv_len with ⟨a, rfl⟩
      dsimp [h]
      by_cases hω01 : ω.1 = [0, 1]
      · have ha0 : a = 0 := (List.cons.inj (hω.symm.trans hω01)).1
        have hi1 : i = 1 := (List.cons.inj (List.cons.inj (hω.symm.trans hω01)).2).1
        subst ha0 hi1
        by_cases hij : j = 1
        · subst hij
          have hτ01 : τ.1 = [0, 1] := hτ
          rw [ite_eq_left hω01, ite_eq_left hτ01]
        · have hτ_ne : τ.1 ≠ [0, 1] := fun heq ↦
            hij (List.cons.inj (List.cons.inj (hτ.symm.trans heq)).2).1
          have hb1 : baryCoord p (1 / 2) (p j) 1 = 0 := by
            rw [baryCoord_vertex hp j 1, ite_eq_right (fun heq ↦ hij heq.symm)]
          rw [ite_eq_left hω01, ite_eq_right hτ_ne]
          change baryCoord p (1 / 2) (p j) 1 *
            (baryCoord p (1 / 2) s 0 * baryCoord p (1 / 2) s 1) = 0
          rw [hb1, zero_mul]
      · by_cases hτ01 : τ.1 = [0, 1]
        · have ha0 : a = 0 := (List.cons.inj (hτ.symm.trans hτ01)).1
          have hj1 : j = 1 := (List.cons.inj (List.cons.inj (hτ.symm.trans hτ01)).2).1
          subst ha0 hj1
          have hi_ne1 : i ≠ 1 := fun hi1 ↦ hω01 (by simpa [hi1] using hω)
          have hb1 : baryCoord p (1 / 2) (p i) 1 = 0 := by
            rw [baryCoord_vertex hp i 1, ite_eq_right (fun heq ↦ hi_ne1 heq.symm)]
          rw [ite_eq_right hω01, ite_eq_left hτ01]
          change 0 = baryCoord p (1 / 2) (p i) 1 *
            (baryCoord p (1 / 2) s 0 * baryCoord p (1 / 2) s 1)
          rw [hb1, zero_mul]
        · rw [ite_eq_right hω01, ite_eq_right hτ01]
    refine ⟨hfst, ?_, ?_⟩
    · intro ω η ξ u k l _ _ t _
      dsimp [h]
      split_ifs
      · change baryCoord p (1 / 2) t 1 *
            (baryCoord p (1 / 2) (p l) 0 * baryCoord p (1 / 2) (p l) 1) =
          baryCoord p (1 / 2) t 1 *
            (baryCoord p (1 / 2) (p k) 0 * baryCoord p (1 / 2) (p k) 1)
        rw [hvert_j l, hvert_j k]
      · rfl
    · intro ω τ η ξ v u i j k l hω hτ _ _
      refine (hfst ω τ η v i j hω hτ (p l) (vertex_mem_sierpinskiGasket p l)).trans ?_
      dsimp [h]
      split_ifs
      · change baryCoord p (1 / 2) (p i) 1 *
            (baryCoord p (1 / 2) (p l) 0 * baryCoord p (1 / 2) (p l) 1) =
          baryCoord p (1 / 2) (p i) 1 *
            (baryCoord p (1 / 2) (p k) 0 * baryCoord p (1 / 2) (p k) 1)
        rw [hvert_j l, hvert_j k]
      · rfl
  let s₀ : Plane := gasketMap p 0 (p 1)
  have hs₀_mem : s₀ ∈ sierpinskiGasket p :=
    gasketMap_mem_sierpinskiGasket p 0 (vertex_mem_sierpinskiGasket p 1)
  have hs₀_b0 : baryCoord p (1 / 2) s₀ 0 = 1 / 2 := by
    rw [show s₀ = gasketMap p 0 (p 1) from rfl, baryCoord_gasketMap hp 0 (p 1) 0,
      baryCoord_vertex hp 1 0]
    norm_num
  have hs₀_b1 : baryCoord p (1 / 2) s₀ 1 = 1 / 2 := by
    rw [show s₀ = gasketMap p 0 (p 1) from rfl, baryCoord_gasketMap hp 0 (p 1) 1,
      baryCoord_vertex hp 1 1]
    norm_num
  let ω₀₁ : WordN 2 := ⟨[0, 1], rfl⟩
  let ω₁₀ : WordN 2 := ⟨[1, 0], rfl⟩
  have hval01 : h ω₀₁ ω₀₁ (mkPlaneProd (p 1) s₀) = 1 / 4 := by
    have hcond : ω₀₁.1 = [0, 1] := rfl
    have hif : h ω₀₁ ω₀₁ (mkPlaneProd (p 1) s₀) =
        baryCoord p (1 / 2) (p 1) 1 *
          (baryCoord p (1 / 2) s₀ 0 * baryCoord p (1 / 2) s₀ 1) :=
      ite_eq_left hcond
    have hb11 : baryCoord p (1 / 2) (p 1) 1 = 1 := by
      rw [baryCoord_vertex hp 1 1]
      exact ite_eq_left rfl
    rw [hif, hb11, hs₀_b0, hs₀_b1]
    norm_num
  have hval10 : h ω₁₀ ω₀₁ (mkPlaneProd (p 0) s₀) = 0 :=
    ite_eq_right (by decide : ([1, 0] : Dynamics.Word (Fin 3)) ≠ [0, 1])
  have hnot_oj : ¬IsOverlapJoined p p 2 h := by
    intro hoj
    have heq := hoj.fst_eq (ω := ω₀₁) (τ := ω₁₀) (η := ω₀₁) (i := 0) (j := 1) hmid hs₀_mem
    rw [hval01, hval10] at heq
    norm_num at heq
  have hno_sol : ¬∃ f : PlaneProd → ℝ, ∀ (ω η : WordN 2), ∀ u ∈ sierpinskiProd p p,
      f (prodWordMap p p ω.1 η.1 u) = h ω η u := by
    rintro ⟨f, hf⟩
    have h1 := hf ω₀₁ ω₀₁ (mkPlaneProd (p 1) s₀) ⟨vertex_mem_sierpinskiGasket p 1, hs₀_mem⟩
    have h2 := hf ω₁₀ ω₀₁ (mkPlaneProd (p 0) s₀) ⟨vertex_mem_sierpinskiGasket p 0, hs₀_mem⟩
    have hsame : prodWordMap p p ω₀₁.1 ω₀₁.1 (mkPlaneProd (p 1) s₀) =
        prodWordMap p p ω₁₀.1 ω₀₁.1 (mkPlaneProd (p 0) s₀) := by
      rw [prodWordMap_apply, prodWordMap_apply, mkPlaneProd_fst, mkPlaneProd_fst,
        mkPlaneProd_snd, mkPlaneProd_snd, show ω₀₁.1 = [0, 1] from rfl,
        show ω₁₀.1 = [1, 0] from rfl, hmid]
    rw [hsame, h2, hval01, hval10] at h1
    norm_num at h1
  exact ⟨p, p, 1 / 2, 1 / 2, h, hp, hp, hmid, hmem_inter, hcont, hvert, hbd_fst, hbd_snd,
    hpj, hnot_oj, hno_sol⟩

end Counterexamples

end Papers.arxiv_2206_01920
