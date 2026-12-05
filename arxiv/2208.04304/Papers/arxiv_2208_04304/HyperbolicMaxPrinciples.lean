module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Dai, "A Remark on the Rigidity of
   Delaunay Triangulated Plane", arXiv:2208.04304 (v1), https://arxiv.org/abs/2208.04304. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04304.HyperbolicOneRingEmbedding

/-!
# Hyperbolic Maximum Principles on One-Ring Neighborhoods and Compact Surfaces

This module formalizes in Lean with standard axioms the hyperbolic discrete-conformal minimum
principles of Section 3 (`\label{maximum}`) of Song Dai's paper *A Remark on the Rigidity of
Delaunay Triangulated Plane* (`arXiv:2208.04304v1`), covering the hyperbolic $1$-ring minimum
principle (`\label{hmp}`) and the global hyperbolic minimum principle on compact triangulated
surfaces with boundary (Lemma 3.4).

Sharpness counterexamples for the $\min\{u^h, 0\}$ truncation and the interior-connectedness /
no-chordal-flap repair are proved in `HyperbolicCounterexamples.lean`.

## Main declarations

- Hyperbolic $1$-ring minimum principle (`\label{hmp}`):
  `hyperbolic_oneRing_min_principle`, `hyperbolic_oneRing_min_principle_ambient`.
- Compact-surface boundary nonemptiness and hyperbolic minimum principle (Lemma 3.4):
  `boundaryVertices_nonempty_of_fintype_hyperbolicGeodesicEmbedding`,
  `hyperbolic_compact_min_principle`, `hyperbolic_compact_zero_on_interior_closure`,
  `hyperbolic_compact_zero_of_interior_min` (all in namespace `Papers.«arxiv-2208.04304»`).

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 3, Lemma 3.3 (`\label{hmp}`, lines 211–224): `hyperbolic_oneRing_min_principle`,
  `hyperbolic_oneRing_min_principle_ambient`.
- Section 3, Lemma 3.4 (lines 226–230):
  `boundaryVertices_nonempty_of_fintype_hyperbolicGeodesicEmbedding`,
  `hyperbolic_compact_min_principle`, `hyperbolic_compact_zero_on_interior_closure`,
  `hyperbolic_compact_zero_of_interior_min`.

## Formalization notes

- Section 3, Lemma 3.4 (`arXiv:2208.04304v1`, lines 226–230): the boundary minimum inequality
  $\min_{j \in V}\{u^h_j, 0\} \ge \min_{j \in \partial V}\{u^h_j, 0\}$ holds unconditionally for
  every finite triangulated surface with Delaunay hyperbolic geodesic embeddings
  (`hyperbolic_compact_min_principle`). For the second assertion ("if
  $\min_{j \in V^o}\{u^h_j, 0\} = \min_{j \in V}\{u^h_j, 0\}$, then $u^h \equiv 0$ on $V$"),
  first, when $u^h > 0$ globally on $V$, both sides equal $0$ without $u^h \equiv 0$; second, even
  when an interior vertex $i_0 \in V^o$ attains $u^h_{i_0} = \min_{j \in V}\{u^h_j, 0\}$, a dividing
  interior chord across two boundary vertices creates a boundary flap triangle where $u^h$ can vary
  (both counterexamples are formalized in `HyperbolicCounterexamples.lean`). Under interior
  attainment $u^h_{i_0} = \min_{j \in V}\{u^h_j, 0\}$, vanishing $u^h = 0$ propagates across the
  interior-reachable component of $i_0$ and all adjacent vertices
  (`hyperbolic_compact_zero_on_interior_closure`), hence globally whenever $V^o$ is connected and
  every vertex lies in or adjacent to $V^o$ (`hyperbolic_compact_zero_of_interior_min`).
-/

public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti TauCeti.Green
open scoped ComplexConjugate Real

/-! ### 1. Hyperbolic $1$-Ring Minimum Principle (Lemma `\label{hmp}`) -/

section HyperbolicOneRingMaxPrinciple

variable {V : Type*}

private lemma complex_norm_sq_re_im' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma oneRingComplex_tri_contains_center {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle)
    {a b k : {v : V // v = i ∨ T.oneSkeleton.Adj i v}}
    (htri : IsTriangle (oneRingComplex T i) a b k) :
    a = ⟨i, Or.inl rfl⟩ ∨ b = ⟨i, Or.inl rfl⟩ ∨ k = ⟨i, Or.inl rfl⟩ := by
  classical
  let i₀ : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i, Or.inl rfl⟩
  by_contra hnone
  simp only [not_or] at hnone
  obtain ⟨_, _, _, hmem⟩ := isTriangle_iff.mp htri
  obtain ⟨_, τ, hτ, hiτ, hsub⟩ := (mem_oneRingComplex_iff_image T i _).mp hmem
  have hsub_er : ({a.1, b.1, k.1} : Finset V) ⊆ τ.erase i := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_erase.mpr ⟨?_, hsub ?_⟩
    · rcases hx with rfl | rfl | rfl
      · exact fun h ↦ hnone.1 (Subtype.ext h)
      · exact fun h ↦ hnone.2.1 (Subtype.ext h)
      · exact fun h ↦ hnone.2.2 (Subtype.ext h)
    · rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (by simp)
  have her_lk : τ.erase i ∈ T.vertexLink i := T.mem_vertexLink_iff.mpr
    ⟨⟨a.1, hsub_er (by simp)⟩, Finset.notMem_erase i τ, by rwa [Finset.insert_erase hiτ]⟩
  have hle2 : (τ.erase i).card ≤ 2 := (isLinkCycle_iff.mp hlink).2.1.card_le her_lk
  have hcard3 : ({a.1, b.1, k.1} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem
        (by simp [Subtype.val_injective.ne htri.1, Subtype.val_injective.ne htri.2.2.1.symm]),
      Finset.card_pair (Subtype.val_injective.ne htri.2.1)]
  have hle := Finset.card_le_card hsub_er
  omega

private lemma klein_pos_sector_angle_sum {m : ℕ} (hm : 3 ≤ m) (z : Fin m → Complex.UnitDisc)
    (hdet : ∀ r : Fin m, 0 < triangleDet 0 (kleinMap (z r) : ℂ)
      (kleinMap (z (cycNext (by omega) r)) : ℂ))
    (hsum2pi : (∑ r : Fin m,
      Real.arccos (((kleinMap (z r) : ℂ) *
        starRingEnd ℂ (kleinMap (z (cycNext (by omega) r)) : ℂ)).re /
        (‖(kleinMap (z r) : ℂ)‖ * ‖(kleinMap (z (cycNext (by omega) r)) : ℂ)‖))) = 2 * Real.pi) :
    (∀ r : Fin m, 0 < triangleDet 0 (z r : ℂ) (z (cycNext (by omega) r) : ℂ)) ∧
      (∑ r : Fin m,
        Real.arccos (((z r : ℂ) * starRingEnd ℂ (z (cycNext (by omega) r) : ℂ)).re /
          (‖(z r : ℂ)‖ * ‖(z (cycNext (by omega) r) : ℂ)‖))) = 2 * Real.pi := by
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0
  have hscale (r : Fin m) : (kleinMap (z r) : ℂ) = (2 / (1 + ‖(z r : ℂ)‖ ^ 2)) • (z r : ℂ) :=
    coe_kleinMap _
  have hfac_pos (r : Fin m) : 0 < 2 / (1 + ‖(z r : ℂ)‖ ^ 2) := by positivity
  have hdet_z (r : Fin m) : 0 < triangleDet 0 (z r : ℂ) (z (nxt r) : ℂ) := by
    have hr := hdet r
    have heq : triangleDet 0 (kleinMap (z r) : ℂ) (kleinMap (z (nxt r)) : ℂ) =
        ((2 / (1 + ‖(z r : ℂ)‖ ^ 2)) * (2 / (1 + ‖(z (nxt r) : ℂ)‖ ^ 2))) *
          triangleDet 0 (z r : ℂ) (z (nxt r) : ℂ) := by
      rw [hscale r, hscale (nxt r)]
      simp only [triangleDet_def, sub_zero, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul]
      ring
    rw [heq, mul_pos_iff_of_pos_left (mul_pos (hfac_pos r) (hfac_pos (nxt r)))] at hr
    exact hr
  have hang_eq (r : Fin m) :
      Real.arccos (((kleinMap (z r) : ℂ) * starRingEnd ℂ (kleinMap (z (nxt r)) : ℂ)).re /
          (‖(kleinMap (z r) : ℂ)‖ * ‖(kleinMap (z (nxt r)) : ℂ)‖)) =
        Real.arccos (((z r : ℂ) * starRingEnd ℂ (z (nxt r) : ℂ)).re /
          (‖(z r : ℂ)‖ * ‖(z (nxt r) : ℂ)‖)) := by
    congr 1
    rw [hscale r, hscale (nxt r)]
    set c₁ : ℝ := 2 / (1 + ‖(z r : ℂ)‖ ^ 2)
    set c₂ : ℝ := 2 / (1 + ‖(z (nxt r) : ℂ)‖ ^ 2)
    have hc1 : 0 < c₁ := hfac_pos r
    have hc2 : 0 < c₂ := hfac_pos (nxt r)
    have hz1 : (z r : ℂ) ≠ 0 := fun h0 ↦ by
      have := hdet_z r; rw [h0, triangleDet_def] at this; simp at this
    have hz2 : (z (nxt r) : ℂ) ≠ 0 := fun h0 ↦ by
      have := hdet_z r; rw [h0, triangleDet_def] at this; simp at this
    have hn1 : 0 < ‖(z r : ℂ)‖ := norm_pos_iff.mpr hz1
    have hn2 : 0 < ‖(z (nxt r) : ℂ)‖ := norm_pos_iff.mpr hz2
    have hnum : ((c₁ • (z r : ℂ)) * starRingEnd ℂ (c₂ • (z (nxt r) : ℂ))).re =
        (c₁ * c₂) * ((z r : ℂ) * starRingEnd ℂ (z (nxt r) : ℂ)).re := by
      simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
      have : ((c₁ : ℂ) * (z r : ℂ)) * ((c₂ : ℂ) * starRingEnd ℂ (z (nxt r) : ℂ)) =
          ((c₁ * c₂ : ℝ) : ℂ) * ((z r : ℂ) * starRingEnd ℂ (z (nxt r) : ℂ)) := by
        push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hnum, norm_smul, norm_smul, Real.norm_of_nonneg hc1.le, Real.norm_of_nonneg hc2.le]
    field_simp [hc1.ne', hc2.ne', hn1.ne', hn2.ne']
  refine ⟨hdet_z, ?_⟩
  rw [← hsum2pi]
  exact Finset.sum_congr rfl fun r _ ↦ (hang_eq r).symm

private lemma hyperbolic_centered_to_euclidean_and_delaunay {T : AbstractSimplicialComplex V}
    {i : V} (hlink : (T.vertexLink i).IsLinkCycle)
    {φ_h : (oneRingComplex T i).Realization → PoincareDisc}
    (hφ_h : IsHyperbolicGeodesicEmbedding (oneRingComplex T i) φ_h)
    (hdel_h : IsHyperbolicDelaunay (oneRingComplex T i) φ_h)
    (hi₀ : φ_h ((oneRingComplex T i).vertex ⟨i, Or.inl rfl⟩) = Complex.UnitDisc.toPoincare 0) :
    let z : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℂ :=
      fun v ↦ (PoincareDisc.toUnitDisc (φ_h ((oneRingComplex T i).vertex v)) : ℂ)
    let ψ : (oneRingComplex T i).Realization → ℂ := fun x ↦ x.1.sum fun v t ↦ t • z v
    IsGeodesicEmbedding (oneRingComplex T i) ψ ∧
      IsDelaunay (oneRingComplex T i) (inducedMetric (oneRingComplex T i) ψ) := by
  classical
  intro z ψ
  let i₀ : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i, Or.inl rfl⟩
  have hz0 : z i₀ = 0 := by
    simp [z, i₀, hi₀, PoincareDisc.toUnitDisc_toPoincare]
  have hlink_center := isLinkCycle_oneRingComplex_center hlink
  let κ : (oneRingComplex T i).Realization → ℂ :=
    fun x ↦ (poincareToKleinHomeomorph (φ_h x) : ℂ)
  have hκ : IsGeodesicEmbedding (oneRingComplex T i) κ := hφ_h.klein_isGeodesicEmbedding
  obtain ⟨m, hm, c, hc_inj, hverts, hadj, hdet_κ, hsum_κ⟩ :=
    hκ.exists_ccw_cyclic_enum hlink_center
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0
  have hκ0 : κ ((oneRingComplex T i).vertex i₀) = 0 := by
    simp [κ, i₀, hi₀, poincareToKleinHomeomorph_apply, PoincareDisc.toUnitDisc_toPoincare]
  let cV : Fin m → V := fun r ↦ (c r).1
  have hcV_inj : Function.Injective cV := fun r s h ↦ hc_inj (Subtype.ext h)
  have hc_to_V (r : Fin m) : cV r ∈ (T.vertexLink i).vertices := by
    rw [T.mem_vertices_vertexLink_iff, ← oneSkeleton_oneRingComplex_spoke_adj_iff,
      ← (oneRingComplex T i).mem_vertices_vertexLink_iff, hverts]
    exact Set.mem_range_self r
  have hvertsV : (T.vertexLink i).vertices = Set.range cV := by
    ext v
    refine ⟨fun hv ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ hc_to_V r⟩
    have hv' : (⟨v, Or.inr (T.mem_vertices_vertexLink_iff.mp hv)⟩ :
        {w : V // w = i ∨ T.oneSkeleton.Adj i w}) ∈
        ((oneRingComplex T i).vertexLink i₀).vertices := by
      rw [(oneRingComplex T i).mem_vertices_vertexLink_iff,
        oneSkeleton_oneRingComplex_spoke_adj_iff]
      exact T.mem_vertices_vertexLink_iff.mp hv
    rw [hverts] at hv'
    obtain ⟨r, hr⟩ := hv'
    exact ⟨r, congrArg Subtype.val hr⟩
  have hadjV : ∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (cV r) (cV s) ↔ cycAdj m r s :=
    fun r s ↦ by
      rw [vertexLink_oneSkeleton_adj_iff_isTriangle]
      have htri_iff : IsTriangle T i (cV r) (cV s) ↔
          IsTriangle (oneRingComplex T i) i₀ (c r) (c s) :=
        (isTriangle_oneRingComplex_iff (Or.inl rfl) :
          IsTriangle (oneRingComplex T i) i₀ (c r) (c s) ↔ IsTriangle T i (c r).1 (c s).1).symm
      rw [htri_iff, ← vertexLink_oneSkeleton_adj_iff_isTriangle]
      exact hadj r s
  have hc_sub (r : Fin m) : c r = ⟨cV r, Or.inr (T.mem_vertices_vertexLink_iff.mp
      (hvertsV ▸ Set.mem_range_self r))⟩ := Subtype.ext rfl
  let w : Fin m → Complex.UnitDisc :=
    fun r ↦ PoincareDisc.toUnitDisc (φ_h ((oneRingComplex T i).vertex (c r)))
  have hdet_klein (r : Fin m) :
      0 < triangleDet 0 (kleinMap (w r) : ℂ) (kleinMap (w (nxt r)) : ℂ) := by
    have h := hdet_κ r
    have h1 : (kleinMap (w r) : ℂ) = κ ((oneRingComplex T i).vertex (c r)) -
        κ ((oneRingComplex T i).vertex i₀) := by
      rw [hκ0, sub_zero]; simp only [κ, poincareToKleinHomeomorph_apply, w]
    have h2 : (kleinMap (w (nxt r)) : ℂ) = κ ((oneRingComplex T i).vertex (c (nxt r))) -
        κ ((oneRingComplex T i).vertex i₀) := by
      rw [hκ0, sub_zero]; simp only [κ, poincareToKleinHomeomorph_apply, w]
    rw [h1, h2]
    have heq : triangleDet 0 (κ ((oneRingComplex T i).vertex (c r)) -
          κ ((oneRingComplex T i).vertex i₀))
          (κ ((oneRingComplex T i).vertex (c (nxt r))) -
          κ ((oneRingComplex T i).vertex i₀)) =
        ((κ ((oneRingComplex T i).vertex (c (nxt r))) - κ ((oneRingComplex T i).vertex i₀)) *
          starRingEnd ℂ (κ ((oneRingComplex T i).vertex (c r)) -
            κ ((oneRingComplex T i).vertex i₀))).im := by
      simp [triangleDet_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [heq]; exact h
  have hsum2pi_klein : (∑ r : Fin m,
      Real.arccos (((kleinMap (w r) : ℂ) * starRingEnd ℂ (kleinMap (w (nxt r)) : ℂ)).re /
        (‖(kleinMap (w r) : ℂ)‖ * ‖(kleinMap (w (nxt r)) : ℂ)‖))) = 2 * Real.pi := by
    have hang_eq (r : Fin m) :
        Real.arccos (((kleinMap (w r) : ℂ) * starRingEnd ℂ (kleinMap (w (nxt r)) : ℂ)).re /
            (‖(kleinMap (w r) : ℂ)‖ * ‖(kleinMap (w (nxt r)) : ℂ)‖)) =
          triAngle (inducedMetric (oneRingComplex T i) κ) i₀ (c r) (c (nxt r)) := by
      have hcos_eq : ((kleinMap (w r) : ℂ) * starRingEnd ℂ (kleinMap (w (nxt r)) : ℂ)).re /
            (‖(kleinMap (w r) : ℂ)‖ * ‖(kleinMap (w (nxt r)) : ℂ)‖) =
          triCosAngle (inducedMetric (oneRingComplex T i) κ) i₀ (c r) (c (nxt r)) := by
        set u := (kleinMap (w r) : ℂ)
        set v := (kleinMap (w (nxt r)) : ℂ)
        have hu : u = κ ((oneRingComplex T i).vertex (c r)) := by
          simp only [u, w, κ, poincareToKleinHomeomorph_apply]
        have hv : v = κ ((oneRingComplex T i).vertex (c (nxt r))) := by
          simp only [v, w, κ, poincareToKleinHomeomorph_apply]
        have hre : (u * starRingEnd ℂ v).re =
            (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2 := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
            Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]; ring
        have hdiff : ‖u - v‖ = inducedMetric (oneRingComplex T i) κ (c r) (c (nxt r)) := by
          rw [inducedMetric_apply, hu, hv]
        have hr1 : ‖u‖ = inducedMetric (oneRingComplex T i) κ i₀ (c r) := by
          rw [inducedMetric_apply, hκ0, zero_sub, norm_neg, hu]
        have hr2 : ‖v‖ = inducedMetric (oneRingComplex T i) κ i₀ (c (nxt r)) := by
          rw [inducedMetric_apply, hκ0, zero_sub, norm_neg, hv]
        rw [hre, hdiff, hr1, hr2, triCosAngle_def]; ring
      rw [triAngle_def, hcos_eq]
    rw [Finset.sum_congr rfl fun r _ ↦ hang_eq r]
    exact hsum_κ
  obtain ⟨hdet_z, hsum2pi_z⟩ := klein_pos_sector_angle_sum hm w hdet_klein hsum2pi_klein
  have hdet_zV (r : Fin m) :
      0 < triangleDet 0 (z ⟨cV r, Or.inr (T.mem_vertices_vertexLink_iff.mp
          (hvertsV ▸ Set.mem_range_self r))⟩)
        (z ⟨cV (cycNext (by omega) r), Or.inr (T.mem_vertices_vertexLink_iff.mp
          (hvertsV ▸ Set.mem_range_self (cycNext (by omega) r)))⟩) := by
    simpa only [← hc_sub, w, z] using hdet_z r
  have hsum2pi_zV : (∑ r : Fin m,
      Real.arccos ((z ⟨cV r, Or.inr (T.mem_vertices_vertexLink_iff.mp
          (hvertsV ▸ Set.mem_range_self r))⟩ *
        starRingEnd ℂ (z ⟨cV (cycNext (by omega) r), Or.inr (T.mem_vertices_vertexLink_iff.mp
          (hvertsV ▸ Set.mem_range_self (cycNext (by omega) r)))⟩)).re /
        (‖z ⟨cV r, Or.inr (T.mem_vertices_vertexLink_iff.mp
            (hvertsV ▸ Set.mem_range_self r))⟩‖ *
         ‖z ⟨cV (cycNext (by omega) r), Or.inr (T.mem_vertices_vertexLink_iff.mp
            (hvertsV ▸ Set.mem_range_self (cycNext (by omega) r)))⟩‖))) = 2 * Real.pi := by
    simpa only [← hc_sub, w, z] using hsum2pi_z
  have hψ : IsGeodesicEmbedding (oneRingComplex T i) ψ :=
    baryEmbedding_oneRing_isGeodesicEmbedding_of_pos_fan hlink z hz0 m hm cV hcV_inj
      hvertsV hadjV hdet_zV hsum2pi_zV
  have hψ_vtx (v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      ψ ((oneRingComplex T i).vertex v) = z v := by
    simp [ψ, vertex_val]
  have hdel_ψ : IsDelaunay (oneRingComplex T i) (inducedMetric (oneRingComplex T i) ψ) := by
    intro a b k₁ k₂ hne hk₁ hk₂
    have hm_eq (p q : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
        inducedMetric (oneRingComplex T i) ψ p q = ‖z p - z q‖ := by
      simp [inducedMetric_apply, hψ_vtx]
    have hmob_eq (p q : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
        mobiusCenteredMetric (oneRingComplex T i) φ_h i₀ p q = ‖z p - z q‖ :=
      mobiusCenteredMetric_of_eq_zero hi₀ p q
    have hang_euc (k : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
        triAngle (inducedMetric (oneRingComplex T i) ψ) k a b =
          triAngle (mobiusCenteredMetric (oneRingComplex T i) φ_h i₀) k a b := by
      simp only [triAngle_def, triCosAngle_def, hm_eq, hmob_eq]
    rw [hang_euc k₁, hang_euc k₂]
    rcases oneRingComplex_tri_contains_center hlink hk₁ with ha | hb | hk
    · subst ha; exact hdel_h ⟨i, Or.inl rfl⟩ b k₁ k₂ hne hk₁ hk₂
    · subst hb
      rw [triAngle_swap (i := k₁) (j := a) (k := ⟨i, Or.inl rfl⟩)
          (mobiusCenteredMetric_symm _ _ _ _ _),
        triAngle_swap (i := k₂) (j := a) (k := ⟨i, Or.inl rfl⟩)
          (mobiusCenteredMetric_symm _ _ _ _ _)]
      exact hdel_h ⟨i, Or.inl rfl⟩ a k₁ k₂ hne hk₁.swap_12 hk₂.swap_12
    · exfalso
      rcases oneRingComplex_tri_contains_center hlink hk₂ with ha | hb | hk'
      · exact hk₁.2.2.1 (hk.trans ha.symm)
      · exact hk₁.2.1 (hb.trans hk.symm)
      · exact hne (hk.trans hk'.symm)
  exact ⟨hψ, hdel_ψ⟩

private lemma hyperbolic_centered_step {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle)
    {φ_h φ'_h : (oneRingComplex T i).Realization → PoincareDisc}
    (hφ_h : IsHyperbolicGeodesicEmbedding (oneRingComplex T i) φ_h)
    (hφ'_h : IsHyperbolicGeodesicEmbedding (oneRingComplex T i) φ'_h)
    (hdel_h : IsHyperbolicDelaunay (oneRingComplex T i) φ_h)
    (hdel'_h : IsHyperbolicDelaunay (oneRingComplex T i) φ'_h)
    {u_h : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℝ}
    (hconf : ∀ a b, (oneRingComplex T i).oneSkeleton.Adj a b →
      inducedHyperbolicMetric (oneRingComplex T i) φ'_h a b =
        hyperbolicConformalScale u_h (inducedHyperbolicMetric (oneRingComplex T i) φ_h) a b) :
    (u_h ⟨i, Or.inl rfl⟩ ≤ 0 →
        ∃ j₀ : {v : {v : V // v = i ∨ T.oneSkeleton.Adj i v} // v.1 ≠ i},
          u_h j₀.1 ≤ u_h ⟨i, Or.inl rfl⟩) ∧
      ((∀ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i →
          min (u_h ⟨i, Or.inl rfl⟩) 0 ≤ min (u_h j) 0) →
        u_h ⟨i, Or.inl rfl⟩ ≤ 0 →
        ∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, u_h w = 0) := by
  classical
  let i₀ : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i, Or.inl rfl⟩
  let p : Complex.UnitDisc := PoincareDisc.toUnitDisc (φ_h ((oneRingComplex T i).vertex i₀))
  let p' : Complex.UnitDisc := PoincareDisc.toUnitDisc (φ'_h ((oneRingComplex T i).vertex i₀))
  let e : PoincareDisc ≃ᵢ PoincareDisc := PoincareDisc.unitDiscMoebiusIsometryEquiv p
  let e' : PoincareDisc ≃ᵢ PoincareDisc := PoincareDisc.unitDiscMoebiusIsometryEquiv p'
  let ψ_h := e ∘ φ_h
  let ψ'_h := e' ∘ φ'_h
  have hψ_h : IsHyperbolicGeodesicEmbedding (oneRingComplex T i) ψ_h := hφ_h.comp_isometryEquiv e
  have hψ'_h : IsHyperbolicGeodesicEmbedding (oneRingComplex T i) ψ'_h :=
    hφ'_h.comp_isometryEquiv e'
  have hdel_ψh : IsHyperbolicDelaunay (oneRingComplex T i) ψ_h := hdel_h.comp_isometryEquiv e
  have hdel_ψ'h : IsHyperbolicDelaunay (oneRingComplex T i) ψ'_h := hdel'_h.comp_isometryEquiv e'
  have hψ0 : ψ_h ((oneRingComplex T i).vertex i₀) = Complex.UnitDisc.toPoincare 0 := by
    simp [ψ_h, e, p]
  have hψ'0 : ψ'_h ((oneRingComplex T i).vertex i₀) = Complex.UnitDisc.toPoincare 0 := by
    simp [ψ'_h, e', p']
  let z : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℂ :=
    fun v ↦ (PoincareDisc.toUnitDisc (ψ_h ((oneRingComplex T i).vertex v)) : ℂ)
  let z' : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℂ :=
    fun v ↦ (PoincareDisc.toUnitDisc (ψ'_h ((oneRingComplex T i).vertex v)) : ℂ)
  let ψ : (oneRingComplex T i).Realization → ℂ := fun x ↦ x.1.sum fun v t ↦ t • z v
  let ψ' : (oneRingComplex T i).Realization → ℂ := fun x ↦ x.1.sum fun v t ↦ t • z' v
  obtain ⟨hψ, hdel⟩ :=
    hyperbolic_centered_to_euclidean_and_delaunay hlink hψ_h hdel_ψh hψ0
  obtain ⟨hψ', hdel'⟩ :=
    hyperbolic_centered_to_euclidean_and_delaunay hlink hψ'_h hdel_ψ'h hψ'0
  have hz_ball (v) : ‖z v‖ < 1 := (PoincareDisc.toUnitDisc _).norm_lt_one
  have hz'_ball (v) : ‖z' v‖ < 1 := (PoincareDisc.toUnitDisc _).norm_lt_one
  have hz0 : z i₀ = 0 := by simp [z, hψ0, PoincareDisc.toUnitDisc_toPoincare]
  have hz'0 : z' i₀ = 0 := by simp [z', hψ'0, PoincareDisc.toUnitDisc_toPoincare]
  let u : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℝ := fun v ↦
    u_h v - Real.log ((1 - ‖z v‖ ^ 2) / (1 - ‖z' v‖ ^ 2))
  have huh_eq (v) : u_h v = u v + Real.log ((1 - ‖z v‖ ^ 2) / (1 - ‖z' v‖ ^ 2)) := by
    dsimp [u]; ring
  have hui₀ : u i₀ = u_h i₀ := by simp [u, hz0, hz'0]
  have hmet_ψ (v w) : inducedMetric (oneRingComplex T i) ψ v w = ‖z v - z w‖ := by
    simp [inducedMetric_apply, ψ, vertex_val]
  have hmet_ψ' (v w) : inducedMetric (oneRingComplex T i) ψ' v w = ‖z' v - z' w‖ := by
    simp [inducedMetric_apply, ψ', vertex_val]
  have hconf_euc : ∀ a b, (oneRingComplex T i).oneSkeleton.Adj a b →
      inducedMetric (oneRingComplex T i) ψ' a b =
        conformalScale u (inducedMetric (oneRingComplex T i) ψ) a b := by
    have heq_iff := euclidean_iff_hyperbolic_discretelyConformal_vertices
      (T := oneRingComplex T i) hz_ball hz'_ball u
    have huh_fun : (fun v ↦ u v + Real.log ((1 - ‖z v‖ ^ 2) / (1 - ‖z' v‖ ^ 2))) = u_h :=
      funext fun v ↦ (huh_eq v).symm
    rw [huh_fun] at heq_iff
    have hhyp : ∀ a b, (oneRingComplex T i).oneSkeleton.Adj a b →
        poincareDist (z' a) (z' b) =
          hyperbolicConformalScale u_h (fun p q ↦ poincareDist (z p) (z q)) a b := by
      intro a b hab
      have h1 := hconf a b hab
      rw [← inducedHyperbolicMetric_comp_isometryEquiv _ φ'_h e',
        ← inducedHyperbolicMetric_comp_isometryEquiv _ φ_h e] at h1
      simp only [inducedHyperbolicMetric_apply] at h1
      exact h1
    intro a b hab
    have hc := heq_iff.mpr hhyp a b hab
    rw [conformalScale_apply] at hc ⊢
    rw [hmet_ψ', hmet_ψ]
    exact hc
  have hbd_comp {v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}} (hv : v.1 ≠ i) :
      ‖z' v‖ = Real.exp ((u i₀ + u v) / 2) * ‖z v‖ := by
    have hadj : (oneRingComplex T i).oneSkeleton.Adj i₀ v :=
      (oneSkeleton_oneRingComplex_center_adj_iff v).mpr hv
    have hc := hconf_euc i₀ v hadj
    rw [hmet_ψ', conformalScale_apply, hmet_ψ, hz0, hz'0, zero_sub, zero_sub,
      norm_neg, norm_neg] at hc
    exact hc
  have hlog_sign {v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}}
      (hle : ‖z' v‖ ≤ ‖z v‖) :
      Real.log ((1 - ‖z v‖ ^ 2) / (1 - ‖z' v‖ ^ 2)) ≤ 0 := by
    have h1z : 0 < 1 - ‖z v‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one (hz_ball v)
    have h1z' : 0 < 1 - ‖z' v‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one (hz'_ball v)
    have hle_sq : ‖z' v‖ ^ 2 ≤ ‖z v‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (z' v)]) hle
    exact Real.log_nonpos (div_nonneg h1z.le h1z'.le) ((div_le_one h1z').mpr (by linarith))
  have hstep_ineq : u_h i₀ ≤ 0 →
      ∀ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i → u j ≤ u i₀ →
        u_h j ≤ u_h i₀ := fun hi_le j hj hle_u ↦ by
    have hsum_le : u i₀ + u j ≤ 0 := by linarith [hui₀]
    have hexp_le : Real.exp ((u i₀ + u j) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnorm_le : ‖z' j‖ ≤ ‖z j‖ := by
      rw [hbd_comp hj]
      calc Real.exp ((u i₀ + u j) / 2) * ‖z j‖ ≤ 1 * ‖z j‖ :=
            mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
        _ = ‖z j‖ := one_mul _
    have hlog_le : Real.log ((1 - ‖z j‖ ^ 2) / (1 - ‖z' j‖ ^ 2)) ≤ 0 := hlog_sign hnorm_le
    rw [huh_eq j, ← hui₀]
    linarith
  obtain ⟨j₀, hj₀⟩ :=
    (euclidean_oneRing_exists_le_and_ge hlink hψ hψ' hdel hdel' hconf_euc).1
  refine ⟨fun hi_le ↦ ⟨j₀, hstep_ineq hi_le j₀.1 j₀.2 hj₀⟩, fun hmin hi_le ↦ ?_⟩
  have hj₀_min : min (u_h i₀) 0 ≤ min (u_h j₀.1) 0 := hmin j₀.1 j₀.2
  have hj₀_le : u_h j₀.1 ≤ u_h i₀ := hstep_ineq hi_le j₀.1 j₀.2 hj₀
  have hj₀_eq : u_h j₀.1 = u_h i₀ := by
    have hm1 : min (u_h i₀) 0 = u_h i₀ := min_eq_left hi_le
    have hm2 : min (u_h j₀.1) 0 = u_h j₀.1 := min_eq_left (hj₀_le.trans hi_le)
    linarith
  have hlog_le0 : Real.log ((1 - ‖z j₀.1‖ ^ 2) / (1 - ‖z' j₀.1‖ ^ 2)) ≤ 0 := by
    have hsum_le : u i₀ + u j₀.1 ≤ 0 := by linarith [hui₀]
    have hexp_le : Real.exp ((u i₀ + u j₀.1) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine hlog_sign ?_
    rw [hbd_comp j₀.2]
    exact (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans_eq (one_mul _)
  have hlog0 : Real.log ((1 - ‖z j₀.1‖ ^ 2) / (1 - ‖z' j₀.1‖ ^ 2)) = 0 := by
    rw [huh_eq j₀.1, ← hui₀] at hj₀_eq
    linarith
  have hdiv1 : (1 - ‖z j₀.1‖ ^ 2) / (1 - ‖z' j₀.1‖ ^ 2) = 1 := by
    have h1z : 0 < 1 - ‖z j₀.1‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one (hz_ball j₀.1)
    have h1z' : 0 < 1 - ‖z' j₀.1‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one (hz'_ball j₀.1)
    rw [← Real.exp_log (div_pos h1z h1z'), hlog0, Real.exp_zero]
  have hnorm_sq_eq : ‖z' j₀.1‖ ^ 2 = ‖z j₀.1‖ ^ 2 := by
    have h1z' : 1 - ‖z' j₀.1‖ ^ 2 ≠ 0 := (one_sub_sq_norm_pos_of_norm_lt_one (hz'_ball j₀.1)).ne'
    rw [div_eq_one_iff_eq h1z'] at hdiv1
    linarith
  have hnorm_eq : ‖z' j₀.1‖ = ‖z j₀.1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq_eq
  have hz_norm_pos : ∀ {v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}}, v.1 ≠ i → 0 < ‖z v‖ :=
    fun {v} hv ↦ norm_pos_iff.mpr fun h0 ↦ hv <| by
      have hsub : v = i₀ := (oneRingComplex T i).vertex_injective <| hψ_h.injective <| by
        rw [hψ0]
        exact PoincareDisc.toUnitDisc.injective (Complex.UnitDisc.coe_injective (by
          simpa [PoincareDisc.toUnitDisc_toPoincare, z] using h0))
      exact congrArg Subtype.val hsub
  have hz_j₀_norm_pos : 0 < ‖z j₀.1‖ := hz_norm_pos j₀.2
  have hexp1 : Real.exp ((u i₀ + u j₀.1) / 2) = 1 :=
    mul_right_cancel₀ hz_j₀_norm_pos.ne' (by rw [← hbd_comp j₀.2, hnorm_eq, one_mul])
  have husum0 : u i₀ + u j₀.1 = 0 := by
    have h := Real.exp_injective (hexp1.trans Real.exp_zero.symm)
    linarith
  have hu0 : u i₀ = 0 := by linarith [hj₀, hui₀]
  have huh0 : u_h i₀ = 0 := by linarith [hui₀, hu0]
  have hu_ge0 : ∀ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i → u i₀ ≤ u j := by
    intro j hj
    rw [hu0]
    by_contra! hneg
    have hexp_lt : Real.exp ((u i₀ + u j) / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hnorm_lt : ‖z' j‖ < ‖z j‖ := by
      rw [hbd_comp hj]
      exact (mul_lt_mul_of_pos_right hexp_lt (hz_norm_pos hj)).trans_eq (one_mul _)
    have h1z : 0 < 1 - ‖z j‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one (hz_ball j)
    have h1z' : 0 < 1 - ‖z' j‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one (hz'_ball j)
    have hsq_lt : ‖z' j‖ ^ 2 < ‖z j‖ ^ 2 := by nlinarith [norm_nonneg (z' j), norm_nonneg (z j)]
    have hdiv_lt : (1 - ‖z j‖ ^ 2) / (1 - ‖z' j‖ ^ 2) < 1 := (div_lt_one h1z').mpr (by linarith)
    have hlog_neg : Real.log ((1 - ‖z j‖ ^ 2) / (1 - ‖z' j‖ ^ 2)) < 0 :=
      Real.log_neg (div_pos h1z h1z') hdiv_lt
    have huh_neg : u_h j < 0 := by linarith [huh_eq j]
    have hmin_j := hmin j hj
    rw [huh0, min_self] at hmin_j
    linarith [min_le_left (u_h j) 0]
  have hu_all : ∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, u w = 0 := fun w ↦ by
    rw [euclidean_oneRing_const_of_center_le hlink hψ hψ' hdel hdel' hconf_euc hu_ge0 w, hu0]
  intro w
  by_cases hwi : w.1 = i
  · exact (congrArg u_h (Subtype.ext hwi)).trans huh0
  · have hnorm_w : ‖z' w‖ = ‖z w‖ := by
      rw [hbd_comp hwi, hu_all i₀, hu_all w, add_zero, zero_div, Real.exp_zero, one_mul]
    rw [huh_eq w, hu_all w, hnorm_w,
      div_self (one_sub_sq_norm_pos_of_norm_lt_one (hz_ball w)).ne', Real.log_one, add_zero]

/-- Hyperbolic $1$-ring minimum principle (Lemma `\label{hmp}`): for any two Delaunay hyperbolic
geodesic embeddings `φ_h, φ'_h` of `oneRingComplex T i` that are hyperbolically discretely
conformal via `u_h`, `min_{w ∈ R_i} {u_h w, 0} ≥ min_{j ∈ ∂R_i} {u_h j, 0}`, and if `u_h` attains
`min_{w ∈ R_i} {u_h w, 0}` at the center vertex `⟨i, Or.inl rfl⟩`, then `u_h ≡ 0` on
`oneRingComplex T i`. -/
theorem hyperbolic_oneRing_min_principle {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle)
    {φ_h φ'_h : (oneRingComplex T i).Realization → PoincareDisc}
    (hφ_h : IsHyperbolicGeodesicEmbedding (oneRingComplex T i) φ_h)
    (hφ'_h : IsHyperbolicGeodesicEmbedding (oneRingComplex T i) φ'_h)
    (hdel_h : IsHyperbolicDelaunay (oneRingComplex T i) φ_h)
    (hdel'_h : IsHyperbolicDelaunay (oneRingComplex T i) φ'_h)
    {u_h : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℝ}
    (hconf : ∀ a b, (oneRingComplex T i).oneSkeleton.Adj a b →
      inducedHyperbolicMetric (oneRingComplex T i) φ'_h a b =
        hyperbolicConformalScale u_h (inducedHyperbolicMetric (oneRingComplex T i) φ_h) a b) :
    (∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v},
        ∃ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v},
          j.1 ≠ i ∧ min (u_h j) 0 ≤ min (u_h w) 0) ∧
      sInf ((fun j : {v : V // v = i ∨ T.oneSkeleton.Adj i v} ↦ min (u_h j) 0) ''
          {j | j.1 ≠ i}) ≤
        sInf (Set.range fun w ↦ min (u_h w) 0) ∧
      ((∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v},
          u_h ⟨i, Or.inl rfl⟩ ≤ min (u_h w) 0) →
        ∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, u_h w = 0) := by
  let _ : Finite {v : V // v = i ∨ T.oneSkeleton.Adj i v} :=
    finite_oneRing_vertices_of_isLinkCycle hlink
  let i₀ : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i, Or.inl rfl⟩
  let _ : Nonempty {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i₀⟩
  obtain ⟨b₀⟩ := nonempty_oneRing_boundary_of_isLinkCycle hlink
  obtain ⟨hstep_ex, hstep_zero⟩ :=
    hyperbolic_centered_step hlink hφ_h hφ'_h hdel_h hdel'_h hconf
  have hpt : ∀ w : {v : V // v = i ∨ T.oneSkeleton.Adj i v},
      ∃ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i ∧ min (u_h j) 0 ≤ min (u_h w) 0 :=
    fun w ↦ by
      by_cases hwi : w.1 = i
      · have hw_eq : w = i₀ := Subtype.ext hwi; subst hw_eq
        rcases le_or_gt (u_h i₀) 0 with hle | hgt
        · obtain ⟨j₀, hj₀⟩ := hstep_ex hle
          exact ⟨j₀.1, j₀.2, min_le_min_right 0 hj₀⟩
        · exact ⟨b₀.1, b₀.2, (min_le_right (u_h b₀.1) 0).trans_eq (min_eq_right hgt.le).symm⟩
      · exact ⟨w, hwi, le_rfl⟩
  have hinf : sInf ((fun j : {v : V // v = i ∨ T.oneSkeleton.Adj i v} ↦ min (u_h j) 0) ''
        {j | j.1 ≠ i}) ≤
      sInf (Set.range fun w ↦ min (u_h w) 0) := by
    have hbdd : BddBelow ((fun j : {v : V // v = i ∨ T.oneSkeleton.Adj i v} ↦ min (u_h j) 0) ''
        {j | j.1 ≠ i}) := (Set.toFinite _).bddBelow
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨j, hj, hle⟩ := hpt w
    exact (csInf_le hbdd ⟨j, hj, rfl⟩).trans hle
  refine ⟨hpt, hinf, fun hmin ↦ ?_⟩
  have hi_le : u_h i₀ ≤ 0 := (hmin i₀).trans (min_le_right _ _)
  exact hstep_zero (fun j _ ↦ by rw [min_eq_left hi_le]; exact hmin j) hi_le

/-- Ambient-complex wrapper for `hyperbolic_oneRing_min_principle` around an interior vertex `i`
(`(T.vertexLink i).IsLinkCycle`) for Delaunay hyperbolic geodesic embeddings
`φ_h, φ'_h : T.Realization → PoincareDisc`. -/
theorem hyperbolic_oneRing_min_principle_ambient {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle)
    {φ_h φ'_h : T.Realization → PoincareDisc}
    (hφ_h : IsHyperbolicGeodesicEmbedding T φ_h)
    (hφ'_h : IsHyperbolicGeodesicEmbedding T φ'_h)
    (hdel_h : IsHyperbolicDelaunay T φ_h)
    (hdel'_h : IsHyperbolicDelaunay T φ'_h)
    {u_h : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedHyperbolicMetric T φ'_h a b =
        hyperbolicConformalScale u_h (inducedHyperbolicMetric T φ_h) a b) :
    (∀ v : V, (v = i ∨ T.oneSkeleton.Adj i v) →
        ∃ j : V, T.oneSkeleton.Adj i j ∧ min (u_h j) 0 ≤ min (u_h v) 0) ∧
      sInf ((fun j ↦ min (u_h j) 0) '' {j : V | T.oneSkeleton.Adj i j}) ≤
        sInf ((fun v ↦ min (u_h v) 0) '' {v : V | v = i ∨ T.oneSkeleton.Adj i v}) ∧
      ((∀ v : V, (v = i ∨ T.oneSkeleton.Adj i v) → u_h i ≤ min (u_h v) 0) →
        ∀ v : V, (v = i ∨ T.oneSkeleton.Adj i v) → u_h v = 0) := by
  classical
  let ψ_h := φ_h ∘ (oneRingInclusion T i).realizationMap
  let ψ'_h := φ'_h ∘ (oneRingInclusion T i).realizationMap
  have hmet (g : T.Realization → PoincareDisc)
      (a b : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      inducedHyperbolicMetric (oneRingComplex T i)
          (g ∘ (oneRingInclusion T i).realizationMap) a b =
        inducedHyperbolicMetric T g a.1 b.1 := by
    simp only [inducedHyperbolicMetric_apply, Function.comp_apply,
      oneRingInclusion_realizationMap_vertex]
  have hmob (g : T.Realization → PoincareDisc)
      (a p q : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      mobiusCenteredMetric (oneRingComplex T i)
          (g ∘ (oneRingInclusion T i).realizationMap) a p q =
        mobiusCenteredMetric T g a.1 p.1 q.1 := by
    simp only [mobiusCenteredMetric_apply, Function.comp_apply,
      oneRingInclusion_realizationMap_vertex]
  have htri_amb {a b c : {v : V // v = i ∨ T.oneSkeleton.Adj i v}}
      (htri : IsTriangle (oneRingComplex T i) a b c) : IsTriangle T a.1 b.1 c.1 := by
    obtain ⟨hab, hbc, hca, hmem⟩ := isTriangle_iff.mp htri
    obtain ⟨_, τ, hτ, _, hsub⟩ := (mem_oneRingComplex_iff_image T i _).mp hmem
    refine isTriangle_iff.mpr ⟨Subtype.val_injective.ne hab, Subtype.val_injective.ne hbc,
      Subtype.val_injective.ne hca, (T.isRelLowerSet_faces hτ).2 ?_ (by simp)⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hsub (Finset.mem_image_of_mem _ (by simp))
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact hsub (Finset.mem_image_of_mem _ (by simp))
      · rw [Finset.mem_singleton.mp hx2]
        exact hsub (Finset.mem_image_of_mem _ (by simp))
  have hdelR (g : T.Realization → PoincareDisc) (hd : IsHyperbolicDelaunay T g) :
      IsHyperbolicDelaunay (oneRingComplex T i)
        (g ∘ (oneRingInclusion T i).realizationMap) := by
    intro a b k₁ k₂ hne hk₁ hk₂
    have hang (k : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
        triAngle (mobiusCenteredMetric (oneRingComplex T i)
            (g ∘ (oneRingInclusion T i).realizationMap) a) k a b =
          triAngle (mobiusCenteredMetric T g a.1) k.1 a.1 b.1 := by
      simp only [triAngle_def, triCosAngle_def, hmob]
    rw [hang k₁, hang k₂]
    exact hd a.1 b.1 k₁.1 k₂.1 (Subtype.val_injective.ne hne) (htri_amb hk₁) (htri_amb hk₂)
  have hconfR : ∀ a b, (oneRingComplex T i).oneSkeleton.Adj a b →
      inducedHyperbolicMetric (oneRingComplex T i) ψ'_h a b =
        hyperbolicConformalScale (u_h ∘ Subtype.val)
          (inducedHyperbolicMetric (oneRingComplex T i) ψ_h) a b := by
    intro a b hadj
    rw [hmet φ'_h a b, hconf a.1 b.1 (oneSkeleton_adj_of_oneRingComplex_adj hadj)]
    simp only [hyperbolicConformalScale_apply, Function.comp_apply, ← hmet φ_h a b]; rfl
  obtain ⟨hpt, hinf, hzero⟩ := hyperbolic_oneRing_min_principle hlink
    (IsHyperbolicGeodesicEmbedding.comp_oneRingInclusion hφ_h i)
    (IsHyperbolicGeodesicEmbedding.comp_oneRingInclusion hφ'_h i)
    (hdelR φ_h hdel_h) (hdelR φ'_h hdel'_h) hconfR
  have hset1 : (Set.range fun w : {v : V // v = i ∨ T.oneSkeleton.Adj i v} ↦ min (u_h w.1) 0) =
      (fun v ↦ min (u_h v) 0) '' {v : V | v = i ∨ T.oneSkeleton.Adj i v} := by
    ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.1, w.2, hw⟩, fun ⟨v, hv, hx⟩ ↦ ⟨⟨v, hv⟩, hx⟩⟩
  have hset2 : ((fun j : {v : V // v = i ∨ T.oneSkeleton.Adj i v} ↦ min (u_h j.1) 0) ''
        {j | j.1 ≠ i}) = (fun j ↦ min (u_h j) 0) '' {j : V | T.oneSkeleton.Adj i j} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j.1, j.2.resolve_left hj, hx⟩,
      fun ⟨j, hadj, hx⟩ ↦ ⟨⟨j, Or.inr hadj⟩, hadj.ne.symm, hx⟩⟩
  refine ⟨fun v hv ↦ ?_, by simpa only [Function.comp_apply, hset1, hset2] using hinf,
    fun hle v hv ↦ ?_⟩
  · obtain ⟨j, hj_ne, hle⟩ := hpt ⟨v, hv⟩
    exact ⟨j.1, j.2.resolve_left hj_ne, hle⟩
  · exact hzero (fun w ↦ hle w.1 w.2) ⟨v, hv⟩

end HyperbolicOneRingMaxPrinciple

/-! ### 2. Compact Surface Hyperbolic Minimum Principle and Sharp Propagation (Lemma 3.4) -/

section HyperbolicCompactMaxPrinciple

variable {V : Type*}

/-- Every nonempty finite locally finite triangulated surface admitting a hyperbolic geodesic
embedding `φ_h : T.Realization → TauCeti.PoincareDisc` has a nonempty set of boundary vertices
`boundaryVertices T Set.univ`. -/
theorem boundaryVertices_nonempty_of_fintype_hyperbolicGeodesicEmbedding [Finite V] [Nonempty V]
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ_h : T.Realization → PoincareDisc} (hφ_h : IsHyperbolicGeodesicEmbedding T φ_h) :
    (boundaryVertices T Set.univ).Nonempty :=
  boundaryVertices_nonempty_of_fintype_geodesicEmbedding hsurf hφ_h.klein_isGeodesicEmbedding

/-- Unconditional compact-surface hyperbolic minimum principle (Lemma 3.4, inequality part):
for any finite nonempty locally finite triangulated surface `T` and any two Delaunay hyperbolic
geodesic embeddings `φ_h, φ'_h` hyperbolically discretely conformal via `u_h`, every vertex
`v : V` satisfies `min (u_h b) 0 ≤ min (u_h v) 0` for some boundary vertex
`b ∈ boundaryVertices T Set.univ`. -/
theorem hyperbolic_compact_min_principle [Fintype V] [Nonempty V]
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ_h φ'_h : T.Realization → PoincareDisc}
    (hφ_h : IsHyperbolicGeodesicEmbedding T φ_h)
    (hφ'_h : IsHyperbolicGeodesicEmbedding T φ'_h)
    (hdel_h : IsHyperbolicDelaunay T φ_h)
    (hdel'_h : IsHyperbolicDelaunay T φ'_h)
    {u_h : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedHyperbolicMetric T φ'_h a b =
        hyperbolicConformalScale u_h (inducedHyperbolicMetric T φ_h) a b) :
    (∀ v : V, ∃ b ∈ boundaryVertices T Set.univ, min (u_h b) 0 ≤ min (u_h v) 0) ∧
      (Set.toFinite (boundaryVertices T Set.univ)).toFinset.inf'
          ((Set.toFinite (boundaryVertices T Set.univ)).toFinset_nonempty.mpr
            (boundaryVertices_nonempty_of_fintype_hyperbolicGeodesicEmbedding hsurf hφ_h))
          (fun b ↦ min (u_h b) 0) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun v ↦ min (u_h v) 0) := by
  classical
  obtain ⟨v₀, -, hv₀_min⟩ := Finset.univ.exists_min_image u_h Finset.univ_nonempty
  obtain ⟨b₀, hb₀⟩ := boundaryVertices_nonempty_of_fintype_hyperbolicGeodesicEmbedding hsurf hφ_h
  have hpt : ∀ v : V, ∃ b ∈ boundaryVertices T Set.univ, min (u_h b) 0 ≤ min (u_h v) 0 := by
    rcases le_or_gt 0 (u_h v₀) with hnn | hneg
    · exact fun v ↦ ⟨b₀, hb₀,
        (min_le_right (u_h b₀) 0).trans (le_min (hnn.trans (hv₀_min v (Finset.mem_univ v))) le_rfl)⟩
    · have hv₀_bd : v₀ ∈ boundaryVertices T Set.univ := by
        refine mem_boundaryVertices_iff.mpr ⟨Set.mem_univ v₀, fun hinner ↦ ?_⟩
        have hlink := isInnerVertex_univ_iff.mp hinner
        have hzero := (hyperbolic_oneRing_min_principle_ambient hlink hφ_h hφ'_h hdel_h hdel'_h
          hconf).2.2 (fun v _ ↦ le_min (hv₀_min v (Finset.mem_univ v)) hneg.le) v₀ (Or.inl rfl)
        exact hneg.ne hzero
      exact fun v ↦ ⟨v₀, hv₀_bd, min_le_min_right 0 (hv₀_min v (Finset.mem_univ v))⟩
  refine ⟨hpt, Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ ?_⟩
  obtain ⟨b, hb, hle⟩ := hpt v
  exact (Finset.inf'_le (f := fun x ↦ min (u_h x) 0) ((Set.toFinite _).mem_toFinset.mpr hb)).trans
    hle

/-- Sharp interior-reachability propagation of vanishing for hyperbolic discrete conformality: if
an interior vertex `i₀ ∈ innerVertices T Set.univ` satisfies `u_h i₀ ≤ min (u_h v) 0` for all
`v : V`, then `u_h = 0` throughout the interior-reachable component `S` of `i₀` and on all
$1$-skeleton neighbors of `S`. -/
theorem hyperbolic_compact_zero_on_interior_closure
    {T : AbstractSimplicialComplex V}
    {φ_h φ'_h : T.Realization → PoincareDisc}
    (hφ_h : IsHyperbolicGeodesicEmbedding T φ_h)
    (hφ'_h : IsHyperbolicGeodesicEmbedding T φ'_h)
    (hdel_h : IsHyperbolicDelaunay T φ_h)
    (hdel'_h : IsHyperbolicDelaunay T φ'_h)
    {u_h : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedHyperbolicMetric T φ'_h a b =
        hyperbolicConformalScale u_h (inducedHyperbolicMetric T φ_h) a b)
    {i₀ : V} (hi₀ : i₀ ∈ innerVertices T Set.univ)
    (hmin : ∀ v : V, u_h i₀ ≤ min (u_h v) 0) :
    let S : Set V := {w ∈ innerVertices T Set.univ |
      Relation.ReflTransGen
        (fun a b ↦ a ∈ innerVertices T Set.univ ∧ b ∈ innerVertices T Set.univ ∧
          T.oneSkeleton.Adj a b) i₀ w}
    i₀ ∈ S ∧ (∀ w ∈ S, u_h w = 0) ∧ ∀ w ∈ S, ∀ z : V, T.oneSkeleton.Adj w z → u_h z = 0 := by
  intro S
  have hstep_init : u_h i₀ = 0 := by
    have hlink₀ : (T.vertexLink i₀).IsLinkCycle :=
      isInnerVertex_univ_iff.mp (mem_innerVertices_iff.mp hi₀)
    exact (hyperbolic_oneRing_min_principle_ambient hlink₀ hφ_h hφ'_h hdel_h hdel'_h
      hconf).2.2 (fun v _ ↦ hmin v) i₀ (Or.inl rfl)
  have hnn : ∀ v : V, 0 ≤ min (u_h v) 0 := fun v ↦ by linarith [hmin v, hstep_init]
  have hstep : ∀ {a : V}, a ∈ innerVertices T Set.univ → u_h a = 0 →
      ∀ z : V, T.oneSkeleton.Adj a z → u_h z = 0 := fun {a} ha hua z hadj ↦ by
    have hlink_a : (T.vertexLink a).IsLinkCycle :=
      isInnerVertex_univ_iff.mp (mem_innerVertices_iff.mp ha)
    exact (hyperbolic_oneRing_min_principle_ambient hlink_a hφ_h hφ'_h hdel_h hdel'_h
      hconf).2.2 (fun v _ ↦ by rw [hua]; exact hnn v) z (Or.inr hadj)
  have hS_eq : ∀ w ∈ S, u_h w = 0 := by
    rintro w ⟨-, hw_rel⟩
    induction hw_rel with
    | refl => exact hstep_init
    | @tail b c _ hbc ih => exact hstep hbc.1 ih c hbc.2.2
  exact ⟨⟨hi₀, Relation.ReflTransGen.refl⟩, hS_eq, fun w hw z hadj ↦ hstep hw.1 (hS_eq w hw) z hadj⟩

/-- Sharp global vanishing criterion (repaired equality part of Lemma 3.4): if an interior vertex
`i₀ ∈ innerVertices T Set.univ` attains `u_h i₀ ≤ min (u_h v) 0` for all `v : V`,
`innerVertices T Set.univ` is connected in the induced $1$-skeleton, and every vertex belongs to or
has a neighbor in `innerVertices T Set.univ` (no chordal boundary flap), then `u_h ≡ 0` on `V`. -/
theorem hyperbolic_compact_zero_of_interior_min
    {T : AbstractSimplicialComplex V}
    {φ_h φ'_h : T.Realization → PoincareDisc}
    (hφ_h : IsHyperbolicGeodesicEmbedding T φ_h)
    (hφ'_h : IsHyperbolicGeodesicEmbedding T φ'_h)
    (hdel_h : IsHyperbolicDelaunay T φ_h)
    (hdel'_h : IsHyperbolicDelaunay T φ'_h)
    {u_h : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedHyperbolicMetric T φ'_h a b =
        hyperbolicConformalScale u_h (inducedHyperbolicMetric T φ_h) a b)
    (hconn : (T.oneSkeleton.induce (innerVertices T Set.univ)).Preconnected)
    (hflap : ∀ v : V,
      v ∈ innerVertices T Set.univ ∨ ∃ w ∈ innerVertices T Set.univ, T.oneSkeleton.Adj v w)
    (hex : ∃ i₀ ∈ innerVertices T Set.univ, ∀ v : V, u_h i₀ ≤ min (u_h v) 0) :
    ∀ v : V, u_h v = 0 := by
  obtain ⟨i₀, hi₀, hmin⟩ := hex
  obtain ⟨-, hcl1, hcl2⟩ :=
    hyperbolic_compact_zero_on_interior_closure hφ_h hφ'_h hdel_h hdel'_h hconf hi₀ hmin
  have hwalk_rel : ∀ {x y : innerVertices T Set.univ},
      (T.oneSkeleton.induce (innerVertices T Set.univ)).Walk x y →
      Relation.ReflTransGen
        (fun a b ↦ a ∈ innerVertices T Set.univ ∧ b ∈ innerVertices T Set.univ ∧
          T.oneSkeleton.Adj a b) x.1 y.1 := by
    intro x y p
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons a b c hadj _ ih =>
      exact (Relation.ReflTransGen.single ⟨a.2, b.2, hadj⟩).trans ih
  have hmem_S : ∀ w ∈ innerVertices T Set.univ,
      w ∈ {w ∈ innerVertices T Set.univ |
        Relation.ReflTransGen
          (fun a b ↦ a ∈ innerVertices T Set.univ ∧ b ∈ innerVertices T Set.univ ∧
            T.oneSkeleton.Adj a b) i₀ w} := fun w hw ↦ by
    obtain ⟨p⟩ := hconn ⟨i₀, hi₀⟩ ⟨w, hw⟩
    exact ⟨hw, hwalk_rel p⟩
  intro v
  rcases hflap v with hv | ⟨w, hw, hadj⟩
  · exact hcl1 v (hmem_S v hv)
  · exact hcl2 w (hmem_S w hw) v hadj.symm

end HyperbolicCompactMaxPrinciple

end Papers.arxiv_2208_04304
