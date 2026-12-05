module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Miller Hillberg, Erik Krohn, Alex
   Pahlow, "On the Complexity of Half-Guarding Monotone Polygons", arXiv:2204.13143,
   https://arxiv.org/abs/2204.13143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13143.ReductionDef

/-!
# Parameter Bounds, Visibility Helpers, and Block Geometry (`arXiv:2204.13143`)

Provides general piecewise-linear interval/edge evaluators, target-convexity/triangle/quad
visibility lemmas, floor/ceiling pocket forcing lemmas, polarity-unified round coordinates
(`yLoc`), exact real-valued parameter bounds, and per-block sorting and coordinate bounds for
the 3-SAT reduction polygon of Section 3 (Theorem 5).

## Main definitions

* `Papers.arxiv_2204_13143.yLoc`: round-parity vertical sign flip.
* `Papers.arxiv_2204_13143.gadBx`, `Papers.arxiv_2204_13143.xC3R`,
  `Papers.arxiv_2204_13143.yAncR`: real-valued landmark coordinates.

## Main results

* `Papers.arxiv_2204_13143.evalPL_le_of_interval`,
  `Papers.arxiv_2204_13143.evalPL_ge_of_interval`,
  `Papers.arxiv_2204_13143.evalPL_eq_line_of_no_vertex_between`: piecewise-linear bounds.
* `Papers.arxiv_2204_13143.halfSees_target_vertical_between`,
  `Papers.arxiv_2204_13143.halfSees_of_mem_segment`,
  `Papers.arxiv_2204_13143.halfSees_quad`: target-convexity visibility helpers.
* `Papers.arxiv_2204_13143.halfSees_floor_pocket_imp`,
  `Papers.arxiv_2204_13143.halfSees_ceil_pocket_imp`: pocket-visibility forcing lemmas.
* `Papers.arxiv_2204_13143.roundMain_pairwise_and_bounds`,
  `Papers.arxiv_2204_13143.roundOpp_pairwise_and_bounds`: per-round chain sorting and bounds.
-/

public section

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL

/-! ### General Piecewise-Linear Chain Helpers -/

theorem pairwise_flatMap_range {N : ℕ} {f : ℕ → List (ℝ × ℝ)} {lo hi : ℕ → ℝ}
    (hf : ∀ i < N, (f i).Pairwise (fun a b ↦ a.1 < b.1))
    (hbounds : ∀ i < N, ∀ p ∈ f i, lo i ≤ p.1 ∧ p.1 ≤ hi i)
    (hsep : ∀ i j, i < j → j < N → hi i < lo j) :
    ((List.range N).flatMap f).Pairwise (fun a b ↦ a.1 < b.1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
    refine ⟨ih (fun i hi ↦ hf i (by omega)) (fun i hi ↦ hbounds i (by omega))
      (fun i j hij hj ↦ hsep i j hij (by omega)), hf N (by omega), ?_⟩
    intro a ha b hb
    rw [List.mem_flatMap] at ha
    rcases ha with ⟨i, hi, ha⟩
    rw [List.mem_range] at hi
    have ha' := (hbounds i (by omega) a ha).2
    have hb' := (hbounds N (by omega) b hb).1
    exact lt_of_le_of_lt ha' (lt_of_lt_of_le (hsep i N hi (by omega)) hb')

private theorem active_edge_within_interval {pts : List (ℝ × ℝ)}
    (hs : pts.Pairwise (fun a b ↦ a.1 < b.1))
    {a b : ℝ × ℝ} (ha : a ∈ pts) (hb : b ∈ pts) {x : ℝ}
    (hax : a.1 < x) (hxb : x < b.1) :
    ∃ (i : ℕ) (hi : i + 1 < pts.length),
      a.1 ≤ pts[i].1 ∧ pts[i].1 ≤ x ∧ x ≤ pts[i + 1].1 ∧ pts[i + 1].1 ≤ b.1 := by
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  have h2 : 2 ≤ pts.length := by
    have hne : ia ≠ ib := by intro h; subst h; linarith
    omega
  have hne := List.ne_nil_of_length_pos (by omega : 0 < pts.length)
  have hhead : (pts.head hne).1 ≤ x := by
    rw [List.head_eq_getElem]
    exact (sorted_x_le_of_le hs (by omega) hia (Nat.zero_le _)).trans hax.le
  have hlast : x ≤ (pts.getLast hne).1 := by
    rw [List.getLast_eq_getElem]
    exact hxb.le.trans (sorted_x_le_of_le hs hib (by omega) (by omega))
  obtain ⟨i, hi, hi1, hi2⟩ := exists_edge_of_mem_Icc h2 hs hhead hlast
  have hage : pts[ia].1 ≤ pts[i].1 := by
    by_contra hlt
    push Not at hlt
    have h1 : i < ia := by
      by_contra hge; push Not at hge
      have := sorted_x_le_of_le hs hia (by omega) hge; linarith
    have h2' : ia < i + 1 := by
      by_contra hge; push Not at hge
      have := sorted_x_le_of_le hs hi hia hge; linarith
    omega
  have hble : pts[i + 1].1 ≤ pts[ib].1 := by
    by_contra hlt
    push Not at hlt
    have h1 : i < ib := by
      by_contra hge; push Not at hge
      have := sorted_x_le_of_le hs hib (by omega) hge; linarith
    have h2' : ib < i + 1 := by
      by_contra hge; push Not at hge
      have := sorted_x_le_of_le hs hi hib hge; linarith
    omega
  exact ⟨i, hi, hage, hi1, hi2, hble⟩

theorem evalPL_le_of_interval {pts : List (ℝ × ℝ)} (hs : pts.Pairwise (fun a b ↦ a.1 < b.1))
    {a b : ℝ × ℝ} (ha : a ∈ pts) (hb : b ∈ pts) {x M : ℝ}
    (hx1 : a.1 ≤ x) (hx2 : x ≤ b.1)
    (hM : ∀ v ∈ pts, a.1 ≤ v.1 → v.1 ≤ b.1 → v.2 ≤ M) :
    evalPL pts x ≤ M := by
  simp only [evalPL_eq_evalPLField]
  rcases eq_or_lt_of_le hx1 with rfl | hax
  · rw [evalPLField_mem hs ha]; exact hM a ha le_rfl hx2
  rcases eq_or_lt_of_le hx2 with rfl | hxb
  · rw [evalPLField_mem hs hb]; exact hM b hb hax.le le_rfl
  obtain ⟨i, hi, hage, hi1, hi2, hble⟩ := active_edge_within_interval hs ha hb hax hxb
  have hp1 : pts[i].2 ≤ M := hM pts[i] (List.getElem_mem _) hage (hi1.trans hxb.le)
  have hp2 : pts[i + 1].2 ≤ M := hM pts[i + 1] (List.getElem_mem _) (hax.le.trans hi2) hble
  have hdx : 0 < pts[i + 1].1 - pts[i].1 :=
    sub_pos.mpr (pairwise_lt_getElem hs (by omega) hi (by omega))
  rw [evalPLField_on_edge hs hi hi1 hi2]
  have ht0 : 0 ≤ (x - pts[i].1) / (pts[i + 1].1 - pts[i].1) :=
    div_nonneg (sub_nonneg.mpr hi1) hdx.le
  have ht1 : (x - pts[i].1) / (pts[i + 1].1 - pts[i].1) ≤ 1 :=
    (div_le_one hdx).mpr (by linarith)
  nlinarith

theorem evalPL_ge_of_interval {pts : List (ℝ × ℝ)} (hs : pts.Pairwise (fun a b ↦ a.1 < b.1))
    {a b : ℝ × ℝ} (ha : a ∈ pts) (hb : b ∈ pts) {x m : ℝ}
    (hx1 : a.1 ≤ x) (hx2 : x ≤ b.1)
    (hm : ∀ v ∈ pts, a.1 ≤ v.1 → v.1 ≤ b.1 → m ≤ v.2) :
    m ≤ evalPL pts x := by
  simp only [evalPL_eq_evalPLField]
  rcases eq_or_lt_of_le hx1 with rfl | hax
  · rw [evalPLField_mem hs ha]; exact hm a ha le_rfl hx2
  rcases eq_or_lt_of_le hx2 with rfl | hxb
  · rw [evalPLField_mem hs hb]; exact hm b hb hax.le le_rfl
  obtain ⟨i, hi, hage, hi1, hi2, hble⟩ := active_edge_within_interval hs ha hb hax hxb
  have hp1 : m ≤ pts[i].2 := hm pts[i] (List.getElem_mem _) hage (hi1.trans hxb.le)
  have hp2 : m ≤ pts[i + 1].2 := hm pts[i + 1] (List.getElem_mem _) (hax.le.trans hi2) hble
  have hdx : 0 < pts[i + 1].1 - pts[i].1 :=
    sub_pos.mpr (pairwise_lt_getElem hs (by omega) hi (by omega))
  rw [evalPLField_on_edge hs hi hi1 hi2]
  have ht0 : 0 ≤ (x - pts[i].1) / (pts[i + 1].1 - pts[i].1) :=
    div_nonneg (sub_nonneg.mpr hi1) hdx.le
  have ht1 : (x - pts[i].1) / (pts[i + 1].1 - pts[i].1) ≤ 1 :=
    (div_le_one hdx).mpr (by linarith)
  nlinarith

theorem evalPL_eq_line_of_no_vertex_between {pts : List (ℝ × ℝ)}
    (hs : pts.Pairwise (fun a b ↦ a.1 < b.1))
    {a b : ℝ × ℝ} (ha : a ∈ pts) (hb : b ∈ pts) (hab : a.1 < b.1)
    (hno : ∀ v ∈ pts, ¬ (a.1 < v.1 ∧ v.1 < b.1))
    {x : ℝ} (hx1 : a.1 ≤ x) (hx2 : x ≤ b.1) :
    evalPL pts x = a.2 + (b.2 - a.2) * ((x - a.1) / (b.1 - a.1)) := by
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  have hlt : ia < ib := by
    by_contra hge; push Not at hge
    have := sorted_x_le_of_le hs hib hia hge; linarith
  have hadj : ib = ia + 1 := by
    by_contra hne
    have hmid : ia + 1 < ib := by omega
    have hv1 : pts[ia].1 < pts[ia + 1].1 := pairwise_lt_getElem hs hia (by omega) (by omega)
    have hv2 : pts[ia + 1].1 < pts[ib].1 := pairwise_lt_getElem hs (by omega) hib hmid
    exact hno pts[ia + 1] (List.getElem_mem _) ⟨hv1, hv2⟩
  subst hadj
  exact evalPLField_on_edge hs hib hx1 hx2

/-! ### Shared Visibility Helpers -/

/-- Vertical convexity of visibility in the target point. -/
theorem halfSees_target_vertical_between (C : XMonotoneChains)
    {g q₁ q₂ q : EuclideanSpace ℝ (Fin 2)}
    (h1 : HalfSees C.toSimplePolygon g q₁) (h2 : HalfSees C.toSimplePolygon g q₂)
    (hq : q ∈ C.region) (hx1 : q₁ 0 = q 0) (hx2 : q₂ 0 = q 0)
    (hy1 : q₁ 1 ≤ q 1) (hy2 : q 1 ≤ q₂ 1) :
    HalfSees C.toSimplePolygon g q := by
  have hreg := C.polygonRegion_toSimplePolygon
  have hg_reg : g ∈ C.region := hreg ▸ ((halfSees_iff _ _ _).mp h1).1
  have hq1_reg : q₁ ∈ C.region := hreg ▸ ((halfSees_iff _ _ _).mp h1).2.1
  have hq2_reg : q₂ ∈ C.region := hreg ▸ ((halfSees_iff _ _ _).mp h2).2.1
  have hgx : g 0 ≤ q 0 := hx1 ▸ ((halfSees_iff _ _ _).mp h1).2.2.1
  rcases eq_or_lt_of_le hgx with heq | hlt
  · exact halfSees_same_x C.toSimplePolygon_isXMonotone (hreg ▸ hg_reg) (hreg ▸ hq) heq
  · have hv1 := (halfSees_iff_vertices C hg_reg hq1_reg (hx1 ▸ hlt)).mp h1
    have hv2 := (halfSees_iff_vertices C hg_reg hq2_reg (hx2 ▸ hlt)).mp h2
    rw [halfSees_iff_vertices C hg_reg hq hlt]
    refine ⟨fun v hv hgv hvq ↦ ?_, fun u hu hgu huq ↦ ?_⟩
    · have hvle := hv1.1 v hv hgv (hx1.symm ▸ hvq)
      have hdx : 0 < q 0 - g 0 := sub_pos.mpr hlt
      have hdt : 0 ≤ (v.1 - g 0) / (q 0 - g 0) := div_nonneg (sub_nonneg.mpr hgv.le) hdx.le
      simp only [lineHeight_eq] at hvle ⊢
      rw [hx1] at hvle
      have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_right hy1 (g 1)) hdt
      linarith
    · have hule := hv2.2 u hu hgu (hx2.symm ▸ huq)
      have hdx : 0 < q 0 - g 0 := sub_pos.mpr hlt
      have hdt : 0 ≤ (u.1 - g 0) / (q 0 - g 0) := div_nonneg (sub_nonneg.mpr hgu.le) hdx.le
      simp only [lineHeight_eq] at hule ⊢
      rw [hx2] at hule
      have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_right hy2 (g 1)) hdt
      linarith

private theorem convex_mem_region_of_vertical (C : XMonotoneChains)
    {pA pB r : EuclideanSpace ℝ (Fin 2)}
    (hpA : pA ∈ C.region) (hpB : pB ∈ C.region)
    (hxA : pA 0 = r 0) (hxB : pB 0 = r 0)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hyr : r 1 = (1 - u) * pA 1 + u * pB 1) :
    r ∈ C.region := by
  rw [C.mem_region_iff] at hpA hpB ⊢
  rw [← hxA]
  have hB1 : C.floorFun (pA 0) ≤ pB 1 := by rw [hxA, ← hxB]; exact hpB.2.2.1
  have hB2 : pB 1 ≤ C.ceilFun (pA 0) := by rw [hxA, ← hxB]; exact hpB.2.2.2
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  refine ⟨hpA.1, hpA.2.1, ?_, ?_⟩
  · rw [hyr]
    have h1 := mul_le_mul_of_nonneg_left hpA.2.2.1 h1u
    have h2 := mul_le_mul_of_nonneg_left hB1 hu0
    linarith
  · rw [hyr]
    have h1 := mul_le_mul_of_nonneg_left hpA.2.2.2 h1u
    have h2 := mul_le_mul_of_nonneg_left hB2 hu0
    linarith

/-- Triangle visibility on an `$x$-monotone` polygon: if `g` sees `q₁` and `q₂`, and `q₁` sees
`q₂`, then `g` sees every point on the closed segment `segment ℝ q₁ q₂`. -/
theorem halfSees_of_mem_segment (C : XMonotoneChains) {g q₁ q₂ q : EuclideanSpace ℝ (Fin 2)}
    (h1 : HalfSees C.toSimplePolygon g q₁) (h2 : HalfSees C.toSimplePolygon g q₂)
    (h12 : HalfSees C.toSimplePolygon q₁ q₂) (hq : q ∈ segment ℝ q₁ q₂) :
    HalfSees C.toSimplePolygon g q := by
  have hreg := C.polygonRegion_toSimplePolygon
  rw [halfSees_iff, hreg] at h1 h2 h12 ⊢
  rcases hq with ⟨a, b, ha, hb, hab, rfl⟩
  have hq_reg : a • q₁ + b • q₂ ∈ C.region := h12.2.2.2 ⟨a, b, ha, hb, hab, rfl⟩
  have hgx : g 0 ≤ (a • q₁ + b • q₂) 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have m1 := mul_le_mul_of_nonneg_left h1.2.2.1 ha
    have m2 := mul_le_mul_of_nonneg_left h2.2.2.1 hb
    have hg_eq : g 0 = (a + b) * g 0 := by rw [hab, one_mul]
    linarith
  refine ⟨h1.1, hq_reg, hgx, ?_⟩
  rintro r ⟨s, t, hs, ht, hst, rfl⟩
  set rx := (s • g + t • (a • q₁ + b • q₂)) 0
  set ry := (s • g + t • (a • q₁ + b • q₂)) 1
  have hrx : rx = s * g 0 + t * a * q₁ 0 + t * b * q₂ 0 := by
    simp only [rx, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hry : ry = s * g 1 + t * a * q₁ 1 + t * b * q₂ 1 := by
    simp only [ry, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hta : 0 ≤ t * a := mul_nonneg ht ha
  have htb : 0 ≤ t * b := mul_nonneg ht hb
  have hsum_w : s + t * a + t * b = 1 := by
    have : s + t * (a + b) = 1 := by rw [hab, mul_one]; exact hst
    linarith
  have hrx_lo : g 0 ≤ rx := by
    rw [hrx]
    have m1 := mul_le_mul_of_nonneg_left h1.2.2.1 hta
    have m2 := mul_le_mul_of_nonneg_left h2.2.2.1 htb
    have hg_eq : g 0 = (s + t * a + t * b) * g 0 := by rw [hsum_w, one_mul]
    linarith
  have hrx_hi : rx ≤ q₂ 0 := by
    rw [hrx]
    have m0 := mul_le_mul_of_nonneg_left h2.2.2.1 hs
    have m1 := mul_le_mul_of_nonneg_left h12.2.2.1 hta
    have hq2_eq : q₂ 0 = (s + t * a + t * b) * q₂ 0 := by rw [hsum_w, one_mul]
    linarith
  by_cases hcase : rx ≤ q₁ 0
  · rcases eq_or_lt_of_le h1.2.2.1 with hgx1 | hgx1
    · have hrx_eq : rx = g 0 := le_antisymm (hcase.trans hgx1.ge) hrx_lo
      have htb0 : t * b * (q₂ 0 - g 0) = 0 := by
        have hg_eq : g 0 = (s + t * a + t * b) * g 0 := by rw [hsum_w, one_mul]
        rw [hrx, ← hgx1] at hrx_eq; linarith
      rcases eq_or_lt_of_le h2.2.2.1 with hgx2 | hgx2
      · refine convex_mem_region_of_vertical C h1.1 hq_reg hrx_eq.symm ?_ ht (by linarith) ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← hgx1, ← hgx2]
          have h1' : a * g 0 + b * g 0 = g 0 := by rw [← add_mul, hab, one_mul]
          have h2' : s * g 0 + t * g 0 = g 0 := by rw [← add_mul, hst, one_mul]
          rw [h1', h2']
        · have hs_eq : s = 1 - t := by linarith
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs_eq]
      · have htb_eq : t * b = 0 := (mul_eq_zero.mp htb0).resolve_right (sub_ne_zero.mpr hgx2.ne')
        refine convex_mem_region_of_vertical C h1.1 h1.2.1 hrx_eq.symm
          (hgx1.symm.trans hrx_eq.symm) hta (by linarith) ?_
        have hs_eq : s = 1 - t * a := by linarith
        change ry = _; rw [hry, htb_eq, hs_eq]; ring
    · have hdx1 : 0 < q₁ 0 - g 0 := sub_pos.mpr hgx1
      have hdx2 : 0 < q₂ 0 - g 0 := sub_pos.mpr (lt_of_lt_of_le hgx1 h12.2.2.1)
      by_cases hrx0 : rx = g 0
      · have hta_dx : t * a * (q₁ 0 - g 0) + t * b * (q₂ 0 - g 0) = 0 := by
          have hg_eq : g 0 = (s + t * a + t * b) * g 0 := by rw [hsum_w, one_mul]
          rw [hrx] at hrx0; linarith
        have m1 : 0 ≤ t * a * (q₁ 0 - g 0) := mul_nonneg hta hdx1.le
        have m2 : 0 ≤ t * b * (q₂ 0 - g 0) := mul_nonneg htb hdx2.le
        have hta0 : t * a = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hdx1.ne'
        have htb0 : t * b = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hdx2.ne'
        refine convex_mem_region_of_vertical C h1.1 h1.1 hrx0.symm hrx0.symm le_rfl zero_le_one ?_
        have hs1 : s = 1 := by linarith
        change ry = _; rw [hry, hta0, htb0, hs1]; ring
      · have hrx_pos : 0 < rx - g 0 :=
          lt_of_le_of_ne (sub_nonneg.mpr hrx_lo) (Ne.symm (sub_ne_zero.mpr hrx0))
        set α₁ := (rx - g 0) / (q₁ 0 - g 0)
        set α₂ := (rx - g 0) / (q₂ 0 - g 0)
        set pA := (1 - α₁) • g + α₁ • q₁
        set pB := (1 - α₂) • g + α₂ • q₂
        have hpA : pA ∈ C.region := h1.2.2.2 ⟨1 - α₁, α₁,
          sub_nonneg.mpr ((div_le_one hdx1).mpr (by linarith)),
          div_nonneg hrx_pos.le hdx1.le, by ring, rfl⟩
        have hpB : pB ∈ C.region := h2.2.2.2 ⟨1 - α₂, α₂,
          sub_nonneg.mpr ((div_le_one hdx2).mpr (by linarith)),
          div_nonneg hrx_pos.le hdx2.le, by ring, rfl⟩
        have hxA : pA 0 = rx := by
          simp only [pA, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α₁]
          have : (rx - g 0) / (q₁ 0 - g 0) * (q₁ 0 - g 0) = rx - g 0 :=
            div_mul_cancel₀ _ hdx1.ne'
          linarith
        have hxB : pB 0 = rx := by
          simp only [pB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α₂]
          have : (rx - g 0) / (q₂ 0 - g 0) * (q₂ 0 - g 0) = rx - g 0 :=
            div_mul_cancel₀ _ hdx2.ne'
          linarith
        set u := (t * b * (q₂ 0 - g 0)) / (rx - g 0)
        have hsum : t * a * (q₁ 0 - g 0) + t * b * (q₂ 0 - g 0) = rx - g 0 := by
          have hg_eq : g 0 = (s + t * a + t * b) * g 0 := by rw [hsum_w, one_mul]
          linarith
        have hu0 : 0 ≤ u := div_nonneg (mul_nonneg htb hdx2.le) hrx_pos.le
        have hu1 : u ≤ 1 :=
          (div_le_one hrx_pos).mpr (by linarith [mul_nonneg hta hdx1.le])
        refine convex_mem_region_of_vertical C hpA hpB hxA hxB hu0 hu1 ?_
        have hu_mul : u * α₂ = t * b := by
          dsimp only [u, α₂]; field_simp [hrx_pos.ne', hdx2.ne']
        have h1u_mul : (1 - u) * α₁ = t * a := by
          have h1u : 1 - u = (t * a * (q₁ 0 - g 0)) / (rx - g 0) := by
            dsimp only [u]; field_simp [hrx_pos.ne']; linarith
          rw [h1u]; dsimp only [α₁]; field_simp [hrx_pos.ne', hdx1.ne']
        have hpA1 : pA 1 = g 1 + α₁ * (q₁ 1 - g 1) := by
          simp only [pA, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hpB1 : pB 1 = g 1 + α₂ * (q₂ 1 - g 1) := by
          simp only [pB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        change ry = _; rw [hpA1, hpB1, hry]
        have hlin : (1 - u) * (g 1 + α₁ * (q₁ 1 - g 1)) + u * (g 1 + α₂ * (q₂ 1 - g 1)) =
            g 1 + ((1 - u) * α₁) * (q₁ 1 - g 1) + (u * α₂) * (q₂ 1 - g 1) := by ring
        rw [hlin, h1u_mul, hu_mul]
        have hs_eq : s = 1 - t * a - t * b := by linarith
        rw [hs_eq]; ring
  · push Not at hcase
    have hdx12 : 0 < q₂ 0 - q₁ 0 := sub_pos.mpr (lt_of_lt_of_le hcase hrx_hi)
    have hdx2 : 0 < q₂ 0 - g 0 :=
      sub_pos.mpr (lt_of_le_of_lt h1.2.2.1 (lt_of_lt_of_le hcase hrx_hi))
    by_cases hrx2 : rx = q₂ 0
    · have hdiff : t * a * (q₂ 0 - q₁ 0) + s * (q₂ 0 - g 0) = 0 := by
        have hq2_eq : q₂ 0 = (s + t * a + t * b) * q₂ 0 := by rw [hsum_w, one_mul]
        rw [hrx] at hrx2; linarith
      have m1 : 0 ≤ t * a * (q₂ 0 - q₁ 0) := mul_nonneg hta hdx12.le
      have m2 : 0 ≤ s * (q₂ 0 - g 0) := mul_nonneg hs hdx2.le
      have hta0 : t * a = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hdx12.ne'
      have hs0 : s = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hdx2.ne'
      refine convex_mem_region_of_vertical C h2.2.1 h2.2.1 hrx2.symm hrx2.symm le_rfl zero_le_one ?_
      have htb1 : t * b = 1 := by linarith
      change ry = _; rw [hry, hs0, hta0, htb1]; ring
    · have hrx_pos : 0 < q₂ 0 - rx :=
        lt_of_le_of_ne (sub_nonneg.mpr hrx_hi) (Ne.symm (sub_ne_zero.mpr (Ne.symm hrx2)))
      set β₁ := (q₂ 0 - rx) / (q₂ 0 - q₁ 0)
      set β₂ := (q₂ 0 - rx) / (q₂ 0 - g 0)
      set pA := β₁ • q₁ + (1 - β₁) • q₂
      set pB := β₂ • g + (1 - β₂) • q₂
      have hpA : pA ∈ C.region := h12.2.2.2 ⟨β₁, 1 - β₁,
        div_nonneg hrx_pos.le hdx12.le,
        sub_nonneg.mpr ((div_le_one hdx12).mpr (by linarith)), by ring, rfl⟩
      have hpB : pB ∈ C.region := h2.2.2.2 ⟨β₂, 1 - β₂,
        div_nonneg hrx_pos.le hdx2.le,
        sub_nonneg.mpr ((div_le_one hdx2).mpr (by linarith)), by ring, rfl⟩
      have hxA : pA 0 = rx := by
        simp only [pA, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, β₁]
        have : (q₂ 0 - rx) / (q₂ 0 - q₁ 0) * (q₂ 0 - q₁ 0) = q₂ 0 - rx :=
          div_mul_cancel₀ _ hdx12.ne'
        linarith
      have hxB : pB 0 = rx := by
        simp only [pB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, β₂]
        have : (q₂ 0 - rx) / (q₂ 0 - g 0) * (q₂ 0 - g 0) = q₂ 0 - rx :=
          div_mul_cancel₀ _ hdx2.ne'
        linarith
      set u := (s * (q₂ 0 - g 0)) / (q₂ 0 - rx)
      have hsum : t * a * (q₂ 0 - q₁ 0) + s * (q₂ 0 - g 0) = q₂ 0 - rx := by
        have hq2_eq : q₂ 0 = (s + t * a + t * b) * q₂ 0 := by rw [hsum_w, one_mul]
        linarith
      have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hs hdx2.le) hrx_pos.le
      have hu1 : u ≤ 1 := (div_le_one hrx_pos).mpr (by linarith [mul_nonneg hta hdx12.le])
      refine convex_mem_region_of_vertical C hpA hpB hxA hxB hu0 hu1 ?_
      have hu_mul : u * β₂ = s := by
        dsimp only [u, β₂]; field_simp [hrx_pos.ne', hdx2.ne']
      have h1u_mul : (1 - u) * β₁ = t * a := by
        have h1u : 1 - u = (t * a * (q₂ 0 - q₁ 0)) / (q₂ 0 - rx) := by
          dsimp only [u]; field_simp [hrx_pos.ne']; linarith
        rw [h1u]; dsimp only [β₁]; field_simp [hrx_pos.ne', hdx12.ne']
      have hpA1 : pA 1 = q₂ 1 + β₁ * (q₁ 1 - q₂ 1) := by
        simp only [pA, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hpB1 : pB 1 = q₂ 1 + β₂ * (g 1 - q₂ 1) := by
        simp only [pB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      change ry = _; rw [hpA1, hpB1, hry]
      have hlin : (1 - u) * (q₂ 1 + β₁ * (q₁ 1 - q₂ 1)) + u * (q₂ 1 + β₂ * (g 1 - q₂ 1)) =
          q₂ 1 + ((1 - u) * β₁) * (q₁ 1 - q₂ 1) + (u * β₂) * (g 1 - q₂ 1) := by ring
      rw [hlin, h1u_mul, hu_mul]
      have htb_eq : t * b = 1 - s - t * a := by linarith
      rw [htb_eq]; ring

/-- Trapezoid/quad visibility: if `g` sees four corners `a₁, b₁, a₂, b₂` with `a₁ 0 = b₁ 0 ≤ q 0 ≤
a₂ 0 = b₂ 0`, `a₁` sees `a₂`, and `b₁` sees `b₂`, then `g` sees every `q ∈ C.region` between the
segments `a₁ a₂` and `b₁ b₂`. -/
theorem halfSees_quad (C : XMonotoneChains) {g a₁ b₁ a₂ b₂ q : EuclideanSpace ℝ (Fin 2)}
    (hga1 : HalfSees C.toSimplePolygon g a₁) (hgb1 : HalfSees C.toSimplePolygon g b₁)
    (hga2 : HalfSees C.toSimplePolygon g a₂) (hgb2 : HalfSees C.toSimplePolygon g b₂)
    (ha12 : HalfSees C.toSimplePolygon a₁ a₂) (hb12 : HalfSees C.toSimplePolygon b₁ b₂)
    (hq : q ∈ C.region)
    (hx1 : a₁ 0 = b₁ 0) (hx2 : a₂ 0 = b₂ 0) (h12 : a₁ 0 < a₂ 0)
    (hqx1 : a₁ 0 ≤ q 0) (hqx2 : q 0 ≤ a₂ 0)
    (hy1 : lineHeight a₁ a₂ (q 0) ≤ q 1) (hy2 : q 1 ≤ lineHeight b₁ b₂ (q 0)) :
    HalfSees C.toSimplePolygon g q := by
  set p1 := mkPlane (q 0) (lineHeight a₁ a₂ (q 0))
  set p2 := mkPlane (q 0) (lineHeight b₁ b₂ (q 0))
  have hp1_seg : p1 ∈ segment ℝ a₁ a₂ :=
    (mem_segment_iff_lineHeight h12).mpr ⟨⟨by simpa [p1] using hqx1, by simpa [p1] using hqx2⟩,
      by simp [p1]⟩
  have hp2_seg : p2 ∈ segment ℝ b₁ b₂ :=
    (mem_segment_iff_lineHeight (by linarith)).mpr
      ⟨⟨by simpa [p2, hx1] using hqx1, by simpa [p2, hx2] using hqx2⟩, by simp [p2]⟩
  have hs1 := halfSees_of_mem_segment C hga1 hga2 ha12 hp1_seg
  have hs2 := halfSees_of_mem_segment C hgb1 hgb2 hb12 hp2_seg
  exact halfSees_target_vertical_between C hs1 hs2 hq (by simp [p1]) (by simp [p2])
    (by simpa [p1] using hy1) (by simpa [p2] using hy2)

/-- Floor-pocket forcing lemma: seeing `(x₀ + η, y₀ - s * η)` past floor vertex `(x₀, y₀)` forces
`g 0 ≤ x₀ + η`, and if `g 0 < x₀` then `y₀ + s * (x₀ - g 0) ≤ g 1`. -/
theorem halfSees_floor_pocket_imp (C : XMonotoneChains) {g : EuclideanSpace ℝ (Fin 2)}
    {x₀ y₀ s η : ℝ} (hη : 0 < η) (hv : (x₀, y₀) ∈ C.floor)
    (hsees : HalfSees C.toSimplePolygon g (mkPlane (x₀ + η) (y₀ - s * η))) :
    g 0 ≤ x₀ + η ∧ (g 0 < x₀ → y₀ + s * (x₀ - g 0) ≤ g 1) := by
  have hreg := C.polygonRegion_toSimplePolygon
  have hle : g 0 ≤ x₀ + η := by
    have := ((halfSees_iff _ _ _).mp hsees).2.2.1; simpa using this
  refine ⟨hle, fun hlt ↦ ?_⟩
  have hg_reg : g ∈ C.region := hreg ▸ ((halfSees_iff _ _ _).mp hsees).1
  have hp_reg : mkPlane (x₀ + η) (y₀ - s * η) ∈ C.region :=
    hreg ▸ ((halfSees_iff _ _ _).mp hsees).2.1
  have hgx : g 0 < (mkPlane (x₀ + η) (y₀ - s * η)) 0 := by simp; linarith
  have hverts := (halfSees_iff_vertices C hg_reg hp_reg hgx).mp hsees
  have hblk := hverts.1 (x₀, y₀) hv hlt (by simp; linarith)
  simp only [lineHeight_eq, mkPlane_zero, mkPlane_one] at hblk
  have hden : 0 < x₀ + η - g 0 := by linarith
  have hmul : (y₀ - g 1) * (x₀ + η - g 0) ≤ (y₀ - s * η - g 1) * (x₀ - g 0) := by
    have h1 : y₀ - g 1 ≤ (y₀ - s * η - g 1) * ((x₀ - g 0) / (x₀ + η - g 0)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hden.le
    have h3 : (y₀ - s * η - g 1) * ((x₀ - g 0) / (x₀ + η - g 0)) * (x₀ + η - g 0) =
        (y₀ - s * η - g 1) * (x₀ - g 0) := by field_simp [hden.ne']
    linarith
  nlinarith

/-- Ceiling-pocket forcing lemma: seeing `(x₀ + η, y₀ + s * η)` past ceiling vertex `(x₀, y₀)`
forces `g 0 ≤ x₀ + η`, and if `g 0 < x₀` then `g 1 ≤ y₀ - s * (x₀ - g 0)`. -/
theorem halfSees_ceil_pocket_imp (C : XMonotoneChains) {g : EuclideanSpace ℝ (Fin 2)}
    {x₀ y₀ s η : ℝ} (hη : 0 < η) (hu : (x₀, y₀) ∈ C.ceil)
    (hsees : HalfSees C.toSimplePolygon g (mkPlane (x₀ + η) (y₀ + s * η))) :
    g 0 ≤ x₀ + η ∧ (g 0 < x₀ → g 1 ≤ y₀ - s * (x₀ - g 0)) := by
  have hreg := C.polygonRegion_toSimplePolygon
  have hle : g 0 ≤ x₀ + η := by
    have := ((halfSees_iff _ _ _).mp hsees).2.2.1; simpa using this
  refine ⟨hle, fun hlt ↦ ?_⟩
  have hg_reg : g ∈ C.region := hreg ▸ ((halfSees_iff _ _ _).mp hsees).1
  have hp_reg : mkPlane (x₀ + η) (y₀ + s * η) ∈ C.region :=
    hreg ▸ ((halfSees_iff _ _ _).mp hsees).2.1
  have hgx : g 0 < (mkPlane (x₀ + η) (y₀ + s * η)) 0 := by simp; linarith
  have hverts := (halfSees_iff_vertices C hg_reg hp_reg hgx).mp hsees
  have hblk := hverts.2 (x₀, y₀) hu hlt (by simp; linarith)
  simp only [lineHeight_eq, mkPlane_zero, mkPlane_one] at hblk
  have hden : 0 < x₀ + η - g 0 := by linarith
  have hmul : (y₀ + s * η - g 1) * (x₀ - g 0) ≤ (y₀ - g 1) * (x₀ + η - g 0) := by
    have h1 : (y₀ + s * η - g 1) * ((x₀ - g 0) / (x₀ + η - g 0)) ≤ y₀ - g 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hden.le
    have h3 : (y₀ + s * η - g 1) * ((x₀ - g 0) / (x₀ + η - g 0)) * (x₀ + η - g 0) =
        (y₀ + s * η - g 1) * (x₀ - g 0) := by field_simp [hden.ne']
    linarith
  nlinarith

/-! ### Polarity-Unified Round Coordinates and Real-Valued Parameters -/

/-- Round-`r` local vertical coordinate (`y` on even/floor rounds, `-y` on odd/ceiling rounds). -/
@[expose] def yLoc (r : ℕ) (y : ℝ) : ℝ := if r % 2 = 0 then y else -y

theorem yLoc_eq (r : ℕ) (y : ℝ) : yLoc r y = if r % 2 = 0 then y else -y := rfl

theorem yLoc_yLoc (r : ℕ) (y : ℝ) : yLoc r (yLoc r y) = y := by
  dsimp only [yLoc]; split_ifs <;> ring

theorem yLoc_neg (r : ℕ) (y : ℝ) : yLoc r (-y) = -yLoc r y := by
  dsimp only [yLoc]; split_ifs <;> ring

theorem yLoc_add (r : ℕ) (a b : ℝ) : yLoc r (a + b) = yLoc r a + yLoc r b := by
  dsimp only [yLoc]; split_ifs <;> ring

theorem yLoc_sub (r : ℕ) (a b : ℝ) : yLoc r (a - b) = yLoc r a - yLoc r b := by
  dsimp only [yLoc]; split_ifs <;> ring

theorem yLoc_mul (r : ℕ) (a b : ℝ) : yLoc r (a * b) = a * yLoc r b := by
  dsimp only [yLoc]; split_ifs <;> ring

theorem yLoc_succ (r : ℕ) (y : ℝ) : yLoc (r + 1) y = -yLoc r y := by
  by_cases h : r % 2 = 0
  · have h1 : (r + 1) % 2 ≠ 0 := by omega
    simp [yLoc, h, h1]
  · have h1 : (r + 1) % 2 = 0 := by omega
    simp [yLoc, h, h1]

theorem qToR_redPtQ (r : ℕ) (x yl : ℚ) :
    qToR (redPtQ r x yl) = ((x : ℝ), yLoc r (yl : ℝ)) := by
  simp only [qToR_eq, redPtQ_eq, yLoc]
  split_ifs <;> simp

theorem redW_cast (n : ℕ) : (redW n : ℝ) = 2000 * (n : ℝ) := by simp [redW_eq]

theorem redH_cast (n : ℕ) : (redH n : ℝ) = 20000 * (n : ℝ) ^ 2 := by simp [redH]; ring

theorem redX0_cast (n : ℕ) : (redX0 n : ℝ) = 20000 * (n : ℝ) ^ 2 := by simp [redX0_eq]; ring

theorem redAlpha_cast (n : ℕ) : (redAlpha n : ℝ) = 1 / (100 * (n : ℝ) ^ 2) := by
  simp [redAlpha_eq]; ring

theorem redDeltaH_cast (n : ℕ) : (redDeltaH n : ℝ) = 1 / (1000000 * (n : ℝ) ^ 2) := by
  simp [redDeltaH, redAlpha_eq]; ring

theorem redEta_cast (n : ℕ) : (redEta n : ℝ) = 1 / (10000000000 * (n : ℝ) ^ 4) := by
  simp [redEta, redAlpha_eq]; ring

theorem redAlpha_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (redAlpha n : ℝ) := by
  rw [redAlpha_cast]; positivity

theorem redAlpha_mul_sq {n : ℕ} (hn : 1 ≤ n) : (redAlpha n : ℝ) * (n : ℝ) ^ 2 = 1 / 100 := by
  rw [redAlpha_cast]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

theorem redDeltaH_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (redDeltaH n : ℝ) := by
  rw [redDeltaH_cast]; positivity

theorem redDeltaH_mul_sq {n : ℕ} (hn : 1 ≤ n) :
    (redDeltaH n : ℝ) * (n : ℝ) ^ 2 = 1 / 1000000 := by
  rw [redDeltaH_cast]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

theorem redEta_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (redEta n : ℝ) := by
  rw [redEta_cast]; positivity

theorem redEta_le {n : ℕ} (hn : 1 ≤ n) : (redEta n : ℝ) ≤ 1 / 10000000000 := by
  rw [redEta_cast]
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem redEta_mul_H {n : ℕ} (hn : 1 ≤ n) :
    (redEta n : ℝ) * (redH n : ℝ) = 1 / (500000 * (n : ℝ) ^ 2) := by
  rw [redEta_cast, redH_cast]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]; ring

theorem redXOf_cast (n k : ℕ) :
    (redXOf n k : ℝ) = 20000 * (n : ℝ) ^ 2 - 2000 * (k : ℝ) * (n : ℝ) := by
  simp [redXOf, redX0_eq, redW_eq]; ring

theorem redXOf_rev {n k : ℕ} (hk : k < n) :
    (redXOf n (n - 1 - k) : ℝ) =
      18000 * (n : ℝ) ^ 2 + 2000 * ((k : ℝ) + 1) * (n : ℝ) := by
  rw [redXOf_cast]
  have hsub : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [hsub]; ring

theorem redXOf_bounds {n k : ℕ} (hk : k < n) :
    18000 * (n : ℝ) ^ 2 + 2000 * (n : ℝ) ≤ (redXOf n k : ℝ) ∧
      (redXOf n k : ℝ) ≤ 20000 * (n : ℝ) ^ 2 := by
  rw [redXOf_cast]
  have hk' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  constructor <;> nlinarith

theorem redSPin_cast {n : ℕ} (hn : 1 ≤ n) :
    (redSPin n : ℝ) = 38000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) := by
  have hrev := redXOf_rev (n := n) (k := 0) (by omega)
  simp only [Nat.sub_zero, Nat.cast_zero, zero_add, mul_one] at hrev
  simp only [redSPin, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast,
    redX0_cast, hrev]
  ring

theorem redPOf_cast (n r : ℕ) : (redPOf n r : ℝ) = (r : ℝ) * (redSPin n : ℝ) := by
  simp [redPOf_eq]

theorem redVarAt_lt {n r k : ℕ} (hk : k < n) : redVarAt n r k < n := by
  simp only [redVarAt_eq]; split_ifs <;> omega

theorem redVarAt_prev {n r k : ℕ} (hr : 1 ≤ r) (hk : k < n) :
    redVarAt n (r - 1) (n - 1 - k) = redVarAt n r k := by
  simp only [redVarAt_eq]
  have h : (r - 1) % 2 = 0 ↔ r % 2 ≠ 0 := by omega
  split_ifs <;> omega

/-- Real `x`-coordinate of gadget `(r, k)`'s base `bx`. -/
@[expose] noncomputable def gadBx (n r k : ℕ) : ℝ :=
  (redPOf n r : ℝ) + (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ)

/-- Real `x`-coordinate of round `r`'s clause target `c₃`. -/
@[expose] noncomputable def xC3R (n r : ℕ) : ℝ :=
  (redPOf n r : ℝ) + (redXOf n (n - 1) : ℝ) - 600 * (n : ℝ) + (n : ℝ) * (redW n : ℝ)

/-- Real local anchor height `y_anc = -H + 2 α n²`. -/
@[expose] noncomputable def yAncR (n : ℕ) : ℝ :=
  -(redH n : ℝ) + 2 * (redAlpha n : ℝ) * (n : ℝ) ^ 2

theorem gadBx_val (n r k : ℕ) :
    gadBx n r k = (redPOf n r : ℝ) + (redXOf n (n - 1 - k) : ℝ) - 600 * (n : ℝ) := rfl

theorem xC3R_val (n r : ℕ) :
    xC3R n r = (redPOf n r : ℝ) + (redXOf n (n - 1) : ℝ) - 600 * (n : ℝ) +
      (n : ℝ) * (redW n : ℝ) := rfl

theorem yAncR_val (n : ℕ) :
    yAncR n = -(redH n : ℝ) + 2 * (redAlpha n : ℝ) * (n : ℝ) ^ 2 := rfl

/-- Right boundary of round `r`'s active horizontal interval (`P_{r+1}` or `xC3(r) + 1000`). -/
@[expose] noncomputable def roundEndX (n m r : ℕ) : ℝ :=
  if r + 1 < m then (redPOf n (r + 1) : ℝ) else xC3R n r + 1000

theorem roundEndX_eq (n m r : ℕ) :
    roundEndX n m r = if r + 1 < m then (redPOf n (r + 1) : ℝ) else xC3R n r + 1000 := rfl

/-- Local base height `by₀(k) = -H + α (n - k)²` of gadget `(r, k)`. -/
@[expose] noncomputable def gadBy0 (n k : ℕ) : ℝ :=
  -(redH n : ℝ) + (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) ^ 2

theorem gadBy0_eq (n k : ℕ) :
    gadBy0 n k = -(redH n : ℝ) + (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) ^ 2 := rfl

/-- Local true-bump `dT` of gadget `(r, k)`. -/
@[expose] noncomputable def gadDT (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : ℝ :=
  if redLitInClause ψ r (redVarAt n r k) true = true then
    (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) / 2
  else 0

theorem gadDT_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    gadDT n ψ r k =
      if redLitInClause ψ r (redVarAt n r k) true = true then
        (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) / 2
      else 0 := rfl

/-- Local height `yT = by₀ + dT` of the `true` guard position in gadget `(r, k)`. -/
@[expose] noncomputable def gadYT (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : ℝ :=
  gadBy0 n k + gadDT n ψ r k

theorem gadYT_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    gadYT n ψ r k = gadBy0 n k + gadDT n ψ r k := rfl

/-- Local height `yF = by₀` of the `false` guard position in gadget `(r, k)`. -/
@[expose] noncomputable def gadYF (n k : ℕ) : ℝ := gadBy0 n k

theorem gadYF_eq (n k : ℕ) : gadYF n k = gadBy0 n k := rfl

/-- Local height `yv1 = by₀ + 6000 n²` of opposite-chain vertex `v₁` in gadget `(r, k)`. -/
@[expose] noncomputable def gadYv1 (n k : ℕ) : ℝ := gadBy0 n k + 6000 * (n : ℝ) ^ 2

theorem gadYv1_eq (n k : ℕ) : gadYv1 n k = gadBy0 n k + 6000 * (n : ℝ) ^ 2 := rfl

/-- Local height `yv11 = by₀ - 500 n` of main-chain vertex `v₁₁` in gadget `(r, k)`. -/
@[expose] noncomputable def gadYv11 (n k : ℕ) : ℝ := gadBy0 n k - 500 * (n : ℝ)

theorem gadYv11_eq (n k : ℕ) : gadYv11 n k = gadBy0 n k - 500 * (n : ℝ) := rfl

/-- Local height `yv3` of opposite-chain vertex `v₃` in gadget `(r, k)`. -/
@[expose] noncomputable def gadYv3 (n k : ℕ) : ℝ :=
  gadYv1 n k - (gadYv1 n k - gadYF n k) / (600 * (n : ℝ) - 1) * (200 * (n : ℝ) - 1)

theorem gadYv3_eq (n k : ℕ) :
    gadYv3 n k =
      gadYv1 n k - (gadYv1 n k - gadYF n k) / (600 * (n : ℝ) - 1) * (200 * (n : ℝ) - 1) := rfl

/-- Local height `yv4` of opposite-chain vertex `v₄` in gadget `(r, k)`. -/
@[expose] noncomputable def gadYv4 (n k : ℕ) : ℝ :=
  gadYv11 n k + (500 * (n : ℝ) + (redDeltaH n : ℝ)) * (7 * (n : ℝ) + 1)

theorem gadYv4_eq (n k : ℕ) :
    gadYv4 n k = gadYv11 n k + (500 * (n : ℝ) + (redDeltaH n : ℝ)) * (7 * (n : ℝ) + 1) := rfl

/-- Local height `yv7 = by₀ + 3400 n²` of opposite-chain vertex `v₇` in gadget `(r, k)`. -/
@[expose] noncomputable def gadYv7 (n k : ℕ) : ℝ := gadBy0 n k + 3400 * (n : ℝ) ^ 2

theorem gadYv7_eq (n k : ℕ) : gadYv7 n k = gadBy0 n k + 3400 * (n : ℝ) ^ 2 := rfl

/-- Local height `yv14` of the rightmost main-chain vertex of gadget `(r, k)`. -/
@[expose] noncomputable def gadYv14 (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : ℝ :=
  if redLitInClause ψ r (redVarAt n r k) false = true then
    gadYF n k - (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) / 100
  else gadYF n k

theorem gadYv14_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    gadYv14 n ψ r k =
      if redLitInClause ψ r (redVarAt n r k) false = true then
        gadYF n k - (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) / 100
      else gadYF n k := rfl

theorem yAncR_eq {n : ℕ} (hn : 1 ≤ n) : yAncR n = -(redH n : ℝ) + 1 / 50 := by
  dsimp only [yAncR]; linarith [redAlpha_mul_sq hn]

theorem gadBx_eq {n r k : ℕ} (hk : k < n) :
    gadBx n r k = (redPOf n r : ℝ) + 18000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) +
      2000 * (k : ℝ) * (n : ℝ) := by
  dsimp only [gadBx]; rw [redXOf_rev hk]; ring

theorem xC3R_eq {n r : ℕ} (hn : 1 ≤ n) :
    xC3R n r = (redPOf n r : ℝ) + 20000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) := by
  dsimp only [xC3R]
  have hrev := redXOf_rev (n := n) (k := 0) (by omega)
  simp only [Nat.sub_zero, Nat.cast_zero, zero_add, mul_one] at hrev
  rw [hrev, redW_cast]; ring

theorem xC3R_eq_gadBx_last {n r : ℕ} (hn : 1 ≤ n) :
    xC3R n r = gadBx n r (n - 1) + 2000 * (n : ℝ) := by
  rw [xC3R_eq hn, gadBx_eq (by omega)]
  have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
  rw [this]; ring

theorem redPOf_succ_sub_xC3R {n r : ℕ} (hn : 1 ≤ n) :
    (redPOf n (r + 1) : ℝ) - xC3R n r = 18000 * (n : ℝ) ^ 2 := by
  rw [redPOf_cast, xC3R_eq hn, redPOf_cast, redSPin_cast hn]; push_cast; ring

theorem startHF_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    let Xk : ℝ := (redXOf n k : ℝ)
    let hF : ℝ := (redH n : ℝ) * Xk / (Xk - 600 * (n : ℝ))
    (redH n : ℝ) + 600 * (n : ℝ) ≤ hF ∧ hF ≤ (redH n : ℝ) + 700 * (n : ℝ) := by
  dsimp only
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ⟨hXlo, hXhi⟩ := redXOf_bounds hk
  have hden : 0 < (redXOf n k : ℝ) - 600 * (n : ℝ) := by nlinarith
  have hH : (redH n : ℝ) = 20000 * (n : ℝ) ^ 2 := redH_cast n
  constructor
  · rw [le_div_iff₀ hden]; nlinarith
  · rw [div_le_iff₀ hden]; nlinarith

/-! ### Per-Block Pairwise Sorting and Coordinate Bounds -/

private theorem pairwise_lt_cons_cons {a b : ℝ × ℝ} {l : List (ℝ × ℝ)}
    (hab : a.1 < b.1) (h : (b :: l).Pairwise (fun u v ↦ u.1 < v.1)) :
    (a :: b :: l).Pairwise (fun u v ↦ u.1 < v.1) :=
  List.pairwise_cons.mpr ⟨fun c hc ↦ by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hab
    · exact hab.trans ((List.pairwise_cons.mp h).1 c hc), h⟩

theorem startFloor_pairwise_and_bounds {n k : ℕ} (hn : 1 ≤ n) (_hk : k < n) :
    let pts := (startFloorQ n k).map qToR
    pts.Pairwise (fun a b ↦ a.1 < b.1) ∧
      ∀ p ∈ pts, -(redXOf n k : ℝ) ≤ p.1 ∧ p.1 ≤ -(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ) ∧
        -(redH n : ℝ) - 1 ≤ p.2 ∧ p.2 ≤ -(redH n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη0 := redEta_pos hn
  have hηH := redEta_mul_H hn
  have hslope : (2 * (redH n : ℝ) / 100) * (redEta n : ℝ) ≤ 1 := by
    have : (2 * (redH n : ℝ) / 100) * (redEta n : ℝ) =
        (2 / 100) * ((redEta n : ℝ) * (redH n : ℝ)) := by ring
    rw [this, hηH]
    rw [show (2 / 100 : ℝ) * (1 / (500000 * (n : ℝ) ^ 2)) =
        1 / (25000000 * (n : ℝ) ^ 2) by ring]
    rw [div_le_one (by positivity)]; nlinarith
  have hslope_nn : 0 ≤ (2 * (redH n : ℝ) / 100) * (redEta n : ℝ) := by
    rw [redH_cast]; positivity
  simp only [startFloorQ_eq]
  simp only [List.map_cons, List.map_nil, qToR_eq, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
    Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
  refine ⟨pairwise_lt_cons_cons (by linarith)
    (pairwise_lt_cons_cons (by linarith) (List.pairwise_singleton _ _)), ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem startCeil_pairwise_and_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    let pts := (startCeilQ n k).map qToR
    pts.Pairwise (fun a b ↦ a.1 < b.1) ∧
      ∀ p ∈ pts, -(redXOf n k : ℝ) ≤ p.1 ∧ p.1 ≤ -(redXOf n k : ℝ) + 100 + 2 * (redEta n : ℝ) ∧
        (redH n : ℝ) ≤ p.2 ∧ p.2 ≤ (redH n : ℝ) + 700 * (n : ℝ) + 1 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη0 := redEta_pos hn
  have hηH := redEta_mul_H hn
  have ⟨hhF_lo, hhF_hi⟩ := startHF_bounds hn hk
  have h50 : 50 * (redH n : ℝ) * (redEta n : ℝ) ≤ 1 := by
    have : 50 * (redH n : ℝ) * (redEta n : ℝ) = 50 * ((redEta n : ℝ) * (redH n : ℝ)) := by ring
    rw [this, hηH]
    rw [show (50 : ℝ) * (1 / (500000 * (n : ℝ) ^ 2)) = 1 / (10000 * (n : ℝ) ^ 2) by ring]
    rw [div_le_one (by positivity)]; nlinarith
  have h50_nn : 0 ≤ 50 * (redH n : ℝ) * (redEta n : ℝ) := by rw [redH_cast]; positivity
  simp only [startCeilQ_eq]
  simp only [List.map_cons, List.map_nil, qToR_eq, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
    Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
  refine ⟨pairwise_lt_cons_cons (by linarith)
    (pairwise_lt_cons_cons (by linarith) (List.pairwise_singleton _ _)), ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem anchorMain_pairwise_and_bounds {n r : ℕ} (hn : 1 ≤ n) :
    let pts := (anchorMainQ n r).map qToR
    pts.Pairwise (fun a b ↦ a.1 < b.1) ∧
      ∀ p ∈ pts, (redPOf n r : ℝ) ≤ p.1 ∧ p.1 ≤ (redPOf n r : ℝ) + (redEta n : ℝ) ∧
        -(redH n : ℝ) ≤ yLoc r p.2 ∧ yLoc r p.2 ≤ yAncR n := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη0 := redEta_pos hn
  have hηH := redEta_mul_H hn
  have h50 : 50 * (redH n : ℝ) * (redEta n : ℝ) ≤ 1 / 50 := by
    have : 50 * (redH n : ℝ) * (redEta n : ℝ) = 50 * ((redEta n : ℝ) * (redH n : ℝ)) := by ring
    rw [this, hηH]
    rw [show (50 : ℝ) * (1 / (500000 * (n : ℝ) ^ 2)) = 1 / (10000 * (n : ℝ) ^ 2) by ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h50_nn : 0 ≤ 50 * (redH n : ℝ) * (redEta n : ℝ) := by rw [redH_cast]; positivity
  have hyA : yAncR n = -(redH n : ℝ) + 1 / 50 := yAncR_eq hn
  simp only [anchorMainQ_eq]
  simp only [List.map_cons, List.map_nil, qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  have hyA_eq : -(redH n : ℝ) + 2 * (redAlpha n : ℝ) * (n : ℝ) * (n : ℝ) = yAncR n := by
    dsimp only [yAncR]; ring
  refine ⟨by simp [hη0], ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [yLoc_yLoc, hyA_eq]; exact ⟨le_rfl, by linarith, by linarith, le_rfl⟩
  · simp only [yLoc_yLoc, hyA_eq]; exact ⟨by linarith, le_rfl, by linarith, by linarith⟩

theorem anchorOpp_pairwise_and_bounds {n r : ℕ} (hn : 1 ≤ n) :
    let pts := (anchorOppQ n r).map qToR
    pts.Pairwise (fun a b ↦ a.1 < b.1) ∧
      ∀ p ∈ pts, (redPOf n r : ℝ) ≤ p.1 ∧
        p.1 ≤ (redPOf n r : ℝ) + 100 * (n : ℝ) + 2 * (redEta n : ℝ) ∧
        -60 * (n : ℝ) ≤ yLoc r p.2 ∧ yLoc r p.2 ≤ 30 * (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη0 := redEta_pos hn
  have hηH := redEta_mul_H hn
  have hyA : -(redH n : ℝ) + 2 * (redAlpha n : ℝ) * (n : ℝ) * (n : ℝ) = -(redH n : ℝ) + 1 / 50 := by
    have := redAlpha_mul_sq hn; linarith
  have hslope_pos : 0 ≤ (-60 * (n : ℝ) - (-(redH n : ℝ) + 1 / 50)) / (100 * (n : ℝ)) := by
    rw [redH_cast]; apply div_nonneg <;> nlinarith
  have hslope_hi : (-60 * (n : ℝ) - (-(redH n : ℝ) + 1 / 50)) / (100 * (n : ℝ)) * (redEta n : ℝ) ≤
      1 := by
    have hden : 0 < 100 * (n : ℝ) := by linarith
    have hdiv : (-60 * (n : ℝ) - (-(redH n : ℝ) + 1 / 50)) / (100 * (n : ℝ)) ≤ (redH n : ℝ) := by
      rw [div_le_iff₀ hden, redH_cast]; nlinarith
    have hmul := mul_le_mul_of_nonneg_right hdiv hη0.le
    have hηH1 : (redH n : ℝ) * (redEta n : ℝ) ≤ 1 := by
      rw [mul_comm, hηH, div_le_one (by positivity)]; nlinarith
    linarith
  simp only [anchorOppQ_eq]
  simp only [List.map_cons, List.map_nil, qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
    Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
  refine ⟨pairwise_lt_cons_cons (by linarith)
    (pairwise_lt_cons_cons (by linarith)
      (pairwise_lt_cons_cons (by linarith) (List.pairwise_singleton _ _))), ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · simp only [yLoc_yLoc]; exact ⟨le_rfl, by linarith, by linarith, le_rfl⟩
  · simp only [yLoc_yLoc]; exact ⟨by linarith, by linarith, le_rfl, by linarith⟩
  · simp only [yLoc_yLoc, hyA]
    have hnn := mul_nonneg hslope_pos hη0.le
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [yLoc_yLoc]; exact ⟨by linarith, le_rfl, le_rfl, by linarith⟩

/-- Bounds on source coordinates `(sxT, syT)` and `(sxF, syF)` for gadget `(r, k)`. -/
theorem gadgetSrc_bounds {n r k : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hk : k < n) :
    let src := gadgetSrcQ n ψ r k
    let sxT : ℝ := (src.1.1 : ℝ)
    let syT : ℝ := (src.1.2 : ℝ)
    let sxF : ℝ := (src.2.1 : ℝ)
    let syF : ℝ := (src.2.2 : ℝ)
    let bx : ℝ := gadBx n r k
    36000 * (n : ℝ) ^ 2 ≤ bx - sxF ∧ bx - sxF ≤ 40000 * (n : ℝ) ^ 2 ∧
    36000 * (n : ℝ) ^ 2 ≤ bx + 600 * (n : ℝ) - sxT ∧
      bx + 600 * (n : ℝ) - sxT ≤ 40000 * (n : ℝ) ^ 2 ∧
    (redH n : ℝ) - 1 ≤ syT ∧ syT ≤ (redH n : ℝ) + 700 * (n : ℝ) ∧
    (redH n : ℝ) - 1 ≤ syF ∧ syF ≤ (redH n : ℝ) + 700 * (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hαsq := redAlpha_mul_sq hn
  have hα0 := redAlpha_pos hn
  have hbx := gadBx_eq (n := n) (r := r) hk
  have hk' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  simp only [gadgetSrcQ_eq]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, redVarAt_eq, Nat.zero_mod, Rat.cast_neg, Rat.cast_mul, Rat.cast_div,
      Rat.cast_sub, Rat.cast_ofNat, Rat.cast_natCast]
    have hv : n - 1 - k < n := by omega
    have hXrev := redXOf_rev (n := n) hk
    have hP0 : (redPOf n 0 : ℝ) = 0 := by simp [redPOf_eq]
    have ⟨hhFlo, hhFhi⟩ := startHF_bounds hn hv
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · simp only [hr0, ↓reduceIte, Rat.cast_neg, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast]
    have hr1 : 1 ≤ r := by omega
    have hrev_kp : n - 1 - (n - 1 - k) = k := by omega
    have hXkp : (redXOf n (n - 1 - (n - 1 - k)) : ℝ) =
        20000 * (n : ℝ) ^ 2 - 2000 * (k : ℝ) * (n : ℝ) := by
      rw [hrev_kp, redXOf_cast]
    have hPdiff : (redPOf n r : ℝ) - (redPOf n (r - 1) : ℝ) =
        38000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) := by
      rw [redPOf_cast, redPOf_cast, redSPin_cast hn, Nat.cast_sub hr1]; push_cast; ring
    have hnkp_le : ((n - (n - 1 - k) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n _
    have hnkp_nn : (0 : ℝ) ≤ ((n - (n - 1 - k) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq : (redAlpha n : ℝ) * ((n - (n - 1 - k) : ℕ) : ℝ) *
        ((n - (n - 1 - k) : ℕ) : ℝ) ≤ 1 / 100 := by
      have : ((n - (n - 1 - k) : ℕ) : ℝ) * ((n - (n - 1 - k) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        nlinarith
      nlinarith
    have hsq_nn : 0 ≤ (redAlpha n : ℝ) * ((n - (n - 1 - k) : ℕ) : ℝ) *
        ((n - (n - 1 - k) : ℕ) : ℝ) := by positivity
    have hαn : (redAlpha n : ℝ) * (n : ℝ) ≤ 1 / 100 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hdTp_le : (if redLitInClause ψ (r - 1) (redVarAt n r k) true = true then
        (redAlpha n : ℝ) * ((n - (n - 1 - k) : ℕ) : ℝ) / 2 else 0) ≤ 1 / 200 := by
      split_ifs
      · nlinarith
      · norm_num
    have hdTp_nn : 0 ≤ (if redLitInClause ψ (r - 1) (redVarAt n r k) true = true then
        (redAlpha n : ℝ) * ((n - (n - 1 - k) : ℕ) : ℝ) / 2 else 0) := by
      split_ifs <;> positivity
    have hbx_diff : gadBx n r k -
        ((redPOf n (r - 1) : ℝ) + (redXOf n (n - 1 - (n - 1 - k)) : ℝ) - 600 * (n : ℝ) +
          600 * (n : ℝ)) = 36000 * (n : ℝ) ^ 2 + 4000 * (k : ℝ) * (n : ℝ) + 2800 * (n : ℝ) := by
      rw [hbx, hXkp]; linarith
    have hcast_ite : ((if redLitInClause ψ (r - 1) (redVarAt n r k) true = true then
          redAlpha n * ↑(n - (n - 1 - k)) / 2 else 0 : ℚ) : ℝ) =
        if redLitInClause ψ (r - 1) (redVarAt n r k) true = true then
          (redAlpha n : ℝ) * ↑(n - (n - 1 - k)) / 2 else 0 := by
      split_ifs <;> simp
    rw [hcast_ite]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      by linarith, by linarith, by linarith, by linarith⟩

theorem gadgetMain_pairwise_and_bounds {n r k : ℕ} {ψ : CNF ℕ}
    (hn : 1 ≤ n) (hk : k < n) :
    let pts := (gadgetMainQ n ψ r k).map qToR
    pts.Pairwise (fun a b ↦ a.1 < b.1) ∧
      ∀ p ∈ pts, gadBx n r k ≤ p.1 ∧ p.1 ≤ gadBx n r k + 605 * (n : ℝ) ∧
        -(redH n : ℝ) - 501 * (n : ℝ) ≤ yLoc r p.2 ∧ yLoc r p.2 ≤ yAncR n := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hα0 := redAlpha_pos hn
  have hαsq := redAlpha_mul_sq hn
  have hyA := yAncR_eq hn
  have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
  have hnk_nn : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hαn : (redAlpha n : ℝ) * (n : ℝ) ≤ 1 / 100 := by
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hαnk2_le : (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) ≤ 1 / 100 := by
    have : ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hαnk2_nn : 0 ≤ (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by positivity
  have hsrc := gadgetSrc_bounds (ψ := ψ) (r := r) hn hk
  dsimp only at hsrc
  rcases hsrc with ⟨hdxF_lo, hdxF_hi, hdxT_lo, hdxT_hi, hsyT_lo, hsyT_hi, hsyF_lo, hsyF_hi⟩
  -- Abstract all real coordinates without `set`-aliasing `gadgetSrcQ` into `rcases`.
  let bx : ℝ := gadBx n r k
  let by0 : ℝ := -(redH n : ℝ) + (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)
  let dT : ℝ := if redLitInClause ψ r (redVarAt n r k) true = true then
      (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) / 2 else 0
  let yT : ℝ := by0 + dT
  let sxT : ℝ := ((gadgetSrcQ n ψ r k).1.1 : ℝ)
  let syT : ℝ := ((gadgetSrcQ n ψ r k).1.2 : ℝ)
  let sxF : ℝ := ((gadgetSrcQ n ψ r k).2.1 : ℝ)
  let syF : ℝ := ((gadgetSrcQ n ψ r k).2.2 : ℝ)
  let sD : ℝ := (syF - yT) / (bx - sxF)
  let sF : ℝ := (syT - by0) / (bx + 600 * (n : ℝ) - sxT)
  let sE : ℝ := (by0 + 6000 * (n : ℝ) * (n : ℝ) - (by0 - 500 * (n : ℝ))) /
    (bx + 600 * (n : ℝ) - 1 - (bx + 1))
  let yv14 : ℝ := if redLitInClause ψ r (redVarAt n r k) false = true then
      by0 - (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) / 100 else by0
  have hdT_le : dT ≤ 1 / 200 := by
    dsimp only [dT]; split_ifs
    · nlinarith only [hnk_le, hα0, hαn]
    · norm_num
  have hdT_nn : 0 ≤ dT := by dsimp only [dT]; split_ifs <;> positivity
  have hsD_nn : 0 ≤ sD :=
    div_nonneg (by dsimp only [yT, by0]; nlinarith only [hsyF_lo, hH, h1, hαnk2_le, hdT_le])
      (by nlinarith only [hdxF_lo, h1])
  have hsD_le : sD ≤ 2 := by
    dsimp only [sD, yT, by0]
    rw [div_le_iff₀ (by nlinarith only [hdxF_lo, h1])]
    nlinarith only [hsyF_hi, hH, h1, hαnk2_nn, hdT_nn, hdxF_lo]
  have hsF_nn : 0 ≤ sF :=
    div_nonneg (by dsimp only [by0]; nlinarith only [hsyT_lo, hH, h1, hαnk2_le])
      (by nlinarith only [hdxT_lo, h1])
  have hsF_le : sF ≤ 2 := by
    dsimp only [sF, by0]
    rw [div_le_iff₀ (by nlinarith only [hdxT_lo, h1])]
    nlinarith only [hsyT_hi, hH, h1, hαnk2_nn, hdxT_lo]
  have hsE_nn : 0 ≤ sE := by
    dsimp only [sE]
    have hnum : 0 ≤ by0 + 6000 * (n : ℝ) * (n : ℝ) - (by0 - 500 * (n : ℝ)) := by
      have : by0 + 6000 * (n : ℝ) * (n : ℝ) - (by0 - 500 * (n : ℝ)) =
          6000 * (n : ℝ) * (n : ℝ) + 500 * (n : ℝ) := by ring
      rw [this]; positivity
    have hden : 0 ≤ bx + 600 * (n : ℝ) - 1 - (bx + 1) := by linarith
    exact div_nonneg hnum hden
  have hsE_le : sE * (redEta n : ℝ) ≤ (n : ℝ) := by
    have hsE_bd : sE ≤ 12 * (n : ℝ) := by
      dsimp only [sE]
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [h1]
    have hmul := mul_le_mul_of_nonneg_right hsE_bd hη0.le
    nlinarith only [hmul, hη1, h1]
  have hyv14_lo : -(redH n : ℝ) - 501 * (n : ℝ) ≤ yv14 := by
    dsimp only [yv14, by0]; split_ifs
    · nlinarith only [hαnk2_nn, hαn, hnk_le, hα0, h1]
    · linarith
  have hyv14_hi : yv14 ≤ yAncR n := by
    dsimp only [yv14, by0]; split_ifs
    · nlinarith only [hαnk2_le, hα0, hnk_nn, hyA]
    · linarith
  have hlist : (gadgetMainQ n ψ r k).map qToR =
      [(bx, yLoc r yT),
       (bx + (redEta n : ℝ), yLoc r (yT - sD * (redEta n : ℝ))),
       (bx + 600 * (n : ℝ) - 1, yLoc r (by0 - 500 * (n : ℝ))),
       (bx + 600 * (n : ℝ) - 1 + (redEta n : ℝ),
         yLoc r (by0 - 500 * (n : ℝ) - sE * (redEta n : ℝ))),
       (bx + 600 * (n : ℝ), yLoc r by0),
       (bx + 600 * (n : ℝ) + (redEta n : ℝ), yLoc r (by0 - sF * (redEta n : ℝ))),
       (bx + 605 * (n : ℝ), yLoc r yv14)] := by
    have hcast_dT : ((if redLitInClause ψ r (redVarAt n r k) true = true then
          redAlpha n * ↑(n - k) / 2 else 0 : ℚ) : ℝ) = dT := by
      dsimp only [dT]; split_ifs <;> simp
    have hcast_v14 : ((if redLitInClause ψ r (redVarAt n r k) false = true then
          -redH n + redAlpha n * ↑(n - k) * ↑(n - k) - redAlpha n * ↑(n - k) / 100
          else -redH n + redAlpha n * ↑(n - k) * ↑(n - k) : ℚ) : ℝ) = yv14 := by
      dsimp only [yv14, by0]; split_ifs <;> simp
    simp only [gadgetMainQ_eq]
    simp only [List.map_cons, List.map_nil, qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
      Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one,
      hcast_dT, hcast_v14]
    rfl
  dsimp only
  rw [hlist]
  refine ⟨?_, ?_⟩
  · exact pairwise_lt_cons_cons (by linarith only [hη0])
      (pairwise_lt_cons_cons (by linarith only [h1, hη1])
        (pairwise_lt_cons_cons (by linarith only [hη0])
          (pairwise_lt_cons_cons (by linarith only [hη1])
            (pairwise_lt_cons_cons (by linarith only [hη0])
              (pairwise_lt_cons_cons (by linarith only [h1, hη1])
                (List.pairwise_singleton _ _))))))
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hmulD_nn := mul_nonneg hsD_nn hη0.le
    have hmulD_le : sD * (redEta n : ℝ) ≤ 1 := by nlinarith only [hsD_le, hη0, hη1]
    have hmulE_nn := mul_nonneg hsE_nn hη0.le
    have hmulF_nn := mul_nonneg hsF_nn hη0.le
    have hmulF_le : sF * (redEta n : ℝ) ≤ 1 := by nlinarith only [hsF_le, hη0, hη1]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [yLoc_yLoc]; exact ⟨le_rfl, by linarith, by dsimp only [yT, by0]; linarith,
        by dsimp only [yT, by0]; linarith⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith, by linarith, by dsimp only [yT, by0]; linarith,
        by dsimp only [yT, by0]; linarith⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith, by linarith, by dsimp only [by0]; linarith, by dsimp only [by0]; linarith⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith, by linarith, by dsimp only [by0]; linarith, by dsimp only [by0]; linarith⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith, by linarith, by dsimp only [by0]; linarith, by dsimp only [by0]; linarith⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith, by linarith, by dsimp only [by0]; linarith, by dsimp only [by0]; linarith⟩
    · simp only [yLoc_yLoc]; exact ⟨by linarith, le_rfl, hyv14_lo, hyv14_hi⟩

theorem gadgetOpp_pairwise_and_bounds {n r k : ℕ} {ψ : CNF ℕ}
    (hn : 1 ≤ n) (_hk : k < n) :
    let pts := (gadgetOppQ n ψ r k).map qToR
    pts.Pairwise (fun a b ↦ a.1 < b.1) ∧
      ∀ p ∈ pts, gadBx n r k + 1 ≤ p.1 ∧
        p.1 ≤ gadBx n r k + 900 * (n : ℝ) + 2 * (redEta n : ℝ) ∧
        -17000 * (n : ℝ) ^ 2 ≤ yLoc r p.2 ∧ yLoc r p.2 ≤ 0 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hηH := redEta_mul_H hn
  have hα0 := redAlpha_pos hn
  have hαsq := redAlpha_mul_sq hn
  have hδ0 := redDeltaH_pos hn
  have hδsq := redDeltaH_mul_sq hn
  have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
  have hnk_nn : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hαn : (redAlpha n : ℝ) * (n : ℝ) ≤ 1 / 100 := by
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hαnk2_le : (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) ≤ 1 / 100 := by
    have : ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hαnk2_nn : 0 ≤ (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by positivity
  let bx : ℝ := gadBx n r k
  let by0 : ℝ := -(redH n : ℝ) + (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)
  let dT : ℝ := if redLitInClause ψ r (redVarAt n r k) true = true then
      (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) / 2 else 0
  let yv1 : ℝ := by0 + 6000 * (n : ℝ) * (n : ℝ)
  let sI : ℝ := (yv1 - (by0 + dT)) / (bx + 1 - bx)
  let sV3 : ℝ := (yv1 - by0) / (bx + 600 * (n : ℝ) - (bx + 1))
  let yv3 : ℝ := yv1 - sV3 * (bx + 200 * (n : ℝ) - (bx + 1))
  let sH : ℝ := 500 * (n : ℝ) + (redDeltaH n : ℝ)
  let yv4 : ℝ := by0 - 500 * (n : ℝ) + sH * (bx + 607 * (n : ℝ) - (bx + 600 * (n : ℝ) - 1))
  let yv7 : ℝ := by0 + 3400 * (n : ℝ) * (n : ℝ)
  let sG : ℝ := (yv7 - (by0 + dT)) / (bx + 900 * (n : ℝ) - bx)
  have hdT_le : dT ≤ 1 / 200 := by
    dsimp only [dT]; split_ifs
    · nlinarith only [hnk_le, hα0, hαn]
    · norm_num
  have hdT_nn : 0 ≤ dT := by dsimp only [dT]; split_ifs <;> positivity
  have hsI_eq : sI = 6000 * (n : ℝ) ^ 2 - dT := by
    dsimp only [sI, yv1]
    have hden : bx + 1 - bx = 1 := by ring
    rw [hden, div_one]; ring
  have hsI_nn : 0 ≤ sI := by rw [hsI_eq]; nlinarith only [h1, hdT_le]
  have hsI_mul : sI * (redEta n : ℝ) ≤ 1 := by
    have hsI_le : sI ≤ (redH n : ℝ) := by rw [hsI_eq]; nlinarith only [hH, h1, hdT_nn]
    have hmul := mul_le_mul_of_nonneg_right hsI_le hη0.le
    have hηH1 : (redH n : ℝ) * (redEta n : ℝ) ≤ 1 := by
      rw [mul_comm, hηH, div_le_one (by positivity)]; nlinarith only [h1]
    linarith
  have hyv3_bounds : -17000 * (n : ℝ) ^ 2 ≤ yv3 ∧ yv3 ≤ 0 := by
    have hden : 0 < bx + 600 * (n : ℝ) - (bx + 1) := by linarith
    have hsV3_lo : 0 ≤ sV3 := div_nonneg (by dsimp only [yv1]; nlinarith only [h1]) hden.le
    have hsV3_hi : sV3 * (bx + 200 * (n : ℝ) - (bx + 1)) ≤ 3000 * (n : ℝ) ^ 2 := by
      have hratio : (bx + 200 * (n : ℝ) - (bx + 1)) / (bx + 600 * (n : ℝ) - (bx + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hden (by norm_num)]; linarith
      have heq : sV3 * (bx + 200 * (n : ℝ) - (bx + 1)) =
          (yv1 - by0) * ((bx + 200 * (n : ℝ) - (bx + 1)) / (bx + 600 * (n : ℝ) - (bx + 1))) := by
        dsimp only [sV3]; ring
      rw [heq]; dsimp only [yv1]; nlinarith only [hratio, h1]
    have hsV3_nn : 0 ≤ sV3 * (bx + 200 * (n : ℝ) - (bx + 1)) :=
      mul_nonneg hsV3_lo (by linarith)
    have hyv3_eq : yv3 = by0 + 6000 * (n : ℝ) ^ 2 - sV3 * (bx + 200 * (n : ℝ) - (bx + 1)) := by
      dsimp only [yv3, yv1]; ring
    have hby0_lo : -20000 * (n : ℝ) ^ 2 ≤ by0 := by dsimp only [by0]; linarith
    have hby0_hi : by0 ≤ -20000 * (n : ℝ) ^ 2 + 1 / 100 := by dsimp only [by0]; linarith
    rw [hyv3_eq]; constructor <;> nlinarith only [hby0_lo, hby0_hi, hsV3_hi, hsV3_nn, h1]
  have hyv4_bounds : -17000 * (n : ℝ) ^ 2 ≤ yv4 ∧ yv4 ≤ -15000 * (n : ℝ) ^ 2 := by
    have heq : yv4 = by0 + 3500 * (n : ℝ) ^ 2 + (redDeltaH n : ℝ) * (7 * (n : ℝ) + 1) := by
      dsimp only [yv4, sH]; ring
    have hδ_le : (redDeltaH n : ℝ) * (7 * (n : ℝ) + 1) ≤ 1 := by
      have : 7 * (n : ℝ) + 1 ≤ 8 * (n : ℝ) ^ 2 := by nlinarith only [h1]
      nlinarith only [this, hδ0, hδsq]
    have hδ_nn : 0 ≤ (redDeltaH n : ℝ) * (7 * (n : ℝ) + 1) := by positivity
    have hby0_lo : -20000 * (n : ℝ) ^ 2 ≤ by0 := by dsimp only [by0]; linarith
    have hby0_hi : by0 ≤ -20000 * (n : ℝ) ^ 2 + 1 / 100 := by dsimp only [by0]; linarith
    rw [heq]; constructor <;> nlinarith only [hby0_lo, hby0_hi, hδ_le, hδ_nn, h1]
  have hsH_nn : 0 ≤ sH := by dsimp only [sH]; positivity
  have hsH_mul : sH * (redEta n : ℝ) ≤ 1 := by
    have hsH_le : sH ≤ (redH n : ℝ) := by
      dsimp only [sH]
      have hδ1 : (redDeltaH n : ℝ) ≤ 1 := by nlinarith only [hδ0, hδsq, h1]
      nlinarith only [hH, h1, hδ1]
    have hmul := mul_le_mul_of_nonneg_right hsH_le hη0.le
    have hηH1 : (redH n : ℝ) * (redEta n : ℝ) ≤ 1 := by
      rw [mul_comm, hηH, div_le_one (by positivity)]; nlinarith only [h1]
    linarith
  have hsG_nn : 0 ≤ sG := by
    dsimp only [sG, yv7]
    have hden : bx + 900 * (n : ℝ) - bx = 900 * (n : ℝ) := by ring
    rw [hden]; exact div_nonneg (by nlinarith only [h1, hdT_le]) (by linarith)
  have hsG_mul : sG * (redEta n : ℝ) ≤ 1 := by
    have hsG_le : sG ≤ (redH n : ℝ) := by
      dsimp only [sG, yv7]
      have hden : bx + 900 * (n : ℝ) - bx = 900 * (n : ℝ) := by ring
      rw [hden, div_le_iff₀ (by linarith)]; nlinarith only [hH, h1, hdT_nn]
    have hmul := mul_le_mul_of_nonneg_right hsG_le hη0.le
    have hηH1 : (redH n : ℝ) * (redEta n : ℝ) ≤ 1 := by
      rw [mul_comm, hηH, div_le_one (by positivity)]; nlinarith only [h1]
    linarith
  have hlist : (gadgetOppQ n ψ r k).map qToR =
      [(bx + 1, yLoc r yv1),
       (bx + 1 + (redEta n : ℝ), yLoc r (yv1 + sI * (redEta n : ℝ))),
       (bx + 200 * (n : ℝ), yLoc r yv3),
       (bx + 607 * (n : ℝ), yLoc r yv4),
       (bx + 607 * (n : ℝ) + (redEta n : ℝ), yLoc r (yv4 + sH * (redEta n : ℝ))),
       (bx + 607 * (n : ℝ) + 2 * (redEta n : ℝ), yLoc r yv4),
       (bx + 900 * (n : ℝ), yLoc r yv7),
       (bx + 900 * (n : ℝ) + (redEta n : ℝ), yLoc r (yv7 + sG * (redEta n : ℝ))),
       (bx + 900 * (n : ℝ) + 2 * (redEta n : ℝ), yLoc r yv7)] := by
    have hcast_dT : ((if redLitInClause ψ r (redVarAt n r k) true = true then
          redAlpha n * ↑(n - k) / 2 else 0 : ℚ) : ℝ) = dT := by
      dsimp only [dT]; split_ifs <;> simp
    simp only [gadgetOppQ_eq]
    simp only [List.map_cons, List.map_nil, qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
      Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one, hcast_dT]
    rfl
  dsimp only
  rw [hlist]
  refine ⟨?_, ?_⟩
  · exact pairwise_lt_cons_cons (by linarith only [hη0])
      (pairwise_lt_cons_cons (by linarith only [h1, hη1])
        (pairwise_lt_cons_cons (by linarith only [h1])
          (pairwise_lt_cons_cons (by linarith only [hη0])
            (pairwise_lt_cons_cons (by linarith only [hη0])
              (pairwise_lt_cons_cons (by linarith only [h1, hη1])
                (pairwise_lt_cons_cons (by linarith only [hη0])
                  (pairwise_lt_cons_cons (by linarith only [hη0])
                    (List.pairwise_singleton _ _))))))))
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hmulI_nn := mul_nonneg hsI_nn hη0.le
    have hmulH_nn := mul_nonneg hsH_nn hη0.le
    have hmulG_nn := mul_nonneg hsG_nn hη0.le
    have hyv1_bds : -17000 * (n : ℝ) ^ 2 ≤ yv1 ∧ yv1 ≤ -10000 * (n : ℝ) ^ 2 := by
      have : yv1 = -20000 * (n : ℝ) ^ 2 +
          (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) + 6000 * (n : ℝ) ^ 2 := by
        dsimp only [yv1, by0]; rw [hH]; ring
      rw [this]; constructor <;> nlinarith only [h1, hαnk2_nn, hαnk2_le]
    have hyv7_bds : -17000 * (n : ℝ) ^ 2 ≤ yv7 ∧ yv7 ≤ -10000 * (n : ℝ) ^ 2 := by
      have : yv7 = -20000 * (n : ℝ) ^ 2 +
          (redAlpha n : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) + 3400 * (n : ℝ) ^ 2 := by
        dsimp only [yv7, by0]; rw [hH]; ring
      rw [this]; constructor <;> nlinarith only [h1, hαnk2_nn, hαnk2_le]
    have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h1]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [yLoc_yLoc]
      exact ⟨le_rfl, by linarith only [h1, hη0], hyv1_bds.1, by linarith only [hyv1_bds.2, hn2_ge1]⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith only [hη0], by linarith only [h1, hη0],
        by linarith only [hyv1_bds.1, hmulI_nn],
        by linarith only [hyv1_bds.2, hsI_mul, hn2_ge1]⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith only [h1], by linarith only [h1, hη0], hyv3_bounds.1, hyv3_bounds.2⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith only [h1], by linarith only [h1, hη0], hyv4_bounds.1,
        by linarith only [hyv4_bounds.2, hn2_ge1]⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith only [h1, hη0], by linarith only [h1, hη0],
        by linarith only [hyv4_bounds.1, hmulH_nn],
        by linarith only [hyv4_bounds.2, hsH_mul, hn2_ge1]⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith only [h1, hη0], by linarith only [h1, hη0], hyv4_bounds.1,
        by linarith only [hyv4_bounds.2, hn2_ge1]⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith only [h1], by linarith only [hη0], hyv7_bds.1,
        by linarith only [hyv7_bds.2, hn2_ge1]⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith only [h1, hη0], by linarith only [hη0],
        by linarith only [hyv7_bds.1, hmulG_nn],
        by linarith only [hyv7_bds.2, hsG_mul, hn2_ge1]⟩
    · simp only [yLoc_yLoc]
      exact ⟨by linarith only [h1, hη0], le_rfl, hyv7_bds.1,
        by linarith only [hyv7_bds.2, hn2_ge1]⟩

theorem roundMain_pairwise_and_bounds {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) :
    let pts := (roundMainQ n ψ r).map qToR
    pts.Pairwise (fun a b ↦ a.1 < b.1) ∧
      ∀ p ∈ pts, (redPOf n r : ℝ) ≤ p.1 ∧ p.1 ≤ xC3R n r ∧
        -(redH n : ℝ) - 501 * (n : ℝ) ≤ yLoc r p.2 ∧ yLoc r p.2 ≤ yAncR n := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη1 := redEta_le hn
  have hyA := yAncR_eq hn
  have hanc := anchorMain_pairwise_and_bounds (r := r) hn
  dsimp only at hanc
  have hgads_pw : (((List.range n).flatMap (gadgetMainQ n ψ r)).map qToR).Pairwise
      (fun a b ↦ a.1 < b.1) := by
    rw [List.map_flatMap]
    exact pairwise_flatMap_range (lo := fun k ↦ gadBx n r k)
      (hi := fun k ↦ gadBx n r k + 605 * (n : ℝ))
      (fun k hk ↦ (gadgetMain_pairwise_and_bounds hn hk).1)
      (fun k hk p hp ↦ by
        have h := (gadgetMain_pairwise_and_bounds hn hk).2 p hp; exact ⟨h.1, h.2.1⟩)
      (fun i j hij hj ↦ by
        rw [gadBx_eq (by omega), gadBx_eq hj]
        have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
        nlinarith)
  have hgad_bds : ∀ p ∈ ((List.range n).flatMap (gadgetMainQ n ψ r)).map qToR,
      (redPOf n r : ℝ) + 18000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) ≤ p.1 ∧
      p.1 ≤ xC3R n r - 1395 * (n : ℝ) ∧
      -(redH n : ℝ) - 501 * (n : ℝ) ≤ yLoc r p.2 ∧ yLoc r p.2 ≤ yAncR n := by
    intro p hp
    rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    rw [List.mem_flatMap] at hq; rcases hq with ⟨k, hk, hq⟩
    rw [List.mem_range] at hk
    have h := (gadgetMain_pairwise_and_bounds hn hk).2 (qToR q) (List.mem_map_of_mem hq)
    have hbx0 := gadBx_eq (n := n) (r := r) hk
    have hxC3 := xC3R_eq (n := n) (r := r) hn
    have hk' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact ⟨by nlinarith [h.1], by nlinarith [h.2.1], h.2.2.1, h.2.2.2⟩
  have hcl_eq : qToR (clauseMainQ n r) = (xC3R n r, yLoc r (-(redH n : ℝ))) := by
    simp only [clauseMainQ_eq, qToR_redPtQ, xC3R, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  simp only [roundMainQ_eq]
  simp only [List.map_append, List.map_cons, List.map_nil, hcl_eq]
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hanc.1, hgads_pw, fun a ha b hb ↦ ?_⟩, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    · have ha' := (hanc.2 a ha).2.1
      have hb' := (hgad_bds b hb).1
      nlinarith
    · simp only [List.mem_singleton] at hb; subst hb
      simp only [List.mem_append] at ha
      rcases ha with ha | ha
      · have ha' := (hanc.2 a ha).2.1
        rw [xC3R_eq hn]; nlinarith
      · have ha' := (hgad_bds a ha).2.1; linarith
  · intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · have h := hanc.2 p hp
      rw [xC3R_eq hn]; exact ⟨h.1, by nlinarith [h.2.1], by linarith [h.2.2.1], h.2.2.2⟩
    · have h := hgad_bds p hp
      exact ⟨by nlinarith [h.1], by linarith [h.2.1], h.2.2.1, h.2.2.2⟩
    · simp only [yLoc_yLoc]; rw [xC3R_eq hn]
      exact ⟨by nlinarith, le_rfl, by linarith, by linarith⟩

theorem roundOpp_pairwise_and_bounds {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) :
    let pts := (roundOppQ n ψ r).map qToR
    pts.Pairwise (fun a b ↦ a.1 < b.1) ∧
      ∀ p ∈ pts, (redPOf n r : ℝ) ≤ p.1 ∧
        p.1 ≤ gadBx n r (n - 1) + 900 * (n : ℝ) + 2 * (redEta n : ℝ) ∧
        -17000 * (n : ℝ) ^ 2 ≤ yLoc r p.2 ∧ yLoc r p.2 ≤ 30 * (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη1 := redEta_le hn
  have hanc := anchorOpp_pairwise_and_bounds (r := r) hn
  dsimp only at hanc
  have hgads_pw : (((List.range n).flatMap (gadgetOppQ n ψ r)).map qToR).Pairwise
      (fun a b ↦ a.1 < b.1) := by
    rw [List.map_flatMap]
    exact pairwise_flatMap_range (lo := fun k ↦ gadBx n r k + 1)
      (hi := fun k ↦ gadBx n r k + 900 * (n : ℝ) + 2 * (redEta n : ℝ))
      (fun k hk ↦ (gadgetOpp_pairwise_and_bounds hn hk).1)
      (fun k hk p hp ↦ by
        have h := (gadgetOpp_pairwise_and_bounds hn hk).2 p hp; exact ⟨h.1, h.2.1⟩)
      (fun i j hij hj ↦ by
        rw [gadBx_eq (by omega), gadBx_eq hj]
        have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
        nlinarith)
  have hgad_bds : ∀ p ∈ ((List.range n).flatMap (gadgetOppQ n ψ r)).map qToR,
      (redPOf n r : ℝ) + 18000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) + 1 ≤ p.1 ∧
      p.1 ≤ gadBx n r (n - 1) + 900 * (n : ℝ) + 2 * (redEta n : ℝ) ∧
      -17000 * (n : ℝ) ^ 2 ≤ yLoc r p.2 ∧ yLoc r p.2 ≤ 30 * (n : ℝ) := by
    intro p hp
    rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    rw [List.mem_flatMap] at hq; rcases hq with ⟨k, hk, hq⟩
    rw [List.mem_range] at hk
    have h := (gadgetOpp_pairwise_and_bounds hn hk).2 (qToR q) (List.mem_map_of_mem hq)
    have hbxk := gadBx_eq (n := n) (r := r) hk
    have hbxlast := gadBx_eq (n := n) (r := r) (k := n - 1) (by omega)
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
    have hk' : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
      linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact ⟨by nlinarith [h.1], by nlinarith [h.2.1], h.2.2.1, by linarith [h.2.2.2]⟩
  simp only [roundOppQ_eq]
  simp only [List.map_append]
  have hbxlast := gadBx_eq (n := n) (r := r) (k := n - 1) (by omega)
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hanc.1, hgads_pw, fun a ha b hb ↦ ?_⟩
    have ha' := (hanc.2 a ha).2.1
    have hb' := (hgad_bds b hb).1
    nlinarith
  · intro p hp
    simp only [List.mem_append] at hp
    rcases hp with hp | hp
    · have h := hanc.2 p hp
      exact ⟨h.1, by nlinarith [h.2.1], by nlinarith [h.2.2.1], h.2.2.2⟩
    · have h := hgad_bds p hp
      exact ⟨by nlinarith [h.1], h.2.1, h.2.2.1, h.2.2.2⟩

theorem roundChain_pairwise_and_bounds {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) :
    ((roundFloorQ n ψ r).map qToR).Pairwise (fun a b ↦ a.1 < b.1) ∧
    ((roundCeilQ n ψ r).map qToR).Pairwise (fun a b ↦ a.1 < b.1) ∧
    (∀ p ∈ (roundFloorQ n ψ r).map qToR, (redPOf n r : ℝ) ≤ p.1 ∧ p.1 ≤ xC3R n r) ∧
    (∀ p ∈ (roundCeilQ n ψ r).map qToR, (redPOf n r : ℝ) ≤ p.1 ∧ p.1 ≤ xC3R n r) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη1 := redEta_le hn
  have hM := roundMain_pairwise_and_bounds (ψ := ψ) (r := r) hn
  have hO := roundOpp_pairwise_and_bounds (ψ := ψ) (r := r) hn
  have hxlast := xC3R_eq_gadBx_last (r := r) hn
  dsimp only at hM hO
  simp only [roundFloorQ_eq, roundCeilQ_eq]
  split_ifs
  · exact ⟨hM.1, hO.1, fun p hp ↦ ⟨(hM.2 p hp).1, (hM.2 p hp).2.1⟩,
      fun p hp ↦ ⟨(hO.2 p hp).1, by linarith [(hO.2 p hp).2.1]⟩⟩
  · exact ⟨hO.1, hM.1, fun p hp ↦ ⟨(hO.2 p hp).1, by linarith [(hO.2 p hp).2.1]⟩,
      fun p hp ↦ ⟨(hM.2 p hp).1, (hM.2 p hp).2.1⟩⟩

end Papers.arxiv_2204_13143
