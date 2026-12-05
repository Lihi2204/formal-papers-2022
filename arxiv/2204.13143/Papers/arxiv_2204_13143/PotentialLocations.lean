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

public import Papers.arxiv_2204_13143.SlidingAnalysis
import Mathlib.Topology.Sequences

/-!
# $O(n^3)$ Potential Guard Locations (`arXiv:2204.13143`, Section 2.1)

Defines the paper's $O(n^3)$ candidate guard location set `potentialGuardLocations` on vertical
line `l_p` (Types A, B, and C, `main.tex:189-196`), proves its exact $O(n^3)$ cardinality bound
`length_potentialGuardLocations_le`, and proves sufficiency
(`nextGuardY_mem_potentialGuardLocations`): the exact sliding height `nextGuardY C S xp` always
belongs to `potentialGuardLocations C S xp`.

## Main definitions

* `Papers.arxiv_2204_13143.firstCeilRayHit`: first interior ceiling hit of ray `g → w`.
* `Papers.arxiv_2204_13143.ceilingRayHits`: the $O(n^2)$ ceiling hit set `C(S)`.
* `Papers.arxiv_2204_13143.potentialGuardLocationsA`: Type (A) vertex-to-vertex rays on `l_p`.
* `Papers.arxiv_2204_13143.potentialGuardLocationsB`: Type (B) `C(S)`-to-vertex rays on `l_p`.
* `Papers.arxiv_2204_13143.potentialGuardLocationsC`: Type (C) floor and ceiling points on `l_p`.
* `Papers.arxiv_2204_13143.potentialGuardLocations`: full $O(n^3)$ candidate set
  `(A) ∪ (B) ∪ (C)`.

## Main results

* `Papers.arxiv_2204_13143.length_potentialGuardLocations_le`
* `Papers.arxiv_2204_13143.nextGuardY_mem_potentialGuardLocations`
-/

public section

namespace Papers.arxiv_2204_13143

open Set Function Topology Filter

/-- The unique first non-vertex ceiling point hit by the ray from `g` through vertex `w`
(`g.1 < w.1`) along which the ray crosses a ceiling edge strictly inside the edge. -/
noncomputable def firstCeilRayHit (C : XMonotoneChains) (g w : ℝ × ℝ) : Option (ℝ × ℝ) :=
  (ceilEdges C).findSome? fun e ↦
    let m := edgeSlope e.1 e.2
    let c := edgeIntercept e.1 e.2
    let A := lineCrossDenom w g m
    let B := lineCrossNum w g c
    if g.1 < w.1 ∧ A ≠ 0 then
      let xh := B / A
      if e.1.1 < xh ∧ xh < e.2.1 ∧ w.1 < xh then some (xh, m * xh + c) else none
    else none

/-- Potential Guard Locations (A): rays shot from a vertex through another vertex hitting `l_p`. -/
noncomputable def potentialGuardLocationsA (C : XMonotoneChains) (xp : ℝ) : List ℝ :=
  let verts := C.floor ++ C.ceil
  verts.flatMap fun w₁ ↦ verts.map fun w₂ ↦ rayHeightAt xp w₁ w₂

/-- The ceiling hit set `C(S)` (`|C(S)| ≤ |S| · |V| = O(n^2)`): for each `g ∈ S` and each
vertex `w`, the first interior ceiling intersection of the ray `g → w`. -/
noncomputable def ceilingRayHits (C : XMonotoneChains) (S : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  let verts := C.floor ++ C.ceil
  S.flatMap fun g ↦ verts.filterMap fun w ↦ firstCeilRayHit C g w

/-- Potential Guard Locations (B): rays shot from each `r ∈ C(S)` through each vertex hitting
`l_p`. -/
noncomputable def potentialGuardLocationsB (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (xp : ℝ) : List ℝ :=
  let verts := C.floor ++ C.ceil
  (ceilingRayHits C S).flatMap fun r ↦ verts.map fun u ↦ rayHeightAt xp r u

/-- Potential Guard Locations (C): the floor and ceiling points on `l_p`. -/
noncomputable def potentialGuardLocationsC (C : XMonotoneChains) (xp : ℝ) : List ℝ :=
  [C.floorFun xp, C.ceilFun xp]

/-- All potential guard locations `(A) ∪ (B) ∪ (C)` on `l_p` (Section 2.1, `main.tex:189-196`). -/
noncomputable def potentialGuardLocations (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (xp : ℝ) : List ℝ :=
  potentialGuardLocationsA C xp ++ potentialGuardLocationsB C S xp ++
    potentialGuardLocationsC C xp

/-- Explicit $O(n^3)$ bound on `potentialGuardLocations`: letting
`V = C.floor.length + C.ceil.length` (`V = n + 2`), there are at most `V^2 + S.length * V^2 + 2`
candidate locations on `l_p` (hence `O(n^3)` whenever `S.length ≤ n`). -/
theorem length_potentialGuardLocations_le (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ) :
    let V := C.floor.length + C.ceil.length
    (potentialGuardLocations C S xp).length ≤ V ^ 2 + S.length * V ^ 2 + 2 := by
  intro V
  have hV : (C.floor ++ C.ceil).length = V := List.length_append
  have hflat_le : ∀ {α β : Type} (l : List α) (f : α → List β) (B : ℕ),
      (∀ a ∈ l, (f a).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
    intro α β l f B hB
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hB a (by simp)
      have h2 := ih fun x hx ↦ hB x (List.mem_cons_of_mem a hx)
      nlinarith
  have hA : (potentialGuardLocationsA C xp).length ≤ V ^ 2 := by
    unfold potentialGuardLocationsA
    calc ((C.floor ++ C.ceil).flatMap fun w₁ ↦ (C.floor ++ C.ceil).map fun w₂ ↦
            rayHeightAt xp w₁ w₂).length
        ≤ (C.floor ++ C.ceil).length * V :=
          hflat_le (C.floor ++ C.ceil) _ V (fun _ _ ↦ by simp [V])
      _ = V ^ 2 := by rw [hV]; ring
  have hCS : (ceilingRayHits C S).length ≤ S.length * V := by
    unfold ceilingRayHits
    refine hflat_le S _ V fun g _ ↦ ?_
    exact (List.length_filterMap_le _ _).trans (by rw [hV])
  have hB : (potentialGuardLocationsB C S xp).length ≤ S.length * V ^ 2 := by
    unfold potentialGuardLocationsB
    calc ((ceilingRayHits C S).flatMap fun r ↦ (C.floor ++ C.ceil).map fun u ↦
            rayHeightAt xp r u).length
        ≤ (ceilingRayHits C S).length * V :=
          hflat_le (ceilingRayHits C S) _ V (fun _ _ ↦ by simp [V])
      _ ≤ (S.length * V) * V := Nat.mul_le_mul_right V hCS
      _ = S.length * V ^ 2 := by ring
  have hC : (potentialGuardLocationsC C xp).length = 2 := rfl
  unfold potentialGuardLocations
  simp only [List.length_append, hC]
  omega

private theorem firstCeilRayHit_eq_of_visible_crossing (C : XMonotoneChains)
    {g w : ℝ × ℝ} (hg : mkPlane g.1 g.2 ∈ C.region) (hgw : g.1 < w.1)
    {j : ℕ} (hj : j + 1 < C.ceil.length)
    (hA : lineCrossDenom w g (edgeSlope C.ceil[j] C.ceil[j + 1]) ≠ 0)
    (hx1 : C.ceil[j].1 < lineCrossEdgeX w g (edgeSlope C.ceil[j] C.ceil[j + 1])
      (edgeIntercept C.ceil[j] C.ceil[j + 1]))
    (hx2 : lineCrossEdgeX w g (edgeSlope C.ceil[j] C.ceil[j + 1])
      (edgeIntercept C.ceil[j] C.ceil[j + 1]) < C.ceil[j + 1].1)
    (hwx : w.1 < lineCrossEdgeX w g (edgeSlope C.ceil[j] C.ceil[j + 1])
      (edgeIntercept C.ceil[j] C.ceil[j + 1]))
    (hsees : HalfSees C.toSimplePolygon (mkPlane g.1 g.2)
      (mkPlane (lineCrossEdgeX w g (edgeSlope C.ceil[j] C.ceil[j + 1])
        (edgeIntercept C.ceil[j] C.ceil[j + 1]))
        (C.ceilFun (lineCrossEdgeX w g (edgeSlope C.ceil[j] C.ceil[j + 1])
          (edgeIntercept C.ceil[j] C.ceil[j + 1]))))) :
    let xh := lineCrossEdgeX w g (edgeSlope C.ceil[j] C.ceil[j + 1])
      (edgeIntercept C.ceil[j] C.ceil[j + 1])
    firstCeilRayHit C g w = some (xh, C.ceilFun xh) := by
  intro xh
  have hM := C.toSimplePolygon_isXMonotone
  have hch := chains_eq_functions_of_boundary_eq (chainsOf_boundary C.toSimplePolygon hM)
  have hreg := C.polygonRegion_toSimplePolygon
  have hno_earlier : ∀ (k : ℕ) (hkj : k < j),
      let e := (C.ceil[k]'(by omega), C.ceil[k + 1]'(by omega))
      let mk := edgeSlope e.1 e.2
      let ck := edgeIntercept e.1 e.2
      let Ak := lineCrossDenom w g mk
      let Bk := lineCrossNum w g ck
      ¬ (g.1 < w.1 ∧ Ak ≠ 0 ∧ e.1.1 < Bk / Ak ∧ Bk / Ak < e.2.1 ∧ w.1 < Bk / Ak) := by
    intro k hkj e mk ck Ak Bk ⟨_, hAk, h1, h2, hwk⟩
    set xk := Bk / Ak
    have hx_le : e.2.1 ≤ C.ceil[j].1 :=
      sorted_x_le_of_le C.ceil_sorted (by omega) (by omega) (by omega)
    have hxk_lt_xh : xk < xh := lt_of_lt_of_le h2 (hx_le.trans hx1.le)
    have hg_lt_xh : g.1 < xh := hgw.trans hwx
    have hray_eq : ∀ t, lineHeight (mkPlane g.1 g.2) (mkPlane xh (C.ceilFun xh)) t =
        g.2 + (w.2 - g.2) * ((t - g.1) / (w.1 - g.1)) := by
      intro t
      have h1' : C.ceilFun xh = edgeSlope C.ceil[j] C.ceil[j + 1] * xh +
          edgeIntercept C.ceil[j] C.ceil[j + 1] := ceilFun_eq_edge_line C hj hx1.le hx2.le
      have hmul : lineCrossDenom w g (edgeSlope C.ceil[j] C.ceil[j + 1]) * xh =
          lineCrossNum w g (edgeIntercept C.ceil[j] C.ceil[j + 1]) := mul_div_cancel₀ _ hA
      have hne1 : xh - g.1 ≠ 0 := (sub_pos.mpr hg_lt_xh).ne'
      have hne2 : w.1 - g.1 ≠ 0 := (sub_pos.mpr hgw).ne'
      simp only [lineHeight_eq, mkPlane_zero, mkPlane_one]
      rw [h1']
      simp only [lineCrossDenom_eq, lineCrossNum_eq] at hmul
      have hmul_t := congrArg (· * (t - g.1)) hmul
      field_simp
      linarith
    have hdiff_k : ∀ t, (mk * t + ck) - (g.2 + (w.2 - g.2) * ((t - g.1) / (w.1 - g.1))) =
        (-Ak / (w.1 - g.1)) * (t - xk) := by
      intro t
      have hmul : Ak * xk = Bk := mul_div_cancel₀ _ hAk
      have hne : w.1 - g.1 ≠ 0 := (sub_pos.mpr hgw).ne'
      simp only [Ak, Bk, lineCrossDenom_eq, lineCrossNum_eq] at hmul ⊢
      field_simp
      nlinarith
    have hxh_reg : mkPlane xh (C.ceilFun xh) ∈ polygonRegion C.toSimplePolygon :=
      ((halfSees_iff _ _ _).mp hsees).2.1
    have hbnd := ((halfSees_iff_region_bounds hM (by rw [hreg]; exact hg) hxh_reg).mp hsees).2
      (by simpa using hg_lt_xh)
    have hxL_le_ek : C.xL ≤ e.1.1 := by
      have h0 : C.ceil[0].1 ≤ e.1.1 :=
        sorted_x_le_of_le C.ceil_sorted (by omega) (by omega) (Nat.zero_le k)
      rwa [C.ceil_getElem_zero_eq_leftPt] at h0
    have hek_le_xR : e.2.1 ≤ C.xR := by
      have h0 : e.2.1 ≤ C.ceil[C.ceil.length - 1].1 :=
        sorted_x_le_of_le C.ceil_sorted (by omega) (by omega) (by omega)
      rwa [C.ceil_getElem_last_eq_rightPt] at h0
    rcases lt_or_gt_of_ne hAk with hAneg | hApos
    · set tl := max g.1 e.1.1
      have htl_lt : tl < xk := max_lt (hgw.trans hwk) h1
      set t := (tl + xk) / 2
      have ht1 : g.1 < t := lt_of_le_of_lt (le_max_left g.1 e.1.1) (by dsimp [t]; linarith)
      have ht2 : t < xh := lt_trans (by dsimp [t]; linarith) hxk_lt_xh
      have hte : t ∈ Icc e.1.1 e.2.1 :=
        ⟨(le_max_right g.1 e.1.1).trans (by dsimp [t]; linarith),
          (by dsimp [t]; linarith : t ≤ xk).trans h2.le⟩
      have hceil_t := ceilFun_eq_edge_line C (show k + 1 < C.ceil.length by omega) hte.1 hte.2
      have hle_t := (hbnd t ⟨by simpa using ht1, by simpa using ht2⟩).2
      rw [← hch.2.2.2 t ⟨hxL_le_ek.trans hte.1, hte.2.trans hek_le_xR⟩, hray_eq t, hceil_t] at hle_t
      have hneg := hdiff_k t
      have hpos1 : 0 < -Ak / (w.1 - g.1) := div_pos (by linarith) (sub_pos.mpr hgw)
      have hneg2 : t - xk < 0 := by dsimp [t]; linarith
      have hprod : (-Ak / (w.1 - g.1)) * (t - xk) < 0 := mul_neg_of_pos_of_neg hpos1 hneg2
      linarith
    · set t := (xk + e.2.1) / 2
      have ht1 : g.1 < t := (hgw.trans hwk).trans (by dsimp [t]; linarith)
      have ht2 : t < xh := lt_of_lt_of_le (by dsimp [t]; linarith : t < e.2.1) (hx_le.trans hx1.le)
      have hte : t ∈ Icc e.1.1 e.2.1 :=
        ⟨h1.le.trans (by dsimp [t]; linarith), by dsimp [t]; linarith⟩
      have hceil_t := ceilFun_eq_edge_line C (show k + 1 < C.ceil.length by omega) hte.1 hte.2
      have hle_t := (hbnd t ⟨by simpa using ht1, by simpa using ht2⟩).2
      rw [← hch.2.2.2 t ⟨hxL_le_ek.trans hte.1, hte.2.trans hek_le_xR⟩, hray_eq t, hceil_t] at hle_t
      have hneg := hdiff_k t
      have hneg1 : -Ak / (w.1 - g.1) < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hgw)
      have hpos2 : 0 < t - xk := by dsimp [t]; linarith
      have hprod : (-Ak / (w.1 - g.1)) * (t - xk) < 0 := mul_neg_of_neg_of_pos hneg1 hpos2
      linarith
  have hfind : ∀ (l : List ((ℝ × ℝ) × (ℝ × ℝ))) (f : ((ℝ × ℝ) × (ℝ × ℝ)) → Option (ℝ × ℝ))
      (idx : ℕ) (hidx : idx < l.length) (r : ℝ × ℝ),
      (∀ (k : ℕ) (hk : k < idx), f (l[k]'(by omega)) = none) →
      f l[idx] = some r → l.findSome? f = some r := by
    intro l f
    induction l with
    | nil => intro idx hidx; simp at hidx
    | cons a tl ih =>
      intro idx hidx r hprev hcur
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero] at hcur
        simp only [List.findSome?_cons, hcur]
      | succ m =>
        simp only [List.findSome?_cons]
        have h0 := hprev 0 (Nat.zero_lt_succ m)
        simp only [List.getElem_cons_zero] at h0
        rw [h0]
        exact ih m (by simpa using hidx) r
          (fun k hk ↦ by simpa using hprev (k + 1) (Nat.succ_lt_succ hk)) (by simpa using hcur)
  unfold firstCeilRayHit
  refine hfind (ceilEdges C) _ j (by rw [length_ceilEdges C]; omega) (xh, C.ceilFun xh) ?_ ?_
  · intro k hk
    rw [ceilEdges_getElem C (by omega)]
    dsimp only
    split_ifs with h1 h2
    · exact absurd ⟨h1.1, h1.2, h2.1, h2.2.1, h2.2.2⟩ (hno_earlier k hk)
    · rfl
    · rfl
  · rw [ceilEdges_getElem C hj]
    dsimp only
    have hxeq : lineCrossNum w g (edgeIntercept C.ceil[j] C.ceil[j + 1]) /
        lineCrossDenom w g (edgeSlope C.ceil[j] C.ceil[j + 1]) = xh := rfl
    rw [hxeq, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hgw, hA⟩ h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx1, hx2, hwx⟩ h)]
    congr 2; exact (ceilFun_eq_edge_line C hj hx1.le hx2.le).symm

/-- Local continuity of `x ↦ visLowerBound C xp (x, C.ceilFun x)` around an interior point
`xStar ∈ Ioo (max xp a.1) b.1` of a ceiling edge `[a, b]`. -/
private theorem continuousAt_visLowerBound_ceilEdge (C : XMonotoneChains) {xp : ℝ}
    (hxp1 : C.xL ≤ xp) {j : ℕ} (hj : j + 1 < C.ceil.length)
    {xStar : ℝ} (h1 : max xp C.ceil[j].1 < xStar) (h2 : xStar < C.ceil[j + 1].1) :
    ContinuousAt (fun x ↦ visLowerBound C xp (x, C.ceilFun x)) xStar := by
  set a := C.ceil[j]
  set b := C.ceil[j + 1]
  set m := edgeSlope a b
  set c := edgeIntercept a b
  have hxp_lt : xp < xStar := lt_of_le_of_lt (le_max_left _ _) h1
  have ha_lt : a.1 < xStar := lt_of_le_of_lt (le_max_right _ _) h1
  have hb_le_xR : b.1 ≤ C.xR := by
    have hlast : b.1 ≤ C.ceil[C.ceil.length - 1].1 :=
      sorted_x_le_of_le C.ceil_sorted hj (by omega) (by omega)
    rwa [C.ceil_getElem_last_eq_rightPt] at hlast
  let localLower : ℝ → ℝ := fun x ↦
    C.floor.foldl (fun acc v ↦
      if xp < v.1 ∧ v.1 < xStar then max acc (rayHeightAt xp (x, m * x + c) v) else acc)
      (C.floorFun xp)
  have hcont_local : ContinuousAt localLower xStar := by
    have hfold : ∀ (l : List (ℝ × ℝ)) (f : ℝ → ℝ), ContinuousAt f xStar →
        ContinuousAt (fun x ↦ l.foldl (fun acc v ↦
          if xp < v.1 ∧ v.1 < xStar then max acc (rayHeightAt xp (x, m * x + c) v) else acc)
          (f x)) xStar := by
      intro l; induction l with
      | nil => intro f hf; exact hf
      | cons v tl ih =>
        intro f hf
        simp only [List.foldl_cons]
        apply ih
        by_cases hv : xp < v.1 ∧ v.1 < xStar
        · simp only [hv, and_self, ↓reduceIte]
          have hray : ContinuousAt (fun x ↦ rayHeightAt xp (x, m * x + c) v) xStar := by
            simp only [rayHeightAt_eq]
            refine ContinuousAt.sub (by fun_prop) (ContinuousAt.mul (by fun_prop) ?_)
            exact ContinuousAt.div (by fun_prop) (by fun_prop) (sub_pos.mpr hv.2).ne'
          exact hf.max hray
        · simp only [hv, ↓reduceIte]; exact hf
    exact hfold C.floor (fun _ ↦ C.floorFun xp) continuousAt_const
  -- Show `visLowerBound C xp (x, C.ceilFun x) = localLower x` on a neighborhood of `xStar`:
  have hstep_delta : ∀ v ∈ C.floor, ∃ δ > 0, ∀ x ∈ Ioo (xStar - δ) (xStar + δ),
      (xp < v.1 ∧ v.1 < xStar → xp < v.1 ∧ v.1 < x) ∧
      (xStar < v.1 → ¬ (xp < v.1 ∧ v.1 < x)) ∧
      (v.1 = xStar → xStar < x → rayHeightAt xp (x, m * x + c) v ≤ C.floorFun xp) := by
    intro v hvf
    rcases lt_trichotomy v.1 xStar with hvlt | hveq | hvgt
    · refine ⟨xStar - v.1, sub_pos.mpr hvlt, fun x hx ↦ ⟨fun h ↦ ⟨h.1, by linarith [hx.1]⟩,
        fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
    · have hvxL : C.xL < xStar := lt_of_le_of_lt hxp1 hxp_lt
      have hvxR : xStar < C.xR := lt_of_lt_of_le h2 hb_le_xR
      have hfc : C.floorFun xStar < C.ceilFun xStar :=
        C.floor_lt_ceil xStar (by rw [← C.leftPt_eq_floor_head]; exact hvxL)
          (by rw [← C.rightPt_eq_floor_getLast]; exact hvxR)
      have hv2 : v.2 = C.floorFun xStar := by rw [← hveq]; exact (C.floorFun_mem hvf).symm
      have hceil_eq : C.ceilFun xStar = m * xStar + c :=
        ceilFun_eq_edge_line C hj ha_lt.le h2.le
      set gap := (m * xStar + c) - v.2
      have hgap : 0 < gap := by dsimp [gap]; linarith
      set K := max 1 (v.2 - C.floorFun xp)
      have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      set δ := min (gap / (2 * (|m| + 1))) ((gap / 2) * (xStar - xp) / K)
      have hδ : 0 < δ := lt_min (div_pos hgap (by positivity))
        (div_pos (mul_pos (half_pos hgap) (sub_pos.mpr hxp_lt)) hK)
      refine ⟨δ, hδ, fun x hx ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith, fun _ hlt_x ↦ ?_⟩⟩
      have hdiff_lt : x - xStar < δ := by linarith [hx.2]
      have h1_le : x - xStar ≤ gap / (2 * (|m| + 1)) :=
        hdiff_lt.le.trans (min_le_left _ _)
      have h2_le : x - xStar ≤ (gap / 2) * (xStar - xp) / K :=
        hdiff_lt.le.trans (min_le_right _ _)
      have hm_bound : |m * (x - xStar)| ≤ gap / 2 := by
        rw [abs_mul, abs_of_pos (sub_pos.mpr hlt_x)]
        have hpos : (0 : ℝ) < |m| + 1 := by positivity
        have hmul : (x - xStar) * (2 * (|m| + 1)) ≤ gap := (le_div_iff₀ (by positivity)).mp h1_le
        have hle1 : |m| * (x - xStar) ≤ (|m| + 1) * (x - xStar) := by
          nlinarith [sub_pos.mpr hlt_x]
        linarith
      have hgap_x : gap / 2 ≤ (m * x + c) - v.2 := by
        have hrew : (m * x + c) - v.2 = gap + m * (x - xStar) := by dsimp [gap]; ring
        have hneg : -(gap / 2) ≤ m * (x - xStar) := (abs_le.mp hm_bound).1
        linarith
      have hmulK : (x - xStar) * K ≤ (gap / 2) * (xStar - xp) :=
        (le_div_iff₀ hK).mp h2_le
      have hmul_sub : (x - xStar) * (v.2 - C.floorFun xp) ≤
          ((m * x + c) - v.2) * (xStar - xp) := by
        have h1' : (x - xStar) * (v.2 - C.floorFun xp) ≤ (x - xStar) * K :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_pos.mpr hlt_x).le
        have h2' : (gap / 2) * (xStar - xp) ≤ ((m * x + c) - v.2) * (xStar - xp) :=
          mul_le_mul_of_nonneg_right hgap_x (sub_pos.mpr hxp_lt).le
        exact h1'.trans (hmulK.trans h2')
      have hne : x - v.1 ≠ 0 := (sub_pos.mpr (hveq.symm ▸ hlt_x)).ne'
      have hrew_ray : rayHeightAt xp (x, m * x + c) v =
          v.2 - ((m * x + c) - v.2) * ((xStar - xp) / (x - xStar)) := by
        simp only [rayHeightAt_eq]; rw [hveq]; field_simp; ring
      rw [hrew_ray]
      have hdiv : v.2 - C.floorFun xp ≤ ((m * x + c) - v.2) * ((xStar - xp) / (x - xStar)) := by
        rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hlt_x)]
        linarith
      linarith
    · refine ⟨v.1 - xStar, sub_pos.mpr hvgt, fun x hx ↦ ⟨fun h ↦ by linarith,
        fun _ h ↦ by linarith [hx.2], fun h ↦ by linarith⟩⟩
  -- Intersect the finitely many `δ > 0` across `C.floor` and `(max xp a.1, b.1)`:
  have hex_all : ∀ l : List (ℝ × ℝ), (∀ v ∈ l, v ∈ C.floor) →
      ∃ δ > 0, ∀ v ∈ l, ∀ x ∈ Ioo (xStar - δ) (xStar + δ),
        (xp < v.1 ∧ v.1 < xStar → xp < v.1 ∧ v.1 < x) ∧
        (xStar < v.1 → ¬ (xp < v.1 ∧ v.1 < x)) ∧
        (v.1 = xStar → xStar < x → rayHeightAt xp (x, m * x + c) v ≤ C.floorFun xp) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨1, zero_lt_one, fun _ h ↦ by simp at h⟩
    | cons v tl ih =>
      intro hmem
      obtain ⟨δ₁, hδ₁, hv₁⟩ := hstep_delta v (hmem v (by simp))
      obtain ⟨δ₂, hδ₂, htl⟩ := ih (fun w hw ↦ hmem w (List.mem_cons_of_mem v hw))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw x hx ↦ ?_⟩
      have hx1 : x ∈ Ioo (xStar - δ₁) (xStar + δ₁) :=
        ⟨by linarith [hx.1, min_le_left δ₁ δ₂], by linarith [hx.2, min_le_left δ₁ δ₂]⟩
      have hx2 : x ∈ Ioo (xStar - δ₂) (xStar + δ₂) :=
        ⟨by linarith [hx.1, min_le_right δ₁ δ₂], by linarith [hx.2, min_le_right δ₁ δ₂]⟩
      rcases List.mem_cons.mp hw with rfl | hwtl
      · exact hv₁ x hx1
      · exact htl w hwtl x hx2
  obtain ⟨δ_fl, hδ_fl, hfl_prop⟩ := hex_all C.floor (fun _ h ↦ h)
  set δ := min δ_fl (min (xStar - max xp a.1) (b.1 - xStar))
  have hδ : 0 < δ := lt_min hδ_fl (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
  refine hcont_local.congr (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith) :
      Ioo (xStar - δ) (xStar + δ) ∈ 𝓝 xStar) fun x hx ↦ ?_)
  have hx_fl : x ∈ Ioo (xStar - δ_fl) (xStar + δ_fl) :=
    ⟨by linarith [hx.1, min_le_left δ_fl (min (xStar - max xp a.1) (b.1 - xStar))],
      by linarith [hx.2, min_le_left δ_fl (min (xStar - max xp a.1) (b.1 - xStar))]⟩
  have hx_edge : x ∈ Icc a.1 b.1 := by
    have hle1 := (min_le_right δ_fl _).trans (min_le_left (xStar - max xp a.1) (b.1 - xStar))
    have hle2 := (min_le_right δ_fl _).trans (min_le_right (xStar - max xp a.1) (b.1 - xStar))
    exact ⟨(le_max_right xp a.1).trans (by linarith [hx.1]), by linarith [hx.2]⟩
  have hceq := ceilFun_eq_edge_line C hj hx_edge.1 hx_edge.2
  -- Now compare the two `foldl` values via `le_antisymm`!
  apply le_antisymm
  · -- `localLower x ≤ visLowerBound C xp (x, C.ceilFun x)`:
    dsimp only [localLower]
    have hfold_le : ∀ (l : List (ℝ × ℝ)) (init : ℝ),
        (∀ v ∈ l, v ∈ C.floor) → init ≤ visLowerBound C xp (x, C.ceilFun x) →
        l.foldl (fun acc v ↦
          if xp < v.1 ∧ v.1 < xStar then max acc (rayHeightAt xp (x, m * x + c) v) else acc)
          init ≤ visLowerBound C xp (x, C.ceilFun x) := by
      intro l; induction l with
      | nil => intro init _ h; exact h
      | cons v tl ih =>
        intro init hmem hinit
        simp only [List.foldl_cons]
        apply ih _ (fun w hw ↦ hmem w (List.mem_cons_of_mem v hw))
        by_cases hv : xp < v.1 ∧ v.1 < xStar
        · simp only [hv, and_self, ↓reduceIte]
          refine max_le hinit ?_
          have hvx := (hfl_prop v (hmem v (by simp)) x hx_fl).1 hv
          rw [← hceq]
          exact ((visLowerBound_le_iff C xp _ _).mp le_rfl).2 v (hmem v (by simp)) hvx.1 hvx.2
        · simp only [hv, ↓reduceIte]; exact hinit
    exact hfold_le C.floor (C.floorFun xp) (fun _ h ↦ h)
      (((visLowerBound_le_iff C xp _ _).mp le_rfl).1)
  · -- `visLowerBound C xp (x, C.ceilFun x) ≤ localLower x`:
    have hloc_ge_fl : C.floorFun xp ≤ localLower x := by
      have hfold : ∀ (l : List (ℝ × ℝ)) (init : ℝ), init ≤ l.foldl (fun acc v ↦
          if xp < v.1 ∧ v.1 < xStar then max acc (rayHeightAt xp (x, m * x + c) v) else acc)
          init := by
        intro l; induction l with
        | nil => intro _; exact le_rfl
        | cons v tl ih =>
          intro init; simp only [List.foldl_cons]
          refine le_trans ?_ (ih _)
          split_ifs
          · exact le_max_left _ _
          · exact le_rfl
      exact hfold C.floor (C.floorFun xp)
    have hloc_ge_v : ∀ v ∈ C.floor, xp < v.1 → v.1 < xStar →
        rayHeightAt xp (x, m * x + c) v ≤ localLower x := by
      intro v hvf hv1 hv2
      have hfold : ∀ (l : List (ℝ × ℝ)) (init : ℝ),
          ∀ w ∈ l, xp < w.1 → w.1 < xStar →
            rayHeightAt xp (x, m * x + c) w ≤ l.foldl (fun acc u ↦
              if xp < u.1 ∧ u.1 < xStar then max acc (rayHeightAt xp (x, m * x + c) u) else acc)
              init := by
        intro l; induction l with
        | nil => intro _ _ h; simp at h
        | cons u tl ih =>
          intro init w hw hw1 hw2
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp hw with rfl | hwtl
          · have hmono : ∀ (l' : List (ℝ × ℝ)) (a' : ℝ), a' ≤ l'.foldl (fun acc u ↦
                if xp < u.1 ∧ u.1 < xStar then max acc (rayHeightAt xp (x, m * x + c) u) else acc)
                a' := by
              intro l'; induction l' with
              | nil => intro _; exact le_rfl
              | cons z zs ihz =>
                intro a'; simp only [List.foldl_cons]
                refine le_trans ?_ (ihz _)
                split_ifs
                · exact le_max_left _ _
                · exact le_rfl
            have hcond : xp < w.1 ∧ w.1 < xStar := ⟨hw1, hw2⟩
            simp only [hcond, and_self, ↓reduceIte]
            exact (le_max_right _ _).trans (hmono tl _)
          · exact ih _ w hwtl hw1 hw2
      exact hfold C.floor (C.floorFun xp) v hvf hv1 hv2
    rw [visLowerBound_le_iff]
    refine ⟨hloc_ge_fl, fun v hvf hv1 hv2 ↦ ?_⟩
    rw [hceq]
    rcases lt_trichotomy v.1 xStar with hvlt | hveq | hvgt
    · exact hloc_ge_v v hvf hv1 hvlt
    · exact ((hfl_prop v hvf x hx_fl).2.2 hveq (hveq ▸ hv2)).trans hloc_ge_fl
    · exact absurd ⟨hv1, hv2⟩ ((hfl_prop v hvf x hx_fl).2.1 hvgt)

/-- Extraction of the attaining floor vertex for `visLowerBound`. -/
private theorem visLowerBound_attained (C : XMonotoneChains) (xp : ℝ) (q : ℝ × ℝ) :
    visLowerBound C xp q = C.floorFun xp ∨
    ∃ v ∈ C.floor, xp < v.1 ∧ v.1 < q.1 ∧ visLowerBound C xp q = rayHeightAt xp q v := by
  classical
  let vals : Finset ℝ :=
    {C.floorFun xp} ∪
      ((C.floor.filter fun v ↦ decide (xp < v.1 ∧ v.1 < q.1)).map (rayHeightAt xp q)).toFinset
  have hne : vals.Nonempty := ⟨C.floorFun xp, by simp [vals]⟩
  set m := vals.max' hne
  have hm_eq : visLowerBound C xp q = m := by
    apply le_antisymm
    · rw [visLowerBound_le_iff]
      refine ⟨Finset.le_max' vals _ (by simp [vals]), fun v hvf hv1 hv2 ↦ ?_⟩
      refine Finset.le_max' vals _ ?_
      simp only [vals, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      exact .inr ⟨v, ⟨hvf, hv1, hv2⟩, rfl⟩
    · refine Finset.max'_le vals _ _ fun y hy ↦ ?_
      have hself := (visLowerBound_le_iff C xp _ q).mp le_rfl
      simp only [vals, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, List.mem_map,
        List.mem_filter, decide_eq_true_eq] at hy
      rcases hy with rfl | ⟨v, ⟨hvf, hv1, hv2⟩, rfl⟩
      · exact hself.1
      · exact hself.2 v hvf hv1 hv2
  have hm_mem : m ∈ vals := Finset.max'_mem vals hne
  simp only [vals, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hm_mem
  rcases hm_mem with hfl | ⟨v, ⟨hvf, hv1, hv2⟩, hveq⟩
  · exact .inl (hm_eq.trans hfl)
  · exact .inr ⟨v, hvf, hv1, hv2, hm_eq.trans hveq.symm⟩

/-- Collinearity transfer for `rayHeightAt`: if two distinct intermediate vertices `u` and `v`
project a common point `q` (`xp < q.1`) to the same height on `x = xp`, then that height equals
the height of the line through `u` and `v` on `x = xp`. -/
private theorem rayHeightAt_eq_of_rayHeightAt_eq {xp : ℝ} {q u v : ℝ × ℝ}
    (hxp : xp < q.1) (hu : u.1 < q.1) (hv : v.1 < q.1) (huv : u.1 ≠ v.1)
    (heq : rayHeightAt xp q v = rayHeightAt xp q u) :
    rayHeightAt xp q u = rayHeightAt xp u v := by
  have h0 : q.1 - xp ≠ 0 := (sub_pos.mpr hxp).ne'
  have h1 : q.1 - u.1 ≠ 0 := (sub_pos.mpr hu).ne'
  have h2 : q.1 - v.1 ≠ 0 := (sub_pos.mpr hv).ne'
  have h3 : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr huv
  simp only [rayHeightAt_eq] at heq ⊢
  have hcross : (q.2 - v.2) * (q.1 - u.1) = (q.2 - u.2) * (q.1 - v.1) := by
    have hmul : (q.2 - v.2) * ((q.1 - xp) / (q.1 - v.1)) =
        (q.2 - u.2) * ((q.1 - xp) / (q.1 - u.1)) := by linarith
    field_simp at hmul
    linarith
  field_simp
  nlinarith

/-- **Sufficiency of (A), (B), and (C)** (`main.tex:222-235`): when every guard in `S` lies at or
left of `xp = rightmostContigSeen C S < C.xR`, the exact sliding height `nextGuardY C S xp`
belongs to the $O(n^3)$ candidate set `potentialGuardLocations C S xp`. -/
theorem nextGuardY_mem_potentialGuardLocations (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region) (hL : C.leftPt ∈ S)
    (hS_left : ∀ g ∈ S, g.1 ≤ rightmostContigSeen C S)
    (hlt : rightmostContigSeen C S < C.xR) :
    nextGuardY C S (rightmostContigSeen C S) ∈
      potentialGuardLocations C S (rightmostContigSeen C S) := by
  set xp := rightmostContigSeen C S
  set yStar := nextGuardY C S xp
  obtain ⟨hxp1, hxp2, -, -⟩ := rightmostContigSeen_spec C hS hL
  have hy_eq : yStar =
    sInf ((fun x ↦ visUpperBound C xp (x, C.ceilFun x)) '' unseenVisSet C S xp) :=
    nextGuardY_eq_sInf C hS hL hlt
  have hne := unseenVisSet_nonempty C hS hL hlt
  have hbdd := bddBelow_visUpperBound_unseen C S xp
  have hC_floor : C.floorFun xp ∈ potentialGuardLocations C S xp := by
    simp [potentialGuardLocations, potentialGuardLocationsC]
  have hC_ceil : C.ceilFun xp ∈ potentialGuardLocations C S xp := by
    simp [potentialGuardLocations, potentialGuardLocationsC]
  have hA_mem : ∀ w₁ w₂ : ℝ × ℝ, w₁ ∈ C.floor ++ C.ceil → w₂ ∈ C.floor ++ C.ceil →
      rayHeightAt xp w₁ w₂ ∈ potentialGuardLocations C S xp := by
    intro w₁ w₂ h1 h2
    unfold potentialGuardLocations potentialGuardLocationsA
    rw [List.mem_append, List.mem_append]
    left; left
    exact List.mem_flatMap.mpr ⟨w₁, h1, List.mem_map.mpr ⟨w₂, h2, rfl⟩⟩
  have hB_mem : ∀ r ∈ ceilingRayHits C S, ∀ u ∈ C.floor ++ C.ceil,
      rayHeightAt xp r u ∈ potentialGuardLocations C S xp := by
    intro r hr u hu
    unfold potentialGuardLocations potentialGuardLocationsB
    rw [List.mem_append, List.mem_append]
    left; right
    exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨u, hu, rfl⟩⟩
  -- Pick a minimizing sequence `x_n ∈ unseenVisSet C S xp` with `visUpperBound (x_n) → yStar`:
  have hex_seq : ∀ n : ℕ, ∃ x ∈ unseenVisSet C S xp,
      visUpperBound C xp (x, C.ceilFun x) < yStar + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt_n : yStar < yStar + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [hy_eq] at hlt_n
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt (hne.image _) hlt_n
    rw [← hy_eq] at hlt'
    exact ⟨x, hx, hlt'⟩
  choose xseq hxseq_mem hxseq_lt using hex_seq
  have hxseq_Icc : ∀ n, xseq n ∈ Icc xp C.xR := fun n ↦
    ⟨((mem_unseenVisSet_iff.mp (hxseq_mem n)).1).le, (mem_unseenVisSet_iff.mp (hxseq_mem n)).2.1⟩
  obtain ⟨xStar, -, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hxseq_Icc
  have hval_tend : Tendsto (fun n ↦ visUpperBound C xp (xseq (φ n), C.ceilFun (xseq (φ n))))
      atTop (𝓝 yStar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ ↦ yStar + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 yStar) by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add h0)
      (fun n ↦ by rw [hy_eq]; exact csInf_le hbdd ⟨xseq (φ n), hxseq_mem (φ n), rfl⟩)
      (fun n ↦ (hxseq_lt (φ n)).le)
  -- Pigeonhole into a single ceiling edge `j`:
  have hmem_edge_ex : ∀ n, ∃ j : Fin (C.ceil.length - 1),
      xseq (φ n) ∈ Ioc (max xp C.ceil[j.val].1)
        (C.ceil[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)).1 := by
    intro n
    have hmem_n := mem_unseenVisSet_iff.mp (hxseq_mem (φ n))
    have hx_gt := hmem_n.1
    have hx_le := hmem_n.2.1
    have hxL' : (C.ceil.head C.ceil_ne_nil).1 ≤ xseq (φ n) := by
      rw [← C.leftPt_eq_ceil_head]; exact hxp1.trans hx_gt.le
    have hxR' : xseq (φ n) ≤ (C.ceil.getLast C.ceil_ne_nil).1 := by
      rw [← C.rightPt_eq_ceil_getLast]; exact hx_le
    obtain ⟨j, hj, h1, h2⟩ := exists_edge_of_mem_Icc (x := xseq (φ n)) C.ceil_two_le C.ceil_sorted
      hxL' hxR'
    by_cases heq : xseq (φ n) = C.ceil[j].1
    · have hj_pos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0
        have h0' : C.ceil[0].1 = C.xL := congrArg Prod.fst C.ceil_getElem_zero_eq_leftPt
        linarith
      refine ⟨⟨j - 1, by omega⟩, ?_, by simp only [show j - 1 + 1 = j by omega]; exact heq.le⟩
      have hlt_prev : C.ceil[j - 1].1 < C.ceil[j].1 :=
        pairwise_lt_getElem C.ceil_sorted (by omega) (by omega) (by omega)
      exact max_lt hx_gt (heq ▸ hlt_prev)
    · exact ⟨⟨j, by omega⟩, max_lt hx_gt (lt_of_le_of_ne h1 (Ne.symm heq)), h2⟩
  choose edgeIdx hedgeIdx using hmem_edge_ex
  obtain ⟨jFin, hj_inf⟩ := Finite.exists_infinite_fiber edgeIdx
  obtain ⟨ψ, hψ_mono, hψ_eq⟩ := Filter.extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hj_inf))
  set j := jFin.val
  have hj : j + 1 < C.ceil.length := by have := jFin.isLt; omega
  set a := C.ceil[j]
  set b := C.ceil[j + 1]
  have hab : a.1 < b.1 := pairwise_lt_getElem C.ceil_sorted (by omega) hj (by omega)
  have hb_le_xR : b.1 ≤ C.xR := by
    have h1 : b.1 ≤ C.ceil[C.ceil.length - 1].1 :=
      sorted_x_le_of_le C.ceil_sorted hj (by omega) (by omega)
    rwa [C.ceil_getElem_last_eq_rightPt] at h1
  set subseq : ℕ → ℝ := fun n ↦ xseq (φ (ψ n))
  have hsub_in : ∀ n, subseq n ∈ Ioc (max xp a.1) b.1 := fun n ↦ by
    have htmp := hedgeIdx (ψ n); rw [hψ_eq n] at htmp; exact htmp
  have hsub_unseen : ∀ n, subseq n ∈ unseenVisSet C S xp := fun n ↦ hxseq_mem (φ (ψ n))
  have hsub_tend : Tendsto subseq atTop (𝓝 xStar) := hφ_tend.comp hψ_mono.tendsto_atTop
  have hval_sub_tend : Tendsto (fun n ↦ visUpperBound C xp (subseq n, C.ceilFun (subseq n)))
      atTop (𝓝 yStar) := hval_tend.comp hψ_mono.tendsto_atTop
  have hxStar_edge : xStar ∈ Icc (max xp a.1) b.1 :=
    isClosed_Icc.mem_of_tendsto hsub_tend (Eventually.of_forall fun n ↦
      ⟨(hsub_in n).1.le, (hsub_in n).2⟩)
  have hyStar_eq_lim : edgeUpperLimit C xp a b xStar = yStar := by
    have h1 : Tendsto (fun n ↦ edgeUpperLimit C xp a b (subseq n)) atTop
        (𝓝 (edgeUpperLimit C xp a b xStar)) :=
      ((continuousOn_edgeUpperLimit C hj) xStar hxStar_edge).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_tend
          (Eventually.of_forall fun n ↦ ⟨(hsub_in n).1.le, (hsub_in n).2⟩))
    have h2 : (fun n ↦ edgeUpperLimit C xp a b (subseq n)) =
        (fun n ↦ visUpperBound C xp (subseq n, C.ceilFun (subseq n))) := by
      funext n
      exact edgeUpperLimit_eq_visUpperBound C hj (hsub_in n).1 (hsub_in n).2
    rw [h2] at h1
    exact tendsto_nhds_unique h1 hval_sub_tend
  -- Exclude the trivial Type (C) and edge-ray Type (A) cases first:
  by_cases h_is_ceil : yStar = C.ceilFun xp
  · rw [h_is_ceil]; exact hC_ceil
  · by_cases h_is_floor : yStar = C.floorFun xp
    · rw [h_is_floor]; exact hC_floor
    · by_cases h_is_edge_ray : yStar = edgeSlope a b * xp + edgeIntercept a b
      · rw [h_is_edge_ray]
        have hray_ab : rayHeightAt xp b a = edgeSlope a b * xp + edgeIntercept a b := by
          have hne : b.1 - a.1 ≠ 0 := (sub_pos.mpr hab).ne'
          simp only [rayHeightAt_eq, edgeSlope_eq, edgeIntercept_eq]; field_simp; ring
        rw [← hray_ab]
        exact hA_mem b a (List.mem_append_right _ (List.getElem_mem hj))
          (List.mem_append_right _ (List.getElem_mem (show j < C.ceil.length by omega)))
      · have hxStar_gt : xp < xStar := by
          by_contra hle
          exact h_is_ceil
            (hyStar_eq_lim.symm.trans (edgeUpperLimit_of_le C xp a b (le_of_not_gt hle)))
        have hex_u : ∃ u ∈ C.ceil, xp < u.1 ∧ u.1 < a.1 ∧
            yStar = rayHeightAt xp (xStar, edgeSlope a b * xStar + edgeIntercept a b) u := by
          rcases edgeUpperLimit_attained C xp a b hxStar_gt with h | ⟨_, _, _, _, h⟩ |
              ⟨u, huc, hu1, hua, h⟩
          · exact absurd (hyStar_eq_lim.symm.trans h) h_is_ceil
          · exact absurd (hyStar_eq_lim.symm.trans h) h_is_edge_ray
          · exact ⟨u, huc, hu1, hua, hyStar_eq_lim.symm.trans h⟩
        obtain ⟨u, huc, hu1, hu_lt_a, hy_u⟩ := hex_u
        -- (1) `xStar = a.1` or `xStar = b.1` -> Type A!
        by_cases hx_a : xStar = a.1
        · rw [hy_u, hx_a, edge_line_left]
          exact hA_mem a u
            (List.mem_append_right _ (List.getElem_mem (show j < C.ceil.length by omega)))
            (List.mem_append_right _ huc)
        · by_cases hx_b : xStar = b.1
          · rw [hy_u, hx_b, edge_line_right hab]
            exact hA_mem b u (List.mem_append_right _ (List.getElem_mem hj))
              (List.mem_append_right _ huc)
          · have ha_lt_xS : a.1 < xStar := lt_of_le_of_ne ((le_max_right _ _).trans hxStar_edge.1)
              (Ne.symm hx_a)
            have hxS_lt_b : xStar < b.1 := lt_of_le_of_ne hxStar_edge.2 hx_b
            have hceil_xS : C.ceilFun xStar = edgeSlope a b * xStar + edgeIntercept a b :=
              ceilFun_eq_edge_line C hj ha_lt_xS.le hxS_lt_b.le
            -- (2) `xStar` is seen by some `g ∈ S` -> `xStar` is a ray hit in `C(S)` -> Type B!
            by_cases hseen_xS : ∃ g ∈ S, HalfSees C.toSimplePolygon (mkPlane g.1 g.2)
                (mkPlane xStar (C.ceilFun xStar))
            · obtain ⟨g, hgS, hsees_xS⟩ := hseen_xS
              set iv := guardEdgeInterval C g a b
              have hxS_in : xStar ∈ Icc iv.1 iv.2 :=
                (mem_guardEdgeInterval_iff C (hS g hgS) hj).mpr ⟨⟨ha_lt_xS.le, hxS_lt_b.le⟩,
                  hsees_xS⟩
              have hxS_end : xStar = iv.1 ∨ xStar = iv.2 := by
                by_contra hnot
                push Not at hnot
                have hxS_int : xStar ∈ Ioo iv.1 iv.2 :=
                  ⟨lt_of_le_of_ne hxS_in.1 (Ne.symm hnot.1), lt_of_le_of_ne hxS_in.2 hnot.2⟩
                obtain ⟨N, hN⟩ :=
                  eventually_atTop.mp (hsub_tend.eventually (isOpen_Ioo.mem_nhds hxS_int))
                have hseen_N := ((mem_guardEdgeInterval_iff C (hS g hgS) hj).mp
                  ⟨(hN N le_rfl).1.le, (hN N le_rfl).2.le⟩).2
                exact (mem_unseenVisSet_iff.mp (hsub_unseen N)).2.2.1 g hgS hseen_N
              have hstrict := guardEdgeInterval_endpoints_strict C (hS g hgS) hj
                (hxS_in.1.trans hxS_in.2)
              have hP_xS : xStar = a.1 ∨ xStar = b.1 ∨ xStar = g.1 ∨
                  ∃ w ∈ C.floor ++ C.ceil, g.1 < w.1 ∧ w.1 < b.1 ∧
                    lineCrossDenom w g (edgeSlope a b) ≠ 0 ∧
                    xStar = lineCrossEdgeX w g (edgeSlope a b) (edgeIntercept a b) ∧
                    (w.1 < a.1 ∨ w.1 < xStar) := by
                rcases hxS_end with h | h
                · rw [h]; exact hstrict.1
                · rw [h]; exact hstrict.2
              have hgxS : g.1 < xStar := lt_of_le_of_lt (hS_left g hgS) hxStar_gt
              rcases hP_xS with h | h | h | ⟨w, hwv, hgw, _, hA_ne, hxS_eq, hw_lt⟩
              · exact absurd h hx_a
              · exact absurd h hx_b
              · exact absurd h hgxS.ne'
              · have hwxS : w.1 < xStar := by
                  rcases hw_lt with h1 | h2
                  · exact h1.trans ha_lt_xS
                  · exact h2
                have hhit : firstCeilRayHit C g w = some (xStar, C.ceilFun xStar) := by
                  have := firstCeilRayHit_eq_of_visible_crossing C (hS g hgS) hgw hj hA_ne
                    (hxS_eq ▸ ha_lt_xS) (hxS_eq ▸ hxS_lt_b) (hxS_eq ▸ hwxS) (hxS_eq ▸ hsees_xS)
                  rwa [← hxS_eq] at this
                have hr_mem : (xStar, C.ceilFun xStar) ∈ ceilingRayHits C S := by
                  unfold ceilingRayHits
                  simp only [List.mem_flatMap, List.mem_filterMap]
                  exact ⟨g, hgS, w, hwv, hhit⟩
                rw [hy_u, ← hceil_xS]
                exact hB_mem (xStar, C.ceilFun xStar) hr_mem u (List.mem_append_right _ huc)
            · -- (3) `xStar` is strictly unseen by `S` -> Type A via `visLowerBound = yStar`!
              push Not at hseen_xS
              have hxS_gt_max : max xp a.1 < xStar := max_lt hxStar_gt ha_lt_xS
              -- Neighborhood of `xStar` unseen by `S`:
              have hopen_unseen : ∀ᶠ x in 𝓝 xStar,
                  ∀ g ∈ S, ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2)
                    (mkPlane x (C.ceilFun x)) := by
                have hcont_ceil : Continuous (fun x : ℝ ↦ mkPlane x (C.ceilFun x)) := by
                  have h1 : Continuous (fun x : ℝ ↦
                      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, C.ceilFun x]) := by
                    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
                    rw [continuous_pi_iff]
                    intro k; fin_cases k
                    · exact continuous_id
                    · exact C.continuous_ceilFun
                  exact h1
                have hall : ∀ l : List (ℝ × ℝ),
                    (∀ g ∈ l, ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2)
                      (mkPlane xStar (C.ceilFun xStar))) →
                    ∀ᶠ x in 𝓝 xStar, ∀ g ∈ l,
                      ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x)) := by
                  intro l; induction l with
                  | nil => intro _; exact Eventually.of_forall fun _ _ h ↦ by simp at h
                  | cons g tl ih =>
                    intro hg_all
                    have hcl : IsClosed {x : ℝ | HalfSees C.toSimplePolygon (mkPlane g.1 g.2)
                        (mkPlane x (C.ceilFun x))} :=
                      (isClosed_halfSees_right C.toSimplePolygon_isXMonotone _).preimage hcont_ceil
                    have hg_ev : ∀ᶠ x in 𝓝 xStar,
                        ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x)) :=
                      hcl.isOpen_compl.mem_nhds (hg_all g (by simp))
                    have htl_ev := ih fun g' hg' ↦ hg_all g' (List.mem_cons_of_mem g hg')
                    filter_upwards [hg_ev, htl_ev] with x hx1 hx2 g' hg'
                    rcases List.mem_cons.mp hg' with rfl | hgtl
                    · exact hx1
                    · exact hx2 g' hgtl
                exact hall S hseen_xS
              have hcont_low := continuousAt_visLowerBound_ceilEdge C hxp1 hj hxS_gt_max hxS_lt_b
              have hcont_up : ContinuousAt (fun x ↦ visUpperBound C xp (x, C.ceilFun x)) xStar := by
                have hlim_at : ContinuousAt (edgeUpperLimit C xp a b) xStar :=
                  (continuousOn_edgeUpperLimit C hj).continuousAt
                    (Icc_mem_nhds hxS_gt_max hxS_lt_b)
                refine hlim_at.congr (Filter.eventually_of_mem (Ioo_mem_nhds hxS_gt_max hxS_lt_b)
                  fun x hx ↦ edgeUpperLimit_eq_visUpperBound C hj hx.1 hx.2.le)
              have hlow_le_yS : visLowerBound C xp (xStar, C.ceilFun xStar) ≤ yStar := by
                have h1 : Tendsto (fun n ↦ visLowerBound C xp (subseq n, C.ceilFun (subseq n)))
                    atTop (𝓝 (visLowerBound C xp (xStar, C.ceilFun xStar))) :=
                  hcont_low.tendsto.comp hsub_tend
                exact le_of_tendsto_of_tendsto h1 hval_sub_tend (Eventually.of_forall fun n ↦
                  (mem_unseenVisSet_iff.mp (hsub_unseen n)).2.2.2)
              have hlow_eq_yS : visLowerBound C xp (xStar, C.ceilFun xStar) = yStar := by
                apply le_antisymm hlow_le_yS
                by_contra hlt_low
                push Not at hlt_low
                have hup_xS : visUpperBound C xp (xStar, C.ceilFun xStar) = yStar := by
                  rw [← edgeUpperLimit_eq_visUpperBound C hj hxS_gt_max hxS_lt_b.le]
                  exact hyStar_eq_lim
                have hlt_ev : ∀ᶠ x in 𝓝 xStar,
                    visLowerBound C xp (x, C.ceilFun x) < visUpperBound C xp (x, C.ceilFun x) :=
                  hcont_low.eventually_lt hcont_up (hup_xS.symm ▸ hlt_low)
                have hioo_ev : ∀ᶠ x in 𝓝 xStar, x ∈ Ioo (max xp a.1) b.1 :=
                  Ioo_mem_nhds hxS_gt_max hxS_lt_b
                obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
                  (hopen_unseen.and (hlt_ev.and hioo_ev))
                -- Since `yStar ≠ m * xp + c`, `u.2 - (m * u.1 + c) ≠ 0`, so moving `xStar ± δ/2`
                -- strictly decreases `rayHeightAt xp (x, m * x + c) u`!
                set m := edgeSlope a b
                set c := edgeIntercept a b
                have hcoeff_ne : u.2 - (m * u.1 + c) ≠ 0 := by
                  intro h0
                  have heq := rayHeightAt_on_line_eq xp m c u (hu_lt_a.trans ha_lt_xS)
                  rw [h0, zero_mul, add_zero] at heq
                  exact h_is_edge_ray (hy_u.trans heq)
                have h_pick : ∀ x' : ℝ, dist x' xStar < δ →
                    rayHeightAt xp (x', m * x' + c) u < yStar → False := by
                  intro x' hdist hray_lt
                  obtain ⟨hunseen', hvis', hin'⟩ := hball hdist
                  have hx'_gt : xp < x' := lt_of_le_of_lt (le_max_left _ _) hin'.1
                  have hx'_leR : x' ≤ C.xR := hin'.2.le.trans hb_le_xR
                  have hx'_mem : x' ∈ unseenVisSet C S xp :=
                    mem_unseenVisSet_iff.mpr ⟨hx'_gt, hx'_leR, hunseen', hvis'.le⟩
                  have hy_le : yStar ≤ visUpperBound C xp (x', C.ceilFun x') := by
                    rw [hy_eq]; exact csInf_le hbdd ⟨x', hx'_mem, rfl⟩
                  have hup_le : visUpperBound C xp (x', C.ceilFun x') ≤
                      rayHeightAt xp (x', m * x' + c) u := by
                    have hceq' := ceilFun_eq_edge_line C hj
                      ((le_max_right _ _).trans hin'.1.le) hin'.2.le
                    rw [← hceq']
                    exact ((le_visUpperBound_iff C xp _ _).mp le_rfl).2 u huc hu1
                      (hu_lt_a.trans (lt_of_le_of_lt (le_max_right _ _) hin'.1))
                  linarith
                rcases lt_or_gt_of_ne hcoeff_ne with hneg | hpos
                · -- `u.2 - (m * u.1 + c) < 0`: `rayHeightAt` increases, so pick `x' < xStar`
                  set x' := xStar - min (δ / 2) ((xStar - u.1) / 2)
                  have hstep_pos : 0 < min (δ / 2) ((xStar - u.1) / 2) :=
                    lt_min (half_pos hδ) (half_pos (sub_pos.mpr (hu_lt_a.trans ha_lt_xS)))
                  have hdist : dist x' xStar < δ := by
                    rw [Real.dist_eq, abs_of_neg (by dsimp [x']; linarith)]
                    have := min_le_left (δ / 2) ((xStar - u.1) / 2)
                    dsimp [x']; linarith
                  have hu_x' : u.1 < x' := by
                    have := min_le_right (δ / 2) ((xStar - u.1) / 2)
                    dsimp [x']; linarith
                  have hx'_lt : x' < xStar := by dsimp [x']; linarith
                  have hray_lt : rayHeightAt xp (x', m * x' + c) u < yStar := by
                    rw [hy_u, rayHeightAt_on_line_eq xp m c u hu_x',
                      rayHeightAt_on_line_eq xp m c u (hu_lt_a.trans ha_lt_xS)]
                    have hdiv : (u.1 - xp) / (xStar - u.1) < (u.1 - xp) / (x' - u.1) :=
                      div_lt_div_of_pos_left (sub_pos.mpr hu1) (sub_pos.mpr hu_x')
                        (sub_lt_sub_right hx'_lt u.1)
                    nlinarith
                  exact h_pick x' hdist hray_lt
                · -- `u.2 - (m * u.1 + c) > 0`: `rayHeightAt` decreases, so pick `x' > xStar`
                  set x' := xStar + δ / 2
                  have hdist : dist x' xStar < δ := by
                    rw [Real.dist_eq, abs_of_pos (by dsimp [x']; linarith)]
                    dsimp [x']; linarith
                  have hx'_gt : xStar < x' := by dsimp [x']; linarith
                  have hu_x' : u.1 < x' := (hu_lt_a.trans ha_lt_xS).trans hx'_gt
                  have hray_lt : rayHeightAt xp (x', m * x' + c) u < yStar := by
                    rw [hy_u, rayHeightAt_on_line_eq xp m c u hu_x',
                      rayHeightAt_on_line_eq xp m c u (hu_lt_a.trans ha_lt_xS)]
                    have hdiv : (u.1 - xp) / (x' - u.1) < (u.1 - xp) / (xStar - u.1) :=
                      div_lt_div_of_pos_left (sub_pos.mpr hu1)
                        (sub_pos.mpr (hu_lt_a.trans ha_lt_xS))
                        (sub_lt_sub_right hx'_gt u.1)
                    nlinarith
                  exact h_pick x' hdist hray_lt
              -- Now extract the floor vertex `v ∈ C.floor` attaining `visLowerBound = yStar`:
              rcases visLowerBound_attained C xp (xStar, C.ceilFun xStar) with hfl | ⟨v, hvf, hv1,
                hv2, hveq⟩
              · exact absurd (hlow_eq_yS.symm.trans hfl) h_is_floor
              · have hveq' : rayHeightAt xp (xStar, C.ceilFun xStar) v =
                    rayHeightAt xp (xStar, C.ceilFun xStar) u := by
                  rw [← hveq, hlow_eq_yS, hy_u, hceil_xS]
                have huv_ne : u.1 ≠ v.1 := by
                  intro heq
                  have hu_xL : C.xL < u.1 := lt_of_le_of_lt hxp1 hu1
                  have hu_xR : u.1 < C.xR :=
                    lt_of_lt_of_le (hu_lt_a.trans ha_lt_xS) (hxS_lt_b.le.trans hb_le_xR)
                  have hfc := C.floor_lt_ceil u.1 (by rw [← C.leftPt_eq_floor_head]; exact hu_xL)
                    (by rw [← C.rightPt_eq_floor_getLast]; exact hu_xR)
                  have hv2_eq : v.2 = C.floorFun u.1 := by rw [heq]; exact (C.floorFun_mem hvf).symm
                  have hu2_eq : u.2 = C.ceilFun u.1 := (C.ceilFun_mem huc).symm
                  simp only [rayHeightAt_eq] at hveq'
                  rw [← heq] at hveq'
                  have hpos : 0 < (xStar - xp) / (xStar - u.1) :=
                    div_pos (sub_pos.mpr hxStar_gt) (sub_pos.mpr (hu_lt_a.trans ha_lt_xS))
                  nlinarith
                have hcol := rayHeightAt_eq_of_rayHeightAt_eq hxStar_gt (hu_lt_a.trans ha_lt_xS)
                  hv2 huv_ne hveq'
                rw [hy_u, ← hceil_xS, hcol]
                exact hA_mem u v (List.mem_append_right _ huc) (List.mem_append_left _ hvf)

end Papers.arxiv_2204_13143
