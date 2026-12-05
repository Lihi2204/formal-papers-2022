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

public import Papers.arxiv_2204_13143.PotentialLocations
import Mathlib.Topology.Sequences

/-!
# Algorithm 1 (`Ceiling Guard`) and 2-Approximation (`arXiv:2204.13143`, Section 2.1–2.2)

Formalizes Algorithm 1 (`Ceiling Guard`) of `arXiv:2204.13143`, proves that it terminates in at
most `C.ceil.length - 1` iterations with a complete ceiling guard cover whose placements lie in
the $O(n^3)$ candidate sets `potentialGuardLocations`, and proves the 2-approximation charging
bound `(ceilingGuard P hM).card ≤ 2 * O.card` against any optimal ceiling guard cover `O`.

## Main definitions

* `Papers.arxiv_2204_13143.ceilingGuardLoop`: fuel-bounded iteration of Algorithm 1.
* `Papers.arxiv_2204_13143.ceilingGuardChains`: Algorithm 1 on `XMonotoneChains`.
* `Papers.arxiv_2204_13143.ceilingGuard`: Algorithm 1 on any `IsXMonotone` simple polygon.

## Main results

* `Papers.arxiv_2204_13143.ceilingGuardChains_length_le`
* `Papers.arxiv_2204_13143.ceilingGuardChains_covers`
* `Papers.arxiv_2204_13143.ceilingGuardChains_mem_potential`
* `Papers.arxiv_2204_13143.ceilingGuard_isCeilingGuardCover`
* `Papers.arxiv_2204_13143.ceilingGuard_card_le_two_mul`
-/

public section

namespace Papers.arxiv_2204_13143

open Set Function Topology Filter

/-! ### Algorithm 1 (`Ceiling Guard`) -/

/-- Fuel-bounded iteration of Algorithm 1 (`Ceiling Guard`): repeatedly finds the rightmost
contiguously guarded ceiling `x`-coordinate `xp` and appends `(xp, nextGuardY C S xp)` until
`xp = C.xR`. -/
@[expose] noncomputable def ceilingGuardLoop (C : XMonotoneChains) :
    ℕ → List (ℝ × ℝ) → List (ℝ × ℝ)
  | 0, S => S
  | k + 1, S =>
    let xp := rightmostContigSeen C S
    if xp < C.xR then ceilingGuardLoop C k (S ++ [(xp, nextGuardY C S xp)]) else S

theorem ceilingGuardLoop_zero (C : XMonotoneChains) (S : List (ℝ × ℝ)) :
    ceilingGuardLoop C 0 S = S := rfl

theorem ceilingGuardLoop_succ (C : XMonotoneChains) (k : ℕ) (S : List (ℝ × ℝ)) :
    ceilingGuardLoop C (k + 1) S =
      let xp := rightmostContigSeen C S
      if xp < C.xR then ceilingGuardLoop C k (S ++ [(xp, nextGuardY C S xp)]) else S := rfl

/-- Algorithm 1 (`Ceiling Guard`) on `XMonotoneChains`, returning guards in strict left-to-right
order. -/
@[expose] noncomputable def ceilingGuardChains (C : XMonotoneChains) : List (ℝ × ℝ) :=
  ceilingGuardLoop C C.ceil.length [C.leftPt]

/-- Algorithm 1 (`Ceiling Guard`) on an `$x$-monotone` simple polygon `P`. -/
noncomputable def ceilingGuard (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  ((ceilingGuardChains (chainsOf P hM)).map fun g ↦ mkPlane g.1 g.2).toFinset

/-! ### Monotonicity, Initial Edge Coverage, and Advancement -/

private theorem rightmostContigSeen_mono (C : XMonotoneChains) {S S' : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region)
    (hS' : ∀ g ∈ S', mkPlane g.1 g.2 ∈ C.region)
    (hL : C.leftPt ∈ S) (hsub : ∀ g ∈ S, g ∈ S') :
    rightmostContigSeen C S ≤ rightmostContigSeen C S' := by
  by_contra hgt
  have hlt : rightmostContigSeen C S' < rightmostContigSeen C S := lt_of_not_ge hgt
  obtain ⟨h1, h2, hcov, -⟩ := rightmostContigSeen_spec C hS hL
  obtain ⟨-, -, -, hgap'⟩ := rightmostContigSeen_spec C hS' (hsub C.leftPt hL)
  obtain ⟨xg, hxg1, _, hno'⟩ := hgap' (hlt.trans_le h2)
  set x := (rightmostContigSeen C S' + min xg (rightmostContigSeen C S)) / 2
  have hmin_gt : rightmostContigSeen C S' < min xg (rightmostContigSeen C S) := lt_min hxg1 hlt
  have hx_gt : rightmostContigSeen C S' < x := by dsimp [x]; linarith
  have hx_lt_min : x < min xg (rightmostContigSeen C S) := by dsimp [x]; linarith
  have hx_lt_xg : x < xg := lt_of_lt_of_le hx_lt_min (min_le_left _ _)
  have hx_le_S : x ≤ rightmostContigSeen C S := hx_lt_min.le.trans (min_le_right _ _)
  have hx_geL : C.xL ≤ x :=
    ((rightmostContigSeen_spec C hS' (hsub C.leftPt hL)).1).trans hx_gt.le
  obtain ⟨g, hgS, hsees⟩ := hcov x ⟨hx_geL, hx_le_S⟩
  exact hno' x ⟨hx_gt, hx_lt_xg⟩ g (hsub g hgS) hsees

private theorem leftPt_mem_region (C : XMonotoneChains) :
    mkPlane C.leftPt.1 C.leftPt.2 ∈ C.region := by
  have h0 := C.ceilFun_mem (List.getElem_mem (show 0 < C.ceil.length by
    have := C.ceil_two_le; omega))
  have h0f := C.floorFun_mem (List.getElem_mem (show 0 < C.floor.length by
    have := C.floor_two_le; omega))
  rw [C.ceil_getElem_zero_eq_leftPt] at h0
  rw [C.floor_getElem_zero_eq_leftPt] at h0f
  exact C.mem_region_iff.mpr ⟨by simp [C.xL_eq], by simp [C.xL_lt_xR.le],
    by simp [h0f], by simp [h0]⟩

private theorem leftPt_sees_first_ceil_edge (C : XMonotoneChains) :
    ∀ x ∈ Icc C.xL (C.ceil[1]'(by have := C.ceil_two_le; omega)).1,
      HalfSees C.toSimplePolygon (mkPlane C.leftPt.1 C.leftPt.2) (mkPlane x (C.ceilFun x)) := by
  have h1_lt : 1 < C.ceil.length := by have := C.ceil_two_le; omega
  set a := C.ceil[0]'(by omega)
  set b := C.ceil[1]'h1_lt
  have ha_eq : a = C.leftPt := C.ceil_getElem_zero_eq_leftPt
  have hab : a.1 < b.1 := pairwise_lt_getElem C.ceil_sorted (by omega) h1_lt (by omega)
  have hb_le_xR : b.1 ≤ C.xR := by
    have hlast : b.1 ≤ C.ceil[C.ceil.length - 1].1 :=
      sorted_x_le_of_le C.ceil_sorted h1_lt (by omega) (by omega)
    rwa [C.ceil_getElem_last_eq_rightPt] at hlast
  have hL_reg : mkPlane C.leftPt.1 C.leftPt.2 ∈ C.region := leftPt_mem_region C
  intro x ⟨hx1, hx2⟩
  have hx_reg : mkPlane x (C.ceilFun x) ∈ C.region :=
    C.mem_region_iff.mpr ⟨hx1, hx2.trans hb_le_xR,
      C.floorFun_le_ceilFun hx1 (hx2.trans hb_le_xR), le_rfl⟩
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · exact halfSees_same_x C.toSimplePolygon_isXMonotone
      (by rw [C.polygonRegion_toSimplePolygon]; exact hL_reg)
      (by rw [C.polygonRegion_toSimplePolygon]; exact hx_reg) (by simp [XMonotoneChains.xL_eq])
  · rw [halfSees_iff_vertices C hL_reg hx_reg (by simpa [XMonotoneChains.xL_eq] using hlt)]
    refine ⟨fun v hvf hv1 hv2 ↦ ?_, fun u huc hu1 hu2 ↦ ?_⟩
    · simp only [mkPlane_zero] at hv1 hv2
      have hfc := C.floor_lt_ceil v.1
        (by rw [← C.leftPt_eq_floor_head]; exact hv1)
        (by rw [← C.rightPt_eq_floor_getLast]; exact lt_of_lt_of_le hv2 (hx2.trans hb_le_xR))
      have ha1 : a.1 = C.leftPt.1 := congrArg Prod.fst ha_eq
      have ha2 : a.2 = C.leftPt.2 := congrArg Prod.snd ha_eq
      have hlh : lineHeight (mkPlane C.leftPt.1 C.leftPt.2) (mkPlane x (C.ceilFun x)) v.1 =
          C.ceilFun v.1 := by
        rw [ceilFun_eq_edge_line C h1_lt (ha1.symm ▸ hv1.le) (hv2.le.trans hx2),
          ceilFun_eq_edge_line C h1_lt (ha1.symm ▸ hlt.le) hx2]
        have hne : x - C.leftPt.1 ≠ 0 := (sub_pos.mpr hlt).ne'
        simp only [lineHeight_eq, mkPlane_zero, mkPlane_one]
        rw [← ha1, ← ha2]
        have hleft : edgeSlope C.ceil[0] C.ceil[0 + 1] * a.1 +
            edgeIntercept C.ceil[0] C.ceil[0 + 1] = a.2 := edge_line_left
        have hne' : x - a.1 ≠ 0 := ha1.symm ▸ hne
        field_simp
        nlinarith
      rw [hlh, ← C.floorFun_mem hvf]
      exact hfc.le
    · simp only [mkPlane_zero] at hu1 hu2
      obtain ⟨k, hk, huk⟩ := List.getElem_of_mem huc
      rcases k with _ | _
      · have h0 : u.1 = C.leftPt.1 := by
          rw [← huk, C.ceil_getElem_zero_eq_leftPt]
        linarith
      · have hle : b.1 ≤ u.1 := by
          rw [← huk]; exact sorted_x_le_of_le C.ceil_sorted h1_lt hk (by omega)
        linarith

private theorem rightmostContigSeen_ge_of_covers (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region) (hL : C.leftPt ∈ S)
    {xr : ℝ} (hxr_le : xr ≤ C.xR)
    (hcov : ∀ x ∈ Icc C.xL xr, ∃ g ∈ S,
      HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x))) :
    xr ≤ rightmostContigSeen C S := by
  by_contra hlt
  have hr_lt : rightmostContigSeen C S < xr := lt_of_not_ge hlt
  obtain ⟨h1, -, -, hgap⟩ := rightmostContigSeen_spec C hS hL
  obtain ⟨xg, hxg1, _, hno⟩ := hgap (hr_lt.trans_le hxr_le)
  set x := (rightmostContigSeen C S + min xg xr) / 2
  have hmin_gt : rightmostContigSeen C S < min xg xr := lt_min hxg1 hr_lt
  have hx_gt : rightmostContigSeen C S < x := by dsimp [x]; linarith
  have hx_lt_min : x < min xg xr := by dsimp [x]; linarith
  have hx_lt_xg : x < xg := lt_of_lt_of_le hx_lt_min (min_le_left _ _)
  have hx_le_xr : x ≤ xr := hx_lt_min.le.trans (min_le_right _ _)
  obtain ⟨g, hgS, hsees⟩ := hcov x ⟨h1.trans hx_gt.le, hx_le_xr⟩
  exact hno x ⟨hx_gt, hx_lt_xg⟩ g hgS hsees

private noncomputable def ceilVertsCovered (C : XMonotoneChains) (S : List (ℝ × ℝ)) : ℕ :=
  C.ceil.countP fun u ↦ decide (u.1 ≤ rightmostContigSeen C S)

private theorem ceilVertsCovered_le (C : XMonotoneChains) (S : List (ℝ × ℝ)) :
    ceilVertsCovered C S ≤ C.ceil.length :=
  List.countP_le_length

private theorem countP_strict_mono_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (himp : ∀ a ∈ l, p a = true → q a = true)
    (hex : ∃ a ∈ l, p a = false ∧ q a = true) :
    l.countP p + 1 ≤ l.countP q := by
  induction l with
  | nil => obtain ⟨_, h, _⟩ := hex; simp at h
  | cons a tl ih =>
    simp only [List.countP_cons]
    obtain ⟨w, hw, hpw, hqw⟩ := hex
    rcases List.mem_cons.mp hw with rfl | hwtl
    · rw [hpw, hqw]
      have hle : tl.countP p ≤ tl.countP q :=
        List.countP_mono_left fun x hx hpx ↦ himp x (List.mem_cons_of_mem w hx) hpx
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · have hih := ih (fun x hx ↦ himp x (List.mem_cons_of_mem a hx)) ⟨w, hwtl, hpw, hqw⟩
      have ha := himp a (by simp)
      cases hpa : p a <;> cases hqa : q a <;> simp_all; omega

private theorem ceilVertsCovered_init (C : XMonotoneChains) :
    2 ≤ ceilVertsCovered C [C.leftPt] := by
  have h1_lt : 1 < C.ceil.length := by have := C.ceil_two_le; omega
  have hL_reg : mkPlane C.leftPt.1 C.leftPt.2 ∈ C.region := leftPt_mem_region C
  have hb_le_xR : (C.ceil[1]'h1_lt).1 ≤ C.xR := by
    have hlast : (C.ceil[1]'h1_lt).1 ≤ C.ceil[C.ceil.length - 1].1 :=
      sorted_x_le_of_le C.ceil_sorted h1_lt (by omega) (by omega)
    rwa [C.ceil_getElem_last_eq_rightPt] at hlast
  have hxp_ge : (C.ceil[1]'h1_lt).1 ≤ rightmostContigSeen C [C.leftPt] :=
    rightmostContigSeen_ge_of_covers C (by simp [hL_reg]) (by simp) hb_le_xR fun x hx ↦
      ⟨C.leftPt, by simp, leftPt_sees_first_ceil_edge C x hx⟩
  have h0_lt : (C.ceil[0]'(by omega)).1 < (C.ceil[1]'h1_lt).1 :=
    pairwise_lt_getElem C.ceil_sorted (by omega) h1_lt (by omega)
  rcases hcl : C.ceil with _ | ⟨u0, _ | ⟨u1, rest⟩⟩
  · simp [hcl] at h1_lt
  · simp [hcl] at h1_lt
  · have hu0 : u0.1 ≤ rightmostContigSeen C [C.leftPt] := by
      have : u0 = C.ceil[0]'(by omega) := by simp [hcl]
      rw [this]; exact h0_lt.le.trans hxp_ge
    have hu1 : u1.1 ≤ rightmostContigSeen C [C.leftPt] := by
      have : u1 = C.ceil[1]'h1_lt := by simp [hcl]
      rw [this]; exact hxp_ge
    unfold ceilVertsCovered
    rw [hcl]
    simp only [List.countP_cons, decide_eq_true hu0, decide_eq_true hu1, ↓reduceIte]
    omega

private theorem exists_ceil_edge_straddling (C : XMonotoneChains) {xp : ℝ}
    (hxp1 : C.xL ≤ xp) (hlt : xp < C.xR) :
    ∃ (j : ℕ) (hj : j + 1 < C.ceil.length), C.ceil[j].1 ≤ xp ∧ xp < C.ceil[j + 1].1 := by
  have hL : (C.ceil.head C.ceil_ne_nil).1 ≤ xp := by
    rw [← C.leftPt_eq_ceil_head]; exact hxp1
  have hR : xp ≤ (C.ceil.getLast C.ceil_ne_nil).1 := by
    rw [← C.rightPt_eq_ceil_getLast]; exact hlt.le
  obtain ⟨j, hj, h1, h2⟩ := exists_edge_of_mem_Icc (x := xp) C.ceil_two_le C.ceil_sorted hL hR
  by_cases heq : xp = C.ceil[j + 1].1
  · have hj2 : j + 2 < C.ceil.length := by
      by_contra hge
      have hlast : j + 1 = C.ceil.length - 1 := by omega
      have hxR : C.ceil[j + 1].1 = C.xR := by
        have heq_elem : C.ceil[j + 1] = C.ceil[C.ceil.length - 1] := by congr 1
        rw [heq_elem, C.ceil_getElem_last_eq_rightPt]
      linarith
    have hlt2 : C.ceil[j + 1].1 < C.ceil[j + 2].1 :=
      pairwise_lt_getElem C.ceil_sorted hj hj2 (by omega)
    exact ⟨j + 1, hj2, heq.symm.le, heq ▸ hlt2⟩
  · exact ⟨j, hj, h1, lt_of_le_of_ne h2 heq⟩

private theorem ceilingGuard_step_advance (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region) (hL : C.leftPt ∈ S)
    (hlt : rightmostContigSeen C S < C.xR) :
    let xp := rightmostContigSeen C S
    let S' := S ++ [(xp, nextGuardY C S xp)]
    (∀ g ∈ S', mkPlane g.1 g.2 ∈ C.region) ∧
    xp < rightmostContigSeen C S' ∧
    ceilVertsCovered C S + 1 ≤ ceilVertsCovered C S' := by
  intro xp S'
  obtain ⟨hxp1, hxp2, hcov, -⟩ := rightmostContigSeen_spec C hS hL
  obtain ⟨hy1, hy2⟩ := nextGuardY_mem_Icc C hS hL hlt
  have hg_reg : mkPlane xp (nextGuardY C S xp) ∈ C.region :=
    C.mem_region_iff.mpr ⟨hxp1, hxp2, hy1, hy2⟩
  have hS'_reg : ∀ g ∈ S', mkPlane g.1 g.2 ∈ C.region := by
    intro g hg
    simp only [S', List.mem_append, List.mem_singleton] at hg
    rcases hg with hgS | rfl
    · exact hS g hgS
    · exact hg_reg
  obtain ⟨j, hj, hxp_ge, hxp_lt⟩ := exists_ceil_edge_straddling C hxp1 hlt
  have hb_le_xR : C.ceil[j + 1].1 ≤ C.xR := by
    have hlast : C.ceil[j + 1].1 ≤ C.ceil[C.ceil.length - 1].1 :=
      sorted_x_le_of_le C.ceil_sorted hj (by omega) (by omega)
    rwa [C.ceil_getElem_last_eq_rightPt] at hlast
  have hsees_edge := nextGuardY_sees_edge_right C hS hL hlt hj hxp_ge hxp_lt
  have hcov' : ∀ x ∈ Icc C.xL C.ceil[j + 1].1, ∃ g ∈ S',
      HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x)) := by
    intro x ⟨hx1, hx2⟩
    by_cases hle : x ≤ xp
    · obtain ⟨g, hgS, hsees⟩ := hcov x ⟨hx1, hle⟩
      exact ⟨g, List.mem_append_left _ hgS, hsees⟩
    · exact ⟨(xp, nextGuardY C S xp), by simp [S'], hsees_edge x ⟨le_of_not_ge hle, hx2⟩⟩
  have hxp'_ge : C.ceil[j + 1].1 ≤ rightmostContigSeen C S' :=
    rightmostContigSeen_ge_of_covers C hS'_reg (List.mem_append_left _ hL) hb_le_xR hcov'
  have hxp_lt' : xp < rightmostContigSeen C S' := lt_of_lt_of_le hxp_lt hxp'_ge
  have hcnt : ceilVertsCovered C S + 1 ≤ ceilVertsCovered C S' := by
    refine countP_strict_mono_of_imp C.ceil _ _ ?_ ?_
    · intro u _ hu
      exact decide_eq_true ((of_decide_eq_true hu).trans hxp_lt'.le)
    · exact ⟨C.ceil[j + 1], List.getElem_mem hj,
        decide_eq_false (not_le.mpr hxp_lt), decide_eq_true hxp'_ge⟩
  exact ⟨hS'_reg, hxp_lt', hcnt⟩

/-! ### Trace Invariant and Termination -/

/-- Inductive trace invariant satisfied by every prefix produced during `ceilingGuardLoop`. -/
private structure CeilingGuardTrace (C : XMonotoneChains) (S : List (ℝ × ℝ)) : Prop where
  nonempty : S ≠ []
  head_eq : S[0]'(List.length_pos_of_ne_nil nonempty) = C.leftPt
  in_region : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region
  step_spec : ∀ (i : ℕ) (hi : i + 1 < S.length),
    let pref := S.take (i + 1)
    rightmostContigSeen C pref < C.xR ∧
    S[i + 1] = (rightmostContigSeen C pref, nextGuardY C pref (rightmostContigSeen C pref))
  strict_mono : ∀ (i j : ℕ) (hi : i < S.length) (hj : j < S.length), i < j → S[i].1 < S[j].1
  verts_ge : S.length + 1 ≤ ceilVertsCovered C S
  last_le_reach : ∀ g ∈ S, g.1 ≤ rightmostContigSeen C S

private theorem trace_leftPt_mem {C : XMonotoneChains} {S : List (ℝ × ℝ)}
    (ht : CeilingGuardTrace C S) : C.leftPt ∈ S := by
  rw [← ht.head_eq]
  exact List.getElem_mem (List.length_pos_of_ne_nil ht.nonempty)

private theorem trace_init (C : XMonotoneChains) : CeilingGuardTrace C [C.leftPt] where
  nonempty := by simp
  head_eq := rfl
  in_region := by
    intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    exact leftPt_mem_region C
  step_spec := fun i hi ↦ by simp at hi
  strict_mono := fun i j hi hj hij ↦ by simp at hi hj; omega
  verts_ge := ceilVertsCovered_init C
  last_le_reach := by
    intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    exact (rightmostContigSeen_spec C (by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      have h0 := C.ceilFun_mem (List.getElem_mem (show 0 < C.ceil.length by
        have := C.ceil_two_le; omega))
      have h0f := C.floorFun_mem (List.getElem_mem (show 0 < C.floor.length by
        have := C.floor_two_le; omega))
      rw [C.ceil_getElem_zero_eq_leftPt] at h0
      rw [C.floor_getElem_zero_eq_leftPt] at h0f
      exact C.mem_region_iff.mpr ⟨by simp [XMonotoneChains.xL_eq], by simp [C.xL_lt_xR.le],
        by simp [h0f], by simp [h0]⟩) (by simp)).1

private theorem trace_step {C : XMonotoneChains} {S : List (ℝ × ℝ)}
    (ht : CeilingGuardTrace C S) (hlt : rightmostContigSeen C S < C.xR) :
    CeilingGuardTrace C (S ++ [(rightmostContigSeen C S,
      nextGuardY C S (rightmostContigSeen C S))]) := by
  set xp := rightmostContigSeen C S
  set gnew := (xp, nextGuardY C S xp)
  set S' := S ++ [gnew]
  have hL : C.leftPt ∈ S := trace_leftPt_mem ht
  obtain ⟨hS'_reg, hxp_lt', hcnt⟩ := ceilingGuard_step_advance C ht.in_region hL hlt
  have hlen : S'.length = S.length + 1 := by simp [S']
  -- Show every existing `g ∈ S` has `g.1 < xp`!
  have hall_lt_xp : ∀ g ∈ S, g.1 < xp := by
    intro g hg
    rcases List.getElem_of_mem hg with ⟨idx, hidx, rfl⟩
    by_cases hlast : idx + 1 < S.length
    · have h1 := ht.strict_mono idx (S.length - 1) hidx (by omega) (by omega)
      have h2 := ht.last_le_reach (S[S.length - 1]'(by omega)) (List.getElem_mem (by omega))
      exact lt_of_lt_of_le h1 h2
    · -- `idx = S.length - 1`: either `S.length = 1`,
      -- or `S.length ≥ 2` and `S[idx].1 = rightmostContigSeen (S.take idx) < xp`!
      by_cases hlen1 : S.length = 1
      · have hidx0 : idx = 0 := by omega
        subst hidx0
        have hg0 : S[0] = C.leftPt := ht.head_eq
        rw [hg0]
        have h1_lt : 1 < C.ceil.length := by have := C.ceil_two_le; omega
        have h0_lt : (C.ceil[0]'(by omega)).1 < (C.ceil[1]'h1_lt).1 :=
          pairwise_lt_getElem C.ceil_sorted (by omega) h1_lt (by omega)
        have hS_eq : S = [C.leftPt] := by
          cases S with
          | nil => simp at hlen1
          | cons a tl =>
            cases tl with
            | nil => simp only [List.getElem_cons_zero] at hg0; rw [hg0]
            | cons _ _ => simp at hlen1
        have hb_le_xR : (C.ceil[1]'h1_lt).1 ≤ C.xR := by
          have hl : (C.ceil[1]'h1_lt).1 ≤ C.ceil[C.ceil.length - 1].1 :=
            sorted_x_le_of_le C.ceil_sorted h1_lt (by omega) (by omega)
          rwa [C.ceil_getElem_last_eq_rightPt] at hl
        have hge : (C.ceil[1]'h1_lt).1 ≤ xp := by
          dsimp only [xp]
          rw [hS_eq]
          exact rightmostContigSeen_ge_of_covers C (hS_eq ▸ ht.in_region) (by simp) hb_le_xR
            fun x hx ↦ ⟨C.leftPt, by simp, leftPt_sees_first_ceil_edge C x hx⟩
        rw [C.ceil_getElem_zero_eq_leftPt] at h0_lt
        exact lt_of_lt_of_le h0_lt hge
      · have hidx_eq : idx = S.length - 1 := by omega
        have hpos : 0 < idx := by omega
        obtain ⟨hlt_p, hspec⟩ := ht.step_spec (idx - 1) (by omega)
        have hidx_rew : idx - 1 + 1 = idx := by omega
        have hS_split : S = S.take idx ++ [S[idx]] := by
          have h1 : S = S.take idx ++ S.drop idx := (List.take_append_drop idx S).symm
          have hdrop : S.drop idx = [S[idx]] := by
            rw [List.drop_eq_getElem_cons hidx]
            have hnil : S.drop (idx + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
            rw [hnil]
          rw [← hdrop]; exact h1
        have hpref_reg : ∀ x ∈ S.take idx, mkPlane x.1 x.2 ∈ C.region :=
          fun x hx ↦ ht.in_region x (List.mem_of_mem_take hx)
        have hpref_L : C.leftPt ∈ S.take idx := by
          have h0 : (S.take idx)[0]'(by simp; omega) = C.leftPt := by
            rw [List.getElem_take]; exact ht.head_eq
          rw [← h0]; exact List.getElem_mem (by simp; omega)
        have htake_eq : S.take (idx - 1 + 1) = S.take idx := by rw [hidx_rew]
        rw [htake_eq] at hlt_p hspec
        have hadv := (ceilingGuard_step_advance C hpref_reg hpref_L hlt_p).2.1
        have hSidx_eq : S[idx] = (rightmostContigSeen C (S.take idx),
            nextGuardY C (S.take idx) (rightmostContigSeen C (S.take idx))) := by
          have hget_eq : S[idx] = S[idx - 1 + 1]'(by omega) := by congr 1; omega
          rw [hget_eq]; exact hspec
        have hSeq' : S = S.take idx ++ [(rightmostContigSeen C (S.take idx),
            nextGuardY C (S.take idx) (rightmostContigSeen C (S.take idx)))] := by
          rw [← hSidx_eq]; exact hS_split
        have hfst : S[idx].1 = rightmostContigSeen C (S.take idx) := congrArg Prod.fst hSidx_eq
        rw [hfst]
        dsimp only [xp]
        conv_rhs => rw [hSeq']
        exact hadv
  refine ⟨by simp [S'], ?_, hS'_reg, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem_append_left (List.length_pos_of_ne_nil ht.nonempty)]
    exact ht.head_eq
  · intro i hi
    have htake : S'.take (i + 1) = S.take (i + 1) := by
      dsimp only [S']
      rw [List.take_append_of_le_length (by rw [hlen] at hi; omega)]
    rw [htake]
    by_cases hiS : i + 1 < S.length
    · rw [List.getElem_append_left hiS]
      exact ht.step_spec i hiS
    · have hi_eq : i + 1 = S.length := by rw [hlen] at hi; omega
      have htake_all : S.take (i + 1) = S := List.take_of_length_le (by omega)
      rw [htake_all]
      refine ⟨hlt, ?_⟩
      simp only [S', List.getElem_append_right (show S.length ≤ i + 1 by omega),
        show i + 1 - S.length = 0 by omega, List.getElem_cons_zero, gnew, xp]
  · intro i j hi hj hij
    by_cases hjS : j < S.length
    · rw [List.getElem_append_left (hij.trans hjS), List.getElem_append_left hjS]
      exact ht.strict_mono i j (hij.trans hjS) hjS hij
    · have hj_eq : j = S.length := by rw [hlen] at hj; omega
      have hiS : i < S.length := by omega
      rw [List.getElem_append_left hiS]
      simp only [S', hj_eq, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_cons_zero, gnew]
      exact hall_lt_xp S[i] (List.getElem_mem hiS)
  · have hv := ht.verts_ge
    dsimp only [S', gnew, xp] at hlen ⊢
    omega
  · intro g hg
    simp only [S', List.mem_append, List.mem_singleton] at hg
    rcases hg with hgS | rfl
    · exact (ht.last_le_reach g hgS).trans hxp_lt'.le
    · exact hxp_lt'.le

private theorem ceilingGuardLoop_spec (C : XMonotoneChains) :
    ∀ (k : ℕ) (S : List (ℝ × ℝ)),
      CeilingGuardTrace C S → C.ceil.length - ceilVertsCovered C S ≤ k →
      CeilingGuardTrace C (ceilingGuardLoop C k S) ∧
      rightmostContigSeen C (ceilingGuardLoop C k S) = C.xR := by
  intro k
  induction k with
  | zero =>
    intro S ht hk
    unfold ceilingGuardLoop
    refine ⟨ht, ?_⟩
    have hge : C.ceil.length ≤ ceilVertsCovered C S := by omega
    have hall : ∀ u ∈ C.ceil, u.1 ≤ rightmostContigSeen C S := by
      have hcnt_eq : ceilVertsCovered C S = C.ceil.length :=
        le_antisymm (ceilVertsCovered_le C S) hge
      intro u hu
      exact of_decide_eq_true (List.countP_eq_length.mp hcnt_eq u hu)
    have hxR_le : C.xR ≤ rightmostContigSeen C S := by
      have hmem : C.rightPt ∈ C.ceil := by
        rw [C.rightPt_eq_ceil_getLast]; exact List.getLast_mem C.ceil_ne_nil
      exact hall C.rightPt hmem
    exact le_antisymm (rightmostContigSeen_spec C ht.in_region (trace_leftPt_mem ht)).2.1 hxR_le
  | succ k ih =>
    intro S ht hk
    unfold ceilingGuardLoop
    dsimp only
    split_ifs with hlt
    · have ht' := trace_step ht hlt
      have hadv := (ceilingGuard_step_advance C ht.in_region (trace_leftPt_mem ht) hlt).2.2
      exact ih _ ht' (by omega)
    · exact ⟨ht, le_antisymm
        (rightmostContigSeen_spec C ht.in_region (trace_leftPt_mem ht)).2.1
        (le_of_not_gt hlt)⟩

private theorem ceilingGuardChains_trace (C : XMonotoneChains) :
    CeilingGuardTrace C (ceilingGuardChains C) ∧
    rightmostContigSeen C (ceilingGuardChains C) = C.xR :=
  ceilingGuardLoop_spec C C.ceil.length [C.leftPt] (trace_init C) (by omega)

/-- Algorithm 1 places at most `C.ceil.length - 1` guards (`< n`). -/
theorem ceilingGuardChains_length_le (C : XMonotoneChains) :
    (ceilingGuardChains C).length ≤ C.ceil.length - 1 := by
  have ht := (ceilingGuardChains_trace C).1
  have hle := ceilVertsCovered_le C (ceilingGuardChains C)
  have hge := ht.verts_ge
  omega

/-- Every guard placed by Algorithm 1 lies in `C.region`. -/
theorem ceilingGuardChains_in_region (C : XMonotoneChains) :
    ∀ g ∈ ceilingGuardChains C, mkPlane g.1 g.2 ∈ C.region :=
  (ceilingGuardChains_trace C).1.in_region

/-- Every guard placed by Algorithm 1 (after the leftmost vertex) lies in the $O(n^3)$ candidate
set `potentialGuardLocations` (`main.tex:222-235`). -/
theorem ceilingGuardChains_mem_potential (C : XMonotoneChains) (i : ℕ)
    (hi : i + 1 < (ceilingGuardChains C).length) :
    let pref := (ceilingGuardChains C).take (i + 1)
    (ceilingGuardChains C)[i + 1].2 ∈
      potentialGuardLocations C pref (rightmostContigSeen C pref) := by
  intro pref
  have ht := (ceilingGuardChains_trace C).1
  obtain ⟨hlt, hspec⟩ := ht.step_spec i hi
  have hpref_reg : ∀ g ∈ pref, mkPlane g.1 g.2 ∈ C.region :=
    fun g hg ↦ ht.in_region g (List.mem_of_mem_take hg)
  have hpref_L : C.leftPt ∈ pref := by
    have h0 : pref[0]'(by simp [pref]; omega) = C.leftPt := by
      rw [List.getElem_take]; exact ht.head_eq
    rw [← h0]; exact List.getElem_mem (by simp [pref]; omega)
  have hpref_left : ∀ g ∈ pref, g.1 ≤ rightmostContigSeen C pref := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    have hk_lt : k < i + 1 := by simp only [pref, List.length_take] at hk; omega
    have hget : pref[k]'hk = (ceilingGuardChains C)[k]'(by omega) := List.getElem_take
    rw [hget]
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · rw [ht.head_eq]
      exact (rightmostContigSeen_spec C hpref_reg hpref_L).1
    · obtain ⟨-, hkspec⟩ := ht.step_spec (k - 1) (by omega)
      have hk_rew : k - 1 + 1 = k := by omega
      have hkfst : (ceilingGuardChains C)[k].1 =
          rightmostContigSeen C ((ceilingGuardChains C).take k) := by
        have h1 : (ceilingGuardChains C)[k] =
            (ceilingGuardChains C)[k - 1 + 1]'(by omega) := by congr 1; omega
        rw [h1, hkspec, hk_rew]
      rw [hkfst]
      have hsub : ∀ x ∈ (ceilingGuardChains C).take k, x ∈ pref := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
        have hm_lt : m < k := by simp only [List.length_take] at hm; omega
        have hm_pref : m < pref.length := by simp only [pref, List.length_take]; omega
        have heq : ((ceilingGuardChains C).take k)[m]'hm = pref[m]'hm_pref := by
          simp only [List.getElem_take, pref]
        rw [heq]; exact List.getElem_mem hm_pref
      have htk_reg : ∀ x ∈ (ceilingGuardChains C).take k, mkPlane x.1 x.2 ∈ C.region :=
        fun x hx ↦ hpref_reg x (hsub x hx)
      have htk_L : C.leftPt ∈ (ceilingGuardChains C).take k := by
        have h0 : ((ceilingGuardChains C).take k)[0]'(by simp; omega) = C.leftPt := by
          rw [List.getElem_take]; exact ht.head_eq
        rw [← h0]; exact List.getElem_mem (by simp; omega)
      exact rightmostContigSeen_mono C htk_reg hpref_reg htk_L hsub
  have h2 : (ceilingGuardChains C)[i + 1].2 = nextGuardY C pref (rightmostContigSeen C pref) :=
    congrArg Prod.snd hspec
  rw [h2]
  exact nextGuardY_mem_potentialGuardLocations C hpref_reg hpref_L hpref_left hlt

/-- Algorithm 1 guards the entire ceiling of `C`. -/
theorem ceilingGuardChains_covers (C : XMonotoneChains) :
    ∀ x ∈ Icc C.xL C.xR, ∃ g ∈ ceilingGuardChains C,
      HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x)) := by
  obtain ⟨ht, hreach⟩ := ceilingGuardChains_trace C
  have hcov := (rightmostContigSeen_spec C ht.in_region (trace_leftPt_mem ht)).2.2.1
  rwa [hreach] at hcov

/-- Algorithm 1 produces a valid ceiling guard cover of any `$x$-monotone` polygon `P`. -/
theorem ceilingGuard_isCeilingGuardCover
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) (hM : IsXMonotone P) :
    IsCeilingGuardCover P hM (ceilingGuard P hM) := by
  set C := chainsOf P hM
  rw [isCeilingGuardCover_iff]
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [ceilingGuard, List.mem_toFinset, List.mem_map] at hg
    obtain ⟨p, hp, rfl⟩ := hg
    have hreg := ceilingGuardChains_in_region C p hp
    rwa [← chainsOf_region P hM] at hreg
  · intro q hq
    rw [isCeilingPoint_iff] at hq
    obtain ⟨hx1, hx2, hy⟩ := hq
    obtain ⟨g, hgS, hsees⟩ := ceilingGuardChains_covers C (q 0) ⟨hx1, hx2⟩
    have hq_eq : mkPlane (q 0) (C.ceilFun (q 0)) = q := by
      ext k; fin_cases k
      · simp [mkPlane_zero]
      · simp [mkPlane_one, hy, C]
    rw [hq_eq] at hsees
    refine ⟨mkPlane g.1 g.2, ?_, ?_⟩
    · simp only [ceilingGuard, List.mem_toFinset, List.mem_map]
      exact ⟨g, hgS, rfl⟩
    · exact (halfSees_iff_chainsOf hM).mpr hsees

/-! ### 2-Approximation Charging Proof (Section 2.2) -/

/-- If a guard `o` (`o 0 ≤ xp < q.1`) sees `q ∈ C.region`, then the crossing point
`(xp, y_cross)` of segment `o → q` with vertical line `x = xp` sees `q`. -/
private theorem halfSees_cross_vertical (C : XMonotoneChains) {o : EuclideanSpace ℝ (Fin 2)}
    {xp : ℝ} (hxp1 : C.xL ≤ xp) (hxp2 : xp ≤ C.xR) {q : ℝ × ℝ}
    (hq : mkPlane q.1 q.2 ∈ C.region) (ho_le : o 0 ≤ xp) (hxp_lt : xp < q.1)
    (hsees : HalfSees C.toSimplePolygon o (mkPlane q.1 q.2)) :
    let yw := if o 0 = xp then o 1 else lineHeight o (mkPlane q.1 q.2) xp
    visLowerBound C xp q ≤ yw ∧ yw ≤ visUpperBound C xp q := by
  intro yw
  have hsees_yw : HalfSees C.toSimplePolygon (mkPlane xp yw) (mkPlane q.1 q.2) := by
    by_cases heq : o 0 = xp
    · have ho_eq : mkPlane xp yw = o := by
        ext k; fin_cases k
        · simp [mkPlane_zero, heq]
        · simp [mkPlane_one, yw, heq]
      rwa [ho_eq]
    · have ho_lt : o 0 < xp := lt_of_le_of_ne ho_le heq
      have hyw_eq : yw = lineHeight o (mkPlane q.1 q.2) xp := by
        dsimp only [yw]; simp [heq]
      have hM := C.toSimplePolygon_isXMonotone
      have hreg := C.polygonRegion_toSimplePolygon
      have ho_reg : o ∈ polygonRegion C.toSimplePolygon := ((halfSees_iff _ _ _).mp hsees).1
      have hq_reg : mkPlane q.1 q.2 ∈ polygonRegion C.toSimplePolygon := by rw [hreg]; exact hq
      have hbnd := ((halfSees_iff_region_bounds hM ho_reg hq_reg).mp hsees).2
        (by simpa using ho_lt.trans hxp_lt)
      have hch := chains_eq_functions_of_boundary_eq (chainsOf_boundary C.toSimplePolygon hM)
      have hxp_bnd := hbnd xp ⟨ho_lt, by simpa using hxp_lt⟩
      have hyw_reg : mkPlane xp yw ∈ polygonRegion C.toSimplePolygon := by
        rw [hreg, C.mem_region_iff]
        refine ⟨by simpa using hxp1, by simpa using hxp2, ?_, ?_⟩
        · simp only [mkPlane_zero, mkPlane_one, hyw_eq]
          rw [hch.2.2.1 xp ⟨hxp1, hxp2⟩]; exact hxp_bnd.1
        · simp only [mkPlane_zero, mkPlane_one, hyw_eq]
          rw [hch.2.2.2 xp ⟨hxp1, hxp2⟩]; exact hxp_bnd.2
      rw [halfSees_iff_region_bounds hM hyw_reg hq_reg]
      refine ⟨by simpa using hxp_lt.le, fun _ t ⟨ht1, ht2⟩ ↦ ?_⟩
      simp only [mkPlane_zero] at ht1 ht2
      have hline : lineHeight (mkPlane xp yw) (mkPlane q.1 q.2) t =
          lineHeight o (mkPlane q.1 q.2) t := by
        have h1 : q.1 - xp ≠ 0 := (sub_pos.mpr hxp_lt).ne'
        have h2 : q.1 - o 0 ≠ 0 := (sub_pos.mpr (ho_lt.trans hxp_lt)).ne'
        rw [hyw_eq]
        simp only [lineHeight_eq, mkPlane_zero, mkPlane_one]
        field_simp
        ring
      rw [hline]
      exact hbnd t ⟨ho_lt.trans ht1, by simpa using ht2⟩
  exact (halfSees_vertical_interval_iff C hxp1 hxp2 hq hxp_lt).mp hsees_yw

/-- Linear slope comparison: if `o 0 < xp < x₁ < s` and `lineHeight o (s, ys) x₁ ≤ y₁`, then
`lineHeight o (s, ys) xp ≤ lineHeight o (x₁, y₁) xp`. -/
private theorem lineHeight_le_of_le_mid {o : EuclideanSpace ℝ (Fin 2)} {xp x₁ y₁ s ys : ℝ}
    (ho_xp : o 0 < xp) (hxp_x1 : xp < x₁) (hx1_s : x₁ < s)
    (hmid : lineHeight o (mkPlane s ys) x₁ ≤ y₁) :
    lineHeight o (mkPlane s ys) xp ≤ lineHeight o (mkPlane x₁ y₁) xp := by
  have h1 : 0 < s - o 0 := sub_pos.mpr ((ho_xp.trans hxp_x1).trans hx1_s)
  have h2 : 0 < x₁ - o 0 := sub_pos.mpr (ho_xp.trans hxp_x1)
  have h3 : 0 < xp - o 0 := sub_pos.mpr ho_xp
  simp only [lineHeight_eq, mkPlane_zero, mkPlane_one] at hmid ⊢
  have hslope : (ys - o 1) / (s - o 0) ≤ (y₁ - o 1) / (x₁ - o 0) := by
    have hmul : (ys - o 1) * ((x₁ - o 0) / (s - o 0)) ≤ y₁ - o 1 := by linarith
    rw [div_le_div_iff₀ h1 h2]
    have hmul' : (ys - o 1) * (x₁ - o 0) ≤ (y₁ - o 1) * (s - o 0) := by
      rw [← mul_div_assoc] at hmul
      have := (div_le_iff₀ h1).mp hmul
      linarith
    linarith
  have hmul_xp : (ys - o 1) / (s - o 0) * (xp - o 0) ≤ (y₁ - o 1) / (x₁ - o 0) * (xp - o 0) :=
    mul_le_mul_of_nonneg_right hslope h3.le
  have hl : (ys - o 1) * ((xp - o 0) / (s - o 0)) = (ys - o 1) / (s - o 0) * (xp - o 0) := by
    ring
  have hr : (y₁ - o 1) * ((xp - o 0) / (x₁ - o 0)) = (y₁ - o 1) / (x₁ - o 0) * (xp - o 0) := by
    ring
  linarith

/-- **2-Approximation Charging Theorem** (`main.tex:241-263`): for any optimal ceiling guard cover
`O` of `C.toSimplePolygon`, Algorithm 1 places at most `2 * O.card` guards. -/
theorem ceilingGuardChains_length_le_two_mul (C : XMonotoneChains)
    {O : Finset (EuclideanSpace ℝ (Fin 2))}
    (hO : IsCeilingGuardCover C.toSimplePolygon C.toSimplePolygon_isXMonotone O) :
    (ceilingGuardChains C).length ≤ 2 * O.card := by
  set S := ceilingGuardChains C
  set m := S.length
  obtain ⟨ht, hreach⟩ := ceilingGuardChains_trace C
  have hM := C.toSimplePolygon_isXMonotone
  have hch := chains_eq_functions_of_boundary_eq (chainsOf_boundary C.toSimplePolygon hM)
  have hreg := C.polygonRegion_toSimplePolygon
  rw [isCeilingGuardCover_iff] at hO
  have hO_reg : ∀ o ∈ O, o ∈ C.region := fun o ho ↦ by
    rw [← hreg]; exact hO.1 o ho
  have hO_cov : ∀ x ∈ Icc C.xL C.xR, ∃ o ∈ O,
      HalfSees C.toSimplePolygon o (mkPlane x (C.ceilFun x)) := by
    intro x hx
    have hcp : IsCeilingPoint C.toSimplePolygon hM (mkPlane x (C.ceilFun x)) := by
      rw [isCeilingPoint_iff]
      refine ⟨by simp [← hch.1, hx.1], by simp [← hch.2.1, hx.2], ?_⟩
      simp only [mkPlane_zero, mkPlane_one]
      exact hch.2.2.2 x hx
    exact hO.2 _ hcp
  -- Endpoint array `xCoord i = S[i].1` for `i < m` and `C.xR` for `i = m`:
  let xCoord : ℕ → ℝ := fun i ↦ if hi : i < m then S[i].1 else C.xR
  have hx_lt_step : ∀ i < m, xCoord i < xCoord (i + 1) := by
    intro i hi
    dsimp only [xCoord]
    simp only [hi, ↓reduceDIte]
    by_cases hi1 : i + 1 < m
    · simp only [hi1, ↓reduceDIte]; exact ht.strict_mono i (i + 1) hi hi1 (by omega)
    · simp only [hi1, ↓reduceDIte]
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
      · rw [ht.head_eq]; exact C.xL_lt_xR
      · obtain ⟨hlt, hspec⟩ := ht.step_spec (i - 1) (by dsimp only [m, S] at hi; omega)
        have hrew : i - 1 + 1 = i := by omega
        have hfst : S[i].1 = rightmostContigSeen C (S.take i) := by
          have h1 : S[i] = S[i - 1 + 1]'(by omega) := by congr 1; omega
          rw [h1, hspec, hrew]
        rw [hfst]; rwa [hrew] at hlt
  have hx_mono : ∀ i j, i ≤ j → j ≤ m → xCoord i ≤ xCoord j := by
    intro i j hij hjm
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hx_lt_step k (by omega)).le
  have hx_reach : ∀ i, 1 ≤ i → i ≤ m →
      xCoord i = rightmostContigSeen C (S.take i) := by
    intro i hi1 him
    by_cases him_lt : i < m
    · dsimp only [xCoord]; simp only [him_lt, ↓reduceDIte]
      obtain ⟨-, hspec⟩ := ht.step_spec (i - 1) (by dsimp only [m, S] at him_lt; omega)
      have hrew : i - 1 + 1 = i := by omega
      have h1 : S[i] = S[i - 1 + 1]'(by omega) := by congr 1; omega
      rw [h1, hspec, hrew]
    · have hi_eq : i = m := by omega
      subst hi_eq
      dsimp only [xCoord]; simp only [lt_irrefl m, ↓reduceDIte]
      rw [List.take_length]; exact hreach.symm
  -- Helper: prefix `S.take k` (`1 ≤ k ≤ m`) is in `C.region` and contains `C.leftPt`:
  have htake_ok : ∀ k, 1 ≤ k → k ≤ m →
      (∀ g ∈ S.take k, mkPlane g.1 g.2 ∈ C.region) ∧ C.leftPt ∈ S.take k := by
    intro k hk1 hkm
    refine ⟨fun g hg ↦ ht.in_region g (List.mem_of_mem_take hg), ?_⟩
    have h0 : (S.take k)[0]'(by simp; omega) = C.leftPt := by
      rw [List.getElem_take]; exact ht.head_eq
    rw [← h0]; exact List.getElem_mem (by simp; omega)
  -- Case 2 witness for any `i` with `1 ≤ i < m` and NO `o ∈ O` in `(xCoord i, xCoord (i + 1)]`:
  have hcase2 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (him : i < m),
      (∀ o ∈ O, ¬ (xCoord i < o 0 ∧ o 0 ≤ xCoord (i + 1))) →
      ∃ o ∈ O,
        (∃ s ∈ Ioc (xCoord i) C.xR,
          (∀ g ∈ S.take i, ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2)
            (mkPlane s (C.ceilFun s))) ∧
          HalfSees C.toSimplePolygon o (mkPlane s (C.ceilFun s))) ∧
        (∀ s ∈ Ioc (xCoord (i + 1)) C.xR,
          HalfSees C.toSimplePolygon o (mkPlane s (C.ceilFun s)) →
          ∃ g ∈ S.take (i + 1),
            HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane s (C.ceilFun s))) := by
    intro i hi1 him hnoO
    set S_prev := S.take i
    set S_curr := S.take (i + 1)
    have ⟨hprev_reg, hprev_L⟩ := htake_ok i hi1 him.le
    have ⟨hcurr_reg, hcurr_L⟩ := htake_ok (i + 1) (by omega) him
    set xi := xCoord i
    set xnext := xCoord (i + 1)
    have hxi_eq : xi = rightmostContigSeen C S_prev := hx_reach i hi1 him.le
    have hxnext_eq : xnext = rightmostContigSeen C S_curr := hx_reach (i + 1) (by omega) him
    obtain ⟨hlt_i, hspec_i⟩ := ht.step_spec (i - 1) (by dsimp only [m, S] at him; omega)
    have hrew_i : i - 1 + 1 = i := by omega
    rw [hrew_i] at hlt_i
    have hSi_eq : S[i] = (xi, nextGuardY C S_prev xi) := by
      have h1 : S[i] = S[i - 1 + 1]'(by omega) := by congr 1; omega
      rw [h1, hspec_i, hrew_i, ← hxi_eq]
    set yi := nextGuardY C S_prev xi
    have hxi_spec := rightmostContigSeen_spec C hprev_reg hprev_L
    have hxi1 : C.xL ≤ xi := hxi_eq.symm ▸ hxi_spec.1
    have hxi2 : xi ≤ C.xR := hxi_eq.symm ▸ hxi_spec.2.1
    have hxi_lt : xi < C.xR := hxi_eq.symm ▸ hlt_i
    have hy_inf : yi = sInf ((fun x ↦ visUpperBound C xi (x, C.ceilFun x)) ''
        unseenVisSet C S_prev xi) := by
      dsimp only [yi]; rw [hxi_eq]; exact nextGuardY_eq_sInf C hprev_reg hprev_L hlt_i
    have hne_unseen := unseenVisSet_nonempty C hprev_reg hprev_L hlt_i
    have hbdd_unseen := bddBelow_visUpperBound_unseen C S_prev xi
    -- Subcase `i + 1 = m`: `xnext = C.xR`, so the second condition is vacuous!
    by_cases hlast : i + 1 = m
    · have hxnext_xR : xnext = C.xR := by
        dsimp only [xnext, xCoord]; simp only [show ¬ (i + 1 < m) by omega, ↓reduceDIte]
      obtain ⟨s0, hs0⟩ := hne_unseen
      rw [← hxi_eq, mem_unseenVisSet_iff] at hs0
      obtain ⟨o0, ho0O, ho0_sees⟩ := hO_cov s0 ⟨hxi1.trans hs0.1.le, hs0.2.1⟩
      exact ⟨o0, ho0O, ⟨s0, ⟨hs0.1, hs0.2.1⟩, hs0.2.2.1, ho0_sees⟩,
        fun s hs ↦ by rw [hxnext_xR] at hs; linarith [hs.1, hs.2]⟩
    · -- `i + 1 < m`: `xnext < C.xR`, so build `q_n → xnext⁺` unseen by `S_curr`!
      have hxnext_lt : xnext < C.xR := by
        have hlt_step := hx_lt_step (i + 1) (by omega)
        have hle_R := hx_mono (i + 2) m (by omega) le_rfl
        have hm_eq : xCoord m = C.xR := by
          dsimp only [xCoord]; simp only [lt_irrefl m, ↓reduceDIte]
        linarith
      obtain ⟨-, -, -, hgap_curr⟩ := rightmostContigSeen_spec C hcurr_reg hcurr_L
      obtain ⟨xg, hxg1, hxg2, hno_curr⟩ := hgap_curr (hxnext_eq ▸ hxnext_lt)
      rw [← hxnext_eq] at hxg1 hno_curr
      -- Shrink `xg` to `xg'` so NO `o ∈ O` lies in `(xnext, xg')`:
      let O_right := O.filter fun o ↦ xnext < o 0
      let xg' := if hne : O_right.Nonempty then min xg (O_right.image (fun o ↦ o 0) |>.min'
        (hne.image _)) else xg
      have hxg'_gt : xnext < xg' := by
        dsimp only [xg']
        split_ifs with hne
        · refine lt_min hxg1 ?_
          have hmem := Finset.min'_mem (O_right.image fun o ↦ o 0) (hne.image _)
          obtain ⟨o, ho, heq⟩ := Finset.mem_image.mp hmem
          rw [← heq]
          exact (Finset.mem_filter.mp ho).2
        · exact hxg1
      have hxg'_le : xg' ≤ xg := by
        dsimp only [xg']; split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      have hnoO_xg' : ∀ o ∈ O, ¬ (xi < o 0 ∧ o 0 < xg') := by
        intro o ho ⟨h1, h2⟩
        by_cases hle : o 0 ≤ xnext
        · exact hnoO o ho ⟨h1, hle⟩
        · have hgt : xnext < o 0 := lt_of_not_ge hle
          have hmem : o ∈ O_right := Finset.mem_filter.mpr ⟨ho, hgt⟩
          have hne : O_right.Nonempty := ⟨o, hmem⟩
          have hle_min : xg' ≤ o 0 := by
            dsimp only [xg']
            simp only [hne, ↓reduceDIte]
            exact (min_le_right _ _).trans
              (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨o, hmem, rfl⟩))
          linarith
      -- Sequence `qn n := xnext + (xg' - xnext) / (n + 2) → xnext⁺`:
      let qn : ℕ → ℝ := fun n ↦ xnext + (xg' - xnext) / ((n : ℝ) + 2)
      have hqn_in : ∀ n, qn n ∈ Ioo xnext xg' := fun n ↦ by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiff : 0 < xg' - xnext := sub_pos.mpr hxg'_gt
        refine ⟨by dsimp [qn]; linarith [div_pos hdiff hpos], ?_⟩
        have hdiv : (xg' - xnext) / ((n : ℝ) + 2) < xg' - xnext := div_lt_self hdiff hgt1
        dsimp [qn]; linarith
      have hqn_tend : Tendsto qn atTop (𝓝 xnext) := by
        have h0 : Tendsto (fun n : ℕ ↦ (xg' - xnext) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [qn] using tendsto_const_nhds.add h0
      have hprev_sub_curr : ∀ g ∈ S_prev, g ∈ S_curr := by
        intro g hg
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
        have hk1 : k < S_curr.length := by
          simp only [S_prev, S_curr, List.length_take] at hk ⊢; omega
        have heq : S_prev[k]'hk = S_curr[k]'hk1 := by simp [S_prev, S_curr]
        rw [heq]; exact List.getElem_mem hk1
      have hSi_mem_curr : (xi, yi) ∈ S_curr := by
        have hi_c : i < S_curr.length := by simp only [S_curr, List.length_take]; omega
        have heq : S_curr[i]'hi_c = (xi, yi) := by
          simp only [S_curr, List.getElem_take]; exact hSi_eq
        rw [← heq]; exact List.getElem_mem hi_c
      -- Key Lemma 1 bound for every `n`: `yi < visLowerBound C xi (qn n, C.ceilFun (qn n))` and
      -- every `r ∈ unseenVisSet` with `qn n < r` has `visLowerBound (qn n) ≤ visUpperBound r`!
      have hqn_key : ∀ n, yi < visLowerBound C xi (qn n, C.ceilFun (qn n)) ∧
          ∀ r ∈ unseenVisSet C S_prev xi, qn n < r →
            visLowerBound C xi (qn n, C.ceilFun (qn n)) ≤ visUpperBound C xi (r, C.ceilFun r) := by
        intro n
        have hqn1 : xnext < qn n := (hqn_in n).1
        have hqn2 : qn n < xg' := (hqn_in n).2
        have hxi_lt_xnext : xi < xnext := hx_lt_step i him
        have hxi_lt_qn : xi < qn n := hxi_lt_xnext.trans hqn1
        have hqn_le_xR : qn n ≤ C.xR := (hqn2.le.trans hxg'_le).trans hxg2
        have hqn_reg : mkPlane (qn n) (C.ceilFun (qn n)) ∈ C.region :=
          C.mem_region_iff.mpr ⟨hxi1.trans hxi_lt_qn.le, hqn_le_xR,
            C.floorFun_le_ceilFun (hxi1.trans hxi_lt_qn.le) hqn_le_xR, le_rfl⟩
        have hqn_unseen_curr : ∀ g ∈ S_curr,
            ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2)
              (mkPlane (qn n) (C.ceilFun (qn n))) :=
          hno_curr (qn n) ⟨hqn1, hqn2.trans_le hxg'_le⟩
        obtain ⟨o0, ho0O, ho0_sees⟩ := hO_cov (qn n) ⟨hxi1.trans hxi_lt_qn.le, hqn_le_xR⟩
        have ho0_le_qn : o0 0 ≤ qn n := by
          simpa [mkPlane_zero] using ((halfSees_iff _ _ _).mp ho0_sees).2.2.1
        have ho0_le_xi : o0 0 ≤ xi := by
          by_contra hgt
          exact hnoO_xg' o0 ho0O ⟨lt_of_not_ge hgt, ho0_le_qn.trans_lt hqn2⟩
        have hcross := halfSees_cross_vertical C hxi1 hxi2 (q := (qn n, C.ceilFun (qn n)))
          hqn_reg ho0_le_xi hxi_lt_qn ho0_sees
        have hqn_mem : qn n ∈ unseenVisSet C S_prev xi :=
          mem_unseenVisSet_iff.mpr ⟨hxi_lt_qn, hqn_le_xR,
            fun g hg ↦ hqn_unseen_curr g (hprev_sub_curr g hg), hcross.1.trans hcross.2⟩
        have hyi_le_up : yi ≤ visUpperBound C xi (qn n, C.ceilFun (qn n)) := by
          rw [hy_inf]; exact csInf_le hbdd_unseen ⟨qn n, hqn_mem, rfl⟩
        have hyi_lt_low : yi < visLowerBound C xi (qn n, C.ceilFun (qn n)) := by
          by_contra hle
          have hsees_yi : HalfSees C.toSimplePolygon (mkPlane xi yi)
              (mkPlane (qn n) (C.ceilFun (qn n))) :=
            (halfSees_vertical_interval_iff C hxi1 hxi2 hqn_reg hxi_lt_qn).mpr
              ⟨le_of_not_gt hle, hyi_le_up⟩
          exact hqn_unseen_curr (xi, yi) hSi_mem_curr hsees_yi
        refine ⟨hyi_lt_low, fun r hr hq_lt_r ↦ ?_⟩
        rw [mem_unseenVisSet_iff] at hr
        set yr := visUpperBound C xi (r, C.ceilFun r)
        have hr_reg : mkPlane r (C.ceilFun r) ∈ C.region :=
          C.mem_region_iff.mpr ⟨hxi1.trans hr.1.le, hr.2.1,
            C.floorFun_le_ceilFun (hxi1.trans hr.1.le) hr.2.1, le_rfl⟩
        have hgr_sees : HalfSees C.toSimplePolygon (mkPlane xi yr) (mkPlane r (C.ceilFun r)) :=
          (halfSees_vertical_interval_iff C hxi1 hxi2 hr_reg hr.1).mpr ⟨hr.2.2.2, le_rfl⟩
        have hqn_ceil :
            IsCeilingPoint C.toSimplePolygon hM (mkPlane (qn n) (C.ceilFun (qn n))) := by
          rw [isCeilingPoint_iff]
          refine ⟨by simp [← hch.1, hxi1.trans hxi_lt_qn.le], by simp [← hch.2.1, hqn_le_xR], ?_⟩
          simp only [mkPlane_zero, mkPlane_one]
          exact hch.2.2.2 (qn n) ⟨hxi1.trans hxi_lt_qn.le, hqn_le_xR⟩
        have hnb := floorBlocker_ceiling hM hgr_sees hqn_ceil (by simpa using hxi_lt_qn)
          (by simpa using hq_lt_r)
        rw [visLowerBound_le_iff]
        refine ⟨(((visLowerBound_le_iff C xi _ _).mp le_rfl).1).trans hr.2.2.2,
          fun v hvf hv1 hv2 ↦ ?_⟩
        rw [rayHeightAt_le_iff hv1 hv2]
        by_contra hlt_fl
        apply hnb
        rw [blockedByFloor_iff]
        refine ⟨by simpa using hxi_lt_qn, v.1, ⟨by simpa using hv1, by simpa using hv2⟩, ?_⟩
        have hv_xL : C.xL ≤ v.1 := hxi1.trans hv1.le
        have hv_xR : v.1 ≤ C.xR := hv2.le.trans hqn_le_xR
        rw [← hch.2.2.1 v.1 ⟨hv_xL, hv_xR⟩, C.floorFun_mem hvf]
        exact lt_of_not_ge hlt_fl
      -- Pick minimizing `xn n ∈ unseenVisSet C S_prev xi` with `xn n ≤ qn n` and `b(xn n) → yi`:
      have hex_xn : ∀ n : ℕ, ∃ x ∈ unseenVisSet C S_prev xi,
          x ≤ qn n ∧ visUpperBound C xi (x, C.ceilFun x) < yi + 1 / ((n : ℝ) + 1) := by
        intro n
        set eps := min (1 / ((n : ℝ) + 1)) (visLowerBound C xi (qn n, C.ceilFun (qn n)) - yi)
        have heps : 0 < eps := lt_min (by positivity) (sub_pos.mpr (hqn_key n).1)
        have hlt_eps : sInf ((fun x ↦ visUpperBound C xi (x, C.ceilFun x)) ''
            unseenVisSet C S_prev xi) < yi + eps := by rw [← hy_inf]; linarith
        obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ := exists_lt_of_csInf_lt
          ((hxi_eq ▸ hne_unseen).image _) hlt_eps
        have hx_le_qn : x ≤ qn n := by
          by_contra hgt
          have hge := (hqn_key n).2 x hx (lt_of_not_ge hgt)
          have hle_e : eps ≤ visLowerBound C xi (qn n, C.ceilFun (qn n)) - yi := min_le_right _ _
          dsimp only at hx_lt; linarith
        refine ⟨x, hx, hx_le_qn, lt_of_lt_of_le hx_lt ?_⟩
        linarith [min_le_left (1 / ((n : ℝ) + 1))
          (visLowerBound C xi (qn n, C.ceilFun (qn n)) - yi)]
      choose xn hxn_mem hxn_le hxn_lt using hex_xn
      -- Each `xn n` is seen by some `on n ∈ O` with `(on n) 0 ≤ xi`:
      have hex_on : ∀ n, ∃ o : {o // o ∈ O},
          HalfSees C.toSimplePolygon o.val (mkPlane (xn n) (C.ceilFun (xn n))) ∧
          o.val 0 ≤ xi := by
        intro n
        have hmem := mem_unseenVisSet_iff.mp (hxn_mem n)
        obtain ⟨o, hoO, hosees⟩ := hO_cov (xn n) ⟨hxi1.trans hmem.1.le, hmem.2.1⟩
        have ho_le : o 0 ≤ xn n := by
          simpa [mkPlane_zero] using ((halfSees_iff _ _ _).mp hosees).2.2.1
        have ho_le_xi : o 0 ≤ xi := by
          by_contra hgt
          exact hnoO_xg' o hoO ⟨lt_of_not_ge hgt, (ho_le.trans (hxn_le n)).trans_lt (hqn_in n).2⟩
        exact ⟨⟨o, hoO⟩, hosees, ho_le_xi⟩
      choose oseq hoseq_sees hoseq_le using hex_on
      -- Pigeonhole on finite `O`: one fixed `o' ∈ O` sees infinitely many `xn (ψ n)`!
      obtain ⟨oStar, hoStar_inf⟩ := Finite.exists_infinite_fiber oseq
      obtain ⟨ψ, hψ_mono, hψ_eq⟩ := Filter.extraction_of_frequently_atTop
        (Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hoStar_inf))
      have hoStar_le : oStar.val 0 ≤ xi := by
        have h0 := hoseq_le (ψ 0)
        have heq0 : oseq (ψ 0) = oStar := hψ_eq 0
        rwa [heq0] at h0
      have hoStar_sees_sub : ∀ k,
          HalfSees C.toSimplePolygon oStar.val (mkPlane (xn (ψ k)) (C.ceilFun (xn (ψ k)))) := by
        intro k
        have hk := hoseq_sees (ψ k)
        have heqk : oseq (ψ k) = oStar := hψ_eq k
        rwa [heqk] at hk
      -- Show `oStar` satisfies BOTH conditions!
      refine ⟨oStar.val, oStar.property, ?_, ?_⟩
      · -- Witness unseen by `S_prev` and seen by `oStar`: `xn (ψ 0)`!
        have h0 := mem_unseenVisSet_iff.mp (hxn_mem (ψ 0))
        exact ⟨xn (ψ 0), ⟨h0.1, h0.2.1⟩, h0.2.2.1, hoStar_sees_sub 0⟩
      · -- Every `s ∈ Ioc xnext C.xR` seen by `oStar` is ALREADY seen by `S_curr`!
        intro s ⟨hs1, hs2⟩ hs_sees
        by_contra hnot_curr
        push Not at hnot_curr
        have hxi_lt_s : xi < s := (hx_lt_step i him).trans hs1
        have hs_reg : mkPlane s (C.ceilFun s) ∈ C.region :=
          C.mem_region_iff.mpr ⟨hxi1.trans hxi_lt_s.le, hs2,
            C.floorFun_le_ceilFun (hxi1.trans hxi_lt_s.le) hs2, le_rfl⟩
        have hcross_s := halfSees_cross_vertical C hxi1 hxi2 (q := (s, C.ceilFun s))
          hs_reg hoStar_le hxi_lt_s hs_sees
        have hs_mem : s ∈ unseenVisSet C S_prev xi :=
          mem_unseenVisSet_iff.mpr ⟨hxi_lt_s, hs2,
            fun g hg ↦ hnot_curr g (hprev_sub_curr g hg), hcross_s.1.trans hcross_s.2⟩
        have hyi_le_bs : yi ≤ visUpperBound C xi (s, C.ceilFun s) := by
          rw [hy_inf]; exact csInf_le hbdd_unseen ⟨s, hs_mem, rfl⟩
        -- Show `yw_s ≤ yi` by taking `k → ∞`!
        set yw_s := if oStar.val 0 = xi then oStar.val 1
          else lineHeight oStar.val (mkPlane s (C.ceilFun s)) xi
        have hyw_le_yi : yw_s ≤ yi := by
          have htend_rhs : Tendsto (fun k : ℕ ↦ yi + 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 yi) := by
            have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add
                  tendsto_const_nhds)
            simpa using tendsto_const_nhds.add h0
          -- Eventually `qn (ψ k) < s`, hence `xn (ψ k) < s`!
          have hev_lt : ∀ᶠ k in atTop, qn (ψ k) < s :=
            (hqn_tend.comp hψ_mono.tendsto_atTop).eventually (Iio_mem_nhds hs1)
          refine ge_of_tendsto htend_rhs ?_
          filter_upwards [hev_lt] with k hqk
          have hxk_lt_s : xn (ψ k) < s := lt_of_le_of_lt (hxn_le (ψ k)) hqk
          have hxk_mem := mem_unseenVisSet_iff.mp (hxn_mem (ψ k))
          have hxk_reg : mkPlane (xn (ψ k)) (C.ceilFun (xn (ψ k))) ∈ C.region :=
            C.mem_region_iff.mpr ⟨hxi1.trans hxk_mem.1.le, hxk_mem.2.1,
              C.floorFun_le_ceilFun (hxi1.trans hxk_mem.1.le) hxk_mem.2.1, le_rfl⟩
          have hcross_k := halfSees_cross_vertical C hxi1 hxi2
            (q := (xn (ψ k), C.ceilFun (xn (ψ k)))) hxk_reg hoStar_le hxk_mem.1
            (hoStar_sees_sub k)
          have hle_k : yw_s ≤ visUpperBound C xi (xn (ψ k), C.ceilFun (xn (ψ k))) := by
            by_cases heq0 : oStar.val 0 = xi
            · dsimp only [yw_s]; simp only [heq0, ↓reduceIte]
              simpa [heq0] using hcross_k.2
            · have ho_lt : oStar.val 0 < xi := lt_of_le_of_ne hoStar_le heq0
              have hbnd_s := ((halfSees_iff_region_bounds hM
                (by rw [hreg]; exact hO_reg oStar.val oStar.property)
                (by rw [hreg]; exact hs_reg)).mp hs_sees).2
                (by simpa using ho_lt.trans hxi_lt_s)
              have hmid := (hbnd_s (xn (ψ k))
                ⟨ho_lt.trans hxk_mem.1, by simpa using hxk_lt_s⟩).2
              rw [← hch.2.2.2 (xn (ψ k)) ⟨hxi1.trans hxk_mem.1.le, hxk_mem.2.1⟩] at hmid
              have hslope := lineHeight_le_of_le_mid ho_lt hxk_mem.1 hxk_lt_s hmid
              dsimp only [yw_s]; simp only [heq0, ↓reduceIte]
              have hk2 : lineHeight oStar.val (mkPlane (xn (ψ k)) (C.ceilFun (xn (ψ k)))) xi ≤
                  visUpperBound C xi (xn (ψ k), C.ceilFun (xn (ψ k))) := by
                simpa [heq0] using hcross_k.2
              exact hslope.trans hk2
          exact hle_k.trans (hxn_lt (ψ k)).le
        have hsees_yi : HalfSees C.toSimplePolygon (mkPlane xi yi) (mkPlane s (C.ceilFun s)) :=
          (halfSees_vertical_interval_iff C hxi1 hxi2 hs_reg hxi_lt_s).mpr
            ⟨hcross_s.1.trans hyw_le_yi, hyi_le_bs⟩
        exact hnot_curr (xi, yi) hSi_mem_curr hsees_yi
  -- Assemble the injective charging map `Fin m → {o // o ∈ O} × Bool`!
  classical
  have hcharge_ex : ∀ i : Fin m, ∃ p : {o // o ∈ O} × Bool,
      (p.2 = false ∧
        (if i.val = 0 then p.1.val 0 = C.xL
         else xCoord i.val < p.1.val 0 ∧ p.1.val 0 ≤ xCoord (i.val + 1))) ∨
      (p.2 = true ∧ 1 ≤ i.val ∧
        (∃ s ∈ Ioc (xCoord i.val) C.xR,
          (∀ g ∈ S.take i.val, ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2)
            (mkPlane s (C.ceilFun s))) ∧
          HalfSees C.toSimplePolygon p.1.val (mkPlane s (C.ceilFun s))) ∧
        (∀ s ∈ Ioc (xCoord (i.val + 1)) C.xR,
          HalfSees C.toSimplePolygon p.1.val (mkPlane s (C.ceilFun s)) →
          ∃ g ∈ S.take (i.val + 1),
            HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane s (C.ceilFun s)))) := by
    intro i
    by_cases hi0 : i.val = 0
    · obtain ⟨o0, ho0O, ho0_sees⟩ := hO_cov C.xL ⟨le_rfl, C.xL_lt_xR.le⟩
      have ho0_x : o0 0 = C.xL := by
        have h1 : C.xL ≤ o0 0 := (C.mem_region_iff.mp (hO_reg o0 ho0O)).1
        have h2 : o0 0 ≤ C.xL := by
          simpa [mkPlane_zero] using ((halfSees_iff _ _ _).mp ho0_sees).2.2.1
        exact le_antisymm h2 h1
      exact ⟨(⟨o0, ho0O⟩, false), .inl ⟨rfl, by simp [hi0, ho0_x]⟩⟩
    · have hi1 : 1 ≤ i.val := by omega
      by_cases hcase1 : ∃ o ∈ O, xCoord i.val < o 0 ∧ o 0 ≤ xCoord (i.val + 1)
      · obtain ⟨o, hoO, h1, h2⟩ := hcase1
        exact ⟨(⟨o, hoO⟩, false), .inl ⟨rfl, by simp [hi0, h1, h2]⟩⟩
      · push Not at hcase1
        obtain ⟨o, hoO, hwit, hdead⟩ := hcase2 i.val hi1 i.isLt
          (fun o ho ⟨h1, h2⟩ ↦ (not_le.mpr (hcase1 o ho h1)) h2)
        exact ⟨(⟨o, hoO⟩, true), .inr ⟨rfl, hi1, hwit, hdead⟩⟩
  choose f hf using hcharge_ex
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    rcases hf i with ⟨hfi_b, hfi⟩ | ⟨hfi_b, _, _, hfi_dead⟩ <;>
    rcases hf j with ⟨hfj_b, hfj⟩ | ⟨hfj_b, _, ⟨s, hs_in, hs_unseen, hs_sees⟩, _⟩
    · -- Both Case 1 (`false`):
      have hj0 : j.val ≠ 0 := by omega
      simp only [hj0, ↓reduceIte] at hfj
      have hox : (f i).1.val 0 = (f j).1.val 0 := by rw [hij]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte] at hfi
        have hx0 : xCoord 0 = C.xL := by
          dsimp only [xCoord]; simp only [show 0 < m by omega, ↓reduceDIte]
          change S[0].1 = C.xL
          rw [ht.head_eq]
        have hle : C.xL ≤ xCoord j.val := hx0 ▸ hx_mono 0 j.val (Nat.zero_le _) j.isLt.le
        linarith
      · simp only [hi0, ↓reduceIte] at hfi
        have hle : xCoord (i.val + 1) ≤ xCoord j.val :=
          hx_mono (i.val + 1) j.val (by omega) j.isLt.le
        linarith
    · rw [hij] at hfi_b; simp [hfj_b] at hfi_b
    · rw [hij] at hfi_b; simp [hfj_b] at hfi_b
    · -- Both Case 2 (`true`):
      have hle : xCoord (i.val + 1) ≤ xCoord j.val := hx_mono (i.val + 1) j.val (by omega) j.isLt.le
      have hs_in' : s ∈ Ioc (xCoord (i.val + 1)) C.xR := ⟨lt_of_le_of_lt hle hs_in.1, hs_in.2⟩
      have hsees_i : HalfSees C.toSimplePolygon (f i).1.val (mkPlane s (C.ceilFun s)) := by
        rw [hij]; exact hs_sees
      obtain ⟨g, hg_i1, hg_sees⟩ := hfi_dead s hs_in' hsees_i
      have hg_j : g ∈ S.take j.val := by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg_i1
        have hk_lt : k < i.val + 1 := by simp only [List.length_take] at hk; omega
        have hk_j : k < (S.take j.val).length := by simp only [List.length_take]; omega
        have heq : (S.take (i.val + 1))[k]'hk = (S.take j.val)[k]'hk_j := by simp
        rw [heq]; exact List.getElem_mem hk_j
      exact hs_unseen g hg_j hg_sees
  have hcard : Fintype.card (Fin m) ≤ Fintype.card ({o // o ∈ O} × Bool) :=
    Fintype.card_le_of_injective f hfinj
  simpa [Fintype.card_prod, Fintype.card_coe, mul_comm] using hcard

/-- **2-Approximation for Ceiling Guarding** (`main.tex:241-263`): Algorithm 1 places at most
twice as many guards as any ceiling guard cover `O` of `P`. -/
theorem ceilingGuard_card_le_two_mul
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) (hM : IsXMonotone P)
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (hO : IsCeilingGuardCover P hM O) :
    (ceilingGuard P hM).card ≤ 2 * O.card := by
  set C := chainsOf P hM
  have hO_C : IsCeilingGuardCover C.toSimplePolygon C.toSimplePolygon_isXMonotone O := by
    have hch := chains_eq_functions_of_boundary_eq (chainsOf_boundary C.toSimplePolygon
      C.toSimplePolygon_isXMonotone)
    rw [isCeilingGuardCover_iff] at hO ⊢
    refine ⟨fun o ho ↦ ?_, fun q hq ↦ ?_⟩
    · rw [C.polygonRegion_toSimplePolygon, ← chainsOf_region P hM]; exact hO.1 o ho
    · have hqP : IsCeilingPoint P hM q := by
        rw [isCeilingPoint_iff] at hq ⊢
        refine ⟨by rw [hch.1]; exact hq.1, by rw [hch.2.1]; exact hq.2.1, ?_⟩
        rw [hch.2.2.2 (q 0) ⟨by rw [hch.1]; exact hq.1, by rw [hch.2.1]; exact hq.2.1⟩]
        exact hq.2.2
      obtain ⟨o, hoO, hsees⟩ := hO.2 q hqP
      exact ⟨o, hoO, (halfSees_iff_chainsOf hM).mp hsees⟩
  have hcard_le : (ceilingGuard P hM).card ≤ (ceilingGuardChains C).length := by
    unfold ceilingGuard
    exact (List.toFinset_card_le _).trans (by simp [C])
  exact hcard_le.trans (ceilingGuardChains_length_le_two_mul C hO_C)

end Papers.arxiv_2204_13143
