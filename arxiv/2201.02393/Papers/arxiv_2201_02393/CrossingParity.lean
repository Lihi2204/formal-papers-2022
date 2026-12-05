module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello, "InRS:
   implementing the indicator function of NURBS-shaped planar domains", arXiv:2201.02393,
   https://arxiv.org/abs/2201.02393. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PlanarCurve.RayCrossing
public import Papers.arxiv_2201_02393.Defs
public import Papers.arxiv_2201_02393.MonotoneBoxes

import Mathlib.Algebra.Polynomial.Roots

/-!
# Monotone-Box Ray Crossings, Critical Coordinates, and Crossing Parity

Formalizes monotone-box ray crossing counts, critical abscissa/ordinate exclusion, refinement
invariance, half-open box counting, and vertical/horizontal crossing-parity correctness from
Section 2 of Alvise Sommariva and Marco Vianello, *"inRS: implementing the indicator function of
NURBS-shaped planar domains"*, `arXiv:2201.02393v1` (`inrs0.tex`,
lines 382–435, 474–490, 524–549, Eq. (9)), under standard Lean axioms.

## Source correspondence
* Ray hits & over-box shortcut (`inrs0.tex:386-410, 534-546`): `MonotoneBox.downwardHitPoint?`,
  `MonotoneBox.leftwardHitPoint?`, `mem_downwardHitPoint?_iff`, `mem_leftwardHitPoint?_iff`.
* Critical abscissas/ordinates (`inrs0.tex:415-421, 524-527`): `vertCritAbscissas`,
  `vertSeamCritAbscissas`, `horizCritOrdinates`, `horizSeamCritOrdinates`,
  `a_lt_b_of_notMem_vertCritAbscissas`, `c_lt_d_of_notMem_horizCritOrdinates`.
* Refinement & half-open count (`inrs0.tex:411-430, 474-490`): `coe_vertCrossPoints`,
  `self_mem_vertCrossPoints_iff`, `vertCrossPointsOfBoxes_refinement`,
  `cross_eq_card_halfOpenBoxes`, and horizontal counterparts.
* Eq. (9) (`inrs0.tex:411-435, 545-549`): `odd_cross_iff_mem_domain`,
  `cross_mod_two_eq_one_iff_mem_domain`, `cross_mod_two_eq_zero_iff_notMem_domain`,
  `cross_mod_two_eq_ite`, and horizontal counterparts.
-/

public section
noncomputable section
namespace Papers.arxiv_2201_02393

/-! ### 1. Critical Abscissas and Ordinates -/

namespace RationalSplineSpan

/-- Critical abscissas of a span from Wronskian zeros on `[s.t0, s.t1]`, or `{s.alpha s.t0}`
when `s.wronskianX = 0`. -/
def vertCritAbscissas (s : RationalSplineSpan) : Finset ℝ :=
  if s.wronskianX = 0 then {s.alpha s.t0}
  else (s.wronskianX.roots.toFinset.filter (fun t ↦ s.t0 ≤ t ∧ t ≤ s.t1)).image s.alpha
/-- Definitional formula for `RationalSplineSpan.vertCritAbscissas`. -/
theorem vertCritAbscissas_def (s : RationalSplineSpan) : s.vertCritAbscissas =
    if s.wronskianX = 0 then {s.alpha s.t0}
    else (s.wronskianX.roots.toFinset.filter (fun t ↦ s.t0 ≤ t ∧ t ≤ s.t1)).image s.alpha := by
  rfl

/-- Critical ordinates of a span from Wronskian zeros on `[s.t0, s.t1]`, or `{s.beta s.t0}`
when `s.wronskianY = 0`. -/
def horizCritOrdinates (s : RationalSplineSpan) : Finset ℝ :=
  if s.wronskianY = 0 then {s.beta s.t0}
  else (s.wronskianY.roots.toFinset.filter (fun t ↦ s.t0 ≤ t ∧ t ≤ s.t1)).image s.beta
/-- Definitional formula for `RationalSplineSpan.horizCritOrdinates`. -/
theorem horizCritOrdinates_def (s : RationalSplineSpan) : s.horizCritOrdinates =
    if s.wronskianY = 0 then {s.beta s.t0}
    else (s.wronskianY.roots.toFinset.filter (fun t ↦ s.t0 ≤ t ∧ t ≤ s.t1)).image s.beta := by
  rfl

private lemma mem_span_crit_of_eval_aux {W : Polynomial ℝ} {f : ℝ → ℝ} {t0 t1 t : ℝ}
    (ht : t ∈ Set.Icc t0 t1) (heval : W.eval t = 0) (hc : W = 0 → f t = f t0) :
    f t ∈ (if W = 0 then ({f t0} : Finset ℝ)
      else (W.roots.toFinset.filter (fun x ↦ t0 ≤ x ∧ x ≤ t1)).image f) := by
  split_ifs with h0
  exacts [Finset.mem_singleton.mpr (hc h0), Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h0).mpr heval), ht.1, ht.2⟩, rfl⟩]

/-- Membership in `s.vertCritAbscissas` at any zero of `s.wronskianX` on `[s.t0, s.t1]`. -/
theorem alpha_mem_vertCritAbscissas_of_eval_eq_zero {s : RationalSplineSpan} {t : ℝ}
    (ht : t ∈ Set.Icc s.t0 s.t1) (heval : s.wronskianX.eval t = 0) :
    s.alpha t ∈ s.vertCritAbscissas :=
  s.vertCritAbscissas_def ▸ mem_span_crit_of_eval_aux ht heval
    (fun h0 ↦ s.alpha_const_of_wronskianX_eq_zero h0 ht ⟨le_rfl, s.ht.le⟩)

/-- Membership in `s.vertCritAbscissas` when `s.wronskianX = 0`. -/
theorem alpha_mem_vertCritAbscissas_of_wronskianX_eq_zero {s : RationalSplineSpan}
    (h0 : s.wronskianX = 0) {t : ℝ} (ht : t ∈ Set.Icc s.t0 s.t1) :
    s.alpha t ∈ s.vertCritAbscissas :=
  s.alpha_mem_vertCritAbscissas_of_eval_eq_zero ht (by simp [h0])

/-- Membership in `s.horizCritOrdinates` at any zero of `s.wronskianY` on `[s.t0, s.t1]`. -/
theorem beta_mem_horizCritOrdinates_of_eval_eq_zero {s : RationalSplineSpan} {t : ℝ}
    (ht : t ∈ Set.Icc s.t0 s.t1) (heval : s.wronskianY.eval t = 0) :
    s.beta t ∈ s.horizCritOrdinates :=
  s.horizCritOrdinates_def ▸ mem_span_crit_of_eval_aux ht heval
    (fun h0 ↦ s.beta_const_of_wronskianY_eq_zero h0 ht ⟨le_rfl, s.ht.le⟩)

/-- Membership in `s.horizCritOrdinates` when `s.wronskianY = 0`. -/
theorem beta_mem_horizCritOrdinates_of_wronskianY_eq_zero {s : RationalSplineSpan}
    (h0 : s.wronskianY = 0) {t : ℝ} (ht : t ∈ Set.Icc s.t0 s.t1) :
    s.beta t ∈ s.horizCritOrdinates :=
  s.beta_mem_horizCritOrdinates_of_eval_eq_zero ht (by simp [h0])

end RationalSplineSpan

namespace RationalSplineCurve

private def seamCritFinset (c : RationalSplineCurve) (W : RationalSplineSpan → Polynomial ℝ)
    (coord : ℂ → ℝ) : Finset ℝ :=
  (((Finset.univ : Finset (Fin (c.allSpans.length - 1))).filter (fun j ↦
      (W c.allSpans[j.val]).eval c.allSpans[j.val].t1 *
        (W c.allSpans[j.val + 1]).eval c.allSpans[j.val + 1].t0 ≤ 0)).image
    (fun j ↦ coord (c.eval c.allSpans[j.val + 1].t0))) ∪
  if (W (c.allSpans.getLast c.allSpans_nonempty)).eval c.tMax *
      (W (c.allSpans.head c.allSpans_nonempty)).eval c.tMin ≤ 0
  then {coord (c.eval c.tMin)} else ∅

/-- Abscissas of span seams (including the periodic wrap seam) where the left and right horizontal
Wronskians have nonpositive product. -/
def vertSeamCritAbscissas (c : RationalSplineCurve) : Finset ℝ :=
  seamCritFinset c RationalSplineSpan.wronskianX Complex.re
/-- Definitional formula for `RationalSplineCurve.vertSeamCritAbscissas`. -/
theorem vertSeamCritAbscissas_def (c : RationalSplineCurve) : c.vertSeamCritAbscissas =
    (((Finset.univ : Finset (Fin (c.allSpans.length - 1))).filter (fun j ↦
        (c.allSpans[j.val].wronskianX.eval c.allSpans[j.val].t1) *
          (c.allSpans[j.val + 1].wronskianX.eval c.allSpans[j.val + 1].t0) ≤ 0)).image
      (fun j ↦ (c.eval c.allSpans[j.val + 1].t0).re)) ∪
    if ((c.allSpans.getLast c.allSpans_nonempty).wronskianX.eval c.tMax) *
        ((c.allSpans.head c.allSpans_nonempty).wronskianX.eval c.tMin) ≤ 0
    then {(c.eval c.tMin).re} else ∅ := by rfl

/-- All critical abscissas of a closed rational spline curve. -/
def vertCritAbscissas (c : RationalSplineCurve) : Finset ℝ :=
  (Finset.univ : Finset (Fin c.allSpans.length)).biUnion
    (fun j ↦ c.allSpans[j].vertCritAbscissas) ∪ c.vertSeamCritAbscissas
/-- Definitional formula for `RationalSplineCurve.vertCritAbscissas`. -/
theorem vertCritAbscissas_def (c : RationalSplineCurve) : c.vertCritAbscissas =
    (Finset.univ : Finset (Fin c.allSpans.length)).biUnion
      (fun j ↦ c.allSpans[j].vertCritAbscissas) ∪ c.vertSeamCritAbscissas := by rfl

/-- Ordinates of span seams (including the periodic wrap seam) where the left and right vertical
Wronskians have nonpositive product. -/
def horizSeamCritOrdinates (c : RationalSplineCurve) : Finset ℝ :=
  seamCritFinset c RationalSplineSpan.wronskianY Complex.im
/-- Definitional formula for `RationalSplineCurve.horizSeamCritOrdinates`. -/
theorem horizSeamCritOrdinates_def (c : RationalSplineCurve) : c.horizSeamCritOrdinates =
    (((Finset.univ : Finset (Fin (c.allSpans.length - 1))).filter (fun j ↦
        (c.allSpans[j.val].wronskianY.eval c.allSpans[j.val].t1) *
          (c.allSpans[j.val + 1].wronskianY.eval c.allSpans[j.val + 1].t0) ≤ 0)).image
      (fun j ↦ (c.eval c.allSpans[j.val + 1].t0).im)) ∪
    if ((c.allSpans.getLast c.allSpans_nonempty).wronskianY.eval c.tMax) *
        ((c.allSpans.head c.allSpans_nonempty).wronskianY.eval c.tMin) ≤ 0
    then {(c.eval c.tMin).im} else ∅ := by rfl

/-- All critical ordinates of a closed rational spline curve. -/
def horizCritOrdinates (c : RationalSplineCurve) : Finset ℝ :=
  (Finset.univ : Finset (Fin c.allSpans.length)).biUnion
    (fun j ↦ c.allSpans[j].horizCritOrdinates) ∪ c.horizSeamCritOrdinates
/-- Definitional formula for `RationalSplineCurve.horizCritOrdinates`. -/
theorem horizCritOrdinates_def (c : RationalSplineCurve) : c.horizCritOrdinates =
    (Finset.univ : Finset (Fin c.allSpans.length)).biUnion
      (fun j ↦ c.allSpans[j].horizCritOrdinates) ∪ c.horizSeamCritOrdinates := by rfl

/-- Every box `B ∈ c.monotoneBoxes` has underlying span equal to `c.allSpans[j]` for some `j`. -/
theorem span_eq_allSpans_of_mem_monotoneBoxes (c : RationalSplineCurve) {B : MonotoneBox}
    (hB : B ∈ c.monotoneBoxes) : ∃ j : Fin c.allSpans.length, B.span = c.allSpans[j] := by
  rw [c.monotoneBoxes_def] at hB
  obtain ⟨s, hs_mem, hB_mem⟩ := List.mem_flatMap.mp hB
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs_mem
  exact ⟨⟨j, hj⟩, RationalSplineSpan.span_eq_of_mem_monotoneBoxes hB_mem⟩

private lemma nondeg_of_notMem_crit_aux {t0 t1 lo hi x : ℝ} (ht : t0 < t1) (f : ℝ → ℝ)
    (W : Polynomial ℝ) (hx : x ∈ Set.Icc lo hi)
    (hc : lo = hi → ∀ t ∈ Set.Icc t0 t1, f t = lo)
    (hm : (∀ t ∈ Set.Ioo t0 t1, W.eval t ≠ 0) ∨ W = 0)
    (hs : (∀ t ∈ Set.Ioo t0 t1, W.eval t ≠ 0) →
      StrictMonoOn f (Set.Icc t0 t1) ∨ StrictAntiOn f (Set.Icc t0 t1))
    (hnot : W = 0 → x = f t0 → False) : lo < hi := by
  refine (lt_or_eq_of_le (hx.1.trans hx.2)).elim id fun heq ↦ False.elim ?_
  have h0 := hc heq t0 ⟨le_rfl, ht.le⟩; have h1 := hc heq t1 ⟨ht.le, le_rfl⟩
  rcases hm with hno | hw0
  · rcases hs hno with hm' | ha
    exacts [(hm' ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht).ne (h0.trans h1.symm),
      (ha ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht).ne (h1.trans h0.symm)]
  · exact hnot hw0 ((le_antisymm (heq ▸ hx.2) hx.1).trans h0.symm)

/-- Active-box vertical nondegeneracy: if `x ∉ c.vertCritAbscissas`, `B.span = c.allSpans[j]`,
and `x ∈ [B.a, B.b]`, then `B.a < B.b`. -/
theorem a_lt_b_of_notMem_vertCritAbscissas (c : RationalSplineCurve) {B : MonotoneBox}
    {j : Fin c.allSpans.length} {x : ℝ} (hx_not : x ∉ c.vertCritAbscissas)
    (hspan : B.span = c.allSpans[j]) (hx : x ∈ Set.Icc B.a B.b) : B.a < B.b :=
  nondeg_of_notMem_crit_aux B.ht B.span.alpha B.span.wronskianX hx B.a_eq_b_iff_alpha_const.mp
    B.hx_mono (B.span.strictMonoOn_or_strictAntiOn_alpha_of_no_roots B.ht B.hsub) fun hw0 hxf ↦
      hx_not (c.vertCritAbscissas_def ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, hspan ▸ hxf ▸
          RationalSplineSpan.alpha_mem_vertCritAbscissas_of_wronskianX_eq_zero
            hw0 (B.hsub ⟨le_rfl, B.ht.le⟩)⟩))

/-- Active-box horizontal nondegeneracy: if `y ∉ c.horizCritOrdinates`, `B.span = c.allSpans[j]`,
and `y ∈ [B.c, B.d]`, then `B.c < B.d`. -/
theorem c_lt_d_of_notMem_horizCritOrdinates (c : RationalSplineCurve) {B : MonotoneBox}
    {j : Fin c.allSpans.length} {y : ℝ} (hy_not : y ∉ c.horizCritOrdinates)
    (hspan : B.span = c.allSpans[j]) (hy : y ∈ Set.Icc B.c B.d) : B.c < B.d :=
  nondeg_of_notMem_crit_aux B.ht B.span.beta B.span.wronskianY hy B.c_eq_d_iff_beta_const.mp
    B.hy_mono (B.span.strictMonoOn_or_strictAntiOn_beta_of_no_roots B.ht B.hsub) fun hw0 hyf ↦
      hy_not (c.horizCritOrdinates_def ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, hspan ▸ hyf ▸
          RationalSplineSpan.beta_mem_horizCritOrdinates_of_wronskianY_eq_zero
            hw0 (B.hsub ⟨le_rfl, B.ht.le⟩)⟩))

end RationalSplineCurve

/-! ### 2. Local Monotone-Box Ray Hit Points & Over-Box Shortcut -/

namespace MonotoneBox

/-- Downward vertical ray intersection point on `B`, using the over-box shortcut when
`B.d < P.im` and checking `B.span.beta t ≤ P.im` otherwise. -/
def downwardHitPoint? (B : MonotoneBox) (P : ℂ) : Option ℂ :=
  if hmeet : B.meetsDownwardRayBox P then
    if hab : B.a < B.b then
      let hre := (B.meetsDownwardRayBox_iff P).mp hmeet
      let t := B.vertRoot hab ⟨hre.1, hre.2.1⟩
      if B.d < P.im then some (B.span.eval t)
      else if B.span.beta t ≤ P.im then some (B.span.eval t) else none
    else none
  else none
/-- Definitional formula for `MonotoneBox.downwardHitPoint?`. -/
theorem downwardHitPoint?_def (B : MonotoneBox) (P : ℂ) :
    B.downwardHitPoint? P =
      if hmeet : B.meetsDownwardRayBox P then
        if hab : B.a < B.b then
          let hre := (B.meetsDownwardRayBox_iff P).mp hmeet
          let t := B.vertRoot hab ⟨hre.1, hre.2.1⟩
          if B.d < P.im then some (B.span.eval t)
          else if B.span.beta t ≤ P.im then some (B.span.eval t) else none
        else none
      else none := by rfl

private lemma mem_overBox_ite_iff {hi cmp : Prop} [Decidable hi] [Decidable cmp] {pt q : ℂ}
    {S : Set ℂ} {target : Prop} (ht : target ↔ q ∈ S)
    (hhi : hi → S = {pt}) (heq : S = if cmp then {pt} else ∅) :
    q ∈ (if hi then some pt else if cmp then some pt else none) ↔ target := by
  rw [ht]; by_cases h1 : hi
  · simp [h1, hhi h1, eq_comm]
  · by_cases hc : cmp <;> simp [h1, hc, heq, eq_comm]

/-- Characterization of membership in `B.downwardHitPoint? P` when `P.re ∈ [B.a, B.b]` implies
`B.a < B.b`. -/
theorem mem_downwardHitPoint?_iff {B : MonotoneBox} {P q : ℂ}
    (hnd : P.re ∈ Set.Icc B.a B.b → B.a < B.b) :
    q ∈ B.downwardHitPoint? P ↔ q ∈ B.trace ∧ q.re = P.re ∧ q.im ≤ P.im := by
  by_cases hmeet : B.meetsDownwardRayBox P
  · have hre := (B.meetsDownwardRayBox_iff P).mp hmeet
    rw [downwardHitPoint?_def, dite_eq_left hmeet, dite_eq_left (hnd ⟨hre.1, hre.2.1⟩)]
    exact mem_overBox_ite_iff (by simp; tauto)
      (B.downwardRay_inter_trace_of_d_lt _ ⟨hre.1, hre.2.1⟩)
      (B.downwardRay_inter_trace_eq _ ⟨hre.1, hre.2.1⟩)
  · rw [downwardHitPoint?_def, dite_eq_right hmeet]
    exact ⟨fun h ↦ by simp at h,
      fun h ↦ absurd h.2 (B.not_downwardRay_of_not_meetsDownwardRayBox hmeet q h.1)⟩

/-- Characterization of membership in `B.downwardHitPoint? P` under `B.a < B.b`. -/
theorem mem_downwardHitPoint?_iff_of_a_lt_b {B : MonotoneBox} {P q : ℂ} (hab : B.a < B.b) :
    q ∈ B.downwardHitPoint? P ↔ q ∈ B.trace ∧ q.re = P.re ∧ q.im ≤ P.im :=
  B.mem_downwardHitPoint?_iff fun _ ↦ hab

/-- Leftward horizontal ray intersection point on `B`, using the right-of-box shortcut when
`B.b < P.re` and checking `B.span.alpha t ≤ P.re` otherwise. -/
def leftwardHitPoint? (B : MonotoneBox) (P : ℂ) : Option ℂ :=
  if hmeet : B.meetsLeftwardRayBox P then
    if hcd : B.c < B.d then
      let him := (B.meetsLeftwardRayBox_iff P).mp hmeet
      let t := B.horizRoot hcd ⟨him.1, him.2.1⟩
      if B.b < P.re then some (B.span.eval t)
      else if B.span.alpha t ≤ P.re then some (B.span.eval t) else none
    else none
  else none
/-- Definitional formula for `MonotoneBox.leftwardHitPoint?`. -/
theorem leftwardHitPoint?_def (B : MonotoneBox) (P : ℂ) :
    B.leftwardHitPoint? P =
      if hmeet : B.meetsLeftwardRayBox P then
        if hcd : B.c < B.d then
          let him := (B.meetsLeftwardRayBox_iff P).mp hmeet
          let t := B.horizRoot hcd ⟨him.1, him.2.1⟩
          if B.b < P.re then some (B.span.eval t)
          else if B.span.alpha t ≤ P.re then some (B.span.eval t) else none
        else none
      else none := by rfl

/-- Characterization of membership in `B.leftwardHitPoint? P` when `P.im ∈ [B.c, B.d]` implies
`B.c < B.d`. -/
theorem mem_leftwardHitPoint?_iff {B : MonotoneBox} {P q : ℂ}
    (hnd : P.im ∈ Set.Icc B.c B.d → B.c < B.d) :
    q ∈ B.leftwardHitPoint? P ↔ q ∈ B.trace ∧ q.im = P.im ∧ q.re ≤ P.re := by
  by_cases hmeet : B.meetsLeftwardRayBox P
  · have him := (B.meetsLeftwardRayBox_iff P).mp hmeet
    rw [leftwardHitPoint?_def, dite_eq_left hmeet, dite_eq_left (hnd ⟨him.1, him.2.1⟩)]
    exact mem_overBox_ite_iff (by simp; tauto)
      (B.leftwardRay_inter_trace_of_b_lt _ ⟨him.1, him.2.1⟩)
      (B.leftwardRay_inter_trace_eq _ ⟨him.1, him.2.1⟩)
  · rw [leftwardHitPoint?_def, dite_eq_right hmeet]
    exact ⟨fun h ↦ by simp at h,
      fun h ↦ absurd h.2 (B.not_leftwardRay_of_not_meetsLeftwardRayBox hmeet q h.1)⟩

/-- Characterization of membership in `B.leftwardHitPoint? P` under `B.c < B.d`. -/
theorem mem_leftwardHitPoint?_iff_of_c_lt_d {B : MonotoneBox} {P q : ℂ} (hcd : B.c < B.d) :
    q ∈ B.leftwardHitPoint? P ↔ q ∈ B.trace ∧ q.im = P.im ∧ q.re ≤ P.re :=
  B.mem_leftwardHitPoint?_iff fun _ ↦ hcd

end MonotoneBox

/-! ### 3. Global Crossing Points, `cross`, Refinement Invariance, and Half-Open Box Count -/

/-- Downward vertical ray crossing points collected over a list of monotone boxes. -/
def vertCrossPointsOfBoxes (boxes : List MonotoneBox) (P : ℂ) : Finset ℂ :=
  (boxes.filterMap (fun B ↦ B.downwardHitPoint? P)).toFinset
/-- Definitional formula for `vertCrossPointsOfBoxes`. -/ theorem vertCrossPointsOfBoxes_def
    (boxes : List MonotoneBox) (P : ℂ) : vertCrossPointsOfBoxes boxes P =
    (boxes.filterMap (fun B ↦ B.downwardHitPoint? P)).toFinset := by rfl
/-- Membership characterization for `vertCrossPointsOfBoxes`. -/
theorem mem_vertCrossPointsOfBoxes_iff (boxes : List MonotoneBox) (P q : ℂ) :
    q ∈ vertCrossPointsOfBoxes boxes P ↔ ∃ B ∈ boxes, q ∈ B.downwardHitPoint? P := by
  rw [vertCrossPointsOfBoxes_def, List.mem_toFinset, List.mem_filterMap]; simp

/-- Leftward horizontal ray crossing points collected over a list of monotone boxes. -/
def horizCrossPointsOfBoxes (boxes : List MonotoneBox) (P : ℂ) : Finset ℂ :=
  (boxes.filterMap (fun B ↦ B.leftwardHitPoint? P)).toFinset
/-- Definitional formula for `horizCrossPointsOfBoxes`. -/ theorem horizCrossPointsOfBoxes_def
    (boxes : List MonotoneBox) (P : ℂ) : horizCrossPointsOfBoxes boxes P =
    (boxes.filterMap (fun B ↦ B.leftwardHitPoint? P)).toFinset := by rfl
/-- Membership characterization for `horizCrossPointsOfBoxes`. -/
theorem mem_horizCrossPointsOfBoxes_iff (boxes : List MonotoneBox) (P q : ℂ) :
    q ∈ horizCrossPointsOfBoxes boxes P ↔ ∃ B ∈ boxes, q ∈ B.leftwardHitPoint? P := by
  rw [horizCrossPointsOfBoxes_def, List.mem_toFinset, List.mem_filterMap]; simp

namespace RationalSplineCurve

/-- Downward vertical ray crossing points of `c` from `P`. -/ def vertCrossPoints
    (c : RationalSplineCurve) (P : ℂ) : Finset ℂ := vertCrossPointsOfBoxes c.monotoneBoxes P
/-- Definitional formula for `RationalSplineCurve.vertCrossPoints`. -/ theorem vertCrossPoints_def
    (c : RationalSplineCurve) (P : ℂ) :
    c.vertCrossPoints P = vertCrossPointsOfBoxes c.monotoneBoxes P := by rfl
/-- Downward vertical ray crossing count of `c` from `P`. -/ def cross (c : RationalSplineCurve)
    (P : ℂ) : ℕ := (c.vertCrossPoints P).card
/-- Definitional formula for `RationalSplineCurve.cross`. -/ theorem cross_def
    (c : RationalSplineCurve) (P : ℂ) : c.cross P = (c.vertCrossPoints P).card := by rfl
/-- Leftward horizontal ray crossing points of `c` from `P`. -/ def horizCrossPoints
    (c : RationalSplineCurve) (P : ℂ) : Finset ℂ := horizCrossPointsOfBoxes c.monotoneBoxes P
/-- Definitional formula for `RationalSplineCurve.horizCrossPoints`. -/
theorem horizCrossPoints_def (c : RationalSplineCurve) (P : ℂ) :
    c.horizCrossPoints P = horizCrossPointsOfBoxes c.monotoneBoxes P := by rfl
/-- Leftward horizontal ray crossing count of `c` from `P`. -/ def horizCross
    (c : RationalSplineCurve) (P : ℂ) : ℕ := (c.horizCrossPoints P).card
/-- Definitional formula for `RationalSplineCurve.horizCross`. -/ theorem horizCross_def
    (c : RationalSplineCurve) (P : ℂ) : c.horizCross P = (c.horizCrossPoints P).card := by rfl

private lemma mem_crossPointsOfBoxes_refinement_aux (c : RationalSplineCurve)
    (hit : MonotoneBox → ℂ → Option ℂ) (pred : ℂ → Prop) {q P : ℂ}
    (ref : MonotoneBox → List MonotoneBox)
    (href : ∀ B ∈ c.monotoneBoxes, B.IsRefinement (ref B))
    (hhit : ∀ (S : MonotoneBox) (j : Fin c.allSpans.length), S.span = c.allSpans[j] →
      (q ∈ hit S P ↔ q ∈ S.trace ∧ pred q)) :
    (∃ S ∈ c.monotoneBoxes.flatMap ref, q ∈ hit S P) ↔ q ∈ c.trace ∧ pred q := by
  have hS_iff : ∀ B ∈ c.monotoneBoxes, ∀ S ∈ ref B, q ∈ hit S P ↔ q ∈ S.trace ∧ pred q :=
    fun B hB S hS ↦ let ⟨j, hj⟩ := c.span_eq_allSpans_of_mem_monotoneBoxes hB
      hhit S j ((((B.isRefinement_iff _).mp (href B hB)).2.1 S hS).1.trans hj)
  refine ⟨fun ⟨S, hS_flat, hq⟩ ↦ ?_, fun ⟨hq, hpred⟩ ↦ ?_⟩
  · obtain ⟨B, hB, hS⟩ := List.mem_flatMap.mp hS_flat
    obtain ⟨hqS, hpred⟩ := (hS_iff B hB S hS).mp hq
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hB
    exact ⟨c.iUnion_monotoneBoxes_trace ▸ Set.mem_iUnion.mpr ⟨⟨m, hm⟩,
      (href _ hB).biUnion_trace_eq ▸ Set.mem_iUnion₂.mpr ⟨S, hS, hqS⟩⟩, hpred⟩
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (c.iUnion_monotoneBoxes_trace ▸ hq)
    have hB := List.getElem_mem m.isLt
    obtain ⟨S, hS, hqS⟩ := Set.mem_iUnion₂.mp ((href _ hB).biUnion_trace_eq ▸ hm)
    exact ⟨S, List.mem_flatMap.mpr ⟨_, hB, hS⟩, (hS_iff _ hB S hS).mpr ⟨hqS, hpred⟩⟩

private lemma isRefinement_singleton (B : MonotoneBox) : B.IsRefinement [B] :=
  (B.isRefinement_iff [B]).mpr ⟨List.cons_ne_nil B [],
    fun _ hS ↦ by rw [List.mem_singleton.mp hS]; exact ⟨rfl, Set.Subset.rfl⟩,
    fun _ hi ↦ by simp only [List.length_singleton] at hi; omega, rfl, rfl⟩

/-- When `P.re ∉ c.vertCritAbscissas`, `c.vertCrossPoints P` equals the set of curve trace points
on the downward vertical ray `{q | q.re = P.re ∧ q.im ≤ P.im}`. -/
theorem mem_vertCrossPoints_iff (c : RationalSplineCurve) {P q : ℂ}
    (hcrit : P.re ∉ c.vertCritAbscissas) :
    q ∈ c.vertCrossPoints P ↔ q ∈ c.trace ∧ q.re = P.re ∧ q.im ≤ P.im := by
  rw [c.vertCrossPoints_def, mem_vertCrossPointsOfBoxes_iff,
    show c.monotoneBoxes = c.monotoneBoxes.flatMap (fun B ↦ [B]) from by simp]
  exact c.mem_crossPointsOfBoxes_refinement_aux MonotoneBox.downwardHitPoint?
    (fun r ↦ r.re = P.re ∧ r.im ≤ P.im) (fun B ↦ [B]) (fun B _ ↦ isRefinement_singleton B)
    fun S _ hj ↦ S.mem_downwardHitPoint?_iff fun hx ↦
      c.a_lt_b_of_notMem_vertCritAbscissas hcrit hj hx

/-- Set coercion of `c.vertCrossPoints P` when `P.re ∉ c.vertCritAbscissas`. -/
theorem coe_vertCrossPoints (c : RationalSplineCurve) {P : ℂ}
    (hcrit : P.re ∉ c.vertCritAbscissas) :
    ((c.vertCrossPoints P : Finset ℂ) : Set ℂ) = {q ∈ c.trace | q.re = P.re ∧ q.im ≤ P.im} := by
  ext q; exact c.mem_vertCrossPoints_iff hcrit

/-- Boundary coincidence check via `c.vertCrossPoints P` when `P.re ∉ c.vertCritAbscissas`. -/
theorem self_mem_vertCrossPoints_iff (c : RationalSplineCurve) {P : ℂ}
    (hcrit : P.re ∉ c.vertCritAbscissas) : P ∈ c.vertCrossPoints P ↔ P ∈ c.trace := by
  rw [c.mem_vertCrossPoints_iff hcrit]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl, le_rfl⟩⟩

/-- Refinement invariance of downward vertical crossing points over any monotone-box
refinement. -/
theorem vertCrossPointsOfBoxes_refinement (c : RationalSplineCurve) {P : ℂ}
    (ref : MonotoneBox → List MonotoneBox) (href : ∀ B ∈ c.monotoneBoxes, B.IsRefinement (ref B))
    (hcrit : P.re ∉ c.vertCritAbscissas) :
    vertCrossPointsOfBoxes (c.monotoneBoxes.flatMap ref) P = c.vertCrossPoints P := by
  ext q; rw [mem_vertCrossPointsOfBoxes_iff, c.mem_vertCrossPoints_iff hcrit]
  exact c.mem_crossPointsOfBoxes_refinement_aux MonotoneBox.downwardHitPoint?
    (fun r ↦ r.re = P.re ∧ r.im ≤ P.im) ref href fun S _ hj ↦
      S.mem_downwardHitPoint?_iff fun hx ↦ c.a_lt_b_of_notMem_vertCritAbscissas hcrit hj hx

/-- Refinement invariance of the downward vertical crossing count. -/
theorem card_vertCrossPointsOfBoxes_refinement (c : RationalSplineCurve) {P : ℂ}
    (ref : MonotoneBox → List MonotoneBox) (href : ∀ B ∈ c.monotoneBoxes, B.IsRefinement (ref B))
    (hcrit : P.re ∉ c.vertCritAbscissas) :
    (vertCrossPointsOfBoxes (c.monotoneBoxes.flatMap ref) P).card = c.cross P := by
  rw [c.vertCrossPointsOfBoxes_refinement ref href hcrit, c.cross_def]

private lemma exists_Ico_eval_eq (c : RationalSplineCurve) {q : ℂ} (hq : q ∈ c.trace) :
    ∃ t ∈ Set.Ico c.tMin c.tMax, c.eval t = q := by
  obtain ⟨t₀, ht₀, hev⟩ := c.trace_def ▸ hq
  exact (lt_or_eq_of_le ht₀.2).elim (fun hlt ↦ ⟨t₀, ⟨ht₀.1, hlt⟩, hev⟩)
    (fun heq ↦ ⟨c.tMin, ⟨le_rfl, c.tMin_lt_tMax⟩, c.eval_closed.trans (heq ▸ hev)⟩)

/-- Half-open monotone-box root characterization of `c.cross P` when `P.re ∉ c.vertCritAbscissas`:
each crossing point corresponds bijectively to a box index `m` whose unique vertical root `t` lies
in `[B.t0, B.t1)` and satisfies `B.span.beta t ≤ P.im`. -/
theorem cross_eq_card_halfOpenBoxes (c : RationalSplineCurve) {P : ℂ}
    (hcrit : P.re ∉ c.vertCritAbscissas) :
    c.cross P = (Finset.univ.filter fun m : Fin c.monotoneBoxes.length ↦
      ∃ (hm : c.monotoneBoxes[m].meetsDownwardRayBox P)
        (hab : c.monotoneBoxes[m].a < c.monotoneBoxes[m].b),
        let hre := (c.monotoneBoxes[m].meetsDownwardRayBox_iff P).mp hm
        let t := c.monotoneBoxes[m].vertRoot hab ⟨hre.1, hre.2.1⟩
        t < c.monotoneBoxes[m].t1 ∧ c.monotoneBoxes[m].span.beta t ≤ P.im).card := by
  rw [c.cross_def]; symm
  refine Finset.card_bij (fun m hmS ↦
    let h := (Finset.mem_filter.mp hmS).2
    let hre := (c.monotoneBoxes[m].meetsDownwardRayBox_iff P).mp h.choose
    c.eval (c.monotoneBoxes[m].vertRoot h.choose_spec.choose ⟨hre.1, hre.2.1⟩)) ?_ ?_ ?_
  · intro m hmS; have h := (Finset.mem_filter.mp hmS).2
    let hre := (c.monotoneBoxes[m].meetsDownwardRayBox_iff P).mp h.choose
    let t := c.monotoneBoxes[m].vertRoot h.choose_spec.choose ⟨hre.1, hre.2.1⟩
    have ht_m := c.monotoneBoxes[m].vertRoot_mem h.choose_spec.choose ⟨hre.1, hre.2.1⟩
    have hev : c.eval t = c.monotoneBoxes[m].span.eval t := c.eval_eq_monotoneBox_eval m.isLt ht_m
    refine (c.mem_vertCrossPoints_iff hcrit).mpr ⟨c.iUnion_monotoneBoxes_trace ▸
      Set.mem_iUnion.mpr ⟨m, by rw [hev, MonotoneBox.trace_def]; exact ⟨t, ht_m, rfl⟩⟩,
      by rw [hev, c.monotoneBoxes[m].span.eval_re]; exact c.monotoneBoxes[m].vertRoot_alpha _ _,
      by rw [hev, c.monotoneBoxes[m].span.eval_im]; exact h.choose_spec.choose_spec.2⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    have h₁ := (Finset.mem_filter.mp hm₁).2; have h₂ := (Finset.mem_filter.mp hm₂).2
    have ht₁ : _ ∈ Set.Ico c.monotoneBoxes[m₁].t0 c.monotoneBoxes[m₁].t1 :=
      ⟨(c.monotoneBoxes[m₁].vertRoot_mem _ _).1, h₁.choose_spec.choose_spec.1⟩
    have ht₂ : _ ∈ Set.Ico c.monotoneBoxes[m₂].t0 c.monotoneBoxes[m₂].t1 :=
      ⟨(c.monotoneBoxes[m₂].vertRoot_mem _ _).1, h₂.choose_spec.choose_spec.1⟩
    have ht_eq := c.eval_injOn (c.iUnion_monotoneBoxes_Ico ▸ Set.mem_iUnion.mpr ⟨m₁, ht₁⟩)
      (c.iUnion_monotoneBoxes_Ico ▸ Set.mem_iUnion.mpr ⟨m₂, ht₂⟩) heq
    by_contra hne; rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hle : c.monotoneBoxes[m₁].t1 ≤ c.monotoneBoxes[m₂].t0 :=
        c.monotoneBoxes_t1_le_t0_of_lt hlt m₂.isLt; linarith [ht₁.2, ht₂.1]
    · have hle : c.monotoneBoxes[m₂].t1 ≤ c.monotoneBoxes[m₁].t0 :=
        c.monotoneBoxes_t1_le_t0_of_lt hlt m₁.isLt; linarith [ht₂.2, ht₁.1]
  · intro q hq; obtain ⟨hq_tr, hre, him⟩ := (c.mem_vertCrossPoints_iff hcrit).mp hq
    obtain ⟨t, ht_c, heval⟩ := c.exists_Ico_eval_eq hq_tr
    obtain ⟨m, ht_m⟩ := Set.mem_iUnion.mp (c.iUnion_monotoneBoxes_Ico ▸ ht_c)
    let B := c.monotoneBoxes[m]; have ht_Icc : t ∈ Set.Icc B.t0 B.t1 := ⟨ht_m.1, ht_m.2.le⟩
    have hev : c.eval t = B.span.eval t := c.eval_eq_monotoneBox_eval m.isLt ht_Icc
    have ha_t : B.span.alpha t = P.re := by rw [← B.span.eval_re, ← hev, heval, hre]
    have hb_t : B.span.beta t = q.im := by rw [← B.span.eval_im, ← hev, heval]
    have hre_Icc := ha_t ▸ B.alpha_mem_Icc ht_Icc
    obtain ⟨j, hj⟩ := c.span_eq_allSpans_of_mem_monotoneBoxes (List.getElem_mem m.isLt)
    have hab := c.a_lt_b_of_notMem_vertCritAbscissas hcrit hj hre_Icc
    have hrt := B.vertRoot_unique hab hre_Icc ht_Icc ha_t
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, (B.meetsDownwardRayBox_iff P).mpr
      ⟨hre_Icc.1, hre_Icc.2, (hb_t ▸ B.beta_mem_Icc ht_Icc).1.trans him⟩, hab,
      hrt ▸ ht_m.2, hrt ▸ hb_t ▸ him⟩, (congrArg c.eval hrt.symm).trans heval⟩

/-- When `P.im ∉ c.horizCritOrdinates`, `c.horizCrossPoints P` equals the set of curve trace
points on the leftward horizontal ray `{q | q.im = P.im ∧ q.re ≤ P.re}`. -/
theorem mem_horizCrossPoints_iff (c : RationalSplineCurve) {P q : ℂ}
    (hcrit : P.im ∉ c.horizCritOrdinates) :
    q ∈ c.horizCrossPoints P ↔ q ∈ c.trace ∧ q.im = P.im ∧ q.re ≤ P.re := by
  rw [c.horizCrossPoints_def, mem_horizCrossPointsOfBoxes_iff,
    show c.monotoneBoxes = c.monotoneBoxes.flatMap (fun B ↦ [B]) from by simp]
  exact c.mem_crossPointsOfBoxes_refinement_aux MonotoneBox.leftwardHitPoint?
    (fun r ↦ r.im = P.im ∧ r.re ≤ P.re) (fun B ↦ [B]) (fun B _ ↦ isRefinement_singleton B)
    fun S _ hj ↦ S.mem_leftwardHitPoint?_iff fun hy ↦
      c.c_lt_d_of_notMem_horizCritOrdinates hcrit hj hy

/-- Set coercion of `c.horizCrossPoints P` when `P.im ∉ c.horizCritOrdinates`. -/
theorem coe_horizCrossPoints (c : RationalSplineCurve) {P : ℂ}
    (hcrit : P.im ∉ c.horizCritOrdinates) :
    ((c.horizCrossPoints P : Finset ℂ) : Set ℂ) = {q ∈ c.trace | q.im = P.im ∧ q.re ≤ P.re} := by
  ext q; exact c.mem_horizCrossPoints_iff hcrit

/-- Boundary coincidence check via `c.horizCrossPoints P` when `P.im ∉ c.horizCritOrdinates`. -/
theorem self_mem_horizCrossPoints_iff (c : RationalSplineCurve) {P : ℂ}
    (hcrit : P.im ∉ c.horizCritOrdinates) : P ∈ c.horizCrossPoints P ↔ P ∈ c.trace := by
  rw [c.mem_horizCrossPoints_iff hcrit]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl, le_rfl⟩⟩

/-- Refinement invariance of leftward horizontal crossing points over any monotone-box
refinement. -/
theorem horizCrossPointsOfBoxes_refinement (c : RationalSplineCurve) {P : ℂ}
    (ref : MonotoneBox → List MonotoneBox) (href : ∀ B ∈ c.monotoneBoxes, B.IsRefinement (ref B))
    (hcrit : P.im ∉ c.horizCritOrdinates) :
    horizCrossPointsOfBoxes (c.monotoneBoxes.flatMap ref) P = c.horizCrossPoints P := by
  ext q; rw [mem_horizCrossPointsOfBoxes_iff, c.mem_horizCrossPoints_iff hcrit]
  exact c.mem_crossPointsOfBoxes_refinement_aux MonotoneBox.leftwardHitPoint?
    (fun r ↦ r.im = P.im ∧ r.re ≤ P.re) ref href fun S _ hj ↦
      S.mem_leftwardHitPoint?_iff fun hy ↦ c.c_lt_d_of_notMem_horizCritOrdinates hcrit hj hy

/-- Refinement invariance of the leftward horizontal crossing count. -/
theorem card_horizCrossPointsOfBoxes_refinement (c : RationalSplineCurve) {P : ℂ}
    (ref : MonotoneBox → List MonotoneBox) (href : ∀ B ∈ c.monotoneBoxes, B.IsRefinement (ref B))
    (hcrit : P.im ∉ c.horizCritOrdinates) :
    (horizCrossPointsOfBoxes (c.monotoneBoxes.flatMap ref) P).card = c.horizCross P := by
  rw [c.horizCrossPointsOfBoxes_refinement ref href hcrit, c.horizCross_def]

/-! ### 4. Transversality Bridge & Crossing Parity Theorems -/

private lemma mem_closure_coord_lt_and_gt_aux (c : RationalSplineCurve) {p : ℂ}
    (hp : p ∈ c.trace) (φ : ℂ → ℝ) (W den : RationalSplineSpan → Polynomial ℝ)
    (critSpan : RationalSplineSpan → Finset ℝ)
    (hcrit : φ p ∉ (Finset.univ : Finset (Fin c.allSpans.length)).biUnion
      (fun j ↦ critSpan c.allSpans[j]) ∪ seamCritFinset c W φ)
    (hden : ∀ (s : RationalSplineSpan) {t : ℝ}, t ∈ Set.Icc s.t0 s.t1 → (den s).eval t ≠ 0)
    (hIoi : ∀ {j : ℕ} (hj : j < c.allSpans.length) {t : ℝ},
      t ∈ Set.Ico c.allSpans[j].t0 c.allSpans[j].t1 → HasDerivWithinAt (φ ∘ c.eval)
        ((W c.allSpans[j]).eval t / (den c.allSpans[j]).eval t ^ 2) (Set.Ioi t) t)
    (hIio : ∀ {j : ℕ} (hj : j < c.allSpans.length) {t : ℝ},
      t ∈ Set.Ioc c.allSpans[j].t0 c.allSpans[j].t1 → HasDerivWithinAt (φ ∘ c.eval)
        ((W c.allSpans[j]).eval t / (den c.allSpans[j]).eval t ^ 2) (Set.Iio t) t)
    (hW_crit : ∀ (j : Fin c.allSpans.length) {t : ℝ},
      t ∈ Set.Icc c.allSpans[j].t0 c.allSpans[j].t1 → (W c.allSpans[j]).eval t = 0 →
        φ (c.eval t) ∈ critSpan c.allSpans[j]) :
    p ∈ closure (c.trace ∩ {q | φ q < φ p}) ∧ p ∈ closure (c.trace ∩ {q | φ p < φ q}) := by
  obtain ⟨t₀, ht₀_c, ht₀_ev⟩ := c.exists_Ico_eval_eq hp; rw [c.trace_def]
  have hjoin : ∀ {jl jr : Fin c.allSpans.length} {tl tr : ℝ},
      tl ∈ Set.Ioc c.allSpans[jl].t0 c.allSpans[jl].t1 →
      tr ∈ Set.Ico c.allSpans[jr].t0 c.allSpans[jr].t1 → c.eval tl = p → c.eval tr = p →
      0 < (W c.allSpans[jl]).eval tl * (W c.allSpans[jr]).eval tr →
      p ∈ closure (c.eval '' Set.Icc c.tMin c.tMax ∩ {q | φ q < φ p}) ∧
        p ∈ closure (c.eval '' Set.Icc c.tMin c.tMax ∩ {q | φ p < φ q}) := by
    intro jl jr tl tr htl htr hevl hevr hpos
    refine Geometry.mem_closure_inter_lt_and_gt_of_hasDerivWithinAt c.continuousOn_eval
      ⟨(c.allSpans_Icc_subset jl.isLt ⟨le_rfl, c.allSpans[jl].ht.le⟩).1.trans_lt htl.1,
        (c.allSpans_Icc_subset jl.isLt (Set.Ioc_subset_Icc_self htl)).2⟩
      ⟨(c.allSpans_Icc_subset jr.isLt (Set.Ico_subset_Icc_self htr)).1,
        htr.2.trans_le (c.allSpans_Icc_subset jr.isLt ⟨c.allSpans[jr].ht.le, le_rfl⟩).2⟩
      hevl hevr (hIio jl.isLt htl) (hIoi jr.isLt htr) ?_
    rw [div_mul_div_comm]; exact div_pos hpos (mul_pos
      (sq_pos_of_ne_zero (hden _ (Set.Ioc_subset_Icc_self htl)))
      (sq_pos_of_ne_zero (hden _ (Set.Ico_subset_Icc_self htr))))
  obtain ⟨j, ht₀_j⟩ := Set.mem_iUnion.mp (c.iUnion_allSpans_Ico ▸ ht₀_c)
  rcases lt_or_eq_of_le ht₀_j.1 with hlt | heq
  · exact hjoin ⟨hlt, ht₀_j.2.le⟩ ht₀_j ht₀_ev ht₀_ev (mul_self_pos.mpr fun hw ↦
      hcrit (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, ht₀_ev ▸ hW_crit j ⟨ht₀_j.1, ht₀_j.2.le⟩ hw⟩)))
  · by_cases hj0 : 0 < j.val
    · let j' : ℕ := j.val - 1; let jFin : Fin c.allSpans.length := ⟨j', by omega⟩
      have hsucc : c.allSpans[j' + 1] = c.allSpans[j] := by congr 1; omega
      have ht₀_eq' : c.allSpans[j'].t1 = t₀ := by
        rw [c.allSpans_contiguous j' (by omega), hsucc, heq]
      have ht₀_succ : c.allSpans[j' + 1].t0 = t₀ := by rw [hsucc, heq]
      refine hjoin (jl := jFin) (ht₀_eq' ▸ ⟨c.allSpans[j'].ht, le_rfl⟩) ht₀_j ht₀_ev ht₀_ev ?_
      by_contra hle; push Not at hle
      have hle' : (W c.allSpans[j']).eval c.allSpans[j'].t1 *
          (W c.allSpans[j' + 1]).eval c.allSpans[j' + 1].t0 ≤ 0 := by
        rwa [ht₀_eq', ht₀_succ, hsucc]
      exact hcrit (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨j', by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩,
          by dsimp only; rw [ht₀_succ, ht₀_ev]⟩)))
    · let i0 : Fin c.allSpans.length := ⟨0, c.allSpans_length_pos⟩
      let L : Fin c.allSpans.length :=
        ⟨c.allSpans.length - 1, by have := c.allSpans_length_pos; omega⟩
      have h0_eq : c.allSpans[i0] = c.allSpans[j] := by
        simp only [Fin.getElem_fin, i0, Nat.eq_zero_of_not_pos hj0]
      have ht₀_min : t₀ = c.tMin := by
        rw [← heq, ← h0_eq, Fin.getElem_fin, ← List.head_eq_getElem c.allSpans_nonempty,
          c.allSpans_head_t0]
      have hlast : c.allSpans[L] = c.allSpans.getLast c.allSpans_nonempty :=
        (List.getLast_eq_getElem c.allSpans_nonempty).symm
      have hmin_ev : c.eval c.tMin = p := ht₀_min ▸ ht₀_ev
      refine hjoin (jl := L) (jr := i0)
        ((hlast ▸ c.allSpans_getLast_t1) ▸ ⟨c.allSpans[L].ht, le_rfl⟩)
        (h0_eq ▸ ht₀_min ▸ ht₀_j) (c.eval_closed.symm.trans hmin_ev) hmin_ev ?_
      rw [hlast, Fin.getElem_fin, ← List.head_eq_getElem c.allSpans_nonempty]
      by_contra hle; push Not at hle
      exact hcrit (Finset.mem_union_right _ (Finset.mem_union_right _
        (by split_ifs <;> simp_all)))

/-- Any boundary point `p ∈ c.trace` with noncritical abscissa `p.re ∉ c.vertCritAbscissas` is
a two-sided adherent point of `c.trace ∩ {q | q.re < p.re}` and
`c.trace ∩ {q | p.re < q.re}`. -/
theorem mem_closure_re_lt_and_gt_of_notMem_vertCritAbscissas (c : RationalSplineCurve) {p : ℂ}
    (hp : p ∈ c.trace) (hcrit : p.re ∉ c.vertCritAbscissas) :
    p ∈ closure (c.trace ∩ {q | q.re < p.re}) ∧ p ∈ closure (c.trace ∩ {q | p.re < q.re}) :=
  c.mem_closure_coord_lt_and_gt_aux hp Complex.re RationalSplineSpan.wronskianX
    RationalSplineSpan.v RationalSplineSpan.vertCritAbscissas (c.vertCritAbscissas_def ▸ hcrit)
    (fun s _ ht ↦ s.hv_ne _ ht)
    (fun hj _ ht ↦ (c.hasDerivWithinAt_re_im_Ioi_of_mem_span_Ico hj ht).1)
    (fun hj _ ht ↦ (c.hasDerivWithinAt_re_im_Iio_of_mem_span_Ioc hj ht).1)
    fun j _ ht hW0 ↦ by
      simp only [Fin.getElem_fin, c.eval_eq_span_eval j.isLt ht, c.allSpans[j.val].eval_re]
      exact RationalSplineSpan.alpha_mem_vertCritAbscissas_of_eval_eq_zero ht hW0

/-- Any boundary point `p ∈ c.trace` with noncritical ordinate `p.im ∉ c.horizCritOrdinates` is
a two-sided adherent point of `c.trace ∩ {q | q.im < p.im}` and
`c.trace ∩ {q | p.im < q.im}`. -/
theorem mem_closure_im_lt_and_gt_of_notMem_horizCritOrdinates (c : RationalSplineCurve) {p : ℂ}
    (hp : p ∈ c.trace) (hcrit : p.im ∉ c.horizCritOrdinates) :
    p ∈ closure (c.trace ∩ {q | q.im < p.im}) ∧ p ∈ closure (c.trace ∩ {q | p.im < q.im}) :=
  c.mem_closure_coord_lt_and_gt_aux hp Complex.im RationalSplineSpan.wronskianY
    RationalSplineSpan.z RationalSplineSpan.horizCritOrdinates (c.horizCritOrdinates_def ▸ hcrit)
    (fun s _ ht ↦ s.hz_ne _ ht)
    (fun hj _ ht ↦ (c.hasDerivWithinAt_re_im_Ioi_of_mem_span_Ico hj ht).2)
    (fun hj _ ht ↦ (c.hasDerivWithinAt_re_im_Iio_of_mem_span_Ioc hj ht).2)
    fun j _ ht hW0 ↦ by
      simp only [Fin.getElem_fin, c.eval_eq_span_eval j.isLt ht, c.allSpans[j.val].eval_im]
      exact RationalSplineSpan.beta_mem_horizCritOrdinates_of_eval_eq_zero ht hW0

private lemma notMem_filledHull_of_notMem_rect (c : RationalSplineCurve) {z : ℂ}
    (hz : z.re < c.xMin ∨ z.im < c.yMin) : z ∉ TauCeti.filledHull c.trace := fun h ↦ by
  have hb := (c.globalBoxRect_def ▸ Complex.mem_reProdIm.mp) (c.filledHull_subset_globalBoxRect h)
  rcases hz with hx | hy <;> linarith [hb.1.1, hb.2.1]

private lemma trace_ge_boxMin (c : RationalSplineCurve) {q : ℂ} (hq : q ∈ c.trace) :
    c.xMin ≤ q.re ∧ c.yMin ≤ q.im :=
  let hb := (c.globalBoxRect_def ▸ Complex.mem_reProdIm.mp) (c.trace_subset_globalBoxRect hq)
  ⟨hb.1.1, hb.2.1⟩

private lemma mod_two_eq_zero_iff_not {n : ℕ} {P : Prop} (h : n % 2 = 1 ↔ P) :
    n % 2 = 0 ↔ ¬ P :=
  Nat.mod_two_ne_one.symm.trans h.not

private lemma mod_two_eq_ite_of_iff {n : ℕ} {P : Prop} [Decidable P] (h1 : n % 2 = 1 ↔ P) :
    n % 2 = if P then 1 else 0 := by
  split_ifs with hmem; exacts [h1.mpr hmem, (mod_two_eq_zero_iff_not h1).mpr hmem]

/-- Downward vertical crossing parity: for `P ∉ c.trace` with noncritical abscissa
`P.re ∉ c.vertCritAbscissas`, `Odd (c.cross P)` holds if and only if `P ∈ c.domain`. -/
theorem odd_cross_iff_mem_domain {c : RationalSplineCurve} {P : ℂ} (hP : P ∉ c.trace)
    (hcrit : P.re ∉ c.vertCritAbscissas) : Odd (c.cross P) ↔ P ∈ c.domain := by
  let Y : Finset ℝ := (c.vertCrossPoints P).image Complex.im
  have hcl : ∀ y ∈ Y, (P.re : ℂ) + (y : ℂ) * Complex.I ∈ closure (c.trace ∩ {q | q.re < P.re}) ∧
      (P.re : ℂ) + (y : ℂ) * Complex.I ∈ closure (c.trace ∩ {q | P.re < q.re}) := fun y hy ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hq_tr, hq_re, _⟩ := (c.mem_vertCrossPoints_iff hcrit).mp hq
    rw [show (P.re : ℂ) + (q.im : ℂ) * Complex.I = q from Complex.ext (by simp [hq_re]) (by simp),
      ← hq_re]
    exact c.mem_closure_re_lt_and_gt_of_notMem_vertCritAbscissas hq_tr (hq_re ▸ hcrit)
  have hcard : Y.card = c.cross P := c.cross_def P ▸ Finset.card_image_of_injOn fun q₁ h₁ q₂ h₂ ↦
    Complex.ext (((c.mem_vertCrossPoints_iff hcrit).mp h₁).2.1.trans
      ((c.mem_vertCrossPoints_iff hcrit).mp h₂).2.1.symm)
  rw [← hcard, c.domain_def]
  exact (Geometry.mem_filledHull_sdiff_iff_odd_of_downwardSegment c.isJordanCurve_trace
    (y_bot := min c.yMin P.im - 1) (by linarith [min_le_right c.yMin P.im])
    (c.notMem_filledHull_of_notMem_rect (Or.inr (by simp; linarith [min_le_left c.yMin P.im])))
    hP Y (fun y hy ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hq_tr, hq_re, hq_im⟩ := (c.mem_vertCrossPoints_iff hcrit).mp hq
      exact ⟨by linarith [min_le_left c.yMin P.im, (c.trace_ge_boxMin hq_tr).2],
        lt_of_le_of_ne hq_im fun heq ↦ hP (Complex.ext hq_re heq ▸ hq_tr)⟩)
    (fun y hy htr ↦ Finset.mem_image.mpr ⟨_, (c.mem_vertCrossPoints_iff hcrit).mpr
      ⟨htr, by simp, by simpa using hy.2⟩, by simp⟩)
    (fun y hy ↦ (hcl y hy).1) (fun y hy ↦ (hcl y hy).2)).symm

/-- Modulo-2 domain indicator identity for downward vertical ray crossing counts. -/
theorem cross_mod_two_eq_one_iff_mem_domain {c : RationalSplineCurve} {P : ℂ} (hP : P ∉ c.trace)
    (hcrit : P.re ∉ c.vertCritAbscissas) : c.cross P % 2 = 1 ↔ P ∈ c.domain :=
  Nat.odd_iff.symm.trans (odd_cross_iff_mem_domain hP hcrit)

/-- Modulo-2 exterior indicator identity for downward vertical ray crossing counts. -/
theorem cross_mod_two_eq_zero_iff_notMem_domain {c : RationalSplineCurve} {P : ℂ}
    (hP : P ∉ c.trace) (hcrit : P.re ∉ c.vertCritAbscissas) :
    c.cross P % 2 = 0 ↔ P ∉ c.domain :=
  mod_two_eq_zero_iff_not (cross_mod_two_eq_one_iff_mem_domain hP hcrit)

/-- Indicator formula `c.cross P % 2 = if P ∈ c.domain then 1 else 0` off `c.trace` and away
from `c.vertCritAbscissas`. -/
theorem cross_mod_two_eq_ite (c : RationalSplineCurve) {P : ℂ} [Decidable (P ∈ c.domain)]
    (hP : P ∉ c.trace) (hcrit : P.re ∉ c.vertCritAbscissas) :
    c.cross P % 2 = if P ∈ c.domain then 1 else 0 :=
  mod_two_eq_ite_of_iff (cross_mod_two_eq_one_iff_mem_domain hP hcrit)

/-- Leftward horizontal crossing parity: for `P ∉ c.trace` with noncritical ordinate
`P.im ∉ c.horizCritOrdinates`, `Odd (c.horizCross P)` holds if and only if `P ∈ c.domain`. -/
theorem odd_horizCross_iff_mem_domain {c : RationalSplineCurve} {P : ℂ} (hP : P ∉ c.trace)
    (hcrit : P.im ∉ c.horizCritOrdinates) : Odd (c.horizCross P) ↔ P ∈ c.domain := by
  let X : Finset ℝ := (c.horizCrossPoints P).image Complex.re
  have hcl : ∀ x ∈ X, (x : ℂ) + (P.im : ℂ) * Complex.I ∈ closure (c.trace ∩ {q | q.im < P.im}) ∧
      (x : ℂ) + (P.im : ℂ) * Complex.I ∈ closure (c.trace ∩ {q | P.im < q.im}) := fun x hx ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hq_tr, hq_im, _⟩ := (c.mem_horizCrossPoints_iff hcrit).mp hq
    rw [show (q.re : ℂ) + (P.im : ℂ) * Complex.I = q from Complex.ext (by simp) (by simp [hq_im]),
      ← hq_im]
    exact c.mem_closure_im_lt_and_gt_of_notMem_horizCritOrdinates hq_tr (hq_im ▸ hcrit)
  have hcard : X.card = c.horizCross P :=
    c.horizCross_def P ▸ Finset.card_image_of_injOn fun q₁ h₁ q₂ h₂ hre ↦ Complex.ext hre
      (((c.mem_horizCrossPoints_iff hcrit).mp h₁).2.1.trans
        ((c.mem_horizCrossPoints_iff hcrit).mp h₂).2.1.symm)
  rw [← hcard, c.domain_def]
  exact (Geometry.mem_filledHull_sdiff_iff_odd_of_leftwardSegment c.isJordanCurve_trace
    (x_left := min c.xMin P.re - 1) (by linarith [min_le_right c.xMin P.re])
    (c.notMem_filledHull_of_notMem_rect (Or.inl (by simp; linarith [min_le_left c.xMin P.re])))
    hP X (fun x hx ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hq_tr, hq_im, hq_re⟩ := (c.mem_horizCrossPoints_iff hcrit).mp hq
      exact ⟨by linarith [min_le_left c.xMin P.re, (c.trace_ge_boxMin hq_tr).1],
        lt_of_le_of_ne hq_re fun heq ↦ hP (Complex.ext heq hq_im ▸ hq_tr)⟩)
    (fun x hx htr ↦ Finset.mem_image.mpr ⟨_, (c.mem_horizCrossPoints_iff hcrit).mpr
      ⟨htr, by simp, by simpa using hx.2⟩, by simp⟩)
    (fun x hx ↦ (hcl x hx).1) (fun x hx ↦ (hcl x hx).2)).symm

/-- Modulo-2 domain indicator identity for leftward horizontal ray crossing counts. -/
theorem horizCross_mod_two_eq_one_iff_mem_domain {c : RationalSplineCurve} {P : ℂ}
    (hP : P ∉ c.trace) (hcrit : P.im ∉ c.horizCritOrdinates) :
    c.horizCross P % 2 = 1 ↔ P ∈ c.domain :=
  Nat.odd_iff.symm.trans (odd_horizCross_iff_mem_domain hP hcrit)

/-- Modulo-2 exterior indicator identity for leftward horizontal ray crossing counts. -/
theorem horizCross_mod_two_eq_zero_iff_notMem_domain {c : RationalSplineCurve} {P : ℂ}
    (hP : P ∉ c.trace) (hcrit : P.im ∉ c.horizCritOrdinates) :
    c.horizCross P % 2 = 0 ↔ P ∉ c.domain :=
  mod_two_eq_zero_iff_not (horizCross_mod_two_eq_one_iff_mem_domain hP hcrit)

/-- Indicator formula `c.horizCross P % 2 = if P ∈ c.domain then 1 else 0` off `c.trace` and
away from `c.horizCritOrdinates`. -/
theorem horizCross_mod_two_eq_ite (c : RationalSplineCurve) {P : ℂ} [Decidable (P ∈ c.domain)]
    (hP : P ∉ c.trace) (hcrit : P.im ∉ c.horizCritOrdinates) :
    c.horizCross P % 2 = if P ∈ c.domain then 1 else 0 :=
  mod_two_eq_ite_of_iff (horizCross_mod_two_eq_one_iff_mem_domain hP hcrit)

end RationalSplineCurve
end Papers.arxiv_2201_02393
end
