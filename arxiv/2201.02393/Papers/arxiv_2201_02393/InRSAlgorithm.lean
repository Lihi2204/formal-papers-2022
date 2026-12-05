module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommarivaa, Marco Vianello, "InRS:
   implementing the indicator function of NURBS-shaped planar domains", arXiv:2201.02393,
   https://arxiv.org/abs/2201.02393. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02393.CrossingParity
public import Papers.arxiv_2201_02393.NurbsCurves
public import Papers.arxiv_2201_02393.PointCloudSearch
public import Papers.arxiv_2201_02393.WindingFallback

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Point-Cloud Inclusion Algorithms (`inRS`, `inRS1`, `inRS2`) and Branch Witnesses

This module formalizes the complete point-location and indicator algorithms from Section 2 of
Alvise Sommariva and Marco Vianello, *"inRS: implementing the indicator function of NURBS-shaped
planar domains"*, `arXiv:2201.02393v1` (`inrs0.tex`, lines
508–628), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_02393.PointLocation`, `Papers.arxiv_2201_02393.locatePoint`: three-way
  interior/boundary/exterior point classifier and unconditional correctness equivalences for
  counterclockwise rational spline Jordan domains.
* `Papers.arxiv_2201_02393.inRS`, `Papers.arxiv_2201_02393.inRSSigned`,
  `Papers.arxiv_2201_02393.inRSApprox`: single-point indicator algorithms implementing the
  global bounding-box filter, vertical ray-crossing parity with boundary coincidence check,
  horizontal ray-crossing fallback, and winding-number fallback, together with unconditional
  pointwise correctness, orientation independence, and `< 1 / 2` quadrature-rounding invariance.
* `Papers.arxiv_2201_02393.inRS1`, `Papers.arxiv_2201_02393.inRS2Sorted`,
  `Papers.arxiv_2201_02393.inRS2`: point-outer and box-outer binary-search batch algorithms,
  exact equivalence on `x`-sorted point clouds (including arbitrary monotone-box refinements),
  permutation preservation, and complexity summary.
* Non-vacuity and branch witnesses on `unitCircleNurbsCurve`, `unitCircleNurbsClockwise`, and
  `unitDiamondCurve` exercising the branches of the cascade.

## Source correspondence

* Algorithm `inRS` steps `(i)`–`(viii)` (`inrs0.tex:427-429, 513-556, 581-583`):
  `PointLocation`, `locatePoint`, `inRS`, `inRSSigned`, `inRSApprox`,
  `inRS_eq_ite_of_jordanSign_eq_one`, `inRSSigned_eq_ite`, `inRSApprox_eq_inRS`.
* Batch algorithms `inRS1` and `inRS2` (`inrs0.tex:574-628`):
  `inRS1`, `inRS2Sorted`, `inRS2`, `inRS2Sorted_getElem_eq_inRS`,
  `inRS2Sorted_refinement_getElem_eq_inRS`, `inRS2_toList_perm_inRS1`,
  `inRS2_complexity_summary`.

## Formalization Notes

None in this module (the winding prefactor erratum of Equation (10) is documented in
`Papers.arxiv_2201_02393.WindingFallback`).
-/

public section
noncomputable section

namespace Papers.arxiv_2201_02393

/-- Classical decidability fallback for membership predicates inside this module. -/
local instance (priority := 10) instDecidablePropInRS (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-! ### 1. Point-Location Classifier and Single-Point `inRS` Algorithms -/

/-- Three-way topological classification of a planar query point relative to a closed rational
spline Jordan curve. -/
inductive PointLocation
  /-- Strictly outside `TauCeti.filledHull c.trace`. -/ | exterior
  /-- On the boundary trace `c.trace`. -/ | boundary
  /-- Strictly inside `c.domain`. -/ | interior
  deriving DecidableEq, Repr

/-- Three-way point-location classifier following the global bounding-box filter, vertical ray,
horizontal ray, and winding-number cascade. -/
def locatePoint (c : RationalSplineCurve) (P : ℂ) : PointLocation :=
  if P ∉ c.globalBoxRect then .exterior
  else if P.re ∉ c.vertCritAbscissas then
    if P ∈ c.vertCrossPoints P then .boundary
    else if c.cross P % 2 = 1 then .interior else .exterior
  else if P.im ∉ c.horizCritOrdinates then
    if P ∈ c.horizCrossPoints P then .boundary
    else if c.horizCross P % 2 = 1 then .interior else .exterior
  else if P ∈ c.trace then .boundary
  else if (round (c.windingNumber P)).toNat = 1 then .interior else .exterior

/-- Definitional formula for `locatePoint`. -/
theorem locatePoint_def (c : RationalSplineCurve) (P : ℂ) : locatePoint c P =
    if P ∉ c.globalBoxRect then .exterior
    else if P.re ∉ c.vertCritAbscissas then
      if P ∈ c.vertCrossPoints P then .boundary
      else if c.cross P % 2 = 1 then .interior else .exterior
    else if P.im ∉ c.horizCritOrdinates then
      if P ∈ c.horizCrossPoints P then .boundary
      else if c.horizCross P % 2 = 1 then .interior else .exterior
    else if P ∈ c.trace then .boundary
    else if (round (c.windingNumber P)).toNat = 1 then .interior else .exterior := by rfl

/-- Single-point `inRS` indicator function returning `1` for interior points and `0` on the
boundary or exterior. -/
def inRS (c : RationalSplineCurve) (P : ℂ) : ℕ :=
  if P ∉ c.globalBoxRect then 0
  else if P.re ∉ c.vertCritAbscissas then
    if P ∈ c.vertCrossPoints P then 0 else c.cross P % 2
  else if P.im ∉ c.horizCritOrdinates then
    if P ∈ c.horizCrossPoints P then 0 else c.horizCross P % 2
  else if P ∈ c.trace then 0 else (round (c.windingNumber P)).toNat

/-- Definitional formula for `inRS`. -/
theorem inRS_def (c : RationalSplineCurve) (P : ℂ) : inRS c P =
    if P ∉ c.globalBoxRect then 0
    else if P.re ∉ c.vertCritAbscissas then
      if P ∈ c.vertCrossPoints P then 0 else c.cross P % 2
    else if P.im ∉ c.horizCritOrdinates then
      if P ∈ c.horizCrossPoints P then 0 else c.horizCross P % 2
    else if P ∈ c.trace then 0 else (round (c.windingNumber P)).toNat := by rfl

/-- Orientation-independent single-point `inRS` indicator using `c.signedWindingNumber` in the
winding-number fallback. -/
def inRSSigned (c : RationalSplineCurve) (P : ℂ) : ℕ :=
  if P ∉ c.globalBoxRect then 0
  else if P.re ∉ c.vertCritAbscissas then
    if P ∈ c.vertCrossPoints P then 0 else c.cross P % 2
  else if P.im ∉ c.horizCritOrdinates then
    if P ∈ c.horizCrossPoints P then 0 else c.horizCross P % 2
  else if P ∈ c.trace then 0 else (round (c.signedWindingNumber P)).toNat

/-- Definitional formula for `inRSSigned`. -/
theorem inRSSigned_def (c : RationalSplineCurve) (P : ℂ) : inRSSigned c P =
    if P ∉ c.globalBoxRect then 0
    else if P.re ∉ c.vertCritAbscissas then
      if P ∈ c.vertCrossPoints P then 0 else c.cross P % 2
    else if P.im ∉ c.horizCritOrdinates then
      if P ∈ c.horizCrossPoints P then 0 else c.horizCross P % 2
    else if P ∈ c.trace then 0 else (round (c.signedWindingNumber P)).toNat := by rfl

/-- Approximate-quadrature variant of `inRS` replacing `c.windingNumber` by `windApprox` in the
final fallback branch. -/
def inRSApprox (c : RationalSplineCurve) (windApprox : ℂ → ℝ) (P : ℂ) : ℕ :=
  if P ∉ c.globalBoxRect then 0
  else if P.re ∉ c.vertCritAbscissas then
    if P ∈ c.vertCrossPoints P then 0 else c.cross P % 2
  else if P.im ∉ c.horizCritOrdinates then
    if P ∈ c.horizCrossPoints P then 0 else c.horizCross P % 2
  else if P ∈ c.trace then 0 else (round (windApprox P)).toNat

/-- Definitional formula for `inRSApprox`. -/
theorem inRSApprox_def (c : RationalSplineCurve) (windApprox : ℂ → ℝ) (P : ℂ) :
    inRSApprox c windApprox P =
      if P ∉ c.globalBoxRect then 0
      else if P.re ∉ c.vertCritAbscissas then
        if P ∈ c.vertCrossPoints P then 0 else c.cross P % 2
      else if P.im ∉ c.horizCritOrdinates then
        if P ∈ c.horizCrossPoints P then 0 else c.horizCross P % 2
      else if P ∈ c.trace then 0 else (round (windApprox P)).toNat := by rfl

private lemma notMem_domain_of_mem_trace (c : RationalSplineCurve) {P : ℂ} (hP : P ∈ c.trace) :
    P ∉ c.domain := by rw [c.domain_def]; exact fun h ↦ h.2 hP

private lemma cascade_indicator_aux (c : RationalSplineCurve) (P : ℂ) (fallback : ℕ)
    [Decidable (P ∈ c.domain)] (hf : P ∉ c.trace → fallback = if P ∈ c.domain then 1 else 0) :
    (if P ∉ c.globalBoxRect then 0
      else if P.re ∉ c.vertCritAbscissas then
        if P ∈ c.vertCrossPoints P then 0 else c.cross P % 2
      else if P.im ∉ c.horizCritOrdinates then
        if P ∈ c.horizCrossPoints P then 0 else c.horizCross P % 2
      else if P ∈ c.trace then 0 else fallback) = if P ∈ c.domain then 1 else 0 := by
  by_cases hbox : P ∉ c.globalBoxRect
  · simp [hbox, (c.notMem_domain_of_notMem_globalBoxRect hbox).1]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbox)]
    by_cases hvc : P.re ∉ c.vertCritAbscissas
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvc h)]
      by_cases hmem : P ∈ c.vertCrossPoints P
      · simp [hmem, notMem_domain_of_mem_trace c ((c.self_mem_vertCrossPoints_iff hvc).mp hmem)]
      · have hntr : P ∉ c.trace := fun ht ↦ hmem ((c.self_mem_vertCrossPoints_iff hvc).mpr ht)
        simp [hmem, c.cross_mod_two_eq_ite hntr hvc]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvc)]
      by_cases hhc : P.im ∉ c.horizCritOrdinates
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hhc h)]
        by_cases hmem : P ∈ c.horizCrossPoints P
        · simp [hmem,
            notMem_domain_of_mem_trace c ((c.self_mem_horizCrossPoints_iff hhc).mp hmem)]
        · have hntr : P ∉ c.trace := fun ht ↦ hmem ((c.self_mem_horizCrossPoints_iff hhc).mpr ht)
          simp [hmem, c.horizCross_mod_two_eq_ite hntr hhc]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hhc)]
        by_cases htr : P ∈ c.trace
        · simp [htr, notMem_domain_of_mem_trace c htr]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htr)]; exact hf htr

/-- Classification identity for `locatePoint` on any counterclockwise rational spline curve. -/
theorem locatePoint_eq_of_jordanSign_eq_one (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) (P : ℂ)
    [Decidable (P ∈ c.domain)] : locatePoint c P =
      if P ∈ c.trace then .boundary else if P ∈ c.domain then .interior else .exterior := by
  rw [locatePoint_def]
  by_cases hbox : P ∉ c.globalBoxRect
  · obtain ⟨hnd, hnt⟩ := c.notMem_domain_of_notMem_globalBoxRect hbox; simp [hbox, hnt, hnd]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbox)]
    by_cases hvc : P.re ∉ c.vertCritAbscissas
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvc h)]
      by_cases hmem : P ∈ c.vertCrossPoints P
      · simp [hmem, (c.self_mem_vertCrossPoints_iff hvc).mp hmem]
      · have htr : P ∉ c.trace := fun ht ↦ hmem ((c.self_mem_vertCrossPoints_iff hvc).mpr ht)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), c.cross_mod_two_eq_ite htr hvc]
        by_cases hdom : P ∈ c.domain <;> simp [htr, hdom]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvc)]
      by_cases hhc : P.im ∉ c.horizCritOrdinates
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hhc h)]
        by_cases hmem : P ∈ c.horizCrossPoints P
        · simp [hmem, (c.self_mem_horizCrossPoints_iff hhc).mp hmem]
        · have htr : P ∉ c.trace := fun ht ↦ hmem ((c.self_mem_horizCrossPoints_iff hhc).mpr ht)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), c.horizCross_mod_two_eq_ite htr hhc]
          by_cases hdom : P ∈ c.domain <;> simp [htr, hdom]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hhc)]
        by_cases htr : P ∈ c.trace
        · simp [htr]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htr),
            c.windingNumber_eq_ite_of_jordanSign_eq_one hpos htr]
          by_cases hdom : P ∈ c.domain <;> simp [htr, hdom]

/-- `locatePoint c P = .interior` holds if and only if `P ∈ c.domain` when `jordanSign = 1`. -/
theorem locatePoint_eq_interior_iff (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) (P : ℂ) :
    locatePoint c P = .interior ↔ P ∈ c.domain := by
  rw [locatePoint_eq_of_jordanSign_eq_one c hpos P]
  by_cases htr : P ∈ c.trace
  · simp [htr, notMem_domain_of_mem_trace c htr]
  · by_cases hdom : P ∈ c.domain <;> simp [htr, hdom]

/-- `locatePoint c P = .boundary` holds if and only if `P ∈ c.trace` when `jordanSign = 1`. -/
theorem locatePoint_eq_boundary_iff (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) (P : ℂ) :
    locatePoint c P = .boundary ↔ P ∈ c.trace := by
  rw [locatePoint_eq_of_jordanSign_eq_one c hpos P]
  by_cases htr : P ∈ c.trace <;> by_cases hdom : P ∈ c.domain <;> simp [htr, hdom]

/-- `locatePoint c P = .exterior` holds if and only if `P ∉ TauCeti.filledHull c.trace` when
`jordanSign = 1`. -/
theorem locatePoint_eq_exterior_iff (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) (P : ℂ) :
    locatePoint c P = .exterior ↔ P ∉ TauCeti.filledHull c.trace := by
  rw [locatePoint_eq_of_jordanSign_eq_one c hpos P]
  have hmem_iff : ¬ (P ∈ c.trace ∨ P ∈ c.domain) ↔ P ∉ TauCeti.filledHull c.trace := by
    rw [c.domain_def]; constructor
    · intro h hH; by_cases htr : P ∈ c.trace
      exacts [h (Or.inl htr), h (Or.inr ⟨hH, htr⟩)]
    · rintro h (htr | hd); exacts [h (TauCeti.subset_filledHull htr), h hd.1]
  by_cases htr : P ∈ c.trace <;> by_cases hdom : P ∈ c.domain <;> simp_all

/-- Unconditional pointwise correctness of `inRS` on any counterclockwise rational spline
curve. -/
theorem inRS_eq_ite_of_jordanSign_eq_one (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) (P : ℂ)
    [Decidable (P ∈ c.domain)] : inRS c P = if P ∈ c.domain then 1 else 0 := by
  rw [inRS_def]; refine cascade_indicator_aux c P _ fun htr ↦ ?_
  rw [c.windingNumber_eq_ite_of_jordanSign_eq_one hpos htr]; split_ifs <;> simp

/-- `inRS c P = 1` if and only if `P ∈ c.domain` when `jordanSign = 1`. -/
theorem inRS_eq_one_iff_mem_domain (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) (P : ℂ) :
    inRS c P = 1 ↔ P ∈ c.domain := by
  rw [inRS_eq_ite_of_jordanSign_eq_one c hpos P]; split_ifs with hdom <;> simp [hdom]

/-- `inRS c P = 0` if and only if `P ∉ c.domain` when `jordanSign = 1`. -/
theorem inRS_eq_zero_iff_notMem_domain (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) (P : ℂ) :
    inRS c P = 0 ↔ P ∉ c.domain := by
  rw [inRS_eq_ite_of_jordanSign_eq_one c hpos P]; split_ifs with hdom <;> simp [hdom]

/-- Points outside the global bounding box always satisfy `inRS c P = 0`. -/
theorem inRS_eq_zero_of_notMem_globalBoxRect (c : RationalSplineCurve) {P : ℂ}
    (hP : P ∉ c.globalBoxRect) : inRS c P = 0 := by
  rw [inRS_def, ite_eq_left_iff.mpr (fun h ↦ absurd hP h)]

/-- Unconditional pointwise correctness of `inRSSigned` regardless of curve orientation. -/
theorem inRSSigned_eq_ite (c : RationalSplineCurve) (P : ℂ) [Decidable (P ∈ c.domain)] :
    inRSSigned c P = if P ∈ c.domain then 1 else 0 := by
  rw [inRSSigned_def]; refine cascade_indicator_aux c P _ fun htr ↦ ?_
  rw [c.signedWindingNumber_eq_ite htr]; split_ifs <;> simp

/-- `inRSSigned c P = 1` if and only if `P ∈ c.domain` for any curve orientation. -/
theorem inRSSigned_eq_one_iff_mem_domain (c : RationalSplineCurve) (P : ℂ) :
    inRSSigned c P = 1 ↔ P ∈ c.domain := by
  rw [inRSSigned_eq_ite c P]; split_ifs with hdom <;> simp [hdom]

/-- `inRSSigned c P = 0` if and only if `P ∉ c.domain` for any curve orientation. -/
theorem inRSSigned_eq_zero_iff_notMem_domain (c : RationalSplineCurve) (P : ℂ) :
    inRSSigned c P = 0 ↔ P ∉ c.domain := by
  rw [inRSSigned_eq_ite c P]; split_ifs with hdom <;> simp [hdom]

/-- Quadrature-rounding invariance: `inRSApprox c windApprox P = inRS c P` for every `P : ℂ`
whenever `|windApprox P - c.windingNumber P| < 1 / 2` off `c.trace`. -/
theorem inRSApprox_eq_inRS (c : RationalSplineCurve) {windApprox : ℂ → ℝ}
    (happrox : ∀ P, P ∉ c.trace → |windApprox P - c.windingNumber P| < 1 / 2) (P : ℂ) :
    inRSApprox c windApprox P = inRS c P := by
  rw [inRSApprox_def, inRS_def]
  split_ifs with hbox hvc hhc htr
  all_goals try rfl
  obtain ⟨n, _, hwn, hround⟩ := c.round_approx_eq_windingNumber htr
  rw [hround (windApprox P) (happrox P htr), hwn, round_intCast]

/-- Unconditional indicator correctness of `inRSApprox` on counterclockwise curves. -/
theorem inRSApprox_eq_ite_of_jordanSign_eq_one (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) {windApprox : ℂ → ℝ}
    (happrox : ∀ P, P ∉ c.trace → |windApprox P - c.windingNumber P| < 1 / 2) (P : ℂ)
    [Decidable (P ∈ c.domain)] :
    inRSApprox c windApprox P = if P ∈ c.domain then 1 else 0 := by
  rw [inRSApprox_eq_inRS c happrox P, inRS_eq_ite_of_jordanSign_eq_one c hpos P]

/-! ### 2. Point-Cloud Algorithms `inRS1` and `inRS2` -/

/-- Point-outer batch algorithm `inRS1` evaluating `inRS c` across a point list `S`. -/
def inRS1 (c : RationalSplineCurve) (S : List ℂ) : List ℕ := S.map (inRS c)
/-- Definitional formula for `inRS1`. -/
theorem inRS1_def (c : RationalSplineCurve) (S : List ℂ) : inRS1 c S = S.map (inRS c) := by rfl
/-- `inRS1 c S` preserves the length of `S`. -/
@[simp, grind =] theorem length_inRS1 (c : RationalSplineCurve) (S : List ℂ) :
    (inRS1 c S).length = S.length := by rw [inRS1_def, List.length_map]

/-- Elementwise indicator identity for `inRS1` on counterclockwise curves. -/
theorem getElem_inRS1_eq_ite_of_jordanSign_eq_one (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) (S : List ℂ)
    {k : ℕ} (hk : k < S.length) [Decidable (S[k] ∈ c.domain)] :
    (inRS1 c S)[k]'(by rw [length_inRS1]; exact hk) = if S[k] ∈ c.domain then 1 else 0 := by
  simp only [inRS1_def, List.getElem_map]; exact inRS_eq_ite_of_jordanSign_eq_one c hpos S[k]

/-- Box-outer sorted-slice `inRS2` core evaluated on a pre-sorted array `pts : Array ℂ` and box
list `boxes`. -/
def inRS2Sorted (c : RationalSplineCurve) (boxes : List MonotoneBox) (pts : Array ℂ) : Array ℕ :=
  Array.ofFn fun k : Fin pts.size ↦
    let P := pts[k]
    if P ∉ c.globalBoxRect then 0
    else if P.re ∉ c.vertCritAbscissas then
      let cands := sortedBoxCandidates MonotoneBox.a MonotoneBox.b MonotoneBox.c boxes pts k
      let hits := vertCrossPointsOfBoxes cands P
      if P ∈ hits then 0 else hits.card % 2
    else if P.im ∉ c.horizCritOrdinates then
      let hhits := horizCrossPointsOfBoxes boxes P
      if P ∈ hhits then 0 else hhits.card % 2
    else if P ∈ c.trace then 0
    else (round (c.windingNumber P)).toNat

/-- Definitional formula for `inRS2Sorted`. -/
theorem inRS2Sorted_def (c : RationalSplineCurve) (boxes : List MonotoneBox) (pts : Array ℂ) :
    inRS2Sorted c boxes pts =
      Array.ofFn fun k : Fin pts.size ↦
        let P := pts[k]
        if P ∉ c.globalBoxRect then 0
        else if P.re ∉ c.vertCritAbscissas then
          let cands := sortedBoxCandidates MonotoneBox.a MonotoneBox.b MonotoneBox.c boxes pts k
          let hits := vertCrossPointsOfBoxes cands P
          if P ∈ hits then 0 else hits.card % 2
        else if P.im ∉ c.horizCritOrdinates then
          let hhits := horizCrossPointsOfBoxes boxes P
          if P ∈ hhits then 0 else hhits.card % 2
        else if P ∈ c.trace then 0
        else (round (c.windingNumber P)).toNat := by rfl

/-- `inRS2Sorted c boxes pts` has size `pts.size`. -/
@[simp, grind =] theorem inRS2Sorted_size (c : RationalSplineCurve) (boxes : List MonotoneBox)
    (pts : Array ℂ) : (inRS2Sorted c boxes pts).size = pts.size := by
  rw [inRS2Sorted_def, Array.size_ofFn]

/-- Filtering `boxes` via `sortedBoxCandidates` preserves all downward vertical crossing points
for every point of an `x`-sorted array `pts`. -/
theorem vertCrossPointsOfBoxes_sortedBoxCandidates (boxes : List MonotoneBox) {pts : Array ℂ}
    (hsorted : ∀ i j (hi : i < pts.size) (hj : j < pts.size), i ≤ j → pts[i].re ≤ pts[j].re)
    (k : Fin pts.size) :
    vertCrossPointsOfBoxes
        (sortedBoxCandidates MonotoneBox.a MonotoneBox.b MonotoneBox.c boxes pts k) pts[k] =
      vertCrossPointsOfBoxes boxes pts[k] := by
  ext q; rw [mem_vertCrossPointsOfBoxes_iff, mem_vertCrossPointsOfBoxes_iff]; constructor
  · rintro ⟨B, hBc, hq⟩
    exact ⟨B, ((mem_sortedBoxCandidates_iff _ _ _ boxes hsorted k B).mp hBc).1, hq⟩
  · rintro ⟨B, hB, hq⟩
    have hmeet : B.meetsDownwardRayBox pts[k] := by
      by_contra hnot; rw [B.downwardHitPoint?_def, dite_eq_right hnot] at hq; simp at hq
    have hre := (B.meetsDownwardRayBox_iff pts[k]).mp hmeet
    exact ⟨B, (mem_sortedBoxCandidates_iff _ _ _ boxes hsorted k B).mpr
      ⟨hB, hre.1, hre.2.1, hre.2.2⟩, hq⟩

private lemma inRS2Sorted_getElem_eq_aux (c : RationalSplineCurve) (boxes : List MonotoneBox)
    {pts : Array ℂ}
    (hsorted : ∀ i j (hi : i < pts.size) (hj : j < pts.size), i ≤ j → pts[i].re ≤ pts[j].re)
    (k : Fin pts.size)
    (hv : pts[k].re ∉ c.vertCritAbscissas →
      vertCrossPointsOfBoxes boxes pts[k] = c.vertCrossPoints pts[k])
    (hh : pts[k].re ∈ c.vertCritAbscissas → pts[k].im ∉ c.horizCritOrdinates →
      horizCrossPointsOfBoxes boxes pts[k] = c.horizCrossPoints pts[k]) :
    (inRS2Sorted c boxes pts)[k.val]'(by rw [inRS2Sorted_size]; exact k.isLt) =
      inRS c pts[k] := by
  simp only [inRS2Sorted_def, Array.getElem_ofFn, Fin.eta]; rw [inRS_def]
  by_cases hbox : pts[k] ∉ c.globalBoxRect
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbox h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hbox h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbox),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hbox)]
    by_cases hvc : pts[k].re ∉ c.vertCritAbscissas
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvc h), ite_eq_left_iff.mpr (fun h ↦ absurd hvc h),
        vertCrossPointsOfBoxes_sortedBoxCandidates _ hsorted k, hv hvc, c.cross_def]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvc),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hvc)]
      by_cases hhc : pts[k].im ∉ c.horizCritOrdinates
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hhc h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hhc h), hh (not_not.mp hvc) hhc, c.horizCross_def]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hhc),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hhc)]

/-- Exact pointwise equivalence of `inRS2Sorted` with `inRS` over any monotone-box refinement
`c.monotoneBoxes.flatMap ref` on any `x`-sorted point cloud. -/
theorem inRS2Sorted_refinement_getElem_eq_inRS (c : RationalSplineCurve)
    (ref : MonotoneBox → List MonotoneBox)
    (href : ∀ B ∈ c.monotoneBoxes, B.IsRefinement (ref B)) {pts : Array ℂ}
    (hsorted : ∀ i j (hi : i < pts.size) (hj : j < pts.size), i ≤ j → pts[i].re ≤ pts[j].re)
    (k : Fin pts.size) :
    (inRS2Sorted c (c.monotoneBoxes.flatMap ref) pts)[k.val]'(by
        rw [inRS2Sorted_size]; exact k.isLt) = inRS c pts[k] :=
  inRS2Sorted_getElem_eq_aux c (c.monotoneBoxes.flatMap ref) hsorted k
    (fun hvc ↦ c.vertCrossPointsOfBoxes_refinement ref href hvc)
    (fun _ hhc ↦ c.horizCrossPointsOfBoxes_refinement ref href hhc)

/-- Exact pointwise equivalence of `inRS2Sorted` with `inRS` on `c.monotoneBoxes` for any
`x`-sorted point cloud. -/
theorem inRS2Sorted_getElem_eq_inRS (c : RationalSplineCurve) {pts : Array ℂ}
    (hsorted : ∀ i j (hi : i < pts.size) (hj : j < pts.size), i ≤ j → pts[i].re ≤ pts[j].re)
    (k : Fin pts.size) :
    (inRS2Sorted c c.monotoneBoxes pts)[k.val]'(by
        rw [inRS2Sorted_size]; exact k.isLt) = inRS c pts[k] :=
  inRS2Sorted_getElem_eq_aux c c.monotoneBoxes hsorted k
    (fun _ ↦ (c.vertCrossPoints_def _).symm) (fun _ _ ↦ (c.horizCrossPoints_def _).symm)

/-- Sorted point-cloud algorithm `inRS2` sorting `S` by real part and running `inRS2Sorted` over
`c.monotoneBoxes`. -/
def inRS2 (c : RationalSplineCurve) (S : List ℂ) : Array ℕ :=
  inRS2Sorted c c.monotoneBoxes (sortPointsByRe S)
/-- Definitional formula for `inRS2`. -/
theorem inRS2_def (c : RationalSplineCurve) (S : List ℂ) :
    inRS2 c S = inRS2Sorted c c.monotoneBoxes (sortPointsByRe S) := by rfl
/-- `inRS2 c S` has array size equal to `S.length`. -/
@[simp, grind =] theorem inRS2_size (c : RationalSplineCurve) (S : List ℂ) :
    (inRS2 c S).size = S.length := by rw [inRS2_def, inRS2Sorted_size, sortPointsByRe_size]

/-- Elementwise indicator identity for `inRS2` on counterclockwise curves. -/
theorem inRS2_getElem_eq_ite_of_jordanSign_eq_one (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) (S : List ℂ)
    (k : Fin (inRS2 c S).size)
    [Decidable ((sortPointsByRe S)[k.val]'(by
      rw [sortPointsByRe_size, ← inRS2_size c S]; exact k.isLt) ∈ c.domain)] :
    (inRS2 c S)[k] =
      if (sortPointsByRe S)[k.val]'(by
          rw [sortPointsByRe_size, ← inRS2_size c S]; exact k.isLt) ∈ c.domain
      then 1 else 0 := by
  let k' : Fin (sortPointsByRe S).size :=
    ⟨k.val, by rw [sortPointsByRe_size, ← inRS2_size c S]; exact k.isLt⟩
  change (inRS2 c S)[k.val] = _; simp only [inRS2_def]
  rw [inRS2Sorted_getElem_eq_inRS c (sortPointsByRe_re_mono S) k']
  exact inRS_eq_ite_of_jordanSign_eq_one c hpos _

/-- Permutation equivalence `(inRS2 c S).toList.Perm (inRS1 c S)` showing that `inRS2` computes
the exact same indicator values as `inRS1` in `x`-sorted order. -/
theorem inRS2_toList_perm_inRS1 (c : RationalSplineCurve) (S : List ℂ) :
    (inRS2 c S).toList.Perm (inRS1 c S) := by
  have hlist : (inRS2 c S).toList = (sortPointsByRe S).toList.map (inRS c) := by
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    have hi_size : i < (sortPointsByRe S).size := by simpa [Array.length_toList] using hi₁
    simp only [Array.getElem_toList, List.getElem_map, inRS2_def]
    exact inRS2Sorted_getElem_eq_inRS c (sortPointsByRe_re_mono S) ⟨i, hi_size⟩
  rw [hlist, inRS1_def]; exact (sortPointsByRe_toList_perm S).map (inRS c)

/-- Complexity summary for `inRS2` on a nonempty point cloud `S` and monotone-box list `boxes`:
binary-search comparison bound `2 * boxes.length * Nat.clog 2 (S.length + 1)`, total in-box
root-solve count `S.length * meanInBoxCount`, and mean box-membership upper bound
`boxes.length`. -/
theorem inRS2_complexity_summary (boxes : List MonotoneBox) {S : List ℂ} (hS : S ≠ []) :
    totalBinarySearchSteps boxes.length (sortPointsByRe S).size ≤
        2 * boxes.length * Nat.clog 2 (S.length + 1) ∧
      (((sortPointsByRe S).toList.map
          (inBoxCount MonotoneBox.a MonotoneBox.b MonotoneBox.c MonotoneBox.d boxes)).sum : ℝ) =
        (S.length : ℝ) *
          meanInBoxCount MonotoneBox.a MonotoneBox.b MonotoneBox.c MonotoneBox.d boxes S ∧
      meanInBoxCount MonotoneBox.a MonotoneBox.b MonotoneBox.c MonotoneBox.d boxes S ≤
        (boxes.length : ℝ) := by
  have hlen : (sortPointsByRe S).toList.length = S.length := by simp
  have hne : (sortPointsByRe S).toList ≠ [] := fun hnil ↦
    hS (List.eq_nil_of_length_eq_zero (by simpa [hnil] using hlen.symm))
  refine ⟨?_, ?_, meanInBoxCount_le_length _ _ _ _ boxes S⟩
  · rw [totalBinarySearchSteps_def, sortPointsByRe_size]
    exact totalBinarySearchSteps_le boxes.length S.length
  · rw [sum_inBoxCount_eq_mul_meanInBoxCount _ _ _ _ boxes hne, Array.length_toList,
      sortPointsByRe_size, meanInBoxCount_sortPointsByRe]

/-! ### 3. Concrete Non-Vacuity and Branch Witnesses -/

private lemma quarterArc_t0 (k : ℕ) (rot : ℂ) : (quarterArcSpan k rot 1).t0 = (k : ℝ) :=
  (quarterArcSpan_def k rot 1).1
private lemma quarterArc_t1 (k : ℕ) (rot : ℂ) : (quarterArcSpan k rot 1).t1 = (k + 1 : ℝ) :=
  (quarterArcSpan_def k rot 1).2.1
private lemma quarterArc_wx (k : ℕ) (rot : ℂ) (t : ℝ) :
    (quarterArcSpan k rot 1).wronskianX.eval t =
      -4 * rot.re * (t - k) - 2 * rot.im * (1 - (t - k) ^ 2) := by
  obtain ⟨_, _, _, _, hu, hv, _, _⟩ := quarterArcSpan_def k rot 1; rw [mul_one] at hu
  rw [RationalSplineSpan.wronskianX_def, hu, hv]
  simp [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow]; ring
private lemma quarterArc_wy (k : ℕ) (rot : ℂ) (t : ℝ) :
    (quarterArcSpan k rot 1).wronskianY.eval t =
      -4 * rot.im * (t - k) + 2 * rot.re * (1 - (t - k) ^ 2) := by
  obtain ⟨_, _, _, _, _, _, hw, hz⟩ := quarterArcSpan_def k rot 1; rw [mul_one] at hw
  rw [RationalSplineSpan.wronskianY_def, hw, hz]
  simp [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow]; ring
private lemma quarterArc_alpha (k : ℕ) (rot : ℂ) (t : ℝ) :
    (quarterArcSpan k rot 1).alpha t =
      (rot.re * (1 - (t - k) ^ 2) - rot.im * (2 * (t - k))) / (1 + (t - k) ^ 2) := by
  obtain ⟨_, _, _, _, hu, hv, _, _⟩ := quarterArcSpan_def k rot 1; rw [mul_one] at hu
  rw [RationalSplineSpan.alpha_def, hu, hv]; simp; ring
private lemma quarterArc_beta (k : ℕ) (rot : ℂ) (t : ℝ) :
    (quarterArcSpan k rot 1).beta t =
      (rot.im * (1 - (t - k) ^ 2) + rot.re * (2 * (t - k))) / (1 + (t - k) ^ 2) := by
  obtain ⟨_, _, _, _, _, _, hw, hz⟩ := quarterArcSpan_def k rot 1; rw [mul_one] at hw
  rw [RationalSplineSpan.beta_def, hw, hz]; simp

private def unitCircleRot : ℕ → ℂ
  | 0 => 1 | 1 => (1 : ℝ) • Complex.I | 2 => -1 | _ => (-(1 : ℝ)) • Complex.I
private lemma unitCircleRot_norm {m : ℕ} :
    (unitCircleRot m).re ^ 2 + (unitCircleRot m).im ^ 2 = 1 := by
  rcases m with _ | _ | _ | _ <;> simp [unitCircleRot]
private lemma unitCircleNurbsCurve_allSpans_len : unitCircleNurbsCurve.allSpans.length = 4 := by
  rw [unitCircleNurbsCurve_allSpans, circleSpans_def]; rfl
private lemma unitCircle_span (m : ℕ) (hm : m < unitCircleNurbsCurve.allSpans.length) :
    unitCircleNurbsCurve.allSpans[m] = quarterArcSpan m (unitCircleRot m) 1 := by
  have hm4 : m < 4 := unitCircleNurbsCurve_allSpans_len ▸ hm
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
    simp [unitCircleNurbsCurve_allSpans, circleSpans_def, unitCircleRot]

/-- The global bounding box of `unitCircleNurbsCurve` equals `[-1, 1] ×ℂ [-1, 1]`. -/
theorem unitCircleNurbsCurve_globalBoxRect :
    unitCircleNurbsCurve.globalBoxRect = Set.Icc (-1 : ℝ) 1 ×ℂ Set.Icc (-1 : ℝ) 1 := by
  refine Set.Subset.antisymm (unitCircleNurbsCurve.globalBoxRect_subset_reProdIm ?_) ?_
  · intro z hz
    rw [unitCircleNurbsCurve_trace, Metric.mem_sphere, dist_zero_right] at hz
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hz
      rw [Complex.sq_norm, Complex.normSq_apply] at h; simpa [sq] using h
    rw [Complex.mem_reProdIm]
    exact ⟨⟨by nlinarith [sq_nonneg z.im], by nlinarith [sq_nonneg z.im]⟩,
      ⟨by nlinarith [sq_nonneg z.re], by nlinarith [sq_nonneg z.re]⟩⟩
  · have hmem : ∀ z : ℂ, z ∈ Metric.sphere (0 : ℂ) 1 → z ∈ unitCircleNurbsCurve.globalBoxRect :=
      fun z hz ↦ unitCircleNurbsCurve.trace_subset_globalBoxRect (unitCircleNurbsCurve_trace ▸ hz)
    have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) 1, unitCircleNurbsCurve.xMin ≤ z.re ∧
        z.re ≤ unitCircleNurbsCurve.xMax ∧ unitCircleNurbsCurve.yMin ≤ z.im ∧
        z.im ≤ unitCircleNurbsCurve.yMax := fun z hz ↦ by
      have h := hmem z hz; rw [unitCircleNurbsCurve.globalBoxRect_def, Complex.mem_reProdIm] at h
      exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
    intro z hz; rw [Complex.mem_reProdIm] at hz
    rw [unitCircleNurbsCurve.globalBoxRect_def, Complex.mem_reProdIm]
    exact ⟨⟨(hpt (-1) (by simp)).1.trans (by simpa using hz.1.1),
        hz.1.2.trans (by simpa using (hpt 1 (by simp)).2.1)⟩,
      ⟨(hpt (-Complex.I) (by simp)).2.2.1.trans (by simpa using hz.2.1),
        hz.2.2.trans (by simpa using (hpt Complex.I (by simp)).2.2.2)⟩⟩

/-- `1` is a critical abscissa of `unitCircleNurbsCurve` (`x`-turning seam at `t = 0`). -/
theorem one_mem_unitCircleNurbsCurve_vertCritAbscissas :
    (1 : ℝ) ∈ unitCircleNurbsCurve.vertCritAbscissas := by
  have ha1 : (quarterArcSpan 0 1 1).alpha 0 = 1 := by simp [quarterArc_alpha]
  have hw0 : (quarterArcSpan 0 1 1).wronskianX.eval 0 = 0 := by simp [quarterArc_wx]
  rw [unitCircleNurbsCurve.vertCritAbscissas_def]
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨⟨0, by rw [unitCircleNurbsCurve_allSpans_len]; decide⟩, Finset.mem_univ _, ?_⟩)
  rw [Fin.getElem_fin, unitCircle_span 0 (by rw [unitCircleNurbsCurve_allSpans_len]; decide)]
  simp only [unitCircleRot]
  have hmem := RationalSplineSpan.alpha_mem_vertCritAbscissas_of_eval_eq_zero
    ⟨quarterArc_t0 0 1 ▸ by norm_num, quarterArc_t1 0 1 ▸ by norm_num⟩ hw0
  rwa [ha1] at hmem

/-- `1` is a critical ordinate of `unitCircleNurbsCurve` (`y`-turning seam at `t = 1`). -/
theorem one_mem_unitCircleNurbsCurve_horizCritOrdinates :
    (1 : ℝ) ∈ unitCircleNurbsCurve.horizCritOrdinates := by
  have hb1 : (quarterArcSpan 0 1 1).beta 1 = 1 := by rw [quarterArc_beta]; norm_num
  have hw0 : (quarterArcSpan 0 1 1).wronskianY.eval 1 = 0 := by rw [quarterArc_wy]; norm_num
  rw [unitCircleNurbsCurve.horizCritOrdinates_def]
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨⟨0, by rw [unitCircleNurbsCurve_allSpans_len]; decide⟩, Finset.mem_univ _, ?_⟩)
  rw [Fin.getElem_fin, unitCircle_span 0 (by rw [unitCircleNurbsCurve_allSpans_len]; decide)]
  simp only [unitCircleRot]
  have hmem := RationalSplineSpan.beta_mem_horizCritOrdinates_of_eval_eq_zero
    ⟨quarterArc_t0 0 1 ▸ by norm_num, quarterArc_t1 0 1 ▸ by norm_num⟩ hw0
  rwa [hb1] at hmem

private lemma quarterArc_crit_aux {W : Polynomial ℝ} {f : ℝ → ℝ} {t0 t1 val : ℝ}
    {S : Finset ℝ}
    (hS : S = if W = 0 then {f t0}
      else (W.roots.toFinset.filter (fun t ↦ t0 ≤ t ∧ t ≤ t1)).image f)
    (hx : val ∈ S) : ∃ t : ℝ, W.eval t = 0 ∧ f t = val := by
  rw [hS] at hx
  by_cases h0 : W = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)] at hx
    exact ⟨t0, by simp [h0], (Finset.mem_singleton.mp hx).symm⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)] at hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots h0,
      Polynomial.IsRoot] at ht
    exact ⟨t, ht.1, rfl⟩

private lemma quarterArcSpan_crit_eq_pm_one (k : ℕ) (rot : ℂ)
    (hrot : rot.re ^ 2 + rot.im ^ 2 = 1) {x : ℝ}
    (h : x ∈ (quarterArcSpan k rot 1).vertCritAbscissas ∨
      x ∈ (quarterArcSpan k rot 1).horizCritOrdinates) : x = -1 ∨ x = 1 := by
  have hsq : ∃ t : ℝ, x ^ 2 * (1 + (t - (k : ℝ)) ^ 2) ^ 2 = (1 + (t - k) ^ 2) ^ 2 := by
    rcases h with hx | hy
    · obtain ⟨t, hw, ha⟩ := quarterArc_crit_aux
        (RationalSplineSpan.vertCritAbscissas_def _) hx
      rw [quarterArc_wx] at hw; rw [quarterArc_alpha] at ha
      have hden : 1 + (t - (k : ℝ)) ^ 2 ≠ 0 := by positivity
      have hid : (rot.re * (1 - (t - k) ^ 2) - rot.im * (2 * (t - k))) ^ 2 +
          (-2 * rot.re * (t - k) - rot.im * (1 - (t - k) ^ 2)) ^ 2 =
          (rot.re ^ 2 + rot.im ^ 2) * (1 + (t - k) ^ 2) ^ 2 := by ring
      rw [(div_eq_iff hden).mp ha,
        show (-2 * rot.re * (t - k) - rot.im * (1 - (t - k) ^ 2)) =
          (-4 * rot.re * (t - k) - 2 * rot.im * (1 - (t - k) ^ 2)) / 2 by ring, hw,
        zero_div, hrot, one_mul] at hid
      exact ⟨t, by linear_combination hid⟩
    · obtain ⟨t, hw, hb⟩ := quarterArc_crit_aux
        (RationalSplineSpan.horizCritOrdinates_def _) hy
      rw [quarterArc_wy] at hw; rw [quarterArc_beta] at hb
      have hden : 1 + (t - (k : ℝ)) ^ 2 ≠ 0 := by positivity
      have hid : (rot.im * (1 - (t - k) ^ 2) + rot.re * (2 * (t - k))) ^ 2 +
          (-2 * rot.im * (t - k) + rot.re * (1 - (t - k) ^ 2)) ^ 2 =
          (rot.re ^ 2 + rot.im ^ 2) * (1 + (t - k) ^ 2) ^ 2 := by ring
      rw [(div_eq_iff hden).mp hb,
        show (-2 * rot.im * (t - k) + rot.re * (1 - (t - k) ^ 2)) =
          (-4 * rot.im * (t - k) + 2 * rot.re * (1 - (t - k) ^ 2)) / 2 by ring, hw,
        zero_div, hrot, one_mul] at hid
      exact ⟨t, by linear_combination hid⟩
  obtain ⟨t, ht⟩ := hsq
  have hden : (1 + (t - (k : ℝ)) ^ 2) ^ 2 ≠ 0 := by positivity
  exact (sq_eq_one_iff.mp (mul_right_cancel₀ hden (by linear_combination ht))).symm

private lemma unitCircle_eval_span_re (m : ℕ) (hm : m < unitCircleNurbsCurve.allSpans.length) :
    (unitCircleNurbsCurve.eval unitCircleNurbsCurve.allSpans[m].t0).re =
      (unitCircleRot m).re := by
  rw [unitCircleNurbsCurve.eval_eq_span_eval hm ⟨le_rfl, unitCircleNurbsCurve.allSpans[m].ht.le⟩,
    unitCircle_span m hm, RationalSplineSpan.eval_re, quarterArc_t0, quarterArc_alpha]; simp
private lemma unitCircle_eval_span_im (m : ℕ) (hm : m < unitCircleNurbsCurve.allSpans.length) :
    (unitCircleNurbsCurve.eval unitCircleNurbsCurve.allSpans[m].t0).im =
      (unitCircleRot m).im := by
  rw [unitCircleNurbsCurve.eval_eq_span_eval hm ⟨le_rfl, unitCircleNurbsCurve.allSpans[m].ht.le⟩,
    unitCircle_span m hm, RationalSplineSpan.eval_im, quarterArc_t0, quarterArc_beta]; simp

/-- `0` is not a critical abscissa of `unitCircleNurbsCurve`. -/
theorem zero_notMem_unitCircleNurbsCurve_vertCritAbscissas :
    (0 : ℝ) ∉ unitCircleNurbsCurve.vertCritAbscissas := by
  have hsub : ∀ x ∈ unitCircleNurbsCurve.vertCritAbscissas, x = -1 ∨ x = 1 := by
    intro x hx; have hlen := unitCircleNurbsCurve_allSpans_len
    rw [unitCircleNurbsCurve.vertCritAbscissas_def,
      unitCircleNurbsCurve.vertSeamCritAbscissas_def] at hx
    rcases Finset.mem_union.mp hx with hbi | hseam
    · obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hbi
      exact quarterArcSpan_crit_eq_pm_one j.val (unitCircleRot j.val) unitCircleRot_norm
        (Or.inl ((unitCircle_span j.val j.isLt) ▸ hxj))
    · rcases Finset.mem_union.mp hseam with himg | hwrap
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp himg
        have hj' : j.val < 3 := by omega
        have hflt := (Finset.mem_filter.mp hj).2
        rw [unitCircle_span j.val (by omega), unitCircle_span (j.val + 1) (by omega),
          quarterArc_t1, quarterArc_t0, quarterArc_wx, quarterArc_wx] at hflt
        rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with h0 | h1 | h2
        · simp [h0, unitCircleRot] at hflt; norm_num at hflt
        · left; rw [unitCircle_eval_span_re _ (by omega)]; simp [h1, unitCircleRot]
        · simp [h2, unitCircleRot] at hflt; norm_num at hflt
      · split_ifs at hwrap
        · right; rw [Finset.mem_singleton.mp hwrap, ← unitCircleNurbsCurve.allSpans_head_t0,
            List.head_eq_getElem, unitCircle_eval_span_re _ (by omega)]; simp [unitCircleRot]
        · simp at hwrap
  intro h; rcases hsub 0 h with h | h <;> norm_num at h

/-- `1 / 2` is not a critical ordinate of `unitCircleNurbsCurve`. -/
theorem half_notMem_unitCircleNurbsCurve_horizCritOrdinates :
    (1 / 2 : ℝ) ∉ unitCircleNurbsCurve.horizCritOrdinates := by
  have hsub : ∀ y ∈ unitCircleNurbsCurve.horizCritOrdinates, y = -1 ∨ y = 1 := by
    intro y hy; have hlen := unitCircleNurbsCurve_allSpans_len
    rw [unitCircleNurbsCurve.horizCritOrdinates_def,
      unitCircleNurbsCurve.horizSeamCritOrdinates_def] at hy
    rcases Finset.mem_union.mp hy with hbi | hseam
    · obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hbi
      exact quarterArcSpan_crit_eq_pm_one j.val (unitCircleRot j.val) unitCircleRot_norm
        (Or.inr ((unitCircle_span j.val j.isLt) ▸ hyj))
    · rcases Finset.mem_union.mp hseam with himg | hwrap
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp himg
        have hj' : j.val < 3 := by omega
        have hflt := (Finset.mem_filter.mp hj).2
        rw [unitCircle_span j.val (by omega), unitCircle_span (j.val + 1) (by omega),
          quarterArc_t1, quarterArc_t0, quarterArc_wy, quarterArc_wy] at hflt
        rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with h0 | h1 | h2
        · right; rw [unitCircle_eval_span_im _ (by omega)]; simp [h0, unitCircleRot]
        · simp [h1, unitCircleRot] at hflt; norm_num at hflt
        · left; rw [unitCircle_eval_span_im _ (by omega)]; simp [h2, unitCircleRot]
      · split_ifs at hwrap with hprod
        · rw [List.getLast_eq_getElem, List.head_eq_getElem, unitCircle_span _ (by omega),
            unitCircle_span 0 (by omega), unitCircleNurbsCurve_tMax, unitCircleNurbsCurve_tMin,
            quarterArc_wy, quarterArc_wy, hlen] at hprod
          simp [unitCircleRot] at hprod; norm_num at hprod
        · simp at hwrap
  intro h; rcases hsub (1 / 2) h with h | h <;> norm_num at h

/-- Witness 1 (branch `(iii)`): `P = 3` lies outside `unitCircleNurbsCurve.globalBoxRect`, so the
bounding-box filter immediately yields `inRS unitCircleNurbsCurve 3 = 0` and
`locatePoint unitCircleNurbsCurve 3 = .exterior`. -/
theorem unitCircleNurbsCurve_branch_iii_witness :
    (3 : ℂ) ∉ unitCircleNurbsCurve.globalBoxRect ∧
      inRS unitCircleNurbsCurve 3 = 0 ∧ locatePoint unitCircleNurbsCurve 3 = .exterior := by
  have hnot : (3 : ℂ) ∉ unitCircleNurbsCurve.globalBoxRect := by
    rw [unitCircleNurbsCurve_globalBoxRect, Complex.mem_reProdIm]; simp
  refine ⟨hnot, inRS_eq_zero_of_notMem_globalBoxRect _ hnot, ?_⟩
  rw [locatePoint_def, ite_eq_left_iff.mpr (fun h ↦ absurd hnot h)]

/-- Witness 2 (branch `(vi)`): generic vertical ray on `unitCircleNurbsCurve` at interior `0`,
boundary `-I`, and exterior `2 * I`. -/
theorem unitCircleNurbsCurve_branch_vi_witness :
    (0 : ℂ) ∈ unitCircleNurbsCurve.globalBoxRect ∧
      (0 : ℝ) ∉ unitCircleNurbsCurve.vertCritAbscissas ∧
      unitCircleNurbsCurve.cross 0 = 1 ∧ inRS unitCircleNurbsCurve 0 = 1 ∧
      locatePoint unitCircleNurbsCurve (-Complex.I) = .boundary ∧
      inRS unitCircleNurbsCurve (-Complex.I) = 0 ∧
      inRS unitCircleNurbsCurve ((2 : ℂ) * Complex.I) = 0 := by
  have hbox0 : (0 : ℂ) ∈ unitCircleNurbsCurve.globalBoxRect := by
    rw [unitCircleNurbsCurve_globalBoxRect, Complex.mem_reProdIm]; simp
  have hcrit0 := zero_notMem_unitCircleNurbsCurve_vertCritAbscissas
  have hpts0 : unitCircleNurbsCurve.vertCrossPoints 0 = {-Complex.I} := by
    ext q
    rw [unitCircleNurbsCurve.mem_vertCrossPoints_iff hcrit0, unitCircleNurbsCurve_trace,
      Metric.mem_sphere, dist_zero_right, Finset.mem_singleton]
    refine ⟨fun ⟨hq1, hre, him⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    simp only [Complex.zero_re, Complex.zero_im] at hre him
    have hsq : q.re ^ 2 + q.im ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hq1
      rw [Complex.sq_norm, Complex.normSq_apply] at h; simpa [sq] using h
    rw [hre] at hsq; exact Complex.ext (by simp [hre]) (by simp [show q.im = -1 by nlinarith])
  refine ⟨hbox0, hcrit0, by rw [unitCircleNurbsCurve.cross_def, hpts0, Finset.card_singleton], ?_,
      ?_, ?_, ?_⟩
  · rw [inRS_eq_one_iff_mem_domain _ jordanSign_unitCircleNurbsCurve, unitCircleNurbsCurve_domain]
    simp
  · rw [locatePoint_eq_boundary_iff _ jordanSign_unitCircleNurbsCurve, unitCircleNurbsCurve_trace]
    simp
  · rw [inRS_eq_zero_iff_notMem_domain _ jordanSign_unitCircleNurbsCurve,
      unitCircleNurbsCurve_domain]; simp
  · rw [inRS_eq_zero_iff_notMem_domain _ jordanSign_unitCircleNurbsCurve,
      unitCircleNurbsCurve_domain]; norm_num [Metric.mem_ball, dist_zero_right]

/-- Witness 2b (branch `(vi)` on polygonal spline): `0` takes the non-critical vertical ray
branch on `unitDiamondCurve` and evaluates `inRS unitDiamondCurve 0 = 1`. -/
theorem unitDiamondCurve_zero_witness :
    (0 : ℂ) ∈ unitDiamondCurve.globalBoxRect ∧
      (0 : ℝ) ∉ unitDiamondCurve.vertCritAbscissas ∧
      inRS unitDiamondCurve 0 = 1 := by
  have hbox : (0 : ℂ) ∈ unitDiamondCurve.globalBoxRect :=
    unitDiamondCurve.filledHull_subset_globalBoxRect (unitDiamondCurve.domain_def ▸
      zero_mem_unitDiamondCurve_domain).1
  have hcrit : (0 : ℝ) ∉ unitDiamondCurve.vertCritAbscissas := by
    obtain ⟨hlen, h0, h1, h2, h3⟩ := diamondSpans_components
    have hlen' : unitDiamondCurve.allSpans.length = 4 := by
      rw [unitDiamondCurve_allSpans]; exact hlen
    have hc : ∀ (m : ℕ) (hm : m < 4), unitDiamondCurve.allSpans[m]'(hlen' ▸ hm) =
        diamondSpans[m]'(hlen ▸ hm) := fun m hm ↦ by simp [unitDiamondCurve_allSpans]
    have hwx : ∀ (m : ℕ) (hm : m < unitDiamondCurve.allSpans.length),
        unitDiamondCurve.allSpans[m].wronskianX = if m < 2 then -1 else 1 := fun m hm ↦ by
      have hm4 : m < 4 := hlen' ▸ hm
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
      · rw [hc 0 (by decide), RationalSplineSpan.wronskianX_def, h0.2.2.1, h0.2.2.2.1]; simp
      · rw [hc 1 (by decide), RationalSplineSpan.wronskianX_def, h1.2.2.1, h1.2.2.2.1]; simp
      · rw [hc 2 (by decide), RationalSplineSpan.wronskianX_def, h2.2.2.1, h2.2.2.2.1]; simp
      · rw [hc 3 (by decide), RationalSplineSpan.wronskianX_def, h3.2.2.1, h3.2.2.2.1]; simp
    intro hmem
    rw [unitDiamondCurve.vertCritAbscissas_def,
      unitDiamondCurve.vertSeamCritAbscissas_def] at hmem
    rcases Finset.mem_union.mp hmem with hbi | hseam
    · obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hbi
      have hwxj := hwx j.val j.isLt
      have hne : unitDiamondCurve.allSpans[j].wronskianX ≠ 0 := by
        rw [Fin.getElem_fin, hwxj]; split_ifs <;> norm_num
      rw [RationalSplineSpan.vertCritAbscissas_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hxj
      obtain ⟨t, ht, _⟩ := Finset.mem_image.mp hxj
      rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot] at ht
      simp only [Fin.getElem_fin] at ht; rw [hwxj] at ht; split_ifs at ht <;> norm_num at ht
    · rcases Finset.mem_union.mp hseam with himg | hwrap
      · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp himg
        have hj' : j.val < 3 := by omega
        have hflt := (Finset.mem_filter.mp hj).2
        rw [hwx j.val (by omega), hwx (j.val + 1) (by omega)] at hflt
        rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with h0j | h1j | h2j
        · simp [h0j] at hflt; norm_num at hflt
        · have hidx2 : unitDiamondCurve.allSpans[j.val + 1]'(by omega) =
              unitDiamondCurve.allSpans[2]'(by omega) := by congr 1; omega
          rw [hidx2, unitDiamondCurve.eval_eq_span_eval (by omega)
            ⟨le_rfl, (unitDiamondCurve.allSpans[2]'(by omega)).ht.le⟩,
            hc 2 (by decide), RationalSplineSpan.eval_re, RationalSplineSpan.alpha_def,
            h2.1, h2.2.2.1, h2.2.2.2.1] at heq; norm_num at heq
        · simp [h2j] at hflt; norm_num at hflt
      · split_ifs at hwrap
        · have hev0 : unitDiamondCurve.eval unitDiamondCurve.tMin = 1 := by
            rw [unitDiamondCurve_tMin, unitDiamondCurve.eval_eq_span_eval (j := 0) (by omega)
              ⟨by rw [hc 0 (by decide), h0.1], by rw [hc 0 (by decide), h0.2.1]; norm_num⟩,
              hc 0 (by decide), RationalSplineSpan.eval_def, RationalSplineSpan.alpha_def,
              RationalSplineSpan.beta_def, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2]
            norm_num
          have hmem0 := Finset.mem_singleton.mp hwrap; rw [hev0] at hmem0; norm_num at hmem0
        · simp at hwrap
  have htr : (0 : ℂ) ∉ unitDiamondCurve.trace := by
    rw [mem_unitDiamondCurve_trace_iff]; norm_num
  have hcrit' : (0 : ℂ).re ∉ unitDiamondCurve.vertCritAbscissas := by simpa using hcrit
  refine ⟨hbox, hcrit, ?_⟩
  rw [inRS_def, ite_eq_right_iff.mpr (fun h ↦ absurd hbox h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hcrit' h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h
      ((unitDiamondCurve.self_mem_vertCrossPoints_iff hcrit').not.mpr htr)),
    unitDiamondCurve.cross_mod_two_eq_ite htr hcrit', ite_eq_left_iff.mpr
      (fun h ↦ absurd zero_mem_unitDiamondCurve_domain h)]

private lemma notMem_unitCircle_domain_of_one_le_sqnorm {P : ℂ} (h : 1 ≤ P.re ^ 2 + P.im ^ 2) :
    inRS unitCircleNurbsCurve P = 0 := by
  rw [inRS_eq_zero_iff_notMem_domain _ jordanSign_unitCircleNurbsCurve,
    unitCircleNurbsCurve_domain, Metric.mem_ball, dist_zero_right, not_lt]
  have hsq : 1 ≤ ‖P‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simpa [sq] using h
  nlinarith [norm_nonneg P]

/-- Witness 3 (branch `(viii-a)`): at `P = 1 + (1 / 2) * I`, the vertical abscissa `1` is
critical while the horizontal ordinate `1 / 2` is noncritical, so `inRS` resolves via the
horizontal ray-crossing fallback. -/
theorem unitCircleNurbsCurve_branch_viii_a_witness :
    let P : ℂ := 1 + (1 / 2 : ℂ) * Complex.I
    P ∈ unitCircleNurbsCurve.globalBoxRect ∧ P.re ∈ unitCircleNurbsCurve.vertCritAbscissas ∧
      P.im ∉ unitCircleNurbsCurve.horizCritOrdinates ∧
      inRS unitCircleNurbsCurve P = (if P ∈ unitCircleNurbsCurve.horizCrossPoints P then 0
        else unitCircleNurbsCurve.horizCross P % 2) ∧ inRS unitCircleNurbsCurve P = 0 := by
  intro P
  have hbox : P ∈ unitCircleNurbsCurve.globalBoxRect := by
    rw [unitCircleNurbsCurve_globalBoxRect, Complex.mem_reProdIm]; simp [P]; norm_num
  have hvc : P.re ∈ unitCircleNurbsCurve.vertCritAbscissas := by
    simpa [P] using one_mem_unitCircleNurbsCurve_vertCritAbscissas
  have hhc : P.im ∉ unitCircleNurbsCurve.horizCritOrdinates := by
    simpa [P] using half_notMem_unitCircleNurbsCurve_horizCritOrdinates
  refine ⟨hbox, hvc, hhc, ?_, notMem_unitCircle_domain_of_one_le_sqnorm (by simp [P])⟩
  rw [inRS_def, ite_eq_right_iff.mpr (fun h ↦ absurd hbox h),
    ite_eq_right_iff.mpr (fun h ↦ absurd hvc h), ite_eq_left_iff.mpr (fun h ↦ absurd hhc h)]

/-- Witness 4 (branch `(viii-b)`): at the double-critical corner `P = 1 + I` inside the bounding
box, both coordinates are critical and `P ∉ trace`, so `inRS` reaches the winding-number
fallback. -/
theorem unitCircleNurbsCurve_branch_viii_b_witness :
    let P : ℂ := 1 + Complex.I
    P ∈ unitCircleNurbsCurve.globalBoxRect ∧ P.re ∈ unitCircleNurbsCurve.vertCritAbscissas ∧
      P.im ∈ unitCircleNurbsCurve.horizCritOrdinates ∧ P ∉ unitCircleNurbsCurve.trace ∧
      inRS unitCircleNurbsCurve P = (round (unitCircleNurbsCurve.windingNumber P)).toNat ∧
      inRS unitCircleNurbsCurve P = 0 := by
  intro P
  have hbox : P ∈ unitCircleNurbsCurve.globalBoxRect := by
    rw [unitCircleNurbsCurve_globalBoxRect, Complex.mem_reProdIm]; simp [P]
  have hvc : P.re ∈ unitCircleNurbsCurve.vertCritAbscissas := by
    simpa [P] using one_mem_unitCircleNurbsCurve_vertCritAbscissas
  have hhc : P.im ∈ unitCircleNurbsCurve.horizCritOrdinates := by
    simpa [P] using one_mem_unitCircleNurbsCurve_horizCritOrdinates
  have htr : P ∉ unitCircleNurbsCurve.trace := by
    rw [unitCircleNurbsCurve_trace, Metric.mem_sphere, dist_zero_right]
    intro h1; have hsq := congrArg (· ^ 2) h1
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq; simp [P] at hsq
  refine ⟨hbox, hvc, hhc, htr, ?_, notMem_unitCircle_domain_of_one_le_sqnorm (by simp [P])⟩
  rw [inRS_def, ite_eq_right_iff.mpr (fun h ↦ absurd hbox h),
    ite_eq_right_iff.mpr (fun h ↦ absurd hvc h),
    ite_eq_right_iff.mpr (fun h ↦ absurd hhc h), ite_eq_right_iff.mpr (fun h ↦ absurd h htr)]

/-- Witness 5: orientation-independent `inRSSigned` returns `1` at `0` and `0` at `2` on the
clockwise NURBS unit circle `unitCircleNurbsClockwise`. -/
theorem unitCircleNurbsClockwise_inRSSigned_witness :
    inRSSigned unitCircleNurbsClockwise 0 = 1 ∧ inRSSigned unitCircleNurbsClockwise 2 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [inRSSigned_eq_one_iff_mem_domain, unitCircleNurbsClockwise_domain]; simp
  · rw [inRSSigned_eq_zero_iff_notMem_domain, unitCircleNurbsClockwise_domain]
    norm_num [Metric.mem_ball, dist_zero_right]

end Papers.arxiv_2201_02393

end
