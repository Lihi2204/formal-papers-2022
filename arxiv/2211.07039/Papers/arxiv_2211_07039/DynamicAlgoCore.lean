module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2211_07039.CoverSquares
public import Papers.arxiv_2211_07039.ThreeApprox
public import Papers.arxiv_2211_07039.Preprocess
public import Papers.arxiv_2211_07039.DynamicTree
public import Papers.arxiv_2211_07039.DynamicTreeInsert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Insertion State, Invariants, and Quadtree Phases (`arXiv:2211.07039`, §3.4 & App. B)

Defines `DynamicLowDensityState` and its invariant `DynamicLowDensityState.Valid`, proves the
`O(λ)` bound on associated segments per canonical square (`card_assoc_le_o_lambda`), establishes
the 3-approximation guarantee `DynamicLowDensityState.Valid.isApproxLowDensity`, and implements
Phases 1–3 of Algorithm 3 (`alg:insert`, `main.tex:757-776`): inserting covering squares with
parent-list inheritance, updating `assoc` lists, and DFS push-down over `DynQuadtree`.

## Main definitions

- `Papers.arxiv_2211_07039.DynamicLowDensityState` and
  `Papers.arxiv_2211_07039.DynamicLowDensityState.Valid`: state and invariants for Algorithm 3.
- `Papers.arxiv_2211_07039.DynamicLowDensityState.empty`: empty initial state.
- `Papers.arxiv_2211_07039.insertCoverAndInherit`, `updateAssocCover`, `dynPushCover`:
  Phases 1–3 of Algorithm 3.

## Main results

- `Papers.arxiv_2211_07039.card_assoc_le_o_lambda`: every canonical square is associated with at
  most `225 * lam` segments in a `lam`-low-density set.
- `Papers.arxiv_2211_07039.DynamicLowDensityState.Valid.isApproxLowDensity`: `st.estLambda` is a
  3-approximation of `lowDensityValue` for any valid state.
-/

public section

namespace Papers.arxiv_2211_07039

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM
open Cslib.DataStructure

/-! ### Bounded Associated-Segment Multiplicity (`O(λ)`) -/

private lemma canonicalSquare_center_mem_toSet (c : CanonicalSquare) :
    c.center ∈ c.toSet := by
  have hcen := (CanonicalSquare.mem_openSet_iff c c.center).mp c.center_mem_openSet
  exact (CanonicalSquare.mem_toSet_iff c c.center).mpr
    ⟨hcen.1.le, hcen.2.1, hcen.2.2.1.le, hcen.2.2.2⟩

/-- For any `lam`-low-density set `S` of segments with `Q_s ⊂ (0, 1)²` and any canonical square `d`,
at most `225 * lam` segments in `S` have `d` in their covering square set `𝒞_s`. -/
theorem card_assoc_le_o_lambda {S : Finset Segment} {lam : ℕ} (hS : IsLowDensity S lam)
    (d : CanonicalSquare) :
    (by
      classical
      exact (S.filter fun s ↦ ∃ hs : s.InOpenUnitSquareQs, d ∈ coverCanonicalSquares s hs).card) ≤
      225 * lam := by
  classical
  let sd : Segment := ⟨mkPoint 0 0, mkPoint d.side 0⟩
  have hsd_len : sd.length = d.side := by
    rw [Segment.length_eq_dist, EuclideanSpace.dist_eq]
    have h0 : (0 : ℝ) < d.side := d.side_pos
    simp only [sd, mkPoint_zero, mkPoint_one, Fin.sum_univ_two, Real.dist_eq, sub_self, abs_zero,
      sq, zero_mul, add_zero, zero_sub, abs_neg, abs_of_pos h0]
    exact Real.sqrt_mul_self h0.le
  let R := axisRect (d.center 0 - 7 * d.side) (d.center 1 - 7 * d.side)
    (14 * sd.length) (14 * sd.length)
  have hsub : (S.filter fun s ↦ ∃ hs : s.InOpenUnitSquareQs, d ∈ coverCanonicalSquares s hs) ⊆
      segmentsIntersectingSet S sd.length R := by
    intro s hs
    simp only [Finset.mem_filter] at hs
    rcases hs with ⟨hsS, hsu, hd_mem⟩
    have hsp := lemma_split_constant s hsu
    have hds := hsp.2.2.1 d hd_mem
    have hbox := (mem_axisRect_iff ..).mp
      (hsp.2.2.2.2 d hd_mem (canonicalSquare_center_mem_toSet d))
    refine mem_segmentsIntersectingSet.mpr ⟨hsS, hsd_len.symm ▸ hds.2.1,
      ⟨s.midpoint, s.midpoint_mem_points, ?_⟩⟩
    rw [mem_axisRect_iff, hsd_len]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hrect := cor_o_lambda_rect hS sd (d.center 0 - 7 * d.side) (d.center 1 - 7 * d.side) 14 14
  have hceil : Nat.ceil (14 : ℝ) = 14 := by norm_num
  rw [hceil] at hrect
  exact (Finset.card_le_card hsub).trans (by simpa using hrect)

/-! ### Dynamic Low-Density State and Invariants -/

/-- State maintained by Algorithm 3 (`alg:insert`, `main.tex:757-776`). -/
structure DynamicLowDensityState where
  /-- Inserted segments so far (duplicate-free, each with `Q_s ⊂ (0, 1)²`). -/
  segments : List Segment
  /-- Dynamic compressed quadtree storing all covering canonical squares of `segments`. -/
  qt : DynQuadtree
  /-- Intersecting segments at each quadtree node, sorted in decreasing order of length. -/
  inter : CanonicalSquare → List Segment
  /-- Associated segments `s` having `v ∈ coverCanonicalSquares s`. -/
  assoc : CanonicalSquare → List Segment
  /-- Per-segment candidate ball intersection counts (`(balls3Approx s).length = 48600`). -/
  ballCounts : Segment → Fin 48600 → ℕ
  /-- Maintained 3-approximation of `lowDensityValue (segmentListToFinset segments)`. -/
  estLambda : ℕ

/-- Candidate segment set for `s` assembled from `st.inter c` across `c ∈ coverCanonicalSquares s`.
-/
noncomputable def dynCandSet (st : DynamicLowDensityState) (s : Segment)
    (hs : s.InOpenUnitSquareQs) : Finset Segment := by
  classical
  exact (segmentListToFinset st.segments).filter fun t ↦
    s.length ≤ t.length ∧ ∃ c ∈ coverCanonicalSquares s hs, t ∈ st.inter c

/-- Total number of stored intersecting segment entries across all nodes of `st.qt`. -/
def totalDynInterLen (st : DynamicLowDensityState) : ℕ :=
  ∑ v ∈ st.qt.tree.elements, (st.inter v).length

/-- Membership characterization for `dynCandSet`. -/
theorem mem_dynCandSet {st : DynamicLowDensityState} {s : Segment}
    {hs : s.InOpenUnitSquareQs} {t : Segment} :
    t ∈ dynCandSet st s hs ↔
      t ∈ st.segments ∧ s.length ≤ t.length ∧
        ∃ c ∈ coverCanonicalSquares s hs, t ∈ st.inter c := by
  classical
  simp [dynCandSet, mem_segmentListToFinset]

/-- Expansion lemma for `totalDynInterLen`. -/
theorem totalDynInterLen_eq (st : DynamicLowDensityState) :
    totalDynInterLen st = ∑ v ∈ st.qt.tree.elements, (st.inter v).length := by
  rfl

/-- Well-formedness invariants of `DynamicLowDensityState`. -/
structure DynamicLowDensityState.Valid (st : DynamicLowDensityState) : Prop where
  segs_nodup : st.segments.Nodup
  segs_inUnit : ∀ s ∈ st.segments, s.InOpenUnitSquareQs
  qt_valid : st.qt.Valid
  stored_eq : ∀ c, c ∈ st.qt.stored ↔
    ∃ s ∈ st.segments, ∃ hs : s.InOpenUnitSquareQs, c ∈ coverCanonicalSquares s hs
  inter_nodup : ∀ v, (st.inter v).Nodup
  inter_dec : ∀ v, (st.inter v).Pairwise (fun a b ↦ b.length ≤ a.length)
  inter_exact : ∀ v ∈ st.qt.tree.elements, ∀ s',
    s' ∈ st.inter v ↔
      s' ∈ st.segments ∧
      (∃ hs : s'.InOpenUnitSquareQs, ∃ c ∈ coverCanonicalSquares s' hs, c.toPath <+: v.toPath) ∧
      (s'.points ∩ v.toSet).Nonempty
  inter_notMem : ∀ v, v ∉ st.qt.tree.elements → st.inter v = []
  assoc_nodup : ∀ v, (st.assoc v).Nodup
  assoc_exact : ∀ v s',
    s' ∈ st.assoc v ↔
      s' ∈ st.segments ∧ ∃ hs : s'.InOpenUnitSquareQs, v ∈ coverCanonicalSquares s' hs
  ballCounts_exact : ∀ s' ∈ st.segments, ∀ (hs : s'.InOpenUnitSquareQs) (k : Fin 48600),
    st.ballCounts s' k =
      (intersectingSegments (dynCandSet st s' hs)
        ((balls3Approx s')[k.val]'(by rw [balls3Approx_length]; exact k.isLt))).card
  estLambda_le : st.estLambda ≤ lowDensityValue (segmentListToFinset st.segments)
  estLambda_ge : ∀ s' ∈ st.segments, ∀ k : Fin 48600, st.ballCounts s' k ≤ st.estLambda

/-- Empty initial state of Algorithm 3. -/
def DynamicLowDensityState.empty : DynamicLowDensityState where
  segments := []
  qt := DynQuadtree.empty
  inter := fun _ ↦ []
  assoc := fun _ ↦ []
  ballCounts := fun _ _ ↦ 0
  estLambda := 0

@[simp]
theorem DynamicLowDensityState.empty_segments :
    DynamicLowDensityState.empty.segments = [] := by
  rfl

@[simp]
theorem totalDynInterLen_empty :
    totalDynInterLen DynamicLowDensityState.empty = 0 := by
  simp [totalDynInterLen, DynamicLowDensityState.empty]

/-- Opaque list of all `48,600` candidate ball indices, preventing kernel unfolding of `48,600`
elements across module boundaries. -/
def allBallIndices : List (Fin 48600) :=
  List.finRange 48600

lemma allBallIndices_nodup : allBallIndices.Nodup :=
  List.nodup_finRange 48600

lemma mem_allBallIndices (k : Fin 48600) : k ∈ allBallIndices :=
  List.mem_finRange k

lemma allBallIndices_length : allBallIndices.length = 48600 :=
  List.length_finRange

theorem DynamicLowDensityState.empty_valid : DynamicLowDensityState.empty.Valid := by
  refine ⟨List.nodup_nil, fun _ h ↦ (List.not_mem_nil h).elim, DynQuadtree.empty_valid,
    fun _ ↦ by simp [DynamicLowDensityState.empty],
    fun _ ↦ List.nodup_nil, fun _ ↦ List.Pairwise.nil,
    fun _ _ _ ↦ by simp [DynamicLowDensityState.empty],
    fun _ _ ↦ rfl, fun _ ↦ List.nodup_nil,
    fun _ _ ↦ by simp [DynamicLowDensityState.empty],
    fun _ h ↦ (List.not_mem_nil h).elim, Nat.zero_le _,
    fun _ h ↦ (List.not_mem_nil h).elim⟩

lemma DynamicLowDensityState.Valid.card_stored_le {st : DynamicLowDensityState} (hst : st.Valid) :
    st.qt.stored.card ≤ 121 * st.segments.length := by
  classical
  have hsub : st.qt.stored ⊆
      (segmentListToFinset st.segments).biUnion (fun s ↦
        if hs : s.InOpenUnitSquareQs then (coverCanonicalSquares s hs).toFinset else ∅) := by
    intro c hc
    rcases (hst.stored_eq c).mp hc with ⟨s, hs_mem, hsu, hc_cov⟩
    exact Finset.mem_biUnion.mpr ⟨s, mem_segmentListToFinset.mpr hs_mem, by
      simp [hsu, hc_cov]⟩
  calc st.qt.stored.card
      ≤ ((segmentListToFinset st.segments).biUnion (fun s ↦
          if hs : s.InOpenUnitSquareQs then (coverCanonicalSquares s hs).toFinset else ∅)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s ∈ segmentListToFinset st.segments,
          (if hs : s.InOpenUnitSquareQs then (coverCanonicalSquares s hs).toFinset else ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ segmentListToFinset st.segments, 121 := by
        apply Finset.sum_le_sum
        intro s _
        split_ifs with hsu
        · exact (List.toFinset_card_le _).trans (lemma_split_constant s hsu).2.1
        · simp
    _ = (segmentListToFinset st.segments).card * 121 := by simp
    _ = 121 * st.segments.length := by
        rw [segmentListToFinset_card_nodup hst.segs_nodup, mul_comm]

lemma DynamicLowDensityState.Valid.card_tree_le {st : DynamicLowDensityState} (hst : st.Valid) :
    st.qt.tree.elements.card ≤ 242 * st.segments.length + 1 := by
  have h1 := hst.qt_valid.card_tree_le
  have h2 := hst.card_stored_le
  omega

lemma DynamicLowDensityState.Valid.inter_length_le {st : DynamicLowDensityState} (hst : st.Valid)
    (v : CanonicalSquare) :
    (st.inter v).length ≤ lowDensityValue (segmentListToFinset st.segments) := by
  classical
  by_cases hv : v ∈ st.qt.tree.elements
  · let Sf := segmentListToFinset st.segments
    have hsub : (st.inter v).toFinset ⊆ segmentsIntersectingSet Sf v.side v.toSet := by
      intro s' hs'
      rw [List.mem_toFinset, hst.inter_exact v hv s'] at hs'
      rcases hs' with ⟨hs'_mem, ⟨hsu, c, hc_cov, hcv⟩, hinter⟩
      have hc_side : c.side ≤ s'.length := ((lemma_split_constant s' hsu).2.2.1 c hc_cov).2.1
      have hv_side : v.side ≤ c.side := by
        rw [CanonicalSquare.side_le_iff]
        have := hcv.length_le
        rwa [CanonicalSquare.toPath_length, CanonicalSquare.toPath_length] at this
      exact mem_segmentsIntersectingSet.mpr
        ⟨mem_segmentListToFinset.mpr hs'_mem, hv_side.trans hc_side, hinter⟩
    calc (st.inter v).length
        = (st.inter v).toFinset.card := (List.toFinset_card_of_nodup (hst.inter_nodup v)).symm
      _ ≤ (segmentsIntersectingSet Sf v.side v.toSet).card := Finset.card_le_card hsub
      _ ≤ lowDensityValue Sf :=
          CanonicalSquare.card_segmentsIntersecting_le (isLowDensity_lowDensityValue Sf) v
  · rw [hst.inter_notMem v hv]; simp

lemma DynamicLowDensityState.Valid.assoc_length_le {st : DynamicLowDensityState} (hst : st.Valid)
    (d : CanonicalSquare) :
    (st.assoc d).length ≤ 225 * lowDensityValue (segmentListToFinset st.segments) := by
  classical
  let Sf := segmentListToFinset st.segments
  have hset : (st.assoc d).toFinset =
      Sf.filter fun s ↦ ∃ hs : s.InOpenUnitSquareQs, d ∈ coverCanonicalSquares s hs := by
    ext s
    simp only [List.mem_toFinset, hst.assoc_exact, Finset.mem_filter, Sf, mem_segmentListToFinset]
  rw [← List.toFinset_card_of_nodup (hst.assoc_nodup d), hset]
  exact card_assoc_le_o_lambda (isLowDensity_lowDensityValue Sf) d

lemma DynamicLowDensityState.Valid.totalDynInterLen_le {st : DynamicLowDensityState}
    (hst : st.Valid) :
    totalDynInterLen st ≤
      (242 * st.segments.length + 1) * lowDensityValue (segmentListToFinset st.segments) := by
  unfold totalDynInterLen
  calc ∑ v ∈ st.qt.tree.elements, (st.inter v).length
      ≤ ∑ _v ∈ st.qt.tree.elements, lowDensityValue (segmentListToFinset st.segments) :=
        Finset.sum_le_sum fun v _ ↦ hst.inter_length_le v
    _ = st.qt.tree.elements.card * lowDensityValue (segmentListToFinset st.segments) := by simp
    _ ≤ (242 * st.segments.length + 1) * lowDensityValue (segmentListToFinset st.segments) :=
        Nat.mul_le_mul_right _ hst.card_tree_le

/-- Every valid `DynamicLowDensityState` maintains a 3-approximation of `lowDensityValue`. -/
theorem DynamicLowDensityState.Valid.isApproxLowDensity {st : DynamicLowDensityState}
    (hst : st.Valid) :
    IsApproxLowDensity 3 (segmentListToFinset st.segments) st.estLambda := by
  classical
  let Sf := segmentListToFinset st.segments
  let lam := lowDensityValue Sf
  rw [isApproxLowDensity_iff]
  refine ⟨?_, hst.estLambda_le⟩
  by_cases hne : Sf.Nonempty
  · rcases lemma_same_size Sf hne with ⟨Bopt, hopt, s, hs, hinter, hlen, _⟩
    have hopt' := (isOptimalBall_iff Sf lam Bopt).mp hopt
    have hs_mem : s ∈ st.segments := mem_segmentListToFinset.mp hs
    have hsu : s.InOpenUnitSquareQs := hst.segs_inUnit s hs_mem
    have hc : Bopt.center ∈ squareQs s :=
      stadium_subset_squareQs s
        (optimalBall_subset_stadium hinter hlen.symm Bopt.center_mem_toSet)
    rcases optimalBall_covered_by_three_balls3Approx hc hlen.symm with ⟨f, hfmem, hfsub⟩
    have hsub : intersectingSegments Sf Bopt ⊆
        (Finset.univ : Finset (Fin 3)).biUnion
          (fun j ↦ intersectingSegments (dynCandSet st s hsu) (f j)) := by
      intro s' hs'
      rw [mem_intersectingSegments] at hs'
      have hs'i := (Segment.densityIntersects_iff s' Bopt).mp hs'.2
      rcases hs'i.2 with ⟨x, hxs', hxBopt⟩
      have hxU := hfsub hxBopt
      simp only [Set.mem_iUnion] at hxU
      rcases hxU with ⟨j, hxj⟩
      have hxQs : x ∈ squareQs s :=
        stadium_subset_squareQs s (optimalBall_subset_stadium hinter hlen.symm hxBopt)
      have hxCov := (lemma_split_constant s hsu).2.2.2.1 hxQs
      rcases Set.mem_iUnion₂.mp hxCov with ⟨c, hc_cov, hxc⟩
      have hlen_ge : s.length ≤ s'.length := by rw [hlen]; exact hs'i.1
      have hs'_mem : s' ∈ st.segments := mem_segmentListToFinset.mp hs'.1
      have hs'u : s'.InOpenUnitSquareQs := hst.segs_inUnit s' hs'_mem
      rcases exists_cover_ancestor hsu hs'u hlen_ge hc_cov ⟨x, hxs', hxc⟩ with
        ⟨c₂, hc₂_cov, _, _, hc₂_pre⟩
      have hc_in_qt : c ∈ st.qt.tree.elements :=
        hst.qt_valid.stored_sub ((hst.stored_eq c).mpr ⟨s, hs_mem, hsu, hc_cov⟩)
      have hs'_in_inter : s' ∈ st.inter c :=
        (hst.inter_exact c hc_in_qt s').mpr ⟨hs'_mem, ⟨hs'u, c₂, hc₂_cov, hc₂_pre⟩, ⟨x, hxs', hxc⟩⟩
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_univ j, ?_⟩
      rw [mem_intersectingSegments, Segment.densityIntersects_iff]
      refine ⟨by
        simp only [dynCandSet, Finset.mem_filter]
        exact ⟨hs'.1, hlen_ge, c, hc_cov, hs'_in_inter⟩, ?_, ⟨x, hxs', hxj⟩⟩
      rw [balls3Approx_radius (hfmem j), Segment.coe_nnlength, hlen]
      exact hs'i.1
    have hcard : lam ≤ ∑ j : Fin 3, (intersectingSegments (dynCandSet st s hsu) (f j)).card := by
      rw [← hopt'.2]
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc lam
        ≤ ∑ j : Fin 3, (intersectingSegments (dynCandSet st s hsu) (f j)).card := hcard
      _ ≤ ∑ _j : Fin 3, st.estLambda := by
          apply Finset.sum_le_sum
          intro j _
          rcases List.getElem_of_mem (hfmem j) with ⟨k, hk, hfk⟩
          have hk' : k < 48600 := by rwa [balls3Approx_length] at hk
          have hbc := hst.ballCounts_exact s hs_mem hsu ⟨k, hk'⟩
          have hge := hst.estLambda_ge s hs_mem ⟨k, hk'⟩
          rw [← hfk]
          exact hbc ▸ hge
      _ = 3 * st.estLambda := by simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change lowDensityValue Sf ≤ 3 * st.estLambda
    rw [hne, lowDensityValue_empty]
    exact Nat.zero_le _

/-! ### Phase 1: Insert Covering Squares and Inherit `inter` From Parent -/

private noncomputable def filterInterTime (v : CanonicalSquare) :
    List Segment → TimeM ℕ (List Segment)
  | [] => return []
  | a :: as => do
    TimeM.tick 1
    let rest ← filterInterTime v as
    if segIntersectsSquareBool a v then return a :: rest else return rest

private lemma filterInterTime_spec (v : CanonicalSquare) (L : List Segment) :
    ⟪filterInterTime v L⟫ = L.filter (fun s ↦ segIntersectsSquareBool s v) ∧
    (filterInterTime v L).time = L.length := by
  induction L with
  | nil => simp [filterInterTime]
  | cons a as ih =>
    simp only [filterInterTime, ret_bind, time_bind, time_tick, List.filter_cons, List.length_cons]
    cases hb : segIntersectsSquareBool a v <;> simp [ih.1, ih.2] <;> omega

private noncomputable def inheritNodeInter (qt : DynQuadtree)
    (inter : CanonicalSquare → List Segment) (u : CanonicalSquare) :
    TimeM ℕ (CanonicalSquare → List Segment) :=
  match qt.parent u with
  | none => return inter
  | some p => do
    let filt ← filterInterTime u (inter p)
    return Function.update inter u filt

private noncomputable def inheritNodesInter (qt : DynQuadtree) :
    List CanonicalSquare → (CanonicalSquare → List Segment) →
      TimeM ℕ (CanonicalSquare → List Segment)
  | [], inter => return inter
  | u :: us, inter => do
    let inter' ← inheritNodeInter qt inter u
    inheritNodesInter qt us inter'

private def sortAddedByLevel : List CanonicalSquare → List CanonicalSquare
  | [a, b] => if a.level ≤ b.level then [a, b] else [b, a]
  | xs => xs

private lemma sortAddedByLevel_perm (xs : List CanonicalSquare) :
    (sortAddedByLevel xs).Perm xs := by
  cases xs with
  | nil => simp [sortAddedByLevel]
  | cons a t =>
    cases t with
    | nil => simp [sortAddedByLevel]
    | cons b t' =>
      cases t' with
      | nil =>
        simp only [sortAddedByLevel]
        split_ifs
        · exact List.Perm.refl _
        · exact List.Perm.swap a b []
      | cons c t'' => simp [sortAddedByLevel]

private lemma sortAddedByLevel_sorted {xs : List CanonicalSquare} (hlen : xs.length ≤ 2) :
    (sortAddedByLevel xs).Pairwise (fun a b ↦ a.level ≤ b.level) := by
  cases xs with
  | nil => simp [sortAddedByLevel]
  | cons a t =>
    cases t with
    | nil => simp [sortAddedByLevel]
    | cons b t' =>
      cases t' with
      | nil =>
        simp only [sortAddedByLevel]
        split_ifs with h
        · simp [h]
        · simp; omega
      | cons c t'' => simp at hlen

/-- Phase 1 of Algorithm 3: insert covering squares and inherit intersecting lists. -/
noncomputable def insertCoverAndInherit :
    List CanonicalSquare → DynQuadtree → (CanonicalSquare → List Segment) →
      TimeM ℕ (DynQuadtree × (CanonicalSquare → List Segment))
  | [], qt, inter => return (qt, inter)
  | c :: cs, qt, inter => do
    let (qt1, added) ← qt.insertSquare c
    let inter1 ← inheritNodesInter qt1 (sortAddedByLevel added) inter
    insertCoverAndInherit cs qt1 inter1

private lemma inheritNodesInter_spec {qt : DynQuadtree} (hqt : qt.Valid)
    (segs : List Segment)
    (hcov_in : ∀ s' ∈ segs, ∀ (hs' : s'.InOpenUnitSquareQs),
      ∀ c ∈ coverCanonicalSquares s' hs', c ∈ qt.tree.elements)
    (us : List CanonicalSquare) (hus_nd : us.Nodup)
    (hus_sub : ∀ u ∈ us, u ∈ qt.tree.elements)
    (hus_sorted : us.Pairwise (fun a b ↦ a.level ≤ b.level))
    (inter : CanonicalSquare → List Segment)
    (hnd : ∀ v, (inter v).Nodup)
    (hdec : ∀ v, (inter v).Pairwise (fun a b ↦ b.length ≤ a.length))
    (hexact : ∀ v ∈ qt.tree.elements, v ∉ us → ∀ s',
      s' ∈ inter v ↔
        s' ∈ segs ∧
        (∃ hs' : s'.InOpenUnitSquareQs, ∃ c ∈ coverCanonicalSquares s' hs', c.toPath <+: v.toPath) ∧
        (s'.points ∩ v.toSet).Nonempty)
    (hnotMem : ∀ v, v ∉ qt.tree.elements → inter v = [])
    (hnotUs : ∀ u ∈ us, inter u = [])
    (hcov_notUs : ∀ s' ∈ segs, ∀ (hs' : s'.InOpenUnitSquareQs),
      ∀ c ∈ coverCanonicalSquares s' hs', c ∉ us)
    (lam : ℕ) (hlam : ∀ v ∈ qt.tree.elements, v ∉ us → (inter v).length ≤ lam) :
    let inter' := ⟪inheritNodesInter qt us inter⟫
    (∀ v, (inter' v).Nodup) ∧
    (∀ v, (inter' v).Pairwise (fun a b ↦ b.length ≤ a.length)) ∧
    (∀ v ∈ qt.tree.elements, ∀ s',
      s' ∈ inter' v ↔
        s' ∈ segs ∧
        (∃ hs' : s'.InOpenUnitSquareQs, ∃ c ∈ coverCanonicalSquares s' hs', c.toPath <+: v.toPath) ∧
        (s'.points ∩ v.toSet).Nonempty) ∧
    (∀ v, v ∉ qt.tree.elements → inter' v = []) ∧
    (∀ v, v ∉ us → inter' v = inter v) ∧
    (∀ v ∈ qt.tree.elements, (inter' v).length ≤ lam) ∧
    (inheritNodesInter qt us inter).time ≤ us.length * lam := by
  dsimp only
  induction us generalizing inter with
  | nil =>
    refine ⟨hnd, hdec, fun v hv ↦ hexact v hv List.not_mem_nil, hnotMem,
      fun _ _ ↦ by simp [inheritNodesInter], fun v hv ↦ hlam v hv List.not_mem_nil,
      by simp [inheritNodesInter]⟩
  | cons u rest ih =>
    rw [List.nodup_cons] at hus_nd
    rw [List.pairwise_cons] at hus_sorted
    have huV : u ∈ qt.tree.elements := hus_sub u List.mem_cons_self
    have hrest_sub : ∀ x ∈ rest, x ∈ qt.tree.elements :=
      fun x hx ↦ hus_sub x (List.mem_cons_of_mem _ hx)
    by_cases hu0 : u = CanonicalSquare.root
    · subst hu0
      have hinh_eq : inheritNodeInter qt inter CanonicalSquare.root = return inter := by
        simp [inheritNodeInter, hqt.parent_root]
      have hexact_root : ∀ s',
          s' ∈ inter CanonicalSquare.root ↔
            s' ∈ segs ∧
            (∃ hs' : s'.InOpenUnitSquareQs,
              ∃ c ∈ coverCanonicalSquares s' hs', c.toPath <+: CanonicalSquare.root.toPath) ∧
            (s'.points ∩ CanonicalSquare.root.toSet).Nonempty := by
        intro s'
        rw [hnotUs CanonicalSquare.root List.mem_cons_self]
        simp only [List.not_mem_nil, false_iff, not_and]
        intro hs'_mem ⟨hsu', c, hc_cov, hc_pre⟩ _
        have hc_root : c = CanonicalSquare.root := CanonicalSquare.toPath_injective
          (List.IsPrefix.eq_of_length hc_pre (by
            have := hc_pre.length_le; simp at this; simp [this]))
        exact hcov_notUs s' hs'_mem hsu' c hc_cov (hc_root ▸ List.mem_cons_self)
      have hexact' : ∀ v ∈ qt.tree.elements, v ∉ rest → ∀ s',
          s' ∈ inter v ↔
            s' ∈ segs ∧
            (∃ hs' : s'.InOpenUnitSquareQs,
              ∃ c ∈ coverCanonicalSquares s' hs', c.toPath <+: v.toPath) ∧
            (s'.points ∩ v.toSet).Nonempty := by
        intro v hv hnr s'
        by_cases hv0 : v = CanonicalSquare.root
        · exact hv0 ▸ hexact_root s'
        · exact hexact v hv (by simp [hv0, hnr]) s'
      have hlam' : ∀ v ∈ qt.tree.elements, v ∉ rest → (inter v).length ≤ lam := by
        intro v hv hnr
        by_cases hv0 : v = CanonicalSquare.root
        · rw [hv0, hnotUs CanonicalSquare.root List.mem_cons_self]; simp
        · exact hlam v hv (by simp [hv0, hnr])
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
        ih hus_nd.2 hrest_sub hus_sorted.2 inter hnd hdec hexact' hnotMem
          (fun x hx ↦ hnotUs x (List.mem_cons_of_mem _ hx))
          (fun s' hs' hsu' c hc hr ↦ hcov_notUs s' hs' hsu' c hc (List.mem_cons_of_mem _ hr)) hlam'
      simp only [inheritNodesInter, hinh_eq, ret_bind, ret_pure, time_bind, time_pure, zero_add,
        List.length_cons]
      refine ⟨h1, h2, h3, h4, fun v hnv ↦ h5 v (fun h ↦ hnv (List.mem_cons_of_mem _ h)), h6, ?_⟩
      have : rest.length * lam ≤ (rest.length + 1) * lam :=
        Nat.mul_le_mul_right lam (Nat.le_succ _)
      omega
    · obtain ⟨p, hpV, hpu, hplt, hppre, hpmax⟩ := hqt.parent_spec u huV hu0
      have hp_lev_lt : p.level < u.level := by
        have hle := hppre.length_le
        simp only [CanonicalSquare.toPath_length] at hle
        by_contra hge
        exact hplt.ne (CanonicalSquare.toPath_injective
          (List.IsPrefix.eq_of_length hppre (by simp [CanonicalSquare.toPath_length]; omega)))
      have hp_not_us : p ∉ u :: rest := by
        simp only [List.mem_cons, not_or]
        refine ⟨hplt.ne, fun hpr ↦ ?_⟩
        have := hus_sorted.1 p hpr
        omega
      have hfilt := filterInterTime_spec u (inter p)
      let inter1 := Function.update inter u ((inter p).filter fun s ↦ segIntersectsSquareBool s u)
      have hstep_ret : ⟪inheritNodeInter qt inter u⟫ = inter1 := by
        simp [inheritNodeInter, hpu, hfilt.1, inter1]
      have hstep_time : (inheritNodeInter qt inter u).time = (inter p).length := by
        simp [inheritNodeInter, hpu, hfilt.2]
      have hnd1 : ∀ v, (inter1 v).Nodup := by
        intro v
        by_cases hvu : v = u
        · rw [hvu]; simp [inter1, (hnd p).filter _]
        · simp [inter1, hvu, hnd v]
      have hdec1 : ∀ v, (inter1 v).Pairwise (fun a b ↦ b.length ≤ a.length) := by
        intro v
        by_cases hvu : v = u
        · rw [hvu]; simp [inter1, (hdec p).filter _]
        · simp [inter1, hvu, hdec v]
      have hexact_u : ∀ s',
          s' ∈ inter1 u ↔
            s' ∈ segs ∧
            (∃ hs' : s'.InOpenUnitSquareQs,
              ∃ c ∈ coverCanonicalSquares s' hs', c.toPath <+: u.toPath) ∧
            (s'.points ∩ u.toSet).Nonempty := by
        intro s'
        simp only [inter1, Function.update_self, List.mem_filter, segIntersectsSquareBool_eq_true,
          hexact p hpV hp_not_us]
        constructor
        · rintro ⟨⟨hs'_mem, ⟨hsu', c, hc_cov, hcp⟩, _⟩, hu_int⟩
          exact ⟨hs'_mem, ⟨hsu', c, hc_cov, hcp.trans hppre⟩, hu_int⟩
        · rintro ⟨hs'_mem, ⟨hsu', c, hc_cov, hcu⟩, hu_int⟩
          have hc_ne_u : c ≠ u := fun h ↦
            hcov_notUs s' hs'_mem hsu' c hc_cov (h ▸ List.mem_cons_self)
          have hcp : c.toPath <+: p.toPath :=
            hpmax c (hcov_in s' hs'_mem hsu' c hc_cov) hc_ne_u hcu
          have hp_int : (s'.points ∩ p.toSet).Nonempty := by
            rcases hu_int with ⟨x, hxs', hxu⟩
            exact ⟨x, hxs', CanonicalSquare.toSet_subset_iff_isPrefix.mpr hppre hxu⟩
          exact ⟨⟨hs'_mem, ⟨hsu', c, hc_cov, hcp⟩, hp_int⟩, hu_int⟩
      have hexact1 : ∀ v ∈ qt.tree.elements, v ∉ rest → ∀ s',
          s' ∈ inter1 v ↔
            s' ∈ segs ∧
            (∃ hs' : s'.InOpenUnitSquareQs,
              ∃ c ∈ coverCanonicalSquares s' hs', c.toPath <+: v.toPath) ∧
            (s'.points ∩ v.toSet).Nonempty := by
        intro v hv hnr s'
        by_cases hvu : v = u
        · exact hvu ▸ hexact_u s'
        · simp only [inter1, Function.update_of_ne hvu]
          exact hexact v hv (by simp [hvu, hnr]) s'
      have hnotMem1 : ∀ v, v ∉ qt.tree.elements → inter1 v = [] := by
        intro v hv
        have hvu : v ≠ u := fun h ↦ hv (h ▸ huV)
        simp [inter1, hvu, hnotMem v hv]
      have hnotRest1 : ∀ x ∈ rest, inter1 x = [] := by
        intro x hx
        have hxu : x ≠ u := fun h ↦ hus_nd.1 (h ▸ hx)
        simp [inter1, hxu, hnotUs x (List.mem_cons_of_mem _ hx)]
      have hlam1 : ∀ v ∈ qt.tree.elements, v ∉ rest → (inter1 v).length ≤ lam := by
        intro v hv hnr
        by_cases hvu : v = u
        · rw [hvu]; simp only [inter1, Function.update_self]
          exact (List.length_filter_le _ _).trans (hlam p hpV hp_not_us)
        · simp only [inter1, Function.update_of_ne hvu]
          exact hlam v hv (by simp [hvu, hnr])
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
        ih hus_nd.2 hrest_sub hus_sorted.2 inter1 hnd1 hdec1 hexact1 hnotMem1 hnotRest1
          (fun s' hs' hsu' c hc hr ↦ hcov_notUs s' hs' hsu' c hc (List.mem_cons_of_mem _ hr)) hlam1
      have hp_len_le : (inter p).length ≤ lam := hlam p hpV hp_not_us
      simp only [inheritNodesInter, ret_bind, time_bind, List.length_cons]
      rw [hstep_ret, hstep_time]
      refine ⟨h1, h2, h3, h4, ?_, h6, ?_⟩
      · intro v hnv
        have hvu : v ≠ u := fun h ↦ hnv (h ▸ List.mem_cons_self)
        have hvr : v ∉ rest := fun h ↦ hnv (List.mem_cons_of_mem _ h)
        rw [h5 v hvr]
        simp [inter1, hvu]
      · have hmul : (rest.length + 1) * lam = rest.length * lam + lam := by ring
        omega

/-- Specification and time bound for Phase 1 (`insertCoverAndInherit`). -/
theorem insertCoverAndInherit_spec (segs : List Segment)
    {qt : DynQuadtree}
    (hcov_in : ∀ s' ∈ segs, ∀ (hs' : s'.InOpenUnitSquareQs),
      ∀ c ∈ coverCanonicalSquares s' hs', c ∈ qt.tree.elements)
    (cs : List CanonicalSquare) (inter : CanonicalSquare → List Segment) (lam : ℕ)
    (hqt : qt.Valid)
    (hnd : ∀ v, (inter v).Nodup)
    (hdec : ∀ v, (inter v).Pairwise (fun a b ↦ b.length ≤ a.length))
    (hexact : ∀ v ∈ qt.tree.elements, ∀ s',
      s' ∈ inter v ↔
        s' ∈ segs ∧
        (∃ hs' : s'.InOpenUnitSquareQs,
          ∃ c ∈ coverCanonicalSquares s' hs', c.toPath <+: v.toPath) ∧
        (s'.points ∩ v.toSet).Nonempty)
    (hnm : ∀ v, v ∉ qt.tree.elements → inter v = [])
    (hlam : ∀ v ∈ qt.tree.elements, (inter v).length ≤ lam) :
    let res := ⟪insertCoverAndInherit cs qt inter⟫
    res.1.Valid ∧
    qt.tree.elements ⊆ res.1.tree.elements ∧
    res.1.tree.elements.card ≤ qt.tree.elements.card + 2 * cs.length ∧
    (∀ c, c ∈ res.1.stored ↔ c ∈ cs ∨ c ∈ qt.stored) ∧
    (∀ v, (res.2 v).Nodup) ∧
    (∀ v, (res.2 v).Pairwise (fun a b ↦ b.length ≤ a.length)) ∧
    (∀ v ∈ res.1.tree.elements, ∀ s',
      s' ∈ res.2 v ↔
        s' ∈ segs ∧
        (∃ hs' : s'.InOpenUnitSquareQs,
          ∃ c ∈ coverCanonicalSquares s' hs', c.toPath <+: v.toPath) ∧
        (s'.points ∩ v.toSet).Nonempty) ∧
    (∀ v, v ∉ res.1.tree.elements → res.2 v = []) ∧
    (∀ v ∈ qt.tree.elements, res.2 v = inter v) ∧
    (∀ v ∈ res.1.tree.elements, (res.2 v).length ≤ lam) ∧
    (insertCoverAndInherit cs qt inter).time ≤
      cs.length * (24 * Nat.log 2 (qt.tree.elements.card + 2 * cs.length + 2) + 24 + 2 * lam) := by
  dsimp only
  induction cs generalizing qt inter with
  | nil =>
    refine ⟨hqt, Finset.Subset.refl _, by simp [insertCoverAndInherit],
      fun c ↦ by simp [insertCoverAndInherit], hnd, hdec, hexact, hnm,
      fun _ _ ↦ by simp [insertCoverAndInherit], hlam, by simp [insertCoverAndInherit]⟩
  | cons c rest ih =>
    obtain ⟨hqt1_val, hqt1_st, hqt1_sub, _, hadd_nd, hadd_len, hadd_iff, hins_time⟩ :=
      qt.insertSquare_spec hqt c
    let qt1 := ⟪qt.insertSquare c⟫.1
    let added := ⟪qt.insertSquare c⟫.2
    let us := sortAddedByLevel added
    have hus_perm : us.Perm added := sortAddedByLevel_perm added
    have hus_nd : us.Nodup := hus_perm.nodup_iff.mpr hadd_nd
    have hus_len : us.length ≤ 2 := hus_perm.length_eq.symm ▸ hadd_len
    have hus_sorted : us.Pairwise (fun a b ↦ a.level ≤ b.level) := sortAddedByLevel_sorted hadd_len
    have hus_iff : ∀ v, v ∈ us ↔ v ∈ qt1.tree.elements ∧ v ∉ qt.tree.elements :=
      fun v ↦ (hus_perm.mem_iff).trans (hadd_iff v)
    have hqt1_card : qt1.tree.elements.card ≤ qt.tree.elements.card + 2 := by
      have hsub_u : qt1.tree.elements ⊆ qt.tree.elements ∪ us.toFinset := by
        intro v hv
        by_cases hvo : v ∈ qt.tree.elements
        · exact Finset.mem_union_left _ hvo
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr ((hus_iff v).mpr ⟨hv, hvo⟩))
      calc qt1.tree.elements.card
          ≤ (qt.tree.elements ∪ us.toFinset).card := Finset.card_le_card hsub_u
        _ ≤ qt.tree.elements.card + us.toFinset.card := Finset.card_union_le _ _
        _ ≤ qt.tree.elements.card + us.length := Nat.add_le_add_left (List.toFinset_card_le _) _
        _ ≤ qt.tree.elements.card + 2 := Nat.add_le_add_left hus_len _
    have hcov_in1 : ∀ s' ∈ segs, ∀ (hs' : s'.InOpenUnitSquareQs),
        ∀ c' ∈ coverCanonicalSquares s' hs', c' ∈ qt1.tree.elements :=
      fun s' hs' hsu' c' hc' ↦ hqt1_sub (hcov_in s' hs' hsu' c' hc')
    obtain ⟨hnd1, hdec1, hexact1, hnm1, hold1, hlam1, hinh_time⟩ :=
      inheritNodesInter_spec hqt1_val segs hcov_in1 us hus_nd
        (fun u hu ↦ ((hus_iff u).mp hu).1) hus_sorted inter hnd hdec
        (fun v hv hnu ↦ hexact v (by by_contra hno; exact hnu ((hus_iff v).mpr ⟨hv, hno⟩)))
        (fun v hv ↦ hnm v (fun h ↦ hv (hqt1_sub h)))
        (fun u hu ↦ hnm u ((hus_iff u).mp hu).2)
        (fun s' hs' hsu' c' hc' hu ↦ ((hus_iff c').mp hu).2 (hcov_in s' hs' hsu' c' hc'))
        lam (fun v hv hnu ↦ hlam v (by by_contra hno; exact hnu ((hus_iff v).mpr ⟨hv, hno⟩)))
    let inter1 := ⟪inheritNodesInter qt1 us inter⟫
    obtain ⟨hih_val, hih_sub, hih_card, hih_st, hih_nd, hih_dec, hih_ex, hih_nm, hih_old,
      hih_lam, hih_time⟩ :=
      ih hcov_in1 inter1 hqt1_val hnd1 hdec1 hexact1 hnm1 hlam1
    simp only [insertCoverAndInherit, ret_bind, time_bind, List.length_cons]
    refine ⟨hih_val, hqt1_sub.trans hih_sub,
      by change (insertCoverAndInherit rest qt1 inter1).ret.1.tree.elements.card ≤ _; omega,
      ?_, hih_nd, hih_dec, hih_ex, hih_nm, ?_, hih_lam, ?_⟩
    · intro x
      rw [hih_st x, hqt1_st, Finset.mem_insert, List.mem_cons]
      tauto
    · intro v hv
      rw [hih_old v (hqt1_sub hv)]
      exact hold1 v (fun h ↦ ((hus_iff v).mp h).2 hv)
    · have hlog1 : Nat.log 2 (qt.tree.elements.card + 2) ≤
          Nat.log 2 (qt.tree.elements.card + 2 * (rest.length + 1) + 2) :=
        Nat.log_mono_right (by omega)
      have hlog2 : Nat.log 2 (qt1.tree.elements.card + 2 * rest.length + 2) ≤
          Nat.log 2 (qt.tree.elements.card + 2 * (rest.length + 1) + 2) :=
        Nat.log_mono_right (by omega)
      have hinh2 : (inheritNodesInter qt1 us inter).time ≤ 2 * lam :=
        hinh_time.trans (Nat.mul_le_mul_right lam hus_len)
      have hih2 : (insertCoverAndInherit rest qt1 inter1).time ≤
          rest.length * (24 * Nat.log 2 (qt.tree.elements.card + 2 * (rest.length + 1) + 2) +
            24 + 2 * lam) :=
        hih_time.trans (Nat.mul_le_mul_left rest.length (by omega))
      change (qt.insertSquare c).time +
        ((inheritNodesInter qt1 us inter).time +
          (insertCoverAndInherit rest qt1 inter1).time) ≤ _
      have hmul : (rest.length + 1) *
          (24 * Nat.log 2 (qt.tree.elements.card + 2 * (rest.length + 1) + 2) + 24 + 2 * lam) =
          (24 * Nat.log 2 (qt.tree.elements.card + 2 * (rest.length + 1) + 2) + 24 + 2 * lam) +
          rest.length *
            (24 * Nat.log 2 (qt.tree.elements.card + 2 * (rest.length + 1) + 2) +
              24 + 2 * lam) := by
        ring
      omega

/-! ### Phase 2: Update Associated Lists (`assoc`) -/

/-- Phase 2 of Algorithm 3: prepend `s` to `assoc c` for every covering square `c`. -/
def updateAssocCover (s : Segment) :
    List CanonicalSquare → (CanonicalSquare → List Segment) →
      TimeM ℕ (CanonicalSquare → List Segment)
  | [], assoc => return assoc
  | c :: cs, assoc => do
    TimeM.tick 1
    updateAssocCover s cs (Function.update assoc c (s :: assoc c))

/-- Specification and time bound for Phase 2 (`updateAssocCover`). -/
theorem updateAssocCover_spec (s : Segment) (cs : List CanonicalSquare) (hnd : cs.Nodup)
    (assoc : CanonicalSquare → List Segment)
    (hfresh : ∀ c ∈ cs, s ∉ assoc c) :
    (∀ v, (assoc v).Nodup → (⟪updateAssocCover s cs assoc⟫ v).Nodup) ∧
    (∀ v t, t ∈ ⟪updateAssocCover s cs assoc⟫ v ↔ (t = s ∧ v ∈ cs) ∨ t ∈ assoc v) ∧
    (updateAssocCover s cs assoc).time = cs.length := by
  induction cs generalizing assoc with
  | nil =>
    refine ⟨fun v h ↦ by simpa [updateAssocCover] using h,
      fun v t ↦ by simp [updateAssocCover], rfl⟩
  | cons c rest ih =>
    rw [List.nodup_cons] at hnd
    have hfresh' : ∀ v ∈ rest, s ∉ Function.update assoc c (s :: assoc c) v := by
      intro v hv
      rw [Function.update_of_ne (fun (heq : v = c) ↦ hnd.1 (heq ▸ hv))]
      exact hfresh v (List.mem_cons_of_mem _ hv)
    obtain ⟨h1, h2, h3⟩ := ih hnd.2 (Function.update assoc c (s :: assoc c)) hfresh'
    simp only [updateAssocCover, ret_bind, time_bind, time_tick, List.length_cons]
    refine ⟨?_, ?_, by omega⟩
    · intro v hv
      apply h1 v
      by_cases hvc : v = c
      · subst hvc; rw [Function.update_self]
        exact List.nodup_cons.mpr ⟨hfresh v List.mem_cons_self, hv⟩
      · rw [Function.update_of_ne hvc]; exact hv
    · intro v t
      rw [h2 v t]
      by_cases hvc : v = c
      · rw [hvc, Function.update_self, List.mem_cons, List.mem_cons]; tauto
      · rw [Function.update_of_ne hvc, List.mem_cons]; simp [hvc]

/-! ### Phase 3: Ordered Push-Down (`insertDesc` & DFS over `DynQuadtree`) -/

private noncomputable def insertDesc (s : Segment) : List Segment → TimeM ℕ (List Segment)
  | [] => do TimeM.tick 1; return [s]
  | a :: as => do
    TimeM.tick 1
    if decide (a.length ≤ s.length) then
      return s :: a :: as
    else
      let rest ← insertDesc s as
      return a :: rest

private lemma insertDesc_spec (s : Segment) (L : List Segment) :
    ⟪insertDesc s L⟫.Perm (s :: L) ∧
    (L.Pairwise (fun a b ↦ b.length ≤ a.length) →
      ⟪insertDesc s L⟫.Pairwise (fun a b ↦ b.length ≤ a.length)) ∧
    (insertDesc s L).time ≤ L.length + 1 := by
  induction L with
  | nil => simp [insertDesc]
  | cons a as ih =>
    simp only [insertDesc, ret_bind, time_bind, time_tick, List.length_cons]
    split_ifs with hle
    · simp only [ret_pure, time_pure, add_zero]
      have hle' : a.length ≤ s.length := of_decide_eq_true hle
      refine ⟨List.Perm.refl _, ?_, by omega⟩
      intro hp
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨?_, List.pairwise_cons.mpr hp⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbs
      · exact hle'
      · exact (hp.1 b hbs).trans hle'
    · have hgt : s.length < a.length := not_le.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hle))
      simp only [ret_bind, ret_pure, time_bind, time_pure, add_zero]
      refine ⟨(ih.1.cons a).trans (List.Perm.swap s a as), ?_, by omega⟩
      intro hp
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨?_, ih.2.1 hp.2⟩
      intro b hb
      rw [ih.1.mem_iff, List.mem_cons] at hb
      rcases hb with rfl | hbs
      · exact hgt.le
      · exact hp.1 b hbs

private lemma dyn_children_disjoint_subtrees {qt : DynQuadtree} (hqt : qt.Valid)
    {p ch₁ ch₂ w : CanonicalSquare} (hpV : p ∈ qt.tree.elements)
    (h1 : ch₁ ∈ qt.children p) (h2 : ch₂ ∈ qt.children p) (hne : ch₁ ≠ ch₂)
    (hw1 : ch₁.toPath <+: w.toPath) (hw2 : ch₂.toPath <+: w.toPath) : False := by
  have hsub1 := CanonicalSquare.toSet_subset_iff_isPrefix.mpr hw1
  have hsub2 := CanonicalSquare.toSet_subset_iff_isPrefix.mpr hw2
  have hne_inter : (ch₁.toSet ∩ ch₂.toSet).Nonempty :=
    ⟨w.center, hsub1 (canonicalSquare_center_mem_toSet w),
      hsub2 (canonicalSquare_center_mem_toSet w)⟩
  obtain ⟨hc1V, hpc1⟩ := (hqt.children_iff p hpV ch₁).mp h1
  obtain ⟨hc2V, hpc2⟩ := (hqt.children_iff p hpV ch₂).mp h2
  have hc10 : ch₁ ≠ CanonicalSquare.root := by rintro rfl; rw [hqt.parent_root] at hpc1; cases hpc1
  have hc20 : ch₂ ≠ CanonicalSquare.root := by rintro rfl; rw [hqt.parent_root] at hpc2; cases hpc2
  obtain ⟨p1, _, hp1eq, hp1lt, hp1pre, hp1max⟩ := hqt.parent_spec ch₁ hc1V hc10
  obtain ⟨p2, _, hp2eq, hp2lt, hp2pre, hp2max⟩ := hqt.parent_spec ch₂ hc2V hc20
  rw [hpc1] at hp1eq; injection hp1eq with he1; subst he1
  rw [hpc2] at hp2eq; injection hp2eq with he2; subst he2
  rcases le_total ch₁.level ch₂.level with hlev | hlev
  · have hne' : (ch₂.toSet ∩ ch₁.toSet).Nonempty := Set.inter_comm ch₁.toSet ch₂.toSet ▸ hne_inter
    have hpre : ch₁.toPath <+: ch₂.toPath :=
      CanonicalSquare.toSet_subset_iff_isPrefix.mp (CanonicalSquare.laminar hne' hlev)
    have hch1_p := hp2max ch₁ hc1V hne hpre
    have heq := CanonicalSquare.toPath_injective
      (List.IsPrefix.eq_of_length hp1pre (le_antisymm hp1pre.length_le hch1_p.length_le))
    exact hp1lt.ne heq
  · have hpre : ch₂.toPath <+: ch₁.toPath :=
      CanonicalSquare.toSet_subset_iff_isPrefix.mp (CanonicalSquare.laminar hne_inter hlev)
    have hch2_p := hp1max ch₂ hc2V hne.symm hpre
    have heq := CanonicalSquare.toPath_injective
      (List.IsPrefix.eq_of_length hp2pre (le_antisymm hp2pre.length_le hch2_p.length_le))
    exact hp2lt.ne heq

private lemma dyn_exists_child_on_path {qt : DynQuadtree} (hqt : qt.Valid)
    {v w : CanonicalSquare} (hvV : v ∈ qt.tree.elements) (hwV : w ∈ qt.tree.elements)
    (hne : v ≠ w) (hpre : v.toPath <+: w.toPath) :
    ∃ ch ∈ qt.children v, ch.toPath <+: w.toPath := by
  obtain ⟨c, hcV, hvc, hcw, hvc_ne, hc_par⟩ := hqt.exists_shallowest_strict_desc hwV hpre hne
  have hc0 : c ≠ CanonicalSquare.root := by
    rintro rfl
    have := hvc.length_le
    simp only [CanonicalSquare.toPath_root, List.length_nil, CanonicalSquare.toPath_length] at this
    exact hvc_ne (CanonicalSquare.toPath_injective
      (List.IsPrefix.eq_of_length hvc (by simp [CanonicalSquare.toPath_length]; omega)))
  obtain ⟨par, hparV, hpar_eq, _, _, hpar_max⟩ := hqt.parent_spec c hcV hc0
  have h1 := hc_par par hparV hpar_eq
  have h2 := hpar_max v hvV hvc_ne hvc
  have heq : par = v := CanonicalSquare.toPath_injective
    (List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le))
  exact ⟨c, (hqt.children_iff v hvV c).mpr ⟨hcV, heq ▸ hpar_eq⟩, hcw⟩

private noncomputable def dynPushChildren (s : Segment)
    (go : CanonicalSquare → (CanonicalSquare → List Segment) → List CanonicalSquare →
      TimeM ℕ ((CanonicalSquare → List Segment) × List CanonicalSquare)) :
    List CanonicalSquare → (CanonicalSquare → List Segment) → List CanonicalSquare →
      TimeM ℕ ((CanonicalSquare → List Segment) × List CanonicalSquare)
  | [], inter, vis => return (inter, vis)
  | ch :: chs, inter, vis => do
    TimeM.tick 1
    if segIntersectsSquareBool s ch then
      let (inter1, vis1) ← go ch inter vis
      dynPushChildren s go chs inter1 vis1
    else
      dynPushChildren s go chs inter vis

private noncomputable def dynPushNode (qt : DynQuadtree) (s : Segment) :
    ℕ → CanonicalSquare → (CanonicalSquare → List Segment) → List CanonicalSquare →
      TimeM ℕ ((CanonicalSquare → List Segment) × List CanonicalSquare)
  | 0, _, inter, vis => return (inter, vis)
  | fuel + 1, v, inter, vis => do
    let l' ← insertDesc s (inter v)
    let inter1 := Function.update inter v l'
    dynPushChildren s (dynPushNode qt s fuel) (qt.children v) inter1 (v :: vis)

/-- Phase 3 of Algorithm 3: push `s` down intersecting subtrees of its covering squares. -/
noncomputable def dynPushCover (qt : DynQuadtree) (s : Segment) :
    List CanonicalSquare → (CanonicalSquare → List Segment) → List CanonicalSquare →
      TimeM ℕ ((CanonicalSquare → List Segment) × List CanonicalSquare)
  | [], inter, vis => return (inter, vis)
  | c :: cs, inter, vis => do
    TimeM.tick 1
    if segIntersectsSquareBool s c then
      let (inter1, vis1) ← dynPushNode qt s qt.tree.elements.card c inter vis
      dynPushCover qt s cs inter1 vis1
    else
      dynPushCover qt s cs inter vis

private lemma dynPushChildren_spec {qt : DynQuadtree} (hqt : qt.Valid) (s : Segment) (lam : ℕ)
    (go : CanonicalSquare → (CanonicalSquare → List Segment) → List CanonicalSquare →
      TimeM ℕ ((CanonicalSquare → List Segment) × List CanonicalSquare))
    {p : CanonicalSquare} (hpV : p ∈ qt.tree.elements)
    {chs : List CanonicalSquare} (hchs_sub : ∀ ch ∈ chs, ch ∈ qt.children p) (hchs_nd : chs.Nodup)
    (hgo : ∀ ch ∈ chs, (s.points ∩ ch.toSet).Nonempty →
      ∀ inter vis,
        (∀ w, (inter w).Nodup) →
        (∀ w, (inter w).Pairwise (fun a b ↦ b.length ≤ a.length)) →
        (∀ w, ch.toPath <+: w.toPath → s ∉ inter w) →
        (∀ w ∈ qt.tree.elements, ch.toPath <+: w.toPath → (inter w).length ≤ lam) →
        (∀ w, w ∉ qt.tree.elements → inter w = []) →
        vis.Nodup →
        (∀ w ∈ vis, ¬ ch.toPath <+: w.toPath) →
        let res := ⟪go ch inter vis⟫
        (∀ w, (res.1 w).Nodup) ∧
        (∀ w, (res.1 w).Pairwise (fun a b ↦ b.length ≤ a.length)) ∧
        (∀ w, (w ∈ qt.tree.elements ∧ ch.toPath <+: w.toPath ∧ (s.points ∩ w.toSet).Nonempty) →
          (res.1 w).Perm (s :: inter w)) ∧
        (∀ w, ¬ (w ∈ qt.tree.elements ∧ ch.toPath <+: w.toPath ∧ (s.points ∩ w.toSet).Nonempty) →
          res.1 w = inter w) ∧
        (∀ w, w ∉ qt.tree.elements → res.1 w = []) ∧
        res.2.Nodup ∧
        (∀ w, w ∈ res.2 ↔
          (w ∈ qt.tree.elements ∧ ch.toPath <+: w.toPath ∧ (s.points ∩ w.toSet).Nonempty) ∨
            w ∈ vis) ∧
        vis.length ≤ res.2.length ∧
        (go ch inter vis).time ≤ (lam + 5) * (res.2.length - vis.length))
    (inter : CanonicalSquare → List Segment) (vis : List CanonicalSquare)
    (hnd : ∀ w, (inter w).Nodup)
    (hdec : ∀ w, (inter w).Pairwise (fun a b ↦ b.length ≤ a.length))
    (hfresh : ∀ ch ∈ chs, ∀ w, ch.toPath <+: w.toPath → s ∉ inter w)
    (hlam : ∀ ch ∈ chs, ∀ w ∈ qt.tree.elements, ch.toPath <+: w.toPath → (inter w).length ≤ lam)
    (hnm : ∀ w, w ∉ qt.tree.elements → inter w = [])
    (hvis_nd : vis.Nodup)
    (hvis_disj : ∀ ch ∈ chs, ∀ w ∈ vis, ¬ ch.toPath <+: w.toPath) :
    let res := ⟪dynPushChildren s go chs inter vis⟫
    (∀ w, (res.1 w).Nodup) ∧
    (∀ w, (res.1 w).Pairwise (fun a b ↦ b.length ≤ a.length)) ∧
    (∀ w, (w ∈ qt.tree.elements ∧ (∃ ch ∈ chs, ch.toPath <+: w.toPath) ∧
        (s.points ∩ w.toSet).Nonempty) → (res.1 w).Perm (s :: inter w)) ∧
    (∀ w, ¬ (w ∈ qt.tree.elements ∧ (∃ ch ∈ chs, ch.toPath <+: w.toPath) ∧
        (s.points ∩ w.toSet).Nonempty) → res.1 w = inter w) ∧
    (∀ w, w ∉ qt.tree.elements → res.1 w = []) ∧
    res.2.Nodup ∧
    (∀ w, w ∈ res.2 ↔
      (w ∈ qt.tree.elements ∧ (∃ ch ∈ chs, ch.toPath <+: w.toPath) ∧
        (s.points ∩ w.toSet).Nonempty) ∨ w ∈ vis) ∧
    vis.length ≤ res.2.length ∧
    (dynPushChildren s go chs inter vis).time ≤
      chs.length + (lam + 5) * (res.2.length - vis.length) := by
  dsimp only
  induction chs generalizing inter vis with
  | nil =>
    refine ⟨hnd, hdec, fun _ h ↦ by simp at h, fun _ _ ↦ by simp [dynPushChildren], hnm, hvis_nd,
      fun w ↦ by simp [dynPushChildren], by simp [dynPushChildren], by simp [dynPushChildren]⟩
  | cons ch rest ih =>
    rw [List.nodup_cons] at hchs_nd
    have hch_mem : ch ∈ qt.children p := hchs_sub ch List.mem_cons_self
    have hrest_sub : ∀ c ∈ rest, c ∈ qt.children p :=
      fun c hc ↦ hchs_sub c (List.mem_cons_of_mem _ hc)
    have hgo_rest : ∀ c ∈ rest, _ := fun c hc ↦ hgo c (List.mem_cons_of_mem _ hc)
    simp only [dynPushChildren, ret_bind, time_bind, time_tick, List.length_cons]
    split_ifs with hinter
    · simp only [ret_bind, time_bind]
      have hinter' := (segIntersectsSquareBool_eq_true _ _).mp hinter
      obtain ⟨h1_nd, h1_dec, h1_perm, h1_eq, h1_nm, h1_vnd, h1_vmem, h1_vlen, h1_time⟩ :=
        hgo ch List.mem_cons_self hinter' inter vis hnd hdec (hfresh ch List.mem_cons_self)
          (hlam ch List.mem_cons_self) hnm hvis_nd (hvis_disj ch List.mem_cons_self)
      let res1 := ⟪go ch inter vis⟫
      have hdisj_ch : ∀ c ∈ rest, ∀ w : CanonicalSquare,
          ch.toPath <+: w.toPath → ¬ c.toPath <+: w.toPath := by
        intro c hc w hchw hcw
        exact dyn_children_disjoint_subtrees hqt hpV hch_mem (hrest_sub c hc)
          (fun h ↦ hchs_nd.1 (h ▸ hc)) hchw hcw
      have h1_eq_rest : ∀ c ∈ rest, ∀ w, c.toPath <+: w.toPath → res1.1 w = inter w := by
        intro c hc w hcw
        exact h1_eq w (fun ⟨_, hchw, _⟩ ↦ hdisj_ch c hc w hchw hcw)
      have hfresh1 : ∀ c ∈ rest, ∀ w, c.toPath <+: w.toPath → s ∉ res1.1 w := by
        intro c hc w hcw
        rw [h1_eq_rest c hc w hcw]
        exact hfresh c (List.mem_cons_of_mem _ hc) w hcw
      have hlam1 : ∀ c ∈ rest, ∀ w ∈ qt.tree.elements, c.toPath <+: w.toPath →
          (res1.1 w).length ≤ lam := by
        intro c hc w hw hcw
        rw [h1_eq_rest c hc w hcw]
        exact hlam c (List.mem_cons_of_mem _ hc) w hw hcw
      have hvis_disj1 : ∀ c ∈ rest, ∀ w ∈ res1.2, ¬ c.toPath <+: w.toPath := by
        intro c hc w hw hcw
        rcases (h1_vmem w).mp hw with ⟨_, hchw, _⟩ | hwv
        · exact hdisj_ch c hc w hchw hcw
        · exact hvis_disj c (List.mem_cons_of_mem _ hc) w hwv hcw
      obtain ⟨h2_nd, h2_dec, h2_perm, h2_eq, h2_nm, h2_vnd, h2_vmem, h2_vlen, h2_time⟩ :=
        ih hrest_sub hchs_nd.2 hgo_rest res1.1 res1.2 h1_nd h1_dec hfresh1 hlam1 h1_nm h1_vnd
          hvis_disj1
      refine ⟨h2_nd, h2_dec, ?_, ?_, h2_nm, h2_vnd, ?_, h1_vlen.trans h2_vlen, ?_⟩
      · intro w ⟨hwV, ⟨c, hc, hcw⟩, hwint⟩
        rcases List.mem_cons.mp hc with rfl | hcrest
        · have hnot_rest : ¬ (w ∈ qt.tree.elements ∧ (∃ c' ∈ rest, c'.toPath <+: w.toPath) ∧
              (s.points ∩ w.toSet).Nonempty) := by
            rintro ⟨_, ⟨c', hc', hc'w⟩, _⟩
            exact hdisj_ch c' hc' w hcw hc'w
          rw [h2_eq w hnot_rest]
          exact h1_perm w ⟨hwV, hcw, hwint⟩
        · have hperm := h2_perm w ⟨hwV, ⟨c, hcrest, hcw⟩, hwint⟩
          rwa [h1_eq_rest c hcrest w hcw] at hperm
      · intro w hnot
        have hnot1 : ¬ (w ∈ qt.tree.elements ∧ ch.toPath <+: w.toPath ∧
            (s.points ∩ w.toSet).Nonempty) :=
          fun ⟨h1, h2, h3⟩ ↦ hnot ⟨h1, ⟨ch, List.mem_cons_self, h2⟩, h3⟩
        have hnot2 : ¬ (w ∈ qt.tree.elements ∧ (∃ c ∈ rest, c.toPath <+: w.toPath) ∧
            (s.points ∩ w.toSet).Nonempty) :=
          fun ⟨h1, ⟨c, hc, h2⟩, h3⟩ ↦ hnot ⟨h1, ⟨c, List.mem_cons_of_mem _ hc, h2⟩, h3⟩
        rw [h2_eq w hnot2, h1_eq w hnot1]
      · intro w
        rw [h2_vmem w, h1_vmem w]
        constructor
        · rintro (⟨h1, ⟨c, hc, h2⟩, h3⟩ | ⟨h1, h2, h3⟩ | hv)
          · exact Or.inl ⟨h1, ⟨c, List.mem_cons_of_mem _ hc, h2⟩, h3⟩
          · exact Or.inl ⟨h1, ⟨ch, List.mem_cons_self, h2⟩, h3⟩
          · exact Or.inr hv
        · rintro (⟨h1, ⟨c, hc, h2⟩, h3⟩ | hv)
          · rcases List.mem_cons.mp hc with rfl | hcrest
            · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
            · exact Or.inl ⟨h1, ⟨c, hcrest, h2⟩, h3⟩
          · exact Or.inr (Or.inr hv)
      · dsimp only [res1] at h2_vlen h2_time
        have hmul : (lam + 5) * (res1.2.length - vis.length) +
            (lam + 5) * (⟪dynPushChildren s go rest res1.1 res1.2⟫.2.length - res1.2.length) =
            (lam + 5) * (⟪dynPushChildren s go rest res1.1 res1.2⟫.2.length - vis.length) := by
          rw [← Nat.mul_add]
          congr 1; dsimp only [res1]; omega
        dsimp only [res1] at hmul
        omega
    · have hnot_inter : ¬ (s.points ∩ ch.toSet).Nonempty := fun h ↦
        hinter ((segIntersectsSquareBool_eq_true _ _).mpr h)
      obtain ⟨h2_nd, h2_dec, h2_perm, h2_eq, h2_nm, h2_vnd, h2_vmem, h2_vlen, h2_time⟩ :=
        ih hrest_sub hchs_nd.2 hgo_rest inter vis hnd hdec
          (fun c hc ↦ hfresh c (List.mem_cons_of_mem _ hc))
          (fun c hc ↦ hlam c (List.mem_cons_of_mem _ hc)) hnm hvis_nd
          (fun c hc ↦ hvis_disj c (List.mem_cons_of_mem _ hc))
      have hno_ch : ∀ w : CanonicalSquare,
          ch.toPath <+: w.toPath → ¬ (s.points ∩ w.toSet).Nonempty := by
        intro w hpre ⟨x, hxs, hxw⟩
        exact hnot_inter ⟨x, hxs, CanonicalSquare.toSet_subset_iff_isPrefix.mpr hpre hxw⟩
      refine ⟨h2_nd, h2_dec, ?_, ?_, h2_nm, h2_vnd, ?_, h2_vlen, by omega⟩
      · intro w ⟨hwV, ⟨c, hc, hcw⟩, hwint⟩
        rcases List.mem_cons.mp hc with rfl | hcrest
        · exact (hno_ch w hcw hwint).elim
        · exact h2_perm w ⟨hwV, ⟨c, hcrest, hcw⟩, hwint⟩
      · intro w hnot
        exact h2_eq w (fun ⟨h1, ⟨c, hc, h2⟩, h3⟩ ↦
          hnot ⟨h1, ⟨c, List.mem_cons_of_mem _ hc, h2⟩, h3⟩)
      · intro w
        rw [h2_vmem w]
        constructor
        · rintro (⟨h1, ⟨c, hc, h2⟩, h3⟩ | hv)
          · exact Or.inl ⟨h1, ⟨c, List.mem_cons_of_mem _ hc, h2⟩, h3⟩
          · exact Or.inr hv
        · rintro (⟨h1, ⟨c, hc, h2⟩, h3⟩ | hv)
          · rcases List.mem_cons.mp hc with rfl | hcrest
            · exact (hno_ch w h2 h3).elim
            · exact Or.inl ⟨h1, ⟨c, hcrest, h2⟩, h3⟩
          · exact Or.inr hv

private lemma dynPushNode_spec {qt : DynQuadtree} (hqt : qt.Valid) (s : Segment) (lam : ℕ) :
    ∀ (fuel : ℕ) (v : CanonicalSquare),
      v ∈ qt.tree.elements →
      (qt.tree.elements.filter (v < ·)).card + 1 ≤ fuel →
      (s.points ∩ v.toSet).Nonempty →
      ∀ inter vis,
        (∀ w, (inter w).Nodup) →
        (∀ w, (inter w).Pairwise (fun a b ↦ b.length ≤ a.length)) →
        (∀ w, v.toPath <+: w.toPath → s ∉ inter w) →
        (∀ w ∈ qt.tree.elements, v.toPath <+: w.toPath → (inter w).length ≤ lam) →
        (∀ w, w ∉ qt.tree.elements → inter w = []) →
        vis.Nodup →
        (∀ w ∈ vis, ¬ v.toPath <+: w.toPath) →
        let res := ⟪dynPushNode qt s fuel v inter vis⟫
        (∀ w, (res.1 w).Nodup) ∧
        (∀ w, (res.1 w).Pairwise (fun a b ↦ b.length ≤ a.length)) ∧
        (∀ w, (w ∈ qt.tree.elements ∧ v.toPath <+: w.toPath ∧ (s.points ∩ w.toSet).Nonempty) →
          (res.1 w).Perm (s :: inter w)) ∧
        (∀ w, ¬ (w ∈ qt.tree.elements ∧ v.toPath <+: w.toPath ∧ (s.points ∩ w.toSet).Nonempty) →
          res.1 w = inter w) ∧
        (∀ w, w ∉ qt.tree.elements → res.1 w = []) ∧
        res.2.Nodup ∧
        (∀ w, w ∈ res.2 ↔
          (w ∈ qt.tree.elements ∧ v.toPath <+: w.toPath ∧ (s.points ∩ w.toSet).Nonempty) ∨
            w ∈ vis) ∧
        vis.length + 1 ≤ res.2.length ∧
        (dynPushNode qt s fuel v inter vis).time ≤ (lam + 5) * (res.2.length - vis.length) := by
  intro fuel
  induction fuel with
  | zero => intro v _ hfuel; omega
  | succ fuel ih =>
    intro v hvV hfuel hvint inter vis hnd hdec hfresh hlam hnm hvis_nd hvis_disj
    have hins := insertDesc_spec s (inter v)
    let l' := ⟪insertDesc s (inter v)⟫
    let inter1 := Function.update inter v l'
    have hch_lt : ∀ ch ∈ qt.children v,
        v < ch ∧ v.toPath <+: ch.toPath ∧ ch ∈ qt.tree.elements := by
      intro ch hch
      obtain ⟨hchV, hpar⟩ := (hqt.children_iff v hvV ch).mp hch
      have hch0 : ch ≠ CanonicalSquare.root := by
        rintro rfl; rw [hqt.parent_root] at hpar; cases hpar
      obtain ⟨p', _, hp'eq, hplt, hppre, _⟩ := hqt.parent_spec ch hchV hch0
      rw [hpar] at hp'eq; injection hp'eq with heq; subst heq
      exact ⟨hplt, hppre, hchV⟩
    have hgo : ∀ ch ∈ qt.children v, (s.points ∩ ch.toSet).Nonempty →
        ∀ (inter' : CanonicalSquare → List Segment) (vis' : List CanonicalSquare),
          (∀ w, (inter' w).Nodup) →
          (∀ w, (inter' w).Pairwise (fun a b ↦ b.length ≤ a.length)) →
          (∀ w, ch.toPath <+: w.toPath → s ∉ inter' w) →
          (∀ w ∈ qt.tree.elements, ch.toPath <+: w.toPath → (inter' w).length ≤ lam) →
          (∀ w, w ∉ qt.tree.elements → inter' w = []) →
          vis'.Nodup →
          (∀ w ∈ vis', ¬ ch.toPath <+: w.toPath) →
          let res := ⟪dynPushNode qt s fuel ch inter' vis'⟫
          (∀ w, (res.1 w).Nodup) ∧
          (∀ w, (res.1 w).Pairwise (fun a b ↦ b.length ≤ a.length)) ∧
          (∀ w, (w ∈ qt.tree.elements ∧ ch.toPath <+: w.toPath ∧ (s.points ∩ w.toSet).Nonempty) →
            (res.1 w).Perm (s :: inter' w)) ∧
          (∀ w, ¬ (w ∈ qt.tree.elements ∧ ch.toPath <+: w.toPath ∧ (s.points ∩ w.toSet).Nonempty) →
            res.1 w = inter' w) ∧
          (∀ w, w ∉ qt.tree.elements → res.1 w = []) ∧
          res.2.Nodup ∧
          (∀ w, w ∈ res.2 ↔
            (w ∈ qt.tree.elements ∧ ch.toPath <+: w.toPath ∧ (s.points ∩ w.toSet).Nonempty) ∨
              w ∈ vis') ∧
          vis'.length ≤ res.2.length ∧
          (dynPushNode qt s fuel ch inter' vis').time ≤
            (lam + 5) * (res.2.length - vis'.length) := by
      intro ch hch hchint inter' vis' h1 h2 h3 h4 h5 h6 h7
      obtain ⟨hlt, _, hchV⟩ := hch_lt ch hch
      have hcard_lt : (qt.tree.elements.filter (ch < ·)).card <
          (qt.tree.elements.filter (v < ·)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, lt_trans hlt hx.2⟩
        · have hmem : ch ∈ qt.tree.elements.filter (v < ·) := Finset.mem_filter.mpr ⟨hchV, hlt⟩
          rw [← heq, Finset.mem_filter] at hmem
          exact lt_irrefl _ hmem.2
      have hrec := ih ch hchV (by omega) hchint inter' vis' h1 h2 h3 h4 h5 h6 h7
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.1, by omega, hrec.2.2.2.2.2.2.2.2⟩
    have hnd1 : ∀ w, (inter1 w).Nodup := by
      intro w
      by_cases hwv : w = v
      · rw [hwv]; simp only [inter1, Function.update_self]
        exact hins.1.nodup_iff.mpr (List.nodup_cons.mpr ⟨hfresh v (List.prefix_refl _), hnd v⟩)
      · simp [inter1, hwv, hnd w]
    have hdec1 : ∀ w, (inter1 w).Pairwise (fun a b ↦ b.length ≤ a.length) := by
      intro w
      by_cases hwv : w = v
      · rw [hwv]; simp only [inter1, Function.update_self]; exact hins.2.1 (hdec v)
      · simp [inter1, hwv, hdec w]
    have hch_ne_v : ∀ ch ∈ qt.children v, ∀ w, ch.toPath <+: w.toPath → w ≠ v := by
      intro ch hch w hcw hwv
      subst hwv
      obtain ⟨hlt, _, _⟩ := hch_lt ch hch
      exact not_lt_of_ge (CanonicalSquare.le_of_isPrefix hcw) hlt
    have hfresh1 : ∀ ch ∈ qt.children v, ∀ w, ch.toPath <+: w.toPath → s ∉ inter1 w := by
      intro ch hch w hcw
      rw [show inter1 w = inter w from Function.update_of_ne (hch_ne_v ch hch w hcw) ..]
      exact hfresh w ((hch_lt ch hch).2.1.trans hcw)
    have hlam1 : ∀ ch ∈ qt.children v, ∀ w ∈ qt.tree.elements, ch.toPath <+: w.toPath →
        (inter1 w).length ≤ lam := by
      intro ch hch w hw hcw
      rw [show inter1 w = inter w from Function.update_of_ne (hch_ne_v ch hch w hcw) ..]
      exact hlam w hw ((hch_lt ch hch).2.1.trans hcw)
    have hnm1 : ∀ w, w ∉ qt.tree.elements → inter1 w = [] := by
      intro w hw
      have hwv : w ≠ v := fun h ↦ hw (h ▸ hvV)
      simp [inter1, hwv, hnm w hw]
    have hvis_nd1 : (v :: vis).Nodup :=
      List.nodup_cons.mpr ⟨fun h ↦ hvis_disj v h (List.prefix_refl _), hvis_nd⟩
    have hvis_disj1 : ∀ ch ∈ qt.children v, ∀ w ∈ v :: vis, ¬ ch.toPath <+: w.toPath := by
      intro ch hch w hw hcw
      rcases List.mem_cons.mp hw with rfl | hwv
      · exact hch_ne_v ch hch w hcw rfl
      · exact hvis_disj w hwv ((hch_lt ch hch).2.1.trans hcw)
    obtain ⟨hc_nd, hc_dec, hc_perm, hc_eq, hc_nm, hc_vnd, hc_vmem, hc_vlen, hc_time⟩ :=
      dynPushChildren_spec hqt s lam (dynPushNode qt s fuel) hvV (fun _ h ↦ h)
        (hqt.children_nodup v) hgo inter1 (v :: vis) hnd1 hdec1 hfresh1 hlam1 hnm1 hvis_nd1
        hvis_disj1
    have hstep_ret : ⟪dynPushNode qt s (fuel + 1) v inter vis⟫ =
        ⟪dynPushChildren s (dynPushNode qt s fuel) (qt.children v) inter1 (v :: vis)⟫ := by
      simp [dynPushNode, inter1, l']
    have hstep_time : (dynPushNode qt s (fuel + 1) v inter vis).time =
        (insertDesc s (inter v)).time +
        (dynPushChildren s (dynPushNode qt s fuel) (qt.children v) inter1 (v :: vis)).time := by
      simp [dynPushNode, inter1, l']
    rw [hstep_ret, hstep_time]
    have hchild_iff : ∀ w ∈ qt.tree.elements, w ≠ v →
        ((∃ ch ∈ qt.children v, ch.toPath <+: w.toPath) ↔ v.toPath <+: w.toPath) := by
      intro w hwV hwv
      constructor
      · rintro ⟨ch, hch, hcw⟩; exact (hch_lt ch hch).2.1.trans hcw
      · intro hvw; exact dyn_exists_child_on_path hqt hvV hwV hwv.symm hvw
    refine ⟨hc_nd, hc_dec, ?_, ?_, hc_nm, hc_vnd, ?_, by simpa using hc_vlen, ?_⟩
    · intro w ⟨hwV, hvw, hwint⟩
      by_cases hwv : w = v
      · subst hwv
        have hnot_ch : ¬ (w ∈ qt.tree.elements ∧ (∃ ch ∈ qt.children w, ch.toPath <+: w.toPath) ∧
            (s.points ∩ w.toSet).Nonempty) := by
          rintro ⟨_, ⟨ch, hch, hcw⟩, _⟩; exact hch_ne_v ch hch w hcw rfl
        rw [hc_eq w hnot_ch]
        simpa [inter1] using hins.1
      · have hperm := hc_perm w ⟨hwV, (hchild_iff w hwV hwv).mpr hvw, hwint⟩
        rwa [show inter1 w = inter w from Function.update_of_ne hwv ..] at hperm
    · intro w hnot
      have hwv : w ≠ v := by
        rintro rfl; exact hnot ⟨hvV, List.prefix_refl _, hvint⟩
      have hnot_ch : ¬ (w ∈ qt.tree.elements ∧ (∃ ch ∈ qt.children v, ch.toPath <+: w.toPath) ∧
          (s.points ∩ w.toSet).Nonempty) := by
        rintro ⟨hwV, hch, hwint⟩
        exact hnot ⟨hwV, (hchild_iff w hwV hwv).mp hch, hwint⟩
      rw [hc_eq w hnot_ch]
      exact Function.update_of_ne hwv ..
    · intro w
      rw [hc_vmem w, List.mem_cons]
      by_cases hwv : w = v
      · subst w
        constructor
        · rintro (⟨_, ⟨ch, hch, hcw⟩, _⟩ | _ | hv)
          · exact (hch_ne_v ch hch v hcw rfl).elim
          · exact Or.inl ⟨hvV, List.prefix_refl _, hvint⟩
          · exact Or.inr hv
        · rintro (_ | hv)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hv)
      · constructor
        · rintro (⟨hwV, hch, hwint⟩ | heq | hv)
          · exact Or.inl ⟨hwV, (hchild_iff w hwV hwv).mp hch, hwint⟩
          · exact (hwv heq).elim
          · exact Or.inr hv
        · rintro (⟨hwV, hvw, hwint⟩ | hv)
          · exact Or.inl ⟨hwV, (hchild_iff w hwV hwv).mpr hvw, hwint⟩
          · exact Or.inr (Or.inr hv)
    · have hv_len : (inter v).length ≤ lam := hlam v hvV (List.prefix_refl _)
      have h4 : (qt.children v).length ≤ 4 := hqt.children_length_le v
      simp only [List.length_cons] at hc_vlen hc_time
      have hdiff :
          (⟪dynPushChildren s (dynPushNode qt s fuel) (qt.children v) inter1 (v :: vis)⟫.2.length -
          vis.length) =
          (⟪dynPushChildren s (dynPushNode qt s fuel) (qt.children v) inter1 (v :: vis)⟫.2.length -
            (vis.length + 1)) + 1 := by omega
      rw [hdiff, Nat.mul_add, Nat.mul_one]
      have hins_t := hins.2.2
      omega

/-- Specification and time bound for Phase 3 (`dynPushCover`). -/
theorem dynPushCover_spec {qt : DynQuadtree} (hqt : qt.Valid) (s : Segment) (lam : ℕ)
    (cs : List CanonicalSquare) (hcs_in : ∀ c ∈ cs, c ∈ qt.tree.elements)
    (hcs_disj : cs.Pairwise (fun u v ↦
      ∀ w : CanonicalSquare, ¬ (u.toPath <+: w.toPath ∧ v.toPath <+: w.toPath)))
    (inter : CanonicalSquare → List Segment) (vis : List CanonicalSquare)
    (hnd : ∀ w, (inter w).Nodup)
    (hdec : ∀ w, (inter w).Pairwise (fun a b ↦ b.length ≤ a.length))
    (hfresh : ∀ c ∈ cs, ∀ w, c.toPath <+: w.toPath → s ∉ inter w)
    (hlam : ∀ c ∈ cs, ∀ w ∈ qt.tree.elements, c.toPath <+: w.toPath → (inter w).length ≤ lam)
    (hnm : ∀ w, w ∉ qt.tree.elements → inter w = [])
    (hvis_nd : vis.Nodup)
    (hvis_disj : ∀ c ∈ cs, ∀ w ∈ vis, ¬ c.toPath <+: w.toPath) :
    let res := ⟪dynPushCover qt s cs inter vis⟫
    (∀ w, (res.1 w).Nodup) ∧
    (∀ w, (res.1 w).Pairwise (fun a b ↦ b.length ≤ a.length)) ∧
    (∀ w, (w ∈ qt.tree.elements ∧ (∃ c ∈ cs, c.toPath <+: w.toPath) ∧
        (s.points ∩ w.toSet).Nonempty) → (res.1 w).Perm (s :: inter w)) ∧
    (∀ w, ¬ (w ∈ qt.tree.elements ∧ (∃ c ∈ cs, c.toPath <+: w.toPath) ∧
        (s.points ∩ w.toSet).Nonempty) → res.1 w = inter w) ∧
    (∀ w, w ∉ qt.tree.elements → res.1 w = []) ∧
    res.2.Nodup ∧
    (∀ w, w ∈ res.2 ↔
      (w ∈ qt.tree.elements ∧ (∃ c ∈ cs, c.toPath <+: w.toPath) ∧
        (s.points ∩ w.toSet).Nonempty) ∨ w ∈ vis) ∧
    vis.length ≤ res.2.length ∧
    (dynPushCover qt s cs inter vis).time ≤
      cs.length + (lam + 5) * (res.2.length - vis.length) := by
  dsimp only
  induction cs generalizing inter vis with
  | nil =>
    refine ⟨hnd, hdec, fun _ h ↦ by simp at h, fun _ _ ↦ by simp [dynPushCover], hnm, hvis_nd,
      fun w ↦ by simp [dynPushCover], by simp [dynPushCover], by simp [dynPushCover]⟩
  | cons c rest ih =>
    rw [List.pairwise_cons] at hcs_disj
    have hcV : c ∈ qt.tree.elements := hcs_in c List.mem_cons_self
    have hrest_in : ∀ c' ∈ rest, c' ∈ qt.tree.elements :=
      fun c' hc' ↦ hcs_in c' (List.mem_cons_of_mem _ hc')
    simp only [dynPushCover, ret_bind, time_bind, time_tick, List.length_cons]
    split_ifs with hinter
    · simp only [ret_bind, time_bind]
      have hinter' := (segIntersectsSquareBool_eq_true _ _).mp hinter
      have hfuel : (qt.tree.elements.filter (c < ·)).card + 1 ≤ qt.tree.elements.card := by
        have hlt : (qt.tree.elements.filter (c < ·)).card < qt.tree.elements.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
          have hc_in : c ∈ qt.tree.elements.filter (c < ·) := by rwa [heq]
          exact lt_irrefl _ (Finset.mem_filter.mp hc_in).2
        omega
      obtain ⟨h1_nd, h1_dec, h1_perm, h1_eq, h1_nm, h1_vnd, h1_vmem, h1_vlen, h1_time⟩ :=
        dynPushNode_spec hqt s lam qt.tree.elements.card c hcV hfuel hinter' inter vis
          hnd hdec (hfresh c List.mem_cons_self) (hlam c List.mem_cons_self) hnm hvis_nd
          (hvis_disj c List.mem_cons_self)
      let res1 := ⟪dynPushNode qt s qt.tree.elements.card c inter vis⟫
      have h1_eq_rest : ∀ c' ∈ rest, ∀ w, c'.toPath <+: w.toPath → res1.1 w = inter w := by
        intro c' hc' w hc'w
        exact h1_eq w (fun ⟨_, hcw, _⟩ ↦ hcs_disj.1 c' hc' w ⟨hcw, hc'w⟩)
      have hfresh1 : ∀ c' ∈ rest, ∀ w, c'.toPath <+: w.toPath → s ∉ res1.1 w := by
        intro c' hc' w hc'w
        rw [h1_eq_rest c' hc' w hc'w]
        exact hfresh c' (List.mem_cons_of_mem _ hc') w hc'w
      have hlam1 : ∀ c' ∈ rest, ∀ w ∈ qt.tree.elements, c'.toPath <+: w.toPath →
          (res1.1 w).length ≤ lam := by
        intro c' hc' w hw hc'w
        rw [h1_eq_rest c' hc' w hc'w]
        exact hlam c' (List.mem_cons_of_mem _ hc') w hw hc'w
      have hvis_disj1 : ∀ c' ∈ rest, ∀ w ∈ res1.2, ¬ c'.toPath <+: w.toPath := by
        intro c' hc' w hw hc'w
        rcases (h1_vmem w).mp hw with ⟨_, hcw, _⟩ | hwv
        · exact hcs_disj.1 c' hc' w ⟨hcw, hc'w⟩
        · exact hvis_disj c' (List.mem_cons_of_mem _ hc') w hwv hc'w
      obtain ⟨h2_nd, h2_dec, h2_perm, h2_eq, h2_nm, h2_vnd, h2_vmem, h2_vlen, h2_time⟩ :=
        ih hrest_in hcs_disj.2 res1.1 res1.2 h1_nd h1_dec hfresh1 hlam1 h1_nm h1_vnd hvis_disj1
      dsimp only [res1] at h2_vlen h2_time
      refine ⟨h2_nd, h2_dec, ?_, ?_, h2_nm, h2_vnd, ?_, by omega, ?_⟩
      · intro w ⟨hwV, ⟨c', hc', hc'w⟩, hwint⟩
        rcases List.mem_cons.mp hc' with rfl | hcrest
        · have hnot_rest : ¬ (w ∈ qt.tree.elements ∧ (∃ c'' ∈ rest, c''.toPath <+: w.toPath) ∧
              (s.points ∩ w.toSet).Nonempty) := by
            rintro ⟨_, ⟨c'', hc'', hc''w⟩, _⟩
            exact hcs_disj.1 c'' hc'' w ⟨hc'w, hc''w⟩
          rw [h2_eq w hnot_rest]
          exact h1_perm w ⟨hwV, hc'w, hwint⟩
        · have hperm := h2_perm w ⟨hwV, ⟨c', hcrest, hc'w⟩, hwint⟩
          rwa [h1_eq_rest c' hcrest w hc'w] at hperm
      · intro w hnot
        have hnot1 : ¬ (w ∈ qt.tree.elements ∧ c.toPath <+: w.toPath ∧
            (s.points ∩ w.toSet).Nonempty) :=
          fun ⟨h1, h2, h3⟩ ↦ hnot ⟨h1, ⟨c, List.mem_cons_self, h2⟩, h3⟩
        have hnot2 : ¬ (w ∈ qt.tree.elements ∧ (∃ c' ∈ rest, c'.toPath <+: w.toPath) ∧
            (s.points ∩ w.toSet).Nonempty) :=
          fun ⟨h1, ⟨c', hc', h2⟩, h3⟩ ↦ hnot ⟨h1, ⟨c', List.mem_cons_of_mem _ hc', h2⟩, h3⟩
        rw [h2_eq w hnot2, h1_eq w hnot1]
      · intro w
        rw [h2_vmem w, h1_vmem w]
        constructor
        · rintro (⟨h1, ⟨c', hc', h2⟩, h3⟩ | ⟨h1, h2, h3⟩ | hv)
          · exact Or.inl ⟨h1, ⟨c', List.mem_cons_of_mem _ hc', h2⟩, h3⟩
          · exact Or.inl ⟨h1, ⟨c, List.mem_cons_self, h2⟩, h3⟩
          · exact Or.inr hv
        · rintro (⟨h1, ⟨c', hc', h2⟩, h3⟩ | hv)
          · rcases List.mem_cons.mp hc' with rfl | hcrest
            · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
            · exact Or.inl ⟨h1, ⟨c', hcrest, h2⟩, h3⟩
          · exact Or.inr (Or.inr hv)
      · have hmul : (lam + 5) * (res1.2.length - vis.length) +
            (lam + 5) * (⟪dynPushCover qt s rest res1.1 res1.2⟫.2.length - res1.2.length) =
            (lam + 5) * (⟪dynPushCover qt s rest res1.1 res1.2⟫.2.length - vis.length) := by
          rw [← Nat.mul_add]; congr 1; dsimp only [res1]; omega
        dsimp only [res1] at hmul
        omega
    · have hnot_inter : ¬ (s.points ∩ c.toSet).Nonempty := fun h ↦
        hinter ((segIntersectsSquareBool_eq_true _ _).mpr h)
      obtain ⟨h2_nd, h2_dec, h2_perm, h2_eq, h2_nm, h2_vnd, h2_vmem, h2_vlen, h2_time⟩ :=
        ih hrest_in hcs_disj.2 inter vis hnd hdec
          (fun c' hc' ↦ hfresh c' (List.mem_cons_of_mem _ hc'))
          (fun c' hc' ↦ hlam c' (List.mem_cons_of_mem _ hc')) hnm hvis_nd
          (fun c' hc' ↦ hvis_disj c' (List.mem_cons_of_mem _ hc'))
      have hno_c : ∀ w : CanonicalSquare,
          c.toPath <+: w.toPath → ¬ (s.points ∩ w.toSet).Nonempty := by
        intro w hpre ⟨x, hxs, hxw⟩
        exact hnot_inter ⟨x, hxs, CanonicalSquare.toSet_subset_iff_isPrefix.mpr hpre hxw⟩
      refine ⟨h2_nd, h2_dec, ?_, ?_, h2_nm, h2_vnd, ?_, h2_vlen, by omega⟩
      · intro w ⟨hwV, ⟨c', hc', hc'w⟩, hwint⟩
        rcases List.mem_cons.mp hc' with rfl | hcrest
        · exact (hno_c w hc'w hwint).elim
        · exact h2_perm w ⟨hwV, ⟨c', hcrest, hc'w⟩, hwint⟩
      · intro w hnot
        exact h2_eq w (fun ⟨h1, ⟨c', hc', h2⟩, h3⟩ ↦
          hnot ⟨h1, ⟨c', List.mem_cons_of_mem _ hc', h2⟩, h3⟩)
      · intro w
        rw [h2_vmem w]
        constructor
        · rintro (⟨h1, ⟨c', hc', h2⟩, h3⟩ | hv)
          · exact Or.inl ⟨h1, ⟨c', List.mem_cons_of_mem _ hc', h2⟩, h3⟩
          · exact Or.inr hv
        · rintro (⟨h1, ⟨c', hc', h2⟩, h3⟩ | hv)
          · rcases List.mem_cons.mp hc' with rfl | hcrest
            · exact (hno_c w h2 h3).elim
            · exact Or.inl ⟨h1, ⟨c', hcrest, h2⟩, h3⟩
          · exact Or.inr hv

end Papers.arxiv_2211_07039
