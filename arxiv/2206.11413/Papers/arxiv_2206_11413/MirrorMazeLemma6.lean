module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Reflections in an
   octagonal mirror maze", arXiv:2206.11413, https://arxiv.org/abs/2206.11413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11413.MirrorMazeReduction
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Partial IET Construction and Slot Geometry (Lemma 6 Construction)

This module constructs the equivalent partial integer interval exchange transformation
`mazeToPartialIET` of Section 4 (**Lemma 6**, `lem:equiv-partial`) of David Eppstein's
*Reflections in an octagonal mirror maze* (`arXiv:2206.11413`) and proves its structural invariants:

* Geometric origin and `D4` orientation decoding (`slotOrigin`, `slotDir`, `slot_valid_for_ray`).
* Injectivity of reflected target slots (`reflection_target_injective`) and correspondence with
  the exact ray shooter (`reflection_slot_of_shootRay`).
* Band validity, disjointness of source and target intervals, and soundness of `bandForGap` and
  `mazeToPartialIETBands` (`bandForGap_spec`, `mazeToPartialIETBands_spec`).
* Packaging into `mazeToPartialIET : PartialIET` with `≤ 24 n + 9` bands, range `≤ 1 + 32 n N²`,
  and `0 ∉ codom(f)` (`mazeToPartialIET_not_inCodomain_zero`).

The 1-to-1 Euclidean `RayStep` equivalence (`mazeToPartialIET_eval_iff`) and the full ray-tracing
algorithm (`solveMirrorMaze`, `solveMirrorMaze_correct`, `solveMirrorMazeTimeM`) are proved in
`Papers.arxiv_2206_11413.MirrorMaze`.

## Main definitions

* `Papers.arxiv_2206_11413.slotOrigin`, `slotDir`: geometric origin and `D4` orientation of a
  partial IET slot `u < M`.
* `Papers.arxiv_2206_11413.mazeToPartialIET`: the equivalent partial integer IET of Lemma 6.

## Main results

* `Papers.arxiv_2206_11413.mazeToPartialIETBands_spec`: band validity and pairwise disjointness
  of source and target intervals.
* `Papers.arxiv_2206_11413.mazeToPartialIET_bands_length_le`, `mazeToPartialIET_rangeLen_le`:
  `O(n)` band count and `O(n N²)` range length bounds.
* `Papers.arxiv_2206_11413.mazeToPartialIET_not_inCodomain_zero`: slot `0` is outside the
  codomain of `mazeToPartialIET maze`.
-/

namespace Papers.arxiv_2206_11413

public section

open Cslib.Algorithms.Lean

/-! ### Geometric Slot Decoding and Well-Formedness -/

/-- Rational origin point in `E2` represented by slot `u` of the maze partial IET. -/
@[expose] def slotOrigin (maze : MirrorMaze) (u : ℕ) : RatPt :=
  let v₀ := primitiveDir maze.startDir
  match decodeSlot v₀ maze.segments u with
  | .start => RatPt.ofInt maze.startPt
  | .segSlot i g κ =>
      match maze.segments[i]? with
      | some s => segPtOfKappa v₀ s g κ
      | none => RatPt.ofInt maze.startPt

theorem slotOrigin_eq (maze : MirrorMaze) (u : ℕ) :
    slotOrigin maze u =
      let v₀ := primitiveDir maze.startDir
      match decodeSlot v₀ maze.segments u with
      | .start => RatPt.ofInt maze.startPt
      | .segSlot i g κ =>
          match maze.segments[i]? with
          | some s => segPtOfKappa v₀ s g κ
          | none => RatPt.ofInt maze.startPt := rfl

/-- `D4` orientation represented by slot `u` of the maze partial IET. -/
@[expose] def slotDir (maze : MirrorMaze) (u : ℕ) : D4 :=
  match decodeSlot (primitiveDir maze.startDir) maze.segments u with
  | .start => D4.id
  | .segSlot _ g _ => g

theorem slotDir_eq (maze : MirrorMaze) (u : ℕ) :
    slotDir maze u =
      match decodeSlot (primitiveDir maze.startDir) maze.segments u with
      | .start => D4.id
      | .segSlot _ g _ => g := rfl

theorem slotOrigin_zero (maze : MirrorMaze) : slotOrigin maze 0 = RatPt.ofInt maze.startPt := by
  simp [slotOrigin, decodeSlot_zero]

theorem slotDir_zero (maze : MirrorMaze) : slotDir maze 0 = D4.id := by
  simp [slotDir, decodeSlot_zero]

theorem slotOrigin_block (maze : MirrorMaze) {i : ℕ} (hi : i < maze.segments.length) (g : D4)
    {k : ℕ} (hk : k < segCount (primitiveDir maze.startDir) maze.segments[i] g) :
    slotOrigin maze (blockBase (primitiveDir maze.startDir) maze.segments i g + k) =
      segPtOfKappa (primitiveDir maze.startDir) maze.segments[i] g
        (segKappaLo (primitiveDir maze.startDir) maze.segments[i] g + 1 + (k : ℤ)) := by
  simp only [slotOrigin, decodeSlot_block _ _ hi g hk, List.getElem?_eq_getElem hi]

theorem slotDir_block (maze : MirrorMaze) {i : ℕ} (hi : i < maze.segments.length) (g : D4)
    {k : ℕ} (hk : k < segCount (primitiveDir maze.startDir) maze.segments[i] g) :
    slotDir maze (blockBase (primitiveDir maze.startDir) maze.segments i g + k) = g := by
  simp only [slotDir, decodeSlot_block _ _ hi g hk]

/-- Every valid slot `u < mazeTotalRange` yields a valid ray origin for `shootRayExact_spec`. -/
theorem slot_valid_for_ray (maze : MirrorMaze) {u : ℕ}
    (hu : u < mazeTotalRange (primitiveDir maze.startDir) maze.segments) :
    let v₀ := primitiveDir maze.startDir
    let o := slotOrigin maze u
    let g := slotDir maze u
    let v := g.act v₀
    (∀ s ∈ maze.segments, o.toE2 ∉ s.segmentSet ∨
      v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 ≠ 0) ∧
    (u = 0 → o.toE2 = toE2 maze.startPt ∧ g = D4.id) ∧
    (1 ≤ u → ∃ (i : Fin maze.segments.length) (k : ℕ),
      k < segCount v₀ maze.segments[i] g ∧
      u = blockBase v₀ maze.segments i g + k ∧
      o.toE2 ∈ maze.segments[i].openSegmentSet ∧
      kappaE2 v₀ g o.toE2 = (segKappaLo v₀ maze.segments[i] g + 1 + (k : ℤ) : ℝ)) := by
  intro v₀ o g v
  have hcop0 := primitiveDir_coprime maze.startDir_ne_zero
  by_cases hu0 : u = 0
  · subst hu0
    have ho : o = RatPt.ofInt maze.startPt := slotOrigin_zero maze
    have hg : g = D4.id := slotDir_zero maze
    refine ⟨fun s hs => Or.inl ?_, fun _ => ⟨by rw [ho, ratPt_toE2_ofInt], hg⟩, fun h => by omega⟩
    rw [ho, ratPt_toE2_ofInt]; exact maze.start_not_on_segment s hs
  · have hu1 : 1 ≤ u := by omega
    obtain ⟨i, g₀, k, hk, hu_eq⟩ := exists_block_of_lt_range v₀ maze.segments hu1 hu
    have ho_eq : o = segPtOfKappa v₀ maze.segments[i] g₀
        (segKappaLo v₀ maze.segments[i] g₀ + 1 + (k : ℤ)) := by
      dsimp only [o]; rw [hu_eq]; exact slotOrigin_block maze i.2 g₀ hk
    have hg_eq : g = g₀ := by
      dsimp only [g]; rw [hu_eq]; exact slotDir_block maze i.2 g₀ hk
    have hst_pos : 0 < segStep v₀ maze.segments[i] g₀ := by
      by_contra h0; push Not at h0
      have hz : segStep v₀ maze.segments[i] g₀ = 0 := by omega
      simp only [segCount_eq_ite, hz, ↓reduceIte] at hk
      omega
    have hcnt := segCount_eq v₀ maze.segments[i] g₀ hst_pos
    have hdiff := segKappa_diff v₀ maze.segments[i] g₀
    have hcop0' : v₀.1.natAbs.Coprime v₀.2.natAbs := hcop0
    have hsp := segPtOfKappa_spec hcop0' maze.segments[i] g₀
      (κ := segKappaLo v₀ maze.segments[i] g₀ + 1 + (k : ℤ)) (by omega) (by omega)
    have htrans_i : (g₀.act v₀).1 * maze.segments[i].kind.normalVec.1 +
        (g₀.act v₀).2 * maze.segments[i].kind.normalVec.2 ≠ 0 := by
      intro h0
      exact Nat.ne_of_gt hst_pos ((segStep_eq_zero_iff_dot_normal v₀ maze.segments[i] g₀).mpr h0)
    refine ⟨?_, fun h => (hu0 h).elim, fun _ => ?_⟩
    · intro s hs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      by_cases hji : (⟨j, hj⟩ : Fin maze.segments.length) = i
      · subst hji; right; dsimp only [v]; rw [hg_eq]; exact htrans_i
      · left
        rw [ho_eq]
        have hnc := maze.nonCrossing ⟨j, hj⟩ i hji
        rw [OctSegment.segmentSet_eq_open_union_endpoints]
        rintro (hopen | hst | hen)
        · exact Set.disjoint_left.mp hnc.1 hopen hsp.1
        · exact hnc.2.1 (hst ▸ hsp.1)
        · exact hnc.2.2 (hen ▸ hsp.1)
    · refine ⟨i, k, by rw [hg_eq]; exact hk, by rw [hg_eq]; exact hu_eq,
        by rw [ho_eq]; exact hsp.1, ?_⟩
      rw [ho_eq, hg_eq]
      simpa [Int.cast_add, Int.cast_one, Int.cast_natCast] using hsp.2.1

/-- **Reversibility / Injectivity of Mirror Reflection**: two distinct valid slots `u₁, u₂ < M`
cannot both reflect via `RayStep` into the same target slot `y < M`. -/
theorem reflection_target_injective (maze : MirrorMaze)
    {u₁ u₂ y : ℕ}
    (hu₁ : u₁ < mazeTotalRange (primitiveDir maze.startDir) maze.segments)
    (hu₂ : u₂ < mazeTotalRange (primitiveDir maze.startDir) maze.segments)
    (hy1 : 1 ≤ y) (hy2 : y < mazeTotalRange (primitiveDir maze.startDir) maze.segments)
    (hg_eq : slotDir maze u₁ = slotDir maze u₂)
    (hstep₁ : RayStep maze (slotOrigin maze u₁).toE2
      (toE2 ((slotDir maze u₁).act (primitiveDir maze.startDir)))
      (slotOrigin maze y).toE2
      (toE2 ((slotDir maze y).act (primitiveDir maze.startDir))))
    (hstep₂ : RayStep maze (slotOrigin maze u₂).toE2
      (toE2 ((slotDir maze u₂).act (primitiveDir maze.startDir)))
      (slotOrigin maze y).toE2
      (toE2 ((slotDir maze y).act (primitiveDir maze.startDir)))) :
    u₁ = u₂ := by
  set v₀ := primitiveDir maze.startDir
  obtain ⟨j, ky, hky, hy_eq, hy_open, _⟩ := (slot_valid_for_ray maze hy2).2.2 hy1
  rcases (rayStep_iff _ _ _ _ _).mp hstep₁ with ⟨t₁, s₁, hs₁_mem, hfh₁, hq₁, hq₁_open, _, _⟩
  rcases (rayStep_iff _ _ _ _ _).mp hstep₂ with ⟨t₂, s₂, hs₂_mem, hfh₂, hq₂, hq₂_open, _, _⟩
  set v := (slotDir maze u₁).act v₀
  have hv_eq : (slotDir maze u₂).act v₀ = v := by dsimp only [v]; rw [hg_eq]
  have hq₂' : (slotOrigin maze y).toE2 = (slotOrigin maze u₂).toE2 + t₂ • toE2 v := by
    rw [hq₂, hv_eq]
  have hslot_hit : ∀ (u : ℕ), u < mazeTotalRange v₀ maze.segments →
      (slotDir maze u).act v₀ = v →
      ∀ (o : E2) (t : ℝ), 0 < t → o + t • toE2 v = (slotOrigin maze u).toE2 →
      t ∈ hitTimes maze o (toE2 v) := by
    intro u hu huv o t ht heq
    rw [mem_hitTimes_iff]
    have hval := slot_valid_for_ray maze hu
    by_cases hu0 : u = 0
    · obtain ⟨ho0, hg0⟩ := hval.2.1 hu0
      refine ⟨ht, Or.inr ⟨by rw [heq, ho0], ?_⟩⟩
      rw [← huv, hg0, D4.id_act]
      exact sameRayDir_primitiveDir maze.startDir_ne_zero
    · obtain ⟨i, _, _, _, hi_open, _⟩ := hval.2.2 (by omega)
      exact ⟨ht, Or.inl ⟨maze.segments[i], List.getElem_mem i.2,
        by rw [heq]; exact openSegmentSet_subset_segmentSet _ hi_open⟩⟩
  have ht₁_pos : 0 < t₁ := ((mem_hitTimes_iff _ _ _ _).mp ((isFirstHit_iff _ _ _ _).mp hfh₁).1).1
  have ht₂_pos : 0 < t₂ := ((mem_hitTimes_iff _ _ _ _).mp ((isFirstHit_iff _ _ _ _).mp hfh₂).1).1
  have ht_eq : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · have hpt : (slotOrigin maze u₂).toE2 + (t₂ - t₁) • toE2 v = (slotOrigin maze u₁).toE2 := by
        have h12 : (slotOrigin maze u₁).toE2 + t₁ • toE2 v =
            (slotOrigin maze u₂).toE2 + t₂ • toE2 v := hq₁.symm.trans hq₂'
        rw [sub_smul]
        calc (slotOrigin maze u₂).toE2 + (t₂ • toE2 v - t₁ • toE2 v)
            = (slotOrigin maze u₂).toE2 + t₂ • toE2 v - t₁ • toE2 v := by abel
          _ = (slotOrigin maze u₁).toE2 + t₁ • toE2 v - t₁ • toE2 v := by rw [← h12]
          _ = (slotOrigin maze u₁).toE2 := by abel
      have hhit := hslot_hit u₁ hu₁ rfl (slotOrigin maze u₂).toE2 (t₂ - t₁) (by linarith) hpt
      have hle := ((isFirstHit_iff _ _ _ _).mp hfh₂).2 (t₂ - t₁) (by rw [hv_eq]; exact hhit)
      linarith
    · exact heq
    · have hpt : (slotOrigin maze u₁).toE2 + (t₁ - t₂) • toE2 v = (slotOrigin maze u₂).toE2 := by
        have h12 : (slotOrigin maze u₂).toE2 + t₂ • toE2 v =
            (slotOrigin maze u₁).toE2 + t₁ • toE2 v := hq₂'.symm.trans hq₁
        rw [sub_smul]
        calc (slotOrigin maze u₁).toE2 + (t₁ • toE2 v - t₂ • toE2 v)
            = (slotOrigin maze u₁).toE2 + t₁ • toE2 v - t₂ • toE2 v := by abel
          _ = (slotOrigin maze u₂).toE2 + t₂ • toE2 v - t₂ • toE2 v := by rw [← h12]
          _ = (slotOrigin maze u₂).toE2 := by abel
      have hhit := hslot_hit u₂ hu₂ hv_eq (slotOrigin maze u₁).toE2 (t₁ - t₂) (by linarith) hpt
      have hle := ((isFirstHit_iff _ _ _ _).mp hfh₁).2 (t₁ - t₂) hhit
      linarith
  have ho_eq : (slotOrigin maze u₁).toE2 = (slotOrigin maze u₂).toE2 := by
    have h1 : (slotOrigin maze u₁).toE2 + t₁ • toE2 v =
        (slotOrigin maze u₂).toE2 + t₁ • toE2 v := by rw [← hq₁, hq₂', ht_eq]
    exact add_right_cancel h1
  have hval₁ := slot_valid_for_ray maze hu₁
  have hval₂ := slot_valid_for_ray maze hu₂
  by_cases h10 : u₁ = 0
  · by_cases h20 : u₂ = 0
    · omega
    · obtain ⟨ho1, _⟩ := hval₁.2.1 h10
      obtain ⟨i₂, _, _, _, hi2_open, _⟩ := hval₂.2.2 (by omega)
      exact (maze.start_not_on_segment maze.segments[i₂] (List.getElem_mem i₂.2)
        (by rw [← ho1, ho_eq]; exact openSegmentSet_subset_segmentSet _ hi2_open)).elim
  · by_cases h20 : u₂ = 0
    · obtain ⟨ho2, _⟩ := hval₂.2.1 h20
      obtain ⟨i₁, _, _, _, hi1_open, _⟩ := hval₁.2.2 (by omega)
      exact (maze.start_not_on_segment maze.segments[i₁] (List.getElem_mem i₁.2)
        (by rw [← ho2, ← ho_eq]; exact openSegmentSet_subset_segmentSet _ hi1_open)).elim
    · obtain ⟨i₁, k₁, _, hu1_eq, hi1_open, hkap1⟩ := hval₁.2.2 (by omega)
      obtain ⟨i₂, k₂, _, hu2_eq, hi2_open, hkap2⟩ := hval₂.2.2 (by omega)
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (maze.nonCrossing i₁ i₂ hne).1 hi1_open (ho_eq ▸ hi2_open)
      subst hi_eq
      rw [hg_eq, ho_eq] at hkap1
      have hk_eqR : (segKappaLo v₀ maze.segments[i₁] (slotDir maze u₂) + 1 + (k₁ : ℤ) : ℝ) =
          (segKappaLo v₀ maze.segments[i₁] (slotDir maze u₂) + 1 + (k₂ : ℤ) : ℝ) :=
        hkap1.symm.trans hkap2
      have hk_eqZ : segKappaLo v₀ maze.segments[i₁] (slotDir maze u₂) + 1 + (k₁ : ℤ) =
          segKappaLo v₀ maze.segments[i₁] (slotDir maze u₂) + 1 + (k₂ : ℤ) := by
        exact_mod_cast hk_eqR
      have hk_eq : k₁ = k₂ := by omega
      rw [hu1_eq, hu2_eq, hg_eq, hk_eq]

/-! ### Exact Semantics of Every Band in `mazeToPartialIETBands` -/

/-- Exact transition law for a single reflection step from valid slot `u` whose `shootRayExact`
hits a reflective interior segment `j`: produces target slot `u'` in `[1, M)` with
`g' = s_j.kind.toD4.mul g` and `RayStep maze`. -/
theorem reflection_slot_of_shootRay (maze : MirrorMaze) {u : ℕ}
    (hu : u < mazeTotalRange (primitiveDir maze.startDir) maze.segments)
    {hc : HitCandidate} {j : Fin maze.segments.length}
    (hshoot : shootRayExact maze.segments maze.startPt
      (decide ((slotDir maze u).act (primitiveDir maze.startDir) = primitiveDir maze.startDir))
      (slotOrigin maze u) ((slotDir maze u).act (primitiveDir maze.startDir)) = some hc)
    (hkj : hc.kind = .segInterior j.1)
    (hrefl : maze.segments[j].isReflectiveFor ((slotDir maze u).act (primitiveDir maze.startDir)) =
      true) :
    let v₀ := primitiveDir maze.startDir
    let g := slotDir maze u
    let s₂ := maze.segments[j]
    let g' := s₂.kind.toD4.mul g
    let κ₁ : ℤ := match decodeSlot v₀ maze.segments u with
      | .start => kappaInt v₀ D4.id maze.startPt
      | .segSlot _ _ κ => κ
    let κ₂ := κ₁ + kappaReflectShift v₀ s₂.mirror g
    let k₂ := (κ₂ - segKappaLo v₀ s₂ g' - 1).toNat
    let u' := blockBase v₀ maze.segments j.1 g' + k₂
    segKappaLo v₀ s₂ g' < κ₂ ∧ κ₂ < segKappaHi v₀ s₂ g' ∧
    k₂ < segCount v₀ s₂ g' ∧
    1 ≤ u' ∧ u' < mazeTotalRange v₀ maze.segments ∧
    slotDir maze u' = g' ∧
    RayStep maze (slotOrigin maze u).toE2 (toE2 (g.act v₀))
      (slotOrigin maze u').toE2 (toE2 (g'.act v₀)) := by
  intro v₀ g s₂ g' κ₁ κ₂ k₂ u'
  have hcop0 := primitiveDir_coprime maze.startDir_ne_zero
  have hcop := g.coprime_act hcop0
  have hv_ne : g.act v₀ ≠ (0, 0) := by intro h0; rw [h0] at hcop; simp at hcop
  have hval := slot_valid_for_ray maze hu
  have hsp := (shootRayExact_spec maze (slotOrigin maze u) hcop hval.1).2 hc hshoot
  obtain ⟨hpos, hden, hfh, hkind⟩ := hsp
  rw [hkj] at hkind
  obtain ⟨_, hq_open⟩ := hkind
  set tStar : ℝ := (hc.tNum : ℝ) / (hc.tDen : ℝ)
  set q : E2 := (slotOrigin maze u).toE2 + tStar • toE2 (g.act v₀)
  have htStar_pos : 0 < tStar := div_pos (Int.cast_pos.mpr hpos) (Nat.cast_pos.mpr hden)
  have hκ₁_eq : kappaE2 v₀ g (slotOrigin maze u).toE2 = (κ₁ : ℝ) := by
    by_cases hu0 : u = 0
    · subst hu0
      have h1 := hval.2.1 rfl
      have hdec : decodeSlot v₀ maze.segments 0 = .start := decodeSlot_zero _ _
      dsimp only [κ₁, g]
      rw [hdec, h1.1, h1.2, kappaE2_toE2]
    · obtain ⟨i, k, hk, hu_eq, _, hkap⟩ := hval.2.2 (by omega)
      have hdec := decodeSlot_block v₀ maze.segments i.2 g hk
      dsimp only [κ₁]
      rw [hu_eq, hdec]
      rw [← hu_eq]
      dsimp only [g]
      simpa [Fin.getElem_fin, Int.cast_add, Int.cast_one, Int.cast_natCast] using hkap
  -- `g.act v₀` is transverse to `s₂` (since parallel rays hit endpoints first!)
  have htrans_s₂ : (g.act v₀).1 * s₂.kind.normalVec.1 + (g.act v₀).2 * s₂.kind.normalVec.2 ≠ 0 := by
    intro hvn0
    have hnot_seg : (slotOrigin maze u).toE2 ∉ s₂.segmentSet :=
      (hval.1 s₂ (List.getElem_mem j.2)).resolve_right (fun h => h hvn0)
    have hray := rayHitSegment_spec (slotOrigin maze u) hv_ne j.1 s₂ (Or.inl hnot_seg)
    obtain ⟨hc', hhc', hle'⟩ := hray.2 tStar htStar_pos (openSegmentSet_subset_segmentSet _ hq_open)
    obtain ⟨hp', hd', hm', _, hk'⟩ := hray.1 hc' hhc'
    have hge' : tStar ≤ (hc'.tNum : ℝ) / (hc'.tDen : ℝ) :=
      ((isFirstHit_iff _ _ _ _).mp hfh).2 _ ((mem_hitTimes_iff _ _ _ _).mpr
        ⟨div_pos (Int.cast_pos.mpr hp') (Nat.cast_pos.mpr hd'),
          Or.inl ⟨s₂, List.getElem_mem j.2, hm'⟩⟩)
    have heqt : (hc'.tNum : ℝ) / (hc'.tDen : ℝ) = tStar := le_antisymm hle' hge'
    have hpar_ep : ∃ e, hc'.kind = .endpoint e := by
      simp only [rayHitSegment_eq, hvn0, ↓reduceIte] at hhc'
      have ha := rayHitGridPt_spec (slotOrigin maze u) hv_ne s₂.startPt (.endpoint s₂.startPt)
      have hb := rayHitGridPt_spec (slotOrigin maze u) hv_ne s₂.endPt (.endpoint s₂.endPt)
      rcases (pickCloserHit_spec _ _ (fun h hh => (ha.1 h hh).2.1)
        (fun h hh => (hb.1 h hh).2.1)).1 hc' hhc' with ⟨hh | hh, _, _⟩
      · exact ⟨s₂.startPt, (ha.1 hc' hh).2.2.1⟩
      · exact ⟨s₂.endPt, (hb.1 hc' hh).2.2.1⟩
    obtain ⟨e, hek⟩ := hpar_ep
    rw [hek, heqt] at hk'
    have hqe : q = toE2 e := hk'.1
    rcases hk'.2 with rfl | rfl
    · exact absurd (hqe ▸ hq_open) (startPt_notMem_openSegmentSet _)
    · exact absurd (hqe ▸ hq_open) (endPt_notMem_openSegmentSet _)
  have hst_g' : 0 < segStep v₀ s₂ g' := by
    have htrans_g' : (g'.act v₀).1 * s₂.kind.normalVec.1 +
        (g'.act v₀).2 * s₂.kind.normalVec.2 ≠ 0 := by
      simp only [g', D4.mul_act, MirrorKind.toD4_act]
      cases hk : s₂.kind <;> rw [hk] at htrans_s₂ <;>
        simp [MirrorKind.reflectVec_horizontal, MirrorKind.reflectVec_vertical,
          MirrorKind.reflectVec_diagPos, MirrorKind.reflectVec_diagNeg,
          MirrorKind.normalVec_horizontal, MirrorKind.normalVec_vertical,
          MirrorKind.normalVec_diagPos, MirrorKind.normalVec_diagNeg] at htrans_s₂ ⊢ <;> omega
    by_contra h0; push Not at h0
    exact htrans_g' ((segStep_eq_zero_iff_dot_normal v₀ s₂ g').mp (by omega))
  -- Compute `kappaE2 v₀ g' q = κ₂`
  have hq_line : q ∈ s₂.mirror.line :=
    s₂.segmentSet_subset_mirror_line (openSegmentSet_subset_segmentSet _ hq_open)
  have hq_kap : kappaE2 v₀ g' q = (κ₂ : ℝ) := by
    dsimp only [g', κ₂]
    have hm_kind : s₂.mirror.kind = s₂.kind := rfl
    rw [← hm_kind, kappaE2_reflect_eq v₀ s₂.mirror g hq_line]
    dsimp only [q]
    rw [kappaE2_ray_const, hκ₁_eq]
    push_cast; rfl
  -- Show `segKappaLo v₀ s₂ g' < κ₂ < segKappaHi v₀ s₂ g'`
  have hκ₂_bounds : segKappaLo v₀ s₂ g' < κ₂ ∧ κ₂ < segKappaHi v₀ s₂ g' := by
    have hopen := hq_open
    rw [OctSegment.openSegmentSet_eq, openSegment_eq_image] at hopen
    rcases hopen with ⟨θ, ⟨h0, h1⟩, hθ⟩
    dsimp only at hθ
    have hlin : kappaE2 v₀ g' q =
        (1 - θ) * (kappaInt v₀ g' s₂.startPt : ℝ) + θ * (kappaInt v₀ g' s₂.endPt : ℝ) := by
      rw [← hθ]
      simp only [kappaE2_eq, kappaInt_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        toE2_zero, toE2_one, s₂, Fin.getElem_fin]
      push_cast; ring
    have hne : kappaInt v₀ g' s₂.startPt ≠ kappaInt v₀ g' s₂.endPt := by
      have hd := segKappa_diff v₀ s₂ g'
      have hpos := Nat.mul_pos s₂.gridLen_pos hst_g'
      simp only [segKappaHi_eq, segKappaLo_eq] at hd; omega
    have h1' : (segKappaLo v₀ s₂ g' : ℝ) < (κ₂ : ℝ) := by
      rw [← hq_kap, hlin]; simp only [segKappaLo_eq, Int.cast_min]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hR : (kappaInt v₀ g' s₂.startPt : ℝ) < (kappaInt v₀ g' s₂.endPt : ℝ) := by
          exact_mod_cast hlt
        rw [min_eq_left (le_of_lt hR)]; nlinarith
      · have hR : (kappaInt v₀ g' s₂.endPt : ℝ) < (kappaInt v₀ g' s₂.startPt : ℝ) := by
          exact_mod_cast hgt
        rw [min_eq_right (le_of_lt hR)]; nlinarith
    have h2' : (κ₂ : ℝ) < (segKappaHi v₀ s₂ g' : ℝ) := by
      rw [← hq_kap, hlin]; simp only [segKappaHi_eq, Int.cast_max]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hR : (kappaInt v₀ g' s₂.startPt : ℝ) < (kappaInt v₀ g' s₂.endPt : ℝ) := by
          exact_mod_cast hlt
        rw [max_eq_right (le_of_lt hR)]; nlinarith
      · have hR : (kappaInt v₀ g' s₂.endPt : ℝ) < (kappaInt v₀ g' s₂.startPt : ℝ) := by
          exact_mod_cast hgt
        rw [max_eq_left (le_of_lt hR)]; nlinarith
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
  have hk₂_lt : k₂ < segCount v₀ s₂ g' := by
    have hcnt := segCount_eq v₀ s₂ g' hst_g'
    dsimp only [k₂]; omega
  have hu'_ge : 1 ≤ u' := le_trans (blockBase_ge_one v₀ maze.segments j.1 g') (Nat.le_add_right _ _)
  have hu'_lt : u' < mazeTotalRange v₀ maze.segments := by
    have hle := blockBase_add_count_le v₀ maze.segments j.2 g'
    have hlt' : k₂ < segCount v₀ maze.segments[j.1] g' := hk₂_lt
    dsimp only [u']; omega
  have hdir_u' : slotDir maze u' = g' := slotDir_block maze j.2 g' hk₂_lt
  have horig_u' : (slotOrigin maze u').toE2 = q := by
    dsimp only [u']
    rw [slotOrigin_block maze j.2 g' hk₂_lt]
    have hκ_eq : segKappaLo v₀ s₂ g' + 1 + (k₂ : ℤ) = κ₂ := by dsimp only [k₂]; omega
    change (segPtOfKappa v₀ s₂ g' (segKappaLo v₀ s₂ g' + 1 + (k₂ : ℤ))).toE2 = q
    rw [hκ_eq]
    have hpt_sp := segPtOfKappa_spec hcop0 s₂ g' hκ₂_bounds.1 hκ₂_bounds.2
    exact segPtOfKappa_unique v₀ s₂ g' (openSegmentSet_subset_segmentSet _ hpt_sp.1)
      (openSegmentSet_subset_segmentSet _ hq_open) hst_g' (by rw [hpt_sp.2.1, hq_kap])
  have hray_step : RayStep maze (slotOrigin maze u).toE2 (toE2 (g.act v₀))
      (slotOrigin maze u').toE2 (toE2 (g'.act v₀)) := by
    rw [rayStep_iff]
    refine ⟨tStar, s₂, List.getElem_mem j.2, hfh, horig_u', horig_u' ▸ hq_open,
      (s₂.isReflectiveForE2_toE2 htrans_s₂).mpr hrefl, ?_⟩
    rw [← MirrorKind.reflectVecE2_eq_submodule_reflection, MirrorKind.reflectVecE2_toE2]
    dsimp only [g']; rw [D4.mul_act, MirrorKind.toD4_act]
  exact ⟨hκ₂_bounds.1, hκ₂_bounds.2, hk₂_lt, hu'_ge, hu'_lt, hdir_u', hray_step⟩

/-- Helper: every band emitted by `bandForGap` on a valid split-free gap `(a, b)` of segment
`(i, g)` has positive length, stays inside block `(i, g)` on source and block `(j, g')` on target,
and executes exact `RayStep` with `D4` orientation update `g' = sⱼ.kind.toD4.mul g` on every slot
`u ∈ b.inSrc`. -/
theorem bandForGap_spec (maze : MirrorMaze) (g : D4) {i : Fin maze.segments.length}
    {a b : ℤ}
    (hstep_i : 0 < segStep (primitiveDir maze.startDir) maze.segments[i] g)
    (hlo : segKappaLo (primitiveDir maze.startDir) maze.segments[i] g ≤ a)
    (hhi : b ≤ segKappaHi (primitiveDir maze.startDir) maze.segments[i] g)
    (hno : ∀ s : ℤ, (i.1, s) ∈ dirSplitPairs (primitiveDir maze.startDir) maze.segments
      maze.startPt g → ¬ (a < s ∧ s < b))
    {bd : Band}
    (hmem : bd ∈ bandForGap (primitiveDir maze.startDir) maze.segments maze.startPt
      i.1 maze.segments[i] g (a, b)) :
    let v₀ := primitiveDir maze.startDir
    let M := mazeTotalRange v₀ maze.segments
    0 < bd.len ∧
    bd.srcStart = blockBase v₀ maze.segments i.1 g + (a - segKappaLo v₀ maze.segments[i] g).toNat ∧
    bd.srcStart + bd.len =
      blockBase v₀ maze.segments i.1 g + (b - 1 - segKappaLo v₀ maze.segments[i] g).toNat ∧
    bd.srcStart + bd.len ≤ blockBase v₀ maze.segments i.1 g + segCount v₀ maze.segments[i] g ∧
    1 ≤ bd.tgtStart ∧ bd.tgtStart + bd.len ≤ M ∧
    ∀ u, bd.inSrc u →
      u < M ∧ bd.apply u < M ∧
      (∃ (j : Fin maze.segments.length),
        slotDir maze (bd.apply u) = maze.segments[j].kind.toD4.mul (slotDir maze u) ∧
        (slotOrigin maze (bd.apply u)).toE2 ∈ maze.segments[j].openSegmentSet) ∧
      RayStep maze (slotOrigin maze u).toE2 (toE2 ((slotDir maze u).act v₀))
        (slotOrigin maze (bd.apply u)).toE2 (toE2 ((slotDir maze (bd.apply u)).act v₀)) := by
  intro v₀ M
  set sᵢ := maze.segments[i]
  set v := g.act v₀
  set cs := decide (v = v₀)
  change 0 < segStep v₀ sᵢ g at hstep_i
  change segKappaLo v₀ sᵢ g ≤ a at hlo
  change b ≤ segKappaHi v₀ sᵢ g at hhi
  have hsᵢ_eq : maze.segments[i.1] = sᵢ := rfl
  simp only [bandForGap_eq] at hmem
  by_cases hab : a + 1 < b
  · simp only [hab, ↓reduceIte] at hmem
    change bd ∈ match shootRayExact maze.segments maze.startPt cs
        (segPtOfKappa v₀ sᵢ g (a + 1)) v with | some _ => _ | none => [] at hmem
    cases hsh : shootRayExact maze.segments maze.startPt cs
        (segPtOfKappa v₀ sᵢ g (a + 1)) v with
    | none => rw [hsh] at hmem; simp at hmem
    | some hc =>
      rw [hsh] at hmem
      dsimp only at hmem
      cases hk : hc.kind with
      | segInterior j =>
        rw [hk] at hmem
        dsimp only at hmem
        cases hj_get : maze.segments[j]? with
        | none => rw [hj_get] at hmem; simp at hmem
        | some s₂ =>
          rw [hj_get] at hmem
          dsimp only at hmem
          have hj_lt : j < maze.segments.length := by
            by_contra hge
            simp [List.getElem?_eq_none (by omega : maze.segments.length ≤ j)] at hj_get
          have hs₂_eq : s₂ = maze.segments[j] := by
            rw [List.getElem?_eq_getElem hj_lt] at hj_get; exact Option.some.inj hj_get.symm
          subst hs₂_eq
          by_cases hrefl :
              maze.segments[j].isReflectiveFor (g.act (primitiveDir maze.startDir)) = true
          · simp only [hrefl, ↓reduceIte, List.mem_singleton] at hmem
            subst hmem
            set g' := maze.segments[j].kind.toD4.mul g
            set shift := kappaReflectShift v₀ maze.segments[j].mirror g
            set len := (b - a - 1).toNat
            have hcnt_i := segCount_eq v₀ sᵢ g hstep_i
            have hlen_pos : 0 < len := by dsimp only [len]; omega
            have hsrc_le_blk : blockBase v₀ maze.segments i.1 g +
                (a - segKappaLo v₀ sᵢ g).toNat + len ≤
                blockBase v₀ maze.segments i.1 g + segCount v₀ sᵢ g := by
              dsimp only [len]; omega
            have hsrc_end_eq : blockBase v₀ maze.segments i.1 g +
                (a - segKappaLo v₀ sᵢ g).toNat + len =
                blockBase v₀ maze.segments i.1 g + (b - 1 - segKappaLo v₀ sᵢ g).toNat := by
              dsimp only [len]; omega
            -- For every offset `off < len`, `κ = a + 1 + off` lies in `(a, b)`, so hits `j`!
            have hoff_step : ∀ off : ℕ, off < len →
                let u := blockBase v₀ maze.segments i.1 g + (a - segKappaLo v₀ sᵢ g).toNat + off
                let u' := blockBase v₀ maze.segments j g' +
                  ((a + 1 + shift) - segKappaLo v₀ maze.segments[j] g' - 1).toNat + off
                u < M ∧ u' < M ∧
                slotDir maze u' = maze.segments[j].kind.toD4.mul (slotDir maze u) ∧
                (slotOrigin maze u').toE2 ∈ maze.segments[j].openSegmentSet ∧
                RayStep maze (slotOrigin maze u).toE2 (toE2 ((slotDir maze u).act v₀))
                  (slotOrigin maze u').toE2 (toE2 ((slotDir maze u').act v₀)) := by
              intro off hoff u u'
              set κ : ℤ := a + 1 + (off : ℤ)
              have hκ_a : a < κ := by dsimp only [κ]; omega
              have hκ_b : κ < b := by dsimp only [κ, len] at hoff ⊢; omega
              have hk_lt : (a - segKappaLo v₀ sᵢ g).toNat + off < segCount v₀ sᵢ g := by
                dsimp only [len] at hoff; omega
              have hu_eq : u = blockBase v₀ maze.segments i.1 g +
                  ((a - segKappaLo v₀ sᵢ g).toNat + off) := by dsimp only [u]; omega
              have hu_lt : u < M := by
                have hle := blockBase_add_count_le v₀ maze.segments i.2 g
                rw [hsᵢ_eq] at hle; dsimp only [u, M]; omega
              have hκ_blk : segKappaLo v₀ sᵢ g + 1 +
                  (((a - segKappaLo v₀ sᵢ g).toNat + off : ℕ) : ℤ) =
                  κ := by dsimp only [κ]; omega
              have ho_u : slotOrigin maze u = segPtOfKappa v₀ sᵢ g κ := by
                rw [hu_eq, slotOrigin_block maze i.2 g hk_lt]
                change segPtOfKappa v₀ sᵢ g (segKappaLo v₀ sᵢ g + 1 + _) = _
                rw [hκ_blk]
              have hg_u : slotDir maze u = g := by
                rw [hu_eq, slotDir_block maze i.2 g hk_lt]
              have hconst := firstHit_const_on_gap maze g hlo hhi hno hκ_a hκ_b
              rcases hconst with ⟨h0_none, _⟩ | ⟨j', ⟨h1, hh1, hk1⟩, ⟨h2, hh2, hk2⟩⟩
              · rw [hsh] at h0_none; cases h0_none
              · rw [hsh] at hh1; cases hh1
                rw [hk] at hk1; cases hk1
                have hsh_u : shootRayExact maze.segments maze.startPt
                    (decide ((slotDir maze u).act v₀ = v₀)) (slotOrigin maze u)
                    ((slotDir maze u).act v₀) = some h2 := by
                  rw [ho_u, hg_u]; exact hh2
                have hrefl_u :
                    maze.segments[j'].isReflectiveFor ((slotDir maze u).act v₀) = true := by
                  rw [hg_u]; exact hrefl
                have href := reflection_slot_of_shootRay maze hu_lt hsh_u hk2 hrefl_u
                have hdec_u : decodeSlot (primitiveDir maze.startDir) maze.segments u =
                    .segSlot i.1 g κ := by
                  change decodeSlot v₀ maze.segments u = .segSlot i.1 g κ
                  rw [hu_eq, decodeSlot_block _ _ i.2 g hk_lt]
                  change SlotState.segSlot i.1 g (segKappaLo v₀ sᵢ g + 1 + _) = _
                  rw [hκ_blk]
                -- Also get `a + 1 + shift > segKappaLo v₀ s₂ g'` from `off = 0`!
                have hu0_lt :
                    blockBase v₀ maze.segments i.1 g + (a - segKappaLo v₀ sᵢ g).toNat < M := by
                  have hle := blockBase_add_count_le v₀ maze.segments i.2 g
                  rw [hsᵢ_eq] at hle; dsimp only [M]; omega
                have hk0_lt : (a - segKappaLo v₀ sᵢ g).toNat < segCount v₀ sᵢ g := by omega
                have hκ0_blk : segKappaLo v₀ sᵢ g + 1 + ((a - segKappaLo v₀ sᵢ g).toNat : ℤ) =
                    a + 1 := by omega
                have hsh0 : shootRayExact maze.segments maze.startPt
                    (decide ((slotDir maze (blockBase v₀ maze.segments i.1 g +
                      (a - segKappaLo v₀ sᵢ g).toNat)).act v₀ = v₀))
                    (slotOrigin maze (blockBase v₀ maze.segments i.1 g +
                      (a - segKappaLo v₀ sᵢ g).toNat))
                    ((slotDir maze (blockBase v₀ maze.segments i.1 g +
                      (a - segKappaLo v₀ sᵢ g).toNat)).act v₀) = some hc := by
                  rw [slotOrigin_block maze i.2 g hk0_lt, slotDir_block maze i.2 g hk0_lt]
                  change shootRayExact maze.segments maze.startPt cs
                    (segPtOfKappa v₀ sᵢ g (segKappaLo v₀ sᵢ g + 1 + _)) v = some hc
                  rw [hκ0_blk]; exact hsh
                have href0 := reflection_slot_of_shootRay maze hu0_lt hsh0 (j := j') hk
                  (by rw [slotDir_block maze i.2 g hk0_lt]; exact hrefl)
                have hdec0 : decodeSlot (primitiveDir maze.startDir) maze.segments
                    (blockBase v₀ maze.segments i.1 g + (a - segKappaLo v₀ sᵢ g).toNat) =
                    .segSlot i.1 g (a + 1) := by
                  change decodeSlot v₀ maze.segments _ = .segSlot i.1 g (a + 1)
                  rw [decodeSlot_block _ _ i.2 g hk0_lt]
                  change SlotState.segSlot i.1 g (segKappaLo v₀ sᵢ g + 1 + _) = _
                  rw [hκ0_blk]
                have hlo0 : segKappaLo v₀ maze.segments[j'] g' < a + 1 + shift := by
                  have h1 := href0.1
                  have hg0 : slotDir maze (blockBase v₀ maze.segments i.1 g +
                      (a - segKappaLo v₀ sᵢ g).toNat) = g := slotDir_block maze i.2 g hk0_lt
                  simp only [hdec0, hg0] at h1
                  exact h1
                have hu'_eq : u' = blockBase v₀ maze.segments j'.1 g' +
                    ((κ + shift) - segKappaLo v₀ maze.segments[j'] g' - 1).toNat := by
                  dsimp only [u', κ]; simp only [Fin.getElem_fin] at hlo0 ⊢; omega
                simp only [hdec_u, hg_u] at href
                change segKappaLo v₀ maze.segments[j'] g' < κ + shift ∧
                  κ + shift < segKappaHi v₀ maze.segments[j'] g' ∧
                  ((κ + shift) - segKappaLo v₀ maze.segments[j'] g' - 1).toNat <
                    segCount v₀ maze.segments[j'] g' ∧
                  1 ≤ blockBase v₀ maze.segments j'.1 g' +
                    ((κ + shift) - segKappaLo v₀ maze.segments[j'] g' - 1).toNat ∧
                  blockBase v₀ maze.segments j'.1 g' +
                    ((κ + shift) - segKappaLo v₀ maze.segments[j'] g' - 1).toNat < M ∧
                  slotDir maze (blockBase v₀ maze.segments j'.1 g' +
                    ((κ + shift) - segKappaLo v₀ maze.segments[j'] g' - 1).toNat) = g' ∧
                  RayStep maze (slotOrigin maze u).toE2 (toE2 (g.act v₀))
                    (slotOrigin maze (blockBase v₀ maze.segments j'.1 g' +
                      ((κ + shift) - segKappaLo v₀ maze.segments[j'] g' - 1).toNat)).toE2
                    (toE2 (g'.act v₀)) at href
                rw [← hu'_eq] at href
                have hopen_u' : (slotOrigin maze u').toE2 ∈ maze.segments[j'].openSegmentSet := by
                  have hu'_val := (slot_valid_for_ray maze href.2.2.2.2.1).2.2 href.2.2.2.1
                  rcases hu'_val with ⟨j₂, k₂, hk₂, hu'2, hopen2, _⟩
                  have hj_eq : j₂ = j' := by
                    by_contra hne
                    have hg_u' : slotDir maze u' = g' := href.2.2.2.2.2.1
                    rw [hg_u'] at hk₂ hu'2
                    have hdis := block_disjoint v₀ maze.segments j₂.2 j'.2 g' g'
                      (Or.inl (fun h => hne (Fin.ext h)))
                    have h1 : ((κ + shift) - segKappaLo v₀ maze.segments[j'] g' - 1).toNat <
                        segCount v₀ maze.segments[j'] g' := href.2.2.1
                    change u' = blockBase v₀ maze.segments j₂.1 g' + k₂ at hu'2
                    change k₂ < segCount v₀ maze.segments[j₂] g' at hk₂
                    rw [hu'_eq] at hu'2
                    simp only [Fin.getElem_fin] at hdis h1 hk₂ hu'2
                    omega
                  subst hj_eq; exact hopen2
                refine ⟨hu_lt, href.2.2.2.2.1, ?_, hopen_u', ?_⟩
                · rw [hg_u]; exact href.2.2.2.2.2.1
                · rw [hg_u, href.2.2.2.2.2.1]; exact href.2.2.2.2.2.2
            have htgt_ge : 1 ≤ blockBase v₀ maze.segments j g' +
                (a + 1 + shift - segKappaLo v₀ maze.segments[j] g' - 1).toNat :=
              le_trans (blockBase_ge_one v₀ maze.segments j g') (Nat.le_add_right _ _)
            have htgt_le : blockBase v₀ maze.segments j g' +
                (a + 1 + shift - segKappaLo v₀ maze.segments[j] g' - 1).toNat + len ≤ M := by
              have hlast := (hoff_step (len - 1) (by omega)).2.1
              omega
            refine ⟨hlen_pos, rfl, hsrc_end_eq, hsrc_le_blk, htgt_ge, htgt_le, ?_⟩
            intro u hu
            rw [Band.inSrc_iff] at hu
            set off := u - (blockBase v₀ maze.segments i.1 g + (a - segKappaLo v₀ sᵢ g).toNat)
            have hoff : off < len := by
              dsimp only [off, len, v₀] at hu ⊢; omega
            have hu_eq : u = blockBase v₀ maze.segments i.1 g +
                (a - segKappaLo v₀ sᵢ g).toNat + off := by
              dsimp only [off, v₀] at hu ⊢; omega
            have happ_eq : Band.apply ⟨blockBase v₀ maze.segments i.1 g +
                (a - segKappaLo v₀ sᵢ g).toNat,
                blockBase v₀ maze.segments j g' +
                  (a + 1 + shift - segKappaLo v₀ maze.segments[j] g' - 1).toNat, len⟩ u =
                blockBase v₀ maze.segments j g' +
                  (a + 1 + shift - segKappaLo v₀ maze.segments[j] g' - 1).toNat + off := by
              simp only [Band.apply_eq, off]; omega
            have hst := hoff_step off hoff
            rw [← hu_eq] at hst
            rw [happ_eq]
            exact ⟨hst.1, hst.2.1, ⟨⟨j, hj_lt⟩, hst.2.2.1, hst.2.2.2.1⟩, hst.2.2.2.2⟩
          · simp [hrefl] at hmem
      | endpoint _ => simp only [hk] at hmem; simp at hmem
      | startPt => simp only [hk] at hmem; simp at hmem
  · simp [hab] at hmem

/-- Every band in `mazeToPartialIETBands` is well-formed (`0 < len`, in `[0, M)`, `1 ≤ tgtStart`)
and corresponds faithfully to `RayStep` with exact `D4` orientation update. -/
theorem mazeToPartialIETBands_spec (maze : MirrorMaze) :
    let v₀ := primitiveDir maze.startDir
    let M := mazeTotalRange v₀ maze.segments
    let bs := mazeToPartialIETBands v₀ maze.segments maze.startPt
    (∀ b ∈ bs, 0 < b.len ∧ b.srcStart + b.len ≤ M ∧ 1 ≤ b.tgtStart ∧ b.tgtStart + b.len ≤ M ∧
      ∀ u, b.inSrc u →
        u < M ∧ b.apply u < M ∧
        (∃ (j : Fin maze.segments.length),
          slotDir maze (b.apply u) = maze.segments[j].kind.toD4.mul (slotDir maze u) ∧
          (slotOrigin maze (b.apply u)).toE2 ∈ maze.segments[j].openSegmentSet) ∧
        RayStep maze (slotOrigin maze u).toE2 (toE2 ((slotDir maze u).act v₀))
          (slotOrigin maze (b.apply u)).toE2 (toE2 ((slotDir maze (b.apply u)).act v₀))) ∧
    (∀ (p q : Fin bs.length), p ≠ q → ∀ u, ¬ (bs[p].inSrc u ∧ bs[q].inSrc u)) := by
  intro v₀ M bs
  have hM_pos : 0 < M := by simp [M, mazeTotalRange_eq]
  -- Part A: `startBand` specification
  have hst_spec : ∀ b ∈ startBand v₀ maze.segments maze.startPt,
      b.srcStart = 0 ∧ b.len = 1 ∧ 1 ≤ b.tgtStart ∧ b.tgtStart + 1 ≤ M ∧
      ∀ u, b.inSrc u → u = 0 ∧ b.apply u < M ∧
        (∃ (j : Fin maze.segments.length),
          slotDir maze (b.apply u) = maze.segments[j].kind.toD4.mul (slotDir maze u) ∧
          (slotOrigin maze (b.apply u)).toE2 ∈ maze.segments[j].openSegmentSet) ∧
        RayStep maze (slotOrigin maze u).toE2 (toE2 ((slotDir maze u).act v₀))
          (slotOrigin maze (b.apply u)).toE2 (toE2 ((slotDir maze (b.apply u)).act v₀)) := by
    intro b hb
    rw [startBand_eq] at hb
    cases hsh : shootRayExact maze.segments maze.startPt true (RatPt.ofInt maze.startPt) v₀ with
    | none => rw [hsh] at hb; simp at hb
    | some hc =>
      rw [hsh] at hb
      dsimp only at hb
      cases hk : hc.kind with
      | segInterior j =>
        rw [hk] at hb
        dsimp only at hb
        cases hj_get : maze.segments[j]? with
        | none => rw [hj_get] at hb; simp at hb
        | some s₂ =>
          rw [hj_get] at hb
          dsimp only at hb
          have hj_lt : j < maze.segments.length := by
            by_contra hge
            simp [List.getElem?_eq_none (by omega : maze.segments.length ≤ j)] at hj_get
          have hs₂_eq : s₂ = maze.segments[j] := by
            rw [List.getElem?_eq_getElem hj_lt] at hj_get; exact Option.some.inj hj_get.symm
          subst hs₂_eq
          by_cases hrefl : maze.segments[j].isReflectiveFor v₀ = true
          · simp only [hrefl, ↓reduceIte, List.mem_singleton] at hb
            subst hb
            have hsh0 : shootRayExact maze.segments maze.startPt
                (decide ((slotDir maze 0).act v₀ = v₀)) (slotOrigin maze 0)
                ((slotDir maze 0).act v₀) = some hc := by
              rw [slotOrigin_zero, slotDir_zero, D4.id_act]; simpa using hsh
            have href := reflection_slot_of_shootRay maze hM_pos hsh0 (j := ⟨j, hj_lt⟩) hk
              (by rw [slotDir_zero, D4.id_act]; exact hrefl)
            have hdec0 : decodeSlot (primitiveDir maze.startDir) maze.segments 0 = .start :=
              decodeSlot_zero _ _
            simp only [hdec0, slotDir_zero, Fin.getElem_fin] at href
            refine ⟨rfl, rfl, href.2.2.2.1, href.2.2.2.2.1, ?_⟩
            intro u hu
            rw [Band.inSrc_iff] at hu
            have hu0 : u = 0 := by dsimp only at hu; omega
            subst hu0
            set tgt := blockBase v₀ maze.segments j (maze.segments[j].kind.toD4.mul D4.id) +
              (kappaInt v₀ D4.id maze.startPt +
                kappaReflectShift v₀ maze.segments[j].mirror D4.id -
                segKappaLo v₀ maze.segments[j] (maze.segments[j].kind.toD4.mul D4.id) - 1).toNat
            have happ : Band.apply ⟨0, tgt, 1⟩ 0 = tgt := by
              simp [Band.apply_eq]
            rw [happ]
            have hopen_u' : (slotOrigin maze tgt).toE2 ∈
                maze.segments[j].openSegmentSet := by
              obtain ⟨j₂, k₂, hk₂, hu'2, hopen2, _⟩ :=
                (slot_valid_for_ray maze href.2.2.2.2.1).2.2 href.2.2.2.1
              have hj_eq : j₂ = ⟨j, hj_lt⟩ := by
                by_contra hne
                set g' := maze.segments[j].kind.toD4.mul D4.id
                have hg_tgt : slotDir maze tgt = g' := href.2.2.2.2.2.1
                change tgt = blockBase v₀ maze.segments j₂.1 (slotDir maze tgt) + k₂ at hu'2
                change k₂ < segCount v₀ maze.segments[j₂] (slotDir maze tgt) at hk₂
                rw [hg_tgt] at hk₂ hu'2
                have hdis := block_disjoint v₀ maze.segments j₂.2 hj_lt g' g'
                  (Or.inl (fun h => hne (Fin.ext h)))
                have h1 : (kappaInt v₀ D4.id maze.startPt +
                    kappaReflectShift v₀ maze.segments[j].mirror D4.id -
                    segKappaLo v₀ maze.segments[j] g' - 1).toNat <
                    segCount v₀ maze.segments[j] g' := href.2.2.1
                dsimp only [tgt, g'] at hu'2 h1 hdis hk₂
                simp only [Fin.getElem_fin] at hdis h1 hk₂ hu'2
                omega
              subst hj_eq; exact hopen2
            exact ⟨rfl, href.2.2.2.2.1, ⟨⟨j, hj_lt⟩, by rw [slotDir_zero]; exact href.2.2.2.2.2.1,
              hopen_u'⟩, by rw [slotDir_zero, href.2.2.2.2.2.1]; exact href.2.2.2.2.2.2⟩
          · simp [hrefl] at hb
      | endpoint _ => simp only [hk] at hb; simp at hb
      | startPt => simp only [hk] at hb; simp at hb
  -- Part B: `bandsForSegDir` specification + pairwise source disjointness within one `(i, g)` block
  have hsegdir_spec : ∀ (g : D4) (i : Fin maze.segments.length),
      let bseg := bandsForSegDir v₀ maze.segments maze.startPt g
        (dirSplitPairs v₀ maze.segments maze.startPt g) i.1 maze.segments[i]
      (∀ b ∈ bseg, 0 < b.len ∧
        blockBase v₀ maze.segments i.1 g ≤ b.srcStart ∧
        b.srcStart + b.len ≤ blockBase v₀ maze.segments i.1 g + segCount v₀ maze.segments[i] g ∧
        1 ≤ b.tgtStart ∧ b.tgtStart + b.len ≤ M ∧
        ∀ u, b.inSrc u →
          u < M ∧ b.apply u < M ∧
          (∃ (j : Fin maze.segments.length),
            slotDir maze (b.apply u) = maze.segments[j].kind.toD4.mul (slotDir maze u) ∧
            (slotOrigin maze (b.apply u)).toE2 ∈ maze.segments[j].openSegmentSet) ∧
          RayStep maze (slotOrigin maze u).toE2 (toE2 ((slotDir maze u).act v₀))
            (slotOrigin maze (b.apply u)).toE2 (toE2 ((slotDir maze (b.apply u)).act v₀))) ∧
      (∀ (p q : Fin bseg.length), p ≠ q → ∀ u, ¬ (bseg[p].inSrc u ∧ bseg[q].inSrc u)) := by
    intro g i bseg
    set sᵢ := maze.segments[i]
    set pairs := dirSplitPairs v₀ maze.segments maze.startPt g
    by_cases hst : segStep v₀ sᵢ g = 0
    · have hemp : bseg = [] := by
        dsimp only [bseg]; rw [bandsForSegDir_eq]
        change (if segStep v₀ sᵢ g = 0 then [] else _) = []
        simp only [hst, ↓reduceIte]
      refine ⟨fun b hb => ?_, fun p => ?_⟩
      · rw [hemp] at hb; cases hb
      · exfalso; have hlen0 : bseg.length = 0 := by rw [hemp]; rfl
        have := p.2; omega
    · have hst_pos : 0 < segStep v₀ sᵢ g := Nat.pos_of_ne_zero hst
      set lo := segKappaLo v₀ sᵢ g
      set hi := segKappaHi v₀ sᵢ g
      have hlh : lo < hi := by
        have hd := segKappa_diff v₀ sᵢ g
        have hmul := Nat.mul_pos sᵢ.gridLen_pos hst_pos
        omega
      set splits :=
        (sortDedupInt ((pairs.filter (fun p => decide (p.1 = i.1))).map Prod.snd)).filter
          (fun κ => decide (lo < κ ∧ κ < hi))
      have hsp_dom : ∀ r ∈ splits, lo < r ∧ r < hi := by
        intro r hr
        have h := (List.mem_filter.mp hr).2
        exact of_decide_eq_true h
      have hsp_pw : splits.Pairwise (· < ·) :=
        (sortDedupInt_pairwise _).filter _
      have hsp_mem : ∀ r, lo < r → r < hi → ((i.1, r) ∈ pairs ↔ r ∈ splits) := by
        intro r h1 h2
        simp only [splits, List.mem_filter, decide_eq_true_eq, mem_sortDedupInt_iff, List.mem_map]
        constructor
        · intro h; exact ⟨⟨(i.1, r), ⟨h, rfl⟩, rfl⟩, h1, h2⟩
        · rintro ⟨⟨⟨j, r'⟩, ⟨hj, heqj⟩, rfl⟩, _, _⟩
          dsimp only at heqj; subst heqj; exact hj
      obtain ⟨hg_dom, hg_pw, _⟩ := gapIntervals_spec splits lo hi hlh hsp_dom hsp_pw
      have hbseg_eq : bseg = (gapIntervals lo hi splits).flatMap
          (bandForGap v₀ maze.segments maze.startPt i.1 sᵢ g) := by
        dsimp only [bseg]; rw [bandsForSegDir_eq]
        change (if segStep v₀ sᵢ g = 0 then [] else
          (gapIntervals lo hi splits).flatMap
            (bandForGap v₀ maze.segments maze.startPt i.1 sᵢ g)) = _
        simp only [hst, ↓reduceIte]
      have hgap_ok : ∀ gp ∈ gapIntervals lo hi splits, ∀ b ∈
          bandForGap v₀ maze.segments maze.startPt i.1 sᵢ g gp,
          0 < b.len ∧
          b.srcStart = blockBase v₀ maze.segments i.1 g + (gp.1 - lo).toNat ∧
          b.srcStart + b.len = blockBase v₀ maze.segments i.1 g + (gp.2 - 1 - lo).toNat ∧
          b.srcStart + b.len ≤ blockBase v₀ maze.segments i.1 g + segCount v₀ sᵢ g ∧
          1 ≤ b.tgtStart ∧ b.tgtStart + b.len ≤ M ∧
          ∀ u, b.inSrc u →
            u < M ∧ b.apply u < M ∧
            (∃ (j : Fin maze.segments.length),
              slotDir maze (b.apply u) = maze.segments[j].kind.toD4.mul (slotDir maze u) ∧
              (slotOrigin maze (b.apply u)).toE2 ∈ maze.segments[j].openSegmentSet) ∧
            RayStep maze (slotOrigin maze u).toE2 (toE2 ((slotDir maze u).act v₀))
              (slotOrigin maze (b.apply u)).toE2 (toE2 ((slotDir maze (b.apply u)).act v₀)) := by
        intro ⟨a, c⟩ hgp b hb
        obtain ⟨h1, h2, h3, hno⟩ := hg_dom (a, c) hgp
        exact bandForGap_spec maze g hst_pos h1 h3
          (fun r hr ⟨ha, hc⟩ => hno r ((hsp_mem r (by omega) (by omega)).mp hr) ⟨ha, hc⟩) hb
      constructor
      · intro b hb
        rw [hbseg_eq, List.mem_flatMap] at hb
        obtain ⟨gp, hgp, hb'⟩ := hb
        obtain ⟨h1, h2, _, h4, h5, h6, h7⟩ := hgap_ok gp hgp b hb'
        exact ⟨h1, by omega, h4, h5, h6, h7⟩
      · -- Pairwise disjointness across `gapIntervals` via `hg_pw`!
        have hdisj_gaps : ∀ (l : List (ℤ × ℤ)),
            (∀ gp ∈ l, gp ∈ gapIntervals lo hi splits) →
            l.Pairwise (fun g₁ g₂ => g₁.2 ≤ g₂.1) →
            ∀ (p q : Fin (l.flatMap (bandForGap v₀ maze.segments maze.startPt i.1 sᵢ g)).length),
              p ≠ q → ∀ u,
                ¬ ((l.flatMap (bandForGap v₀ maze.segments maze.startPt i.1 sᵢ g))[p].inSrc u ∧
                  (l.flatMap (bandForGap v₀ maze.segments maze.startPt i.1 sᵢ g))[q].inSrc u) := by
          intro l
          induction l with
          | nil => intro _ _ p; exact p.elim0
          | cons gp rest ih =>
            intro hsub hpw
            rw [List.pairwise_cons] at hpw
            have hhead_len : (bandForGap v₀ maze.segments maze.startPt i.1 sᵢ g gp).length ≤ 1 := by
              rcases gp with ⟨ga, gb⟩
              simp only [bandForGap_eq]
              split_ifs
              · split
                · split
                  · split
                    · split_ifs <;> simp
                    · simp
                  · simp
                · simp
              · simp
            have hih := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hpw.2
            simp only [List.flatMap_cons]
            intro p q hpq u ⟨hp_in, hq_in⟩
            set fh := bandForGap v₀ maze.segments maze.startPt i.1 sᵢ g gp
            set ft := rest.flatMap (bandForGap v₀ maze.segments maze.startPt i.1 sᵢ g)
            have hlt_or : ∀ (x : Fin (fh ++ ft).length),
                (∃ hx : x.1 < fh.length, (fh ++ ft)[x] = fh[x.1]'hx) ∨
                (∃ hx : x.1 - fh.length < ft.length, fh.length ≤ x.1 ∧
                  (fh ++ ft)[x] = ft[x.1 - fh.length]'hx) := by
              intro x
              by_cases h : x.1 < fh.length
              · left; exact ⟨h, List.getElem_append_left h⟩
              · right
                have hge : fh.length ≤ x.1 := by omega
                have hlt : x.1 - fh.length < ft.length := by
                  have hlen := List.length_append (as := fh) (bs := ft)
                  have := x.2; omega
                exact ⟨hlt, hge, List.getElem_append_right hge⟩
            rcases hlt_or p with ⟨hp1, hp_eq⟩ | ⟨hp1, hp_ge, hp_eq⟩ <;>
              rcases hlt_or q with ⟨hq1, hq_eq⟩ | ⟨hq1, hq_ge, hq_eq⟩
            · exact hpq (Fin.ext (by omega))
            · rw [hp_eq] at hp_in; rw [hq_eq] at hq_in
              have hgp_ok := hgap_ok gp (hsub gp List.mem_cons_self) _ (List.getElem_mem hp1)
              have hmem_ft := List.getElem_mem hq1
              rw [List.mem_flatMap] at hmem_ft
              obtain ⟨gp₂, hgp₂, hb₂⟩ := hmem_ft
              have hgp2_ok := hgap_ok gp₂ (hsub gp₂ (List.mem_cons_of_mem _ hgp₂)) _ hb₂
              have hle := hpw.1 gp₂ hgp₂
              have hdom1 := hg_dom gp (hsub gp List.mem_cons_self)
              have hdom2 := hg_dom gp₂ (hsub gp₂ (List.mem_cons_of_mem _ hgp₂))
              rw [Band.inSrc_iff] at hp_in hq_in
              omega
            · rw [hp_eq] at hp_in; rw [hq_eq] at hq_in
              have hgp_ok := hgap_ok gp (hsub gp List.mem_cons_self) _ (List.getElem_mem hq1)
              have hmem_ft := List.getElem_mem hp1
              rw [List.mem_flatMap] at hmem_ft
              obtain ⟨gp₂, hgp₂, hb₂⟩ := hmem_ft
              have hgp2_ok := hgap_ok gp₂ (hsub gp₂ (List.mem_cons_of_mem _ hgp₂)) _ hb₂
              have hle := hpw.1 gp₂ hgp₂
              have hdom1 := hg_dom gp (hsub gp List.mem_cons_self)
              have hdom2 := hg_dom gp₂ (hsub gp₂ (List.mem_cons_of_mem _ hgp₂))
              rw [Band.inSrc_iff] at hp_in hq_in
              omega
            · rw [hp_eq] at hp_in; rw [hq_eq] at hq_in
              have hne' : (⟨p.1 - fh.length, hp1⟩ : Fin ft.length) ≠ ⟨q.1 - fh.length, hq1⟩ := by
                intro h; apply hpq; apply Fin.ext
                have := congrArg Fin.val h; dsimp only at this; omega
              exact hih ⟨p.1 - fh.length, hp1⟩ ⟨q.1 - fh.length, hq1⟩ hne' u ⟨hp_in, hq_in⟩
        have hfinal := hdisj_gaps (gapIntervals lo hi splits) (fun _ h => h) hg_pw
        have htransport : ∀ (l₁ l₂ : List Band), l₁ = l₂ →
            (∀ (p q : Fin l₂.length), p ≠ q → ∀ u, ¬ (l₂[p].inSrc u ∧ l₂[q].inSrc u)) →
            ∀ (p q : Fin l₁.length), p ≠ q → ∀ u, ¬ (l₁[p].inSrc u ∧ l₁[q].inSrc u) := by
          rintro l₁ l₂ rfl h; exact h
        exact htransport _ _ hbseg_eq hfinal
  -- Helper for combining pairwise source-disjoint band lists whose sources lie in disjoint ranges
  have happend_disj : ∀ (l₁ l₂ : List Band),
      (∀ (p q : Fin l₁.length), p ≠ q → ∀ u, ¬ (l₁[p].inSrc u ∧ l₁[q].inSrc u)) →
      (∀ (p q : Fin l₂.length), p ≠ q → ∀ u, ¬ (l₂[p].inSrc u ∧ l₂[q].inSrc u)) →
      (∀ b₁ ∈ l₁, ∀ b₂ ∈ l₂, ∀ u, ¬ (b₁.inSrc u ∧ b₂.inSrc u)) →
      ∀ (p q : Fin (l₁ ++ l₂).length), p ≠ q → ∀ u,
        ¬ ((l₁ ++ l₂)[p].inSrc u ∧ (l₁ ++ l₂)[q].inSrc u) := by
    intro l₁ l₂ h1 h2 h12 p q hpq u ⟨hp, hq⟩
    simp only [Fin.getElem_fin] at hp hq
    by_cases hp1 : p.1 < l₁.length
    · have hpeq : (l₁ ++ l₂)[p.1] = l₁[p.1]'hp1 := List.getElem_append_left hp1
      rw [hpeq] at hp
      by_cases hq1 : q.1 < l₁.length
      · have hqeq : (l₁ ++ l₂)[q.1] = l₁[q.1]'hq1 := List.getElem_append_left hq1
        rw [hqeq] at hq
        exact h1 ⟨p.1, hp1⟩ ⟨q.1, hq1⟩
          (fun h => hpq (Fin.ext (by have := congrArg Fin.val h; exact this))) u ⟨hp, hq⟩
      · have hqge : l₁.length ≤ q.1 := by omega
        have hqlt : q.1 - l₁.length < l₂.length := by
          have hlen := List.length_append (as := l₁) (bs := l₂); have := q.2; omega
        have hqeq : (l₁ ++ l₂)[q.1] = l₂[q.1 - l₁.length]'hqlt := List.getElem_append_right hqge
        rw [hqeq] at hq
        exact h12 _ (List.getElem_mem hp1) _ (List.getElem_mem hqlt) u ⟨hp, hq⟩
    · have hpge : l₁.length ≤ p.1 := by omega
      have hplt : p.1 - l₁.length < l₂.length := by
        have hlen := List.length_append (as := l₁) (bs := l₂); have := p.2; omega
      have hpeq : (l₁ ++ l₂)[p.1] = l₂[p.1 - l₁.length]'hplt := List.getElem_append_right hpge
      rw [hpeq] at hp
      by_cases hq1 : q.1 < l₁.length
      · have hqeq : (l₁ ++ l₂)[q.1] = l₁[q.1]'hq1 := List.getElem_append_left hq1
        rw [hqeq] at hq
        exact h12 _ (List.getElem_mem hq1) _ (List.getElem_mem hplt) u ⟨hq, hp⟩
      · have hqge : l₁.length ≤ q.1 := by omega
        have hqlt : q.1 - l₁.length < l₂.length := by
          have hlen := List.length_append (as := l₁) (bs := l₂); have := q.2; omega
        have hqeq : (l₁ ++ l₂)[q.1] = l₂[q.1 - l₁.length]'hqlt := List.getElem_append_right hqge
        rw [hqeq] at hq
        exact h2 ⟨p.1 - l₁.length, hplt⟩ ⟨q.1 - l₁.length, hqlt⟩
          (fun h => hpq (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
          u ⟨hp, hq⟩
  -- Part C: `bandsForDirAux` specification across all segments `base..n-1` for a fixed `g`
  have hdir_spec : ∀ (g : D4),
      let bd := bandsForDir v₀ maze.segments maze.startPt g
      (∀ b ∈ bd, ∃ (i : Fin maze.segments.length),
        0 < b.len ∧
        blockBase v₀ maze.segments i.1 g ≤ b.srcStart ∧
        b.srcStart + b.len ≤ blockBase v₀ maze.segments i.1 g + segCount v₀ maze.segments[i] g ∧
        1 ≤ b.tgtStart ∧ b.tgtStart + b.len ≤ M ∧
        ∀ u, b.inSrc u →
          u < M ∧ b.apply u < M ∧
          (∃ (j : Fin maze.segments.length),
            slotDir maze (b.apply u) = maze.segments[j].kind.toD4.mul (slotDir maze u) ∧
            (slotOrigin maze (b.apply u)).toE2 ∈ maze.segments[j].openSegmentSet) ∧
          RayStep maze (slotOrigin maze u).toE2 (toE2 ((slotDir maze u).act v₀))
            (slotOrigin maze (b.apply u)).toE2 (toE2 ((slotDir maze (b.apply u)).act v₀))) ∧
      (∀ (p q : Fin bd.length), p ≠ q → ∀ u, ¬ (bd[p].inSrc u ∧ bd[q].inSrc u)) := by
    intro g
    have haux : ∀ (base : ℕ) (l : List OctSegment)
        (hlen : base + l.length ≤ maze.segments.length)
        (hsub : ∀ (k : Fin l.length), l[k] = maze.segments[base + k.1]'(by omega)),
        let bd := bandsForDirAux v₀ maze.segments maze.startPt g
          (dirSplitPairs v₀ maze.segments maze.startPt g) base l
        (∀ b ∈ bd, ∃ (i : Fin maze.segments.length), base ≤ i.1 ∧
          0 < b.len ∧
          blockBase v₀ maze.segments i.1 g ≤ b.srcStart ∧
          b.srcStart + b.len ≤ blockBase v₀ maze.segments i.1 g + segCount v₀ maze.segments[i] g ∧
          1 ≤ b.tgtStart ∧ b.tgtStart + b.len ≤ M ∧
          ∀ u, b.inSrc u →
            u < M ∧ b.apply u < M ∧
            (∃ (j : Fin maze.segments.length),
              slotDir maze (b.apply u) = maze.segments[j].kind.toD4.mul (slotDir maze u) ∧
              (slotOrigin maze (b.apply u)).toE2 ∈ maze.segments[j].openSegmentSet) ∧
            RayStep maze (slotOrigin maze u).toE2 (toE2 ((slotDir maze u).act v₀))
              (slotOrigin maze (b.apply u)).toE2 (toE2 ((slotDir maze (b.apply u)).act v₀))) ∧
        (∀ (p q : Fin bd.length), p ≠ q → ∀ u, ¬ (bd[p].inSrc u ∧ bd[q].inSrc u)) := by
      intro base l
      induction l generalizing base with
      | nil => intro _ _; exact ⟨fun _ h => by simp [bandsForDirAux_nil] at h, fun p => p.elim0⟩
      | cons s rest ih =>
        intro hlen hsub
        have hbase_lt : base < maze.segments.length := by simp at hlen; omega
        have h0 : s = maze.segments[base]'hbase_lt := by
          have := hsub ⟨0, by simp⟩; simpa using this
        have htail_len : (base + 1) + rest.length ≤ maze.segments.length := by
          simp at hlen; omega
        have htail_sub : ∀ (k : Fin rest.length),
            rest[k] = maze.segments[(base + 1) + k.1]'(by omega) := by
          intro k
          have hk := hsub ⟨k.1 + 1, by simp [k.2]⟩
          simpa [show base + (k.1 + 1) = base + 1 + k.1 by omega] using hk
        have hih := ih (base + 1) htail_len htail_sub
        have hcur := hsegdir_spec g ⟨base, hbase_lt⟩
        subst h0
        simp only [bandsForDirAux_cons]
        refine ⟨?_, ?_⟩
        · intro b hb
          rcases List.mem_append.mp hb with h1 | h2
          · obtain ⟨h1a, h1b, h1c, h1d, h1e, h1f⟩ := hcur.1 b h1
            exact ⟨⟨base, hbase_lt⟩, le_refl _, h1a, h1b, h1c, h1d, h1e, h1f⟩
          · obtain ⟨i, hge, rest_p⟩ := hih.1 b h2
            exact ⟨i, by omega, rest_p⟩
        · apply happend_disj _ _ hcur.2 hih.2
          intro b₁ hb₁ b₂ hb₂ u ⟨hu1, hu2⟩
          obtain ⟨_, h1lo, h1hi, _, _, _⟩ := hcur.1 b₁ hb₁
          obtain ⟨i₂, hge, _, h2lo, h2hi, _, _, _⟩ := hih.1 b₂ hb₂
          have hdis := block_disjoint v₀ maze.segments hbase_lt i₂.2 g g (Or.inl (by omega))
          rw [Band.inSrc_iff] at hu1 hu2
          dsimp only at h1lo
          simp only [Fin.getElem_fin] at h1hi h2hi
          omega
    have h0 := haux 0 maze.segments (by simp) (fun k => by simp)
    exact ⟨fun b hb => let ⟨i, _, r⟩ := h0.1 b hb; ⟨i, r⟩, h0.2⟩
  -- Part D: Combine across all `g ∈ D4.all` (`D4.all.Nodup`) and prepend `startBand`
  have hall_dirs :
      let dbs := D4.all.flatMap (bandsForDir v₀ maze.segments maze.startPt)
      (∀ b ∈ dbs, 1 ≤ b.srcStart ∧ 0 < b.len ∧ b.srcStart + b.len ≤ M ∧
        1 ≤ b.tgtStart ∧ b.tgtStart + b.len ≤ M ∧
        ∀ u, b.inSrc u →
          u < M ∧ b.apply u < M ∧
          (∃ (j : Fin maze.segments.length),
            slotDir maze (b.apply u) = maze.segments[j].kind.toD4.mul (slotDir maze u) ∧
            (slotOrigin maze (b.apply u)).toE2 ∈ maze.segments[j].openSegmentSet) ∧
          RayStep maze (slotOrigin maze u).toE2 (toE2 ((slotDir maze u).act v₀))
            (slotOrigin maze (b.apply u)).toE2 (toE2 ((slotDir maze (b.apply u)).act v₀))) ∧
      (∀ (p q : Fin dbs.length), p ≠ q → ∀ u, ¬ (dbs[p].inSrc u ∧ dbs[q].inSrc u)) := by
    have hflat : ∀ (gs : List D4), gs.Nodup →
        let dbs := gs.flatMap (bandsForDir v₀ maze.segments maze.startPt)
        (∀ b ∈ dbs, ∃ g ∈ gs, ∃ (i : Fin maze.segments.length),
          0 < b.len ∧
          blockBase v₀ maze.segments i.1 g ≤ b.srcStart ∧
          b.srcStart + b.len ≤ blockBase v₀ maze.segments i.1 g + segCount v₀ maze.segments[i] g ∧
          1 ≤ b.tgtStart ∧ b.tgtStart + b.len ≤ M ∧
          ∀ u, b.inSrc u →
            u < M ∧ b.apply u < M ∧
            (∃ (j : Fin maze.segments.length),
              slotDir maze (b.apply u) = maze.segments[j].kind.toD4.mul (slotDir maze u) ∧
              (slotOrigin maze (b.apply u)).toE2 ∈ maze.segments[j].openSegmentSet) ∧
            RayStep maze (slotOrigin maze u).toE2 (toE2 ((slotDir maze u).act v₀))
              (slotOrigin maze (b.apply u)).toE2 (toE2 ((slotDir maze (b.apply u)).act v₀))) ∧
        (∀ (p q : Fin dbs.length), p ≠ q → ∀ u, ¬ (dbs[p].inSrc u ∧ dbs[q].inSrc u)) := by
      intro gs
      induction gs with
      | nil => intro _; exact ⟨fun _ h => by simp at h, fun p => p.elim0⟩
      | cons g rest ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        have hih := ih hnd.2
        have hg := hdir_spec g
        simp only [List.flatMap_cons]
        refine ⟨?_, ?_⟩
        · intro b hb
          rcases List.mem_append.mp hb with h1 | h2
          · obtain ⟨i, r⟩ := hg.1 b h1
            exact ⟨g, List.mem_cons_self, i, r⟩
          · obtain ⟨g', hg', i, r⟩ := hih.1 b h2
            exact ⟨g', List.mem_cons_of_mem _ hg', i, r⟩
        · apply happend_disj _ _ hg.2 hih.2
          intro b₁ hb₁ b₂ hb₂ u ⟨hu1, hu2⟩
          obtain ⟨i₁, _, h1lo, h1hi, _, _, _⟩ := hg.1 b₁ hb₁
          obtain ⟨g₂, hg₂, i₂, _, h2lo, h2hi, _, _, _⟩ := hih.1 b₂ hb₂
          have hne_g : g ≠ g₂ := fun h => hnd.1 (h ▸ hg₂)
          have hdis := block_disjoint v₀ maze.segments i₁.2 i₂.2 g g₂ (Or.inr hne_g)
          rw [Band.inSrc_iff] at hu1 hu2
          simp only [Fin.getElem_fin] at h1hi h2hi
          omega
    have h0 := hflat D4.all D4.all_nodup
    refine ⟨fun b hb => ?_, h0.2⟩
    obtain ⟨g, _, i, hlen, hlo, hhi, ht1, ht2, hstep⟩ := h0.1 b hb
    have hge1 : 1 ≤ blockBase v₀ maze.segments i.1 g := blockBase_ge_one v₀ maze.segments i.1 g
    have hleM := blockBase_add_count_le v₀ maze.segments i.2 g
    simp only [Fin.getElem_fin] at hhi
    exact ⟨by omega, hlen, by omega, ht1, ht2, hstep⟩
  -- Combine `startBand` with `hall_dirs`
  have hst_disj : ∀ (p q : Fin (startBand v₀ maze.segments maze.startPt).length),
      p ≠ q → ∀ u, ¬ ((startBand v₀ maze.segments maze.startPt)[p].inSrc u ∧
        (startBand v₀ maze.segments maze.startPt)[q].inSrc u) := by
    have hlen : (startBand v₀ maze.segments maze.startPt).length ≤ 1 := by
      simp only [startBand_eq]
      split
      · split
        · split
          · split_ifs <;> simp
          · simp
        · simp
      · simp
    intro p q hpq; exact (hpq (Fin.ext (by omega))).elim
  refine ⟨?_, ?_⟩
  · intro b hb
    simp only [bs, mazeToPartialIETBands_eq, List.mem_append] at hb
    rcases hb with h1 | h2
    · obtain ⟨hs, hl, ht1, ht2, hstep⟩ := hst_spec b h1
      refine ⟨by omega, by omega, ht1, by omega, fun u hu => ?_⟩
      obtain ⟨hu0, hlt, hdir, hray⟩ := hstep u hu
      exact ⟨by omega, hlt, hdir, hray⟩
    · obtain ⟨_, hlen, hle, ht1, ht2, hstep⟩ := hall_dirs.1 b h2
      exact ⟨hlen, hle, ht1, ht2, hstep⟩
  · simp only [bs, mazeToPartialIETBands_eq]
    apply happend_disj _ _ hst_disj hall_dirs.2
    intro b₁ hb₁ b₂ hb₂ u ⟨hu1, hu2⟩
    obtain ⟨hs, hl, _, _, _⟩ := hst_spec b₁ hb₁
    obtain ⟨hge1, _, _, _, _, _⟩ := hall_dirs.1 b₂ hb₂
    rw [Band.inSrc_iff] at hu1 hu2
    omega

/-- **Lemma 6 (`lem:equiv-partial`) — Partial IET Construction**:
given any octagonal mirror maze `maze`, constructs the equivalent partial integer interval
exchange transformation on `[0, M)` with at most `24 n + 9` bands and `0 ∉ codom`. -/
def mazeToPartialIET (maze : MirrorMaze) : PartialIET :=
  let v₀ := primitiveDir maze.startDir
  let M := mazeTotalRange v₀ maze.segments
  let bs := mazeToPartialIETBands v₀ maze.segments maze.startPt
  have hspec := mazeToPartialIETBands_spec maze
  { rangeLen := M
    bands := bs
    len_pos := fun b hb => (hspec.1 b hb).1
    src_le := fun b hb => (hspec.1 b hb).2.1
    tgt_le := fun b hb => (hspec.1 b hb).2.2.2.1
    src_disjoint := hspec.2
    tgt_disjoint := by
      intro p q hpq y ⟨hp, hq⟩
      set b₁ := bs[p]
      set b₂ := bs[q]
      set u₁ := b₁.invApply y
      set u₂ := b₂.invApply y
      have hu₁_in : b₁.inSrc u₁ := b₁.inSrc_invApply hp
      have hu₂_in : b₂.inSrc u₂ := b₂.inSrc_invApply hq
      have happ₁ : b₁.apply u₁ = y := b₁.apply_invApply hp
      have happ₂ : b₂.apply u₂ = y := b₂.apply_invApply hq
      have hsp₁ := (hspec.1 b₁ (List.getElem_mem p.2)).2.2.2.2 u₁ hu₁_in
      have hsp₂ := (hspec.1 b₂ (List.getElem_mem q.2)).2.2.2.2 u₂ hu₂_in
      have hy1 : 1 ≤ y := by
        have ht1 := (hspec.1 b₁ (List.getElem_mem p.2)).2.2.1
        rw [Band.inTgt_iff] at hp; omega
      rw [happ₁] at hsp₁
      rw [happ₂] at hsp₂
      obtain ⟨j₁, hj₁_dir, hj₁_open⟩ := hsp₁.2.2.1
      obtain ⟨j₂, hj₂_dir, hj₂_open⟩ := hsp₂.2.2.1
      have hj_eq : j₁ = j₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (maze.nonCrossing j₁ j₂ hne).1 hj₁_open hj₂_open
      subst hj_eq
      have hg_eq : slotDir maze u₁ = slotDir maze u₂ := by
        have h1 : maze.segments[j₁].kind.toD4.mul (slotDir maze u₁) =
            maze.segments[j₁].kind.toD4.mul (slotDir maze u₂) := hj₁_dir.symm.trans hj₂_dir
        have h2 := congrArg (maze.segments[j₁].kind.toD4.mul ·) h1
        have hmul_assoc : ∀ a b c : D4, a.mul (b.mul c) = (a.mul b).mul c := by
          rintro ⟨s1, x1, y1⟩ ⟨s2, x2, y2⟩ ⟨s3, x3, y3⟩
          cases s1 <;> cases x1 <;> cases y1 <;> cases s2 <;> cases x2 <;> cases y2 <;>
            cases s3 <;> cases x3 <;> cases y3 <;> rfl
        have hid_mul : ∀ a : D4, D4.id.mul a = a := by
          rintro ⟨s, x, y⟩; cases s <;> cases x <;> cases y <;> rfl
        rw [hmul_assoc, hmul_assoc, MirrorKind.toD4_mul_self, hid_mul, hid_mul] at h2
        exact h2
      have hu_eq : u₁ = u₂ := reflection_target_injective maze hsp₁.1 hsp₂.1 hy1 hsp₁.2.1
        hg_eq hsp₁.2.2.2 hsp₂.2.2.2
      exact hspec.2 p q hpq u₁ ⟨hu₁_in, hu_eq ▸ hu₂_in⟩ }

theorem mazeToPartialIET_rangeLen (maze : MirrorMaze) :
    (mazeToPartialIET maze).rangeLen =
      mazeTotalRange (primitiveDir maze.startDir) maze.segments := by
  unfold mazeToPartialIET; rfl

theorem mazeToPartialIET_bands (maze : MirrorMaze) :
    (mazeToPartialIET maze).bands =
      mazeToPartialIETBands (primitiveDir maze.startDir) maze.segments maze.startPt := by
  unfold mazeToPartialIET; rfl

theorem mazeToPartialIET_bands_length_le (maze : MirrorMaze) :
    (mazeToPartialIET maze).bands.length ≤ 24 * maze.segments.length + 9 := by
  rw [mazeToPartialIET_bands]; exact mazeToPartialIETBands_length_le _ _ _

theorem mazeToPartialIET_rangeLen_le (maze : MirrorMaze) {N : ℕ} (hN : maze.CoordsBoundedBy N) :
    (mazeToPartialIET maze).rangeLen ≤ 1 + 32 * maze.segments.length * N * N := by
  rw [mazeToPartialIET_rangeLen]; exact mazeTotalRange_le maze hN

/-- Slot `0` (representing the initial ray) is strictly outside `codom(mazeToPartialIET maze)`. -/
theorem mazeToPartialIET_not_inCodomain_zero (maze : MirrorMaze) :
    ¬ (mazeToPartialIET maze).inCodomain 0 := by
  rw [PartialIET.inCodomain_iff, mazeToPartialIET_bands]
  rintro ⟨b, hb, h0⟩
  have ht1 := ((mazeToPartialIETBands_spec maze).1 b hb).2.2.1
  rw [Band.inTgt_iff] at h0; omega

end

end Papers.arxiv_2206_11413
