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

public import Papers.arxiv_2206_11413.MirrorMazeBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Backward Visibility and Linear-Interpolation Constancy (Lemma 6 Reduction)

This module proves the geometric constancy engine behind Lemma 6 (`lem:equiv-partial`):
every critical point hit by a forward ray is detected by the corresponding backward ray
(`mem_dirSplitPairs_of_forward_hit_crit`), and across any split-free open gap along a segment
the first-hit segment and reflection behavior remain constant (`firstHit_const_succ`,
`firstHit_const_on_gap`).

## Main results

* `Papers.arxiv_2206_11413.mem_dirSplitPairs_of_forward_hit_crit`: backward visibility of
  critical points.
* `Papers.arxiv_2206_11413.firstHit_const_succ`: adjacent-integer constancy in a split-free gap.
* `Papers.arxiv_2206_11413.firstHit_const_on_gap`: full open-gap constancy.
-/

namespace Papers.arxiv_2206_11413

public section

/-! ### Backward Visibility of Critical Points & Linear-Interpolation Constancy -/

/-- Every point of the open segment lies in the closed segment. -/
theorem openSegmentSet_subset_segmentSet (s : OctSegment) {p : E2}
    (hp : p ∈ s.openSegmentSet) : p ∈ s.segmentSet := by
  rw [s.segmentSet_eq]; rw [s.openSegmentSet_eq] at hp
  exact openSegment_subset_segment ℝ _ _ hp

/-- The start endpoint of a segment does not lie in its open interior. -/
theorem startPt_notMem_openSegmentSet (s : OctSegment) :
    toE2 s.startPt ∉ s.openSegmentSet := by
  rw [s.openSegmentSet_eq, openSegment_eq_image']
  rintro ⟨θ, ⟨hθ0, _⟩, hθ⟩
  have h1 : θ • (toE2 s.endPt - toE2 s.startPt) = 0 := by
    have := congrArg (· - toE2 s.startPt) hθ; simpa using this
  have h2 : toE2 s.endPt - toE2 s.startPt = 0 := (smul_eq_zero.mp h1).resolve_left (ne_of_gt hθ0)
  exact s.startPt_ne_endPt (toE2_injective (sub_eq_zero.mp h2).symm)

/-- The end endpoint of a segment does not lie in its open interior. -/
theorem endPt_notMem_openSegmentSet (s : OctSegment) :
    toE2 s.endPt ∉ s.openSegmentSet := by
  rw [s.openSegmentSet_eq, openSegment_eq_image']
  rintro ⟨θ, ⟨_, hθ1⟩, hθ⟩
  have h1 : (1 - θ) • (toE2 s.endPt - toE2 s.startPt) = 0 := by
    have := congrArg (toE2 s.endPt - ·) hθ
    have hsub : toE2 s.endPt - (toE2 s.startPt + θ • (toE2 s.endPt - toE2 s.startPt)) =
        (1 - θ) • (toE2 s.endPt - toE2 s.startPt) := by
      rw [sub_smul, one_smul]; abel
    rw [hsub, sub_self] at this; exact this
  have h2 : toE2 s.endPt - toE2 s.startPt = 0 :=
    (smul_eq_zero.mp h1).resolve_left (by linarith)
  exact s.startPt_ne_endPt (toE2_injective (sub_eq_zero.mp h2).symm)

/-- For a parallel segment `s` and endpoint `o = toE2 e`, if `o + t • v ∉ s.segmentSet` for all
`t ∈ (0, tStar)`, then any `rayHitSegment` hit occurs at time `≥ tStar`. -/
private theorem rayHitSegment_none_of_parallel_free (e : ℤ × ℤ) {v : ℤ × ℤ} (hv : v ≠ (0, 0))
    (idx : ℕ) (s : OctSegment) {tStar : ℝ} (_htStar : 0 < tStar)
    (hvn : v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 = 0)
    (hfree : ∀ t : ℝ, 0 < t → t < tStar → toE2 e + t • toE2 v ∉ s.segmentSet) :
    rayHitSegment (RatPt.ofInt e) v idx s = none ∨
      ∀ hc, rayHitSegment (RatPt.ofInt e) v idx s = some hc →
        tStar ≤ (hc.tNum : ℝ) / (hc.tDen : ℝ) := by
  have hseg_eq : rayHitSegment (RatPt.ofInt e) v idx s =
      pickCloserHit (rayHitGridPt (RatPt.ofInt e) v s.startPt (.endpoint s.startPt))
        (rayHitGridPt (RatPt.ofInt e) v s.endPt (.endpoint s.endPt)) := by
    simp only [rayHitSegment_eq]; simp [hvn]
  rw [hseg_eq]
  have ha := rayHitGridPt_spec (RatPt.ofInt e) hv s.startPt (.endpoint s.startPt)
  have hb := rayHitGridPt_spec (RatPt.ofInt e) hv s.endPt (.endpoint s.endPt)
  have hpick := pickCloserHit_spec
    (rayHitGridPt (RatPt.ofInt e) v s.startPt (.endpoint s.startPt))
    (rayHitGridPt (RatPt.ofInt e) v s.endPt (.endpoint s.endPt))
    (fun h hh => (ha.1 h hh).2.1) (fun h hh => (hb.1 h hh).2.1)
  right
  intro hc hEq
  obtain ⟨hmem_or, _, _⟩ := hpick.1 hc hEq
  rcases hmem_or with hh | hh
  · obtain ⟨hpos, hden, _, hpt⟩ := ha.1 hc hh
    rw [ratPt_toE2_ofInt] at hpt
    by_contra hlt; push Not at hlt
    exact hfree ((hc.tNum : ℝ) / (hc.tDen : ℝ))
      (div_pos (Int.cast_pos.mpr hpos) (Nat.cast_pos.mpr hden)) hlt
      (by rw [hpt]; exact s.startPt_mem_segmentSet)
  · obtain ⟨hpos, hden, _, hpt⟩ := hb.1 hc hh
    rw [ratPt_toE2_ofInt] at hpt
    by_contra hlt; push Not at hlt
    exact hfree ((hc.tNum : ℝ) / (hc.tDen : ℝ))
      (div_pos (Int.cast_pos.mpr hpos) (Nat.cast_pos.mpr hden)) hlt
      (by rw [hpt]; exact s.endPt_mem_segmentSet)

/-- **Backward Visibility Lemma**: If a forward ray from `q ∈ maze.segments[i].openSegmentSet`
in direction `v = g.act v₀` has its first hit at critical point `e ∈ critPoints` (at `tStar > 0`),
then `(i, kappaInt v₀ g e) ∈ dirSplitPairs v₀ maze.segments maze.startPt g`. -/
theorem mem_dirSplitPairs_of_forward_hit_crit (maze : MirrorMaze) (g : D4)
    {i : Fin maze.segments.length} {q : E2} (hq_open : q ∈ maze.segments[i].openSegmentSet)
    {e : ℤ × ℤ} {tStar : ℝ}
    (he_crit : e ∈ critPoints maze.segments maze.startPt
      (decide (g.act (primitiveDir maze.startDir) = primitiveDir maze.startDir)))
    (hfh : IsFirstHit maze q (toE2 (g.act (primitiveDir maze.startDir))) tStar)
    (heq : q + tStar • toE2 (g.act (primitiveDir maze.startDir)) = toE2 e) :
    (i.1, kappaInt (primitiveDir maze.startDir) g e) ∈
      dirSplitPairs (primitiveDir maze.startDir) maze.segments maze.startPt g := by
  set v₀ := primitiveDir maze.startDir
  set v := g.act v₀
  set nv : ℤ × ℤ := (-v.1, -v.2)
  set checkStart := decide (v = v₀)
  have hcop0 := primitiveDir_coprime maze.startDir_ne_zero
  have hcop := g.coprime_act hcop0
  have hv_ne : v ≠ (0, 0) := by
    intro h0; change Nat.Coprime v.1.natAbs v.2.natAbs at hcop; rw [h0] at hcop; simp at hcop
  have hnv_ne : nv ≠ (0, 0) := by
    intro h0; apply hv_ne; have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    exact Prod.ext (by dsimp [nv] at h1; omega) (by dsimp [nv] at h2; omega)
  have hto_nv : toE2 nv = -toE2 v := by apply e2_ext <;> simp [nv]
  have hfh' := (isFirstHit_iff _ _ _ _).mp hfh
  have htStar_pos : 0 < tStar := ((mem_hitTimes_iff _ _ _ _).mp hfh'.1).1
  have hback_pt : toE2 e + tStar • toE2 nv = q := by
    rw [← heq, hto_nv, smul_neg, add_neg_cancel_right]
  -- No obstacle lies strictly between `toE2 e` and `q` along `nv`
  have hfree_seg : ∀ s ∈ maze.segments, ∀ t : ℝ, 0 < t → t < tStar →
      toE2 e + t • toE2 nv ∉ s.segmentSet := by
    intro s hs t ht hlt hmem
    have hpt : q + (tStar - t) • toE2 v = toE2 e + t • toE2 nv := by
      rw [← heq, hto_nv, smul_neg, sub_smul]; abel
    have hhit : tStar - t ∈ hitTimes maze q (toE2 v) :=
      (mem_hitTimes_iff _ _ _ _).mpr ⟨by linarith, Or.inl ⟨s, hs, by rw [hpt]; exact hmem⟩⟩
    have := hfh'.2 (tStar - t) hhit; linarith
  have hfree_st : checkStart = true → ∀ t : ℝ, 0 < t → t ≤ tStar →
      toE2 e + t • toE2 nv ≠ toE2 maze.startPt := by
    intro hcs t ht hle hst_eq
    by_cases heqt : t = tStar
    · rw [heqt, hback_pt] at hst_eq
      exact maze.start_not_on_segment maze.segments[i] (List.getElem_mem i.2)
        (hst_eq ▸ openSegmentSet_subset_segmentSet _ hq_open)
    · have hpt : q + (tStar - t) • toE2 v = toE2 maze.startPt := by
        rw [← hst_eq, ← heq, hto_nv, smul_neg, sub_smul]; abel
      have hsame : SameRayDir (toE2 v) (toE2 maze.startDir) := by
        have hv_eq : v = v₀ := of_decide_eq_true hcs
        rw [hv_eq]; exact sameRayDir_primitiveDir maze.startDir_ne_zero
      have hhit : tStar - t ∈ hitTimes maze q (toE2 v) :=
        (mem_hitTimes_iff _ _ _ _).mpr ⟨by linarith [lt_of_le_of_ne hle heqt], Or.inr ⟨hpt, hsame⟩⟩
      have := hfh'.2 (tStar - t) hhit; linarith
  -- `e` cannot lie in `s_i.openSegmentSet`, and in fact `nv` is transverse to `s_i`!
  have hsi_trans : nv.1 * maze.segments[i].kind.normalVec.1 +
      nv.2 * maze.segments[i].kind.normalVec.2 ≠ 0 := by
    intro hpar
    have hpar_v : v.1 * maze.segments[i].kind.normalVec.1 +
        v.2 * maze.segments[i].kind.normalVec.2 = 0 := by
      simp only [nv, Fin.getElem_fin] at hpar ⊢; linarith
    -- Wait: if `v` were parallel to `s_i`, then `q ∈ s_i.openSegmentSet` implies `q + ε • v ∈ s_i`
    -- for tiny `ε ∈ (0, tStar)`, contradicting `hfh`!
    have hL : (0 : ℝ) < (maze.segments[i].gridLen : ℝ) :=
      Nat.cast_pos.mpr maze.segments[i].gridLen_pos
    have hend : toE2 maze.segments[i].endPt - toE2 maze.segments[i].startPt =
        (maze.segments[i].gridLen : ℝ) • toE2 maze.segments[i].kind.dirVec := by
      apply e2_ext <;> simp [OctSegment.endPt_eq]
    have hv_dir : ∃ β : ℝ, β ≠ 0 ∧ toE2 v = β • toE2 maze.segments[i].kind.dirVec := by
      have hv' : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
        by_contra h; push Not at h; exact hv_ne (Prod.ext h.1 h.2)
      cases hk : maze.segments[i].kind with
      | horizontal =>
        rw [hk] at hpar_v; simp [MirrorKind.normalVec_horizontal] at hpar_v
        refine ⟨(v.1 : ℝ), Int.cast_ne_zero.mpr (by omega), e2_ext ?_ ?_⟩ <;>
          simp [MirrorKind.dirVec_horizontal, hpar_v]
      | vertical =>
        rw [hk] at hpar_v; simp [MirrorKind.normalVec_vertical] at hpar_v
        refine ⟨(v.2 : ℝ), Int.cast_ne_zero.mpr (by omega), e2_ext ?_ ?_⟩ <;>
          simp [MirrorKind.dirVec_vertical, hpar_v]
      | diagPos =>
        rw [hk] at hpar_v; simp [MirrorKind.normalVec_diagPos] at hpar_v
        refine ⟨(v.1 : ℝ), Int.cast_ne_zero.mpr (by omega), e2_ext ?_ ?_⟩
        · simp [MirrorKind.dirVec_diagPos]
        · simp only [MirrorKind.dirVec_diagPos, toE2_one, PiLp.smul_apply, smul_eq_mul,
            Int.cast_one, mul_one]
          exact_mod_cast (by omega : v.2 = v.1)
      | diagNeg =>
        rw [hk] at hpar_v; simp [MirrorKind.normalVec_diagNeg] at hpar_v
        refine ⟨(v.1 : ℝ), Int.cast_ne_zero.mpr (by omega), e2_ext ?_ ?_⟩
        · simp [MirrorKind.dirVec_diagNeg]
        · simp only [MirrorKind.dirVec_diagNeg, toE2_one, PiLp.smul_apply, smul_eq_mul,
            Int.cast_neg, Int.cast_one, mul_neg, mul_one]
          exact_mod_cast (by omega : v.2 = -v.1)
    obtain ⟨β, hβ, hvβ⟩ := hv_dir
    rw [OctSegment.openSegmentSet_eq, openSegment_eq_image', hend] at hq_open
    rcases hq_open with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    let ε : ℝ := min (tStar / 2) (min θ (1 - θ) * (maze.segments[i].gridLen : ℝ) / (2 * |β|))
    have hβpos : 0 < |β| := abs_pos.mpr hβ
    have hε_pos : 0 < ε := by
      apply lt_min (by linarith)
      apply div_pos (mul_pos (lt_min hθ0 (by linarith)) hL) (by linarith)
    have hε_lt : ε < tStar := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε_bound : ε * |β| ≤ min θ (1 - θ) * (maze.segments[i].gridLen : ℝ) / 2 := by
      have h1 : ε ≤ min θ (1 - θ) * (maze.segments[i].gridLen : ℝ) / (2 * |β|) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hβpos)
      have h3 : min θ (1 - θ) * (maze.segments[i].gridLen : ℝ) / (2 * |β|) * |β| =
          min θ (1 - θ) * (maze.segments[i].gridLen : ℝ) / 2 := by
        field_simp [ne_of_gt hβpos]
      linarith
    have hmem_eps : (toE2 maze.segments[i].startPt +
        θ • ((maze.segments[i].gridLen : ℝ) • toE2 maze.segments[i].kind.dirVec)) +
        ε • toE2 v ∈ maze.segments[i].segmentSet := by
      rw [OctSegment.segmentSet_eq, segment_eq_image', hend]
      refine ⟨θ + ε * β / (maze.segments[i].gridLen : ℝ), ⟨?_, ?_⟩, ?_⟩
      · have hle : -(ε * |β|) ≤ ε * β := by
          have := neg_abs_le β; nlinarith
        have hmin1 : min θ (1 - θ) ≤ θ := min_le_left _ _
        have hstep : -(ε * β) / (maze.segments[i].gridLen : ℝ) ≤ θ := by
          rw [div_le_iff₀ hL]; nlinarith
        rw [neg_div] at hstep
        linarith
      · have hle : ε * β ≤ ε * |β| := by
          have := le_abs_self β; nlinarith
        have hmin2 : min θ (1 - θ) ≤ 1 - θ := min_le_right _ _
        have hstep : ε * β / (maze.segments[i].gridLen : ℝ) ≤ 1 - θ := by
          rw [div_le_iff₀ hL]; nlinarith
        linarith
      · dsimp only
        rw [hvβ, add_smul, smul_smul, smul_smul, add_assoc]
        congr 1
        rw [smul_smul, div_mul_cancel₀ _ (ne_of_gt hL)]
    have hhit : ε ∈ hitTimes maze _ (toE2 v) :=
      (mem_hitTimes_iff _ _ _ _).mpr
        ⟨hε_pos, Or.inl ⟨maze.segments[i], List.getElem_mem i.2, hmem_eps⟩⟩
    have := hfh'.2 ε hhit; linarith
  -- Now prove `shootRayExact` from `RatPt.ofInt e` along `nv` returns `.segInterior i`!
  have hback_hit : ∀ s_idx : Fin maze.segments.length,
      (∀ hc, rayHitSegment (RatPt.ofInt e) nv s_idx.1 maze.segments[s_idx] = some hc →
        0 < hc.tDen ∧
        (s_idx = i → (hc.tNum : ℝ) / (hc.tDen : ℝ) = tStar ∧ hc.kind = .segInterior i.1) ∧
        (s_idx ≠ i → tStar < (hc.tNum : ℝ) / (hc.tDen : ℝ))) ∧
      (s_idx = i → ∃ hc, rayHitSegment (RatPt.ofInt e) nv i.1 maze.segments[i] = some hc ∧
        (hc.tNum : ℝ) / (hc.tDen : ℝ) = tStar ∧ hc.kind = .segInterior i.1) := by
    intro s_idx
    by_cases hsi : s_idx = i
    · rcases hsi with rfl
      have hsp := rayHitSegment_spec (RatPt.ofInt e) hnv_ne s_idx.1 maze.segments[s_idx]
        (Or.inr hsi_trans)
      have hmem_si : (RatPt.ofInt e).toE2 + tStar • toE2 nv ∈ maze.segments[s_idx].segmentSet := by
        rw [ratPt_toE2_ofInt, hback_pt]; exact openSegmentSet_subset_segmentSet _ hq_open
      obtain ⟨hc₀, hhc₀, hle₀⟩ := hsp.2 tStar htStar_pos hmem_si
      obtain ⟨hpos₀, hden₀, hmem₀, hmin₀, hkind₀⟩ := hsp.1 hc₀ hhc₀
      have ht_eq : (hc₀.tNum : ℝ) / (hc₀.tDen : ℝ) = tStar := by
        by_contra hne
        have hlt : (hc₀.tNum : ℝ) / (hc₀.tDen : ℝ) < tStar := lt_of_le_of_ne hle₀ hne
        rw [ratPt_toE2_ofInt] at hmem₀
        exact hfree_seg maze.segments[s_idx] (List.getElem_mem s_idx.2) _
          (div_pos (Int.cast_pos.mpr hpos₀) (Nat.cast_pos.mpr hden₀)) hlt hmem₀
      have hk_eq : hc₀.kind = .segInterior s_idx.1 := by
        cases hk : hc₀.kind with
        | segInterior j => rw [hk] at hkind₀; rw [hkind₀.1]
        | endpoint ep =>
          rw [hk] at hkind₀
          have hq_ep : q = toE2 ep := by
            rw [← hback_pt, ← ht_eq, ← ratPt_toE2_ofInt]; exact hkind₀.1
          rcases hkind₀.2 with rfl | rfl
          · exact absurd (hq_ep ▸ hq_open) (startPt_notMem_openSegmentSet _)
          · exact absurd (hq_ep ▸ hq_open) (endPt_notMem_openSegmentSet _)
        | startPt => rw [hk] at hkind₀; exact hkind₀.elim
      refine ⟨fun hc hhc => ?_, fun _ => ⟨hc₀, hhc₀, ht_eq, hk_eq⟩⟩
      rw [hhc₀] at hhc; cases hhc
      exact ⟨hden₀, fun _ => ⟨ht_eq, hk_eq⟩, fun h => (h rfl).elim⟩
    · refine ⟨fun hc hhc => ?_, fun h => (hsi h).elim⟩
      by_cases hvn : nv.1 * maze.segments[s_idx].kind.normalVec.1 +
          nv.2 * maze.segments[s_idx].kind.normalVec.2 = 0
      · have hpar := rayHitSegment_none_of_parallel_free e hnv_ne s_idx.1 maze.segments[s_idx]
          htStar_pos hvn (hfree_seg maze.segments[s_idx] (List.getElem_mem s_idx.2))
        have hden : 0 < hc.tDen := by
          have hseg_eq : rayHitSegment (RatPt.ofInt e) nv s_idx.1 maze.segments[s_idx] =
              pickCloserHit
                (rayHitGridPt (RatPt.ofInt e) nv maze.segments[s_idx].startPt
                  (.endpoint maze.segments[s_idx].startPt))
                (rayHitGridPt (RatPt.ofInt e) nv maze.segments[s_idx].endPt
                  (.endpoint maze.segments[s_idx].endPt)) := by
            simp only [rayHitSegment_eq, hvn, ↓reduceIte]
          rw [hseg_eq] at hhc
          have ha := rayHitGridPt_spec (RatPt.ofInt e) hnv_ne maze.segments[s_idx].startPt
            (.endpoint maze.segments[s_idx].startPt)
          have hb := rayHitGridPt_spec (RatPt.ofInt e) hnv_ne maze.segments[s_idx].endPt
            (.endpoint maze.segments[s_idx].endPt)
          have hp := (pickCloserHit_spec _ _ (fun h hh => (ha.1 h hh).2.1)
            (fun h hh => (hb.1 h hh).2.1)).1 hc hhc
          rcases hp.1 with hh | hh
          · exact (ha.1 hc hh).2.1
          · exact (hb.1 hc hh).2.1
        have hge : tStar ≤ (hc.tNum : ℝ) / (hc.tDen : ℝ) := by
          rcases hpar with hnone | hge
          · rw [hnone] at hhc; cases hhc
          · exact hge hc hhc
        have hne_t : (hc.tNum : ℝ) / (hc.tDen : ℝ) ≠ tStar := by
          intro heqt
          -- If parallel hit at `tStar`, then `q = toE2 e + tStar • nv` is an endpoint of `s_idx`,
          -- contradicting `PairwiseNonCrossing` since `q ∈ s_i.openSegmentSet`!
          have hseg_eq : rayHitSegment (RatPt.ofInt e) nv s_idx.1 maze.segments[s_idx] =
              pickCloserHit
                (rayHitGridPt (RatPt.ofInt e) nv maze.segments[s_idx].startPt
                  (.endpoint maze.segments[s_idx].startPt))
                (rayHitGridPt (RatPt.ofInt e) nv maze.segments[s_idx].endPt
                  (.endpoint maze.segments[s_idx].endPt)) := by
            simp only [rayHitSegment_eq, hvn, ↓reduceIte]
          rw [hseg_eq] at hhc
          have ha := rayHitGridPt_spec (RatPt.ofInt e) hnv_ne maze.segments[s_idx].startPt
            (.endpoint maze.segments[s_idx].startPt)
          have hb := rayHitGridPt_spec (RatPt.ofInt e) hnv_ne maze.segments[s_idx].endPt
            (.endpoint maze.segments[s_idx].endPt)
          have hp := (pickCloserHit_spec _ _ (fun h hh => (ha.1 h hh).2.1)
            (fun h hh => (hb.1 h hh).2.1)).1 hc hhc
          have hnc := maze.nonCrossing s_idx i hsi
          rcases hp.1 with hh | hh
          · have hpt := (ha.1 hc hh).2.2.2
            rw [ratPt_toE2_ofInt, heqt, hback_pt] at hpt
            exact hnc.2.1 (hpt ▸ hq_open)
          · have hpt := (hb.1 hc hh).2.2.2
            rw [ratPt_toE2_ofInt, heqt, hback_pt] at hpt
            exact hnc.2.2 (hpt ▸ hq_open)
        exact ⟨hden, fun h => (hsi h).elim, fun _ => lt_of_le_of_ne hge (Ne.symm hne_t)⟩
      · have hsp := rayHitSegment_spec (RatPt.ofInt e) hnv_ne s_idx.1 maze.segments[s_idx]
          (Or.inr hvn)
        obtain ⟨hpos, hden, hmem, _, _⟩ := hsp.1 hc hhc
        rw [ratPt_toE2_ofInt] at hmem
        have hge : tStar ≤ (hc.tNum : ℝ) / (hc.tDen : ℝ) := by
          by_contra hlt; push Not at hlt
          exact hfree_seg maze.segments[s_idx] (List.getElem_mem s_idx.2) _
            (div_pos (Int.cast_pos.mpr hpos) (Nat.cast_pos.mpr hden)) hlt hmem
        have hne_t : (hc.tNum : ℝ) / (hc.tDen : ℝ) ≠ tStar := by
          intro heqt
          rw [heqt, hback_pt] at hmem
          have hnc := maze.nonCrossing s_idx i hsi
          rw [OctSegment.segmentSet_eq_open_union_endpoints] at hmem
          rcases hmem with hopen | hst | hen
          · exact Set.disjoint_left.mp hnc.1 hopen hq_open
          · exact hnc.2.1 (hst ▸ hq_open)
          · exact hnc.2.2 (hen ▸ hq_open)
        exact ⟨hden, fun h => (hsi h).elim, fun _ => lt_of_le_of_ne hge (Ne.symm hne_t)⟩
  -- Fold over `shootRaySegs`: segment `i` achieves `tStar` strictly before every other segment.
  have hsegs_res : ∃ hc, shootRaySegs (RatPt.ofInt e) nv 0 maze.segments = some hc ∧
      0 < hc.tDen ∧ (hc.tNum : ℝ) / (hc.tDen : ℝ) = tStar ∧ hc.kind = .segInterior i.1 := by
    have hfold : ∀ (base : ℕ) (l : List OctSegment)
        (hlen : base + l.length ≤ maze.segments.length)
        (hsub : ∀ (j : Fin l.length), l[j] = maze.segments[base + j.1]'(by omega)),
        (∀ hc, shootRaySegs (RatPt.ofInt e) nv base l = some hc →
          0 < hc.tDen ∧
          ((i.1 < base ∨ base + l.length ≤ i.1) → tStar < (hc.tNum : ℝ) / (hc.tDen : ℝ)) ∧
          (base ≤ i.1 ∧ i.1 < base + l.length →
            (hc.tNum : ℝ) / (hc.tDen : ℝ) = tStar ∧ hc.kind = .segInterior i.1)) ∧
        (base ≤ i.1 ∧ i.1 < base + l.length →
          ∃ hc, shootRaySegs (RatPt.ofInt e) nv base l = some hc ∧
            0 < hc.tDen ∧ (hc.tNum : ℝ) / (hc.tDen : ℝ) = tStar ∧ hc.kind = .segInterior i.1) := by
      intro base l
      induction l generalizing base with
      | nil =>
        intro _ _
        exact ⟨fun _ h => by simp [shootRaySegs_nil] at h, fun h => by simp at h; omega⟩
      | cons s rest ih =>
        intro hlen hsub
        have hbase_lt : base < maze.segments.length := by simp at hlen; omega
        have h0 : s = maze.segments[base]'hbase_lt := by
          have := hsub ⟨0, by simp⟩
          simpa using this
        have htail_len : (base + 1) + rest.length ≤ maze.segments.length := by
          simp at hlen; omega
        have htail_sub : ∀ (j : Fin rest.length),
            rest[j] = maze.segments[(base + 1) + j.1]'(by omega) := by
          intro j
          have hj := hsub ⟨j.1 + 1, by simp [j.2]⟩
          simpa [show base + (j.1 + 1) = base + 1 + j.1 by omega] using hj
        have hih := ih (base + 1) htail_len htail_sub
        have hcur := hback_hit ⟨base, hbase_lt⟩
        have hcur_eq : rayHitSegment (RatPt.ofInt e) nv base s =
            rayHitSegment (RatPt.ofInt e) nv base (maze.segments[base]'hbase_lt) := by rw [h0]
        have hpick := pickCloserHit_spec
          (rayHitSegment (RatPt.ofInt e) nv base s)
          (shootRaySegs (RatPt.ofInt e) nv (base + 1) rest)
          (fun h hh => (hcur.1 h (hcur_eq ▸ hh)).1)
          (fun h hh => (hih.1 h hh).1)
        simp only [shootRaySegs_cons]
        have hden_all : ∀ hc, pickCloserHit (rayHitSegment (RatPt.ofInt e) nv base s)
            (shootRaySegs (RatPt.ofInt e) nv (base + 1) rest) = some hc → 0 < hc.tDen := by
          intro hc hhc
          rcases (hpick.1 hc hhc).1 with hh | hh
          · exact (hcur.1 hc (hcur_eq ▸ hh)).1
          · exact (hih.1 hc hh).1
        have hwin : base ≤ i.1 ∧ i.1 < base + (s :: rest).length →
            ∃ hc, pickCloserHit (rayHitSegment (RatPt.ofInt e) nv base s)
              (shootRaySegs (RatPt.ofInt e) nv (base + 1) rest) = some hc ∧
              0 < hc.tDen ∧ (hc.tNum : ℝ) / (hc.tDen : ℝ) = tStar ∧ hc.kind = .segInterior i.1 := by
          intro hir
          by_cases hbi : base = i.1
          · have hfin : (⟨base, hbase_lt⟩ : Fin maze.segments.length) = i := Fin.ext hbi
            obtain ⟨hc₀, hhc₀, ht₀, hk₀⟩ := hcur.2 hfin
            have hhc₀' : rayHitSegment (RatPt.ofInt e) nv base s = some hc₀ := by
              rw [hcur_eq]; simpa [hbi] using hhc₀
            obtain ⟨hc, hhc⟩ := Option.isSome_iff_exists.mp (hpick.2 (Or.inl (by simp [hhc₀'])))
            obtain ⟨hm, hle1, _⟩ := hpick.1 hc hhc
            have hle_t : (hc.tNum : ℝ) / (hc.tDen : ℝ) ≤ tStar := by
              rw [← ht₀]; exact hle1 hc₀ hhc₀'
            rcases hm with hh | hh
            · rw [hhc₀'] at hh; cases hh
              exact ⟨hc₀, hhc, (hcur.1 hc₀ (hcur_eq ▸ hhc₀')).1, ht₀, hk₀⟩
            · have hgt := (hih.1 hc hh).2.1 (Or.inl (by omega))
              linarith
          · obtain ⟨hc₀, hhc₀, hden₀, ht₀, hk₀⟩ := hih.2 ⟨by omega, by simp at hir; omega⟩
            obtain ⟨hc, hhc⟩ := Option.isSome_iff_exists.mp (hpick.2 (Or.inr (by simp [hhc₀])))
            obtain ⟨hm, _, hle2⟩ := hpick.1 hc hhc
            have hle_t : (hc.tNum : ℝ) / (hc.tDen : ℝ) ≤ tStar := by
              rw [← ht₀]; exact hle2 hc₀ hhc₀
            rcases hm with hh | hh
            · have hne_f : (⟨base, hbase_lt⟩ : Fin maze.segments.length) ≠ i :=
                fun h => hbi (congrArg Fin.val h)
              have hgt := (hcur.1 hc (hcur_eq ▸ hh)).2.2 hne_f
              linarith
            · rw [hhc₀] at hh; cases hh
              exact ⟨hc₀, hhc, hden₀, ht₀, hk₀⟩
        refine ⟨fun hc hhc => ⟨hden_all hc hhc, ?_, ?_⟩, hwin⟩
        · intro hout
          rcases (hpick.1 hc hhc).1 with hh | hh
          · have hne_f : (⟨base, hbase_lt⟩ : Fin maze.segments.length) ≠ i := by
              intro h; have : base = i.1 := congrArg Fin.val h; simp at hout; omega
            exact (hcur.1 hc (hcur_eq ▸ hh)).2.2 hne_f
          · exact (hih.1 hc hh).2.1 (by simp at hout; omega)
        · intro hir
          obtain ⟨hc', hhc', _, ht', hk'⟩ := hwin hir
          rw [hhc'] at hhc; cases hhc; exact ⟨ht', hk'⟩
    have h0 := (hfold 0 maze.segments (by simp) (fun j => by simp)).2
      ⟨Nat.zero_le _, by simp [i.2]⟩
    exact h0
  obtain ⟨hc, hhc_segs, hden_hc, ht_hc, hk_hc⟩ := hsegs_res
  have hshoot_eq : shootRayExact maze.segments maze.startPt checkStart (RatPt.ofInt e) nv =
      some hc := by
    simp only [shootRayExact_eq, hhc_segs]
    by_cases hcs : checkStart = true
    · simp only [hcs, ↓reduceIte]
      have hst := rayHitGridPt_spec (RatPt.ofInt e) hnv_ne maze.startPt .startPt
      cases hst_res : rayHitGridPt (RatPt.ofInt e) nv maze.startPt .startPt with
      | none => simp [pickCloserHit_none_left]
      | some hs =>
        obtain ⟨hs_pos, hs_den, _, hs_pt⟩ := hst.1 hs hst_res
        rw [ratPt_toE2_ofInt] at hs_pt
        have hs_gt : tStar < (hs.tNum : ℝ) / (hs.tDen : ℝ) := by
          by_contra hle; push Not at hle
          exact hfree_st hcs _ (div_pos (Int.cast_pos.mpr hs_pos) (Nat.cast_pos.mpr hs_den))
            hle hs_pt
        have hlt_int : hc.tNum * (hs.tDen : ℤ) < hs.tNum * (hc.tDen : ℤ) := by
          have hd1 : (0 : ℝ) < (hc.tDen : ℝ) := Nat.cast_pos.mpr hden_hc
          have hd2 : (0 : ℝ) < (hs.tDen : ℝ) := Nat.cast_pos.mpr hs_den
          have hdiv : (hc.tNum : ℝ) / (hc.tDen : ℝ) < (hs.tNum : ℝ) / (hs.tDen : ℝ) := by
            linarith
          have hmul := (div_lt_div_iff₀ hd1 hd2).mp hdiv
          exact_mod_cast hmul
        have hnot_lt : ¬ (hs.tNum * (hc.tDen : ℤ) < hc.tNum * (hs.tDen : ℤ)) := by omega
        simp [pickCloserHit_some, hnot_lt, hlt_int]
    · simp [hcs]
  simp only [dirSplitPairs_eq, List.mem_filterMap]
  refine ⟨e, he_crit, ?_⟩
  dsimp only [v, nv, checkStart] at hshoot_eq
  simp [hshoot_eq, hk_hc]

private theorem linear_seg_hit_param (v₀ : ℤ × ℤ) (g : D4) (sⱼ : OctSegment)
    (o₁ o₂ : E2) (κ : ℤ)
    (hkap1 : kappaE2 v₀ g o₁ = (κ : ℝ)) (hkap2 : kappaE2 v₀ g o₂ = (κ : ℝ) + 1)
    (hlo_j : segKappaLo v₀ sⱼ g ≤ κ) (hhi_j : κ + 1 ≤ segKappaHi v₀ sⱼ g) :
    let v := g.act v₀
    let qθ : ℝ → E2 := fun θ => (1 - θ) • o₁ + θ • o₂
    ∃ t₁ t₂ : ℝ,
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        qθ θ + ((1 - θ) * t₁ + θ * t₂) • toE2 v ∈ sⱼ.segmentSet ∧
        (0 < θ → θ < 1 →
          qθ θ + ((1 - θ) * t₁ + θ * t₂) • toE2 v ∈ sⱼ.openSegmentSet)) ∧
      (∀ t : ℝ, o₁ + t • toE2 v ∈ sⱼ.mirror.line ↔ t = t₁) ∧
      (∀ t : ℝ, o₂ + t • toE2 v ∈ sⱼ.mirror.line ↔ t = t₂) := by
  intro v qθ
  have hqθ_kap : ∀ θ : ℝ, kappaE2 v₀ g (qθ θ) = (κ : ℝ) + θ := by
    intro θ
    have hlin : kappaE2 v₀ g ((1 - θ) • o₁ + θ • o₂) =
        (1 - θ) * kappaE2 v₀ g o₁ + θ * kappaE2 v₀ g o₂ := by
      simp only [kappaE2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hlin, hkap1, hkap2]; ring
  have hstep_j : 0 < segStep v₀ sⱼ g := by
    have hd := segKappa_diff v₀ sⱼ g
    have hgt : (0 : ℤ) < (sⱼ.gridLen : ℤ) * (segStep v₀ sⱼ g : ℤ) := by omega
    have hmul : 0 < sⱼ.gridLen * segStep v₀ sⱼ g := by exact_mod_cast hgt
    exact Nat.pos_of_mul_pos_left hmul
  have hvn_j : v.1 * sⱼ.kind.normalVec.1 + v.2 * sⱼ.kind.normalVec.2 ≠ 0 := by
    intro h0; exact Nat.ne_of_gt hstep_j ((segStep_eq_zero_iff_dot_normal v₀ sⱼ g).mpr h0)
  have hvnR : (v.1 : ℝ) * (sⱼ.kind.normalVec.1 : ℝ) +
      (v.2 : ℝ) * (sⱼ.kind.normalVec.2 : ℝ) ≠ 0 := by exact_mod_cast hvn_j
  let tOf : E2 → ℝ := fun p =>
    ((sⱼ.mirror.offset : ℝ) -
      (p 0 * (sⱼ.kind.normalVec.1 : ℝ) + p 1 * (sⱼ.kind.normalVec.2 : ℝ))) /
      ((v.1 : ℝ) * (sⱼ.kind.normalVec.1 : ℝ) + (v.2 : ℝ) * (sⱼ.kind.normalVec.2 : ℝ))
  have htOf_iff : ∀ (p : E2) (t : ℝ), p + t • toE2 v ∈ sⱼ.mirror.line ↔ t = tOf p := by
    intro p t
    rw [sⱼ.mem_line_iff_dot_normal]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_zero, toE2_one, tOf]
    constructor
    · intro h; rw [eq_div_iff hvnR]; linarith
    · intro ht
      rw [ht]
      calc (p 0 +
            ((sⱼ.mirror.offset : ℝ) -
              (p 0 * (sⱼ.kind.normalVec.1 : ℝ) + p 1 * (sⱼ.kind.normalVec.2 : ℝ))) /
              ((v.1 : ℝ) * (sⱼ.kind.normalVec.1 : ℝ) + (v.2 : ℝ) * (sⱼ.kind.normalVec.2 : ℝ)) *
              (v.1 : ℝ)) * (sⱼ.kind.normalVec.1 : ℝ) +
          (p 1 +
            ((sⱼ.mirror.offset : ℝ) -
              (p 0 * (sⱼ.kind.normalVec.1 : ℝ) + p 1 * (sⱼ.kind.normalVec.2 : ℝ))) /
              ((v.1 : ℝ) * (sⱼ.kind.normalVec.1 : ℝ) + (v.2 : ℝ) * (sⱼ.kind.normalVec.2 : ℝ)) *
              (v.2 : ℝ)) * (sⱼ.kind.normalVec.2 : ℝ)
          = (p 0 * (sⱼ.kind.normalVec.1 : ℝ) + p 1 * (sⱼ.kind.normalVec.2 : ℝ)) +
            (((sⱼ.mirror.offset : ℝ) -
              (p 0 * (sⱼ.kind.normalVec.1 : ℝ) + p 1 * (sⱼ.kind.normalVec.2 : ℝ))) /
              ((v.1 : ℝ) * (sⱼ.kind.normalVec.1 : ℝ) + (v.2 : ℝ) * (sⱼ.kind.normalVec.2 : ℝ))) *
              ((v.1 : ℝ) * (sⱼ.kind.normalVec.1 : ℝ) +
                (v.2 : ℝ) * (sⱼ.kind.normalVec.2 : ℝ)) := by ring
        _ = (p 0 * (sⱼ.kind.normalVec.1 : ℝ) + p 1 * (sⱼ.kind.normalVec.2 : ℝ)) +
            ((sⱼ.mirror.offset : ℝ) -
              (p 0 * (sⱼ.kind.normalVec.1 : ℝ) + p 1 * (sⱼ.kind.normalVec.2 : ℝ))) := by
            rw [div_mul_cancel₀ _ hvnR]
        _ = (sⱼ.mirror.offset : ℝ) := by ring
  refine ⟨tOf o₁, tOf o₂, ?_, htOf_iff o₁, htOf_iff o₂⟩
  intro θ hθ0 hθ1
  have ht_lin : (1 - θ) * tOf o₁ + θ * tOf o₂ = tOf (qθ θ) := by
    simp only [tOf, qθ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hvnR]; ring
  set pθ := qθ θ + ((1 - θ) * tOf o₁ + θ * tOf o₂) • toE2 v
  have hpθ_line : pθ ∈ sⱼ.mirror.line := (htOf_iff (qθ θ) _).mpr ht_lin
  have hpθ_kap : kappaE2 v₀ g pθ = (κ : ℝ) + θ := by
    rw [kappaE2_ray_const, hqθ_kap]
  set ka := kappaInt v₀ g sⱼ.startPt
  set kb := kappaInt v₀ g sⱼ.endPt
  have hba_ne : (kb : ℝ) - (ka : ℝ) ≠ 0 := by
    have hne : kb ≠ ka := by simp only [segKappaLo_eq, segKappaHi_eq] at hlo_j hhi_j; omega
    exact sub_ne_zero.mpr (fun h => hne (Int.cast_injective h))
  let lam : ℝ := ((κ : ℝ) + θ - (ka : ℝ)) / ((kb : ℝ) - (ka : ℝ))
  have hpt_eq : pθ = (1 - lam) • toE2 sⱼ.startPt + lam • toE2 sⱼ.endPt := by
    have hlam_line : (1 - lam) • toE2 sⱼ.startPt + lam • toE2 sⱼ.endPt ∈ sⱼ.mirror.line := by
      have h1 : toE2 sⱼ.startPt ∈ sⱼ.mirror.line :=
        OctMirror.ofKindPoint_mem_line sⱼ.kind sⱼ.startPt
      have h2 : toE2 sⱼ.endPt ∈ sⱼ.mirror.line := sⱼ.endPt_mem_mirror_line
      rw [sⱼ.mem_line_iff_dot_normal] at h1 h2 ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc _ = (1 - lam) * ((toE2 sⱼ.startPt) 0 * (sⱼ.kind.normalVec.1 : ℝ) +
                (toE2 sⱼ.startPt) 1 * (sⱼ.kind.normalVec.2 : ℝ)) +
               lam * ((toE2 sⱼ.endPt) 0 * (sⱼ.kind.normalVec.1 : ℝ) +
                (toE2 sⱼ.endPt) 1 * (sⱼ.kind.normalVec.2 : ℝ)) := by ring
        _ = (1 - lam) * (sⱼ.mirror.offset : ℝ) + lam * (sⱼ.mirror.offset : ℝ) := by rw [h1, h2]
        _ = (sⱼ.mirror.offset : ℝ) := by ring
    have hlam_kap : kappaE2 v₀ g ((1 - lam) • toE2 sⱼ.startPt + lam • toE2 sⱼ.endPt) =
        (κ : ℝ) + θ := by
      have hlin : kappaE2 v₀ g ((1 - lam) • toE2 sⱼ.startPt + lam • toE2 sⱼ.endPt) =
          (1 - lam) * (ka : ℝ) + lam * (kb : ℝ) := by
        simp only [kappaE2_eq, kappaInt_eq, ka, kb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          toE2_zero, toE2_one, Int.cast_mul, Int.cast_sub]; ring
      rw [hlin]; dsimp only [lam]; field_simp [hba_ne]; ring
    rw [sⱼ.mem_line_iff_dot_normal] at hpθ_line hlam_line
    have hcr : pθ 0 * (v.2 : ℝ) - pθ 1 * (v.1 : ℝ) =
        ((1 - lam) • toE2 sⱼ.startPt + lam • toE2 sⱼ.endPt) 0 * (v.2 : ℝ) -
        ((1 - lam) • toE2 sⱼ.startPt + lam • toE2 sⱼ.endPt) 1 * (v.1 : ℝ) := by
      have heq_k : kappaE2 v₀ g pθ =
          kappaE2 v₀ g ((1 - lam) • toE2 sⱼ.startPt + lam • toE2 sⱼ.endPt) := by
        rw [hpθ_kap, hlam_kap]
      simp only [kappaE2_eq] at heq_k
      have hdet_ne : (g.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr g.det_ne_zero
      exact mul_left_cancel₀ hdet_ne heq_k
    set q' := (1 - lam) • toE2 sⱼ.startPt + lam • toE2 sⱼ.endPt
    have hlin1 : (pθ 0 - q' 0) * (sⱼ.kind.normalVec.1 : ℝ) +
        (pθ 1 - q' 1) * (sⱼ.kind.normalVec.2 : ℝ) = 0 := by linarith
    have hlin2 : (pθ 0 - q' 0) * (v.2 : ℝ) - (pθ 1 - q' 1) * (v.1 : ℝ) = 0 := by linarith
    have hx : (pθ 0 - q' 0) * ((v.1 : ℝ) * (sⱼ.kind.normalVec.1 : ℝ) +
        (v.2 : ℝ) * (sⱼ.kind.normalVec.2 : ℝ)) = 0 := by
      calc _ = ((pθ 0 - q' 0) * (sⱼ.kind.normalVec.1 : ℝ) +
                (pθ 1 - q' 1) * (sⱼ.kind.normalVec.2 : ℝ)) * (v.1 : ℝ) +
               ((pθ 0 - q' 0) * (v.2 : ℝ) - (pθ 1 - q' 1) * (v.1 : ℝ)) *
                (sⱼ.kind.normalVec.2 : ℝ) := by ring
        _ = 0 := by rw [hlin1, hlin2]; ring
    have hy : (pθ 1 - q' 1) * ((v.1 : ℝ) * (sⱼ.kind.normalVec.1 : ℝ) +
        (v.2 : ℝ) * (sⱼ.kind.normalVec.2 : ℝ)) = 0 := by
      calc _ = ((pθ 0 - q' 0) * (sⱼ.kind.normalVec.1 : ℝ) +
                (pθ 1 - q' 1) * (sⱼ.kind.normalVec.2 : ℝ)) * (v.2 : ℝ) -
               ((pθ 0 - q' 0) * (v.2 : ℝ) - (pθ 1 - q' 1) * (v.1 : ℝ)) *
                (sⱼ.kind.normalVec.1 : ℝ) := by ring
        _ = 0 := by rw [hlin1, hlin2]; ring
    exact e2_ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hvnR))
      (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hvnR))
  have hlo_le : (min ka kb : ℝ) ≤ (κ : ℝ) + θ := by
    have : (segKappaLo v₀ sⱼ g : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hlo_j
    simp only [segKappaLo_eq, Int.cast_min] at this; linarith
  have hhi_le : (κ : ℝ) + θ ≤ (max ka kb : ℝ) := by
    have : ((κ + 1 : ℤ) : ℝ) ≤ (segKappaHi v₀ sⱼ g : ℝ) := by exact_mod_cast hhi_j
    simp only [segKappaHi_eq, Int.cast_max, Int.cast_add, Int.cast_one] at this; linarith
  have hlam01 : 0 ≤ lam ∧ lam ≤ 1 := by
    dsimp only [lam]
    rcases lt_or_gt_of_ne (sub_ne_zero.mp hba_ne) with hlt | hgt
    · rw [min_eq_right (le_of_lt hlt)] at hlo_le
      rw [max_eq_left (le_of_lt hlt)] at hhi_le
      exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
        (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
    · rw [min_eq_left (le_of_lt hgt)] at hlo_le
      rw [max_eq_right (le_of_lt hgt)] at hhi_le
      exact ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩
  refine ⟨?_, fun hθ0' hθ1' => ?_⟩
  · rw [OctSegment.segmentSet_eq, segment_eq_image]
    exact ⟨lam, hlam01, hpt_eq.symm⟩
  · rw [OctSegment.openSegmentSet_eq, openSegment_eq_image]
    have hlo_lt : (min ka kb : ℝ) < (κ : ℝ) + θ := by
      have : (segKappaLo v₀ sⱼ g : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hlo_j
      simp only [segKappaLo_eq, Int.cast_min] at this; linarith
    have hhi_lt : (κ : ℝ) + θ < (max ka kb : ℝ) := by
      have : ((κ + 1 : ℤ) : ℝ) ≤ (segKappaHi v₀ sⱼ g : ℝ) := by exact_mod_cast hhi_j
      simp only [segKappaHi_eq, Int.cast_max, Int.cast_add, Int.cast_one] at this; linarith
    refine ⟨lam, ?_, hpt_eq.symm⟩
    dsimp only [lam]
    rcases lt_or_gt_of_ne (sub_ne_zero.mp hba_ne) with hlt | hgt
    · rw [min_eq_right (le_of_lt hlt)] at hlo_lt
      rw [max_eq_left (le_of_lt hlt)] at hhi_lt
      exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
        (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
    · rw [min_eq_left (le_of_lt hgt)] at hlo_lt
      rw [max_eq_right (le_of_lt hgt)] at hhi_lt
      exact ⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- **Linear-Interpolation Constancy Theorem**: If `κ` and `κ + 1` are two consecutive integers
strictly inside `(segKappaLo v₀ s_i g, segKappaHi v₀ s_i g)` and neither belongs to `dirSplitPairs`
for segment `i`, then the first-hit outcomes from `segPtOfKappa v₀ s_i g κ` and
`segPtOfKappa v₀ s_i g (κ + 1)` are identical: either both escape, or both hit the open interior
of the EXACT same segment `j`. -/
theorem firstHit_const_succ (maze : MirrorMaze) (g : D4) {i : Fin maze.segments.length} {κ : ℤ}
    (hlo : segKappaLo (primitiveDir maze.startDir) maze.segments[i] g < κ)
    (hhi : κ + 1 < segKappaHi (primitiveDir maze.startDir) maze.segments[i] g)
    (hnot1 : (i.1, κ) ∉ dirSplitPairs (primitiveDir maze.startDir) maze.segments maze.startPt g)
    (hnot2 : (i.1, κ + 1) ∉
      dirSplitPairs (primitiveDir maze.startDir) maze.segments maze.startPt g) :
    let v₀ := primitiveDir maze.startDir
    let v := g.act v₀
    let cs := decide (v = v₀)
    let r₁ := shootRayExact maze.segments maze.startPt cs
      (segPtOfKappa v₀ maze.segments[i] g κ) v
    let r₂ := shootRayExact maze.segments maze.startPt cs
      (segPtOfKappa v₀ maze.segments[i] g (κ + 1)) v
    (r₁ = none ∧ r₂ = none) ∨
      ∃ j : Fin maze.segments.length,
        (∃ h₁, r₁ = some h₁ ∧ h₁.kind = .segInterior j.1) ∧
        (∃ h₂, r₂ = some h₂ ∧ h₂.kind = .segInterior j.1) := by
  intro v₀ v cs r₁ r₂
  have hcop0 := primitiveDir_coprime maze.startDir_ne_zero
  have hcop := g.coprime_act hcop0
  have hv_ne : v ≠ (0, 0) := by
    intro h0; change Nat.Coprime v.1.natAbs v.2.natAbs at hcop; rw [h0] at hcop; simp at hcop
  set sᵢ := maze.segments[i]
  have hstep_i : 0 < segStep v₀ sᵢ g := by
    have hd := segKappa_diff v₀ sᵢ g
    change segKappaLo v₀ sᵢ g < κ at hlo
    change κ + 1 < segKappaHi v₀ sᵢ g at hhi
    have hgt : (0 : ℤ) < (sᵢ.gridLen : ℤ) * (segStep v₀ sᵢ g : ℤ) := by omega
    have hmul : 0 < sᵢ.gridLen * segStep v₀ sᵢ g := by exact_mod_cast hgt
    exact Nat.pos_of_mul_pos_left hmul
  have htrans_i : v.1 * sᵢ.kind.normalVec.1 + v.2 * sᵢ.kind.normalVec.2 ≠ 0 := by
    intro h0; exact Nat.ne_of_gt hstep_i ((segStep_eq_zero_iff_dot_normal v₀ sᵢ g).mpr h0)
  set o₁ := segPtOfKappa v₀ sᵢ g κ
  set o₂ := segPtOfKappa v₀ sᵢ g (κ + 1)
  have ho₁ := segPtOfKappa_spec hcop0 sᵢ g hlo (by omega)
  have ho₂ := segPtOfKappa_spec hcop0 sᵢ g (by omega) hhi
  have hvalid : ∀ (o : RatPt), o.toE2 ∈ sᵢ.openSegmentSet →
      ∀ s ∈ maze.segments, o.toE2 ∉ s.segmentSet ∨
        v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 ≠ 0 := by
    intro o ho s hs
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
    by_cases heq : (⟨idx, hidx⟩ : Fin maze.segments.length) = i
    · subst heq; exact Or.inr htrans_i
    · left
      have hnc := maze.nonCrossing ⟨idx, hidx⟩ i heq
      rw [OctSegment.segmentSet_eq_open_union_endpoints]
      rintro (hopen | hst | hen)
      · exact Set.disjoint_left.mp hnc.1 hopen ho
      · exact hnc.2.1 (hst ▸ ho)
      · exact hnc.2.2 (hen ▸ ho)
  have hsp₁ := shootRayExact_spec maze o₁ hcop (hvalid o₁ ho₁.1)
  have hsp₂ := shootRayExact_spec maze o₂ hcop (hvalid o₂ ho₂.1)
  -- Helper: any ray from `o₁` or `o₂` cannot hit an endpoint or `startPt` first.
  have hno_crit : ∀ (k : ℤ) (o : RatPt),
      o.toE2 ∈ sᵢ.openSegmentSet → kappaE2 v₀ g o.toE2 = (k : ℝ) →
      (i.1, k) ∉ dirSplitPairs v₀ maze.segments maze.startPt g →
      ∀ hc, shootRayExact maze.segments maze.startPt cs o v = some hc →
        ∃ j : Fin maze.segments.length, hc.kind = .segInterior j.1 := by
    intro k o ho hkap hnot hc hhc
    have hsp := (shootRayExact_spec maze o hcop (hvalid o ho)).2 hc hhc
    obtain ⟨_, _, hfh, hkind⟩ := hsp
    cases hk : hc.kind with
    | segInterior j =>
      rw [hk] at hkind
      exact ⟨⟨j, hkind.1⟩, rfl⟩
    | endpoint e =>
      rw [hk] at hkind
      rcases hkind with ⟨s, hs, hpt, hep⟩
      have he_crit : e ∈ critPoints maze.segments maze.startPt cs := by
        simp only [critPoints_eq, List.mem_append, List.mem_flatMap]
        left; exact ⟨s, hs, by rcases hep with rfl | rfl <;> simp⟩
      have hkap_e : kappaInt v₀ g e = k := by
        have h1 : (kappaInt v₀ g e : ℝ) = (k : ℝ) := by
          rw [← kappaE2_toE2, ← hpt, kappaE2_ray_const, hkap]
        exact Int.cast_injective h1
      have hmem := mem_dirSplitPairs_of_forward_hit_crit maze g ho he_crit hfh hpt
      rw [hkap_e] at hmem
      exact (hnot hmem).elim
    | startPt =>
      rw [hk] at hkind
      have hcs : cs = true := by
        have hprim := sameRayDir_primitiveDir maze.startDir_ne_zero
        have hv_eq := (sameRayDir_toE2_iff_eq hcop hcop0).mp
          (sameRayDir_trans hkind.2 (sameRayDir_symm hprim))
        exact decide_eq_true hv_eq
      have he_crit : maze.startPt ∈ critPoints maze.segments maze.startPt cs := by
        simp [critPoints_eq, hcs]
      have hkap_e : kappaInt v₀ g maze.startPt = k := by
        have h1 : (kappaInt v₀ g maze.startPt : ℝ) = (k : ℝ) := by
          rw [← kappaE2_toE2, ← hkind.1, kappaE2_ray_const, hkap]
        exact Int.cast_injective h1
      have hmem := mem_dirSplitPairs_of_forward_hit_crit maze g ho he_crit hfh hkind.1
      rw [hkap_e] at hmem
      exact (hnot hmem).elim
  -- Linear interpolation along `sᵢ` between `o₁` (`θ = 0`) and `o₂` (`θ = 1`):
  let qθ : ℝ → E2 := fun θ => (1 - θ) • o₁.toE2 + θ • o₂.toE2
  have hqθ_open : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → qθ θ ∈ sᵢ.openSegmentSet := by
    intro θ h0 h1
    have h1' := ho₁.1; have h2' := ho₂.1
    rw [OctSegment.openSegmentSet_eq, openSegment_eq_image] at h1' h2' ⊢
    rcases h1' with ⟨a₁, ⟨ha10, ha11⟩, ha1_eq⟩
    rcases h2' with ⟨a₂, ⟨ha20, ha21⟩, ha2_eq⟩
    refine ⟨(1 - θ) * a₁ + θ * a₂, ⟨?_, ?_⟩, ?_⟩
    · rcases eq_or_lt_of_le h0 with rfl | h0'
      · linarith
      · nlinarith
    · rcases eq_or_lt_of_le h0 with rfl | h0'
      · linarith
      · nlinarith
    · dsimp only [qθ]
      rw [← ha1_eq, ← ha2_eq]
      apply e2_ext <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have ho₂_kap : kappaE2 v₀ g o₂.toE2 = (κ : ℝ) + 1 := by
    simpa [Int.cast_add, Int.cast_one] using ho₂.2.1
  -- Key linear-time function `tSeg s θ` for any segment `s` transverse to `v`
  have htSeg_exists : ∀ (j : Fin maze.segments.length),
      segKappaLo v₀ maze.segments[j] g ≤ κ → κ + 1 ≤ segKappaHi v₀ maze.segments[j] g →
      ∃ t₁ t₂ : ℝ,
        (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          qθ θ + ((1 - θ) * t₁ + θ * t₂) • toE2 v ∈ maze.segments[j].segmentSet ∧
          (0 < θ → θ < 1 →
            qθ θ + ((1 - θ) * t₁ + θ * t₂) • toE2 v ∈ maze.segments[j].openSegmentSet)) ∧
        (∀ t : ℝ, o₁.toE2 + t • toE2 v ∈ maze.segments[j].mirror.line ↔ t = t₁) ∧
        (∀ t : ℝ, o₂.toE2 + t • toE2 v ∈ maze.segments[j].mirror.line ↔ t = t₂) :=
    fun j hlo_j hhi_j =>
      linear_seg_hit_param v₀ g maze.segments[j] o₁.toE2 o₂.toE2 κ ho₁.2.1 ho₂_kap hlo_j hhi_j
  -- Fact 1: sign invariance of `t_j` on `[0, 1]` for any `j ≠ i` covering `[κ, κ + 1]`
  have hsign_inv : ∀ (j : Fin maze.segments.length), j ≠ i →
      segKappaLo v₀ maze.segments[j] g ≤ κ → κ + 1 ≤ segKappaHi v₀ maze.segments[j] g →
      ∀ {t₁ t₂ : ℝ},
        (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          qθ θ + ((1 - θ) * t₁ + θ * t₂) • toE2 v ∈ maze.segments[j].segmentSet) →
        (0 < t₁ ↔ 0 < t₂) := by
    intro j hji _ _ t₁ t₂ hmem
    have hno_zero : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (1 - θ) * t₁ + θ * t₂ ≠ 0 := by
      intro θ h0 h1 hz
      have hp : qθ θ ∈ maze.segments[j].segmentSet := by
        have := hmem θ h0 h1; rw [hz, zero_smul, add_zero] at this; exact this
      have hopen := hqθ_open θ h0 h1
      have hnc := maze.nonCrossing j i hji
      rw [OctSegment.segmentSet_eq_open_union_endpoints] at hp
      rcases hp with ho | hst | hen
      · exact Set.disjoint_left.mp hnc.1 ho hopen
      · exact hnc.2.1 (hst ▸ hopen)
      · exact hnc.2.2 (hen ▸ hopen)
    constructor
    · intro ht1
      by_contra hle2; push Not at hle2
      let θ₀ := t₁ / (t₁ - t₂)
      have hden : 0 < t₁ - t₂ := by linarith
      have h0 : 0 ≤ θ₀ := div_nonneg (le_of_lt ht1) (le_of_lt hden)
      have h1 : θ₀ ≤ 1 := (div_le_one hden).mpr (by linarith)
      apply hno_zero θ₀ h0 h1
      dsimp only [θ₀]; field_simp [ne_of_gt hden]; ring
    · intro ht2
      by_contra hle1; push Not at hle1
      let θ₀ := (-t₁) / (t₂ - t₁)
      have hden : 0 < t₂ - t₁ := by linarith
      have h0 : 0 ≤ θ₀ := div_nonneg (by linarith) (le_of_lt hden)
      have h1 : θ₀ ≤ 1 := (div_le_one hden).mpr (by linarith)
      apply hno_zero θ₀ h0 h1
      dsimp only [θ₀]; field_simp [ne_of_gt hden]; ring
  -- Fact 2: order invariance between two distinct segments `j ≠ k` covering `[κ, κ + 1]`
  have horder_inv : ∀ (j k : Fin maze.segments.length), j ≠ k →
      ∀ {t₁ t₂ u₁ u₂ : ℝ},
        (∀ θ : ℝ, 0 < θ → θ < 1 →
          qθ θ + ((1 - θ) * t₁ + θ * t₂) • toE2 v ∈ maze.segments[j].openSegmentSet ∧
          qθ θ + ((1 - θ) * u₁ + θ * u₂) • toE2 v ∈ maze.segments[k].openSegmentSet) →
        t₁ < u₁ → t₂ ≤ u₂ := by
    intro j k hjk t₁ t₂ u₁ u₂ hmem hlt1
    by_contra hgt2; push Not at hgt2
    let θ₀ := (u₁ - t₁) / ((u₁ - t₁) + (t₂ - u₂))
    have hden : 0 < (u₁ - t₁) + (t₂ - u₂) := by linarith
    have h0 : 0 < θ₀ := div_pos (by linarith) hden
    have h1 : θ₀ < 1 := (div_lt_one hden).mpr (by linarith)
    have heq : (1 - θ₀) * t₁ + θ₀ * t₂ = (1 - θ₀) * u₁ + θ₀ * u₂ := by
      dsimp only [θ₀]; field_simp [ne_of_gt hden]; ring
    have ⟨hj, hk⟩ := hmem θ₀ h0 h1
    rw [heq] at hj
    exact Set.disjoint_left.mp (maze.nonCrossing j k hjk).1 hj hk
  -- Helper: hitting `s_j.openSegmentSet` forces `segKappaLo s_j < kap(p) < segKappaHi s_j`.
  have hopen_kap : ∀ (j : Fin maze.segments.length) {p : E2},
      p ∈ maze.segments[j].openSegmentSet →
      segStep v₀ maze.segments[j] g > 0 →
      (segKappaLo v₀ maze.segments[j] g : ℝ) < kappaE2 v₀ g p ∧
      kappaE2 v₀ g p < (segKappaHi v₀ maze.segments[j] g : ℝ) := by
    intro j p hp hst
    set sⱼ := maze.segments[j]
    rw [OctSegment.openSegmentSet_eq, openSegment_eq_image] at hp
    rcases hp with ⟨θ, ⟨h0, h1⟩, rfl⟩
    have hlin : kappaE2 v₀ g ((1 - θ) • toE2 sⱼ.startPt + θ • toE2 sⱼ.endPt) =
        (1 - θ) * (kappaInt v₀ g sⱼ.startPt : ℝ) + θ * (kappaInt v₀ g sⱼ.endPt : ℝ) := by
      simp only [kappaE2_eq, kappaInt_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        toE2_zero, toE2_one, Int.cast_mul, Int.cast_sub]; ring
    rw [hlin]
    have hne : kappaInt v₀ g sⱼ.startPt ≠ kappaInt v₀ g sⱼ.endPt := by
      have hd := segKappa_diff v₀ sⱼ g
      have hpos : 0 < sⱼ.gridLen * segStep v₀ sⱼ g := Nat.mul_pos sⱼ.gridLen_pos hst
      simp only [segKappaHi_eq, segKappaLo_eq] at hd; omega
    simp only [segKappaLo_eq, segKappaHi_eq, Int.cast_min, Int.cast_max]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hltR : (kappaInt v₀ g sⱼ.startPt : ℝ) < (kappaInt v₀ g sⱼ.endPt : ℝ) := by
        exact_mod_cast hlt
      rw [min_eq_left (le_of_lt hltR), max_eq_right (le_of_lt hltR)]
      exact ⟨by nlinarith, by nlinarith⟩
    · have hgtR : (kappaInt v₀ g sⱼ.endPt : ℝ) < (kappaInt v₀ g sⱼ.startPt : ℝ) := by
        exact_mod_cast hgt
      rw [min_eq_right (le_of_lt hgtR), max_eq_left (le_of_lt hgtR)]
      exact ⟨by nlinarith, by nlinarith⟩
  -- Helper: any `j` hit in `openSegmentSet` from `o ∈ sᵢ.openSegmentSet` has `j ≠ i`, `step > 0`.
  have hhit_info : ∀ (k : ℤ) (o : RatPt) (ho : o.toE2 ∈ sᵢ.openSegmentSet)
      (hkap : kappaE2 v₀ g o.toE2 = (k : ℝ))
      (hc : HitCandidate) (j : Fin maze.segments.length),
      shootRayExact maze.segments maze.startPt cs o v = some hc →
      hc.kind = .segInterior j.1 →
      j ≠ i ∧ segKappaLo v₀ maze.segments[j] g < k ∧ k < segKappaHi v₀ maze.segments[j] g := by
    intro k o ho hkap hc j hhc hkj
    have hsp := (shootRayExact_spec maze o hcop (hvalid o ho)).2 hc hhc
    obtain ⟨hpos, hden, hfh, hkind⟩ := hsp
    rw [hkj] at hkind
    rcases hkind with ⟨_, hq_open⟩
    have ht_pos : (0 : ℝ) < (hc.tNum : ℝ) / (hc.tDen : ℝ) :=
      div_pos (Int.cast_pos.mpr hpos) (Nat.cast_pos.mpr hden)
    have hji : j ≠ i := by
      intro hEq; subst hEq
      have h1 := sᵢ.dot_normal_eq_offset_of_mem_line
        (sᵢ.segmentSet_subset_mirror_line (openSegmentSet_subset_segmentSet _ ho))
      have h2 := sᵢ.dot_normal_eq_offset_of_mem_line
        (sᵢ.segmentSet_subset_mirror_line (openSegmentSet_subset_segmentSet _ hq_open))
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE2_zero, toE2_one] at h2
      have hvnR : (v.1 : ℝ) * (sᵢ.kind.normalVec.1 : ℝ) +
          (v.2 : ℝ) * (sᵢ.kind.normalVec.2 : ℝ) ≠ 0 := by exact_mod_cast htrans_i
      have : ((hc.tNum : ℝ) / (hc.tDen : ℝ)) *
          ((v.1 : ℝ) * (sᵢ.kind.normalVec.1 : ℝ) + (v.2 : ℝ) * (sᵢ.kind.normalVec.2 : ℝ)) = 0 := by
        linarith
      exact absurd ((mul_eq_zero.mp this).resolve_right hvnR) (ne_of_gt ht_pos)
    have hst_pos : 0 < segStep v₀ maze.segments[j] g := by
      by_contra h0; push Not at h0
      have hz : segStep v₀ maze.segments[j] g = 0 := by omega
      have hvn0 := (segStep_eq_zero_iff_dot_normal v₀ maze.segments[j] g).mp hz
      have hvnR : (v.1 : ℝ) * (maze.segments[j].kind.normalVec.1 : ℝ) +
          (v.2 : ℝ) * (maze.segments[j].kind.normalVec.2 : ℝ) = 0 := by exact_mod_cast hvn0
      -- If `v` is parallel to `s_j`, then `o` is also on `s_j.mirror.line`, so `rayHitSegment`
      -- can only return an endpoint, contradicting `hc.kind = .segInterior j`!
      have hvalid_j : o.toE2 ∉ maze.segments[j].segmentSet :=
        (hvalid o ho _ (List.getElem_mem j.2)).resolve_right (fun h => h hvn0)
      have hray := rayHitSegment_spec o hv_ne j.1 maze.segments[j] (Or.inl hvalid_j)
      -- Parallel ray hitting `s_j.openSegmentSet` at `tStar` hits an endpoint at or before `tStar`.
      obtain ⟨hc', hhc', hle'⟩ := hray.2 _ ht_pos (openSegmentSet_subset_segmentSet _ hq_open)
      obtain ⟨hp', hd', hm', _, hk'⟩ := hray.1 hc' hhc'
      have hge' : (hc.tNum : ℝ) / (hc.tDen : ℝ) ≤ (hc'.tNum : ℝ) / (hc'.tDen : ℝ) :=
        ((isFirstHit_iff _ _ _ _).mp hfh).2 _ ((mem_hitTimes_iff _ _ _ _).mpr
          ⟨div_pos (Int.cast_pos.mpr hp') (Nat.cast_pos.mpr hd'),
            Or.inl ⟨maze.segments[j], List.getElem_mem j.2, hm'⟩⟩)
      have heq_t : (hc'.tNum : ℝ) / (hc'.tDen : ℝ) = (hc.tNum : ℝ) / (hc.tDen : ℝ) :=
        le_antisymm hle' hge'
      -- On parallel `s_j`, `rayHitSegment` only ever emits `.endpoint`!
      have hpar_ep : ∃ e, hc'.kind = .endpoint e := by
        have hvn0' : v.1 * maze.segments[j].kind.normalVec.1 +
            v.2 * maze.segments[j].kind.normalVec.2 = 0 := hvn0
        simp only [rayHitSegment_eq, hvn0', ↓reduceIte] at hhc'
        have ha := rayHitGridPt_spec o hv_ne maze.segments[j].startPt
          (.endpoint maze.segments[j].startPt)
        have hb := rayHitGridPt_spec o hv_ne maze.segments[j].endPt
          (.endpoint maze.segments[j].endPt)
        rcases (pickCloserHit_spec _ _ (fun h hh => (ha.1 h hh).2.1)
          (fun h hh => (hb.1 h hh).2.1)).1 hc' hhc' with ⟨hh | hh, _, _⟩
        · exact ⟨maze.segments[j].startPt, (ha.1 hc' hh).2.2.1⟩
        · exact ⟨maze.segments[j].endPt, (hb.1 hc' hh).2.2.1⟩
      obtain ⟨e, hek⟩ := hpar_ep
      rw [hek] at hk'
      rw [heq_t] at hk'
      rcases hk'.2 with rfl | rfl
      · exact absurd (hk'.1 ▸ hq_open) (startPt_notMem_openSegmentSet _)
      · exact absurd (hk'.1 ▸ hq_open) (endPt_notMem_openSegmentSet _)
    have hkp := hopen_kap j hq_open hst_pos
    rw [kappaE2_ray_const, hkap] at hkp
    exact ⟨hji, by exact_mod_cast hkp.1, by exact_mod_cast hkp.2⟩
  -- Now compare `r₁` and `r₂`!
  cases hr₁ : r₁ with
  | none =>
    cases hr₂ : r₂ with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some h₂ =>
      obtain ⟨j, hj2⟩ := hno_crit (κ + 1) o₂ ho₂.1 ho₂.2.1 hnot2 h₂ hr₂
      obtain ⟨hji, hlo_j, hhi_j⟩ := hhit_info (κ + 1) o₂ ho₂.1 ho₂.2.1 h₂ j hr₂ hj2
      obtain ⟨t₁, t₂, hmem, ht1_iff, ht2_iff⟩ := htSeg_exists j (by omega) (by omega)
      have hsp₂' := hsp₂.2 h₂ hr₂
      rw [hj2] at hsp₂'
      have ht2_eq : (h₂.tNum : ℝ) / (h₂.tDen : ℝ) = t₂ :=
        (ht2_iff _).mp (maze.segments[j].segmentSet_subset_mirror_line
          (openSegmentSet_subset_segmentSet _ hsp₂'.2.2.2.2))
      have ht2_pos : 0 < t₂ := by
        rw [← ht2_eq]; exact div_pos (Int.cast_pos.mpr hsp₂'.1) (Nat.cast_pos.mpr hsp₂'.2.1)
      have ht1_pos : 0 < t₁ :=
        (hsign_inv j hji (by omega) (by omega) (fun θ h0 h1 => (hmem θ h0 h1).1)).mpr ht2_pos
      have hhit1 : t₁ ∈ hitTimes maze o₁.toE2 (toE2 v) := by
        have hm0 := (hmem 0 (le_refl _) zero_le_one).1
        simp only [qθ, sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul] at hm0
        exact (mem_hitTimes_iff _ _ _ _).mpr
          ⟨ht1_pos, Or.inl ⟨maze.segments[j], List.getElem_mem j.2, hm0⟩⟩
      rw [hsp₁.1.mp hr₁] at hhit1; exact hhit1.elim
  | some h₁ =>
    obtain ⟨j, hj1⟩ := hno_crit κ o₁ ho₁.1 ho₁.2.1 hnot1 h₁ hr₁
    obtain ⟨hji, hlo_j, hhi_j⟩ := hhit_info κ o₁ ho₁.1 ho₁.2.1 h₁ j hr₁ hj1
    obtain ⟨t₁, t₂, hmem_j, ht1_iff, ht2_iff⟩ := htSeg_exists j (by omega) (by omega)
    have hsp₁' := hsp₁.2 h₁ hr₁
    rw [hj1] at hsp₁'
    have ht1_eq : (h₁.tNum : ℝ) / (h₁.tDen : ℝ) = t₁ :=
      (ht1_iff _).mp (maze.segments[j].segmentSet_subset_mirror_line
        (openSegmentSet_subset_segmentSet _ hsp₁'.2.2.2.2))
    have ht1_pos : 0 < t₁ := by
      rw [← ht1_eq]; exact div_pos (Int.cast_pos.mpr hsp₁'.1) (Nat.cast_pos.mpr hsp₁'.2.1)
    have ht2_pos : 0 < t₂ :=
      (hsign_inv j hji (by omega) (by omega) (fun θ h0 h1 => (hmem_j θ h0 h1).1)).mp ht1_pos
    have hhit2 : t₂ ∈ hitTimes maze o₂.toE2 (toE2 v) := by
      have hm1 := (hmem_j 1 zero_le_one (le_refl _)).1
      simp only [qθ, sub_self, zero_smul, one_smul, zero_add, zero_mul, one_mul] at hm1
      exact (mem_hitTimes_iff _ _ _ _).mpr
        ⟨ht2_pos, Or.inl ⟨maze.segments[j], List.getElem_mem j.2, hm1⟩⟩
    cases hr₂ : r₂ with
    | none =>
      rw [hsp₂.1.mp hr₂] at hhit2; exact hhit2.elim
    | some h₂ =>
      obtain ⟨k, hk2⟩ := hno_crit (κ + 1) o₂ ho₂.1 ho₂.2.1 hnot2 h₂ hr₂
      obtain ⟨hki, hlo_k, hhi_k⟩ := hhit_info (κ + 1) o₂ ho₂.1 ho₂.2.1 h₂ k hr₂ hk2
      by_cases hjk : j = k
      · subst hjk
        exact Or.inr ⟨j, ⟨h₁, rfl, hj1⟩, ⟨h₂, rfl, hk2⟩⟩
      · obtain ⟨u₁, u₂, hmem_k, hu1_iff, hu2_iff⟩ := htSeg_exists k (by omega) (by omega)
        have hsp₂' := hsp₂.2 h₂ hr₂
        rw [hk2] at hsp₂'
        have hu2_eq : (h₂.tNum : ℝ) / (h₂.tDen : ℝ) = u₂ :=
          (hu2_iff _).mp (maze.segments[k].segmentSet_subset_mirror_line
            (openSegmentSet_subset_segmentSet _ hsp₂'.2.2.2.2))
        have hu2_pos : 0 < u₂ := by
          rw [← hu2_eq]; exact div_pos (Int.cast_pos.mpr hsp₂'.1) (Nat.cast_pos.mpr hsp₂'.2.1)
        have hu1_pos : 0 < u₁ :=
          (hsign_inv k hki (by omega) (by omega) (fun θ h0 h1 => (hmem_k θ h0 h1).1)).mpr hu2_pos
        have hhit1_k : u₁ ∈ hitTimes maze o₁.toE2 (toE2 v) := by
          have hm0 := (hmem_k 0 (le_refl _) zero_le_one).1
          simp only [qθ, sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul] at hm0
          exact (mem_hitTimes_iff _ _ _ _).mpr
            ⟨hu1_pos, Or.inl ⟨maze.segments[k], List.getElem_mem k.2, hm0⟩⟩
        have ht1_le_u1 : t₁ ≤ u₁ := by
          rw [← ht1_eq]; exact ((isFirstHit_iff _ _ _ _).mp hsp₁'.2.2.1).2 u₁ hhit1_k
        have ht1_lt_u1 : t₁ < u₁ := lt_of_le_of_ne ht1_le_u1 fun heqt => by
          have hm_j : o₁.toE2 + t₁ • toE2 v ∈ maze.segments[j].openSegmentSet := by
            rw [← ht1_eq]; exact hsp₁'.2.2.2.2
          have hm_k : o₁.toE2 + t₁ • toE2 v ∈ maze.segments[k].segmentSet := by
            rw [heqt]
            have hm0 := (hmem_k 0 (le_refl _) zero_le_one).1
            simp only [qθ, sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul] at hm0
            exact hm0
          have hnc := maze.nonCrossing k j (Ne.symm hjk)
          rw [OctSegment.segmentSet_eq_open_union_endpoints] at hm_k
          rcases hm_k with ho | hst | hen
          · exact Set.disjoint_left.mp hnc.1 ho hm_j
          · exact hnc.2.1 (hst ▸ hm_j)
          · exact hnc.2.2 (hen ▸ hm_j)
        have ht2_le_u2 : t₂ ≤ u₂ :=
          horder_inv j k hjk (fun θ h0 h1 => ⟨(hmem_j θ (le_of_lt h0) (le_of_lt h1)).2 h0 h1,
            (hmem_k θ (le_of_lt h0) (le_of_lt h1)).2 h0 h1⟩) ht1_lt_u1
        have hu2_le_t2 : u₂ ≤ t₂ := by
          rw [← hu2_eq]; exact ((isFirstHit_iff _ _ _ _).mp hsp₂'.2.2.1).2 t₂ hhit2
        have ht2_eq_u2 : t₂ = u₂ := le_antisymm ht2_le_u2 hu2_le_t2
        -- At `θ = 1`, `o₂ + u₂ v` lies in both `s_k.openSegmentSet` and `s_j.segmentSet`.
        have hm_k2 : o₂.toE2 + u₂ • toE2 v ∈ maze.segments[k].openSegmentSet := by
          rw [← hu2_eq]; exact hsp₂'.2.2.2.2
        have hm_j2 : o₂.toE2 + u₂ • toE2 v ∈ maze.segments[j].segmentSet := by
          rw [← ht2_eq_u2]
          have hm1 := (hmem_j 1 zero_le_one (le_refl _)).1
          simp only [qθ, sub_self, zero_smul, one_smul, zero_add, zero_mul, one_mul] at hm1
          exact hm1
        have hnc := maze.nonCrossing j k hjk
        rw [OctSegment.segmentSet_eq_open_union_endpoints] at hm_j2
        rcases hm_j2 with ho | hst | hen
        · exact (Set.disjoint_left.mp hnc.1 ho hm_k2).elim
        · exact (hnc.2.1 (hst ▸ hm_k2)).elim
        · exact (hnc.2.2 (hen ▸ hm_k2)).elim

/-- Induction of `firstHit_const_succ` across an entire open split-free gap `(a, b)`:
every integer `κ ∈ [a + 1, b - 1]` has the exact same first-hit outcome as `a + 1`. -/
theorem firstHit_const_on_gap (maze : MirrorMaze) (g : D4) {i : Fin maze.segments.length}
    {a b κ : ℤ}
    (hlo : segKappaLo (primitiveDir maze.startDir) maze.segments[i] g ≤ a)
    (hhi : b ≤ segKappaHi (primitiveDir maze.startDir) maze.segments[i] g)
    (hno : ∀ s : ℤ, (i.1, s) ∈ dirSplitPairs (primitiveDir maze.startDir) maze.segments
      maze.startPt g → ¬ (a < s ∧ s < b))
    (hκ1 : a < κ) (hκ2 : κ < b) :
    let v₀ := primitiveDir maze.startDir
    let v := g.act v₀
    let cs := decide (v = v₀)
    let r₀ := shootRayExact maze.segments maze.startPt cs
      (segPtOfKappa v₀ maze.segments[i] g (a + 1)) v
    let rκ := shootRayExact maze.segments maze.startPt cs
      (segPtOfKappa v₀ maze.segments[i] g κ) v
    (r₀ = none ∧ rκ = none) ∨
      ∃ j : Fin maze.segments.length,
        (∃ h₁, r₀ = some h₁ ∧ h₁.kind = .segInterior j.1) ∧
        (∃ h₂, rκ = some h₂ ∧ h₂.kind = .segInterior j.1) := by
  intro v₀ v cs
  generalize hd : (κ - (a + 1)).toNat = d
  have hκ_eq : κ = a + 1 + (d : ℤ) := by omega
  rw [hκ_eq]
  have hd_lt : a + 1 + (d : ℤ) < b := by omega
  clear hd hκ_eq hκ1 hκ2 κ
  induction d with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    -- At `a + 1`, either it escapes or hits some interior segment (cannot hit a critical point!)
    have hnot1 : (i.1, a + 1) ∉ dirSplitPairs v₀ maze.segments maze.startPt g :=
      fun h => hno (a + 1) h ⟨by omega, by omega⟩
    have hcop0 := primitiveDir_coprime maze.startDir_ne_zero
    have hcop := g.coprime_act hcop0
    set o := segPtOfKappa v₀ maze.segments[i] g (a + 1)
    have hlo' : segKappaLo v₀ maze.segments[i] g ≤ a := hlo
    have hhi' : b ≤ segKappaHi v₀ maze.segments[i] g := hhi
    have ho := segPtOfKappa_spec hcop0 maze.segments[i] g (κ := a + 1) (by omega) (by omega)
    have hstep_i : 0 < segStep v₀ maze.segments[i] g := by
      have hd := segKappa_diff v₀ maze.segments[i] g
      have hgt : (0 : ℤ) <
          (maze.segments[i].gridLen : ℤ) * (segStep v₀ maze.segments[i] g : ℤ) := by
        omega
      exact Nat.pos_of_mul_pos_left (by exact_mod_cast hgt)
    have htrans_i : v.1 * maze.segments[i].kind.normalVec.1 +
        v.2 * maze.segments[i].kind.normalVec.2 ≠ 0 := by
      intro h0; exact Nat.ne_of_gt hstep_i ((segStep_eq_zero_iff_dot_normal v₀ _ g).mpr h0)
    have hval : ∀ s ∈ maze.segments, o.toE2 ∉ s.segmentSet ∨
        v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 ≠ 0 := by
      intro s hs
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
      by_cases heq : (⟨idx, hidx⟩ : Fin maze.segments.length) = i
      · subst heq; exact Or.inr htrans_i
      · left
        have hnc := maze.nonCrossing ⟨idx, hidx⟩ i heq
        rw [OctSegment.segmentSet_eq_open_union_endpoints]
        rintro (hopen | hst | hen)
        · exact Set.disjoint_left.mp hnc.1 hopen ho.1
        · exact hnc.2.1 (hst ▸ ho.1)
        · exact hnc.2.2 (hen ▸ ho.1)
    cases hr : shootRayExact maze.segments maze.startPt cs o v with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some hc =>
      have hsp := (shootRayExact_spec maze o hcop hval).2 hc hr
      obtain ⟨_, _, hfh, hkind⟩ := hsp
      cases hk : hc.kind with
      | segInterior j =>
        rw [hk] at hkind
        exact Or.inr ⟨⟨j, hkind.1⟩, ⟨hc, rfl, hk⟩, ⟨hc, rfl, hk⟩⟩
      | endpoint e =>
        rw [hk] at hkind
        rcases hkind with ⟨s, hs, hpt, hep⟩
        have he_crit : e ∈ critPoints maze.segments maze.startPt cs := by
          simp only [critPoints_eq, List.mem_append, List.mem_flatMap]
          left; exact ⟨s, hs, by rcases hep with rfl | rfl <;> simp⟩
        have hkap_e : kappaInt v₀ g e = a + 1 := by
          have h1 : (kappaInt v₀ g e : ℝ) = ((a + 1 : ℤ) : ℝ) := by
            rw [← kappaE2_toE2, ← hpt, kappaE2_ray_const, ho.2.1]
          exact Int.cast_injective h1
        have hmem := mem_dirSplitPairs_of_forward_hit_crit maze g ho.1 he_crit hfh hpt
        rw [hkap_e] at hmem; exact (hnot1 hmem).elim
      | startPt =>
        rw [hk] at hkind
        have hcs : cs = true := by
          have hprim := sameRayDir_primitiveDir maze.startDir_ne_zero
          have hv_eq := (sameRayDir_toE2_iff_eq hcop hcop0).mp
            (sameRayDir_trans hkind.2 (sameRayDir_symm hprim))
          exact decide_eq_true hv_eq
        have he_crit : maze.startPt ∈ critPoints maze.segments maze.startPt cs := by
          simp [critPoints_eq, hcs]
        have hkap_e : kappaInt v₀ g maze.startPt = a + 1 := by
          have h1 : (kappaInt v₀ g maze.startPt : ℝ) = ((a + 1 : ℤ) : ℝ) := by
            rw [← kappaE2_toE2, ← hkind.1, kappaE2_ray_const, ho.2.1]
          exact Int.cast_injective h1
        have hmem := mem_dirSplitPairs_of_forward_hit_crit maze g ho.1 he_crit hfh hkind.1
        rw [hkap_e] at hmem; exact (hnot1 hmem).elim
  | succ m ih =>
    have hprev := ih (by omega)
    have hstep := firstHit_const_succ maze g (i := i) (κ := a + 1 + (m : ℤ))
      (by omega) (by omega)
      (fun h => hno _ h ⟨by omega, by omega⟩)
      (fun h => hno _ h ⟨by omega, by omega⟩)
    have hcast : a + 1 + ((m + 1 : ℕ) : ℤ) = a + 1 + (m : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    rcases hprev with ⟨h0, hm⟩ | ⟨j, h0, hm⟩
    · rcases hstep with ⟨_, hs⟩ | ⟨j', ⟨h1, hh1, _⟩, _⟩
      · exact Or.inl ⟨h0, hs⟩
      · rw [hm] at hh1; cases hh1
    · rcases hstep with ⟨hm0, _⟩ | ⟨j', ⟨h1, hh1, hk1⟩, h2⟩
      · rcases hm with ⟨h', hh', _⟩; rw [hm0] at hh'; cases hh'
      · rcases hm with ⟨h', hh', hk'⟩
        rw [hh'] at hh1; cases hh1
        rw [hk'] at hk1
        have hj_eq : j = j' := Fin.ext (HitKind.segInterior.inj hk1)
        subst hj_eq
        exact Or.inr ⟨j, h0, h2⟩

end

end Papers.arxiv_2206_11413
