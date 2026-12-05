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

public import Papers.arxiv_2206_11413.MirrorMazeLemma6
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Equivalence to Partial IET (Lemma 6) and Main Mirror Maze Algorithm (Theorem 7)

This module completes the formalization of Section 4 (Lemma 6, `lem:equiv-partial`) and Section 5
(Theorem 7, Main Result) of David Eppstein's *Reflections in an octagonal mirror maze*
(`arXiv:2206.11413`):

* Proves exact 1-to-1 correspondence between `mazeToPartialIET maze` transitions and genuine
  Euclidean `RayStep` transitions on `E2 := EuclideanSpace ℝ (Fin 2)` (**Lemma 6**).
* Constructs `solveMirrorMaze (maze : MirrorMaze) : RayFate` and proves exact correctness
  `HasEventualFate maze (solveMirrorMaze maze)` (**Theorem 7**).
* Proves the combinatorial bound `maze.segments.length ≤ (2 N + 1)⁴` for non-crossing integer
  segments in `[-N, N]²`, yielding the exact `O(n² log N + log² N)` `TimeM` upper bound of
  **Theorem 7**.

## Main definitions

* `Papers.arxiv_2206_11413.decodeMazeExit`, `solveMirrorMaze`: the polynomial-time ray-tracing
  algorithm of Theorem 7.
* `Papers.arxiv_2206_11413.solveMirrorMazeTimeM`: `TimeM ℕ`-instrumented solver.

## Main results

* `Papers.arxiv_2206_11413.mazeToPartialIET_eval_iff`: **Lemma 6** (`lem:equiv-partial`).
* `Papers.arxiv_2206_11413.solveMirrorMaze_correct`: **Theorem 7** exact correctness.
* `Papers.arxiv_2206_11413.solveMirrorMazeTimeM_time_le`: **Theorem 7** `O(n² log N + log² N)`
  time bound.
-/

namespace Papers.arxiv_2206_11413

public section

open Cslib.Algorithms.Lean

/-- Helper: if `(i, κ) ∈ dirSplitPairs`, then shooting forward from `(i, g, κ)` hits a critical
point (an endpoint or `startPt`) first, so it CANNOT hit any segment interior first. -/
private theorem not_interior_of_mem_dirSplitPairs (maze : MirrorMaze) (g : D4)
    {i : Fin maze.segments.length} {κ : ℤ}
    (hlo : segKappaLo (primitiveDir maze.startDir) maze.segments[i] g < κ)
    (hhi : κ < segKappaHi (primitiveDir maze.startDir) maze.segments[i] g)
    (hmem : (i.1, κ) ∈ dirSplitPairs (primitiveDir maze.startDir) maze.segments maze.startPt g) :
    let v₀ := primitiveDir maze.startDir
    let v := g.act v₀
    let cs := decide (v = v₀)
    ∀ hc, shootRayExact maze.segments maze.startPt cs
      (segPtOfKappa v₀ maze.segments[i] g κ) v = some hc →
      ∀ j, hc.kind ≠ .segInterior j := by
  intro v₀ v cs hc hsh j hkj
  have hcop0 := primitiveDir_coprime maze.startDir_ne_zero
  have hcop : v.1.natAbs.Coprime v.2.natAbs := g.coprime_act hcop0
  have hv_ne : v ≠ (0, 0) := by intro h0; rw [h0] at hcop; simp at hcop
  set nv : ℤ × ℤ := (-v.1, -v.2)
  have hnv_ne : nv ≠ (0, 0) := by
    intro h0; apply hv_ne
    have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    exact Prod.ext (by dsimp [nv] at h1; omega) (by dsimp [nv] at h2; omega)
  have hto_nv : toE2 nv = -toE2 v := by apply e2_ext <;> simp [nv]
  -- Extract the critical point `e` whose backward ray hit `sᵢ` in its open interior
  simp only [dirSplitPairs_eq, List.mem_filterMap] at hmem
  rcases hmem with ⟨e, he_crit, he_res⟩
  change (match shootRayExact maze.segments maze.startPt cs (RatPt.ofInt e) nv with
    | some hc => match hc.kind with
      | .segInterior i' => some (i', kappaInt v₀ g e)
      | _ => none
    | none => none) = some (i.1, κ) at he_res
  cases hbh : shootRayExact maze.segments maze.startPt cs (RatPt.ofInt e) nv with
  | none => rw [hbh] at he_res; simp at he_res
  | some bhc =>
    rw [hbh] at he_res; dsimp only at he_res
    cases hbk : bhc.kind with
    | segInterior i' =>
      rw [hbk] at he_res
      simp only [Option.some.injEq, Prod.mk.injEq] at he_res
      rcases he_res with ⟨hi'_eq, hkap_e⟩
      subst hi'_eq
      -- Since `shootRayExact` from `e` along `nv` returned `.segInterior i`, it came from
      -- `shootRaySegs` and specifically from `rayHitSegment (RatPt.ofInt e) nv i sᵢ`!
      have hst_i : 0 < segStep v₀ maze.segments[i] g := by
        have hd := segKappa_diff v₀ maze.segments[i] g
        change segKappaLo v₀ maze.segments[i] g < κ at hlo
        change κ < segKappaHi v₀ maze.segments[i] g at hhi
        have hgt : (0 : ℤ) < (maze.segments[i].gridLen * segStep v₀ maze.segments[i] g : ℕ) := by
          omega
        exact Nat.pos_of_mul_pos_left (by exact_mod_cast hgt)
      have htrans_i : v.1 * maze.segments[i].kind.normalVec.1 +
          v.2 * maze.segments[i].kind.normalVec.2 ≠ 0 := by
        intro h0; exact Nat.ne_of_gt hst_i ((segStep_eq_zero_iff_dot_normal v₀ _ g).mpr h0)
      have htrans_nv_i : nv.1 * maze.segments[i].kind.normalVec.1 +
          nv.2 * maze.segments[i].kind.normalVec.2 ≠ 0 := by
        have hneg : nv.1 * maze.segments[i].kind.normalVec.1 +
            nv.2 * maze.segments[i].kind.normalVec.2 =
            -(v.1 * maze.segments[i].kind.normalVec.1 +
              v.2 * maze.segments[i].kind.normalVec.2) := by dsimp [nv]; ring
        omega
      -- Deduce the hit point `q_b = toE2 e + t_b • nv` lies in `sᵢ.openSegmentSet` and has `kappaE2
      -- = κ`!
      have hray_i := rayHitSegment_spec (RatPt.ofInt e) hnv_ne i.1 maze.segments[i]
        (Or.inr htrans_nv_i)
      -- Wait: `bhc` came from `shootRayExact`, whose `.segInterior i` can ONLY come from
      -- `rayHitSegment` on `i`!
      have hbh_from_i : rayHitSegment (RatPt.ofInt e) nv i.1 maze.segments[i] = some bhc := by
        -- Extract from `shootRayExact` → `shootRaySegs` → unique segment index `i`
        have hbh_segs : shootRaySegs (RatPt.ofInt e) nv 0 maze.segments = some bhc := by
          simp only [shootRayExact_eq] at hbh
          by_cases hcs : cs = true
          · simp only [hcs, ↓reduceIte] at hbh
            cases h1 : rayHitGridPt (RatPt.ofInt e) nv maze.startPt .startPt with
            | none => rw [h1] at hbh; simpa [pickCloserHit_none_left] using hbh
            | some hs =>
              rw [h1] at hbh
              have hk_hs := (rayHitGridPt_spec (RatPt.ofInt e) hnv_ne maze.startPt .startPt).1 hs h1
              cases h2 : shootRaySegs (RatPt.ofInt e) nv 0 maze.segments with
              | none =>
                rw [h2] at hbh; simp only [pickCloserHit_none_right] at hbh; cases hbh
                rw [hk_hs.2.2.1] at hbk; cases hbk
              | some hsg =>
                rw [h2] at hbh
                simp only [pickCloserHit_some] at hbh
                split_ifs at hbh
                · cases hbh; rw [hk_hs.2.2.1] at hbk; cases hbk
                · cases hbh; rfl
                · rw [hk_hs.2.2.1] at hbh; cases hbh; rw [hk_hs.2.2.1] at hbk; cases hbk
          · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hbh; exact hbh
        have hfind_seg : ∀ (base : ℕ) (l : List OctSegment) (hc' : HitCandidate),
            shootRaySegs (RatPt.ofInt e) nv base l = some hc' →
            hc'.kind = .segInterior i.1 →
            base ≤ i.1 ∧ ∃ (hlt : i.1 - base < l.length),
              rayHitSegment (RatPt.ofInt e) nv i.1 l[i.1 - base] = some hc' := by
          intro base l
          induction l generalizing base with
          | nil => intro _ h; simp [shootRaySegs_nil] at h
          | cons s rest ih =>
            intro hc' hEq hkind
            simp only [shootRaySegs_cons] at hEq
            have hmem_pick : rayHitSegment (RatPt.ofInt e) nv base s = some hc' ∨
                shootRaySegs (RatPt.ofInt e) nv (base + 1) rest = some hc' := by
              cases ha : rayHitSegment (RatPt.ofInt e) nv base s with
              | none => rw [ha] at hEq; right; simpa [pickCloserHit_none_left] using hEq
              | some h1 =>
                cases hb : shootRaySegs (RatPt.ofInt e) nv (base + 1) rest with
                | none => rw [ha, hb] at hEq; left; simpa [pickCloserHit_none_right] using hEq
                | some h2 =>
                  rw [ha, hb] at hEq; simp only [pickCloserHit_some] at hEq
                  split_ifs at hEq
                  · cases hEq; exact Or.inl rfl
                  · cases hEq; exact Or.inr rfl
                  · cases hk1 : h1.kind <;> rw [hk1] at hEq <;> cases hEq
                    · exact Or.inr rfl
                    · exact Or.inl rfl
                    · exact Or.inl rfl
            rcases hmem_pick with h1 | h2
            · -- Check `rayHitSegment` at `base` only returns `.segInterior base`!
              have hbi : base = i.1 := by
                rw [rayHitSegment_eq] at h1
                dsimp only at h1
                split_ifs at h1
                · -- parallel case only returns `.endpoint`!
                  exfalso
                  have hpa :=
                    rayHitGridPt_spec (RatPt.ofInt e) hnv_ne s.startPt (.endpoint s.startPt)
                  have hpb :=
                    rayHitGridPt_spec (RatPt.ofInt e) hnv_ne s.endPt (.endpoint s.endPt)
                  rcases (pickCloserHit_spec _ _ (fun h hh => (hpa.1 h hh).2.1)
                    (fun h hh => (hpb.1 h hh).2.1)).1 hc' h1 with ⟨hh | hh, _, _⟩
                  · rw [(hpa.1 hc' hh).2.2.1] at hkind; cases hkind
                  · rw [(hpb.1 hc' hh).2.2.1] at hkind; cases hkind
                all_goals (cases h1; dsimp only at hkind; cases hkind)
                all_goals rfl
              refine ⟨by omega, by simp [hbi], ?_⟩
              simpa [hbi] using h1
            · obtain ⟨hge, hlt, hres⟩ := ih (base + 1) hc' h2 hkind
              have hsub : i.1 - base = (i.1 - (base + 1)) + 1 := by omega
              refine ⟨by omega, by simp; omega, ?_⟩
              simpa [hsub] using hres
        obtain ⟨_, _, hres⟩ := hfind_seg 0 maze.segments bhc hbh_segs hbk
        simpa using hres
      obtain ⟨hb_pos, hb_den, _, _, hb_kind⟩ := hray_i.1 bhc hbh_from_i
      rw [hbk] at hb_kind
      set tb : ℝ := (bhc.tNum : ℝ) / (bhc.tDen : ℝ)
      have htb_pos : 0 < tb := div_pos (Int.cast_pos.mpr hb_pos) (Nat.cast_pos.mpr hb_den)
      set qb : E2 := (RatPt.ofInt e).toE2 + tb • toE2 nv
      have hqb_open : qb ∈ maze.segments[i].openSegmentSet := hb_kind.2
      have hqb_kap : kappaE2 v₀ g qb = (κ : ℝ) := by
        have hqb_eq : qb = toE2 e + (-tb) • toE2 v := by
          dsimp only [qb]; rw [ratPt_toE2_ofInt, hto_nv, smul_neg, neg_smul]
        rw [hqb_eq, kappaE2_ray_const, kappaE2_toE2, hkap_e]
      set qf := (segPtOfKappa v₀ maze.segments[i] g κ).toE2
      have hqf_sp := segPtOfKappa_spec hcop0 maze.segments[i] g hlo hhi
      have hqb_eq_qf : qb = qf :=
        segPtOfKappa_unique v₀ maze.segments[i] g (openSegmentSet_subset_segmentSet _ hqb_open)
          (openSegmentSet_subset_segmentSet _ hqf_sp.1) hst_i (by rw [hqb_kap, hqf_sp.2.1])
      -- Forward ray from `qf` hits `toE2 e` at time `tb > 0`!
      have hfwd_hit : qf + tb • toE2 v = toE2 e := by
        rw [← hqb_eq_qf]; dsimp only [qb]; rw [ratPt_toE2_ofInt, hto_nv, smul_neg,
          neg_add_cancel_right]
      -- And `tb ∈ hitTimes maze qf (toE2 v)` because `e ∈ critPoints`!
      have htb_hit : tb ∈ hitTimes maze qf (toE2 v) := by
        rw [mem_hitTimes_iff]
        refine ⟨htb_pos, ?_⟩
        change e ∈ critPoints maze.segments maze.startPt cs at he_crit
        simp only [critPoints_eq, List.mem_append, List.mem_flatMap] at he_crit
        rcases he_crit with ⟨s, hs, hep⟩ | hst_m
        · left; refine ⟨s, hs, ?_⟩
          rw [hfwd_hit]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hep
          rcases hep with rfl | rfl
          · exact s.startPt_mem_segmentSet
          · exact s.endPt_mem_segmentSet
        · by_cases hcs : cs = true
          · simp only [hcs, ↓reduceIte, List.mem_singleton] at hst_m
            right; refine ⟨by rw [hfwd_hit, hst_m], ?_⟩
            have hv_eq : v = v₀ := of_decide_eq_true hcs
            rw [hv_eq]; exact sameRayDir_primitiveDir maze.startDir_ne_zero
          · simp [hcs] at hst_m
      -- Now look at the forward hit `hc` at time `tf = hc.tNum / hc.tDen` hitting
      -- `s_j.openSegmentSet`!
      have hval_qf : ∀ s ∈ maze.segments, qf ∉ s.segmentSet ∨
          v.1 * s.kind.normalVec.1 + v.2 * s.kind.normalVec.2 ≠ 0 := by
        intro s hs
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
        by_cases heq : (⟨idx, hidx⟩ : Fin maze.segments.length) = i
        · subst heq; exact Or.inr htrans_i
        · left
          have hnc := maze.nonCrossing ⟨idx, hidx⟩ i heq
          rw [OctSegment.segmentSet_eq_open_union_endpoints]
          rintro (ho | hst | hen)
          · exact Set.disjoint_left.mp hnc.1 ho hqf_sp.1
          · exact hnc.2.1 (hst ▸ hqf_sp.1)
          · exact hnc.2.2 (hen ▸ hqf_sp.1)
      have hsp_f := (shootRayExact_spec maze (segPtOfKappa v₀ maze.segments[i] g κ) hcop hval_qf).2
        hc hsh
      obtain ⟨hf_pos, hf_den, hfh_f, hkind_f⟩ := hsp_f
      rw [hkj] at hkind_f
      obtain ⟨hj_lt, hqf_j_open⟩ := hkind_f
      set tf : ℝ := (hc.tNum : ℝ) / (hc.tDen : ℝ)
      have htf_pos : 0 < tf := div_pos (Int.cast_pos.mpr hf_pos) (Nat.cast_pos.mpr hf_den)
      have htf_le_tb : tf ≤ tb := ((isFirstHit_iff _ _ _ _).mp hfh_f).2 tb htb_hit
      -- Cannot have `tf = tb`, because `toE2 e` is an endpoint or `startPt`, NOT in
      -- `s_j.openSegmentSet`!
      have htf_lt_tb : tf < tb := lt_of_le_of_ne htf_le_tb fun heq_t => by
        have he_open : toE2 e ∈ maze.segments[j].openSegmentSet := by
          rw [← hfwd_hit, ← heq_t]; exact hqf_j_open
        simp only [critPoints_eq, List.mem_append, List.mem_flatMap] at he_crit
        rcases he_crit with ⟨s, hs, hep⟩ | hst_m
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hep
          by_cases hkj_eq : (⟨k, hk⟩ : Fin maze.segments.length) = ⟨j, hj_lt⟩
          · have hke : k = j := congrArg Fin.val hkj_eq; subst hke
            rcases hep with rfl | rfl
            · exact startPt_notMem_openSegmentSet _ he_open
            · exact endPt_notMem_openSegmentSet _ he_open
          · have hnc := maze.nonCrossing ⟨k, hk⟩ ⟨j, hj_lt⟩ hkj_eq
            rcases hep with rfl | rfl
            · exact hnc.2.1 he_open
            · exact hnc.2.2 he_open
        · change e ∈ (if cs = true then [maze.startPt] else []) at hst_m
          by_cases hcs : cs = true
          · simp only [hcs, ↓reduceIte, List.mem_singleton] at hst_m
            rw [hst_m] at he_open
            exact maze.start_not_on_segment maze.segments[j] (List.getElem_mem hj_lt)
              (openSegmentSet_subset_segmentSet _ he_open)
          · simp [hcs] at hst_m
      -- So `0 < tb - tf < tb` and `toE2 e + (tb - tf) • nv = qf + tf • v ∈ s_j.openSegmentSet`!
      -- Thus `s_j` beats `s_i` on the backward ray from `e`, contradicting `hbh = some bhc`!
      have hback_j_pt : (RatPt.ofInt e).toE2 + (tb - tf) • toE2 nv = qf + tf • toE2 v := by
        rw [ratPt_toE2_ofInt, ← hfwd_hit, hto_nv, smul_neg, sub_smul]; abel
      have hback_j_open : (RatPt.ofInt e).toE2 + (tb - tf) • toE2 nv ∈
          maze.segments[j].openSegmentSet := by rw [hback_j_pt]; exact hqf_j_open
      -- Note `nv` is transverse to `s_j` (or `toE2 e ∉ s_j.segmentSet`, wait: even if `toE2 e` IS
      -- an endpoint
      -- of `s_j`, `s_j` cannot be parallel to `nv` because `qf + tf • v ∈ s_j.openSegmentSet`!)
      have htrans_nv_j : nv.1 * maze.segments[j].kind.normalVec.1 +
          nv.2 * maze.segments[j].kind.normalVec.2 ≠ 0 := by
        intro hpar
        have hpar_v : v.1 * maze.segments[j].kind.normalVec.1 +
            v.2 * maze.segments[j].kind.normalVec.2 = 0 := by dsimp [nv] at hpar; linarith
        have hnot_seg : qf ∉ maze.segments[j].segmentSet :=
          (hval_qf maze.segments[j] (List.getElem_mem hj_lt)).resolve_right (fun h => h hpar_v)
        have hray_j := rayHitSegment_spec (segPtOfKappa v₀ maze.segments[i] g κ) hv_ne j
          maze.segments[j] (Or.inl hnot_seg)
        obtain ⟨hc', hhc', hle'⟩ :=
          hray_j.2 tf htf_pos (openSegmentSet_subset_segmentSet _ hqf_j_open)
        obtain ⟨hp', hd', hm', _, hk'⟩ := hray_j.1 hc' hhc'
        have hge' : tf ≤ (hc'.tNum : ℝ) / (hc'.tDen : ℝ) :=
          ((isFirstHit_iff _ _ _ _).mp hfh_f).2 _ ((mem_hitTimes_iff _ _ _ _).mpr
            ⟨div_pos (Int.cast_pos.mpr hp') (Nat.cast_pos.mpr hd'),
              Or.inl ⟨maze.segments[j], List.getElem_mem hj_lt, hm'⟩⟩)
        have heq_t' : (hc'.tNum : ℝ) / (hc'.tDen : ℝ) = tf := le_antisymm hle' hge'
        have hpar_ep : ∃ ep, hc'.kind = .endpoint ep := by
          simp only [rayHitSegment_eq, hpar_v, ↓reduceIte] at hhc'
          have ha := rayHitGridPt_spec (segPtOfKappa v₀ maze.segments[i] g κ) hv_ne
            maze.segments[j].startPt (.endpoint maze.segments[j].startPt)
          have hb := rayHitGridPt_spec (segPtOfKappa v₀ maze.segments[i] g κ) hv_ne
            maze.segments[j].endPt (.endpoint maze.segments[j].endPt)
          rcases (pickCloserHit_spec _ _ (fun h hh => (ha.1 h hh).2.1)
            (fun h hh => (hb.1 h hh).2.1)).1 hc' hhc' with ⟨hh | hh, _, _⟩
          · exact ⟨maze.segments[j].startPt, (ha.1 hc' hh).2.2.1⟩
          · exact ⟨maze.segments[j].endPt, (hb.1 hc' hh).2.2.1⟩
        obtain ⟨ep, hepk⟩ := hpar_ep
        rw [hepk, heq_t'] at hk'
        rcases hk'.2 with rfl | rfl
        · exact startPt_notMem_openSegmentSet _ (hk'.1 ▸ hqf_j_open)
        · exact endPt_notMem_openSegmentSet _ (hk'.1 ▸ hqf_j_open)
      have hray_bj :=
        rayHitSegment_spec (RatPt.ofInt e) hnv_ne j maze.segments[j] (Or.inr htrans_nv_j)
      obtain ⟨hc_bj, hhc_bj, hle_bj⟩ := hray_bj.2 (tb - tf) (by linarith)
        (openSegmentSet_subset_segmentSet _ hback_j_open)
      -- Now `shootRayExact` returns a candidate with ratio `≤ (hc_bj.tNum / hc_bj.tDen) ≤ tb - tf <
      -- tb`!
      have hle_exact : ∀ (a b : Option HitCandidate),
          (∀ h, a = some h → 0 < h.tDen) → (∀ h, b = some h → 0 < h.tDen) →
          ∀ hc', pickCloserHit a b = some hc' →
          (∀ h₁, a = some h₁ → (hc'.tNum : ℝ) / (hc'.tDen : ℝ) ≤ (h₁.tNum : ℝ) / (h₁.tDen : ℝ)) ∧
          (∀ h₂, b = some h₂ → (hc'.tNum : ℝ) / (hc'.tDen : ℝ) ≤ (h₂.tNum : ℝ) / (h₂.tDen : ℝ)) :=
        fun a b ha hb hc' hEq =>
          let h := (pickCloserHit_spec a b ha hb).1 hc' hEq; ⟨h.2.1, h.2.2⟩
      have hden_seg : ∀ (idx : ℕ) (s : OctSegment) (h : HitCandidate),
          rayHitSegment (RatPt.ofInt e) nv idx s = some h → 0 < h.tDen := by
        intro idx s h hh
        rw [rayHitSegment_eq] at hh
        by_cases hvn0 : nv.1 * s.kind.normalVec.1 + nv.2 * s.kind.normalVec.2 = 0
        · simp only [hvn0, ↓reduceIte] at hh
          have ha := rayHitGridPt_spec (RatPt.ofInt e) hnv_ne s.startPt (.endpoint s.startPt)
          have hb := rayHitGridPt_spec (RatPt.ofInt e) hnv_ne s.endPt (.endpoint s.endPt)
          rcases (pickCloserHit_spec _ _ (fun x hx => (ha.1 x hx).2.1)
            (fun x hx => (hb.1 x hx).2.1)).1 h hh with ⟨hx | hx, _, _⟩
          · exact (ha.1 h hx).2.1
          · exact (hb.1 h hx).2.1
        · simp only [hvn0, ↓reduceIte] at hh
          split_ifs at hh <;> cases hh <;>
            exact Nat.mul_pos (RatPt.ofInt e).den_pos (Int.natAbs_pos.mpr hvn0)
      have hden_segs : ∀ (base : ℕ) (l : List OctSegment) (h : HitCandidate),
          shootRaySegs (RatPt.ofInt e) nv base l = some h → 0 < h.tDen := by
        intro base l
        induction l generalizing base with
        | nil => intro _ h; simp [shootRaySegs_nil] at h
        | cons s rest ih =>
          intro h hh
          simp only [shootRaySegs_cons] at hh
          rcases (pickCloserHit_spec _ _ (hden_seg base s) (ih (base +
            1))).1 h hh with ⟨hx | hx, _, _⟩
          · exact hden_seg base s h hx
          · exact ih (base + 1) h hx
      have hsegs_le : ∀ (base : ℕ) (l : List OctSegment) (k : Fin l.length) (h₁ h₂ : HitCandidate),
          shootRaySegs (RatPt.ofInt e) nv base l = some h₁ →
          rayHitSegment (RatPt.ofInt e) nv (base + k.1) l[k] = some h₂ →
          (h₁.tNum : ℝ) / (h₁.tDen : ℝ) ≤ (h₂.tNum : ℝ) / (h₂.tDen : ℝ) := by
        intro base l
        induction l generalizing base with
        | nil => intro k; exact k.elim0
        | cons s rest ih =>
          intro k h₁ h₂ hh1 hh2
          simp only [shootRaySegs_cons] at hh1
          have hp := hle_exact _ _ (hden_seg base s) (hden_segs (base + 1) rest) h₁ hh1
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
          · simp only [Fin.val_zero, add_zero] at hh2
            exact hp.1 h₂ hh2
          · simp only [Fin.val_succ] at hh2
            have hh2' : rayHitSegment (RatPt.ofInt e) nv (base + 1 + k'.1) rest[k'] = some h₂ := by
              simpa [show base + (k'.1 + 1) = base + 1 + k'.1 by omega] using hh2
            cases ht : shootRaySegs (RatPt.ofInt e) nv (base + 1) rest with
            | none =>
              have hsome : ∀ (l : List OctSegment) (b : ℕ) (idx : Fin l.length),
                  rayHitSegment (RatPt.ofInt e) nv (b + idx.1) l[idx] = some h₂ →
                  (shootRaySegs (RatPt.ofInt e) nv b l).isSome = true := by
                intro l
                induction l with
                | nil => intro _ idx; exact idx.elim0
                | cons a as iha =>
                  intro b idx hhit
                  simp only [shootRaySegs_cons]
                  have hpk := pickCloserHit_spec
                    (rayHitSegment (RatPt.ofInt e) nv b a)
                    (shootRaySegs (RatPt.ofInt e) nv (b + 1) as)
                    (hden_seg b a) (hden_segs (b + 1) as)
                  rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨idx', rfl⟩
                  · simp only [Fin.val_zero, add_zero] at hhit
                    change rayHitSegment (RatPt.ofInt e) nv b a = some h₂ at hhit
                    exact hpk.2 (Or.inl (by simp [hhit]))
                  · simp only [Fin.val_succ] at hhit
                    have hidx : b + (idx'.1 + 1) = b + 1 + idx'.1 := by omega
                    have hhit' : rayHitSegment (RatPt.ofInt e) nv (b + 1 + idx'.1) as[idx'] =
                        some h₂ := by
                      change rayHitSegment (RatPt.ofInt e) nv (b + (idx'.1 + 1)) as[idx'] =
                        some h₂ at hhit
                      rwa [hidx] at hhit
                    exact hpk.2 (Or.inr (iha (b + 1) idx' hhit'))
              have h1 := hsome rest (base + 1) k' hh2'
              rw [ht] at h1; simp at h1
            | some hr =>
              exact le_trans (hp.2 hr ht) (ih (base + 1) k' hr h₂ ht hh2')
      have htb_le : tb ≤ (hc_bj.tNum : ℝ) / (hc_bj.tDen : ℝ) := by
        have hbh_segs : ∃ hsg, shootRaySegs (RatPt.ofInt e) nv 0 maze.segments = some hsg ∧
            tb ≤ (hsg.tNum : ℝ) / (hsg.tDen : ℝ) := by
          simp only [shootRayExact_eq] at hbh
          by_cases hcs : cs = true
          · simp only [hcs, ↓reduceIte] at hbh
            have hst_sp := rayHitGridPt_spec (RatPt.ofInt e) hnv_ne maze.startPt .startPt
            cases h2 : shootRaySegs (RatPt.ofInt e) nv 0 maze.segments with
            | none =>
              rw [h2] at hbh
              cases h1 : rayHitGridPt (RatPt.ofInt e) nv maze.startPt .startPt with
              | none => rw [h1] at hbh; simp [pickCloserHit_none_left] at hbh
              | some hs =>
                rw [h1] at hbh; simp only [pickCloserHit_none_right] at hbh; cases hbh
                rw [(hst_sp.1 bhc h1).2.2.1] at hbk; cases hbk
            | some hsg =>
              have hle2 := (hle_exact _ _ (fun h hh => (hst_sp.1 h hh).2.1)
                (hden_segs 0 maze.segments) bhc hbh).2 hsg h2
              exact ⟨hsg, rfl, hle2⟩
          · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hbh
            exact ⟨bhc, hbh, le_refl _⟩
        obtain ⟨hsg, hhsg, hle_sg⟩ := hbh_segs
        exact le_trans hle_sg (hsegs_le 0 maze.segments ⟨j, hj_lt⟩ hsg hc_bj hhsg
          (by simpa using hhc_bj))
      linarith
    | endpoint _ => rw [hbk] at he_res; simp at he_res
    | startPt => rw [hbk] at he_res; simp at he_res

/-- **Lemma 6 (`lem:equiv-partial`) — Exact 1-to-1 Transition Equivalence**:
for every slot `u < (mazeToPartialIET maze).rangeLen`:
1. `(mazeToPartialIET maze).eval u = some u'` if and only if the ray from `u` reflects via
   `RayStep` at a reflective segment interior into `u'` (with the exact `D4` reflection update);
2. `¬ (mazeToPartialIET maze).inDomain u` if and only if the ray from `u` does NOT reflect
   (it hits a non-reflective segment side, a segment endpoint, returns to `(startPt, startDir)`,
   or escapes to infinity). -/
theorem mazeToPartialIET_eval_iff (maze : MirrorMaze) {u : ℕ}
    (hu : u < (mazeToPartialIET maze).rangeLen) :
    let f := mazeToPartialIET maze
    let v₀ := primitiveDir maze.startDir
    (∀ u', f.eval u = some u' →
      u' < f.rangeLen ∧
      RayStep maze (slotOrigin maze u).toE2 (toE2 ((slotDir maze u).act v₀))
        (slotOrigin maze u').toE2 (toE2 ((slotDir maze u').act v₀))) ∧
    (¬ f.inDomain u ↔
      match shootRayExact maze.segments maze.startPt
        (decide ((slotDir maze u).act v₀ = v₀)) (slotOrigin maze u)
        ((slotDir maze u).act v₀) with
      | none => True
      | some hc =>
        match hc.kind with
        | .segInterior j =>
            match maze.segments[j]? with
            | some s => s.isReflectiveFor ((slotDir maze u).act v₀) = false
            | none => True
        | .endpoint _ => True
        | .startPt => True) := by
  intro f v₀
  have hspec := mazeToPartialIETBands_spec maze
  have huM : u < mazeTotalRange v₀ maze.segments := by
    rw [mazeToPartialIET_rangeLen] at hu; exact hu
  constructor
  · intro u' heval
    obtain ⟨b, hb, hbu, rfl⟩ := f.eval_eq_some_iff.mp heval
    rw [mazeToPartialIET_bands] at hb
    have hsp := (hspec.1 b hb).2.2.2.2 u hbu
    exact ⟨by rw [mazeToPartialIET_rangeLen]; exact hsp.2.1, hsp.2.2.2⟩
  · -- Prove `f.inDomain u ↔` `shootRayExact` returns `.segInterior j` with `isReflectiveFor = true`
    have hcop0 := primitiveDir_coprime maze.startDir_ne_zero
    have hval := slot_valid_for_ray maze huM
    set g := slotDir maze u
    set v := g.act v₀
    set cs := decide (v = v₀)
    have hdom_iff : f.inDomain u ↔
        ∃ (hc : HitCandidate) (j : Fin maze.segments.length),
          shootRayExact maze.segments maze.startPt cs (slotOrigin maze u) v = some hc ∧
          hc.kind = .segInterior j.1 ∧
          maze.segments[j].isReflectiveFor v = true := by
      constructor
      · intro hdom
        obtain ⟨b, hb, hbu⟩ := (f.inDomain_iff u).mp hdom
        rw [mazeToPartialIET_bands] at hb
        have hsp := (hspec.1 b hb).2.2.2.2 u hbu
        rcases (rayStep_iff _ _ _ _ _).mp hsp.2.2.2 with
          ⟨tStar, s, hs_mem, hfh, hq_eq, hq_open, hreflE, _⟩
        have hsh_sp := shootRayExact_spec maze (slotOrigin maze u) (g.coprime_act hcop0) hval.1
        cases hsh : shootRayExact maze.segments maze.startPt cs (slotOrigin maze u) v with
        | none =>
          have hemp := hsh_sp.1.mp hsh
          have ht_in := ((isFirstHit_iff _ _ _ _).mp hfh).1
          rw [hemp] at ht_in; exact ht_in.elim
        | some hc =>
          obtain ⟨_, _, hfh', hkind'⟩ := hsh_sp.2 hc hsh
          have ht_eq : (hc.tNum : ℝ) / (hc.tDen : ℝ) = tStar := isFirstHit_unique hfh' hfh
          cases hk : hc.kind with
          | segInterior j =>
            rw [hk] at hkind'
            obtain ⟨hj_lt, hq'_open⟩ := hkind'
            rw [ht_eq, ← hq_eq] at hq'_open
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs_mem
            have hjeq : (⟨j, hj_lt⟩ : Fin maze.segments.length) = ⟨idx, hidx⟩ := by
              by_contra hne
              exact Set.disjoint_left.mp (maze.nonCrossing _ _ hne).1 hq'_open hq_open
            have hjeq' : j = idx := congrArg Fin.val hjeq; subst hjeq'
            have htrans : v.1 * maze.segments[j].kind.normalVec.1 +
                v.2 * maze.segments[j].kind.normalVec.2 ≠ 0 := by
              intro h0
              have hdot : @inner ℝ E2 _ (toE2 v) (toE2 maze.segments[j].kind.normalVec) = 0 := by
                simp only [inner_e2, toE2_zero, toE2_one]; exact_mod_cast h0
              rcases (isReflectiveForE2_iff _ _).mp hreflE with ⟨h1, _⟩ | ⟨h2, _⟩ <;> linarith
            exact ⟨hc, ⟨j, hj_lt⟩, rfl, hk,
              (maze.segments[j].isReflectiveForE2_toE2 htrans).mp hreflE⟩
          | endpoint e =>
            rw [hk] at hkind'
            rcases hkind' with ⟨s', hs', hpt', hep'⟩
            rw [ht_eq, ← hq_eq] at hpt'
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs_mem
            obtain ⟨idx', hidx', rfl⟩ := List.getElem_of_mem hs'
            by_cases heq : (⟨idx', hidx'⟩ : Fin maze.segments.length) = ⟨idx, hidx⟩
            · have hi' : idx' = idx := congrArg Fin.val heq; subst hi'
              rcases hep' with rfl | rfl
              · exact absurd (hpt' ▸ hq_open) (startPt_notMem_openSegmentSet _)
              · exact absurd (hpt' ▸ hq_open) (endPt_notMem_openSegmentSet _)
            · have hnc := maze.nonCrossing ⟨idx', hidx'⟩ ⟨idx, hidx⟩ heq
              rcases hep' with rfl | rfl
              · exact (hnc.2.1 (hpt' ▸ hq_open)).elim
              · exact (hnc.2.2 (hpt' ▸ hq_open)).elim
          | startPt =>
            rw [hk] at hkind'
            have hpt' := hkind'.1
            rw [ht_eq, ← hq_eq] at hpt'
            exact (maze.start_not_on_segment s hs_mem
              (hpt' ▸ openSegmentSet_subset_segmentSet _ hq_open)).elim
      · rintro ⟨hc, j, hsh, hkj, hrefl⟩
        rw [PartialIET.inDomain_iff, mazeToPartialIET_bands]
        by_cases hu0 : u = 0
        · subst hu0
          have hsh0 : shootRayExact maze.segments maze.startPt true (RatPt.ofInt maze.startPt) v₀ =
              some hc := by
            have := hsh
            simp only [slotOrigin_zero, slotDir_zero, D4.id_act, cs, v, g] at this
            simpa using this
          have hrefl0 : maze.segments[j].isReflectiveFor v₀ = true := by
            simpa [v, g, slotDir_zero, D4.id_act] using hrefl
          refine ⟨Band.mk 0 (blockBase v₀ maze.segments j.1 (maze.segments[j].kind.toD4.mul D4.id) +
              (kappaInt v₀ D4.id maze.startPt +
                kappaReflectShift v₀ maze.segments[j].mirror D4.id -
                segKappaLo v₀ maze.segments[j] (maze.segments[j].kind.toD4.mul D4.id) - 1).toNat) 1,
            List.mem_append_left _ ?_, (Band.inSrc_iff _ _).mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩
          rw [startBand_eq]
          change _ ∈ match shootRayExact maze.segments maze.startPt true
              (RatPt.ofInt maze.startPt) v₀ with | some _ => _ | none => []
          rw [hsh0]; dsimp only
          rw [hkj]; dsimp only
          rw [List.getElem?_eq_getElem j.2]; dsimp only
          change maze.segments[j.1].isReflectiveFor (primitiveDir maze.startDir) = true at hrefl0
          simp only [hrefl0, ↓reduceIte, List.mem_singleton]; rfl
        · obtain ⟨i, k, hk, hu_eq, _, _⟩ := hval.2.2 (by omega)
          set sᵢ := maze.segments[i]
          change k < segCount v₀ sᵢ g at hk
          have hst_i : 0 < segStep v₀ sᵢ g := by
            by_contra h0; push Not at h0
            have hz : segStep v₀ sᵢ g = 0 := by omega
            simp only [segCount_eq_ite, hz, ↓reduceIte] at hk; omega
          have hcnt_i := segCount_eq v₀ sᵢ g hst_i
          set lo := segKappaLo v₀ sᵢ g
          set hi := segKappaHi v₀ sᵢ g
          set κ : ℤ := lo + 1 + (k : ℤ)
          have hlo_κ : lo < κ := by dsimp only [κ]; omega
          have hhi_κ : κ < hi := by dsimp only [κ]; omega
          have ho_u : slotOrigin maze u = segPtOfKappa v₀ sᵢ g κ := by
            rw [hu_eq, slotOrigin_block maze i.2 g hk]; rfl
          have hnot_split : (i.1, κ) ∉ dirSplitPairs v₀ maze.segments maze.startPt g := by
            intro hmem_sp
            exact not_interior_of_mem_dirSplitPairs maze g hlo_κ hhi_κ hmem_sp hc
              (by rw [← ho_u]; exact hsh) j.1 hkj
          set pairs := dirSplitPairs v₀ maze.segments maze.startPt g
          set splits :=
            (sortDedupInt ((pairs.filter (fun p => decide (p.1 = i.1))).map Prod.snd)).filter
              (fun r => decide (lo < r ∧ r < hi))
          have hsp_dom : ∀ r ∈ splits, lo < r ∧ r < hi := fun r hr =>
            of_decide_eq_true (List.mem_filter.mp hr).2
          have hsp_pw : splits.Pairwise (· < ·) := (sortDedupInt_pairwise _).filter _
          have hnot_in_splits : κ ∉ splits := by
            intro hmem
            simp only [splits, List.mem_filter, mem_sortDedupInt_iff, List.mem_map,
              decide_eq_true_eq] at hmem
            rcases hmem.1 with ⟨⟨j', r'⟩, ⟨hj', heqj⟩, hr'⟩
            dsimp only at heqj hr'
            subst heqj; subst hr'
            exact hnot_split hj'
          obtain ⟨hg_dom, _, hg_cov⟩ := gapIntervals_spec splits lo hi (by omega) hsp_dom hsp_pw
          obtain ⟨⟨a, b⟩, hgp_mem, haκ, hκb⟩ := hg_cov κ hlo_κ hhi_κ hnot_in_splits
          obtain ⟨ha_lo, hab, hb_hi, hno_sp⟩ := hg_dom (a, b) hgp_mem
          have hno_pairs : ∀ r : ℤ, (i.1, r) ∈ pairs → ¬ (a < r ∧ r < b) := by
            intro r hr ⟨h1, h2⟩
            apply hno_sp r _ ⟨h1, h2⟩
            simp only [splits, List.mem_filter, mem_sortDedupInt_iff, List.mem_map,
              decide_eq_true_eq]
            exact ⟨⟨(i.1, r), ⟨hr, rfl⟩, rfl⟩, by omega, by omega⟩
          have hconst := firstHit_const_on_gap maze g ha_lo hb_hi hno_pairs haκ hκb
          rcases hconst with ⟨_, hκ_none⟩ | ⟨j', ⟨h1, hh1, hk1⟩, ⟨h2, hh2, hk2⟩⟩
          · rw [← ho_u, hsh] at hκ_none; cases hκ_none
          · rw [← ho_u, hsh] at hh2; cases hh2
            rw [hkj] at hk2
            have hj_eq : j' = j := Fin.ext (HitKind.segInterior.inj hk2).symm
            subst hj_eq
            set g' := maze.segments[j'].kind.toD4.mul g
            set shift := kappaReflectShift v₀ maze.segments[j'].mirror g
            set bd := Band.mk (blockBase v₀ maze.segments i.1 g + (a - lo).toNat)
              (blockBase v₀ maze.segments j'.1 g' +
                (a + 1 + shift - segKappaLo v₀ maze.segments[j'] g' - 1).toNat)
              (b - a - 1).toNat
            have hbd_gap : bd ∈ bandForGap v₀ maze.segments maze.startPt i.1 sᵢ g (a, b) := by
              have hh1' : shootRayExact maze.segments maze.startPt (decide (g.act v₀ = v₀))
                  (segPtOfKappa v₀ sᵢ g (a + 1)) (g.act v₀) = some h1 := hh1
              have hrefl' : maze.segments[j'.1].isReflectiveFor (g.act v₀) = true := hrefl
              simp only [bandForGap_eq, show a + 1 < b by omega, ↓reduceIte, hh1', hk1,
                List.getElem?_eq_getElem j'.2, hrefl', List.mem_singleton]
              rfl
            have hbd_seg : bd ∈ bandsForSegDir v₀ maze.segments maze.startPt g pairs i.1 sᵢ := by
              simp only [bandsForSegDir_eq, Nat.ne_of_gt hst_i, ↓reduceIte, List.mem_flatMap]
              exact ⟨(a, b), hgp_mem, hbd_gap⟩
            have hbd_dir : bd ∈ bandsForDir v₀ maze.segments maze.startPt g := by
              simp only [bandsForDir_eq]
              have hmem_aux : ∀ (base : ℕ) (l : List OctSegment) (idx : Fin l.length),
                  ∀ x ∈ bandsForSegDir v₀ maze.segments maze.startPt g pairs (base + idx.1) l[idx],
                    x ∈ bandsForDirAux v₀ maze.segments maze.startPt g pairs base l := by
                intro base l
                induction l generalizing base with
                | nil => intro idx; exact idx.elim0
                | cons s rest ih =>
                  intro idx x hx
                  simp only [bandsForDirAux_cons, List.mem_append]
                  rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨idx', rfl⟩
                  · left; simpa using hx
                  · right
                    exact ih (base + 1) idx' x
                      (by simpa [show base + (idx'.1 + 1) = base + 1 + idx'.1 by omega] using hx)
              exact hmem_aux 0 maze.segments i bd (by simpa [sᵢ] using hbd_seg)
            refine ⟨bd,
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, D4.mem_all g, hbd_dir⟩), ?_⟩
            rw [Band.inSrc_iff]
            change u = blockBase v₀ maze.segments i.1 g + k at hu_eq
            dsimp only [bd, κ] at *; omega
    rw [hdom_iff]
    cases hsh : shootRayExact maze.segments maze.startPt cs (slotOrigin maze u) v with
    | none => simp
    | some hc =>
      dsimp only
      cases hk : hc.kind with
      | segInterior j =>
        dsimp only
        have hsh_sp := (shootRayExact_spec maze (slotOrigin maze u) (g.coprime_act hcop0) hval.1).2
          hc hsh
        rw [hk] at hsh_sp
        have hj_lt : j < maze.segments.length := hsh_sp.2.2.2.1
        rw [List.getElem?_eq_getElem hj_lt]; dsimp only
        rw [Bool.eq_false_iff]
        constructor
        · intro hnot href
          exact hnot ⟨hc, ⟨j, hj_lt⟩, rfl, hk, href⟩
        · rintro hnf ⟨hc', j', hhc, hkj', href⟩
          have hhc' : hc' = hc := Option.some.inj hhc.symm
          subst hhc'
          rw [hk] at hkj'
          have hj_eq : j' = ⟨j, hj_lt⟩ := Fin.ext (HitKind.segInterior.inj hkj').symm
          subst hj_eq
          exact hnf href
      | endpoint e =>
        constructor
        · intro _; trivial
        · rintro _ ⟨hc', j', hhc, hkj', _⟩
          have hhc' : hc' = hc := Option.some.inj hhc.symm
          subst hhc'; rw [hk] at hkj'; cases hkj'
      | startPt =>
        constructor
        · intro _; trivial
        · rintro _ ⟨hc', j', hhc, hkj', _⟩
          have hhc' : hc' = hc := Option.some.inj hhc.symm
          subst hhc'; rw [hk] at hkj'; cases hkj'

/-! ### Theorem 7 (Main Result): Exact Algorithm, Correctness, and `O(n² log N + log² N)` Bound -/

/-- Compute the exact rational point `o + (tNum / tDen) • v` for `0 < tDen`. -/
@[expose] def advanceRatPt (o : RatPt) (v : ℤ × ℤ) (tNum : ℤ) (tDen : ℕ) (htDen : 0 < tDen) :
    RatPt :=
  ⟨o.numX * (tDen : ℤ) + tNum * v.1 * (o.den : ℤ),
   o.numY * (tDen : ℤ) + tNum * v.2 * (o.den : ℤ),
   o.den * tDen,
   Nat.mul_pos o.den_pos htDen⟩

theorem advanceRatPt_eq (o : RatPt) (v : ℤ × ℤ) (tNum : ℤ) (tDen : ℕ) (htDen : 0 < tDen) :
    advanceRatPt o v tNum tDen htDen =
      ⟨o.numX * (tDen : ℤ) + tNum * v.1 * (o.den : ℤ),
       o.numY * (tDen : ℤ) + tNum * v.2 * (o.den : ℤ),
       o.den * tDen,
       Nat.mul_pos o.den_pos htDen⟩ := rfl

theorem advanceRatPt_toE2 (o : RatPt) (v : ℤ × ℤ) (tNum : ℤ) (tDen : ℕ) (htDen : 0 < tDen) :
    (advanceRatPt o v tNum tDen htDen).toE2 =
      o.toE2 + ((tNum : ℝ) / (tDen : ℝ)) • toE2 v := by
  have hod : (o.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt o.den_pos)
  have htd : (tDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt htDen)
  apply e2_ext
  · simp only [advanceRatPt, RatPt.toE2_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      toE2_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp [hod, htd]
  · simp only [advanceRatPt, RatPt.toE2_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      toE2_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp [hod, htd]

/-- Decode the exit `(exitSlot, bounces)` of `solvePartialIET (mazeToPartialIET maze) 0` into
the exact `RayFate` (absorption point & direction, return to start, or escape & bounce count). -/
@[expose] def decodeMazeExit (maze : MirrorMaze) (exitSlot bounces : ℕ) : RayFate :=
  let v₀ := primitiveDir maze.startDir
  let o := slotOrigin maze exitSlot
  let g := slotDir maze exitSlot
  let v := g.act v₀
  let cs := decide (v = v₀)
  match shootRayExact maze.segments maze.startPt cs o v with
  | none => .escaped o v bounces
  | some hc =>
    match hc.kind with
    | .segInterior j =>
      if htd : 0 < hc.tDen then
        .absorbedAtSegment j (advanceRatPt o v hc.tNum hc.tDen htd) v bounces
      else .escaped o v bounces
    | .endpoint e => .absorbedAtEndpoint e v bounces
    | .startPt => .returnedToStart bounces

theorem decodeMazeExit_eq (maze : MirrorMaze) (exitSlot bounces : ℕ) :
    decodeMazeExit maze exitSlot bounces =
      let v₀ := primitiveDir maze.startDir
      let o := slotOrigin maze exitSlot
      let g := slotDir maze exitSlot
      let v := g.act v₀
      let cs := decide (v = v₀)
      match shootRayExact maze.segments maze.startPt cs o v with
      | none => .escaped o v bounces
      | some hc =>
        match hc.kind with
        | .segInterior j =>
          if htd : 0 < hc.tDen then
            .absorbedAtSegment j (advanceRatPt o v hc.tNum hc.tDen htd) v bounces
          else .escaped o v bounces
        | .endpoint e => .absorbedAtEndpoint e v bounces
        | .startPt => .returnedToStart bounces := rfl

/-- **Theorem 7 — Mirror Maze Ray-Tracing Algorithm**:
converts `maze` to its equivalent partial integer IET (`mazeToPartialIET`), solves it from slot `0`
via `solvePartialIET`, and decodes the exit into the exact `RayFate`. -/
@[expose] def solveMirrorMaze (maze : MirrorMaze) : RayFate :=
  let (y, t) := solvePartialIET (mazeToPartialIET maze) 0
  decodeMazeExit maze y t

theorem solveMirrorMaze_eq (maze : MirrorMaze) :
    solveMirrorMaze maze =
      let (y, t) := solvePartialIET (mazeToPartialIET maze) 0
      decodeMazeExit maze y t := rfl

/-- **Theorem 7 — Exact Correctness**:
for every octagonal mirror maze `maze`, `solveMirrorMaze maze` returns its true Euclidean
eventual fate (exact stopping point, incoming direction, escape ray, and bounce count). -/
theorem solveMirrorMaze_correct (maze : MirrorMaze) :
    HasEventualFate maze (solveMirrorMaze maze) := by
  set f := mazeToPartialIET maze
  set v₀ := primitiveDir maze.startDir
  have h0_lt : 0 < f.rangeLen := by
    rw [mazeToPartialIET_rangeLen]; simp [mazeTotalRange_eq]
  have hnc0 : ¬ f.inCodomain 0 := mazeToPartialIET_not_inCodomain_zero maze
  have hcor := solvePartialIET_correct f h0_lt hnc0
  set res := solvePartialIET f 0
  obtain ⟨ht_lt, hy_lt, hreach, hnd⟩ := hcor
  have hsolve_eq : solveMirrorMaze maze = decodeMazeExit maze res.1 res.2 := by
    simp [solveMirrorMaze, res, f]
  rw [hsolve_eq]
  -- Convert `f.ReachesIn t 0 y` into `RaySteps` from `(startPt, v₀)` to `(slotOrigin y, dir y)`
  have hsteps_of_reach : ∀ (k u w : ℕ), u < f.rangeLen → f.ReachesIn k u w →
      RaySteps maze k (slotOrigin maze u).toE2 (toE2 ((slotDir maze u).act v₀))
        (slotOrigin maze w).toE2 (toE2 ((slotDir maze w).act v₀)) := by
    intro k
    induction k with
    | zero =>
      intro u w _ hr; cases hr; exact .zero _ _
    | succ k' ih =>
      intro u w hu hr
      cases hr with
      | succ hstep hrest =>
        rename_i mid
        obtain ⟨hmid_lt, hray⟩ := (mazeToPartialIET_eval_iff maze hu).1 mid hstep
        exact .succ hray (ih mid w hmid_lt hrest)
  have hray_y : RaySteps maze res.2 (toE2 maze.startPt) (toE2 v₀)
      (slotOrigin maze res.1).toE2 (toE2 ((slotDir maze res.1).act v₀)) := by
    have h := hsteps_of_reach res.2 0 res.1 h0_lt hreach
    simpa only [slotOrigin_zero, ratPt_toE2_ofInt, slotDir_zero, D4.id_act] using h
  have hyM : res.1 < mazeTotalRange v₀ maze.segments := by
    rw [← mazeToPartialIET_rangeLen]; exact hy_lt
  have hval_y := slot_valid_for_ray maze hyM
  have hcop0 := primitiveDir_coprime maze.startDir_ne_zero
  set oy := slotOrigin maze res.1
  set gy := slotDir maze res.1
  set vy := gy.act v₀
  set csy := decide (vy = v₀)
  have hsh_sp := shootRayExact_spec maze oy (gy.coprime_act hcop0) hval_y.1
  have hnot_dom := (mazeToPartialIET_eval_iff maze hy_lt).2.mp hnd
  unfold decodeMazeExit
  change HasEventualFate maze (match shootRayExact maze.segments maze.startPt csy oy vy with
    | none => .escaped oy vy res.2
    | some hc => match hc.kind with
      | .segInterior j => if htd : 0 < hc.tDen then
          .absorbedAtSegment j (advanceRatPt oy vy hc.tNum hc.tDen htd) vy res.2
        else .escaped oy vy res.2
      | .endpoint e => .absorbedAtEndpoint e vy res.2
      | .startPt => .returnedToStart res.2)
  cases hsh : shootRayExact maze.segments maze.startPt csy oy vy with
  | none =>
    rw [hasEventualFate_escaped_iff]
    exact ⟨hray_y, hsh_sp.1.mp hsh⟩
  | some hc =>
    obtain ⟨_, hden, hfh, hkind⟩ := hsh_sp.2 hc hsh
    have hsh_raw : shootRayExact maze.segments maze.startPt
        (decide ((slotDir maze res.1).act (primitiveDir maze.startDir) =
          primitiveDir maze.startDir))
        (slotOrigin maze res.1) ((slotDir maze res.1).act (primitiveDir maze.startDir)) =
        some hc := hsh
    rw [hsh_raw] at hnot_dom
    dsimp only at hnot_dom ⊢
    cases hk : hc.kind with
    | segInterior j =>
      rw [hk] at hkind hnot_dom
      dsimp only at hkind hnot_dom ⊢
      obtain ⟨hj_lt, hq_open⟩ := hkind
      rw [List.getElem?_eq_getElem hj_lt] at hnot_dom
      dsimp only at hnot_dom
      simp only [hden, ↓reduceDIte]
      rw [hasEventualFate_absorbedAtSegment_iff]
      refine ⟨oy.toE2, toE2 vy, (hc.tNum : ℝ) / (hc.tDen : ℝ), hj_lt,
        hray_y, rfl, hfh, advanceRatPt_toE2 oy vy hc.tNum hc.tDen hden, ?_, ?_⟩
      · rw [advanceRatPt_toE2]; exact hq_open
      · intro hreflE
        have htrans : vy.1 * maze.segments[j].kind.normalVec.1 +
            vy.2 * maze.segments[j].kind.normalVec.2 ≠ 0 := by
          intro h0
          have hdot : @inner ℝ E2 _ (toE2 vy) (toE2 maze.segments[j].kind.normalVec) = 0 := by
            simp only [inner_e2, toE2_zero, toE2_one]; exact_mod_cast h0
          rcases (isReflectiveForE2_iff _ _).mp hreflE with ⟨h1, _⟩ | ⟨h2, _⟩ <;> linarith
        have htrue := (maze.segments[j].isReflectiveForE2_toE2 htrans).mp hreflE
        change maze.segments[j].isReflectiveFor vy = false at hnot_dom
        rw [hnot_dom] at htrue; cases htrue
    | endpoint e =>
      rw [hk] at hkind
      dsimp only at hkind ⊢
      obtain ⟨s, hs, hpt, hep⟩ := hkind
      rw [hasEventualFate_absorbedAtEndpoint_iff]
      exact ⟨oy.toE2, toE2 vy, (hc.tNum : ℝ) / (hc.tDen : ℝ), s,
        hray_y, rfl, hfh, hpt.symm, hs, hep⟩
    | startPt =>
      rw [hk] at hkind
      dsimp only at hkind ⊢
      rw [hasEventualFate_returnedToStart_iff]
      exact ⟨oy.toE2, toE2 vy, (hc.tNum : ℝ) / (hc.tDen : ℝ),
        hray_y, hfh, hkind.1.symm, hkind.2⟩

/-! ### Combinatorial Segment Bound & `O(n² log N + log² N)` `TimeM` Complexity -/

/-- Any list of pairwise non-crossing octagonal segments with integer endpoints in `[-N, N]²`
has length at most `(2 * N + 1) ^ 4`. -/
theorem nonCrossing_length_le_bound (maze : MirrorMaze) {N : ℕ} (hN : maze.CoordsBoundedBy N) :
    maze.segments.length ≤ (2 * N + 1) ^ 4 := by
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  let pairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := box ×ˢ box
  let embed : Fin maze.segments.length → ((ℤ × ℤ) × (ℤ × ℤ)) :=
    fun i => (maze.segments[i].startPt, maze.segments[i].endPt)
  have hinj : Function.Injective embed := by
    intro i j hij
    by_contra hne
    have hst : maze.segments[i].startPt = maze.segments[j].startPt := congrArg Prod.fst hij
    have hen : maze.segments[i].endPt = maze.segments[j].endPt := congrArg Prod.snd hij
    have hsame : maze.segments[i].openSegmentSet = maze.segments[j].openSegmentSet := by
      simp only [OctSegment.openSegmentSet_eq, hst, hen]
    obtain ⟨q, hq⟩ := maze.segments[i].openSegmentSet_nonempty
    exact Set.disjoint_left.mp (maze.nonCrossing i j hne).1 hq (hsame ▸ hq)
  have hmaps : ∀ i : Fin maze.segments.length, embed i ∈ pairs := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hN.2.2.2.2 maze.segments[i] (List.getElem_mem i.2)
    have hmem : ∀ z : ℤ, z.natAbs ≤ N → z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro z hz; rw [Finset.mem_Icc]; omega
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hmem _ h1, hmem _ h2⟩,
       Finset.mem_product.mpr ⟨hmem _ h3, hmem _ h4⟩⟩
  have hcard : maze.segments.length ≤ pairs.card := by
    have h1 := Finset.card_le_card_of_injOn embed (fun i _ => hmaps i)
      (fun i _ j _ h => hinj h) (s := Finset.univ) (t := pairs)
    simpa using h1
  have hbox_card : box.card = (2 * N + 1) * (2 * N + 1) := by
    simp only [box, Finset.card_product, Int.card_Icc]
    have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this]
  have hpairs_card : pairs.card = (2 * N + 1) ^ 4 := by
    simp only [pairs, Finset.card_product, hbox_card]; ring
  omega

/-- `TimeM ℕ`-instrumented mirror maze solver charging:
- `O((Nat.log 2 (max |dx| |dy|) + 1)²)` for reducing `startDir` via Euclidean `gcd`,
- `O((n + 1)²)` for constructing `mazeToPartialIET maze` (`8` orientations × `≤ 2 n + 1` backward
  ray shots × `n` segments, plus sorting splits and `≤ 24 n + 9` forward ray shots × `n` segments),
- `solvePartialIETTimeM (mazeToPartialIET maze) 0` (`O(m² log M + log² M)`), and
- `O(n + 1)` for decoding the exit slot and final ray shot. -/
@[expose] def solveMirrorMazeTimeM (maze : MirrorMaze) : TimeM ℕ RayFate := do
  let n := maze.segments.length
  let dLog := Nat.log 2 (max maze.startDir.1.natAbs maze.startDir.2.natAbs) + 1
  TimeM.tick (dLog * dLog + 64 * (n + 1) * (n + 1))
  let f := mazeToPartialIET maze
  let res ← solvePartialIETTimeM f 0
  TimeM.tick (n + 1)
  pure (decodeMazeExit maze res.1 res.2)

theorem solveMirrorMazeTimeM_ret (maze : MirrorMaze) :
    (solveMirrorMazeTimeM maze).ret = solveMirrorMaze maze := by
  simp only [solveMirrorMazeTimeM, solveMirrorMaze, TimeM.ret_bind, TimeM.ret_pure,
    solvePartialIETTimeM_ret]

/-- **Theorem 7 — Exact `O(n² log N + log² N)` Complexity Bound**:
on any octagonal mirror maze with `n = maze.segments.length` segments and integer coordinates
bounded in magnitude by `N ≥ 1`, `solveMirrorMazeTimeM maze` runs in
`O((n + 1)² (log₂ N + 1) + (log₂ N + 1)²)` operations (independent of the reflection count!). -/
theorem solveMirrorMazeTimeM_time_le (maze : MirrorMaze) {N : ℕ} (hN_pos : 1 ≤ N)
    (hN : maze.CoordsBoundedBy N) :
    (solveMirrorMazeTimeM maze).time ≤
      20000000 * ((maze.segments.length + 1) * (maze.segments.length + 1) * (Nat.log 2 N + 1) +
        (Nat.log 2 N + 1) * (Nat.log 2 N + 1)) := by
  set n := maze.segments.length
  set L := Nat.log 2 N + 1
  have hL_pos : 1 ≤ L := Nat.succ_pos _
  set f := mazeToPartialIET maze
  have h0_lt : 0 < f.rangeLen := by rw [mazeToPartialIET_rangeLen]; simp [mazeTotalRange_eq]
  have hsolve_t := solvePartialIETTimeM_time_le f h0_lt
  have hm_le : f.bands.length ≤ 24 * n + 9 := mazeToPartialIET_bands_length_le maze
  have hn_le : n ≤ (2 * N + 1) ^ 4 := nonCrossing_length_le_bound maze hN
  have hM_le : f.rangeLen ≤ 1 + 32 * n * N * N := mazeToPartialIET_rangeLen_le maze hN
  -- Show `f.rangeLen < 2 ^ (6 * L + 6)` so `Nat.log 2 f.rangeLen + 1 ≤ 6 * L + 6 ≤ 12 * L`!
  have hN_lt : N < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) N
  have h2N1_lt : 2 * N + 1 < 2 ^ (L + 2) := by
    have hpow : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; norm_num; ring
    omega
  have hM_lt_pow : f.rangeLen < 2 ^ (6 * L + 14) := by
    have h1 : (2 * N + 1) ^ 4 < (2 ^ (L + 2)) ^ 4 := Nat.pow_lt_pow_left h2N1_lt (by omega)
    have h2 : N * N < 2 ^ L * 2 ^ L := Nat.mul_lt_mul'' hN_lt hN_lt
    have h3 : 32 * n * N * N ≤ 32 * (2 * N + 1) ^ 4 * (N * N) := by
      have ha : n * N * N ≤ (2 * N + 1) ^ 4 * (N * N) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_right _ hn_le
      nlinarith
    have h4 : 32 * (2 * N + 1) ^ 4 * (N * N) < 32 * (2 ^ (L + 2)) ^ 4 * (2 ^ L * 2 ^ L) := by
      have hm1 : (2 * N + 1) ^ 4 * (N * N) < (2 ^ (L + 2)) ^ 4 * (2 ^ L * 2 ^ L) :=
        Nat.mul_lt_mul'' h1 h2
      rw [mul_assoc, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hm1 (by omega)
    have hpow_eq : 32 * (2 ^ (L + 2)) ^ 4 * (2 ^ L * 2 ^ L) = 2 ^ (6 * L + 13) := by
      rw [← pow_mul, ← pow_add, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add, ← pow_add]
      congr 1; omega
    have hpow2 : 2 ^ (6 * L + 14) = 2 * 2 ^ (6 * L + 13) := by rw [pow_succ]; ring
    have hpos3 : 1 ≤ 2 ^ (6 * L + 13) := Nat.one_le_two_pow
    omega
  have hlogM : Nat.log 2 f.rangeLen + 1 ≤ 20 * L := by
    have hne : f.rangeLen ≠ 0 := Nat.ne_of_gt h0_lt
    have hlt := Nat.log_lt_of_lt_pow hne hM_lt_pow
    omega
  have hdLog : Nat.log 2 (max maze.startDir.1.natAbs maze.startDir.2.natAbs) + 1 ≤ L := by
    have hmax : max maze.startDir.1.natAbs maze.startDir.2.natAbs ≤ N :=
      max_le hN.2.2.1 hN.2.2.2.1
    have := Nat.log_mono_right (b := 2) hmax
    omega
  simp only [solveMirrorMazeTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have hsq_m : (f.bands.length + 1) * (f.bands.length + 1) ≤ (24 * n + 10) * (24 * n + 10) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul_ml : (f.bands.length + 1) * (f.bands.length + 1) * (Nat.log 2 f.rangeLen + 1) ≤
      (24 * n + 10) * (24 * n + 10) * (20 * L) :=
    Nat.mul_le_mul hsq_m hlogM
  have hsq_l : (Nat.log 2 f.rangeLen + 1) * (Nat.log 2 f.rangeLen + 1) ≤ (20 * L) * (20 * L) :=
    Nat.mul_le_mul hlogM hlogM
  have hsq_d : (Nat.log 2 (max maze.startDir.1.natAbs maze.startDir.2.natAbs) + 1) *
      (Nat.log 2 (max maze.startDir.1.natAbs maze.startDir.2.natAbs) + 1) ≤ L * L :=
    Nat.mul_le_mul hdLog hdLog
  have hn_sq : (n + 1) ≤ (n + 1) * (n + 1) := Nat.le_mul_self _
  have hn_sq_L : (n + 1) * (n + 1) ≤ (n + 1) * (n + 1) * L := Nat.le_mul_of_pos_right _ hL_pos
  have h24 : (24 * n + 10) * (24 * n + 10) ≤ 576 * ((n + 1) * (n + 1)) := by nlinarith
  have h24L : (24 * n + 10) * (24 * n + 10) * (20 * L) ≤ 11520 * ((n + 1) * (n + 1) * L) := by
    have := Nat.mul_le_mul_right (20 * L) h24
    nlinarith
  have hsolve_t' : (solvePartialIETTimeM f 0).time ≤
      1000 * ((f.bands.length + 1) * (f.bands.length + 1) * (Nat.log 2 f.rangeLen + 1) +
        (Nat.log 2 f.rangeLen + 1) * (Nat.log 2 f.rangeLen + 1)) := hsolve_t
  nlinarith

end

end Papers.arxiv_2206_11413
