module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Reem Mahmoud,
   "5‐Coloring reconfiguration of planar graphs with no short odd cycles", arXiv:2208.02228,
   https://arxiv.org/abs/2208.02228, DOI: https://doi.org/10.1002/jgt.23064. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02228.InnermostCycle
import Papers.arxiv_2208_02228.PlanarEquiv
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.RotationMap
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarEmbed
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Separating 7-Cycle Analysis, Goodness Transfer, and $C_5$-Free Diagonal Contractions

Formalizes the separating `7`-cycle analysis in the proof of Corollary 2 of
Cranston and Mahmoud, *5-Coloring Reconfiguration of Planar Graphs with No Short Odd Cycles*
(`arXiv:2208.02228`, `main7.tex` lines 526–540 and 551–657), proved
under standard Lean axioms:

- **Unified `7`-cycle separation across an incident `4`-face**:
  `exists_isJordanSeparatingSevenCycle_of_fourFace`.
- **$C_5$-freeness of `G.contractEdge s(v, w')` without separating `7`-cycles**:
  `noFiveCycle_contractEdge_of_no_jordanSeparatingSevenCycle`.
- **Goodness transfer and $C_5$-freeness from an innermost separating `7`-cycle**:
  `isGoodNeighbor_of_cin`, `not_both_fourFace_neighbors_mem_cycle`, and
  `noFiveCycle_contractEdge_of_cin`.
-/

public section

namespace Papers.arxiv_2208_02228

open SimpleGraph

section FourFaceAndUnifiedSeparation

variable {U : Type*}

private lemma sevenCycle_isClosedSeqWalk {M : SimpleGraph U}
    {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : U} (h01 : M.Adj a₀ a₁) (h12 : M.Adj a₁ a₂) (h23 : M.Adj a₂ a₃)
    (h34 : M.Adj a₃ a₄) (h45 : M.Adj a₄ a₅) (h56 : M.Adj a₅ a₆) (h60 : M.Adj a₆ a₀) :
    M.IsClosedSeqWalk [a₀, a₁, a₂, a₃, a₄, a₅, a₆] := by
  rw [isClosedSeqWalk_iff]
  refine ⟨by simp, ?_, (walkStep_iff M _ _).mpr (Or.inr h60.symm)⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, walkStep_iff]
  exact ⟨Or.inr h01, Or.inr h12, Or.inr h23, Or.inr h34, Or.inr h45, Or.inr h56⟩

private lemma fourFace_corner_rotations [Finite U] {M : SimpleGraph U} (RM : M.RotationScheme)
    {v v₁ v₂ v₃ w' : U} {d : M.Dart} (hnd5 : [v, v₁, v₂, v₃, w'].Nodup)
    (hv1 : M.Adj v v₁) (hv2 : M.Adj v v₂) (hv3 : M.Adj v v₃)
    (hw1 : M.Adj v₁ w') (hw2 : M.Adj v₂ w') (hnb : M.neighborSet v ⊆ {v₁, v₂, v₃})
    (_hd_fst : d.fst = v) (hd_len : RM.faceLen d = 4) (hd_walk : RM.faceWalk d = [v, v₂, w', v₁]) :
    RM.rot ⟨(v, v₁), hv1⟩ = ⟨(v, v₂), hv2⟩ ∧
    RM.rot ⟨(v, v₂), hv2⟩ = ⟨(v, v₃), hv3⟩ ∧
    RM.rot ⟨(v, v₃), hv3⟩ = ⟨(v, v₁), hv1⟩ ∧
    RM.rot ⟨(v₁, w'), hw1⟩ = ⟨(v₁, v), hv1.symm⟩ ∧
    RM.rot ⟨(v₂, v), hv2.symm⟩ = ⟨(v₂, w'), hw2⟩ ∧
    RM.rot ⟨(w', v₂), hw2.symm⟩ = ⟨(w', v₁), hw1.symm⟩ := by
  have _ : Finite M.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hfin := RM.hasFiniteFace_of_finite d
  have hget : ∀ (i : ℕ) (hi : i < 4),
      ((RM.facePerm ^ i) d).fst = ([v, v₂, w', v₁])[i]'(by simp; omega) := fun i hi ↦ by
    have hi' : i < (RM.faceWalk d).length := by rw [RM.length_faceWalk, hd_len]; exact hi
    have h1 := RM.getElem_faceWalk d hi'
    simp only [hd_walk] at h1; exact h1.symm
  have hd0 : d.fst = v := hget 0 (by omega)
  have hd1 : (RM.facePerm d).fst = v₂ := by simpa using hget 1 (by omega)
  have hd2 : ((RM.facePerm ^ 2) d).fst = w' := hget 2 (by omega)
  have hd3 : ((RM.facePerm ^ 3) d).fst = v₁ := hget 3 (by omega)
  let dv1 : M.Dart := ⟨(v, v₁), hv1⟩
  let dv2 : M.Dart := ⟨(v, v₂), hv2⟩
  let dv3 : M.Dart := ⟨(v, v₃), hv3⟩
  have hd_eq : d = dv2 := Dart.ext _ _ (Prod.ext hd0 ((RM.fst_facePerm d).symm.trans hd1))
  have hfp1 : RM.facePerm d = ⟨(v₂, w'), hw2⟩ := Dart.ext _ _ (Prod.ext hd1
    ((RM.fst_facePerm (RM.facePerm d)).symm.trans
      (by rw [← Equiv.Perm.mul_apply, ← pow_two]; exact hd2)))
  have hfp2 : (RM.facePerm ^ 2) d = ⟨(w', v₁), hw1.symm⟩ := Dart.ext _ _ (Prod.ext hd2
    ((RM.fst_facePerm ((RM.facePerm ^ 2) d)).symm.trans
      (by rw [← Equiv.Perm.mul_apply, ← pow_succ' RM.facePerm 2]; exact hd3)))
  have hpow4 : RM.facePerm ((RM.facePerm ^ 3) d) = d := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ' RM.facePerm 3, show (3 + 1 : ℕ) = 4 from rfl,
      ← hd_len, RM.pow_faceLen_facePerm hfin]
  have hfp3 : (RM.facePerm ^ 3) d = dv1.symm := Dart.ext _ _ (Prod.ext hd3
    ((RM.fst_facePerm ((RM.facePerm ^ 3) d)).symm.trans (hpow4.symm ▸ hd0)))
  have hrot_v1v2 : RM.rot dv1 = dv2 := by
    have h := hpow4; rw [hfp3, hd_eq] at h; exact h
  have hrot_v1w : RM.rot ⟨(v₁, w'), hw1⟩ = ⟨(v₁, v), hv1.symm⟩ := by
    have h : RM.facePerm ((RM.facePerm ^ 2) d) = (RM.facePerm ^ 3) d := by
      rw [pow_succ' RM.facePerm 2, Equiv.Perm.mul_apply]
    rw [hfp2, hfp3] at h; exact h
  have hrot_v2v : RM.rot ⟨(v₂, v), hv2.symm⟩ = ⟨(v₂, w'), hw2⟩ := by
    have h := hfp1; rw [hd_eq] at h; exact h
  have hrot_wv2 : RM.rot ⟨(w', v₂), hw2.symm⟩ = ⟨(w', v₁), hw1.symm⟩ := by
    have h : RM.facePerm (RM.facePerm d) = (RM.facePerm ^ 2) d := by
      rw [pow_two, Equiv.Perm.mul_apply]
    rw [hfp1, hfp2] at h; exact h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5
  rcases hnd5 with ⟨_, ⟨hv12, hv13, _⟩, ⟨hv23, _⟩, _, _⟩
  have hrot_v2v3 : RM.rot dv2 = dv3 := by
    have hfst : (RM.rot dv2).fst = v := RM.fst_rot dv2
    rcases hnb (hfst ▸ (RM.rot dv2).adj) with hs1 | hs2 | hs3
    · have h21 : RM.rot dv2 = dv1 := Dart.ext _ _ (Prod.ext hfst hs1)
      obtain ⟨k, hk⟩ := (RM.sameCycle_of_fst_eq (d₁ := dv1) (d₂ := dv3) rfl).exists_nat_pow_eq
      have h12 : ∀ m : ℕ, (RM.rot ^ m) dv1 = dv1 ∨ (RM.rot ^ m) dv1 = dv2 := fun m ↦ by
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact ih.elim (fun h ↦ Or.inr (by rw [h]; exact hrot_v1v2))
            (fun h ↦ Or.inl (by rw [h]; exact h21))
      rcases h12 k with h | h <;> rw [h] at hk
      · exact (hv13 (congrArg (fun z : M.Dart ↦ z.snd) hk)).elim
      · exact (hv23 (congrArg (fun z : M.Dart ↦ z.snd) hk)).elim
    · exact (hv12 (congrArg (fun z : M.Dart ↦ z.snd) (RM.rot.injective
        (hrot_v1v2.trans (Dart.ext _ _ (Prod.ext hfst hs2)).symm)))).elim
    · exact Dart.ext _ _ (Prod.ext hfst (Set.mem_singleton_iff.mp hs3))
  have hrot_v3v1 : RM.rot dv3 = dv1 := by
    have hfst : (RM.rot dv3).fst = v := RM.fst_rot dv3
    rcases hnb (hfst ▸ (RM.rot dv3).adj) with hs1 | hs2 | hs3
    · exact Dart.ext _ _ (Prod.ext hfst hs1)
    · exact (hv13 (congrArg (fun z : M.Dart ↦ z.snd) (RM.rot.injective
        (hrot_v1v2.trans (Dart.ext _ _ (Prod.ext hfst hs2)).symm)))).elim
    · exact (hv23 (congrArg (fun z : M.Dart ↦ z.snd) (RM.rot.injective
        (hrot_v2v3.trans
          (Dart.ext _ _ (Prod.ext hfst (Set.mem_singleton_iff.mp hs3))).symm)))).elim
  exact ⟨hrot_v1v2, hrot_v2v3, hrot_v3v1, hrot_v1w, hrot_v2v, hrot_wv2⟩

private lemma rev_fourFace_walk [Finite U] {M : SimpleGraph U} (RM : M.RotationScheme)
    {v v₁ v₂ v₃ w' : U} {d : M.Dart} (hnd5 : [v, v₁, v₂, v₃, w'].Nodup)
    (hv1 : M.Adj v v₁) (hv2 : M.Adj v v₂) (hv3 : M.Adj v v₃)
    (hw1 : M.Adj v₁ w') (hw2 : M.Adj v₂ w') (hnb : M.neighborSet v ⊆ {v₁, v₂, v₃})
    (hd_fst : d.fst = v) (hd_len : RM.faceLen d = 4) (hd_walk : RM.faceWalk d = [v, v₂, w', v₁]) :
    let d' : M.Dart := ⟨(v, v₁), hv1⟩
    RM.rev.faceLen d' = 4 ∧ RM.rev.faceWalk d' = [v, v₁, w', v₂] := by
  have _ : Finite M.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  obtain ⟨hr12, _, _, hr_v1w, hr_v2v, hr_wv2⟩ :=
    fourFace_corner_rotations RM hnd5 hv1 hv2 hv3 hw1 hw2 hnb hd_fst hd_len hd_walk
  intro d'
  have hrev_fp : ∀ g : M.Dart, RM.rev.facePerm g = RM.rot.symm g.symm := fun g ↦ by
    change RM.rev.rot g.symm = _; rw [RM.rev_rot]; rfl
  have hf1 : RM.rev.facePerm d' = ⟨(v₁, w'), hw1⟩ := by
    rw [hrev_fp]; exact RM.rot.symm_apply_eq.mpr hr_v1w.symm
  have hf2 : (RM.rev.facePerm ^ 2) d' = ⟨(w', v₂), hw2.symm⟩ := by
    rw [pow_two, Equiv.Perm.mul_apply, hf1, hrev_fp]
    exact RM.rot.symm_apply_eq.mpr hr_wv2.symm
  have hf3 : (RM.rev.facePerm ^ 3) d' = ⟨(v₂, v), hv2.symm⟩ := by
    rw [show (3 : ℕ) = 2 + 1 by omega, pow_succ', Equiv.Perm.mul_apply, hf2, hrev_fp]
    exact RM.rot.symm_apply_eq.mpr hr_v2v.symm
  have hf4 : (RM.rev.facePerm ^ 4) d' = d' := by
    rw [show (4 : ℕ) = 3 + 1 by omega, pow_succ', Equiv.Perm.mul_apply, hf3, hrev_fp]
    exact RM.rot.symm_apply_eq.mpr hr12.symm
  have hfin := RM.rev.hasFiniteFace_of_finite d'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5
  rcases hnd5 with ⟨⟨hv_v1, hv_v2, _, hv_w⟩, _, _, _⟩
  have hflen : RM.rev.faceLen d' = 4 := by
    rcases lt_trichotomy (RM.rev.faceLen d') 4 with hlt | heq | hgt
    · exfalso
      have hpos := RM.rev.faceLen_pos hfin
      have hpow := RM.rev.pow_faceLen_facePerm hfin
      rcases (show RM.rev.faceLen d' = 1 ∨ RM.rev.faceLen d' = 2 ∨ RM.rev.faceLen d' = 3 by omega)
          with h1 | h2 | h3
      · rw [h1, pow_one, hf1] at hpow; exact hv_v1 (congrArg (fun z : M.Dart ↦ z.fst) hpow).symm
      · rw [h2, hf2] at hpow; exact hv_w (congrArg (fun z : M.Dart ↦ z.fst) hpow).symm
      · rw [h3, hf3] at hpow; exact hv_v2 (congrArg (fun z : M.Dart ↦ z.fst) hpow).symm
    · exact heq
    · exact (RM.rev.pow_ne_self_of_lt_faceLen hfin (by omega) hgt hf4).elim
  refine ⟨hflen, List.ext_getElem (by simp [RM.rev.length_faceWalk, hflen]) fun i hi1 _ ↦ ?_⟩
  rw [RM.rev.getElem_faceWalk d' hi1]
  have hi4 : i < 4 := by rw [RM.rev.length_faceWalk, hflen] at hi1; exact hi1
  interval_cases i
  · rfl
  · rw [pow_one, hf1]; rfl
  · rw [hf2]; rfl
  · rw [hf3]; rfl

private lemma isJordanSeparatingSevenCycle_of_rev {M : SimpleGraph U} {RM : M.RotationScheme}
    {Q : List U} {χQ : M.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle RM.rev Q χQ) :
    IsJordanSeparatingSevenCycle RM Q (fun g ↦ !χQ g.symm) := by
  rcases (isJordanSeparatingSevenCycle_iff RM.rev Q χQ).mp hJ with
    ⟨hcl, hnd, hlen, hχ, ⟨u, hu, du, hdu_fst, hdu_ne, hdu_col⟩,
      ⟨w, hw, dw, hdw_fst, hdw_ne, hdw_col⟩⟩
  rw [isJordanSeparatingSevenCycle_iff]
  refine ⟨hcl, hnd, hlen, ⟨fun g ↦ ?_, fun g hg ↦ ?_, fun g hg ↦ ?_, fun g hg ↦ ?_⟩,
    ⟨w, hw, dw, hdw_fst, hdw_ne, by simp [hχ.2.1 dw hdw_ne, hdw_col]⟩,
    ⟨u, hu, du, hdu_fst, hdu_ne, by simp [hχ.2.1 du hdu_ne, hdu_col]⟩⟩
  · have hfp : RM.rev.facePerm (RM.facePerm g).symm = g.symm := by
      change RM.rev.rot ((RM.rot g.symm).symm.symm) = g.symm
      rw [Dart.symm_symm, RM.rev_rot]; exact RM.rot.symm_apply_apply g.symm
    exact congrArg Bool.not (hfp ▸ (hχ.1 (RM.facePerm g).symm).symm)
  · simp [hχ.2.1 g hg]
  · simp [hχ.2.2.1 g hg]
  · dsimp only
    rw [hχ.eq_false_of_bwd (d := g.symm) (by simpa using hg)]; rfl

/-- **Unified `7`-cycle separation across an incident `4`-face**: if `v` is a `3`-vertex with
incident `4`-face `[v, v₂, w', v₁]`, $d_M(v_1) \ge 3$, and `Q = [v, v₃, u₁, u₂, u₃, w', v₁]` is a
simple `7`-cycle in `(M, RM)`, then `Q` is Jordan-separating in `(M, RM)`. -/
theorem exists_isJordanSeparatingSevenCycle_of_fourFace [Finite U] {M : SimpleGraph U}
    {RM : M.RotationScheme} (hPM : IsPlanarMap RM) (hoddM : NoShortOddCycles M)
    {v v₁ v₂ v₃ w' u₁ u₂ u₃ : U} {d : M.Dart}
    (hnd5 : [v, v₁, v₂, v₃, w'].Nodup)
    (hv1 : M.Adj v v₁) (hv2 : M.Adj v v₂) (hv3 : M.Adj v v₃)
    (hw1 : M.Adj v₁ w') (hw2 : M.Adj v₂ w')
    (hnb : M.neighborSet v ⊆ {v₁, v₂, v₃})
    (hd_fst : d.fst = v) (hd_len : RM.faceLen d = 4)
    (hd_walk : RM.faceWalk d = [v, v₂, w', v₁])
    (hdeg_v1 : 3 ≤ (M.neighborSet v₁).ncard)
    (hclQ : M.IsClosedSeqWalk [v, v₃, u₁, u₂, u₃, w', v₁])
    (hndQ : [v, v₃, u₁, u₂, u₃, w', v₁].Nodup) :
    ∃ χQ : M.Dart → Bool, IsJordanSeparatingSevenCycle RM [v, v₃, u₁, u₂, u₃, w', v₁] χQ := by
  let Q := [v, v₃, u₁, u₂, u₃, w', v₁]
  obtain ⟨hr12, _, _, hr_v1w, _, _⟩ :=
    fourFace_corner_rotations RM hnd5 hv1 hv2 hv3 hw1 hw2 hnb hd_fst hd_len hd_walk
  obtain ⟨χQ, hχQ⟩ := hPM.exists_cycle_side hclQ hndQ (by simp)
  refine ⟨χQ, (isJordanSeparatingSevenCycle_iff RM Q χQ).mpr ⟨hclQ, hndQ, rfl, hχQ, ?_, ?_⟩⟩
  · -- `v₂ ∉ Q` lies on the `true`-side via `⟨(v, v₂), hv2⟩`
    let df_v : M.Dart := ⟨(v, v₃), hv3⟩
    let db_v : M.Dart := ⟨(v, v₁), hv1⟩
    let dv2 : M.Dart := ⟨(v, v₂), hv2⟩
    have hpf_v : df_v.toProd ∈ cycleOrderedPairs Q := ⟨0, by simp [Q], rfl⟩
    have hpb_v : db_v.symm.toProd ∈ cycleOrderedPairs Q := ⟨6, by simp [Q], by simp [Q, db_v]⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5
    rcases hnd5 with ⟨_, ⟨hv12, _⟩, ⟨hv23, _⟩, _, _⟩
    have hdv2_ne : dv2.edge ∉ cycleEdgeSet Q := fun hce ↦
      (dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd (d_bwd := db_v) (d_fwd := df_v) (d := dv2)
        hndQ rfl rfl hpf_v hpb_v hce).elim
        (fun h ↦ hv23 (congrArg (fun z : M.Dart ↦ z.snd) h))
        (fun h ↦ hv12 (congrArg (fun z : M.Dart ↦ z.snd) h).symm)
    have hv2_notQ : v₂ ∉ Q := fun hm ↦ hdv2_ne
      (sevenCycle_no_chord_of_noShortOddCycles hoddM hclQ hndQ rfl
        (show v ∈ Q by simp [Q]) hm hv2)
    obtain ⟨k₁, _, _, _, hk1_eq, _, hcol1, _, _, _, _⟩ :=
      hχQ.rot_arc_colors (d_bwd := db_v) (d_fwd := df_v) hndQ (by simp) rfl hpf_v hpb_v
    have hk1_gt : 1 < k₁ := by
      by_contra hle
      have h1 : k₁ = 1 := by omega
      rw [h1, pow_one, hr12] at hk1_eq
      exact hv23 (congrArg (fun z : M.Dart ↦ z.snd) hk1_eq)
    have hcol_dv2 : χQ dv2 = true := by
      have h := hcol1 1 le_rfl (by omega)
      rwa [pow_one, hr12] at h
    exact ⟨v₂, hv2_notQ, dv2.symm, rfl, by rw [dv2.edge_symm]; exact hdv2_ne,
      (hχQ.2.1 dv2 hdv2_ne).trans hcol_dv2⟩
  · -- A third neighbor `y ∉ {v, w'}` of `v₁` lies outside `Q` on the `false`-side
    have hvw_le : ({v, w'} : Set U).ncard ≤ 2 :=
      (Set.ncard_insert_le v {w'}).trans (by rw [Set.ncard_singleton])
    have hpos : 0 < (M.neighborSet v₁ \ {v, w'}).ncard := by
      have hle := Set.ncard_le_ncard_sdiff_add_ncard (M.neighborSet v₁) {v, w'} (Set.toFinite _)
      omega
    obtain ⟨y, hy_adj, hy_not⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_not
    let df_1 : M.Dart := ⟨(v₁, v), hv1.symm⟩
    let db_1 : M.Dart := ⟨(v₁, w'), hw1⟩
    let dy : M.Dart := ⟨(v₁, y), hy_adj⟩
    have hpf_1 : df_1.toProd ∈ cycleOrderedPairs Q := ⟨6, by simp [Q], by simp [Q, df_1]⟩
    have hpb_1 : db_1.symm.toProd ∈ cycleOrderedPairs Q := ⟨5, by simp [Q], rfl⟩
    have hdy_ne : dy.edge ∉ cycleEdgeSet Q := fun hce ↦
      (dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd (d_bwd := db_1) (d_fwd := df_1) (d := dy)
        hndQ rfl rfl hpf_1 hpb_1 hce).elim
        (fun h ↦ hy_not.1 (congrArg (fun z : M.Dart ↦ z.snd) h))
        (fun h ↦ hy_not.2 (congrArg (fun z : M.Dart ↦ z.snd) h))
    have hy_notQ : y ∉ Q := fun hm ↦ hdy_ne
      (sevenCycle_no_chord_of_noShortOddCycles hoddM hclQ hndQ rfl
        (show v₁ ∈ Q by simp [Q]) hm hy_adj)
    obtain ⟨k₁, _, _, _, _, _, _, hcol2, hmid1, _, hcov⟩ :=
      hχQ.rot_arc_colors (d_bwd := db_1) (d_fwd := df_1) hndQ (by simp) rfl hpf_1 hpb_1
    have hk1_one : k₁ = 1 := by
      by_contra hne1
      exact (hmid1 1 le_rfl (by omega)).2 (by rw [pow_one]; exact hr_v1w)
    have hcol_dy : χQ dy = false := by
      rcases hcov dy rfl with ⟨m, _, hmle, hmeq⟩ | ⟨m, hm1, hmle, hmeq⟩
      · rw [show m = 1 by omega, pow_one, hr_v1w] at hmeq
        exact (hy_not.1 (congrArg (fun z : M.Dart ↦ z.snd) hmeq.symm)).elim
      · rw [← hmeq]; exact hcol2 m hm1 hmle
    exact ⟨y, hy_notQ, dy.symm, rfl, by rw [dy.edge_symm]; exact hdy_ne,
      (hχQ.2.1 dy hdy_ne).trans hcol_dy⟩

end FourFaceAndUnifiedSeparation

section ContractionFivePathExtractor

variable {V : Type*}

private lemma nodup_rotate5 {α : Type*} {a b c d e : α} (h : [a, b, c, d, e].Nodup) :
    [b, c, d, e, a].Nodup :=
  (List.perm_append_comm (l₁ := [a]) (l₂ := [b, c, d, e])).nodup_iff.mp h

private lemma nodup_eight_contract {α : Type*} {v v₁ v₂ v₃ w' x₁ x₂ x₃ : α}
    (hnd5 : [v, v₁, v₂, v₃, w'].Nodup) (hnd4 : [v₃, x₁, x₂, x₃].Nodup)
    (hout : ∀ u ∈ [v₃, x₁, x₂, x₃], u ≠ v ∧ u ≠ w')
    (hv1 : v₁ ∉ [x₁, x₂, x₃]) (hv2 : v₂ ∉ [x₁, x₂, x₃]) :
    [v, v₃, x₁, x₂, x₃, w', v₁, v₂].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_false_eq_true, List.nodup_nil, and_true, not_or] at hnd5 hnd4 hv1 hv2 ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  refine ⟨⟨Ne.symm hout.1.1, Ne.symm hout.2.1.1, Ne.symm hout.2.2.1.1, Ne.symm hout.2.2.2.1,
      hnd5.1.2.2.2, hnd5.1.1, hnd5.1.2.1⟩,
    ⟨hnd4.1.1, hnd4.1.2.1, hnd4.1.2.2, hnd5.2.2.2, Ne.symm hnd5.2.1.2.1,
      Ne.symm hnd5.2.2.1.1⟩,
    ⟨hnd4.2.1.1, hnd4.2.1.2, hout.2.1.2, Ne.symm hv1.1, Ne.symm hv2.1⟩,
    ⟨hnd4.2.2, hout.2.2.1.2, Ne.symm hv1.2.1, Ne.symm hv2.2.1⟩,
    ⟨hout.2.2.2.2, Ne.symm hv1.2.2, Ne.symm hv2.2.2⟩,
    ⟨Ne.symm hnd5.2.1.2.2, Ne.symm hnd5.2.2.1.2⟩, hnd5.2.1.1⟩

private lemma extract_fivePath_of_not_noFiveCycle_contractEdge {G : SimpleGraph V}
    (hodd : NoShortOddCycles G) {v v₁ v₂ v₃ w' : V} (hnd5 : [v, v₁, v₂, v₃, w'].Nodup)
    (hv1 : G.Adj v v₁) (hv2 : G.Adj v v₂) (hv3 : G.Adj v v₃)
    (hw1 : G.Adj v₁ w') (hw2 : G.Adj v₂ w') (hnb : G.neighborSet v ⊆ {v₁, v₂, v₃})
    (hnot5 : ¬ NoFiveCycle (G.contractEdge s(v, w'))) :
    ∃ x₁ x₂ x₃ : V,
      G.Adj v₃ x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ w' ∧
      [v, v₃, x₁, x₂, x₃, w', v₁, v₂].Nodup := by
  rw [noFiveCycle_iff_not_exists_vertices, Classical.not_not] at hnot5
  obtain ⟨c₀, c₁, c₂, c₃, c₄, hnd_c, h01, h12, h23, h34, h40⟩ := hnot5
  let π := contractProj s(v, w')
  let cstar : Quotient (edgeSetoid s(v, w')) := π v
  have hπ_w' : π w' = cstar := contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  have hπ_eq_c0 : ∀ z : V, π z = cstar ↔ z = v ∨ z = w' := fun z ↦ by
    rw [contractProj_eq_iff, Sym2.eq_iff]
    refine ⟨by rintro (rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp, ?_⟩
    rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hrep_out : ∀ {c : Quotient (edgeSetoid s(v, w'))}, c ≠ cstar →
      ∃ z : V, z ≠ v ∧ z ≠ w' ∧ π z = c := fun {c} hc ↦ by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    exact ⟨z, fun h ↦ hc (by subst h; rfl), fun h ↦ hc (by subst h; exact hπ_w'), rfl⟩
  have hlift : ∀ {a x : V}, x ≠ v → x ≠ w' → π a = π x → a = x := fun hxv hxw ha ↦ by
    rcases contractProj_eq_iff.mp ha with h | hp
    · exact h
    · rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  have hadj_out : ∀ {x y : V}, x ≠ v → x ≠ w' → y ≠ v → y ≠ w' →
      (G.contractEdge s(v, w')).Adj (π x) (π y) → G.Adj x y := fun hxv hxw hyv hyw hadj ↦ by
    obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
    rwa [← hlift hxv hxw ha, ← hlift hyv hyw hb]
  have hadj_c0 : ∀ {x : V}, x ≠ v → x ≠ w' →
      (G.contractEdge s(v, w')).Adj cstar (π x) → G.Adj v x ∨ G.Adj w' x :=
    fun hxv hxw hadj ↦ by
      obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
      obtain rfl := hlift hxv hxw hb
      exact ((hπ_eq_c0 a).mp ha).imp (fun h ↦ by subst h; exact hab)
        (fun h ↦ by subst h; exact hab)
  have h3G : NoThreeCycle G := ((noShortOddCycles_iff G).mp hodd).1
  have hno5G := (noFiveCycle_iff_not_exists_vertices G).mp ((noShortOddCycles_iff G).mp hodd).2
  have hex_rot : ∃ a₁ a₂ a₃ a₄ : Quotient (edgeSetoid s(v, w')),
      [cstar, a₁, a₂, a₃, a₄].Nodup ∧
      (G.contractEdge s(v, w')).Adj cstar a₁ ∧ (G.contractEdge s(v, w')).Adj a₁ a₂ ∧
      (G.contractEdge s(v, w')).Adj a₂ a₃ ∧ (G.contractEdge s(v, w')).Adj a₃ a₄ ∧
      (G.contractEdge s(v, w')).Adj a₄ cstar := by
    by_cases hc0 : c₀ = cstar
    · exact ⟨c₁, c₂, c₃, c₄, hc0 ▸ hnd_c, hc0 ▸ h01, h12, h23, h34, hc0 ▸ h40⟩
    · have hnd1 := nodup_rotate5 hnd_c
      by_cases hc1 : c₁ = cstar
      · exact ⟨c₂, c₃, c₄, c₀, hc1 ▸ hnd1, hc1 ▸ h12, h23, h34, h40, hc1 ▸ h01⟩
      · have hnd2 := nodup_rotate5 hnd1
        by_cases hc2 : c₂ = cstar
        · exact ⟨c₃, c₄, c₀, c₁, hc2 ▸ hnd2, hc2 ▸ h23, h34, h40, h01, hc2 ▸ h12⟩
        · have hnd3 := nodup_rotate5 hnd2
          by_cases hc3 : c₃ = cstar
          · exact ⟨c₄, c₀, c₁, c₂, hc3 ▸ hnd3, hc3 ▸ h34, h40, h01, h12, hc3 ▸ h23⟩
          · have hnd4 := nodup_rotate5 hnd3
            by_cases hc4 : c₄ = cstar
            · exact ⟨c₀, c₁, c₂, c₃, hc4 ▸ hnd4, hc4 ▸ h40, h01, h12, h23, hc4 ▸ h34⟩
            · exfalso
              obtain ⟨y₀, hy0v, hy0w, rfl⟩ := hrep_out hc0
              obtain ⟨y₁, hy1v, hy1w, rfl⟩ := hrep_out hc1
              obtain ⟨y₂, hy2v, hy2w, rfl⟩ := hrep_out hc2
              obtain ⟨y₃, hy3v, hy3w, rfl⟩ := hrep_out hc3
              obtain ⟨y₄, hy4v, hy4w, rfl⟩ := hrep_out hc4
              exact hno5G ⟨y₀, y₁, y₂, y₃, y₄, List.Nodup.of_map π hnd_c,
                hadj_out hy0v hy0w hy1v hy1w h01, hadj_out hy1v hy1w hy2v hy2w h12,
                hadj_out hy2v hy2w hy3v hy3w h23, hadj_out hy3v hy3w hy4v hy4w h34,
                hadj_out hy4v hy4w hy0v hy0w h40⟩
  obtain ⟨a₁, a₂, a₃, a₄, hnda, ha01, ha12, ha23, ha34, ha40⟩ := hex_rot
  have hnda' := hnda
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnda'
  rcases hnda' with ⟨⟨ha1_ne, ha2_ne, ha3_ne, ha4_ne⟩, _⟩
  obtain ⟨z₁, hz1v, hz1w, rfl⟩ := hrep_out (Ne.symm ha1_ne)
  obtain ⟨z₂, hz2v, hz2w, rfl⟩ := hrep_out (Ne.symm ha2_ne)
  obtain ⟨z₃, hz3v, hz3w, rfl⟩ := hrep_out (Ne.symm ha3_ne)
  obtain ⟨z₄, hz4v, hz4w, rfl⟩ := hrep_out (Ne.symm ha4_ne)
  have hnd_z : [z₁, z₂, z₃, z₄].Nodup := List.Nodup.of_map π hnda.tail
  have hz12 : G.Adj z₁ z₂ := hadj_out hz1v hz1w hz2v hz2w ha12
  have hz23 : G.Adj z₂ z₃ := hadj_out hz2v hz2w hz3v hz3w ha23
  have hz34 : G.Adj z₃ z₄ := hadj_out hz3v hz3w hz4v hz4w ha34
  have hex_dir : ∃ z₀ x₁ x₂ x₃ : V,
      [z₀, x₁, x₂, x₃].Nodup ∧
      (∀ u ∈ [z₀, x₁, x₂, x₃], u ≠ v ∧ u ≠ w') ∧
      G.Adj v z₀ ∧ G.Adj z₀ x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ w' := by
    have hv_not : v ∉ [z₁, z₂, z₃, z₄] := by simp [hz1v.symm, hz2v.symm, hz3v.symm, hz4v.symm]
    have hw_not : w' ∉ [z₁, z₂, z₃, z₄] := by simp [hz1w.symm, hz2w.symm, hz3w.symm, hz4w.symm]
    rcases hadj_c0 hz1v hz1w ha01 with hv1' | hw1' <;>
        rcases hadj_c0 hz4v hz4w ha40.symm with hv4' | hw4'
    · exact (hno5G ⟨v, z₁, z₂, z₃, z₄, List.nodup_cons.mpr ⟨hv_not, hnd_z⟩,
        hv1', hz12, hz23, hz34, hv4'.symm⟩).elim
    · exact ⟨z₁, z₂, z₃, z₄, hnd_z,
        by simp [hz1v, hz1w, hz2v, hz2w, hz3v, hz3w, hz4v, hz4w],
        hv1', hz12, hz23, hz34, hw4'.symm⟩
    · exact ⟨z₄, z₃, z₂, z₁, by simpa using List.nodup_reverse.mpr hnd_z,
        by simp [hz1v, hz1w, hz2v, hz2w, hz3v, hz3w, hz4v, hz4w],
        hv4', hz34.symm, hz23.symm, hz12.symm, hw1'.symm⟩
    · exact (hno5G ⟨w', z₁, z₂, z₃, z₄, List.nodup_cons.mpr ⟨hw_not, hnd_z⟩,
        hw1', hz12, hz23, hz34, hw4'.symm⟩).elim
  obtain ⟨z₀, x₁, x₂, x₃, hnd_x, hout_x, hvz0, hz0x1, hx12, hx23, hx3w⟩ := hex_dir
  have hz0_eq : z₀ = v₃ := by
    rcases hnb hvz0 with h1 | h2 | h3
    · exfalso
      have hw_not : w' ∉ [z₀, x₁, x₂, x₃] := fun hm ↦ (hout_x w' hm).2 rfl
      exact hno5G ⟨w', z₀, x₁, x₂, x₃, List.nodup_cons.mpr ⟨hw_not, hnd_x⟩,
        (h1 ▸ hw1).symm, hz0x1, hx12, hx23, hx3w⟩
    · exfalso
      have hw_not : w' ∉ [z₀, x₁, x₂, x₃] := fun hm ↦ (hout_x w' hm).2 rfl
      exact hno5G ⟨w', z₀, x₁, x₂, x₃, List.nodup_cons.mpr ⟨hw_not, hnd_x⟩,
        (h2 ▸ hw2).symm, hz0x1, hx12, hx23, hx3w⟩
    · exact h3
  rw [hz0_eq] at hnd_x hout_x hz0x1
  have hnot_mem_x : ∀ {u : V}, G.Adj v u → G.Adj u w' → u ∉ [x₁, x₂, x₃] := by
    intro u hvu huw hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact h3G.not_adj_of_adj hv3 hz0x1 hvu
    · exact h3G.not_adj_of_adj hx23 hx3w huw
    · have hv_not : v ∉ [v₃, x₁, x₂, u] := fun hm' ↦ (hout_x v hm').1 rfl
      exact hno5G ⟨v, v₃, x₁, x₂, u, List.nodup_cons.mpr ⟨hv_not, hnd_x⟩,
        hv3, hz0x1, hx12, hx23, hvu.symm⟩
  exact ⟨x₁, x₂, x₃, hz0x1, hx12, hx23, hx3w,
    nodup_eight_contract hnd5 hnd_x hout_x (hnot_mem_x hv1 hw1) (hnot_mem_x hv2 hw2)⟩

/-- **$C_5$-freeness of `G.contractEdge s(v, w')` without Jordan-separating `7`-cycles**
(`main7.tex` lines 526–540). -/
theorem noFiveCycle_contractEdge_of_no_jordanSeparatingSevenCycle [Finite V] [Nonempty V]
    {G : SimpleGraph V} {R : G.RotationScheme}
    (hP : IsPlanarMap R) (hodd : NoShortOddCycles G) (hmin : 3 ≤ minDeg G)
    (hnosep : ¬ ∃ (C : List V) (χ : G.Dart → Bool), IsJordanSeparatingSevenCycle R C χ)
    {v v₃ v₁ v₂ w' : V} {d : G.Dart}
    (hnd5 : [v, v₁, v₂, v₃, w'].Nodup)
    (hv1 : G.Adj v v₁) (hv2 : G.Adj v v₂) (hv3 : G.Adj v v₃)
    (hw1 : G.Adj v₁ w') (hw2 : G.Adj v₂ w')
    (hnb : G.neighborSet v ⊆ {v₁, v₂, v₃})
    (hd_fst : d.fst = v) (hd_len : R.faceLen d = 4)
    (hd_walk : R.faceWalk d = [v, v₂, w', v₁]) :
    NoFiveCycle (G.contractEdge s(v, w')) := by
  by_contra hnot5
  obtain ⟨x₁, x₂, x₃, hx01, hx12, hx23, hx3w, hnd8⟩ :=
    extract_fivePath_of_not_noFiveCycle_contractEdge hodd hnd5 hv1 hv2 hv3 hw1 hw2 hnb hnot5
  have hndQ : [v, v₃, x₁, x₂, x₃, w', v₁].Nodup :=
    hnd8.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
      (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))))
  obtain ⟨χQ, hJQ⟩ := exists_isJordanSeparatingSevenCycle_of_fourFace hP hodd hnd5 hv1 hv2 hv3
    hw1 hw2 hnb hd_fst hd_len hd_walk ((le_minDeg_iff G 3).mp hmin v₁)
    (sevenCycle_isClosedSeqWalk hv3 hx01 hx12 hx23 hx3w hw1.symm hv1.symm) hndQ
  exact hnosep ⟨_, χQ, hJQ⟩

end ContractionFivePathExtractor

section InnermostCycleTransferAndSurgery

variable {V : Type*}

private lemma cin_adj_of_eq {G : SimpleGraph V} {A : Set V} {a b : A} {x y : V}
    (ha : a.1 = x) (hb : b.1 = y) (h : G.Adj x y) :
    (G.induce A).Adj a b := by
  change G.Adj a.1 b.1; rw [ha, hb]; exact h

private lemma getElem_eq_of_eq' {α : Type*} (L : List α) {i j : ℕ} {hi : i < L.length}
    {hj : j < L.length} (h : i = j) : L[i]'hi = L[j]'hj := by subst h; rfl

private def sevenCycleAt (C : List V) (hlen : C.length = 7) (k : ℕ) : V :=
  C[k % 7]'(by rw [hlen]; exact Nat.mod_lt k (by omega))

private lemma sevenCycleAt_mem (C : List V) (hlen : C.length = 7) (k : ℕ) :
    sevenCycleAt C hlen k ∈ C :=
  List.getElem_mem _

private lemma sevenCycleAt_per (C : List V) (hlen : C.length = 7) (k : ℕ) :
    sevenCycleAt C hlen (k + 7) = sevenCycleAt C hlen k := by
  simp [sevenCycleAt, Nat.add_mod_right]

private lemma sevenCycleAt_mod_eq (C : List V) (hlen : C.length = 7) {a b : ℕ}
    (h : a % 7 = b % 7) : sevenCycleAt C hlen a = sevenCycleAt C hlen b := by
  simp [sevenCycleAt, h]

private lemma sevenCycleAt_inj {C : List V} (hnd : C.Nodup) (hlen : C.length = 7)
    {a b : ℕ} (h : a % 7 ≠ b % 7) : sevenCycleAt C hlen a ≠ sevenCycleAt C hlen b :=
  fun heq ↦ h (by simpa [sevenCycleAt, hlen] using hnd.getElem_inj_iff.mp heq)

private lemma sevenCycleAt_adj {G : SimpleGraph V} {C : List V} (hcl : G.IsClosedSeqWalk C)
    (hnd : C.Nodup) (hlen : C.length = 7) (k : ℕ) :
    G.Adj (sevenCycleAt C hlen k) (sevenCycleAt C hlen (k + 1)) := by
  have hp : (sevenCycleAt C hlen k, sevenCycleAt C hlen (k + 1)) ∈ cycleOrderedPairs C :=
    ⟨k % 7, by rw [hlen]; exact Nat.mod_lt k (by omega),
      Prod.ext rfl (getElem_eq_of_eq' C
        (by rw [hlen, Nat.add_mod (k % 7) 1 7, Nat.mod_mod, ← Nat.add_mod]))⟩
  exact cycleEdgeSet_subset_edgeSet hcl hnd (by omega) ⟨_, hp, rfl⟩

private lemma sevenCycleAt_nodup5 {C : List V} (hnd : C.Nodup) (hlen : C.length = 7)
    {x : V} (hx : x ∉ C) (k : ℕ) :
    [x, sevenCycleAt C hlen k, sevenCycleAt C hlen (k + 1),
      sevenCycleAt C hlen (k + 2), sevenCycleAt C hlen (k + 3)].Nodup := by
  have hx_ne : ∀ m, x ≠ sevenCycleAt C hlen m := fun m h ↦ hx (h ▸ sevenCycleAt_mem C hlen m)
  have inj : ∀ {a b : ℕ}, a % 7 ≠ b % 7 → sevenCycleAt C hlen a ≠ sevenCycleAt C hlen b :=
    fun h ↦ sevenCycleAt_inj hnd hlen h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
    List.nodup_nil, and_true, not_or]
  exact ⟨⟨hx_ne _, hx_ne _, hx_ne _, hx_ne _⟩,
    ⟨inj (by omega), inj (by omega), inj (by omega)⟩,
    ⟨inj (by omega), inj (by omega)⟩, inj (by omega)⟩

private lemma sevenCycleAt_nodup6 {C : List V} (hnd : C.Nodup) (hlen : C.length = 7) (k : ℕ) :
    [sevenCycleAt C hlen k, sevenCycleAt C hlen (k + 1), sevenCycleAt C hlen (k + 2),
      sevenCycleAt C hlen (k + 3), sevenCycleAt C hlen (k + 4),
      sevenCycleAt C hlen (k + 5)].Nodup := by
  have inj : ∀ {a b : ℕ}, a % 7 ≠ b % 7 → sevenCycleAt C hlen a ≠ sevenCycleAt C hlen b :=
    fun h ↦ sevenCycleAt_inj hnd hlen h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
    List.nodup_nil, and_true, not_or]
  exact ⟨⟨inj (by omega), inj (by omega), inj (by omega), inj (by omega), inj (by omega)⟩,
    ⟨inj (by omega), inj (by omega), inj (by omega), inj (by omega)⟩,
    ⟨inj (by omega), inj (by omega), inj (by omega)⟩,
    ⟨inj (by omega), inj (by omega)⟩, inj (by omega)⟩

private lemma nodup_seven_replace4 {α : Type*} {a b c d e f g z : α}
    (hnd : [a, b, c, d, e, f, g].Nodup) (hz : z ∉ [a, b, c, d, e, f, g]) :
    [a, b, c, d, z, f, g].Nodup := by
  have hsub : List.Sublist [a, b, c, d, f, g] [a, b, c, d, e, f, g] :=
    .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.refl _)))))
  have hperm : List.Perm [a, b, c, d, z, f, g] (z :: [a, b, c, d, f, g]) := by
    simpa using List.perm_middle (a := z) (l₁ := [a, b, c, d]) (l₂ := [f, g])
  exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hm ↦ hz (hsub.mem hm), hnd.sublist hsub⟩)

private lemma nodup_seven_replace3 {α : Type*} {a b c d e f g z : α}
    (hnd : [a, b, c, d, e, f, g].Nodup) (hz : z ∉ [a, b, c, d, e, f, g]) :
    [a, b, c, z, e, f, g].Nodup := by
  have hsub : List.Sublist [a, b, c, e, f, g] [a, b, c, d, e, f, g] :=
    .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.refl _))))
  have hperm : List.Perm [a, b, c, z, e, f, g] (z :: [a, b, c, e, f, g]) := by
    simpa using List.perm_middle (a := z) (l₁ := [a, b, c]) (l₂ := [e, f, g])
  exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hm ↦ hz (hsub.mem hm), hnd.sublist hsub⟩)

private lemma nodup_seven_replace34 {α : Type*} {a b c d e f g q p : α}
    (hnd : [a, b, c, d, e, f, g].Nodup) (hnd4 : [c, q, p, f].Nodup)
    (ha : a ∉ [c, q, p, f]) (hb : b ∉ [c, q, p, f]) (hg : g ∉ [c, q, p, f]) :
    [a, b, c, q, p, f, g].Nodup := by
  have hnd3 : [a, b, g].Nodup :=
    hnd.sublist (.cons_cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _
      (.cons_cons _ .slnil)))))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
    List.nodup_nil, and_true, not_or] at hnd3
  have ha' : a ∉ [b, g, c, q, p, f] := fun hm ↦
    (List.mem_cons.mp hm).elim hnd3.1.1 fun hm' ↦ (List.mem_cons.mp hm').elim hnd3.1.2 ha
  have hb' : b ∉ [g, c, q, p, f] := fun hm ↦
    (List.mem_cons.mp hm).elim hnd3.2 hb
  have h1 : [a, b, g, c, q, p, f].Nodup :=
    List.nodup_cons.mpr ⟨ha', List.nodup_cons.mpr ⟨hb', List.nodup_cons.mpr ⟨hg, hnd4⟩⟩⟩
  have hperm : List.Perm [a, b, c, q, p, f, g] [a, b, g, c, q, p, f] :=
    .cons a (.cons b (by simpa using List.perm_append_comm (l₁ := [c, q, p, f]) (l₂ := [g])))
  exact hperm.nodup_iff.mpr h1

/-- **Goodness transfer from $C_{\mathrm{in}}$ to `G`**
(`main7.tex` lines 551–557): an interior good pair `(v_in, v₃_in)`
in $(C_{\mathrm{in}}, R_{\mathrm{in}}, f_0)$ off $V(f_0)$ transfers to `IsGoodNeighbor R ∅`. -/
theorem isGoodNeighbor_of_cin [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    (hP : IsPlanarMap R) (hodd : NoShortOddCycles G)
    {C : List V} {χ : G.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle R C χ)
    {v_in v₃_in : closedInteriorVertexSet C χ}
    (hv_not : v_in ∉ faceVertexSet (interiorRotationScheme hP C χ) (interiorOuterFace hP hJ))
    (hv3_not : v₃_in ∉ faceVertexSet (interiorRotationScheme hP C χ) (interiorOuterFace hP hJ))
    (hgood : IsGoodNeighbor (interiorRotationScheme hP C χ)
      (faceVertexSet (interiorRotationScheme hP C χ) (interiorOuterFace hP hJ)) v_in v₃_in) :
    IsGoodNeighbor R ∅ v_in.1 v₃_in.1 := by
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with ⟨_, _, _, hχ, _, _⟩
  let A := closedInteriorVertexSet C χ
  let Cin := G.induce A
  let R_in := interiorRotationScheme hP C χ
  let f₀ := interiorOuterFace hP hJ
  let T_in := faceVertexSet R_in f₀
  have hv_int : v_in.1 ∈ interiorVertexSet C χ :=
    mem_interiorVertexSet_of_not_mem_interiorOuterFace hP hodd hJ hv_not
  have hv3_int : v₃_in.1 ∈ interiorVertexSet C χ :=
    mem_interiorVertexSet_of_not_mem_interiorOuterFace hP hodd hJ hv3_not
  rcases (isGoodNeighbor_iff R_in T_in v_in v₃_in).mp hgood with
    ⟨hdeg_in, hv3_faces_in, hadj_in, hlev_in, hopp_len_in⟩
  rw [isGoodNeighbor_iff]
  refine ⟨(ncard_neighborSet_induce_closedInterior_eq hχ hv_int).symm.trans hdeg_in,
    ?_, hadj_in, ?_, ?_⟩
  · -- `HasThreeDistinctFaces R v_in.1`
    rw [hasThreeDistinctFaces_iff]
    intro d₁ d₂ hd1 hd2 hsc
    have hd1_adj : G.Adj v_in.1 d₁.snd := hd1 ▸ d₁.adj
    have hd2_adj : G.Adj v_in.1 d₂.snd := hd2 ▸ d₂.adj
    let d₁_in : Cin.Dart :=
      ⟨(v_in, ⟨d₁.snd, mem_closedInteriorVertexSet_of_adj hχ hv_int hd1_adj⟩), hd1_adj⟩
    let d₂_in : Cin.Dart :=
      ⟨(v_in, ⟨d₂.snd, mem_closedInteriorVertexSet_of_adj hχ hv_int hd2_adj⟩), hd2_adj⟩
    have hne_f0 : (⟦d₁_in⟧ : Face R_in) ≠ f₀ := fun hf ↦
      hv_not ((mem_faceVertexSet_iff R_in f₀ v_in).mpr ⟨d₁_in, hf, rfl⟩)
    have hsc_in : R_in.facePerm.SameCycle d₁_in d₂_in := by
      have hd1G : (⟨(d₁_in.fst.1, d₁_in.snd.1), d₁_in.adj⟩ : G.Dart) = d₁ :=
        Dart.ext _ _ (Prod.ext hd1.symm rfl)
      have hd2G : (⟨(d₂_in.fst.1, d₂_in.snd.1), d₂_in.adj⟩ : G.Dart) = d₂ :=
        Dart.ext _ _ (Prod.ext hd2.symm rfl)
      exact ((interiorRotationScheme_facePerm_of_ne_outerFace hP hodd hJ hne_f0).2.2.2 d₂_in).mpr
        (hd1G ▸ hd2G ▸ hsc)
    have heq_in := (hasThreeDistinctFaces_iff R_in v_in).mp hv3_faces_in d₁_in d₂_in rfl rfl hsc_in
    exact Dart.ext _ _ (Prod.ext (hd1.trans hd2.symm)
      (congrArg (fun z : Cin.Dart ↦ z.snd.1) heq_in))
  · -- `v₃_in.1 ∈ levelLeTwoSet G ∅`
    have hdeg_v3 := ncard_neighborSet_induce_closedInterior_eq hχ hv3_int
    rw [mem_levelLeTwoSet_iff] at hlev_in ⊢
    rcases hlev_in with h1 | h2
    · rw [mem_levelOneSet_iff] at h1
      exact Or.inl ((mem_levelOneSet_iff G ∅ v₃_in.1).mpr ⟨Set.notMem_empty _, hdeg_v3 ▸ h1.2⟩)
    · rw [mem_levelTwoSet_iff] at h2
      refine Or.inr ((mem_levelTwoSet_iff G ∅ v₃_in.1).mpr
        ⟨Set.notMem_empty _, fun h1G ↦ h2.2.1 ((mem_levelOneSet_iff Cin T_in v₃_in).mpr
          ⟨hv3_not, hdeg_v3.symm ▸ ((mem_levelOneSet_iff G ∅ v₃_in.1).mp h1G).2⟩), ?_⟩)
      let S_G := {u ∈ G.neighborSet v₃_in.1 | u ∉ levelOneSet G ∅}
      let S_in := {y ∈ Cin.neighborSet v₃_in | y ∉ levelOneSet Cin T_in}
      let φ : S_G → S_in := fun u ↦
        ⟨⟨u.1, mem_closedInteriorVertexSet_of_adj hχ hv3_int u.2.1⟩, u.2.1, fun hy1 ↦ by
          rw [mem_levelOneSet_iff] at hy1
          rcases (mem_closedInteriorVertexSet_iff C χ u.1).mp
              (mem_closedInteriorVertexSet_of_adj hχ hv3_int u.2.1) with huC | huI
          · exact hy1.1 (by
              change (⟨u.1, _⟩ : A) ∈ faceVertexSet R_in f₀
              rw [faceVertexSet_interiorOuterFace hP hodd hJ]; exact huC)
          · exact u.2.2 ((mem_levelOneSet_iff G ∅ u.1).mpr ⟨Set.notMem_empty _,
              (ncard_neighborSet_induce_closedInterior_eq hχ huI).symm.trans_le hy1.2⟩)⟩
      have hinj : Function.Injective φ := fun a b h ↦
        Subtype.ext (congrArg (fun z : S_in ↦ z.1.1) h)
      have hle_card := Nat.card_le_card_of_injective φ hinj
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle_card
      exact hle_card.trans h2.2.2
  · -- `faceLength R (oppositeFace R hadj_in) = 4`
    let d₀_in : Cin.Dart := ⟨(v_in, v₃_in), hadj_in⟩
    let d₀_G : G.Dart := ⟨(v_in.1, v₃_in.1), hadj_in⟩
    have hv_notC := ((mem_interiorVertexSet_iff C χ v_in.1).mp hv_int).1
    have hrot_lift : ∀ g_in : Cin.Dart, g_in.fst = v_in →
        ((R_in.rot g_in).fst.1, (R_in.rot g_in).snd.1) =
          (R.rot ⟨(g_in.fst.1, g_in.snd.1), g_in.adj⟩).toProd := fun g_in hg_fst ↦
      Prod.ext (by rw [R_in.fst_rot, R.fst_rot])
        (interiorRotationScheme_rot_of_not_fwd hP hodd hJ g_in fun hf ↦
          hv_notC (congrArg Subtype.val hg_fst ▸ (mem_of_mem_cycleEdgeSet ⟨_, hf, rfl⟩).1))
    let d₁_in := R_in.rot d₀_in
    let d₂_in := R_in.rot d₁_in
    have hd1_eq : (⟨(d₁_in.fst.1, d₁_in.snd.1), d₁_in.adj⟩ : G.Dart) = R.rot d₀_G :=
      Dart.ext _ _ (hrot_lift d₀_in rfl)
    have hd2_eq : (⟨(d₂_in.fst.1, d₂_in.snd.1), d₂_in.adj⟩ : G.Dart) = R.rot (R.rot d₀_G) :=
      Dart.ext _ _ ((hrot_lift d₁_in (R_in.fst_rot d₀_in)).trans
        (congrArg (fun d : G.Dart ↦ (R.rot d).toProd) hd1_eq))
    have hd2_fst : d₂_in.fst = v_in := (R_in.fst_rot d₁_in).trans (R_in.fst_rot d₀_in)
    have hne_f0 : (⟦d₂_in⟧ : Face R_in) ≠ f₀ := fun hf ↦
      hv_not ((mem_faceVertexSet_iff R_in f₀ v_in).mpr ⟨d₂_in, hf, hd2_fst⟩)
    have hflen := (interiorRotationScheme_facePerm_of_ne_outerFace hP hodd hJ hne_f0).2.1
    have hadj_G : G.Adj v_in.1 v₃_in.1 := hadj_in
    rw [oppositeFace_def R_in hadj_in, faceLength_mk] at hopp_len_in
    rw [oppositeFace_def R hadj_G, faceLength_mk, ← hd2_eq, ← hflen]
    exact hopp_len_in

private lemma lift_fourFace_to_cin [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    (hP : IsPlanarMap R) (hodd : NoShortOddCycles G)
    {C : List V} {χ : G.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle R C χ)
    {v_in v₃_in : closedInteriorVertexSet C χ}
    (hv_not : v_in ∉ faceVertexSet (interiorRotationScheme hP C χ) (interiorOuterFace hP hJ))
    {v₁ v₂ w' : V} {d : G.Dart}
    (hnd5 : [v_in.1, v₁, v₂, v₃_in.1, w'].Nodup)
    (hv1 : G.Adj v_in.1 v₁) (hv2 : G.Adj v_in.1 v₂)
    (hnb : G.neighborSet v_in.1 ⊆ {v₁, v₂, v₃_in.1})
    (hd_fst : d.fst = v_in.1) (hd_len : R.faceLen d = 4)
    (hd_walk : R.faceWalk d = [v_in.1, v₂, w', v₁]) :
    ∃ (v₁_in v₂_in w'_in : closedInteriorVertexSet C χ)
      (d_in : (G.induce (closedInteriorVertexSet C χ)).Dart),
      v₁_in.1 = v₁ ∧ v₂_in.1 = v₂ ∧ w'_in.1 = w' ∧
      [v_in, v₁_in, v₂_in, v₃_in, w'_in].Nodup ∧
      (G.induce (closedInteriorVertexSet C χ)).neighborSet v_in ⊆ {v₁_in, v₂_in, v₃_in} ∧
      d_in.fst = v_in ∧ (interiorRotationScheme hP C χ).faceLen d_in = 4 ∧
      (interiorRotationScheme hP C χ).faceWalk d_in = [v_in, v₂_in, w'_in, v₁_in] := by
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with ⟨_, _, _, hχ, _, _⟩
  let A := closedInteriorVertexSet C χ
  let Cin := G.induce A
  let R_in := interiorRotationScheme hP C χ
  let f₀ := interiorOuterFace hP hJ
  have hv_int := mem_interiorVertexSet_of_not_mem_interiorOuterFace hP hodd hJ hv_not
  let v₁_in : A := ⟨v₁, mem_closedInteriorVertexSet_of_adj hχ hv_int hv1⟩
  let v₂_in : A := ⟨v₂, mem_closedInteriorVertexSet_of_adj hχ hv_int hv2⟩
  have hd_adj : G.Adj v_in.1 d.snd := hd_fst ▸ d.adj
  let d_in : Cin.Dart :=
    ⟨(v_in, ⟨d.snd, mem_closedInteriorVertexSet_of_adj hχ hv_int hd_adj⟩), hd_adj⟩
  have hdG_eq : (⟨(d_in.fst.1, d_in.snd.1), d_in.adj⟩ : G.Dart) = d :=
    Dart.ext _ _ (Prod.ext hd_fst.symm rfl)
  have hne_f0 : (⟦d_in⟧ : Face R_in) ≠ f₀ := fun hf ↦
    hv_not ((mem_faceVertexSet_iff R_in f₀ v_in).mpr ⟨d_in, hf, rfl⟩)
  obtain ⟨_, hflen, hwalk_map, _⟩ :=
    interiorRotationScheme_facePerm_of_ne_outerFace hP hodd hJ hne_f0
  rw [hdG_eq, hd_len] at hflen
  rw [hdG_eq, hd_walk] at hwalk_map
  have hw'_mem : w' ∈ (R_in.faceWalk d_in).map Subtype.val := by rw [hwalk_map]; simp
  obtain ⟨w'_in, _, hw'_eq⟩ := List.mem_map.mp hw'_mem
  have hwalk_in : R_in.faceWalk d_in = [v_in, v₂_in, w'_in, v₁_in] :=
    (List.map_injective_iff.mpr Subtype.val_injective) (by simpa [hw'_eq] using hwalk_map)
  have hnd5_in : [v_in, v₁_in, v₂_in, v₃_in, w'_in].Nodup :=
    List.Nodup.of_map Subtype.val (by simpa [hw'_eq] using hnd5)
  have hnb_in : Cin.neighborSet v_in ⊆ {v₁_in, v₂_in, v₃_in} := fun y hy ↦ by
    rcases hnb hy with h1 | h2 | h3
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Or.inl (Subtype.ext h2))
    · exact Or.inr (Or.inr (Subtype.ext h3))
  exact ⟨v₁_in, v₂_in, w'_in, d_in, rfl, rfl, hw'_eq, hnd5_in, hnb_in, rfl, hflen, hwalk_in⟩

/-- **At most one `4`-face neighbor lies on `C`**
(`main7.tex` lines 558–563): for an innermost separating `7`-cycle
`(C, χ)`, `v₁` and `v₂` cannot both lie on `C`. -/
theorem not_both_fourFace_neighbors_mem_cycle [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hodd : NoShortOddCycles G)
    {C : List V} {χ : G.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle R C χ)
    (hnosep_in : ¬ ∃ (C' : List (closedInteriorVertexSet C χ))
        (χ' : (G.induce (closedInteriorVertexSet C χ)).Dart → Bool),
      IsJordanSeparatingSevenCycle (interiorRotationScheme hP C χ) C' χ')
    {v_in v₃_in : closedInteriorVertexSet C χ}
    (hv_not : v_in ∉ faceVertexSet (interiorRotationScheme hP C χ) (interiorOuterFace hP hJ))
    (hv3_not : v₃_in ∉ faceVertexSet (interiorRotationScheme hP C χ) (interiorOuterFace hP hJ))
    {v₁ v₂ w' : V} {d : G.Dart}
    (hnd5 : [v_in.1, v₁, v₂, v₃_in.1, w'].Nodup)
    (hv1 : G.Adj v_in.1 v₁) (hv2 : G.Adj v_in.1 v₂) (hv3 : G.Adj v_in.1 v₃_in.1)
    (hw1 : G.Adj v₁ w') (hw2 : G.Adj v₂ w')
    (hnb : G.neighborSet v_in.1 ⊆ {v₁, v₂, v₃_in.1})
    (hd_fst : d.fst = v_in.1) (hd_len : R.faceLen d = 4)
    (hd_walk : R.faceWalk d = [v_in.1, v₂, w', v₁]) :
    v₁ ∉ C ∨ v₂ ∉ C := by
  by_contra hboth
  have hv1C : v₁ ∈ C := Classical.not_not.mp fun h ↦ hboth (Or.inl h)
  have hv2C : v₂ ∈ C := Classical.not_not.mp fun h ↦ hboth (Or.inr h)
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with ⟨hcl, hnd, hlen, _, _, _⟩
  have hv_int := mem_interiorVertexSet_of_not_mem_interiorOuterFace hP hodd hJ hv_not
  have hv3_int := mem_interiorVertexSet_of_not_mem_interiorOuterFace hP hodd hJ hv3_not
  have hv_notC := ((mem_interiorVertexSet_iff C χ v_in.1).mp hv_int).1
  have hv3_notC := ((mem_interiorVertexSet_iff C χ v₃_in.1).mp hv3_int).1
  obtain ⟨v₁_in, v₂_in, w'_in, d_in, hv1_eq, hv2_eq, hw'_eq, hnd5_in, hnb_in,
      hdin_fst, hdin_len, hdin_walk⟩ :=
    lift_fourFace_to_cin hP hodd hJ hv_not hnd5 hv1 hv2 hnb hd_fst hd_len hd_walk
  let c := sevenCycleAt C hlen
  have hc_mem : ∀ k : ℕ, c k ∈ C := sevenCycleAt_mem C hlen
  have hc_per : ∀ k : ℕ, c (k + 7) = c k := sevenCycleAt_per C hlen
  have hc_mod : ∀ {a b : ℕ}, a % 7 = b % 7 → c a = c b := sevenCycleAt_mod_eq C hlen
  have hc_adj : ∀ k : ℕ, G.Adj (c k) (c (k + 1)) := sevenCycleAt_adj hcl hnd hlen
  have h3G : NoThreeCycle G := ((noShortOddCycles_iff G).mp hodd).1
  have hno5G := (noFiveCycle_iff_not_exists_vertices G).mp ((noShortOddCycles_iff G).mp hodd).2
  obtain ⟨i, hi, hci_eq⟩ := List.getElem_of_mem hv1C
  obtain ⟨j, hj, hcj_eq⟩ := List.getElem_of_mem hv2C
  have hci : c i = v₁ := by simp [c, sevenCycleAt, Nat.mod_eq_of_lt (hlen ▸ hi), hci_eq]
  have hcj : c j = v₂ := by simp [c, sevenCycleAt, Nat.mod_eq_of_lt (hlen ▸ hj), hcj_eq]
  have hlen3_false : ∀ k : ℕ, G.Adj v_in.1 (c k) → G.Adj v_in.1 (c (k + 3)) → False :=
    fun k hk0 hk3 ↦ hno5G ⟨v_in.1, c k, c (k + 1), c (k + 2), c (k + 3),
      sevenCycleAt_nodup5 hnd hlen hv_notC k, hk0, hc_adj k, hc_adj (k + 1), hc_adj (k + 2),
      hk3.symm⟩
  -- Extract the length-5 arc `v₂ — p₁ — p₂ — p₃ — p₄ — v₁` along `C`
  have hex_arc5 : ∃ p₁ p₂ p₃ p₄ : V,
      p₁ ∈ C ∧ p₂ ∈ C ∧ p₃ ∈ C ∧ p₄ ∈ C ∧
      [v₂, p₁, p₂, p₃, p₄, v₁].Nodup ∧
      G.Adj v₂ p₁ ∧ G.Adj p₁ p₂ ∧ G.Adj p₂ p₃ ∧ G.Adj p₃ p₄ ∧ G.Adj p₄ v₁ := by
    have hv12_ne : v₁ ≠ v₂ := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd5; exact hnd5.2.1.1
    rcases (show (j + 7 - i) % 7 = 0 ∨ (j + 7 - i) % 7 = 1 ∨ (j + 7 - i) % 7 = 2 ∨
        (j + 7 - i) % 7 = 3 ∨ (j + 7 - i) % 7 = 4 ∨ (j + 7 - i) % 7 = 5 ∨
        (j + 7 - i) % 7 = 6 by omega) with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · exact (hv12_ne (hci.symm.trans ((hc_mod (by omega)).trans hcj))).elim
    · have hadj12 : G.Adj v₁ v₂ := by
        rw [← hci, ← hcj, hc_mod (show j % 7 = (i + 1) % 7 by omega)]
        exact hc_adj i
      exact (h3G.not_adj_of_adj hv1 hadj12 hv2).elim
    · have hcj' : c (i + 2) = v₂ := (hc_mod (show (i + 2) % 7 = j % 7 by omega)).trans hcj
      have hc7 : c (i + 2 + 5) = v₁ := by
        rw [show i + 2 + 5 = i + 7 by omega, hc_per i, hci]
      have hnd6 : [c (i + 2), c (i + 2 + 1), c (i + 2 + 2), c (i + 2 + 3), c (i + 2 + 4),
          c (i + 2 + 5)].Nodup := sevenCycleAt_nodup6 hnd hlen (i + 2)
      rw [hcj', hc7] at hnd6
      exact ⟨c (i + 3), c (i + 4), c (i + 5), c (i + 6), hc_mem _, hc_mem _, hc_mem _, hc_mem _,
        hnd6, hcj' ▸ hc_adj (i + 2), hc_adj (i + 3), hc_adj (i + 4), hc_adj (i + 5),
        hc7 ▸ hc_adj (i + 6)⟩
    · have h_i3 : c (i + 3) = v₂ := (hc_mod (show (i + 3) % 7 = j % 7 by omega)).trans hcj
      exact (hlen3_false i (hci.symm ▸ hv1) (h_i3.symm ▸ hv2)).elim
    · have h_j3 : c (j + 3) = v₁ := (hc_mod (show (j + 3) % 7 = i % 7 by omega)).trans hci
      exact (hlen3_false j (hcj.symm ▸ hv2) (h_j3.symm ▸ hv1)).elim
    · have hci' : c (j + 2) = v₁ := (hc_mod (show (j + 2) % 7 = i % 7 by omega)).trans hci
      have hc7 : c (j + 2 + 5) = v₂ := by
        rw [show j + 2 + 5 = j + 7 by omega, hc_per j, hcj]
      have hnd6 : [c (j + 2 + 5), c (j + 2 + 4), c (j + 2 + 3), c (j + 2 + 2), c (j + 2 + 1),
          c (j + 2)].Nodup := by
        simpa using List.nodup_reverse.mpr (sevenCycleAt_nodup6 hnd hlen (j + 2))
      rw [hci', hc7] at hnd6
      exact ⟨c (j + 6), c (j + 5), c (j + 4), c (j + 3), hc_mem _, hc_mem _, hc_mem _, hc_mem _,
        hnd6, hc7 ▸ (hc_adj (j + 6)).symm, (hc_adj (j + 5)).symm, (hc_adj (j + 4)).symm,
        (hc_adj (j + 3)).symm, hci' ▸ (hc_adj (j + 2)).symm⟩
    · have hadj21 : G.Adj v₂ v₁ := by
        rw [← hcj, ← hci, hc_mod (show i % 7 = (j + 1) % 7 by omega)]
        exact hc_adj j
      exact (h3G.not_adj_of_adj hv2 hadj21 hv1).elim
  obtain ⟨p₁, p₂, p₃, p₄, hp1C, hp2C, hp3C, hp4C, hnd6, hvp1, hp12, hp23, hp34, hp4v1⟩ := hex_arc5
  let A := closedInteriorVertexSet C χ
  let Cin := G.induce A
  let R_in := interiorRotationScheme hP C χ
  let q₁ : A := ⟨p₁, (mem_closedInteriorVertexSet_iff C χ p₁).mpr (Or.inl hp1C)⟩
  let q₂ : A := ⟨p₂, (mem_closedInteriorVertexSet_iff C χ p₂).mpr (Or.inl hp2C)⟩
  let q₃ : A := ⟨p₃, (mem_closedInteriorVertexSet_iff C χ p₃).mpr (Or.inl hp3C)⟩
  let q₄ : A := ⟨p₄, (mem_closedInteriorVertexSet_iff C χ p₄).mpr (Or.inl hp4C)⟩
  let Q_in : List A := [v_in, v₂_in, q₁, q₂, q₃, q₄, v₁_in]
  have hclQ_in : Cin.IsClosedSeqWalk Q_in := sevenCycle_isClosedSeqWalk
    (cin_adj_of_eq rfl hv2_eq hv2) (cin_adj_of_eq hv2_eq rfl hvp1) hp12 hp23 hp34
    (cin_adj_of_eq rfl hv1_eq hp4v1) (cin_adj_of_eq hv1_eq rfl hv1.symm)
  have hndQ_in : Q_in.Nodup := List.Nodup.of_map Subtype.val (by
    change [v_in.1, v₂_in.1, p₁, p₂, p₃, p₄, v₁_in.1].Nodup
    rw [hv1_eq, hv2_eq, List.nodup_cons]
    refine ⟨?_, hnd6⟩
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h
    · exact hv_notC (h ▸ hv2C)
    · exact hv_notC (h ▸ hp1C)
    · exact hv_notC (h ▸ hp2C)
    · exact hv_notC (h ▸ hp3C)
    · exact hv_notC (h ▸ hp4C)
    · exact hv_notC (h ▸ hv1C))
  obtain ⟨χQ, hχQ⟩ := (isPlanarMap_interiorRotationScheme hP C χ).exists_cycle_side
    hclQ_in hndQ_in (by simp [Q_in])
  obtain ⟨_, hr23, _, _, hr_v2v, _⟩ := fourFace_corner_rotations R_in hnd5_in
    (cin_adj_of_eq rfl hv1_eq hv1) (cin_adj_of_eq rfl hv2_eq hv2) hv3
    (cin_adj_of_eq hv1_eq hw'_eq hw1) (cin_adj_of_eq hv2_eq hw'_eq hw2)
    hnb_in hdin_fst hdin_len hdin_walk
  have hodd_in : NoShortOddCycles Cin := noShortOddCycles_induce hodd A
  -- `v₃_in` lies on the `false`-side of `Q_in`, and `w'_in` lies on the `true`-side of `Q_in`
  refine hnosep_in ⟨Q_in, χQ, (isJordanSeparatingSevenCycle_iff R_in Q_in χQ).mpr
    ⟨hclQ_in, hndQ_in, rfl, hχQ, ?_, ?_⟩⟩
  · -- `w'_in ∉ Q_in` and `χQ ⟨(v₂_in, w'_in), ...⟩ = true`
    have hw2_in : Cin.Adj v₂_in w'_in := cin_adj_of_eq hv2_eq hw'_eq hw2
    have hw1_in : Cin.Adj v₁_in w'_in := cin_adj_of_eq hv1_eq hw'_eq hw1
    let dw2 : Cin.Dart := ⟨(v₂_in, w'_in), hw2_in⟩
    let df_2 : Cin.Dart := ⟨(v₂_in, q₁), cin_adj_of_eq hv2_eq rfl hvp1⟩
    let db_2 : Cin.Dart := ⟨(v₂_in, v_in), cin_adj_of_eq hv2_eq rfl hv2.symm⟩
    have hpf_2 : df_2.toProd ∈ cycleOrderedPairs Q_in := ⟨1, by simp [Q_in], rfl⟩
    have hpb_2 : db_2.symm.toProd ∈ cycleOrderedPairs Q_in := ⟨0, by simp [Q_in], rfl⟩
    have hnd5_in' := hnd5_in
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5_in'
    have hvw_ne : w'_in ≠ v_in := Ne.symm hnd5_in'.1.2.2.2
    have hw'_notQ : w'_in ∉ Q_in := fun hm ↦ by
      have he2 := sevenCycle_no_chord_of_noShortOddCycles hodd_in hclQ_in hndQ_in rfl
        (show v₂_in ∈ Q_in by simp [Q_in]) hm hw2_in
      have hw_q1 : w'_in = q₁ := (dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd
        (d_bwd := db_2) (d_fwd := df_2) (d := dw2) hndQ_in rfl rfl hpf_2 hpb_2 he2).elim
          (congrArg fun z : Cin.Dart ↦ z.snd)
          (fun h ↦ (hvw_ne (congrArg (fun z : Cin.Dart ↦ z.snd) h)).elim)
      let dw1 : Cin.Dart := ⟨(v₁_in, w'_in), hw1_in⟩
      let df_1 : Cin.Dart := ⟨(v₁_in, v_in), cin_adj_of_eq hv1_eq rfl hv1.symm⟩
      let db_1 : Cin.Dart := ⟨(v₁_in, q₄), cin_adj_of_eq hv1_eq rfl hp4v1.symm⟩
      have hpf_1 : df_1.toProd ∈ cycleOrderedPairs Q_in := ⟨6, by simp [Q_in], by simp [Q_in, df_1]⟩
      have hpb_1 : db_1.symm.toProd ∈ cycleOrderedPairs Q_in := ⟨5, by simp [Q_in], rfl⟩
      have he1 := sevenCycle_no_chord_of_noShortOddCycles hodd_in hclQ_in hndQ_in rfl
        (show v₁_in ∈ Q_in by simp [Q_in]) hm hw1_in
      have hw_q4 : w'_in = q₄ := (dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd
        (d_bwd := db_1) (d_fwd := df_1) (d := dw1) hndQ_in rfl rfl hpf_1 hpb_1 he1).elim
          (fun h ↦ (hvw_ne (congrArg (fun z : Cin.Dart ↦ z.snd) h)).elim)
          (congrArg fun z : Cin.Dart ↦ z.snd)
      have hq14 : q₁ = q₄ := hw_q1.symm.trans hw_q4
      exact (List.nodup_cons.mp hndQ_in.tail.tail).1 (hq14 ▸ by simp)
    have hdw2_ne : dw2.edge ∉ cycleEdgeSet Q_in :=
      fun hce ↦ hw'_notQ (mem_of_mem_cycleEdgeSet hce).2
    obtain ⟨k₁, _, _, _, hk1_eq, _, hcol1, _, _, _, _⟩ :=
      hχQ.rot_arc_colors (d_bwd := db_2) (d_fwd := df_2) hndQ_in (by simp [Q_in]) rfl hpf_2 hpb_2
    have hk1_gt : 1 < k₁ := by
      by_contra hle
      have h1 : k₁ = 1 := by omega
      rw [h1, pow_one, hr_v2v] at hk1_eq
      have hq1_eq : w'_in = q₁ := congrArg (fun z : Cin.Dart ↦ z.snd) hk1_eq
      exact hw'_notQ (hq1_eq ▸ by simp [Q_in])
    have hcol_dw2 : χQ dw2 = true := by
      have h := hcol1 1 le_rfl (by omega)
      rwa [pow_one, hr_v2v] at h
    exact ⟨w'_in, hw'_notQ, dw2.symm, rfl, by rw [dw2.edge_symm]; exact hdw2_ne,
      (hχQ.2.1 dw2 hdw2_ne).trans hcol_dw2⟩
  · -- `v₃_in ∉ Q_in` and `χQ ⟨(v_in, v₃_in), hv3⟩ = false`
    let dv3 : Cin.Dart := ⟨(v_in, v₃_in), hv3⟩
    let df_v : Cin.Dart := ⟨(v_in, v₂_in), cin_adj_of_eq rfl hv2_eq hv2⟩
    let db_v : Cin.Dart := ⟨(v_in, v₁_in), cin_adj_of_eq rfl hv1_eq hv1⟩
    have hpf_v : df_v.toProd ∈ cycleOrderedPairs Q_in := ⟨0, by simp [Q_in], rfl⟩
    have hpb_v : db_v.symm.toProd ∈ cycleOrderedPairs Q_in :=
      ⟨6, by simp [Q_in], by simp [Q_in, db_v]⟩
    have hnd5_in' := hnd5_in
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd5_in'
    have hv3_notQ : v₃_in ∉ Q_in := fun hm ↦ by
      simp only [Q_in, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h
      · exact hnd5_in'.1.2.2.1 h.symm
      · exact hv3_notC (((congrArg Subtype.val h).trans hv2_eq) ▸ hv2C)
      · exact hv3_notC (congrArg Subtype.val h ▸ hp1C)
      · exact hv3_notC (congrArg Subtype.val h ▸ hp2C)
      · exact hv3_notC (congrArg Subtype.val h ▸ hp3C)
      · exact hv3_notC (congrArg Subtype.val h ▸ hp4C)
      · exact hv3_notC (((congrArg Subtype.val h).trans hv1_eq) ▸ hv1C)
    have hdv3_ne : dv3.edge ∉ cycleEdgeSet Q_in :=
      fun hce ↦ hv3_notQ (mem_of_mem_cycleEdgeSet hce).2
    obtain ⟨_, k₂, _, _, _, hk2_eq, _, hcol2, _, _, _⟩ :=
      hχQ.rot_arc_colors (d_bwd := db_v) (d_fwd := df_v) hndQ_in (by simp [Q_in]) rfl hpf_v hpb_v
    have hk2_gt : 1 < k₂ := by
      by_contra hle
      have h1 : k₂ = 1 := by omega
      rw [h1, pow_one, hr23] at hk2_eq
      exact hnd5_in'.2.1.2.1 (congrArg (fun z : Cin.Dart ↦ z.snd) hk2_eq).symm
    have hcol_dv3 : χQ dv3 = false := by
      have h := hcol2 1 le_rfl (by omega)
      rwa [pow_one, hr23] at h
    exact ⟨v₃_in, hv3_notQ, dv3.symm, rfl, by rw [dv3.edge_symm]; exact hdv3_ne,
      (hχQ.2.1 dv3 hdv3_ne).trans hcol_dv3⟩

private lemma exists_short_twoArc_of_exterior_wedge {G : SimpleGraph V} (hodd : NoShortOddCycles G)
    {C : List V} (hcl : G.IsClosedSeqWalk C) (hnd : C.Nodup) (hlen : C.length = 7)
    {a x b : V} (haC : a ∈ C) (hbC : b ∈ C) (hab_ne : a ≠ b) (hx_notC : x ∉ C)
    (hax : G.Adj a x) (hxb : G.Adj x b) :
    ∃ z ∈ C, G.Adj a z ∧ G.Adj z b := by
  let c := sevenCycleAt C hlen
  have hc_mem : ∀ k : ℕ, c k ∈ C := sevenCycleAt_mem C hlen
  have hc_mod : ∀ {u v : ℕ}, u % 7 = v % 7 → c u = c v := sevenCycleAt_mod_eq C hlen
  have hc_adj : ∀ k : ℕ, G.Adj (c k) (c (k + 1)) := sevenCycleAt_adj hcl hnd hlen
  have h3G : NoThreeCycle G := ((noShortOddCycles_iff G).mp hodd).1
  have hno5G := (noFiveCycle_iff_not_exists_vertices G).mp ((noShortOddCycles_iff G).mp hodd).2
  have hlen3_false : ∀ k : ℕ, G.Adj x (c k) → G.Adj x (c (k + 3)) → False := fun k hk0 hk3 ↦
    hno5G ⟨x, c k, c (k + 1), c (k + 2), c (k + 3), sevenCycleAt_nodup5 hnd hlen hx_notC k,
      hk0, hc_adj k, hc_adj (k + 1), hc_adj (k + 2), hk3.symm⟩
  obtain ⟨i, hi, hci_eq⟩ := List.getElem_of_mem haC
  obtain ⟨j, hj, hcj_eq⟩ := List.getElem_of_mem hbC
  have hci : c i = a := by simp [c, sevenCycleAt, Nat.mod_eq_of_lt (hlen ▸ hi), hci_eq]
  have hcj : c j = b := by simp [c, sevenCycleAt, Nat.mod_eq_of_lt (hlen ▸ hj), hcj_eq]
  rcases (show (j + 7 - i) % 7 = 0 ∨ (j + 7 - i) % 7 = 1 ∨ (j + 7 - i) % 7 = 2 ∨
      (j + 7 - i) % 7 = 3 ∨ (j + 7 - i) % 7 = 4 ∨ (j + 7 - i) % 7 = 5 ∨
      (j + 7 - i) % 7 = 6 by omega) with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact (hab_ne (hci.symm.trans ((hc_mod (by omega)).trans hcj))).elim
  · have hab : G.Adj a b := by
      rw [← hci, ← hcj, hc_mod (show j % 7 = (i + 1) % 7 by omega)]
      exact hc_adj i
    exact (h3G.not_adj_of_adj hax hxb hab).elim
  · exact ⟨c (i + 1), hc_mem _, hci ▸ hc_adj i,
      (hc_mod (show (i + 2) % 7 = j % 7 by omega)).trans hcj ▸ hc_adj (i + 1)⟩
  · have h_i3 : c (i + 3) = b := (hc_mod (show (i + 3) % 7 = j % 7 by omega)).trans hcj
    exact (hlen3_false i (hci.symm ▸ hax.symm) (h_i3.symm ▸ hxb)).elim
  · have h_j3 : c (j + 3) = a := (hc_mod (show (j + 3) % 7 = i % 7 by omega)).trans hci
    exact (hlen3_false j (hcj.symm ▸ hxb) (h_j3.symm ▸ hax.symm)).elim
  · exact ⟨c (j + 1), hc_mem _,
      (hc_mod (show (j + 2) % 7 = i % 7 by omega)).trans hci ▸ (hc_adj (j + 1)).symm,
      hcj ▸ (hc_adj j).symm⟩
  · have hba : G.Adj b a := by
      rw [← hcj, ← hci, hc_mod (show i % 7 = (j + 1) % 7 by omega)]
      exact hc_adj j
    exact (h3G.not_adj_of_adj hxb.symm hax.symm hba).elim

private lemma exists_cin_sevenCycle_of_fivePath [Finite V] [Nonempty V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hodd : NoShortOddCycles G) (hmin : 3 ≤ minDeg G)
    {C : List V} {χ : G.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle R C χ)
    {v_in v₃_in w'_in u_in : closedInteriorVertexSet C χ}
    (hv_int : v_in.1 ∈ interiorVertexSet C χ) (hv3_int : v₃_in.1 ∈ interiorVertexSet C χ)
    (hu_int : u_in.1 ∈ interiorVertexSet C χ)
    {x₁ x₂ x₃ : V}
    (hvx : G.Adj v_in.1 v₃_in.1) (hx01 : G.Adj v₃_in.1 x₁) (hx12 : G.Adj x₁ x₂)
    (hx23 : G.Adj x₂ x₃) (hx3w : G.Adj x₃ w'_in.1) (hwu : G.Adj w'_in.1 u_in.1)
    (huv : G.Adj u_in.1 v_in.1)
    (hndQ : [v_in.1, v₃_in.1, x₁, x₂, x₃, w'_in.1, u_in.1].Nodup) :
    ∃ u₁ u₂ u₃ : closedInteriorVertexSet C χ,
      (G.induce (closedInteriorVertexSet C χ)).IsClosedSeqWalk
        [v_in, v₃_in, u₁, u₂, u₃, w'_in, u_in] ∧
      [v_in, v₃_in, u₁, u₂, u₃, w'_in, u_in].Nodup := by
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with ⟨hcl, hnd, hlen, hχ, _, _⟩
  let A := closedInteriorVertexSet C χ
  let Q := [v_in.1, v₃_in.1, x₁, x₂, x₃, w'_in.1, u_in.1]
  have hv_notC := ((mem_interiorVertexSet_iff C χ v_in.1).mp hv_int).1
  have hv3_notC := ((mem_interiorVertexSet_iff C χ v₃_in.1).mp hv3_int).1
  have hu_notC := ((mem_interiorVertexSet_iff C χ u_in.1).mp hu_int).1
  have hclQ : G.IsClosedSeqWalk Q :=
    sevenCycle_isClosedSeqWalk hvx hx01 hx12 hx23 hx3w hwu huv
  have hx1A : x₁ ∈ A := mem_closedInteriorVertexSet_of_adj hχ hv3_int hx01
  by_cases hx2A : x₂ ∈ A <;> by_cases hx3A : x₃ ∈ A
  · -- Case 1: both `x₂, x₃ ∈ A`
    refine ⟨⟨x₁, hx1A⟩, ⟨x₂, hx2A⟩, ⟨x₃, hx3A⟩,
      sevenCycle_isClosedSeqWalk hvx hx01 hx12 hx23 hx3w hwu huv,
      List.Nodup.of_map Subtype.val hndQ⟩
  · -- Case 2: `x₂ ∈ A` and `x₃ ∉ A`
    have hx3_ext : x₃ ∈ exteriorVertexSet C χ :=
      (not_mem_closedInteriorVertexSet_iff hmin hχ x₃).mp hx3A
    have hx3_notC := ((mem_exteriorVertexSet_iff C χ x₃).mp hx3_ext).1
    have hx2C : x₂ ∈ C := by
      by_contra hnotC
      exact ((not_mem_closedInteriorVertexSet_iff hmin hχ x₂).mpr
        (mem_exteriorVertexSet_of_adj_of_not_mem hχ hx3_ext hx23.symm hnotC)) hx2A
    have hwC : w'_in.1 ∈ C := by
      by_contra hnotC
      exact ((not_mem_closedInteriorVertexSet_iff hmin hχ w'_in.1).mpr
        (mem_exteriorVertexSet_of_adj_of_not_mem hχ hx3_ext hx3w hnotC)) w'_in.2
    have hx2w_ne : x₂ ≠ w'_in.1 := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hndQ; exact hndQ.2.2.2.1.2.1
    obtain ⟨z, hzC, hx2z, hzw⟩ := exists_short_twoArc_of_exterior_wedge hodd hcl hnd hlen
      hx2C hwC hx2w_ne hx3_notC hx23 hx3w
    have hz_notQ : z ∉ Q := fun hm ↦ by
      let dz : G.Dart := ⟨(w'_in.1, z), hzw.symm⟩
      let df_w : G.Dart := ⟨(w'_in.1, u_in.1), hwu⟩
      let db_w : G.Dart := ⟨(w'_in.1, x₃), hx3w.symm⟩
      have hpf_w : df_w.toProd ∈ cycleOrderedPairs Q := ⟨5, by simp [Q], rfl⟩
      have hpb_w : db_w.symm.toProd ∈ cycleOrderedPairs Q := ⟨4, by simp [Q], rfl⟩
      have he := sevenCycle_no_chord_of_noShortOddCycles hodd hclQ hndQ rfl
        (show w'_in.1 ∈ Q by simp [Q]) hm hzw.symm
      exact (dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd (d_bwd := db_w) (d_fwd := df_w) (d := dz)
        hndQ rfl rfl hpf_w hpb_w he).elim
        (fun h ↦ hu_notC ((show z = u_in.1 from congrArg (fun g : G.Dart ↦ g.snd) h) ▸ hzC))
        (fun h ↦ hx3_notC ((show z = x₃ from congrArg (fun g : G.Dart ↦ g.snd) h) ▸ hzC))
    exact ⟨⟨x₁, hx1A⟩, ⟨x₂, hx2A⟩, ⟨z, (mem_closedInteriorVertexSet_iff C χ z).mpr (Or.inl hzC)⟩,
      sevenCycle_isClosedSeqWalk hvx hx01 hx12 hx2z hzw hwu huv,
      List.Nodup.of_map Subtype.val (nodup_seven_replace4 hndQ hz_notQ)⟩
  · -- Case 3: `x₂ ∉ A` and `x₃ ∈ A`
    have hx2_ext : x₂ ∈ exteriorVertexSet C χ :=
      (not_mem_closedInteriorVertexSet_iff hmin hχ x₂).mp hx2A
    have hx2_notC := ((mem_exteriorVertexSet_iff C χ x₂).mp hx2_ext).1
    have hx1C : x₁ ∈ C := by
      by_contra hnotC
      exact ((not_mem_closedInteriorVertexSet_iff hmin hχ x₁).mpr
        (mem_exteriorVertexSet_of_adj_of_not_mem hχ hx2_ext hx12.symm hnotC)) hx1A
    have hx3C : x₃ ∈ C := by
      by_contra hnotC
      exact ((not_mem_closedInteriorVertexSet_iff hmin hχ x₃).mpr
        (mem_exteriorVertexSet_of_adj_of_not_mem hχ hx2_ext hx23 hnotC)) hx3A
    have hx13_ne : x₁ ≠ x₃ := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hndQ; exact hndQ.2.2.1.2.1
    obtain ⟨z, hzC, hx1z, hzx3⟩ := exists_short_twoArc_of_exterior_wedge hodd hcl hnd hlen
      hx1C hx3C hx13_ne hx2_notC hx12 hx23
    have hz_notQ : z ∉ Q := fun hm ↦ by
      let dz : G.Dart := ⟨(x₁, z), hx1z⟩
      let df_1 : G.Dart := ⟨(x₁, x₂), hx12⟩
      let db_1 : G.Dart := ⟨(x₁, v₃_in.1), hx01.symm⟩
      have hpf_1 : df_1.toProd ∈ cycleOrderedPairs Q := ⟨2, by simp [Q], rfl⟩
      have hpb_1 : db_1.symm.toProd ∈ cycleOrderedPairs Q := ⟨1, by simp [Q], rfl⟩
      have he := sevenCycle_no_chord_of_noShortOddCycles hodd hclQ hndQ rfl
        (show x₁ ∈ Q by simp [Q]) hm hx1z
      exact (dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd (d_bwd := db_1) (d_fwd := df_1) (d := dz)
        hndQ rfl rfl hpf_1 hpb_1 he).elim
        (fun h ↦ hx2_notC ((show z = x₂ from congrArg (fun g : G.Dart ↦ g.snd) h) ▸ hzC))
        (fun h ↦ hv3_notC ((show z = v₃_in.1 from congrArg (fun g : G.Dart ↦ g.snd) h) ▸ hzC))
    exact ⟨⟨x₁, hx1A⟩, ⟨z, (mem_closedInteriorVertexSet_iff C χ z).mpr (Or.inl hzC)⟩, ⟨x₃, hx3A⟩,
      sevenCycle_isClosedSeqWalk hvx hx01 hx1z hzx3 hx3w hwu huv,
      List.Nodup.of_map Subtype.val (nodup_seven_replace3 hndQ hz_notQ)⟩
  · -- Case 4: both `x₂, x₃ ∉ A`
    have hx2_ext : x₂ ∈ exteriorVertexSet C χ :=
      (not_mem_closedInteriorVertexSet_iff hmin hχ x₂).mp hx2A
    have hx3_ext : x₃ ∈ exteriorVertexSet C χ :=
      (not_mem_closedInteriorVertexSet_iff hmin hχ x₃).mp hx3A
    have hx2_notC := ((mem_exteriorVertexSet_iff C χ x₂).mp hx2_ext).1
    have hx3_notC := ((mem_exteriorVertexSet_iff C χ x₃).mp hx3_ext).1
    have hx1C : x₁ ∈ C := by
      by_contra hnotC
      exact ((not_mem_closedInteriorVertexSet_iff hmin hχ x₁).mpr
        (mem_exteriorVertexSet_of_adj_of_not_mem hχ hx2_ext hx12.symm hnotC)) hx1A
    have hwC : w'_in.1 ∈ C := by
      by_contra hnotC
      exact ((not_mem_closedInteriorVertexSet_iff hmin hχ w'_in.1).mpr
        (mem_exteriorVertexSet_of_adj_of_not_mem hχ hx3_ext hx3w hnotC)) w'_in.2
    let c := sevenCycleAt C hlen
    have hc_mem : ∀ k : ℕ, c k ∈ C := sevenCycleAt_mem C hlen
    have hc_mod : ∀ {a b : ℕ}, a % 7 = b % 7 → c a = c b := sevenCycleAt_mod_eq C hlen
    have hc_adj : ∀ k : ℕ, G.Adj (c k) (c (k + 1)) := sevenCycleAt_adj hcl hnd hlen
    have hno5G := (noFiveCycle_iff_not_exists_vertices G).mp ((noShortOddCycles_iff G).mp hodd).2
    have hx23_ne : x₂ ≠ x₃ := hx23.ne
    have hnot_x1w : ¬ G.Adj x₁ w'_in.1 := fun hadj_xw ↦ by
      let dw : G.Dart := ⟨(x₁, w'_in.1), hadj_xw⟩
      let df_1 : G.Dart := ⟨(x₁, x₂), hx12⟩
      let db_1 : G.Dart := ⟨(x₁, v₃_in.1), hx01.symm⟩
      have hpf_1 : df_1.toProd ∈ cycleOrderedPairs Q := ⟨2, by simp [Q], rfl⟩
      have hpb_1 : db_1.symm.toProd ∈ cycleOrderedPairs Q := ⟨1, by simp [Q], rfl⟩
      have he := sevenCycle_no_chord_of_noShortOddCycles hodd hclQ hndQ rfl
        (show x₁ ∈ Q by simp [Q]) (show w'_in.1 ∈ Q by simp [Q]) hadj_xw
      exact (dart_edge_mem_cycleEdgeSet_eq_fwd_or_bwd (d_bwd := db_1) (d_fwd := df_1) (d := dw)
        hndQ rfl rfl hpf_1 hpb_1 he).elim
        (fun h ↦ hx2_notC ((show w'_in.1 = x₂ from congrArg (fun g : G.Dart ↦ g.snd) h) ▸ hwC))
        (fun h ↦ hv3_notC
          ((show w'_in.1 = v₃_in.1 from congrArg (fun g : G.Dart ↦ g.snd) h) ▸ hwC))
    have hlen2_false : ∀ (k : ℕ) {y₁ y₂ : V}, y₁ ∉ C → y₂ ∉ C → y₁ ≠ y₂ →
        G.Adj (c k) y₁ → G.Adj y₁ y₂ → G.Adj y₂ (c (k + 2)) → False :=
      fun k {y₁ y₂} hy1C hy2C hy12 hky1 hy12_adj hy2k2 ↦ by
        have hnd_5 : [y₁, y₂, c (k + 2), c (k + 1), c k].Nodup := by
          have hsub : [c (k + 2), c (k + 1), c k] =
              ([c k, c (k + 1), c (k + 2)]).reverse := rfl
          have h3nd : [c (k + 2), c (k + 1), c k].Nodup :=
            hsub ▸ List.nodup_reverse.mpr ((sevenCycleAt_nodup6 hnd hlen k).sublist
              (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
          refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, List.nodup_cons.mpr ⟨fun hm ↦ ?_, h3nd⟩⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | h | h | h
            · exact hy12 rfl
            · exact hy1C (h ▸ hc_mem _)
            · exact hy1C (h ▸ hc_mem _)
            · exact hy1C (h ▸ hc_mem _)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h | h
            · exact hy2C (h ▸ hc_mem _)
            · exact hy2C (h ▸ hc_mem _)
            · exact hy2C (h ▸ hc_mem _)
        exact hno5G ⟨y₁, y₂, c (k + 2), c (k + 1), c k, hnd_5,
          hy12_adj, hy2k2, (hc_adj (k + 1)).symm, (hc_adj k).symm, hky1⟩
    obtain ⟨i, hi, hci_eq⟩ := List.getElem_of_mem hx1C
    obtain ⟨j, hj, hcj_eq⟩ := List.getElem_of_mem hwC
    have hci : c i = x₁ := by simp [c, sevenCycleAt, Nat.mod_eq_of_lt (hlen ▸ hi), hci_eq]
    have hcj : c j = w'_in.1 := by simp [c, sevenCycleAt, Nat.mod_eq_of_lt (hlen ▸ hj), hcj_eq]
    have hex_arc3 : ∃ q p : V, q ∈ C ∧ p ∈ C ∧ [x₁, q, p, w'_in.1].Nodup ∧
        G.Adj x₁ q ∧ G.Adj q p ∧ G.Adj p w'_in.1 := by
      have hx1w_ne : x₁ ≠ w'_in.1 := by
        simp only [List.nodup_cons, List.mem_cons, not_or] at hndQ; exact hndQ.2.2.1.2.2.1
      rcases (show (j + 7 - i) % 7 = 0 ∨ (j + 7 - i) % 7 = 1 ∨ (j + 7 - i) % 7 = 2 ∨
          (j + 7 - i) % 7 = 3 ∨ (j + 7 - i) % 7 = 4 ∨ (j + 7 - i) % 7 = 5 ∨
          (j + 7 - i) % 7 = 6 by omega) with h0 | h1 | h2 | h3 | h4 | h5 | h6
      · exact (hx1w_ne (hci.symm.trans ((hc_mod (by omega)).trans hcj))).elim
      · exact (hnot_x1w (by
          rw [← hci, ← hcj, hc_mod (show j % 7 = (i + 1) % 7 by omega)]
          exact hc_adj i)).elim
      · have h_i2 : c (i + 2) = w'_in.1 := (hc_mod (show (i + 2) % 7 = j % 7 by omega)).trans hcj
        exact (hlen2_false i hx2_notC hx3_notC hx23_ne (hci.symm ▸ hx12) hx23
          (h_i2.symm ▸ hx3w)).elim
      · have hcj' : c (i + 3) = w'_in.1 := (hc_mod (show (i + 3) % 7 = j % 7 by omega)).trans hcj
        have hnd4 : [c i, c (i + 1), c (i + 2), c (i + 3)].Nodup :=
          (sevenCycleAt_nodup6 hnd hlen i).sublist
            (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
        rw [hci, hcj'] at hnd4
        exact ⟨c (i + 1), c (i + 2), hc_mem _, hc_mem _, hnd4,
          hci ▸ hc_adj i, hc_adj (i + 1), hcj' ▸ hc_adj (i + 2)⟩
      · have hci' : c (j + 3) = x₁ := (hc_mod (show (j + 3) % 7 = i % 7 by omega)).trans hci
        have hnd4 : [c (j + 3), c (j + 2), c (j + 1), c j].Nodup := by
          simpa using List.nodup_reverse.mpr ((sevenCycleAt_nodup6 hnd hlen j).sublist
            (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))
        rw [hci', hcj] at hnd4
        exact ⟨c (j + 2), c (j + 1), hc_mem _, hc_mem _, hnd4,
          hci' ▸ (hc_adj (j + 2)).symm, (hc_adj (j + 1)).symm, hcj ▸ (hc_adj j).symm⟩
      · have h_j2 : c (j + 2) = x₁ := (hc_mod (show (j + 2) % 7 = i % 7 by omega)).trans hci
        exact (hlen2_false j hx3_notC hx2_notC hx23_ne.symm (hcj.symm ▸ hx3w.symm) hx23.symm
          (h_j2.symm ▸ hx12.symm)).elim
      · exact (hnot_x1w (by
          rw [← hcj, ← hci, hc_mod (show i % 7 = (j + 1) % 7 by omega)]
          exact (hc_adj j).symm)).elim
    obtain ⟨q, p, hqC, hpC, hnd4_qp, hx1q, hqp, hpw⟩ := hex_arc3
    have hv_not4 : v_in.1 ∉ [x₁, q, p, w'_in.1] := fun hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · exact hv_notC (h ▸ hx1C)
      · exact hv_notC (h ▸ hqC)
      · exact hv_notC (h ▸ hpC)
      · exact hv_notC (h ▸ hwC)
    have hv3_not4 : v₃_in.1 ∉ [x₁, q, p, w'_in.1] := fun hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · exact hv3_notC (h ▸ hx1C)
      · exact hv3_notC (h ▸ hqC)
      · exact hv3_notC (h ▸ hpC)
      · exact hv3_notC (h ▸ hwC)
    have hu_not4 : u_in.1 ∉ [x₁, q, p, w'_in.1] := fun hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · exact hu_notC (h ▸ hx1C)
      · exact hu_notC (h ▸ hqC)
      · exact hu_notC (h ▸ hpC)
      · exact hu_notC (h ▸ hwC)
    exact ⟨⟨x₁, hx1A⟩, ⟨q, (mem_closedInteriorVertexSet_iff C χ q).mpr (Or.inl hqC)⟩,
      ⟨p, (mem_closedInteriorVertexSet_iff C χ p).mpr (Or.inl hpC)⟩,
      sevenCycle_isClosedSeqWalk hvx hx01 hx1q hqp hpw hwu huv,
      List.Nodup.of_map Subtype.val (nodup_seven_replace34 hndQ hnd4_qp hv_not4 hv3_not4 hu_not4)⟩

/-- **$C_5$-freeness of `G.contractEdge s(v_in.1, w')` in the innermost separating `7`-cycle case**
(`main7.tex` lines 565–657). -/
theorem noFiveCycle_contractEdge_of_cin [Finite V] [Nonempty V]
    {G : SimpleGraph V} {R : G.RotationScheme}
    (hP : IsPlanarMap R) (hodd : NoShortOddCycles G) (hmin : 3 ≤ minDeg G)
    {C : List V} {χ : G.Dart → Bool} (hJ : IsJordanSeparatingSevenCycle R C χ)
    (hnosep_in : ¬ ∃ (C' : List (closedInteriorVertexSet C χ))
        (χ' : (G.induce (closedInteriorVertexSet C χ)).Dart → Bool),
      IsJordanSeparatingSevenCycle (interiorRotationScheme hP C χ) C' χ')
    {v_in v₃_in : closedInteriorVertexSet C χ}
    (hv_not : v_in ∉ faceVertexSet (interiorRotationScheme hP C χ) (interiorOuterFace hP hJ))
    (hv3_not : v₃_in ∉ faceVertexSet (interiorRotationScheme hP C χ) (interiorOuterFace hP hJ))
    {v₁ v₂ w' : V} {d : G.Dart}
    (hnd5 : [v_in.1, v₁, v₂, v₃_in.1, w'].Nodup)
    (hv1 : G.Adj v_in.1 v₁) (hv2 : G.Adj v_in.1 v₂) (hv3 : G.Adj v_in.1 v₃_in.1)
    (hw1 : G.Adj v₁ w') (hw2 : G.Adj v₂ w')
    (hnb : G.neighborSet v_in.1 ⊆ {v₁, v₂, v₃_in.1})
    (hd_fst : d.fst = v_in.1) (hd_len : R.faceLen d = 4)
    (hd_walk : R.faceWalk d = [v_in.1, v₂, w', v₁]) :
    NoFiveCycle (G.contractEdge s(v_in.1, w')) := by
  by_contra hnot5
  rcases (isJordanSeparatingSevenCycle_iff R C χ).mp hJ with ⟨_, _, _, hχ, _, _⟩
  obtain ⟨x₁, x₂, x₃, hx01, hx12, hx23, hx3w, hnd8⟩ :=
    extract_fivePath_of_not_noFiveCycle_contractEdge hodd hnd5 hv1 hv2 hv3 hw1 hw2 hnb hnot5
  obtain ⟨v₁_in, v₂_in, w'_in, d_in, hv1_eq, hv2_eq, hw'_eq, hnd5_in, hnb_in,
      hdin_fst, hdin_len, hdin_walk⟩ :=
    lift_fourFace_to_cin hP hodd hJ hv_not hnd5 hv1 hv2 hnb hd_fst hd_len hd_walk
  have hv_int := mem_interiorVertexSet_of_not_mem_interiorOuterFace hP hodd hJ hv_not
  have hv3_int := mem_interiorVertexSet_of_not_mem_interiorOuterFace hP hodd hJ hv3_not
  have hodd_in := noShortOddCycles_induce hodd (closedInteriorVertexSet C χ)
  have hP_in := isPlanarMap_interiorRotationScheme hP C χ
  rcases not_both_fourFace_neighbors_mem_cycle hP hodd hJ hnosep_in hv_not hv3_not hnd5
      hv1 hv2 hv3 hw1 hw2 hnb hd_fst hd_len hd_walk with hv1_notC | hv2_notC
  · -- `v₁ ∉ C`: apply unified separation directly in `(Cin, R_in)`
    have hv1_int : v₁_in.1 ∈ interiorVertexSet C χ :=
      ((mem_closedInteriorVertexSet_iff C χ v₁_in.1).mp v₁_in.2).resolve_left (hv1_eq ▸ hv1_notC)
    have hdeg_v1 : 3 ≤ ((G.induce (closedInteriorVertexSet C χ)).neighborSet v₁_in).ncard := by
      rw [ncard_neighborSet_induce_closedInterior_eq hχ hv1_int, hv1_eq]
      exact (le_minDeg_iff G 3).mp hmin v₁
    have hndQ1 : [v_in.1, v₃_in.1, x₁, x₂, x₃, w'_in.1, v₁_in.1].Nodup := by
      rw [hw'_eq, hv1_eq]
      exact hnd8.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
        (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))))
    obtain ⟨u₁, u₂, u₃, hclQ_in, hndQ_in⟩ :=
      exists_cin_sevenCycle_of_fivePath hodd hmin hJ hv_int hv3_int hv1_int
        hv3 hx01 hx12 hx23 (hw'_eq.symm ▸ hx3w) (hw'_eq.symm ▸ hv1_eq.symm ▸ hw1.symm)
        (hv1_eq.symm ▸ hv1.symm) hndQ1
    obtain ⟨χQ, hJQ⟩ := exists_isJordanSeparatingSevenCycle_of_fourFace hP_in hodd_in hnd5_in
      (cin_adj_of_eq rfl hv1_eq hv1) (cin_adj_of_eq rfl hv2_eq hv2) hv3
      (cin_adj_of_eq hv1_eq hw'_eq hw1) (cin_adj_of_eq hv2_eq hw'_eq hw2)
      hnb_in hdin_fst hdin_len hdin_walk hdeg_v1 hclQ_in hndQ_in
    exact hnosep_in ⟨_, χQ, hJQ⟩
  · -- `v₂ ∉ C`: apply unified separation in `(Cin, R_in.rev)` where `v₁_in, v₂_in` swap roles
    have hv2_int : v₂_in.1 ∈ interiorVertexSet C χ :=
      ((mem_closedInteriorVertexSet_iff C χ v₂_in.1).mp v₂_in.2).resolve_left (hv2_eq ▸ hv2_notC)
    have hdeg_v2 : 3 ≤ ((G.induce (closedInteriorVertexSet C χ)).neighborSet v₂_in).ncard := by
      rw [ncard_neighborSet_induce_closedInterior_eq hχ hv2_int, hv2_eq]
      exact (le_minDeg_iff G 3).mp hmin v₂
    have hndQ2 : [v_in.1, v₃_in.1, x₁, x₂, x₃, w'_in.1, v₂_in.1].Nodup := by
      rw [hw'_eq, hv2_eq]
      exact hnd8.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
        (.cons_cons _ (.cons _ (.cons_cons _ .slnil))))))))
    obtain ⟨u₁, u₂, u₃, hclQ_in, hndQ_in⟩ :=
      exists_cin_sevenCycle_of_fivePath hodd hmin hJ hv_int hv3_int hv2_int
        hv3 hx01 hx12 hx23 (hw'_eq.symm ▸ hx3w) (hw'_eq.symm ▸ hv2_eq.symm ▸ hw2.symm)
        (hv2_eq.symm ▸ hv2.symm) hndQ2
    obtain ⟨hlen_rev, hwalk_rev⟩ := rev_fourFace_walk (interiorRotationScheme hP C χ) hnd5_in
      (cin_adj_of_eq rfl hv1_eq hv1) (cin_adj_of_eq rfl hv2_eq hv2) hv3
      (cin_adj_of_eq hv1_eq hw'_eq hw1) (cin_adj_of_eq hv2_eq hw'_eq hw2)
      hnb_in hdin_fst hdin_len hdin_walk
    have hnd5_swap : [v_in, v₂_in, v₁_in, v₃_in, w'_in].Nodup :=
      (List.Perm.cons v_in (.swap v₁_in v₂_in [v₃_in, w'_in])).nodup_iff.mpr hnd5_in
    have hnb_swap : (G.induce (closedInteriorVertexSet C χ)).neighborSet v_in ⊆
        {v₂_in, v₁_in, v₃_in} := fun y hy ↦ by
      rcases hnb_in hy with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3)
    obtain ⟨χQ_rev, hJQ_rev⟩ := exists_isJordanSeparatingSevenCycle_of_fourFace
      ((interiorRotationScheme hP C χ).isPlanarMap_rev.mpr hP_in) hodd_in hnd5_swap
      (cin_adj_of_eq rfl hv2_eq hv2) (cin_adj_of_eq rfl hv1_eq hv1) hv3
      (cin_adj_of_eq hv2_eq hw'_eq hw2) (cin_adj_of_eq hv1_eq hw'_eq hw1)
      hnb_swap rfl hlen_rev hwalk_rev hdeg_v2 hclQ_in hndQ_in
    exact hnosep_in ⟨_, _, isJordanSeparatingSevenCycle_of_rev hJQ_rev⟩

end InnermostCycleTransferAndSurgery

end Papers.arxiv_2208_02228
