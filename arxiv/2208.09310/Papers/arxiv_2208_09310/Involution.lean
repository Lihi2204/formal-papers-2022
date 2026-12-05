module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09310.SwitchInvariance
public import Papers.arxiv_2208_09310.CtotFormula

import Mathlib.Tactic.Linarith

/-!
# The Involution $I_{r,s,c}$ and Local Arrival-Word Inversion Algebra (§5.3 & Proposition 6.10)

Formalizes the involution $I_{r,s,c}$ on Young diagrams from §5.3 of Eve Vidalis, *A Combinatorial
Proof of Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`), together with the local list-inversion
identities used in Proposition 6.10 (`critexchange`), under standard Lean axioms.

## Main declarations

- `irscWord`, `irscWord_perm_mrscArrivalWord`, `irscWord_cutoffRoot`,
  `irscWord_eq_boringArrivalWord_of_gt_rskDiagram`, `irscWord_head?_of_not_isMrscSwitch`:
  the arrival-word family obtained by reversing the full arrival word at switches and reversing
  the tail after the first arrival letter at non-switch vertices.
- `irsc`, `mrscArrivalWord_irsc`, `sameMrscGraph_irsc`, `SameMrscGraph.le_rskDiagram_iff`,
  `irsc_le_rskDiagram_iff`, `cutoffTreeDist_irsc_eq`, `isMrscSwitch_irsc_iff`,
  `isEasternVert_irsc_iff`, `isSouthernVert_irsc_iff`, `irsc_involutive`, `irsc_cCore_eq`,
  `isCCoreOf_irsc_iff`, `irsc_card_eq`, `irsc_midStat_eq`, `irsc_critPlus_add_critMinus_eq`,
  `irscEquivParCore`: realization of $I_{r,s,c}$, preservation of $M_{r,s,c}$, tree distances,
  vertex classification, size, $c$-core, `midStat`, and `critPlus + critMinus`, and involutivity.
- `listInvCount_reverse_add`, `listInvCount_cons_tail_reverse_add`,
  `listInvCount_mrscArrivalWord_irsc_add_of_isMrscSwitch`,
  `listInvCount_mrscArrivalWord_irsc_add_of_isEasternVert`,
  `listInvCount_mrscArrivalWord_irsc_add_of_isSouthernVert`,
  `listInvCount_mrscArrivalWord_irsc_add_of_isSouthernVert_int`,
  `listInvCount_mrscArrivalWord_eq_zero_of_gt_rskDiagram`, `critPlus_eq_sum_range_listInvCount`:
  vertex-by-vertex inversion-count sums for Proposition 6.10.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §§5.3 & 6.3)

- §5.3 (`L2048–2066`): `irscWord`, `irsc`, `mrscArrivalWord_irsc`, `sameMrscGraph_irsc`,
  `cutoffTreeDist_irsc_eq`, `isMrscSwitch_irsc_iff`, `irsc_involutive`, `irsc_cCore_eq`,
  `irsc_card_eq`, `irsc_midStat_eq`, `irsc_critPlus_add_critMinus_eq`, `irscEquivParCore`.
- Prop. 6.10 (`critexchange`, `L2431–2441`): `listInvCount_reverse_add`,
  `listInvCount_cons_tail_reverse_add`, `listInvCount_mrscArrivalWord_irsc_add_of_isMrscSwitch`,
  `listInvCount_mrscArrivalWord_irsc_add_of_isEasternVert`,
  `listInvCount_mrscArrivalWord_irsc_add_of_isSouthernVert`,
  `listInvCount_mrscArrivalWord_eq_zero_of_gt_rskDiagram`, `critPlus_eq_sum_range_listInvCount`.

## Formalization notes
None (see `SwitchVertices.lean` and `InvolutionExamples.lean` for the Definition 5.6
incoming-edge erratum resolved by `IsMrscSwitch`).
-/

public section
open scoped BigOperators Graph

namespace Papers.arxiv_2208_09310
open YoungDiagram

private theorem finite_of_imp {α : Type*} {P Q : α → Prop} [Finite {a : α // P a}]
    (hPQ : ∀ a, Q a → P a) : Finite {a : α // Q a} :=
  Finite.of_injective (fun x ↦ (⟨x.1, hPQ x.1 x.2⟩ : {a : α // P a}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-! ### 1. Modified arrival-word family `irscWord` -/

/-- Modified arrival word at `u : ℤ × ZMod c` defining $I_{r,s,c}(\lambda)$ (§5.3): reverses
`mrscArrivalWord r s c lam u` at switch vertices and fixes the first letter while reversing the
tail at non-switch vertices. -/
noncomputable def irscWord (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : List SEDir :=
  let _ := Classical.propDecidable
  if IsMrscSwitch r s c lam u then (mrscArrivalWord r s c lam u).reverse
  else match mrscArrivalWord r s c lam u with
    | [] => []
    | d :: tl => d :: tl.reverse

theorem irscWord_def (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c)
    [Decidable (IsMrscSwitch r s c lam u)] :
    irscWord r s c lam u =
      if IsMrscSwitch r s c lam u then (mrscArrivalWord r s c lam u).reverse
      else match mrscArrivalWord r s c lam u with
        | [] => []
        | d :: tl => d :: tl.reverse := by
  by_cases h : IsMrscSwitch r s c lam u
  · unfold irscWord; exact (ite_eq_left h).trans (ite_eq_left h).symm
  · unfold irscWord; exact (ite_eq_right h).trans (ite_eq_right h).symm

theorem irscWord_of_isMrscSwitch {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c}
    (h : IsMrscSwitch r s c lam u) :
    irscWord r s c lam u = (mrscArrivalWord r s c lam u).reverse := by
  unfold irscWord; exact ite_eq_left h

theorem irscWord_of_not_isMrscSwitch {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c}
    (h : ¬ IsMrscSwitch r s c lam u) :
    irscWord r s c lam u = match mrscArrivalWord r s c lam u with
      | [] => []
      | d :: tl => d :: tl.reverse := by
  unfold irscWord; exact ite_eq_right h

theorem irscWord_perm_mrscArrivalWord (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    (irscWord r s c lam u).Perm (mrscArrivalWord r s c lam u) := by
  by_cases h : IsMrscSwitch r s c lam u
  · rw [irscWord_of_isMrscSwitch h]; exact List.reverse_perm _
  · rw [irscWord_of_not_isMrscSwitch h]
    cases mrscArrivalWord r s c lam u with
    | nil => exact List.Perm.refl _
    | cons d tl => exact (List.reverse_perm tl).cons d

theorem irscWord_cutoffRoot {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    irscWord r s c lam ((k : ℤ), 0) = mrscArrivalWord r s c lam ((k : ℤ), 0) := by
  have hns : ¬ IsMrscSwitch r s c lam ((k : ℤ), 0) := fun h ↦ by
    rw [← cutoffRoot_coe hr hs hk hc_dvd hle,
      isMrscSwitch_iff_isSwitchVert hr hs hk hc_dvd hle] at h
    exact ((isSwitchVert_def hr hs hk hc_dvd hle _).mp h).1 rfl
  rw [irscWord_of_not_isMrscSwitch hns, mrscArrivalWord_cutoffRoot_eq hr hs hk hc_dvd hle]
  simp

theorem irscWord_eq_boringArrivalWord_of_gt_rskDiagram {r s c k : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) {w : ℤ} (hw : (k : ℤ) < w)
    (i : ZMod c) :
    irscWord r s c lam (w, i) = boringArrivalWord r s c w i := by
  rw [irscWord_of_not_isMrscSwitch (not_isMrscSwitch_of_gt_rskDiagram hr hs hle hw i),
    mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram hr hs hle hw i, boringArrivalWord_def]
  split_ifs <;> rfl

theorem irscWord_head?_of_not_isMrscSwitch {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c}
    (h : ¬ IsMrscSwitch r s c lam u) :
    (irscWord r s c lam u).head? = (mrscArrivalWord r s c lam u).head? := by
  rw [irscWord_of_not_isMrscSwitch h]
  cases mrscArrivalWord r s c lam u <;> rfl

/-! ### 2. Realization of $I_{r,s,c}(\lambda)$ and invariance properties (§5.3) -/

private theorem exists_irsc_aux {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (lam : YoungDiagram) :
    ∃ μ : YoungDiagram, ∀ u : ℤ × ZMod c, mrscArrivalWord r s c μ u = irscWord r s c lam u := by
  let k₁ := c * (maxTopRightWeight r s lam + 1)
  let k := r * s * k₁
  have hk_eq : k = r * s * k₁ := rfl
  have hc_dvd : c ∣ k₁ := dvd_mul_right c _
  have hle_w : maxTopRightWeight r s lam ≤ k := by
    have h1 : maxTopRightWeight r s lam + 1 ≤ k₁ := Nat.le_mul_of_pos_left _ hc
    have h2 : k₁ ≤ k := Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hs)
    omega
  have hle : lam ≤ rskDiagram r s k := (maxTopRightWeight_le_iff hr hs).mp hle_w
  have hperm := irscWord_perm_mrscArrivalWord r s c lam
  have hroot : (irscWord r s c lam ((k : ℤ), 0)).head? = some .south := by
    rw [irscWord_cutoffRoot hr hs hk_eq hc_dvd hle,
      mrscArrivalWord_cutoffRoot_eq hr hs hk_eq hc_dvd hle]; rfl
  obtain ⟨arr, harr, hne, hne_dir, hrt_dir⟩ :=
    exists_cutoff_arr_of_perm hr hs hk_eq hc_dvd hle hperm hroot
  have _ := finite_cutoffVert hr hs c lam k
  have _ := finite_cutoffEdge hr hs c lam k
  let _ := Fintype.ofFinite (CutoffVert r s c lam k)
  let _ := Fintype.ofFinite (CutoffEdge r s c lam k)
  let rt := cutoffRoot hr hs hk_eq hc_dvd hle
  let T' := DirectedMultigraph.firstArrivalTreeEdges rt arr
  obtain ⟨hr', huniq', hmem⟩ :=
    firstArrivalTreeEdges_indeg (cutoffGraph r s c lam k).toDirectedMultigraph harr hne
  have hT' : (cutoffGraph r s c lam k).toDirectedMultigraph.IsOutTree rt T' := by
    refine isOutArborescence_of_dist_step (d := cutoffTreeDist hr hs hk_eq hc_dvd hle)
      hr' huniq' fun e he ↦ ?_
    obtain ⟨hv_ne, hhd⟩ := hmem he
    set v := (cutoffGraph r s c lam k).tgt e
    by_cases hsw : IsSwitchVert hr hs hk_eq hc_dvd hle v
    · exact cutoffTreeDist_eq_succ_of_isSwitchVert hr hs hk_eq hc_dvd hle hsw rfl
    · have hnot_global : ¬ IsMrscSwitch r s c lam v.1 :=
        (isMrscSwitch_iff_isSwitchVert hr hs hk_eq hc_dvd hle v).not.mpr hsw
      obtain ⟨eT, ⟨heT, htT⟩, _⟩ :=
        (isOutArborescence_cutoffTreeEdges hr hs hk_eq hc_dvd hle).2.1 v hv_ne
      have hhead_arr : (irscWord r s c lam v.1).head? = some e.1.dir := by
        rw [← hne_dir v hv_ne, List.head?_map, hhd]; rfl
      have hhead_T := (head?_mrscArrivalWord_eq_of_mem_cutoffTreeEdges hr hs hk_eq hc_dvd hle
        heT).2
      rw [htT, ← irscWord_head?_of_not_isMrscSwitch hnot_global, hhead_arr, Option.some.injEq]
        at hhead_T
      have hsrc : (cutoffGraph r s c lam k).src e = (cutoffGraph r s c lam k).src eT :=
        Subtype.ext <| by
          rw [cutoffGraph_src_coe, cutoffGraph_src_coe]
          exact mrscAmbientGraph_src_eq_of_tgt_eq_of_dir_eq
            (by rw [← cutoffGraph_tgt_coe, ← cutoffGraph_tgt_coe, htT]) hhead_T
      have hdist := cutoffTreeDist_tgt hr hs hk_eq hc_dvd hle heT
      rwa [htT, ← hsrc] at hdist
  obtain ⟨μ, hμ_le, hμ_ne, hμ_rt, hμ_out⟩ :=
    (exists_youngDiagram_cutoff_iff hr hs hk_eq hc_dvd hle harr hne).mpr hT'
  refine ⟨μ, fun u ↦ ?_⟩
  rcases le_or_gt u.1 (k : ℤ) with hu_le | hu_gt
  · by_cases hm : IsMrscVert r s c lam u
    · let uc : CutoffVert r s c lam k := ⟨u, hm, hu_le⟩
      by_cases hur : uc = rt
      · rw [show u = ((k : ℤ), 0) from
            (congrArg Subtype.val hur).trans (cutoffRoot_coe hr hs hk_eq hc_dvd hle),
          hμ_rt, hrt_dir]
      · exact (hμ_ne uc hur).trans (hne_dir uc hur)
    · rw [hμ_out u hu_le hm]
      exact (List.eq_nil_of_length_eq_zero ((hperm u).length_eq.trans
        (by rw [(mrscArrivalWord_eq_nil_iff hr hs).mpr hm]; rfl))).symm
  · rw [mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram hr hs hμ_le hu_gt,
      irscWord_eq_boringArrivalWord_of_gt_rskDiagram hr hs hle hu_gt]

/-- The involution $I_{r,s,c}(\lambda)$ on Young diagrams (§5.3), realizing `irscWord r s c lam`
for `0 < r`, `0 < s`, and `0 < c` (and returning `lam` if any parameter is `0`). -/
noncomputable def irsc (r s c : ℕ) (lam : YoungDiagram) : YoungDiagram :=
  let _ := Classical.propDecidable
  if h : 0 < r ∧ 0 < s ∧ 0 < c then (exists_irsc_aux h.1 h.2.1 h.2.2 lam).choose
  else lam

theorem mrscArrivalWord_irsc {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (lam : YoungDiagram) (u : ℤ × ZMod c) :
    mrscArrivalWord r s c (irsc r s c lam) u = irscWord r s c lam u := by
  unfold irsc; rw [dite_eq_left ⟨hr, hs, hc⟩]
  exact (exists_irsc_aux hr hs hc lam).choose_spec u

theorem sameMrscGraph_irsc {r s c : ℕ} (lam : YoungDiagram) :
    SameMrscGraph r s c lam (irsc r s c lam) := by
  by_cases h : 0 < r ∧ 0 < s ∧ 0 < c
  · exact sameMrscGraph_of_mrscArrivalWord_perm h.1 h.2.1 fun u ↦ by
      rw [mrscArrivalWord_irsc h.1 h.2.1 h.2.2]
      exact (irscWord_perm_mrscArrivalWord r s c lam u).symm
  · unfold irsc; rw [dite_eq_right h]

private theorem le_rskDiagram_of_sameMrscGraph {r s c k : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam μ : YoungDiagram} (h : SameMrscGraph r s c lam μ) (hle : lam ≤ rskDiagram r s k) :
    μ ≤ rskDiagram r s k := by
  classical
  by_contra hnot
  have hgt : k < maxTopRightWeight r s μ :=
    not_le.mp (mt (maxTopRightWeight_le_iff hr hs).mp hnot)
  set v := maxTopRightWeight r s μ
  have hne : μ.cells.Nonempty := by
    by_contra h0
    have hv0 : v = 0 := by dsimp only [v]; rw [maxTopRightWeight_def, dite_eq_right h0]
    omega
  have hv_mem : v ∈ μ.cells.image fun b : ℕ × ℕ ↦ s * (b.2 + 1) + r * (b.1 + 1) := by
    dsimp only [v]; rw [maxTopRightWeight_def, dite_eq_left hne]; exact Finset.max'_mem _ _
  obtain ⟨⟨y₀, x₀⟩, hb₀_mem, hb₀_wt⟩ := Finset.mem_image.mp hv_mem
  have hcol : μ.colLen x₀ = y₀ + 1 := le_antisymm (not_lt.mp fun hlt ↦ by
    have := topRight_weight_le_maxTopRightWeight r s μ (y₀ + 1, x₀)
      (mem_iff_lt_colLen.mpr hlt)
    dsimp only at this hb₀_wt; nlinarith) (mem_iff_lt_colLen.mp ((mem_cells _).mp hb₀_mem))
  let e₀ := BoundaryEdge.east x₀ (y₀ + 1) (isBoundaryEastStep_iff.mpr hcol.symm)
  let i₀ : ZMod c := (((x₀ : ℤ) + 1 - (y₀ + 1 : ℤ) : ℤ) : ZMod c)
  have htgt₀ : (mrscAmbientGraph r s c μ).tgt e₀ = ((v : ℤ), i₀) :=
    Prod.ext (by simp [e₀, ← hb₀_wt]) rfl
  have hE_μ_pos : 0 < mrscEin r s c μ ((v : ℤ), i₀) := (mrscEin_pos_iff hr hs).mpr
    ⟨boundaryEdgeIndex e₀,
      by rw [mrscTour_apply, boundaryTour_boundaryEdgeIndex]; exact htgt₀,
      by rw [mrscTour_apply, boundaryTour_boundaryEdgeIndex]; rfl⟩
  have hE_lam := (h.mrscEin_eq ((v : ℤ), i₀)).symm
  rw [mrscEin_eq_of_gt_bound hs (topRight_weight_le_of_le_rskDiagram hr hs hle)
    (by exact_mod_cast hgt) i₀] at hE_lam
  split_ifs at hE_lam with hcond
  · obtain ⟨⟨q, hq⟩, hmod⟩ := hcond
    have : 2 ≤ q := by have : s * (x₀ + 1) + r * (y₀ + 1) = v := hb₀_wt; nlinarith
    let x₁ : ℕ := (q - 1).toNat
    have hx₁ : (x₁ : ℤ) + 1 = q := by omega
    have hE₁ : IsBoundaryEastStep μ x₁ 0 := isBoundaryEastStep_iff.mpr (Nat.eq_zero_of_not_pos
      fun hc ↦ by
        have := topRight_weight_le_maxTopRightWeight r s μ (0, x₁)
          (μ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, le_rfl⟩) (mem_iff_lt_colLen.mpr hc))
        have : (s : ℤ) * ((x₁ : ℤ) + 1) + (r : ℤ) * 1 ≤ v := by exact_mod_cast this
        nlinarith [show (s : ℤ) * q = v by linarith]).symm
    let e₁ := BoundaryEdge.east x₁ 0 hE₁
    have hne_e : e₀ ≠ e₁ := fun h ↦ by
      have := congrArg (fun e : BoundaryEdge μ ↦ e.tgtPt.2) h; simp [e₀, e₁] at this
    have hdiv_eq : (v : ℤ) / s = q := by rw [hq, mul_comm, Int.mul_ediv_cancel _ (by positivity)]
    have htgt₁ : (mrscAmbientGraph r s c μ).tgt e₁ = ((v : ℤ), i₀) :=
      Prod.ext (by simp [e₁, hx₁, ← hq]) (by simpa [e₁, hx₁, hdiv_eq] using hmod)
    have _ := finite_tgt_mrscAmbientGraph hr hs μ ((v : ℤ), i₀)
    have _ : Finite {e : BoundaryEdge μ //
        (mrscAmbientGraph r s c μ).tgt e = ((v : ℤ), i₀) ∧
          (mrscAmbientGraph r s c μ).dir e = .east} := finite_of_imp fun _ h' ↦ h'.1
    let _ := Fintype.ofFinite {e : BoundaryEdge μ //
      (mrscAmbientGraph r s c μ).tgt e = ((v : ℤ), i₀) ∧
        (mrscAmbientGraph r s c μ).dir e = .east}
    have hcard_ge : 2 ≤ mrscEin r s c μ ((v : ℤ), i₀) := by
      rw [mrscEin_eq_card_edges, Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr
        ⟨⟨e₀, htgt₀, rfl⟩, ⟨e₁, htgt₁, rfl⟩, fun h' ↦ hne_e (Subtype.mk.inj h')⟩
    omega
  · omega

theorem SameMrscGraph.le_rskDiagram_iff {r s c k : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam μ : YoungDiagram} (h : SameMrscGraph r s c lam μ) :
    lam ≤ rskDiagram r s k ↔ μ ≤ rskDiagram r s k :=
  ⟨le_rskDiagram_of_sameMrscGraph hr hs h, le_rskDiagram_of_sameMrscGraph hr hs h.symm⟩

theorem irsc_le_rskDiagram_iff {r s c k : ℕ} (hr : 0 < r) (hs : 0 < s) (lam : YoungDiagram) :
    irsc r s c lam ≤ rskDiagram r s k ↔ lam ≤ rskDiagram r s k :=
  (sameMrscGraph_irsc lam).le_rskDiagram_iff hr hs |>.symm

private theorem cutoffTreeDist_congr_eq {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam μ : YoungDiagram} (h : μ = lam)
    (hle : lam ≤ rskDiagram r s k) (hμ_le : μ ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) (hm : IsMrscVert r s c μ u.1) :
    cutoffTreeDist hr hs hk hc_dvd hμ_le ⟨u.1, hm, u.2.2⟩ =
      cutoffTreeDist hr hs hk hc_dvd hle u := by
  subst h
  exact congrArg (cutoffTreeDist hr hs hk hc_dvd hle) (Subtype.ext rfl)

/-- `irsc` preserves first-arrival tree distances from `cutoffRoot` on `M^{\le k}` for every
valid cutoff `k = r * s * k₁` (`c ∣ k₁`, `lam ≤ rskDiagram r s k`). -/
theorem cutoffTreeDist_irsc_eq {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (hμ_le : irsc r s c lam ≤ rskDiagram r s k) (u : CutoffVert r s c lam k) :
    cutoffTreeDist hr hs hk hc_dvd hμ_le
        ⟨u.1, (congrFun (sameMrscGraph_irsc lam).isMrscVert_eq u.1).mp u.2.1, u.2.2⟩ =
      cutoffTreeDist hr hs hk hc_dvd hle u := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hirsc0 : irsc r s 0 lam = lam := by unfold irsc; simp
    exact cutoffTreeDist_congr_eq hr hs hk hc_dvd hirsc0 hle hμ_le u
      ((congrFun (sameMrscGraph_irsc lam).isMrscVert_eq u.1).mp u.2.1)
  · set μ := irsc r s c lam
    have hsame : SameMrscGraph r s c lam μ := sameMrscGraph_irsc lam
    let d_push : CutoffVert r s c μ k → ℕ := fun v_μ ↦
      cutoffTreeDist hr hs hk hc_dvd hle
        ⟨v_μ.1, (congrFun hsame.isMrscVert_eq v_μ.1).mpr v_μ.2.1, v_μ.2.2⟩
    have hroot : d_push (cutoffRoot hr hs hk hc_dvd hμ_le) = 0 := by
      dsimp only [d_push]
      rw [show (⟨(cutoffRoot hr hs hk hc_dvd hμ_le).1,
            (congrFun hsame.isMrscVert_eq _).mpr (cutoffRoot hr hs hk hc_dvd hμ_le).2.1,
            (cutoffRoot hr hs hk hc_dvd hμ_le).2.2⟩ : CutoffVert r s c lam k) =
          cutoffRoot hr hs hk hc_dvd hle from Subtype.ext
            ((cutoffRoot_coe hr hs hk hc_dvd hμ_le).trans
              (cutoffRoot_coe hr hs hk hc_dvd hle).symm),
        cutoffTreeDist_root]
    have hstep : ∀ e_μ ∈ cutoffTreeEdges hr hs hk hc_dvd hμ_le,
        d_push ((cutoffGraph r s c μ k).tgt e_μ) =
          d_push ((cutoffGraph r s c μ k).src e_μ) + 1 := by
      intro e_μ he_μ
      obtain ⟨hv_ne_μ, hhd_μ⟩ :=
        head?_mrscArrivalWord_eq_of_mem_cutoffTreeEdges hr hs hk hc_dvd hμ_le he_μ
      set v_μ := (cutoffGraph r s c μ k).tgt e_μ
      let v_lam : CutoffVert r s c lam k :=
        ⟨v_μ.1, (congrFun hsame.isMrscVert_eq v_μ.1).mpr v_μ.2.1, v_μ.2.2⟩
      have hv_ne_lam : v_lam ≠ cutoffRoot hr hs hk hc_dvd hle := fun h ↦
        hv_ne_μ (Subtype.ext ((congrArg Subtype.val h).trans
          ((cutoffRoot_coe hr hs hk hc_dvd hle).trans
            (cutoffRoot_coe hr hs hk hc_dvd hμ_le).symm)))
      rw [mrscArrivalWord_irsc hr hs hc lam v_μ.1] at hhd_μ
      have hsrc_eq : ∀ {e_lam : CutoffEdge r s c lam k},
          (cutoffGraph r s c lam k).tgt e_lam = v_lam →
          e_lam.1.dir = e_μ.1.dir →
          (cutoffGraph r s c lam k).src e_lam =
            ⟨((cutoffGraph r s c μ k).src e_μ).1,
              (congrFun hsame.isMrscVert_eq _).mpr ((cutoffGraph r s c μ k).src e_μ).2.1,
              ((cutoffGraph r s c μ k).src e_μ).2.2⟩ := fun {e_lam} ht_lam hd_lam ↦
        Subtype.ext <| by
          rw [cutoffGraph_src_coe, cutoffGraph_src_coe]
          exact mrscAmbientGraph_src_eq_of_tgt_eq_of_dir_eq
            (by rw [← cutoffGraph_tgt_coe, ← cutoffGraph_tgt_coe, ht_lam]) hd_lam
      by_cases hsw : IsSwitchVert hr hs hk hc_dvd hle v_lam
      · have hmem_irsc : e_μ.1.dir ∈ irscWord r s c lam v_μ.1 := List.mem_of_head? hhd_μ
        have hmem_lam : e_μ.1.dir ∈ mrscArrivalWord r s c lam v_μ.1 :=
          (irscWord_perm_mrscArrivalWord r s c lam v_μ.1).subset hmem_irsc
        obtain ⟨e_lam, ht_lam, hd_lam⟩ : ∃ e_lam : CutoffEdge r s c lam k,
            (cutoffGraph r s c lam k).tgt e_lam = v_lam ∧ e_lam.1.dir = e_μ.1.dir := by
          rcases SEDir.eq_south_or_eq_east e_μ.1.dir with hS | hE
          · have hSin : 0 < mrscSin r s c lam v_μ.1 :=
              (count_south_mrscArrivalWord hr hs lam v_μ.1) ▸ List.count_pos_iff.mpr (hS ▸ hmem_lam)
            obtain ⟨e_lam, ht, hd⟩ :=
              exists_cutoffEdge_south_of_mrscSin_pos hr hs hk hc_dvd hle hv_ne_lam hSin
            exact ⟨e_lam, ht, hd.trans hS.symm⟩
          · have hEin : 0 < mrscEin r s c lam v_μ.1 :=
              (count_east_mrscArrivalWord hr hs lam v_μ.1) ▸ List.count_pos_iff.mpr (hE ▸ hmem_lam)
            obtain ⟨e_lam, ht, hd⟩ :=
              exists_cutoffEdge_east_of_mrscEin_pos hr hs (u := v_lam) hEin
            exact ⟨e_lam, ht, hd.trans hE.symm⟩
        have hdist := cutoffTreeDist_eq_succ_of_isSwitchVert hr hs hk hc_dvd hle hsw ht_lam
        rw [hsrc_eq ht_lam hd_lam] at hdist; exact hdist
      · have hnot_global : ¬ IsMrscSwitch r s c lam v_μ.1 :=
          (isMrscSwitch_iff_isSwitchVert hr hs hk hc_dvd hle v_lam).not.mpr hsw
        obtain ⟨e_lam, ⟨he_lam, ht_lam⟩, _⟩ :=
          (isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle).2.1 v_lam hv_ne_lam
        have hhd_lam := (head?_mrscArrivalWord_eq_of_mem_cutoffTreeEdges hr hs hk hc_dvd hle
          he_lam).2
        rw [ht_lam, ← irscWord_head?_of_not_isMrscSwitch hnot_global, hhd_μ, Option.some.injEq]
          at hhd_lam
        have hdist := cutoffTreeDist_tgt hr hs hk hc_dvd hle he_lam
        rw [ht_lam, hsrc_eq ht_lam hhd_lam.symm] at hdist; exact hdist
    have heq := directedTreeDist_eq_of_step
      (isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hμ_le) hstep hroot
      ⟨u.1, (congrFun hsame.isMrscVert_eq u.1).mp u.2.1, u.2.2⟩
    rw [← cutoffTreeDist_def] at heq
    exact heq.trans (congrArg (cutoffTreeDist hr hs hk hc_dvd hle) (Subtype.ext rfl))

theorem isMrscSwitch_irsc_iff {r s c : ℕ} (lam : YoungDiagram) (u : ℤ × ZMod c) :
    IsMrscSwitch r s c (irsc r s c lam) u ↔ IsMrscSwitch r s c lam u := by
  by_cases h : 0 < r ∧ 0 < s ∧ 0 < c
  · obtain ⟨hr, hs, hc⟩ := h
    let k₁ := c * (maxTopRightWeight r s lam + 1)
    let k := r * s * k₁
    have hk_eq : k = r * s * k₁ := rfl
    have hc_dvd : c ∣ k₁ := dvd_mul_right c _
    have hle_w : maxTopRightWeight r s lam ≤ k := by
      have h1 : maxTopRightWeight r s lam + 1 ≤ k₁ := Nat.le_mul_of_pos_left _ hc
      have h2 : k₁ ≤ k := Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hs)
      omega
    have hle : lam ≤ rskDiagram r s k := (maxTopRightWeight_le_iff hr hs).mp hle_w
    have hμ_le : irsc r s c lam ≤ rskDiagram r s k := (irsc_le_rskDiagram_iff hr hs lam).mpr hle
    have hsame := sameMrscGraph_irsc (r := r) (s := s) (c := c) lam
    by_cases hm : IsMrscVert r s c lam u
    · have hm_μ : IsMrscVert r s c (irsc r s c lam) u := (congrFun hsame.isMrscVert_eq u).mp hm
      by_cases hu_k : u.1 ≤ (k : ℤ)
      · rw [isMrscSwitch_iff_isSwitchVert hr hs hk_eq hc_dvd hμ_le ⟨u, hm_μ, hu_k⟩,
          isMrscSwitch_iff_isSwitchVert hr hs hk_eq hc_dvd hle ⟨u, hm, hu_k⟩,
          isSwitchVert_def, isSwitchVert_def]
        refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
        · constructor <;> intro hne heq <;> apply hne <;> apply Subtype.ext <;>
            exact (congrArg Subtype.val heq).trans
              ((cutoffRoot_coe ..).trans (cutoffRoot_coe ..).symm)
        · rw [hsame.mrscEin_eq u]
        · rw [hsame.mrscSin_eq u]
        · refine ⟨fun hdist hE hS ↦ ?_, fun hdist hE hS ↦ ?_⟩
          · have hE' : IsMrscVert r s c (irsc r s c lam) (u.1 - (s : ℤ), u.2 - 1) ∧
                (u.1 - (s : ℤ), u.2 - 1).1 ≤ (k : ℤ) :=
              ⟨(congrFun hsame.isMrscVert_eq _).mp hE.1, hE.2⟩
            have hS' : IsMrscVert r s c (irsc r s c lam) (u.1 + (r : ℤ), u.2 - 1) ∧
                (u.1 + (r : ℤ), u.2 - 1).1 ≤ (k : ℤ) :=
              ⟨(congrFun hsame.isMrscVert_eq _).mp hS.1, hS.2⟩
            have h1 := cutoffTreeDist_irsc_eq hr hs hk_eq hc_dvd hle hμ_le ⟨_, hE⟩
            have h2 := cutoffTreeDist_irsc_eq hr hs hk_eq hc_dvd hle hμ_le ⟨_, hS⟩
            rw [← h1, ← h2]
            exact hdist hE' hS'
          · have hE' : IsMrscVert r s c lam (u.1 - (s : ℤ), u.2 - 1) ∧
                (u.1 - (s : ℤ), u.2 - 1).1 ≤ (k : ℤ) :=
              ⟨(congrFun hsame.isMrscVert_eq _).mpr hE.1, hE.2⟩
            have hS' : IsMrscVert r s c lam (u.1 + (r : ℤ), u.2 - 1) ∧
                (u.1 + (r : ℤ), u.2 - 1).1 ≤ (k : ℤ) :=
              ⟨(congrFun hsame.isMrscVert_eq _).mpr hS.1, hS.2⟩
            have h1 := cutoffTreeDist_irsc_eq hr hs hk_eq hc_dvd hle hμ_le ⟨_, hE'⟩
            have h2 := cutoffTreeDist_irsc_eq hr hs hk_eq hc_dvd hle hμ_le ⟨_, hS'⟩
            have heq' := hdist hE' hS'
            rw [← h1, ← h2] at heq'
            simpa only using heq'
      · have hgt : (k : ℤ) < u.1 := not_le.mp hu_k
        exact iff_of_false
          (not_isMrscSwitch_of_gt_rskDiagram hr hs hμ_le (w := u.1) hgt u.2)
          (not_isMrscSwitch_of_gt_rskDiagram hr hs hle (w := u.1) hgt u.2)
    · have hm_μ : ¬ IsMrscVert r s c (irsc r s c lam) u :=
        fun h' ↦ hm ((congrFun hsame.isMrscVert_eq u).mpr h')
      exact iff_of_false (fun hsw ↦ hm_μ (isMrscVert_of_isMrscSwitch hsw))
        (fun hsw ↦ hm (isMrscVert_of_isMrscSwitch hsw))
  · have hirsc : irsc r s c lam = lam := by unfold irsc; exact dite_eq_right h
    rw [hirsc]

theorem isEasternVert_irsc_iff {r s c : ℕ} (lam : YoungDiagram) (u : ℤ × ZMod c) :
    IsEasternVert r s c (irsc r s c lam) u ↔ IsEasternVert r s c lam u := by
  by_cases h : 0 < r ∧ 0 < s ∧ 0 < c
  · simp only [isEasternVert_def, isMrscSwitch_irsc_iff, mrscArrivalWord_irsc h.1 h.2.1 h.2.2]
    exact and_congr_right fun hnot ↦ by rw [irscWord_head?_of_not_isMrscSwitch hnot]
  · have hirsc : irsc r s c lam = lam := by unfold irsc; exact dite_eq_right h
    rw [hirsc]

theorem isSouthernVert_irsc_iff {r s c : ℕ} (lam : YoungDiagram) (u : ℤ × ZMod c) :
    IsSouthernVert r s c (irsc r s c lam) u ↔ IsSouthernVert r s c lam u := by
  by_cases h : 0 < r ∧ 0 < s ∧ 0 < c
  · simp only [isSouthernVert_def, isMrscSwitch_irsc_iff, mrscArrivalWord_irsc h.1 h.2.1 h.2.2]
    exact and_congr_right fun hnot ↦ by rw [irscWord_head?_of_not_isMrscSwitch hnot]
  · have hirsc : irsc r s c lam = lam := by unfold irsc; exact dite_eq_right h
    rw [hirsc]

/-- `irsc r s c` is an involution on `YoungDiagram`. -/
theorem irsc_involutive (r s c : ℕ) (lam : YoungDiagram) :
    irsc r s c (irsc r s c lam) = lam := by
  by_cases h : 0 < r ∧ 0 < s ∧ 0 < c
  · refine mrscArrivalWord_injective (c := c) h.1 h.2.1 (funext fun u ↦ ?_)
    rw [mrscArrivalWord_irsc h.1 h.2.1 h.2.2]
    by_cases hsw : IsMrscSwitch r s c lam u
    · have hsw' : IsMrscSwitch r s c (irsc r s c lam) u := (isMrscSwitch_irsc_iff lam u).mpr hsw
      rw [irscWord_of_isMrscSwitch hsw', mrscArrivalWord_irsc h.1 h.2.1 h.2.2,
        irscWord_of_isMrscSwitch hsw, List.reverse_reverse]
    · have hsw' : ¬ IsMrscSwitch r s c (irsc r s c lam) u :=
        (isMrscSwitch_irsc_iff lam u).not.mpr hsw
      rw [irscWord_of_not_isMrscSwitch hsw', mrscArrivalWord_irsc h.1 h.2.1 h.2.2,
        irscWord_of_not_isMrscSwitch hsw]
      cases mrscArrivalWord r s c lam u <;> simp
  · have hirsc : irsc r s c lam = lam := by unfold irsc; exact dite_eq_right h
    rw [hirsc, hirsc]

theorem irsc_cCore_eq (r s c : ℕ) (lam : YoungDiagram) :
    cCore c (irsc r s c lam) = cCore c lam := by
  by_cases h : 0 < r ∧ 0 < s ∧ 0 < c
  · exact ((sameMrscGraph_irsc lam).cCore_eq h.1 h.2.1 h.2.2).symm
  · have hirsc : irsc r s c lam = lam := by unfold irsc; exact dite_eq_right h
    rw [hirsc]

theorem isCCoreOf_irsc_iff (r s c : ℕ) (lam μ : YoungDiagram) :
    IsCCoreOf c (irsc r s c lam) μ ↔ IsCCoreOf c lam μ := by
  rw [isCCoreOf_iff_eq_cCore, isCCoreOf_iff_eq_cCore, irsc_cCore_eq]

theorem irsc_card_eq (r s c : ℕ) (lam : YoungDiagram) : (irsc r s c lam).card = lam.card := by
  by_cases h : 0 < r ∧ 0 < s ∧ 0 < c
  · exact ((sameMrscGraph_irsc lam).card_eq h.1 h.2.1 h.2.2).symm
  · have hirsc : irsc r s c lam = lam := by unfold irsc; exact dite_eq_right h
    rw [hirsc]

theorem irsc_midStat_eq (r s c : ℕ) (lam : YoungDiagram) :
    midStat r s c (irsc r s c lam) = midStat r s c lam := by
  by_cases h : 0 < r ∧ 0 < s ∧ 0 < c
  · exact ((sameMrscGraph_irsc lam).midStat_eq h.1 h.2.1 h.2.2).symm
  · have hirsc : irsc r s c lam = lam := by unfold irsc; exact dite_eq_right h
    rw [hirsc]

theorem irsc_critPlus_add_critMinus_eq (r s c : ℕ) (lam : YoungDiagram) :
    critPlus r s c (irsc r s c lam) + critMinus r s c (irsc r s c lam) =
      critPlus r s c lam + critMinus r s c lam := by
  by_cases h : 0 < r ∧ 0 < s ∧ 0 < c
  · exact ((sameMrscGraph_irsc lam).critPlus_add_critMinus_eq h.1 h.2.1 h.2.2).symm
  · have hirsc : irsc r s c lam = lam := by unfold irsc; exact dite_eq_right h
    rw [hirsc]

/-- `irsc r s c` as an involutive self-equivalence of the $c$-core fiber
`{lam // IsCCoreOf c lam μ}`. -/
noncomputable def irscEquivParCore {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (μ : YoungDiagram) :
    {lam : YoungDiagram // IsCCoreOf c lam μ} ≃ {lam : YoungDiagram // IsCCoreOf c lam μ} where
  toFun lam := ⟨irsc r s c lam.1, by
    rw [isCCoreOf_iff_eq_cCore, ← (sameMrscGraph_irsc lam.1).cCore_eq hr hs hc]
    exact (isCCoreOf_iff_eq_cCore c lam.1 μ).mp lam.2⟩
  invFun lam := ⟨irsc r s c lam.1, (isCCoreOf_irsc_iff r s c lam.1 μ).mpr lam.2⟩
  left_inv lam := Subtype.ext (irsc_involutive r s c lam.1)
  right_inv lam := Subtype.ext (irsc_involutive r s c lam.1)

@[simp, grind =] theorem irscEquivParCore_apply_coe {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (μ : YoungDiagram) (lam : {lam : YoungDiagram // IsCCoreOf c lam μ}) :
    (irscEquivParCore hr hs hc μ lam).1 = irsc r s c lam.1 := by
  unfold irscEquivParCore; rfl

/-! ### 3. Local list inversion counts and `critPlus` sum (for Proposition 6.10) -/

theorem listInvCount_reverse_add (l : List SEDir) :
    SEDir.listInvCount l.reverse + SEDir.listInvCount l = l.count .east * l.count .south := by
  have hES : SEDir.east ≠ .south := by decide
  have hSE : SEDir.south ≠ .east := hES.symm
  induction l with
  | nil => simp
  | cons d tl ih =>
    rw [List.reverse_cons, SEDir.listInvCount_append]
    cases d
    · simp only [SEDir.listInvCount_cons_south, SEDir.listInvCount_nil, List.count_reverse,
        List.count_cons_self, List.count_cons_of_ne hSE, List.count_nil, add_zero, zero_add,
        mul_one]
      rw [Nat.mul_add_one]; omega
    · simp only [SEDir.listInvCount_cons_east, SEDir.listInvCount_nil, List.count_reverse,
        List.count_cons_self, List.count_cons_of_ne hES, List.count_nil, add_zero, mul_zero]
      rw [Nat.add_one_mul]; omega

theorem listInvCount_cons_east_tail_reverse_add (tl : List SEDir) :
    SEDir.listInvCount (.east :: tl.reverse) + SEDir.listInvCount (.east :: tl) =
      (SEDir.east :: tl).count .east * (SEDir.east :: tl).count .south +
        (SEDir.east :: tl).count .south := by
  have hES : SEDir.east ≠ .south := by decide
  simp only [SEDir.listInvCount_cons_east, List.count_reverse, List.count_cons_self,
    List.count_cons_of_ne hES]
  have h := listInvCount_reverse_add tl
  rw [Nat.add_one_mul]; omega

theorem listInvCount_cons_south_tail_reverse_add (tl : List SEDir) :
    SEDir.listInvCount (.south :: tl.reverse) + SEDir.listInvCount (.south :: tl) +
        (SEDir.south :: tl).count .east =
      (SEDir.south :: tl).count .east * (SEDir.south :: tl).count .south := by
  have hSE : SEDir.south ≠ .east := by decide
  simp only [SEDir.listInvCount_cons_south, List.count_cons_self, List.count_cons_of_ne hSE]
  have h := listInvCount_reverse_add tl
  rw [Nat.mul_add_one]; omega

theorem listInvCount_cons_tail_reverse_add (d : SEDir) (tl : List SEDir) :
    (SEDir.listInvCount (d :: tl.reverse) : ℤ) + (SEDir.listInvCount (d :: tl) : ℤ) =
      ((d :: tl).count .east * (d :: tl).count .south : ℕ) +
        match d with
        | .east => ((d :: tl).count .south : ℤ)
        | .south => -((d :: tl).count .east : ℤ) := by
  cases d
  · have h := listInvCount_cons_south_tail_reverse_add tl; dsimp only; omega
  · have h := listInvCount_cons_east_tail_reverse_add tl; dsimp only; omega

theorem listInvCount_mrscArrivalWord_irsc_add_of_isMrscSwitch {r s c : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hc : 0 < c) {lam : YoungDiagram} {u : ℤ × ZMod c}
    (hsw : IsMrscSwitch r s c lam u) :
    SEDir.listInvCount (mrscArrivalWord r s c (irsc r s c lam) u) +
        SEDir.listInvCount (mrscArrivalWord r s c lam u) =
      mrscEin r s c lam u * mrscSin r s c lam u := by
  rw [mrscArrivalWord_irsc hr hs hc, irscWord_of_isMrscSwitch hsw, listInvCount_reverse_add,
    count_east_mrscArrivalWord hr hs, count_south_mrscArrivalWord hr hs]

theorem listInvCount_mrscArrivalWord_irsc_add_of_isEasternVert {r s c : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hc : 0 < c) {lam : YoungDiagram} {u : ℤ × ZMod c}
    (hE : IsEasternVert r s c lam u) :
    SEDir.listInvCount (mrscArrivalWord r s c (irsc r s c lam) u) +
        SEDir.listInvCount (mrscArrivalWord r s c lam u) =
      mrscEin r s c lam u * mrscSin r s c lam u + mrscSin r s c lam u := by
  obtain ⟨hnot, hhd⟩ := (isEasternVert_def r s c lam u).mp hE
  rw [mrscArrivalWord_irsc hr hs hc, irscWord_of_not_isMrscSwitch hnot]
  cases hw : mrscArrivalWord r s c lam u with
  | nil => rw [hw] at hhd; simp at hhd
  | cons d tl =>
    rw [hw, List.head?_cons, Option.some.injEq] at hhd; subst hhd
    rw [listInvCount_cons_east_tail_reverse_add, ← hw, count_east_mrscArrivalWord hr hs,
      count_south_mrscArrivalWord hr hs]

theorem listInvCount_mrscArrivalWord_irsc_add_of_isSouthernVert {r s c : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hc : 0 < c) {lam : YoungDiagram} {u : ℤ × ZMod c}
    (hS : IsSouthernVert r s c lam u) :
    SEDir.listInvCount (mrscArrivalWord r s c (irsc r s c lam) u) +
        SEDir.listInvCount (mrscArrivalWord r s c lam u) + mrscEin r s c lam u =
      mrscEin r s c lam u * mrscSin r s c lam u := by
  obtain ⟨hnot, hhd⟩ := (isSouthernVert_def r s c lam u).mp hS
  rw [mrscArrivalWord_irsc hr hs hc, irscWord_of_not_isMrscSwitch hnot]
  cases hw : mrscArrivalWord r s c lam u with
  | nil => rw [hw] at hhd; simp at hhd
  | cons d tl =>
    rw [hw, List.head?_cons, Option.some.injEq] at hhd; subst hhd
    rw [← count_east_mrscArrivalWord hr hs, ← count_south_mrscArrivalWord hr hs, hw]
    exact listInvCount_cons_south_tail_reverse_add tl

theorem listInvCount_mrscArrivalWord_irsc_add_of_isSouthernVert_int {r s c : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hc : 0 < c) {lam : YoungDiagram} {u : ℤ × ZMod c}
    (hS : IsSouthernVert r s c lam u) :
    (SEDir.listInvCount (mrscArrivalWord r s c (irsc r s c lam) u) : ℤ) +
        (SEDir.listInvCount (mrscArrivalWord r s c lam u) : ℤ) =
      ((mrscEin r s c lam u * mrscSin r s c lam u : ℕ) : ℤ) - (mrscEin r s c lam u : ℤ) := by
  have h := listInvCount_mrscArrivalWord_irsc_add_of_isSouthernVert hr hs hc hS
  omega

theorem listInvCount_mrscArrivalWord_eq_zero_of_gt_rskDiagram {r s c k : ℕ}
    (hr : 0 < r) (hs : 0 < s) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : ℤ × ZMod c} (hgt : (k : ℤ) < u.1) :
    SEDir.listInvCount (mrscArrivalWord r s c lam u) = 0 := by
  rw [show u = (u.1, u.2) from rfl,
    mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram hr hs hle hgt,
    boringArrivalWord_def]
  split_ifs <;> rfl

theorem critPlus_eq_sum_range_listInvCount {r s c k : ℕ} (hr : 0 < r) (hs : 0 < s) [NeZero c]
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    critPlus r s c lam =
      ∑ v ∈ Finset.range (k + 1), ∑ i : ZMod c,
        SEDir.listInvCount (mrscArrivalWord r s c lam ((v : ℤ), i)) := by
  let V := max k (s * lam.rowLen 0 + r * lam.colLen 0)
  rw [critPlus_eq_sum_range_invCount_arrivalWordSeq r s c lam (V := V) (le_max_right k _)]
  simp_rw [← listInvCount_mrscArrivalWord_eq_invCount hr hs lam _]
  exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left k _))) fun v hv hnv ↦
    Finset.sum_eq_zero fun i _ ↦ listInvCount_mrscArrivalWord_eq_zero_of_gt_rskDiagram hr hs hle
      (by simp only [Finset.mem_range, not_lt] at hv hnv
          change (k : ℤ) < (v : ℤ); exact_mod_cast hnv)).symm

end Papers.arxiv_2208_09310
end
