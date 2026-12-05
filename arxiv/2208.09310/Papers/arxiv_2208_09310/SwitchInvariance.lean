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

public import Papers.arxiv_2208_09310.SwitchVertices

import Mathlib.Tactic.Linarith

/-!
# Cutoff Invariance and Global Switch, Eastern, and Southern Vertices

Formalizes cutoff tree lifting across `k ≤ k'`, non-switch status above weight `k`, full
cutoff-$k$ invariance of `IsSwitchVert`, and the cutoff-independent global predicates
`IsMrscSwitch`, `IsEasternVert`, and `IsSouthernVert` from §§5.2 and 6.3 of Eve Vidalis,
*A Combinatorial Proof of Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`).

## Main declarations

- `mem_cutoffTreeEdges_of_le`, `cutoffTreeDist_eq_add_of_le`, `isSwitchVert_iff_of_le`: lifting
  first-arrival tree edges and tree distances across `k ≤ k'`, and switch invariance.
- `not_isSwitchVert_of_gt_cutoff`, `isSwitchVert_iff_of_cutoff`: no vertex of weight `> k` is a
  switch, and `IsSwitchVert` is independent of any valid cutoff `k`.
- `IsMrscSwitch`, `IsEasternVert`, `IsSouthernVert`, `isMrscSwitch_iff_isSwitchVert`,
  `not_isMrscSwitch_of_gt_rskDiagram`, `isEasternVert_iff_isCutoffEastern`,
  `isSouthernVert_iff_isCutoffSouthern`: cutoff-independent global vertex classification on
  `ℤ × ZMod c`.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §§5.2 & 6.3)

- Def. 5.6 (`L1921–1925`): `IsMrscSwitch`, `IsEasternVert`, `IsSouthernVert`, cutoff invariance
  `isSwitchVert_iff_of_cutoff`.
- Prop. 6.10 non-switch check above `k` (`L2439`): `not_isSwitchVert_of_gt_cutoff`,
  `not_isMrscSwitch_of_gt_rskDiagram`.

## Formalization notes
None (see `SwitchVertices.lean` and `InvolutionExamples.lean` for the Definition 5.6 incoming-edge
erratum).
-/

public section
open scoped BigOperators Graph

namespace Papers.arxiv_2208_09310
open YoungDiagram

private theorem filter_map_eq {α β : Type*} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).filter p = (l.filter (fun a ↦ p (f a))).map f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.filter_cons, ih]; split_ifs <;> rfl

/-! ### 1. Lifting cutoff trees across `k ≤ k'`, non-switches above `k`, and `k`-invariance -/

/-- Under `k ≤ k'`, every tree edge in `cutoffTreeEdges k` lifts directly to `cutoffTreeEdges k'`.
-/
theorem mem_cutoffTreeEdges_of_le {r s c k k₁ k' k₁' : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hk' : k' = r * s * k₁') (hc_dvd : c ∣ k₁) (hc_dvd' : c ∣ k₁')
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) (hle' : lam ≤ rskDiagram r s k')
    (hle_k₁ : k₁ ≤ k₁') {e : CutoffEdge r s c lam k}
    (he : e ∈ cutoffTreeEdges hr hs hk hc_dvd hle) :
    (⟨e.1, e.2.1.trans (by exact_mod_cast (by rw [hk, hk']; gcongr)),
      e.2.2.trans (by exact_mod_cast (by rw [hk, hk']; gcongr))⟩ : CutoffEdge r s c lam k') ∈
      cutoffTreeEdges hr hs hk' hc_dvd' hle' := by
  have hk_le : (k : ℤ) ≤ (k' : ℤ) := by exact_mod_cast (by rw [hk, hk']; gcongr)
  let e' : CutoffEdge r s c lam k' := ⟨e.1, e.2.1.trans hk_le, e.2.2.trans hk_le⟩
  obtain ⟨v, hv, hhd⟩ := (mem_cutoffTreeEdges_iff hr hs hk hc_dvd hle e).mp he
  let v' : CutoffVert r s c lam k' := ⟨v.1, v.2.1, v.2.2.trans hk_le⟩
  have htgt_v : (cutoffGraph r s c lam k).tgt e = v :=
    ((isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).isArrivalAssignment v).2 e |>.mp
      (List.mem_of_head? hhd)
  have hne_k : v.1 ≠ ((k : ℤ), 0) := fun h ↦
    hv (Subtype.ext (h.trans (cutoffRoot_coe hr hs hk hc_dvd hle).symm))
  have hv'_ne : v' ≠ cutoffRoot hr hs hk' hc_dvd' hle' := fun h ↦ by
    have hv'_val : v.1 = ((k' : ℤ), 0) :=
      (congrArg Subtype.val h).trans (cutoffRoot_coe hr hs hk' hc_dvd' hle')
    rcases eq_or_lt_of_le hle_k₁ with rfl | hk1_lt
    · exact hne_k (hv'_val.trans (by rw [hk, hk']))
    · have : (k : ℤ) < (k' : ℤ) := by
        rw [hk, hk']; exact_mod_cast Nat.mul_lt_mul_of_pos_left hk1_lt (Nat.mul_pos hr hs)
      have := congrArg Prod.fst hv'_val; linarith [v.2.2]
  have hpair : ∀ (m : ℕ) (hm : m = r * s * k₁ ∨ m = r * s * k₁') (hml : lam ≤ rskDiagram r s m)
      (k_m : ℕ) (hk_m : m = r * s * k_m) (w : CutoffVert r s c lam m),
      (((cutoffGraph r s c lam m).toDirectedMultigraph.tourArrivalList
        (cutoffTour hr hs hk_m hml) w).map fun a ↦ boundaryEdgeIndex a.1).Pairwise (· < ·) := by
    intro m _ hml k_m hk_m w
    rw [DirectedMultigraph.tourArrivalList_eq_filter, filter_map_eq, List.map_map]
    exact List.pairwise_map.mpr <| ((List.pairwise_lt_finRange _).filter _).imp fun {a b} hab ↦ by
      change a.1 < b.1 at hab
      simp only [Function.comp_apply, cutoffTour_apply_coe, mrscTour_apply,
        boundaryEdgeIndex_boundaryTour]; omega
  have hfirst_k : ∀ e₀ : CutoffEdge r s c lam k, (cutoffGraph r s c lam k).tgt e₀ = v →
      boundaryEdgeIndex e.1 ≤ boundaryEdgeIndex e₀.1 := fun e₀ he₀ ↦ by
    have he₀_mem : e₀ ∈ (cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList
        (cutoffTour hr hs hk hle) v :=
      (((isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).isArrivalAssignment v).2 e₀).mpr
        he₀
    have hp := hpair k (Or.inl hk) hle k₁ hk v
    cases hl : (cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList
        (cutoffTour hr hs hk hle) v with
    | nil => rw [hl] at hhd; simp at hhd
    | cons a tl =>
      rw [hl, List.head?_cons, Option.some.injEq] at hhd; subst hhd; rw [hl] at he₀_mem hp
      rcases List.mem_cons.mp he₀_mem with rfl | he₀_tl
      · exact le_rfl
      · rw [List.map_cons] at hp
        exact ((List.pairwise_cons.mp hp).1 _ (List.mem_map_of_mem he₀_tl)).le
  have htgt_e' : (cutoffGraph r s c lam k').tgt e' = v' := Subtype.ext <| by
    rw [cutoffGraph_tgt_coe]; have h := congrArg Subtype.val htgt_v; rwa [cutoffGraph_tgt_coe] at h
  have he'_mem : e' ∈ (cutoffGraph r s c lam k').toDirectedMultigraph.tourArrivalList
      (cutoffTour hr hs hk' hle') v' :=
    (((isAnchoredEulerianTour_cutoffTour hr hs hk' hc_dvd' hle').isArrivalAssignment v').2 e').mpr
      htgt_e'
  have hp' := hpair k' (Or.inr hk') hle' k₁' hk' v'
  refine (mem_cutoffTreeEdges_iff hr hs hk' hc_dvd' hle' e').mpr ⟨v', hv'_ne, ?_⟩
  cases hl' : (cutoffGraph r s c lam k').toDirectedMultigraph.tourArrivalList
      (cutoffTour hr hs hk' hle') v' with
  | nil => rw [hl'] at he'_mem; simp at he'_mem
  | cons b tl' =>
    have hb_tgt : (cutoffGraph r s c lam k').tgt b = v' :=
      (((isAnchoredEulerianTour_cutoffTour hr hs hk' hc_dvd' hle').isArrivalAssignment v').2 b).mp
        (by rw [hl']; exact List.mem_cons_self)
    have ht_b : (mrscAmbientGraph r s c lam).tgt b.1 = v.1 := by
      simpa [cutoffGraph_tgt_coe] using congrArg Subtype.val hb_tgt
    have hb_le_e' : boundaryEdgeIndex b.1 ≤ boundaryEdgeIndex e'.1 := by
      rw [hl'] at he'_mem hp'
      rcases List.mem_cons.mp he'_mem with rfl | he'_tl
      · exact le_rfl
      · rw [List.map_cons] at hp'
        exact ((List.pairwise_cons.mp hp').1 _ (List.mem_map_of_mem he'_tl)).le
    have he'_le_b : boundaryEdgeIndex e'.1 ≤ boundaryEdgeIndex b.1 :=
      hfirst_k ⟨b.1, tgt_cutoff_src_le_of_ne_root hr hs hk hc_dvd hle (ht_b ▸ v.2.2)
        (ht_b ▸ hne_k), ht_b ▸ v.2.2⟩ (Subtype.ext (by rw [cutoffGraph_tgt_coe]; exact ht_b))
    rw [show b = e' from Subtype.ext ((bijective_boundaryEdgeIndex lam).1 (by omega)),
      List.head?_cons]

private def liftDirectedWalkOfLe {r s c k k₁ k' k₁' : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hk' : k' = r * s * k₁') (hc_dvd : c ∣ k₁) (hc_dvd' : c ∣ k₁')
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) (hle' : lam ≤ rskDiagram r s k')
    (hle_k₁ : k₁ ≤ k₁') :
    ∀ {a b : CutoffVert r s c lam k},
      (cutoffGraph r s c lam k).toDirectedMultigraph.DirectedWalk
        (cutoffTreeEdges hr hs hk hc_dvd hle) a b →
      (cutoffGraph r s c lam k').toDirectedMultigraph.DirectedWalk
        (cutoffTreeEdges hr hs hk' hc_dvd' hle')
        ⟨a.1, a.2.1, a.2.2.trans (by exact_mod_cast (by rw [hk, hk']; gcongr))⟩
        ⟨b.1, b.2.1, b.2.2.trans (by exact_mod_cast (by rw [hk, hk']; gcongr))⟩
  | _, _, .nil _ => .nil _
  | _, _, .cons e he hs_e ht_e rest =>
    .cons ⟨e.1, e.2.1.trans (by exact_mod_cast (by rw [hk, hk']; gcongr)),
        e.2.2.trans (by exact_mod_cast (by rw [hk, hk']; gcongr))⟩
      (mem_cutoffTreeEdges_of_le hr hs hk hk' hc_dvd hc_dvd' hle hle' hle_k₁ he)
      (Subtype.ext <| by
        rw [cutoffGraph_src_coe]
        simpa [cutoffGraph_src_coe] using congrArg Subtype.val hs_e)
      (Subtype.ext <| by
        rw [cutoffGraph_tgt_coe]
        simpa [cutoffGraph_tgt_coe] using congrArg Subtype.val ht_e)
      (liftDirectedWalkOfLe hr hs hk hk' hc_dvd hc_dvd' hle hle' hle_k₁ rest)

private theorem length_liftDirectedWalkOfLe {r s c k k₁ k' k₁' : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hk' : k' = r * s * k₁') (hc_dvd : c ∣ k₁) (hc_dvd' : c ∣ k₁')
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) (hle' : lam ≤ rskDiagram r s k')
    (hle_k₁ : k₁ ≤ k₁') {a b : CutoffVert r s c lam k}
    (w : (cutoffGraph r s c lam k).toDirectedMultigraph.DirectedWalk
      (cutoffTreeEdges hr hs hk hc_dvd hle) a b) :
    (liftDirectedWalkOfLe hr hs hk hk' hc_dvd hc_dvd' hle hle' hle_k₁ w).length = w.length := by
  induction w with
  | nil _ => dsimp only [liftDirectedWalkOfLe]; rfl
  | cons _ _ _ _ _ ih =>
    dsimp only [liftDirectedWalkOfLe]
    rw [DirectedMultigraph.DirectedWalk.length_cons, DirectedMultigraph.DirectedWalk.length_cons,
      ih]

/-- Under `k ≤ k'`, `cutoffTreeDist k' u' = (k₁' - k₁) * s + cutoffTreeDist k u`. -/
theorem cutoffTreeDist_eq_add_of_le {r s c k k₁ k' k₁' : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hk' : k' = r * s * k₁') (hc_dvd : c ∣ k₁) (hc_dvd' : c ∣ k₁')
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) (hle' : lam ≤ rskDiagram r s k')
    (hle_k₁ : k₁ ≤ k₁') (u : CutoffVert r s c lam k) :
    cutoffTreeDist hr hs hk' hc_dvd' hle'
        ⟨u.1, u.2.1, u.2.2.trans (by exact_mod_cast (by rw [hk, hk']; gcongr))⟩ =
      (k₁' - k₁) * s + cutoffTreeDist hr hs hk hc_dvd hle u := by
  have hk_le : (k : ℤ) ≤ (k' : ℤ) := by exact_mod_cast (by rw [hk, hk']; gcongr)
  let rt_k : CutoffVert r s c lam k := cutoffRoot hr hs hk hc_dvd hle
  let rt_k' : CutoffVert r s c lam k' := ⟨rt_k.1, rt_k.2.1, rt_k.2.2.trans hk_le⟩
  obtain ⟨hm, hdist_rt⟩ := cutoffTreeDist_le_yAxis hr hs hk hk' hc_dvd hc_dvd' hle hle' hle_k₁
    ((k₁' - k₁) * s) le_rfl
  have hrt_eq : (⟨((k' : ℤ) - (((k₁' - k₁) * s : ℕ) : ℤ) * r,
      (((k₁' - k₁) * s : ℕ) : ZMod c)), hm⟩ : CutoffVert r s c lam k') = rt_k' := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change (k' : ℤ) - (((k₁' - k₁) * s : ℕ) : ℤ) * r = rt_k'.1.1
      rw [show rt_k'.1 = ((k : ℤ), 0) from cutoffRoot_coe hr hs hk hc_dvd hle,
        Nat.cast_mul (k₁' - k₁) s, Nat.cast_sub hle_k₁, hk, hk']; push_cast; ring
    · change (((k₁' - k₁) * s : ℕ) : ZMod c) = rt_k'.1.2
      rw [show rt_k'.1 = ((k : ℤ), 0) from cutoffRoot_coe hr hs hk hc_dvd hle]
      obtain ⟨qc, hqc⟩ := hc_dvd; obtain ⟨qc', hqc'⟩ := hc_dvd'
      rw [Nat.cast_mul (k₁' - k₁) s, Nat.cast_sub hle_k₁, hqc, hqc']; simp
  rw [hrt_eq] at hdist_rt
  have hT := isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle
  have hT' := isOutArborescence_cutoffTreeEdges hr hs hk' hc_dvd' hle'
  obtain ⟨w_rt⟩ :=
    ((cutoffGraph r s c lam k').toDirectedMultigraph.reachesIn_iff_nonempty_directedWalk
      _ _ rt_k').mp (hT'.2.2 rt_k')
  obtain ⟨w_u⟩ :=
    ((cutoffGraph r s c lam k).toDirectedMultigraph.reachesIn_iff_nonempty_directedWalk
      _ _ u).mp (hT.2.2 u)
  let hw_tot := w_rt.append (liftDirectedWalkOfLe hr hs hk hk' hc_dvd hc_dvd' hle hle' hle_k₁ w_u)
  rw [cutoffTreeDist_def, directedTreeDist_eq_length hT' hw_tot]
  dsimp only [hw_tot]
  rw [DirectedMultigraph.DirectedWalk.length_append, length_liftDirectedWalkOfLe,
    ← directedTreeDist_eq_length hT' w_rt, ← cutoffTreeDist_def, hdist_rt,
    ← directedTreeDist_eq_length hT w_u, ← cutoffTreeDist_def]

/-- Under `k ≤ k'`, `IsSwitchVert` is invariant between `cutoffGraph k` and `cutoffGraph k'`. -/
theorem isSwitchVert_iff_of_le {r s c k k₁ k' k₁' : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hk' : k' = r * s * k₁') (hc_dvd : c ∣ k₁) (hc_dvd' : c ∣ k₁')
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) (hle' : lam ≤ rskDiagram r s k')
    (hle_k₁ : k₁ ≤ k₁') (u : CutoffVert r s c lam k) :
    IsSwitchVert hr hs hk' hc_dvd' hle'
        ⟨u.1, u.2.1, u.2.2.trans (by exact_mod_cast (by rw [hk, hk']; gcongr))⟩ ↔
      IsSwitchVert hr hs hk hc_dvd hle u := by
  have hk_le : (k : ℤ) ≤ (k' : ℤ) := by exact_mod_cast (by rw [hk, hk']; gcongr)
  rcases eq_or_lt_of_le hle_k₁ with rfl | hk1_lt
  · obtain rfl : k = k' := by rw [hk, hk']
    rw [show (⟨u.1, u.2.1, u.2.2.trans hk_le⟩ : CutoffVert r s c lam k) = u from Subtype.ext rfl]
  · have hrt_ne : ∀ {x : CutoffVert r s c lam k}, x ≠ cutoffRoot hr hs hk hc_dvd hle →
        (⟨x.1, x.2.1, x.2.2.trans hk_le⟩ : CutoffVert r s c lam k') ≠
          cutoffRoot hr hs hk' hc_dvd' hle' := fun {x} _ h ↦ by
      have h1 := congrArg (fun z : CutoffVert r s c lam k' ↦ z.1.1) h
      simp only [cutoffRoot_coe] at h1
      have : (k : ℤ) < (k' : ℤ) := by
        rw [hk, hk']; exact_mod_cast Nat.mul_lt_mul_of_pos_left hk1_lt (Nat.mul_pos hr hs)
      linarith [x.2.2]
    rw [isSwitchVert_def, isSwitchVert_def]
    constructor
    · intro ⟨hne', hE_pos, hS_pos, hdist'⟩
      by_cases hu_rt : u = cutoffRoot hr hs hk hc_dvd hle
      · exfalso
        have hu_eq : u.1 = ((k : ℤ), 0) := by rw [hu_rt, cutoffRoot_coe]
        have hS1 : 1 ≤ (k₁' - k₁) * s := Nat.mul_pos (Nat.sub_pos_of_lt hk1_lt) hs
        obtain ⟨hm_y, hdist_y⟩ := cutoffTreeDist_le_yAxis hr hs hk hk' hc_dvd hc_dvd' hle hle'
          hle_k₁ ((k₁' - k₁) * s - 1) (Nat.sub_le _ 1)
        have heS_eq : ((k' : ℤ) - (((k₁' - k₁) * s - 1 : ℕ) : ℤ) * r,
            (((k₁' - k₁) * s - 1 : ℕ) : ZMod c)) = (u.1.1 + (r : ℤ), u.1.2 - 1) := by
          rw [hu_eq]; apply Prod.ext
          · rw [Nat.cast_sub hS1, Nat.cast_mul (k₁' - k₁) s, Nat.cast_sub hle_k₁, hk, hk']
            push_cast; ring
          · obtain ⟨qc, hqc⟩ := hc_dvd; obtain ⟨qc', hqc'⟩ := hc_dvd'
            have hcast : (((k₁' - k₁) * s - 1 : ℕ) : ℤ) =
                (c : ℤ) * (((qc' : ℤ) - qc) * s) - 1 := by
              rw [Int.ofNat_sub hS1, Nat.cast_mul (k₁' - k₁) s, Int.ofNat_sub hle_k₁, hqc, hqc']
              push_cast; ring
            dsimp only; rw [← Int.cast_natCast ((k₁' - k₁) * s - 1), hcast]; simp
        obtain ⟨eE, htE, hdE⟩ := exists_cutoffEdge_east_of_mrscEin_pos (k := k) hr hs hE_pos
        have hsE := mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c) hdE
        rw [← cutoffGraph_tgt_coe, htE, ← cutoffGraph_src_coe] at hsE
        let vE : CutoffVert r s c lam k := (cutoffGraph r s c lam k).src eE
        have hvE_eq : vE.1 = (u.1.1 - (s : ℤ), u.1.2 - 1) := by dsimp only [vE]; exact hsE
        have hE_vert : IsMrscVert r s c lam (u.1.1 - (s : ℤ), u.1.2 - 1) ∧
            (u.1.1 - (s : ℤ), u.1.2 - 1).1 ≤ (k' : ℤ) :=
          hvE_eq ▸ ⟨vE.2.1, vE.2.2.trans hk_le⟩
        have hS_vert : IsMrscVert r s c lam (u.1.1 + (r : ℤ), u.1.2 - 1) ∧
            (u.1.1 + (r : ℤ), u.1.2 - 1).1 ≤ (k' : ℤ) := heS_eq ▸ hm_y
        have hdist_eq := hdist' hE_vert hS_vert
        have hleft := cutoffTreeDist_eq_add_of_le hr hs hk hk' hc_dvd hc_dvd' hle hle' hle_k₁ vE
        rw [show (⟨(u.1.1 - (s : ℤ), u.1.2 - 1), hE_vert⟩ : CutoffVert r s c lam k') =
            ⟨vE.1, vE.2.1, vE.2.2.trans hk_le⟩ from Subtype.ext hvE_eq.symm, hleft,
          show (⟨(u.1.1 + (r : ℤ), u.1.2 - 1), hS_vert⟩ : CutoffVert r s c lam k') =
            ⟨_, hm_y⟩ from Subtype.ext heS_eq.symm, hdist_y] at hdist_eq
        omega
      · refine ⟨hu_rt, hE_pos, hS_pos, fun hE hS ↦ ?_⟩
        have hE' : IsMrscVert r s c lam (u.1.1 - (s : ℤ), u.1.2 - 1) ∧
            (u.1.1 - (s : ℤ), u.1.2 - 1).1 ≤ (k' : ℤ) := ⟨hE.1, hE.2.trans hk_le⟩
        have hS' : IsMrscVert r s c lam (u.1.1 + (r : ℤ), u.1.2 - 1) ∧
            (u.1.1 + (r : ℤ), u.1.2 - 1).1 ≤ (k' : ℤ) := ⟨hS.1, hS.2.trans hk_le⟩
        have h1 := cutoffTreeDist_eq_add_of_le hr hs hk hk' hc_dvd hc_dvd' hle hle' hle_k₁
          ⟨(u.1.1 - (s : ℤ), u.1.2 - 1), hE⟩
        have h2 := cutoffTreeDist_eq_add_of_le hr hs hk hk' hc_dvd hc_dvd' hle hle' hle_k₁
          ⟨(u.1.1 + (r : ℤ), u.1.2 - 1), hS⟩
        have heq' := hdist' hE' hS'
        rw [h1, h2] at heq'; exact Nat.add_left_cancel heq'
    · intro ⟨hne, hE_pos, hS_pos, hdist⟩
      refine ⟨hrt_ne hne, hE_pos, hS_pos, fun hE' hS' ↦ ?_⟩
      have hS_le : (u.1.1 + (r : ℤ), u.1.2 - 1).1 ≤ (k : ℤ) := by
        obtain ⟨eS, htS, hdS⟩ :=
          exists_cutoffEdge_south_of_mrscSin_pos hr hs hk hc_dvd hle hne hS_pos
        have hsS := mrscAmbientGraph_src_of_dir_south (r := r) (s := s) (c := c) hdS
        rw [← cutoffGraph_tgt_coe, htS, ← cutoffGraph_src_coe] at hsS
        exact hsS ▸ ((cutoffGraph r s c lam k).src eS).2.2
      have hE : IsMrscVert r s c lam (u.1.1 - (s : ℤ), u.1.2 - 1) ∧
          (u.1.1 - (s : ℤ), u.1.2 - 1).1 ≤ (k : ℤ) := ⟨hE'.1, by dsimp only; omega⟩
      have hS : IsMrscVert r s c lam (u.1.1 + (r : ℤ), u.1.2 - 1) ∧
          (u.1.1 + (r : ℤ), u.1.2 - 1).1 ≤ (k : ℤ) := ⟨hS'.1, hS_le⟩
      rw [cutoffTreeDist_eq_add_of_le hr hs hk hk' hc_dvd hc_dvd' hle hle' hle_k₁ ⟨_, hE⟩,
        cutoffTreeDist_eq_add_of_le hr hs hk hk' hc_dvd hc_dvd' hle hle' hle_k₁ ⟨_, hS⟩,
        hdist hE hS]

private theorem walk_fst_eq_of_cutoffRoot {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {T : Finset (CutoffEdge r s c lam k)} :
    ∀ {b : CutoffVert r s c lam k}
      (w : (cutoffGraph r s c lam k).toDirectedMultigraph.DirectedWalk T
        (cutoffRoot hr hs hk hc_dvd hle) b),
      ∃ dE dS : ℕ, dE + dS = w.length ∧
        b.1.1 = (k : ℤ) + (s : ℤ) * dE - (r : ℤ) * dS := by
  intro b w
  suffices ∀ {a b : CutoffVert r s c lam k}
      (w : (cutoffGraph r s c lam k).toDirectedMultigraph.DirectedWalk T a b),
      ∃ dE dS : ℕ, dE + dS = w.length ∧ b.1.1 = a.1.1 + (s : ℤ) * dE - (r : ℤ) * dS by
    obtain ⟨dE, dS, hlen, hw⟩ := this w
    rw [cutoffRoot_coe] at hw; exact ⟨dE, dS, hlen, hw⟩
  intro a b w; induction w with
  | nil _ => exact ⟨0, 0, rfl, by simp⟩
  | @cons x y z e _ hs_e ht_e rest ih =>
    obtain ⟨dE, dS, hlen, hzw⟩ := ih
    rcases SEDir.eq_south_or_eq_east e.1.dir with hS | hE
    · have ht := congrArg Prod.fst
        (mrscAmbientGraph_tgt_of_dir_south (r := r) (s := s) (c := c) hS)
      rw [← cutoffGraph_tgt_coe, ht_e, ← cutoffGraph_src_coe, hs_e] at ht
      exact ⟨dE, dS + 1, by simp; omega, by rw [hzw, ht]; push_cast; ring⟩
    · have ht := congrArg Prod.fst
        (mrscAmbientGraph_tgt_of_dir_east (r := r) (s := s) (c := c) hE)
      rw [← cutoffGraph_tgt_coe, ht_e, ← cutoffGraph_src_coe, hs_e] at ht
      exact ⟨dE + 1, dS, by simp; omega, by rw [hzw, ht]; push_cast; ring⟩

/-- For any `k : ℕ` with `lam ≤ rskDiagram r s k` and any valid cutoff `k' = r * s * k₁'`
(`c ∣ k₁'`, `lam ≤ rskDiagram r s k'`), no vertex `(w, i)` with `k < w ≤ k'` is a switch in
`M^{\le k'}`. -/
theorem not_isSwitchVert_of_gt_cutoff {r s c k k' k₁' : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk' : k' = r * s * k₁') (hc_dvd' : c ∣ k₁') {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (hle' : lam ≤ rskDiagram r s k')
    {u : CutoffVert r s c lam k'} (hgt : (k : ℤ) < u.1.1) :
    ¬ IsSwitchVert hr hs hk' hc_dvd' hle' u := by
  intro hsw
  obtain ⟨hne, hE_pos, hS_pos, hdist⟩ := (isSwitchVert_def hr hs hk' hc_dvd' hle' u).mp hsw
  have hbor := mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram (c := c) hr hs hle hgt u.1.2
  have hS_cnt : 0 < (boringArrivalWord r s c u.1.1 u.1.2).count .south := by
    rw [← hbor, count_south_mrscArrivalWord hr hs]; exact hS_pos
  rw [count_south_boringArrivalWord] at hS_cnt
  have hS_cond : (r : ℤ) ∣ u.1.1 ∧ ((-(u.1.1 / r) : ℤ) : ZMod c) = u.1.2 := by
    split_ifs at hS_cnt with h <;> simp_all
  obtain ⟨q, hq⟩ := hS_cond.1
  have hk'_r : (k' : ℤ) = (r : ℤ) * ((k₁' * s : ℕ) : ℤ) := by rw [hk']; push_cast; ring
  have hq_pos : 0 < q := lt_of_mul_lt_mul_left (a := (r : ℤ)) (by linarith) (by positivity)
  have hq_le : q ≤ ((k₁' * s : ℕ) : ℤ) :=
    le_of_mul_le_mul_left (a := (r : ℤ)) (by linarith [u.2.2]) (by positivity)
  let qN := q.toNat
  have hqN : (qN : ℤ) = q := Int.toNat_of_nonneg hq_pos.le
  have hqN_lt : qN < k₁' * s := by
    by_contra hge
    have hu1 : u.1.1 = (k' : ℤ) := by rw [hq, ← hqN, show qN = k₁' * s by omega, hk'_r]
    have hu2 : u.1.2 = 0 := by
      have hdiv : u.1.1 / (r : ℤ) = ((k₁' * s : ℕ) : ℤ) := by
        rw [hu1, hk'_r, mul_comm, Int.mul_ediv_cancel _ (by positivity)]
      obtain ⟨qc', hqc'⟩ := hc_dvd'
      rw [← hS_cond.2, hdiv, Nat.cast_mul, hqc']; simp
    exact hne (Subtype.ext ((Prod.ext hu1 hu2).trans (cutoffRoot_coe hr hs hk' hc_dvd' hle').symm))
  let mS := k₁' * s - (qN + 1)
  have hmS_gt : (k : ℤ) < (k' : ℤ) - (mS : ℤ) * r := by
    rw [Int.ofNat_sub (by omega : qN + 1 ≤ k₁' * s)]
    have h1 : (k' : ℤ) - (((k₁' * s : ℕ) : ℤ) - ((qN + 1 : ℕ) : ℤ)) * r =
        (r : ℤ) * q + r := by rw [hk'_r, ← hqN]; push_cast; ring
    rw [h1, ← hq]; linarith [show (0 : ℤ) < r by positivity]
  obtain ⟨hmS, hdistS⟩ := cutoffTreeDist_yAxis_of_gt hr hs hk' hc_dvd' hle hle' mS hmS_gt
  have hS_pt : ((k' : ℤ) - (mS : ℤ) * r, (mS : ZMod c)) = (u.1.1 + (r : ℤ), u.1.2 - 1) := by
    apply Prod.ext
    · dsimp only
      have h1 : (k' : ℤ) - (mS : ℤ) * r = (r : ℤ) * (qN : ℤ) + r := by
        have hm_sub : (mS : ℤ) = ((k₁' * s : ℕ) : ℤ) - ((qN + 1 : ℕ) : ℤ) :=
          Int.ofNat_sub (by omega)
        rw [hm_sub, hk'_r]; push_cast; ring
      rw [h1, hqN, ← hq]
    · have hdiv : u.1.1 / (r : ℤ) = q := by rw [hq, mul_comm, Int.mul_ediv_cancel _ (by positivity)]
      obtain ⟨qc', hqc'⟩ := hc_dvd'
      have hcast : (mS : ℤ) = (c : ℤ) * (qc' * s) - ((qN : ℤ) + 1) := by
        dsimp only [mS]; rw [Int.ofNat_sub (by omega : qN + 1 ≤ k₁' * s), hqc']; push_cast; ring
      dsimp only
      rw [← Int.cast_natCast mS, hcast, ← hS_cond.2, hdiv, ← hqN]; simp; ring
  have hS_vert : IsMrscVert r s c lam (u.1.1 + (r : ℤ), u.1.2 - 1) ∧
      (u.1.1 + (r : ℤ), u.1.2 - 1).1 ≤ (k' : ℤ) := hS_pt ▸ hmS
  obtain ⟨eE, htE, hdE⟩ := exists_cutoffEdge_east_of_mrscEin_pos hr hs hE_pos
  have hsE := mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c) hdE
  rw [← cutoffGraph_tgt_coe, htE] at hsE
  let uE : CutoffVert r s c lam k' := (cutoffGraph r s c lam k').src eE
  have huE_eq : uE.1 = (u.1.1 - (s : ℤ), u.1.2 - 1) := by
    dsimp only [uE]; rw [cutoffGraph_src_coe, hsE]
  have hE_vert : IsMrscVert r s c lam (u.1.1 - (s : ℤ), u.1.2 - 1) ∧
      (u.1.1 - (s : ℤ), u.1.2 - 1).1 ≤ (k' : ℤ) := huE_eq ▸ uE.2
  have hT' := isOutArborescence_cutoffTreeEdges hr hs hk' hc_dvd' hle'
  obtain ⟨w_uE⟩ :=
    ((cutoffGraph r s c lam k').toDirectedMultigraph.reachesIn_iff_nonempty_directedWalk
      _ _ uE).mp (hT'.2.2 uE)
  obtain ⟨dE, dS, hlen, hfst⟩ := walk_fst_eq_of_cutoffRoot hr hs hk' hc_dvd' hle' w_uE
  have heq := hdist hE_vert hS_vert
  rw [show (⟨(u.1.1 - (s : ℤ), u.1.2 - 1), hE_vert⟩ : CutoffVert r s c lam k') = uE from
      Subtype.ext huE_eq.symm,
    show (⟨(u.1.1 + (r : ℤ), u.1.2 - 1), hS_vert⟩ : CutoffVert r s c lam k') = ⟨_, hmS⟩ from
      Subtype.ext hS_pt.symm,
    hdistS, cutoffTreeDist_def, directedTreeDist_eq_length hT' w_uE, ← hlen] at heq
  have huE_w : uE.1.1 = (k' : ℤ) - ((mS + 1 : ℕ) : ℤ) * r - s := by
    have hpt1 := congrArg Prod.fst hS_pt
    dsimp only at hpt1; rw [huE_eq]; dsimp only; push_cast; linarith
  have hgt_mul : (r : ℤ) * ((mS + 1 : ℕ) : ℤ) < (r : ℤ) * dS := by
    rw [huE_w] at hfst; nlinarith
  have hdS_gt : mS + 1 < dS := by
    exact_mod_cast lt_of_mul_lt_mul_left hgt_mul (by positivity : (0 : ℤ) ≤ r)
  omega

/-- Full cutoff-$k$ invariance of `IsSwitchVert` for any two valid cutoffs `k, k'`. -/
theorem isSwitchVert_iff_of_cutoff {r s c k k₁ k' k₁' : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hk' : k' = r * s * k₁') (hc_dvd : c ∣ k₁) (hc_dvd' : c ∣ k₁')
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) (hle' : lam ≤ rskDiagram r s k')
    (u : ℤ × ZMod c) (hm : IsMrscVert r s c lam u) (hu : u.1 ≤ (k : ℤ))
    (hu' : u.1 ≤ (k' : ℤ)) :
    IsSwitchVert hr hs hk hc_dvd hle ⟨u, hm, hu⟩ ↔
      IsSwitchVert hr hs hk' hc_dvd' hle' ⟨u, hm, hu'⟩ := by
  let k₂ := k₁ + k₁'
  let K := r * s * k₂
  have hK : K = r * s * k₂ := rfl
  have hc₂ : c ∣ k₂ := dvd_add hc_dvd hc_dvd'
  have hle_K : lam ≤ rskDiagram r s K :=
    hle.trans (rskDiagram_mono r s (by rw [hk]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
  have h1 := isSwitchVert_iff_of_le hr hs hk hK hc_dvd hc₂ hle hle_K (Nat.le_add_right _ _)
    ⟨u, hm, hu⟩
  have h2 := isSwitchVert_iff_of_le hr hs hk' hK hc_dvd' hc₂ hle' hle_K (Nat.le_add_left _ _)
    ⟨u, hm, hu'⟩
  exact h1.symm.trans h2

/-! ### 2. Cutoff-independent global switch, eastern, and southern predicates -/

/-- Global switch-vertex predicate on `ℤ × ZMod c`, independent of the choice of cutoff `k`. -/
def IsMrscSwitch (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : Prop :=
  ∃ (hr : 0 < r) (hs : 0 < s) (_hc : 0 < c) (k₁ : ℕ) (hc_dvd : c ∣ k₁)
    (hle : lam ≤ rskDiagram r s (r * s * k₁))
    (hu : IsMrscVert r s c lam u ∧ u.1 ≤ ((r * s * k₁ : ℕ) : ℤ)),
    IsSwitchVert hr hs rfl hc_dvd hle ⟨u, hu⟩

theorem isMrscSwitch_def (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    IsMrscSwitch r s c lam u ↔
      ∃ (hr : 0 < r) (hs : 0 < s) (_hc : 0 < c) (k₁ : ℕ) (hc_dvd : c ∣ k₁)
        (hle : lam ≤ rskDiagram r s (r * s * k₁))
        (hu : IsMrscVert r s c lam u ∧ u.1 ≤ ((r * s * k₁ : ℕ) : ℤ)),
        IsSwitchVert hr hs rfl hc_dvd hle ⟨u, hu⟩ := Iff.rfl

/-- Agreement between `IsMrscSwitch` and `IsSwitchVert` for any valid cutoff `k`. -/
theorem isMrscSwitch_iff_isSwitchVert {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    IsMrscSwitch r s c lam u.1 ↔ IsSwitchVert hr hs hk hc_dvd hle u := by
  constructor
  · rintro ⟨_, _, _, k₁', hc_dvd', hle', hu', hsw⟩
    have hsw' := (isSwitchVert_iff_of_cutoff hr hs rfl hk hc_dvd' hc_dvd hle' hle u.1 u.2.1
      hu'.2 u.2.2).mp hsw
    exact (show (⟨u.1, u.2.1, u.2.2⟩ : CutoffVert r s c lam k) = u from Subtype.ext rfl) ▸ hsw'
  · intro hsw
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [zero_dvd_iff] at hc_dvd; subst hc_dvd
      have hk0 : k = 0 := by rw [hk, mul_zero]
      exfalso
      apply ((isSwitchVert_def hr hs hk hc_dvd hle u).mp hsw).1
      apply Subtype.ext
      obtain ⟨⟨p, _⟩, hp_eq⟩ := u.2.1
      have hp_eq' : mrscVertexMap r s 0 p = u.1 := hp_eq
      have hwt : (s : ℤ) * p.1 + (r : ℤ) * p.2 ≤ 0 := by
        have := congrArg Prod.fst hp_eq'; rw [mrscVertexMap_apply] at this; linarith [u.2.2]
      have hp0 : p = (0, 0) := Prod.ext (by nlinarith) (by nlinarith)
      rw [← hp_eq', hp0, mrscVertexMap_apply, cutoffRoot_coe, hk0]; simp
    · subst hk; exact ⟨hr, hs, hc, k₁, hc_dvd, hle, u.2, hsw⟩

theorem isMrscVert_of_isMrscSwitch {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c}
    (h : IsMrscSwitch r s c lam u) : IsMrscVert r s c lam u := by
  obtain ⟨_, _, _, _, _, _, hu, _⟩ := h; exact hu.1

theorem isMrscSwitch_imp_mrscEin_pos_and_mrscSin_pos {r s c : ℕ} {lam : YoungDiagram}
    {u : ℤ × ZMod c} (h : IsMrscSwitch r s c lam u) :
    0 < mrscEin r s c lam u ∧ 0 < mrscSin r s c lam u := by
  obtain ⟨hr, hs, _, k₁, hc_dvd, hle, hu, hsw⟩ := h
  obtain ⟨_, hE, hS, _⟩ := (isSwitchVert_def hr hs rfl hc_dvd hle ⟨u, hu⟩).mp hsw
  exact ⟨hE, hS⟩

/-- For any `k : ℕ` with `lam ≤ rskDiagram r s k`, no vertex `(w, i)` with `w > k` is a global
switch in `M_{r,s,c}(lam)`. -/
theorem not_isMrscSwitch_of_gt_rskDiagram {r s c k : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) {w : ℤ} (hw : (k : ℤ) < w) (i : ZMod c) :
    ¬ IsMrscSwitch r s c lam (w, i) := by
  rintro ⟨_, _, _, k₁', hc_dvd', hle', hu', hsw'⟩
  exact not_isSwitchVert_of_gt_cutoff hr hs rfl hc_dvd' hle hle' (u := ⟨(w, i), hu'⟩) hw hsw'

/-- Global eastern-vertex predicate on `ℤ × ZMod c`: an active non-switch vertex whose arrival
word starts with `.east`. -/
def IsEasternVert (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : Prop :=
  ¬ IsMrscSwitch r s c lam u ∧ (mrscArrivalWord r s c lam u).head? = some .east

theorem isEasternVert_def (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    IsEasternVert r s c lam u ↔
      ¬ IsMrscSwitch r s c lam u ∧ (mrscArrivalWord r s c lam u).head? = some .east := Iff.rfl

/-- Global southern-vertex predicate on `ℤ × ZMod c`: an active non-switch vertex whose arrival
word starts with `.south`. -/
def IsSouthernVert (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) : Prop :=
  ¬ IsMrscSwitch r s c lam u ∧ (mrscArrivalWord r s c lam u).head? = some .south

theorem isSouthernVert_def (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    IsSouthernVert r s c lam u ↔
      ¬ IsMrscSwitch r s c lam u ∧ (mrscArrivalWord r s c lam u).head? = some .south := Iff.rfl

theorem isEasternVert_iff_isCutoffEastern {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    IsEasternVert r s c lam u.1 ↔ IsCutoffEastern hr hs hk hc_dvd hle u := by
  simp only [isEasternVert_def, isCutoffEastern_def,
    isMrscSwitch_iff_isSwitchVert hr hs hk hc_dvd hle]

theorem isSouthernVert_iff_isCutoffSouthern {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    IsSouthernVert r s c lam u.1 ↔ IsCutoffSouthern hr hs hk hc_dvd hle u := by
  simp only [isSouthernVert_def, isCutoffSouthern_def,
    isMrscSwitch_iff_isSwitchVert hr hs hk hc_dvd hle]

theorem isEasternVert_or_isSouthernVert_of_isMrscVert_of_not_isMrscSwitch {r s c : ℕ}
    (hr : 0 < r) (hs : 0 < s) {lam : YoungDiagram} {u : ℤ × ZMod c}
    (hm : IsMrscVert r s c lam u) (hnot : ¬ IsMrscSwitch r s c lam u) :
    IsEasternVert r s c lam u ∨ IsSouthernVert r s c lam u := by
  obtain ⟨d, _, hd⟩ := List.exists_cons_of_ne_nil ((mrscArrivalWord_ne_nil_iff hr hs).mpr hm)
  rcases SEDir.eq_south_or_eq_east d with rfl | rfl
  · exact Or.inr ⟨hnot, by rw [hd]; rfl⟩
  · exact Or.inl ⟨hnot, by rw [hd]; rfl⟩

theorem not_isEasternVert_and_isSouthernVert (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    ¬ (IsEasternVert r s c lam u ∧ IsSouthernVert r s c lam u) :=
  fun ⟨hE, hS⟩ ↦ by cases hE.2.symm.trans hS.2

theorem not_isEasternVert_of_not_isMrscVert {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} (hnot : ¬ IsMrscVert r s c lam u) :
    ¬ IsEasternVert r s c lam u := fun h ↦ by
  have h1 := h.2
  rw [(mrscArrivalWord_eq_nil_iff hr hs).mpr hnot, List.head?_nil] at h1
  cases h1

theorem not_isSouthernVert_of_not_isMrscVert {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} (hnot : ¬ IsMrscVert r s c lam u) :
    ¬ IsSouthernVert r s c lam u := fun h ↦ by
  have h1 := h.2
  rw [(mrscArrivalWord_eq_nil_iff hr hs).mpr hnot, List.head?_nil] at h1
  cases h1

end Papers.arxiv_2208_09310
end
