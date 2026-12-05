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

public import Papers.arxiv_2208_09310.CutoffRealizability

import Mathlib.Tactic.Linarith

/-!
# The First-Arrival Tree Characterization (Proposition 5.5)

Formalizes the infinite ray analysis (`YRay`, $T_S^{> k}$), cycle transport between
`firstArrivalGraph` and `cutoffGraph`, and Proposition 5.5 (`image works`,
`exists_youngDiagram_mrscArrivalWord_eq_iff`) from §5.2 of Eve Vidalis, *A Combinatorial Proof
of Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`), under standard Lean axioms.

## Main declarations

- `exists_youngDiagram_mrscArrivalWord_eq_iff`: Proposition 5.5 (`image works`): a permutation
  family `S` of the arrival words of `M_{r,s,c}(lam)` (`0 < r`, `0 < s`, `0 < c`) arises as the
  arrival words of a Young diagram `μ` iff `S (w, i) = boringArrivalWord r s c w i` for all
  sufficiently large `w` and `firstArrivalGraph r s c lam pick` is a tree.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §5.2)

- Prop. `image works` (1845–1913): `exists_youngDiagram_mrscArrivalWord_eq_iff`.

## Formalization notes
None.
-/

public section
open scoped BigOperators Graph

namespace Papers.arxiv_2208_09310
open YoungDiagram

private def YRay (r c k : ℕ) (u : ℤ × ZMod c) : Prop :=
  ∃ m : ℕ, 0 < m ∧ u = ((k : ℤ) + (m : ℤ) * r, (-(m : ℤ) : ZMod c))

private theorem isMrscVert_yRay {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) (m : ℕ) :
    IsMrscVert r s c lam ((k : ℤ) + (m : ℤ) * r, (-(m : ℤ) : ZMod c)) := by
  have hS : IsBoundarySouthStep lam 0 (k₁ * s + m) := (isBoundarySouthStep_def _ _ _).mpr
    (Or.inl ⟨rfl, (colLen_zero_le_of_le_rskDiagram hr hs hk hle).trans (Nat.le_add_right _ _)⟩)
  obtain ⟨q, hqc⟩ := hc_dvd
  refine ⟨⟨(0, k₁ * s + m), Or.inr ⟨.south 0 (k₁ * s + m) hS, rfl⟩⟩, Prod.ext ?_ ?_⟩
  · rw [hk]; simp only [mrscVertexMap_apply, Nat.cast_zero, mul_zero, zero_add, Nat.cast_add,
      Nat.cast_mul]; ring
  · simp only [mrscVertexMap_apply, Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_mul, hqc]
    simp

private theorem gt_cutoff_pick_cases {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} {S : ℤ × ZMod c → List SEDir}
    (hgt : ∀ w : ℤ, (k : ℤ) < w → ∀ i : ZMod c, S (w, i) = boringArrivalWord r s c w i)
    {pick : MrscVert r s c lam → BoundaryEdge lam} (hpick : IsFirstArrivalChoice r s c lam S pick)
    {u : MrscVert r s c lam} (hu : (k : ℤ) < u.1.1) :
    (YRay r c k u.1 → (mrscGraph r s c lam).dir (pick u) = .south ∧
        YRay r c k ((mrscGraph r s c lam).src (pick u)).1) ∧
      ((mrscGraph r s c lam).dir (pick u) = .south → YRay r c k u.1) ∧
      (¬ YRay r c k u.1 → (mrscGraph r s c lam).dir (pick u) = .east ∧
        ∃ t : ℕ, 0 < t ∧ u.1 = ((k : ℤ) + (t : ℤ) * s, (t : ZMod c)) ∧
          ((mrscGraph r s c lam).src (pick u)).1 =
            ((k : ℤ) + ((t - 1 : ℕ) : ℤ) * s, ((t - 1 : ℕ) : ZMod c))) := by
  have hpick' := (isFirstArrivalChoice_def _ _ _ _ _ _).mp hpick
  have hhead := (hpick' u).2; rw [hgt u.1.1 hu u.1.2, boringArrivalWord_def] at hhead
  obtain ⟨qc, hqc⟩ := hc_dvd
  have hY : YRay r c k u.1 → (mrscGraph r s c lam).dir (pick u) = .south := fun ⟨m, _, hum⟩ ↦ by
    have hdvd : (r : ℤ) ∣ u.1.1 := ⟨((s * k₁ : ℕ) : ℤ) + m, by rw [hum, hk]; push_cast; ring⟩
    have hdiv : u.1.1 / (r : ℤ) = ((s * k₁ : ℕ) : ℤ) + m := by
      rw [hum, hk, show (((r * s * k₁ : ℕ) : ℤ) + (m : ℤ) * r) = (((s * k₁ : ℕ) : ℤ) + m) * r by
        push_cast; ring, Int.mul_ediv_cancel _ (by positivity)]
    have hmod : ((-(u.1.1 / (r : ℤ)) : ℤ) : ZMod c) = u.1.2 := by
      rw [hdiv, hum, hqc]; simp
    split_ifs at hhead with h1 h2 <;>
      first | exact (Option.some.inj hhead).symm | exact absurd ⟨hdvd, hmod⟩ h1
  have hS_to_Y : (mrscGraph r s c lam).dir (pick u) = .south → YRay r c k u.1 := fun hdir ↦ by
    rw [hdir] at hhead
    have hcond : (r : ℤ) ∣ u.1.1 ∧ ((-(u.1.1 / (r : ℤ)) : ℤ) : ZMod c) = u.1.2 := by
      split_ifs at hhead with h1 h2 <;> simp_all
    obtain ⟨q, hq⟩ := hcond.1
    have hk_r : (k : ℤ) = (r : ℤ) * ((s * k₁ : ℕ) : ℤ) := by rw [hk]; push_cast; ring
    have hq_gt : ((s * k₁ : ℕ) : ℤ) < q :=
      lt_of_mul_lt_mul_left (a := (r : ℤ)) (by linarith) (by positivity)
    let m := (q - ((s * k₁ : ℕ) : ℤ)).toNat
    have hm_eq : (m : ℤ) = q - ((s * k₁ : ℕ) : ℤ) := Int.toNat_of_nonneg (by omega)
    have hmul : (r : ℤ) * ((s * k₁ : ℕ) : ℤ) + (m : ℤ) * r = (r : ℤ) * q := by rw [hm_eq]; ring
    have hdiv : u.1.1 / (r : ℤ) = ((s * k₁ : ℕ) : ℤ) + m := by
      rw [hq, mul_comm, Int.mul_ediv_cancel _ (by positivity)]; omega
    exact ⟨m, by omega, Prod.ext (by linarith) (by rw [← hcond.2, hdiv, hqc]; simp)⟩
  refine ⟨fun hYu ↦ ⟨hY hYu, ?_⟩, hS_to_Y, fun hnot ↦ ?_⟩
  · obtain ⟨m, hm, hum⟩ := hYu
    have hsrc := mrscAmbientGraph_src_of_dir_south (lam := lam) (r := r) (s := s) (c := c)
      (hY ⟨m, hm, hum⟩)
    rw [mrscGraph_src_coe, ← mrscAmbientGraph_src, hsrc, mrscAmbientGraph_tgt, ← mrscGraph_tgt_coe,
      (hpick' u).1, hum]
    exact ⟨m + 1, Nat.succ_pos m, Prod.ext (by push_cast; ring) (by push_cast; ring)⟩
  · have hdE : (mrscGraph r s c lam).dir (pick u) = .east :=
      SEDir.ne_south_iff.mp fun hdS ↦ hnot (hS_to_Y hdS)
    rw [hdE] at hhead
    have hcond : (s : ℤ) ∣ u.1.1 ∧ ((u.1.1 / (s : ℤ) : ℤ) : ZMod c) = u.1.2 := by
      split_ifs at hhead <;> simp_all
    obtain ⟨q, hq⟩ := hcond.1
    have hk_s : (k : ℤ) = (s : ℤ) * ((r * k₁ : ℕ) : ℤ) := by rw [hk]; push_cast; ring
    have hq_gt : ((r * k₁ : ℕ) : ℤ) < q :=
      lt_of_mul_lt_mul_left (a := (s : ℤ)) (by linarith) (by positivity)
    let t := (q - ((r * k₁ : ℕ) : ℤ)).toNat
    have ht : 0 < t := by omega
    have ht_eq : (t : ℤ) = q - ((r * k₁ : ℕ) : ℤ) := Int.toNat_of_nonneg (by omega)
    have hmul : (s : ℤ) * ((r * k₁ : ℕ) : ℤ) + (t : ℤ) * s = (s : ℤ) * q := by rw [ht_eq]; ring
    have hu1 : u.1.1 = (k : ℤ) + (t : ℤ) * s := by linarith
    have hdiv : u.1.1 / (s : ℤ) = ((r * k₁ : ℕ) : ℤ) + t := by
      rw [hq, mul_comm, Int.mul_ediv_cancel _ (by positivity)]; omega
    have hu2 : u.1.2 = (t : ZMod c) := by rw [← hcond.2, hdiv, hqc]; simp
    have hsrc := mrscAmbientGraph_src_of_dir_east (lam := lam) (r := r) (s := s) (c := c) hdE
    rw [mrscGraph_src_coe, ← mrscAmbientGraph_src, hsrc, mrscAmbientGraph_tgt, ← mrscGraph_tgt_coe,
      (hpick' u).1, hu1, hu2]
    exact ⟨hdE, t, ht, Prod.ext hu1 hu2, Prod.ext (by simp [Nat.cast_sub ht]; ring)
      (by simp [Nat.cast_sub ht])⟩

private theorem walk_last_edge {α β : Type*} {G : Graph α β} :
    ∀ {a b : α} (q : G.Walk a b), q.edges ≠ [] → ∃ e ∈ q.edges, ∃ y, G.IsLink e b y
  | _, _, .nil, h => by simp [Graph.Walk.edges_nil] at h
  | _, _, .cons e h .nil, _ => ⟨e, by simp [Graph.Walk.edges_cons], _, h.symm⟩
  | _, _, .cons _ _ (.cons e₂ h₂ q'), _ =>
    let ⟨e₀, he₀, y₀, hy₀⟩ := walk_last_edge (.cons e₂ h₂ q') (by simp [Graph.Walk.edges_cons])
    ⟨e₀, by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he₀, y₀, hy₀⟩

private theorem walk_mid_two_edges {α β : Type*} {G : Graph α β} {v x : α} :
    ∀ {a : α} (q : G.Walk a v), q.edges.Nodup → x ∈ q.support → x ≠ a → x ≠ v →
      ∃ e₁ ∈ q.edges, ∃ e₂ ∈ q.edges, e₁ ≠ e₂ ∧
        (∃ y₁, G.IsLink e₁ x y₁) ∧ (∃ y₂, G.IsLink e₂ x y₂)
  | _, .nil, _, hxq, hxa, _ => by
    rw [Graph.Walk.support_nil, List.mem_singleton] at hxq; exact absurd hxq hxa
  | _, .cons _ _ .nil, _, hxq, hxa, hxv => by
    rw [Graph.Walk.support_cons, Graph.Walk.support_nil, List.mem_cons, List.mem_singleton] at hxq
    exact absurd (hxq.resolve_left hxa) hxv
  | a', .cons (y := b) e h (.cons (y := c) e₂ h₂ q'), hnd, hxq, hxa, hxv => by
    have hxq' : x ∈ (Graph.Walk.cons e₂ h₂ q').support :=
      (List.mem_cons.mp (Graph.Walk.support_cons .. ▸ hxq)).resolve_left hxa
    rw [Graph.Walk.edges_cons, List.nodup_cons] at hnd
    by_cases hxb : x = b
    · subst hxb; exact ⟨e, by simp [Graph.Walk.edges_cons], e₂,
        by simp [Graph.Walk.edges_cons], fun heq ↦ hnd.1 (by simp [heq]),
        ⟨a', h.symm⟩, ⟨c, h₂⟩⟩
    · obtain ⟨e₁, he₁, e₂', he₂', hne, hy₁, hy₂⟩ :=
        walk_mid_two_edges (.cons e₂ h₂ q') hnd.2 hxq' hxb hxv
      exact ⟨e₁, by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he₁,
        e₂', by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he₂',
        hne, hy₁, hy₂⟩

private theorem exists_two_edges_mem_isCycle {α β : Type*} {G : Graph α β}
    (hloop : ∀ e x, ¬ G.IsLink e x x) {v : α} (p : G.Walk v v) (hp : p.IsCycle)
    {x : α} (hx : x ∈ p.support) :
    ∃ e₁ ∈ p.edges, ∃ e₂ ∈ p.edges, e₁ ≠ e₂ ∧
      (∃ y₁, G.IsLink e₁ x y₁) ∧ (∃ y₂, G.IsLink e₂ x y₂) := by
  cases p with
  | nil => exact absurd rfl hp.ne_nil
  | @cons _ z _ e₁ h₁ rest =>
    have hnd := (Graph.Walk.isTrail_def _).mp hp.isTrail
    simp only [Graph.Walk.edges_cons, List.nodup_cons] at hnd
    rw [Graph.Walk.support_cons] at hx
    by_cases hxv : x = v
    · subst hxv
      have hrest : rest.edges ≠ [] := fun hr ↦ by
        cases rest with
        | nil => exact hloop e₁ x h₁
        | cons _ _ _ => simp [Graph.Walk.edges_cons] at hr
      obtain ⟨e₂, he₂, y₂, hy₂⟩ := walk_last_edge rest hrest
      exact ⟨e₁, by simp [Graph.Walk.edges_cons], e₂,
        by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he₂,
        fun heq ↦ hnd.1 (heq ▸ he₂), ⟨z, h₁⟩, ⟨y₂, hy₂⟩⟩
    · have hxz : x ∈ rest.support := (List.mem_cons.mp hx).resolve_left hxv
      by_cases hxz' : x = z
      · subst hxz'; cases rest with
        | nil => exact absurd rfl hxv
        | @cons _ w _ e₂ h₂ _ =>
          exact ⟨e₁, by simp [Graph.Walk.edges_cons], e₂, by simp [Graph.Walk.edges_cons],
            fun heq ↦ hnd.1 (by simp [heq]), ⟨v, h₁.symm⟩, ⟨w, h₂⟩⟩
      · obtain ⟨ea, hea, eb, heb, hne, hya, hyb⟩ :=
          walk_mid_two_edges rest hnd.2 hxz hxz' hxv
        exact ⟨ea, by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hea,
          eb, by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem _ heb, hne, hya, hyb⟩

private def toPickEdge {r s c k : ℕ} (lam : YoungDiagram)
    (pick : MrscVert r s c lam → BoundaryEdge lam)
    (e : CutoffEdge r s c lam k) : BoundaryEdge lam :=
  pick ⟨((cutoffGraph r s c lam k).tgt e).1, ((cutoffGraph r s c lam k).tgt e).2.1⟩

private def toPickWalk {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {S : ℤ × ZMod c → List SEDir} {pick : MrscVert r s c lam → BoundaryEdge lam}
    (hpick : IsFirstArrivalChoice r s c lam S pick)
    [Fintype (CutoffVert r s c lam k)] [Fintype (CutoffEdge r s c lam k)]
    {arr : CutoffVert r s c lam k → List (CutoffEdge r s c lam k)}
    (harr : (cutoffGraph r s c lam k).toDirectedMultigraph.IsArrivalAssignment arr)
    (hne : ∀ v ≠ cutoffRoot hr hs hk hc_dvd hle, arr v ≠ [])
    (hne_dir : ∀ u : CutoffVert r s c lam k, u ≠ cutoffRoot hr hs hk hc_dvd hle →
      (arr u).map (fun e ↦ e.1.dir) = S u.1) :
    ∀ {a b : CutoffVert r s c lam k},
      ((cutoffGraph r s c lam k).toDirectedMultigraph.restrictGraph
        (DirectedMultigraph.firstArrivalTreeEdges (cutoffRoot hr hs hk hc_dvd hle) arr)).Walk a b →
        (firstArrivalGraph r s c lam pick).Walk ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩
  | _, _, .nil => .nil
  | _, _, .cons e h rest => by
    have hpick' := (isFirstArrivalChoice_def _ _ _ _ _ _).mp hpick
    have hlink := (DirectedMultigraph.restrictGraph_isLink _ _ _ _ _).mp h
    have hmem := (firstArrivalTreeEdges_indeg _ harr hne).2.2 hlink.1
    let v := (cutoffGraph r s c lam k).tgt e
    let vm : MrscVert r s c lam := ⟨v.1, v.2.1⟩
    have hdir : e.1.dir = (mrscGraph r s c lam).dir (pick vm) := by
      have h1 := (hpick' vm).2; have h2 := congrArg List.head? (hne_dir v hmem.1)
      rw [List.head?_map, hmem.2, Option.map_some] at h2; exact Option.some.inj (h2.trans h1)
    have hsrc : ((cutoffGraph r s c lam k).src e : ℤ × ZMod c) =
        ((mrscGraph r s c lam).src (pick vm) : ℤ × ZMod c) := by
      rw [cutoffGraph_src_coe, mrscGraph_src_coe, ← mrscAmbientGraph_src]
      exact mrscAmbientGraph_src_eq_of_tgt_eq_of_dir_eq
        (by rw [← cutoffGraph_tgt_coe, mrscAmbientGraph_tgt, ← mrscGraph_tgt_coe,
          (hpick' vm).1]) hdir
    refine .cons (toPickEdge lam pick e) ?_
      (toPickWalk hr hs hk hc_dvd hle hpick harr hne hne_dir rest)
    rw [firstArrivalGraph_def, Graph.restrict_isLink, DirectedMultigraph.toGraph_isLink]
    refine ⟨⟨vm, rfl⟩, ?_⟩
    rcases hlink.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨Subtype.ext hsrc.symm, (hpick' vm).1⟩
    · exact Or.inr ⟨Subtype.ext hsrc.symm, (hpick' vm).1⟩

private theorem toPickWalk_isCycle {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {S : ℤ × ZMod c → List SEDir} {pick : MrscVert r s c lam → BoundaryEdge lam}
    (hpick : IsFirstArrivalChoice r s c lam S pick)
    [Fintype (CutoffVert r s c lam k)] [Fintype (CutoffEdge r s c lam k)]
    {arr : CutoffVert r s c lam k → List (CutoffEdge r s c lam k)}
    (harr : (cutoffGraph r s c lam k).toDirectedMultigraph.IsArrivalAssignment arr)
    (hne : ∀ v ≠ cutoffRoot hr hs hk hc_dvd hle, arr v ≠ [])
    (hne_dir : ∀ u : CutoffVert r s c lam k, u ≠ cutoffRoot hr hs hk hc_dvd hle →
      (arr u).map (fun e ↦ e.1.dir) = S u.1)
    {v : CutoffVert r s c lam k}
    (p : ((cutoffGraph r s c lam k).toDirectedMultigraph.restrictGraph
      (DirectedMultigraph.firstArrivalTreeEdges (cutoffRoot hr hs hk hc_dvd hle) arr)).Walk v v)
    (hp : p.IsCycle) :
    (toPickWalk hr hs hk hc_dvd hle hpick harr hne hne_dir p).IsCycle := by
  have hpick' := (isFirstArrivalChoice_def _ _ _ _ _ _).mp hpick
  let T := DirectedMultigraph.firstArrivalTreeEdges (cutoffRoot hr hs hk hc_dvd hle) arr
  have hed : ∀ {a b : CutoffVert r s c lam k}
      (r' : ((cutoffGraph r s c lam k).toDirectedMultigraph.restrictGraph T).Walk a b),
      (toPickWalk hr hs hk hc_dvd hle hpick harr hne hne_dir r').edges =
        r'.edges.map (toPickEdge lam pick) ∧
      (toPickWalk hr hs hk hc_dvd hle hpick harr hne hne_dir r').support =
        r'.support.map (fun u ↦ (⟨u.1, u.2.1⟩ : MrscVert r s c lam)) ∧
      (∀ e ∈ r'.edges, e ∈ T) := fun r' ↦ by
    induction r' with
    | nil => simp [toPickWalk, Graph.Walk.edges_nil, Graph.Walk.support_nil]
    | cons e h _ ih =>
      simp only [toPickWalk, Graph.Walk.edges_cons, Graph.Walk.support_cons, List.map_cons]
      exact ⟨congrArg _ ih.1, congrArg _ ih.2.1, fun e' he' ↦ (List.mem_cons.mp he').elim
        (fun heq ↦ heq ▸ ((DirectedMultigraph.restrictGraph_isLink _ _ _ _ _).mp h).1)
        (ih.2.2 e')⟩
  obtain ⟨hed_p, hsupp_p, hmem_p⟩ := hed p
  have hfinj : ∀ e₁ ∈ T, ∀ e₂ ∈ T, toPickEdge lam pick e₁ = toPickEdge lam pick e₂ → e₁ = e₂ :=
    fun e₁ h1 e₂ h2 heq ↦ by
      have hm1 := (firstArrivalTreeEdges_indeg _ harr hne).2.2 h1
      have hm2 := (firstArrivalTreeEdges_indeg _ harr hne).2.2 h2
      have hv : (cutoffGraph r s c lam k).tgt e₁ = (cutoffGraph r s c lam k).tgt e₂ :=
        Subtype.ext ((congrArg (fun u : MrscVert r s c lam ↦ u.1) (hpick' _).1).symm.trans
          ((congrArg (fun e ↦ ((mrscGraph r s c lam).tgt e).1) heq).trans
            (congrArg (fun u : MrscVert r s c lam ↦ u.1) (hpick' _).1)))
      exact Option.some.inj (hm1.2.symm.trans (hv ▸ hm2.2))
  have hne_p : toPickWalk hr hs hk hc_dvd hle hpick harr hne hne_dir p ≠ .nil := by
    revert hp; cases p with
    | nil => simp [Graph.Walk.isCycle_def]
    | cons _ _ _ => simp [toPickWalk]
  rw [Graph.Walk.isCycle_def]
  have htrail := ((Graph.Walk.isTrail_def _).mp hp.isTrail).map_on
    (fun _ ha _ hb ↦ hfinj _ (hmem_p _ ha) _ (hmem_p _ hb))
  exact ⟨hne_p, hed_p ▸ htrail, by
    rw [hsupp_p, ← List.map_tail]
    exact hp.support_tail_nodup.map
      fun _ _ h ↦ Subtype.ext (congrArg (fun u : MrscVert r s c lam ↦ u.1) h)⟩

private theorem fromPickWalk_isCycle {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {S : ℤ × ZMod c → List SEDir} {pick : MrscVert r s c lam → BoundaryEdge lam}
    (hpick : IsFirstArrivalChoice r s c lam S pick)
    (hroot : (S ((k : ℤ), 0)).head? = some .south)
    [Fintype (CutoffVert r s c lam k)] [Fintype (CutoffEdge r s c lam k)]
    {arr : CutoffVert r s c lam k → List (CutoffEdge r s c lam k)}
    (harr : (cutoffGraph r s c lam k).toDirectedMultigraph.IsArrivalAssignment arr)
    (hne : ∀ v ≠ cutoffRoot hr hs hk hc_dvd hle, arr v ≠ [])
    (hne_dir : ∀ u : CutoffVert r s c lam k, u ≠ cutoffRoot hr hs hk hc_dvd hle →
      (arr u).map (fun e ↦ e.1.dir) = S u.1)
    {v : MrscVert r s c lam} (p : (firstArrivalGraph r s c lam pick).Walk v v) (hp : p.IsCycle)
    (hbdd : ∀ w ∈ p.support, w.1.1 ≤ (k : ℤ)) :
    ∃ q : ((cutoffGraph r s c lam k).toDirectedMultigraph.restrictGraph
        (DirectedMultigraph.firstArrivalTreeEdges (cutoffRoot hr hs hk hc_dvd hle) arr)).Walk
        ⟨v.1, v.2, hbdd v p.start_mem_support⟩ ⟨v.1, v.2, hbdd v p.end_mem_support⟩,
      q.IsCycle := by
  have hpick' := (isFirstArrivalChoice_def _ _ _ _ _ _).mp hpick
  let T := DirectedMultigraph.firstArrivalTreeEdges (cutoffRoot hr hs hk hc_dvd hle) arr
  let rt := cutoffRoot hr hs hk hc_dvd hle
  obtain ⟨_, huniq', hmemT⟩ := firstArrivalTreeEdges_indeg _ harr hne
  have hlift : ∀ {a b : MrscVert r s c lam} (w : (firstArrivalGraph r s c lam pick).Walk a b)
      (hw : ∀ z ∈ w.support, z.1.1 ≤ (k : ℤ)),
      ∃ q : ((cutoffGraph r s c lam k).toDirectedMultigraph.restrictGraph T).Walk
          ⟨a.1, a.2, hw a w.start_mem_support⟩ ⟨b.1, b.2, hw b w.end_mem_support⟩,
        q.support.map (fun u ↦ (⟨u.1, u.2.1⟩ : MrscVert r s c lam)) = w.support ∧
        q.edges.map (fun e ↦ pick ⟨((cutoffGraph r s c lam k).tgt e).1,
          ((cutoffGraph r s c lam k).tgt e).2.1⟩) = w.edges := by
    intro a b w; induction w with
    | nil => intro _; exact ⟨.nil, by simp [Graph.Walk.support_nil], by simp [Graph.Walk.edges_nil]⟩
    | @cons x y z e h rest ih =>
      intro hw
      have hx_le : x.1.1 ≤ (k : ℤ) := hw x (by simp [Graph.Walk.support_cons])
      have hy_le : y.1.1 ≤ (k : ℤ) :=
        hw y (by simp [Graph.Walk.support_cons, rest.start_mem_support])
      obtain ⟨q', hq_supp, hq_ed⟩ := ih fun w hwm ↦ hw w (by simp [Graph.Walk.support_cons, hwm])
      rw [firstArrivalGraph_def, Graph.restrict_isLink, DirectedMultigraph.toGraph_isLink] at h
      obtain ⟨zm, rfl⟩ := h.1
      have hzm_le : zm.1.1 ≤ (k : ℤ) := by
        rcases h.2 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact (congrArg (fun u : MrscVert r s c lam ↦ u.1.1) ((hpick' zm).1.symm.trans h2)).symm ▸
            hy_le
        · exact (congrArg (fun u : MrscVert r s c lam ↦ u.1.1) ((hpick' zm).1.symm.trans h2)).symm ▸
            hx_le
      have hsrc_le : ((mrscGraph r s c lam).src (pick zm)).1.1 ≤ (k : ℤ) := by
        rcases h.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (congrArg (fun u : MrscVert r s c lam ↦ u.1.1) h1).symm ▸ hx_le
        · exact (congrArg (fun u : MrscVert r s c lam ↦ u.1.1) h1).symm ▸ hy_le
      have hzm_ne : zm.1 ≠ ((k : ℤ), 0) := fun hrt ↦ by
        have hhd := (hpick' zm).2; rw [hrt, hroot] at hhd
        have hdir : (mrscGraph r s c lam).dir (pick zm) = .south := (Option.some.inj hhd).symm
        have hsrc_w := congrArg Prod.fst (mrscAmbientGraph_src_of_dir_south (r := r) (s := s)
          (c := c) hdir)
        rw [mrscAmbientGraph_tgt, ← mrscGraph_tgt_coe, (hpick' zm).1, hrt,
          mrscAmbientGraph_src, ← mrscGraph_src_coe] at hsrc_w
        dsimp only at hsrc_w; omega
      let zc : CutoffVert r s c lam k := ⟨zm.1, zm.2, hzm_le⟩
      have hzc_ne : zc ≠ rt := fun heq ↦
        hzm_ne ((congrArg Subtype.val heq).trans (cutoffRoot_coe hr hs hk hc_dvd hle))
      obtain ⟨eT, ⟨heT, htgtT⟩, _⟩ := huniq' zc hzc_ne
      have hdir_eT : eT.1.dir = (mrscGraph r s c lam).dir (pick zm) := by
        have h1 := (hpick' zm).2; have h2 := congrArg List.head? (hne_dir zc hzc_ne)
        have hhd := (hmemT heT).2; rw [htgtT] at hhd
        rw [List.head?_map, hhd, Option.map_some] at h2
        exact Option.some.inj (h2.trans h1)
      have hsrc_eq : ((cutoffGraph r s c lam k).src eT : ℤ × ZMod c) =
          ((mrscGraph r s c lam).src (pick zm) : ℤ × ZMod c) := by
        rw [cutoffGraph_src_coe, mrscGraph_src_coe, ← mrscAmbientGraph_src]
        exact mrscAmbientGraph_src_eq_of_tgt_eq_of_dir_eq
          (by rw [← cutoffGraph_tgt_coe, htgtT, mrscAmbientGraph_tgt, ← mrscGraph_tgt_coe,
            (hpick' zm).1]) hdir_eT
      have hlinkT : ((cutoffGraph r s c lam k).toDirectedMultigraph.restrictGraph T).IsLink
          eT ⟨x.1, x.2, hx_le⟩ ⟨y.1, y.2, hy_le⟩ := by
        rw [DirectedMultigraph.restrictGraph_isLink]; refine ⟨heT, ?_⟩
        have htgt_val : ((cutoffGraph r s c lam k).tgt eT : ℤ × ZMod c) = zm.1 :=
          congrArg Subtype.val htgtT
        rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext (hsrc_eq.trans (congrArg Subtype.val h1)),
            Subtype.ext (htgt_val.trans (congrArg Subtype.val ((hpick' zm).1.symm.trans h2)))⟩
        · exact Or.inr ⟨Subtype.ext (hsrc_eq.trans (congrArg Subtype.val h1)),
            Subtype.ext (htgt_val.trans (congrArg Subtype.val ((hpick' zm).1.symm.trans h2)))⟩
      refine ⟨.cons eT hlinkT q', by simp [Graph.Walk.support_cons, hq_supp], ?_⟩
      simp only [Graph.Walk.edges_cons, List.map_cons, hq_ed]; congr 1
      have hzm_eq : (⟨((cutoffGraph r s c lam k).tgt eT).1,
          ((cutoffGraph r s c lam k).tgt eT).2.1⟩ : MrscVert r s c lam) = zm :=
        Subtype.ext (congrArg (fun u : CutoffVert r s c lam k ↦ u.1) htgtT)
      exact congrArg pick hzm_eq
  obtain ⟨q, hq_supp, hq_ed⟩ := hlift p hbdd
  rw [Graph.Walk.isCycle_def] at hp
  refine ⟨q, ?_⟩; rw [Graph.Walk.isCycle_def]
  refine ⟨?_, List.Nodup.of_map _ (hq_ed.symm ▸ hp.2.1), ?_⟩
  · intro hq0; subst hq0; simp only [Graph.Walk.edges_nil, List.map_nil] at hq_ed
    cases p with | nil => exact hp.1 rfl | cons _ _ _ => simp [Graph.Walk.edges_cons] at hq_ed
  · have htail : q.support.tail.map (fun u ↦ (⟨u.1, u.2.1⟩ : MrscVert r s c lam)) =
        p.support.tail := by rw [List.map_tail, hq_supp]
    exact List.Nodup.of_map _ (htail ▸ hp.2.2)

private def directedWalkToRestrict {V E : Type*} {G : DirectedMultigraph V E} {T : Finset E} :
    ∀ {a b : V}, G.DirectedWalk T a b → (G.restrictGraph T).Walk a b
  | _, _, .nil _ => .nil
  | _, _, .cons e he hs ht rest =>
    .cons e ((G.restrictGraph_isLink T e _ _).mpr ⟨he, Or.inl ⟨hs, ht⟩⟩)
      (directedWalkToRestrict rest)

private theorem le_mul_cutoff {r s c a b : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) :
    a ≤ r * s * (c * (max a b + 1)) ∧ b ≤ r * s * (c * (max a b + 1)) := by
  have h1 : max a b + 1 ≤ c * (max a b + 1) := Nat.le_mul_of_pos_left _ hc
  have h2 : c * (max a b + 1) ≤ r * s * (c * (max a b + 1)) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hs)
  exact ⟨by omega, by omega⟩

private theorem firstArrivalGraph_loopless {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (lam : YoungDiagram) (pick : MrscVert r s c lam → BoundaryEdge lam)
    (e : BoundaryEdge lam) (x : MrscVert r s c lam) :
    ¬ (firstArrivalGraph r s c lam pick).IsLink e x x := fun h ↦ by
  rw [firstArrivalGraph_def, Graph.restrict_isLink, DirectedMultigraph.toGraph_isLink] at h
  have hwt : ((mrscAmbientGraph r s c lam).tgt e).1 = ((mrscAmbientGraph r s c lam).src e).1 := by
    rw [mrscAmbientGraph_tgt, ← mrscGraph_tgt_coe, mrscAmbientGraph_src, ← mrscGraph_src_coe]
    rcases h.2 with ⟨hs', ht'⟩ | ⟨hs', ht'⟩ <;>
      exact congrArg (fun z : MrscVert r s c lam ↦ z.1.1) (ht'.trans hs'.symm)
  rcases SEDir.eq_south_or_eq_east ((mrscAmbientGraph r s c lam).dir e) with hd | hd
  · have := congrArg Prod.fst (mrscAmbientGraph_tgt_of_dir_south (r := r) (s := s) (c := c) hd)
    omega
  · have := congrArg Prod.fst (mrscAmbientGraph_tgt_of_dir_east (r := r) (s := s) (c := c) hd)
    omega

private theorem isTree_firstArrivalGraph_of_cutoff {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {S : ℤ × ZMod c → List SEDir}
    (hgt_k : ∀ w : ℤ, (k : ℤ) < w → ∀ i : ZMod c, S (w, i) = boringArrivalWord r s c w i)
    {pick : MrscVert r s c lam → BoundaryEdge lam} (hpick : IsFirstArrivalChoice r s c lam S pick)
    (hroot : (S ((k : ℤ), 0)).head? = some .south)
    [Fintype (CutoffVert r s c lam k)] [Fintype (CutoffEdge r s c lam k)]
    {arr : CutoffVert r s c lam k → List (CutoffEdge r s c lam k)}
    (harr : (cutoffGraph r s c lam k).toDirectedMultigraph.IsArrivalAssignment arr)
    (hne : ∀ v ≠ cutoffRoot hr hs hk hc_dvd hle, arr v ≠ [])
    (hne_dir : ∀ u : CutoffVert r s c lam k, u ≠ cutoffRoot hr hs hk hc_dvd hle →
      (arr u).map (fun e ↦ e.1.dir) = S u.1)
    (hT_cut : (cutoffGraph r s c lam k).toDirectedMultigraph.IsOutTree
      (cutoffRoot hr hs hk hc_dvd hle)
      (DirectedMultigraph.firstArrivalTreeEdges (cutoffRoot hr hs hk hc_dvd hle) arr)) :
    (firstArrivalGraph r s c lam pick).IsTree := by
  have hpick' := (isFirstArrivalChoice_def _ _ _ _ _ _).mp hpick
  let rt := cutoffRoot hr hs hk hc_dvd hle
  let rtm : MrscVert r s c lam := ⟨rt.1, rt.2.1⟩
  have hrtm_coe : rtm.1 = ((k : ℤ), 0) := cutoffRoot_coe hr hs hk hc_dvd hle
  let uY : ℕ → MrscVert r s c lam := fun m ↦ ⟨_, isMrscVert_yRay hr hs hk hc_dvd hle m⟩
  have hu0 : uY 0 = rtm := Subtype.ext (by dsimp only [uY]; rw [hrtm_coe]; simp)
  have hV : ∀ u : MrscVert r s c lam, u ∈ V(firstArrivalGraph r s c lam pick) := fun u ↦ by
    rw [firstArrivalGraph_def, (Graph.restrict_isSpanningSubgraph _ _).vertexSet_eq,
      DirectedMultigraph.toGraph_vertexSet]; exact Set.mem_univ u
  have hpick_reach : ∀ u : MrscVert r s c lam,
      (firstArrivalGraph r s c lam pick).Reachable ((mrscGraph r s c lam).src (pick u)) u :=
    fun u ↦ Graph.IsLink.reachable <| by
      rw [firstArrivalGraph_def, Graph.restrict_isLink, DirectedMultigraph.toGraph_isLink]
      exact ⟨⟨u, rfl⟩, Or.inl ⟨rfl, (hpick' u).1⟩⟩
  have hY_reach : ∀ m : ℕ, (firstArrivalGraph r s c lam pick).Reachable rtm (uY m) := fun m ↦ by
    induction m with
    | zero => rw [hu0]; exact Graph.Reachable.refl (hV rtm)
    | succ m ih =>
      have hdir : (mrscGraph r s c lam).dir (pick (uY m)) = .south := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have hh := (hpick' rtm).2; rw [hrtm_coe, hroot] at hh
          exact hu0.symm ▸ (Option.some.inj hh).symm
        · exact ((gt_cutoff_pick_cases hr hs hk hc_dvd hgt_k hpick (u := uY m)
            (lt_add_of_pos_right _ (by positivity))).1 ⟨m, hm, rfl⟩).1
      have hsrc : (mrscGraph r s c lam).src (pick (uY m)) = uY (m + 1) := Subtype.ext <| by
        have hs' := mrscAmbientGraph_src_of_dir_south (lam := lam) (r := r) (s := s) (c := c) hdir
        rw [mrscGraph_src_coe, ← mrscAmbientGraph_src, hs', mrscAmbientGraph_tgt,
          ← mrscGraph_tgt_coe, (hpick' (uY m)).1]
        exact Prod.ext (by dsimp only [uY]; push_cast; ring) (by dsimp only [uY]; push_cast; ring)
      exact ih.trans (hsrc ▸ (hpick_reach (uY m)).symm)
  have hT_reach : ∀ (t : ℕ) (w : MrscVert r s c lam),
      w.1 = ((k : ℤ) + (t : ℤ) * s, (t : ZMod c)) →
      (firstArrivalGraph r s c lam pick).Reachable rtm w := fun t ↦ by
    induction t with
    | zero =>
      intro w hw
      rw [show w = rtm from Subtype.ext (hw.trans (by rw [hrtm_coe]; simp))]
      exact Graph.Reachable.refl (hV rtm)
    | succ t ih =>
      intro w hw
      by_cases hy : YRay r c k w.1
      · obtain ⟨m, _, hm⟩ := hy; rw [show w = uY m from Subtype.ext hm]; exact hY_reach m
      · obtain ⟨_, t', _, hwt', hsrc⟩ := (gt_cutoff_pick_cases hr hs hk hc_dvd hgt_k hpick
          (by rw [hw]; exact lt_add_of_pos_right _ (by positivity))).2.2 hy
        have hwt_t : t' = t + 1 := by
          have := (congrArg Prod.fst hw).symm.trans (congrArg Prod.fst hwt')
          dsimp only at this
          have hmul : (t' : ℤ) * (s : ℤ) = ((t + 1 : ℕ) : ℤ) * (s : ℤ) := by
            push_cast at this ⊢; linarith
          exact Nat.cast_injective (mul_right_cancel₀ (by positivity : (s : ℤ) ≠ 0) hmul)
        rw [hwt_t, Nat.add_sub_cancel] at hsrc
        exact (ih _ hsrc).trans (hpick_reach w)
  rw [Graph.isTree_def, Graph.connected_iff_forall_reachable, Graph.isForest_def]
  refine ⟨⟨⟨rtm, hV rtm⟩, fun x y _ _ ↦ ?_⟩, fun v p hp ↦ ?_⟩
  · have hreach : ∀ z : MrscVert r s c lam,
        (firstArrivalGraph r s c lam pick).Reachable rtm z := fun z ↦ by
      rcases le_or_gt z.1.1 (k : ℤ) with hle_z | hgt_z
      · obtain ⟨w⟩ :=
          ((cutoffGraph r s c lam k).toDirectedMultigraph.reachesIn_iff_nonempty_directedWalk
            _ rt ⟨z.1, z.2, hle_z⟩).mp (hT_cut.2.2 _)
        exact (toPickWalk hr hs hk hc_dvd hle hpick harr hne hne_dir
          (directedWalkToRestrict w)).reachable (hV rtm)
      · by_cases hy : YRay r c k z.1
        · obtain ⟨m, _, hm⟩ := hy; exact (show z = uY m from Subtype.ext hm) ▸ hY_reach m
        · obtain ⟨_, t, _, hzt, _⟩ := (gt_cutoff_pick_cases hr hs hk hc_dvd hgt_k hpick
            hgt_z).2.2 hy
          exact hT_reach t z hzt
    exact (hreach x).symm.trans (hreach y)
  · by_cases hbdd : ∀ w ∈ p.support, w.1.1 ≤ (k : ℤ)
    · obtain ⟨q, hq⟩ :=
        fromPickWalk_isCycle hr hs hk hc_dvd hle hpick hroot harr hne hne_dir p hp hbdd
      exact (Graph.isForest_def.mp
        ((DirectedMultigraph.isOutTree_iff_isTree_and_indeg _ _ _).mp hT_cut).1.isForest)
        q hq
    · push Not at hbdd; obtain ⟨w₀, hw₀_mem, hw₀_gt⟩ := hbdd
      obtain ⟨wmax, hwmax_mem, hwmax⟩ := p.support.toFinset.exists_max_image
        (fun w : MrscVert r s c lam ↦ w.1.1) ⟨w₀, List.mem_toFinset.mpr hw₀_mem⟩
      have hwmax_gt : (k : ℤ) < wmax.1.1 :=
        hw₀_gt.trans_le (hwmax w₀ (List.mem_toFinset.mpr hw₀_mem))
      obtain ⟨e₁, he₁, e₂, he₂, hne_e, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := exists_two_edges_mem_isCycle
        (firstArrivalGraph_loopless hr hs lam pick) p hp (List.mem_toFinset.mp hwmax_mem)
      have hsrc_south_yRay : ∀ {e : BoundaryEdge lam},
          (mrscGraph r s c lam).dir e = .south →
          (k : ℤ) < ((mrscGraph r s c lam).src e).1.1 →
          YRay r c k ((mrscGraph r s c lam).src e).1 := fun {e} hd hgt_src ↦ by
        cases e with
        | east _ _ _ => simp [mrscGraph_dir] at hd
        | south x y hS =>
          have hx_zero : x = 0 := by
            by_contra hx0
            have hcell : (y, x - 1) ∈ lam :=
              mem_iff_lt_rowLen.mpr (by rw [← isBoundarySouthStep_iff.mp hS]; omega)
            have hwt := topRight_weight_le_of_le_rskDiagram hr hs hle (y, x - 1) hcell
            have hsrc_fst : ((mrscGraph r s c lam).src (BoundaryEdge.south x y hS)).1.1 =
                (s : ℤ) * x + (r : ℤ) * (y + 1) := by
              simp [mrscGraph_src_coe, mrscVertexMap_apply]
            dsimp only at hwt
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hx0)] at hwt
            rw [hsrc_fst] at hgt_src
            have hwt_z : (s : ℤ) * x + (r : ℤ) * (y + 1) ≤ (k : ℤ) := by exact_mod_cast hwt
            omega
          subst hx_zero
          have hsrc_eq : ((mrscGraph r s c lam).src (BoundaryEdge.south 0 y hS)).1 =
              ((r : ℤ) * (y + 1 : ℕ), ((-(y + 1 : ℤ) : ℤ) : ZMod c)) := by
            simp [mrscGraph_src_coe, mrscVertexMap_apply]
          have hgt_y : s * k₁ < y + 1 := by
            rw [hsrc_eq, hk] at hgt_src; dsimp only at hgt_src; push_cast at hgt_src
            have hmul : (r : ℤ) * ((s * k₁ : ℕ) : ℤ) < (r : ℤ) * ((y + 1 : ℕ) : ℤ) := by
              push_cast; linarith
            exact_mod_cast lt_of_mul_lt_mul_left hmul (by positivity)
          obtain ⟨qc, hqc⟩ := hc_dvd
          refine ⟨y + 1 - s * k₁, by omega, hsrc_eq.trans (Prod.ext ?_ ?_)⟩
          · rw [hk]; push_cast [Nat.cast_sub hgt_y.le]; ring
          · rw [Nat.cast_sub hgt_y.le, hqc]; push_cast; simp
      have hinc_cases : ∀ {e y}, e ∈ p.edges → (firstArrivalGraph r s c lam pick).IsLink e wmax y →
          (YRay r c k wmax.1 ∧ (∃ y' : MrscVert r s c lam,
            y'.1 = (wmax.1.1 - (r : ℤ), wmax.1.2 + 1) ∧ e = pick y')) ∨
          (¬ YRay r c k wmax.1 ∧ e = pick wmax) := fun {e y} he hlink ↦ by
        have hy_supp : y ∈ p.support := p.mem_support_of_isLink_of_mem_edges hlink.symm he
        have hy_le : y.1.1 ≤ wmax.1.1 := hwmax y (List.mem_toFinset.mpr hy_supp)
        rw [firstArrivalGraph_def, Graph.restrict_isLink,
          DirectedMultigraph.toGraph_isLink] at hlink
        obtain ⟨z, rfl⟩ := hlink.1
        rcases hlink.2 with ⟨hs', ht'⟩ | ⟨hs', ht'⟩
        · have hzy : z = y := (hpick' z).1.symm.trans ht'
          subst hzy
          have hdirS : (mrscGraph r s c lam).dir (pick z) = .south := by
            rcases SEDir.eq_south_or_eq_east ((mrscGraph r s c lam).dir (pick z)) with hd | hd
            · exact hd
            · have hwt := congrArg Prod.fst
                (mrscGraph_tgt_of_dir_east (r := r) (s := s) (c := c) hd)
              rw [(hpick' z).1, hs'] at hwt; dsimp only at hwt; omega
          have hY_wmax : YRay r c k wmax.1 :=
            hs' ▸ hsrc_south_yRay hdirS (hs'.symm ▸ hwmax_gt)
          have hz_pt : z.1 = (wmax.1.1 - (r : ℤ), wmax.1.2 + 1) := by
            have := mrscGraph_tgt_of_dir_south (r := r) (s := s) (c := c) hdirS
            rwa [(hpick' z).1, hs'] at this
          exact Or.inl ⟨hY_wmax, z, hz_pt, rfl⟩
        · have hzw : z = wmax := (hpick' z).1.symm.trans ht'
          subst hzw
          by_cases hY : YRay r c k z.1
          · exfalso
            have hdir := ((gt_cutoff_pick_cases hr hs hk hc_dvd hgt_k hpick hwmax_gt).1 hY).1
            have hwt := congrArg Prod.fst
              (mrscGraph_src_of_dir_south (r := r) (s := s) (c := c) hdir)
            rw [(hpick' z).1, hs'] at hwt; dsimp only at hwt; omega
          · exact Or.inr ⟨hY, rfl⟩
      rcases hinc_cases he₁ hy₁ with ⟨hY₁, y₁', hy₁', rfl⟩ | ⟨hnotY₁, rfl⟩
      · rcases hinc_cases he₂ hy₂ with ⟨_, y₂', hy₂', rfl⟩ | ⟨hnotY₂, _⟩
        · exact hne_e (congrArg pick (Subtype.ext (hy₁'.trans hy₂'.symm)))
        · exact absurd hY₁ hnotY₂
      · rcases hinc_cases he₂ hy₂ with ⟨hY₂, _⟩ | ⟨_, rfl⟩
        · exact absurd hY₂ hnotY₁
        · exact hne_e rfl

private theorem head?_root_south_of_isTree {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {S : ℤ × ZMod c → List SEDir} (hperm : ∀ u, (S u).Perm (mrscArrivalWord r s c lam u))
    (hgt_k : ∀ w : ℤ, (k : ℤ) < w → ∀ i : ZMod c, S (w, i) = boringArrivalWord r s c w i)
    {pick : MrscVert r s c lam → BoundaryEdge lam} (hpick : IsFirstArrivalChoice r s c lam S pick)
    (hTree : (firstArrivalGraph r s c lam pick).IsTree) :
    (S ((k : ℤ), 0)).head? = some .south := by
  have hpick' := (isFirstArrivalChoice_def _ _ _ _ _ _).mp hpick
  by_contra hns
  let rt := cutoffRoot hr hs hk hc_dvd hle
  let rtm : MrscVert r s c lam := ⟨rt.1, rt.2.1⟩
  have hrtm_coe : rtm.1 = ((k : ℤ), 0) := cutoffRoot_coe hr hs hk hc_dvd hle
  let InA : MrscVert r s c lam → Prop := fun u ↦
    u.1.1 ≤ (k : ℤ) ∨ ∃ t : ℕ, 0 < t ∧ u.1 = ((k : ℤ) + (t : ℤ) * s, (t : ZMod c)) ∧
      ∀ t', 0 < t' → t' ≤ t → ¬ YRay r c k ((k : ℤ) + (t' : ℤ) * s, (t' : ZMod c))
  have hrt_dir : (mrscGraph r s c lam).dir (pick rtm) = .east := by
    have hne : S ((k : ℤ), 0) ≠ [] := fun h0 ↦ by
      have := (hperm ((k : ℤ), 0)).length_eq
      rw [h0, List.length_nil, mrscArrivalWord_cutoffRoot_eq hr hs hk hc_dvd hle] at this
      simp at this
    obtain ⟨d, _, hd⟩ := List.exists_cons_of_ne_nil hne
    have h1 := (hpick' rtm).2
    rw [hrtm_coe, hd, List.head?_cons, Option.some.injEq] at h1
    cases d
    · exfalso; apply hns; rw [hd, List.head?_cons]
    · exact h1.symm
  have hinv_step : ∀ u : MrscVert r s c lam,
      InA u ↔ InA ((mrscGraph r s c lam).src (pick u)) := fun u ↦ by
    rcases le_or_gt u.1.1 (k : ℤ) with hu_le | hu_gt
    · by_cases hur : u = rtm
      · subst hur
        have hsrc_w := congrArg Prod.fst
          (mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c) hrt_dir)
        rw [mrscAmbientGraph_src, ← mrscGraph_src_coe, mrscAmbientGraph_tgt, ← mrscGraph_tgt_coe,
          (hpick' rtm).1] at hsrc_w
        exact iff_of_true (Or.inl hu_le) (Or.inl (by dsimp only at hsrc_w; omega))
      · have hsrc_le : ((mrscGraph r s c lam).src (pick u)).1.1 ≤ (k : ℤ) := by
          rw [mrscGraph_src_coe, ← mrscAmbientGraph_src]
          refine tgt_cutoff_src_le_of_ne_root hr hs hk hc_dvd hle ?_ ?_
          · rw [mrscAmbientGraph_tgt, ← mrscGraph_tgt_coe, (hpick' u).1]; exact hu_le
          · rw [mrscAmbientGraph_tgt, ← mrscGraph_tgt_coe, (hpick' u).1]
            exact fun h ↦ hur (Subtype.ext (h.trans hrtm_coe.symm))
        exact iff_of_true (Or.inl hu_le) (Or.inl hsrc_le)
    · by_cases hy : YRay r c k u.1
      · obtain ⟨_, hYsrc⟩ := (gt_cutoff_pick_cases hr hs hk hc_dvd hgt_k hpick hu_gt).1 hy
        have hno : ∀ z : MrscVert r s c lam, (k : ℤ) < z.1.1 → YRay r c k z.1 → ¬ InA z :=
          fun z hz hYz hIn ↦ hIn.elim (fun h ↦ by omega)
            fun ⟨t, ht, hzt, hnoY⟩ ↦ hnoY t ht le_rfl (hzt ▸ hYz)
        have hsrc_gt : (k : ℤ) < ((mrscGraph r s c lam).src (pick u)).1.1 := by
          obtain ⟨m, hm, hm_eq⟩ := hYsrc; rw [hm_eq]; exact lt_add_of_pos_right _ (by positivity)
        exact iff_of_false (hno u hu_gt hy) (hno _ hsrc_gt hYsrc)
      · obtain ⟨_, t, ht, hut, hsrc⟩ := (gt_cutoff_pick_cases hr hs hk hc_dvd hgt_k hpick
          hu_gt).2.2 hy
        rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ t) with h_eq | ht_gt
        · obtain rfl : t = 1 := h_eq.symm
          have hsrc_le : ((mrscGraph r s c lam).src (pick u)).1.1 ≤ (k : ℤ) := by
            rw [hsrc]; simp
          exact iff_of_true (Or.inr ⟨1, Nat.one_pos, hut, fun t' ht'1 ht'2 ↦ by
            have ht1 : t' = 1 := by omega
            subst ht1
            rw [← hut]
            exact hy⟩) (Or.inl hsrc_le)
        · have hsrc_gt : (k : ℤ) < ((mrscGraph r s c lam).src (pick u)).1.1 := by
            rw [hsrc]; have : 0 < t - 1 := by omega
            exact lt_add_of_pos_right _ (by positivity)
          constructor
          · rintro (hle_u | ⟨t₁, _, hu₁, hno₁⟩)
            · omega
            · have ht_eq : t₁ = t := by
                have := (congrArg Prod.fst hut).symm.trans (congrArg Prod.fst hu₁)
                dsimp only at this
                have hcast : (t₁ : ℤ) = (t : ℤ) :=
                  mul_right_cancel₀ (by positivity : (s : ℤ) ≠ 0) (by linarith)
                exact Nat.cast_injective hcast
              subst t₁; exact Or.inr ⟨t - 1, by omega, hsrc, fun t' ht'1 ht'2 ↦
                hno₁ t' ht'1 (by omega)⟩
          · rintro (hle_s | ⟨t₁, _, hs₁, hno₁⟩)
            · omega
            · have ht_eq : t₁ = t - 1 := by
                have := (congrArg Prod.fst hsrc).symm.trans (congrArg Prod.fst hs₁)
                have hcast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Int.ofNat_sub (by omega)
                dsimp only at this
                have hcast2 : (t₁ : ℤ) = (t - 1 : ℕ) := by
                  have hmul : (t₁ : ℤ) * (s : ℤ) = ((t - 1 : ℕ) : ℤ) * (s : ℤ) := by linarith
                  exact mul_right_cancel₀ (by positivity : (s : ℤ) ≠ 0) hmul
                exact Nat.cast_injective hcast2
              subst t₁; refine Or.inr ⟨t, ht, hut, fun t' ht'1 ht'2 ↦ ?_⟩
              exact (lt_or_eq_of_le ht'2).elim (fun hlt ↦ hno₁ t' ht'1 (by omega))
                (fun heq ↦ heq ▸ (hut ▸ hy))
  have hinv_walk : ∀ {a b : MrscVert r s c lam},
      (firstArrivalGraph r s c lam pick).Walk a b → (InA a ↔ InA b) := fun w ↦ by
    induction w with
    | nil => exact Iff.rfl
    | @cons x y _ e h _ ih =>
      rw [firstArrivalGraph_def, Graph.restrict_isLink, DirectedMultigraph.toGraph_isLink] at h
      obtain ⟨z, rfl⟩ := h.1
      rcases h.2 with ⟨hs', ht'⟩ | ⟨hs', ht'⟩
      · exact (show InA x ↔ InA y from by
          rw [← hs', ← ht', (hpick' z).1]; exact (hinv_step z).symm).trans ih
      · exact (show InA x ↔ InA y from by
          rw [← hs', ← ht', (hpick' z).1]; exact hinv_step z).trans ih
  let uy : MrscVert r s c lam := ⟨_, isMrscVert_yRay hr hs hk hc_dvd hle 1⟩
  have hV : ∀ u : MrscVert r s c lam, u ∈ V(firstArrivalGraph r s c lam pick) := fun u ↦ by
    rw [firstArrivalGraph_def, (Graph.restrict_isSpanningSubgraph _ _).vertexSet_eq,
      DirectedMultigraph.toGraph_vertexSet]; exact Set.mem_univ u
  obtain ⟨w, _⟩ := (hTree.connected.reachable (hV rtm) (hV uy)).exists_isPath
  rcases (hinv_walk w).mp (Or.inl (by rw [hrtm_coe])) with hle_uy | ⟨t, ht, hut, hnoY⟩
  · dsimp only [uy] at hle_uy; omega
  · exact hnoY t ht le_rfl (hut ▸ ⟨1, Nat.one_pos, rfl⟩)

/-- Proposition 5.5 (`image works`): for `0 < r`, `0 < s`, `0 < c`, and a family `S` permuting
the arrival words of `M_{r,s,c}(lam)`, `S` is the arrival-word family of some Young diagram `μ`
iff (1) `S (w, i) = boringArrivalWord r s c w i` for all sufficiently large `w`, and (2) the
first-arrival graph `firstArrivalGraph r s c lam pick` is a tree. -/
theorem exists_youngDiagram_mrscArrivalWord_eq_iff {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) {lam : YoungDiagram} {S : ℤ × ZMod c → List SEDir}
    (hperm : ∀ u, (S u).Perm (mrscArrivalWord r s c lam u)) :
    (∃ μ, ∀ u, mrscArrivalWord r s c μ u = S u) ↔
      (∃ v : ℕ, ∀ w : ℤ, (v : ℤ) < w → ∀ i : ZMod c, S (w, i) = boringArrivalWord r s c w i) ∧
        (∃ pick, IsFirstArrivalChoice r s c lam S pick ∧
          (firstArrivalGraph r s c lam pick).IsTree) := by
  constructor
  · rintro ⟨μ, hμ⟩
    have hgt_μ : ∀ w : ℤ, (maxTopRightWeight r s μ : ℤ) < w → ∀ i : ZMod c,
        S (w, i) = boringArrivalWord r s c w i := fun w hw i ↦ by
      rw [← hμ]
      exact mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram hr hs
        (le_rskDiagram_maxTopRightWeight hr hs μ) hw i
    obtain ⟨pick, hpick⟩ := exists_isFirstArrivalChoice hr hs lam hperm
    refine ⟨⟨maxTopRightWeight r s μ, hgt_μ⟩, pick, hpick, ?_⟩
    set k₁ := c * (max (maxTopRightWeight r s lam) (maxTopRightWeight r s μ) + 1)
    set k := r * s * k₁
    have hk_eq : k = r * s * k₁ := rfl
    have hc_dvd : c ∣ k₁ := dvd_mul_right c _
    obtain ⟨hle_w, hμ_w⟩ := le_mul_cutoff (a := maxTopRightWeight r s lam)
      (b := maxTopRightWeight r s μ) hr hs hc
    have hle : lam ≤ rskDiagram r s k := (maxTopRightWeight_le_iff hr hs).mp hle_w
    have hμ_le_k : μ ≤ rskDiagram r s k := (maxTopRightWeight_le_iff hr hs).mp hμ_w
    have hroot : (S ((k : ℤ), 0)).head? = some .south := by
      rw [← hμ, mrscArrivalWord_cutoffRoot_eq hr hs hk_eq hc_dvd hμ_le_k]; rfl
    obtain ⟨arr, harr, hne, hne_dir, hrt_dir⟩ :=
      exists_cutoff_arr_of_perm hr hs hk_eq hc_dvd hle hperm hroot
    have _ := finite_cutoffVert hr hs c lam k; have _ := finite_cutoffEdge hr hs c lam k
    let _ := Fintype.ofFinite (CutoffVert r s c lam k)
    let _ := Fintype.ofFinite (CutoffEdge r s c lam k)
    have hT_cut : (cutoffGraph r s c lam k).toDirectedMultigraph.IsOutTree
        (cutoffRoot hr hs hk_eq hc_dvd hle)
        (DirectedMultigraph.firstArrivalTreeEdges (cutoffRoot hr hs hk_eq hc_dvd hle) arr) := by
      rw [← exists_youngDiagram_cutoff_iff hr hs hk_eq hc_dvd hle harr hne]
      refine ⟨μ, hμ_le_k, fun u hu ↦ (hμ u.1).trans (hne_dir u hu).symm, by rw [hμ, hrt_dir],
        fun u _ hm ↦ ?_⟩
      rw [hμ]; exact List.eq_nil_of_length_eq_zero ((hperm u).length_eq.trans (by
        rw [(mrscArrivalWord_eq_nil_iff hr hs).mpr hm]; rfl))
    exact isTree_firstArrivalGraph_of_cutoff hr hs hk_eq hc_dvd hle
      (fun w hw i ↦ hgt_μ w (lt_of_le_of_lt (by exact_mod_cast hμ_w) hw) i)
      hpick hroot harr hne hne_dir hT_cut
  · rintro ⟨⟨v, hgt⟩, pick, hpick, hTree⟩
    set k₁ := c * (max v (maxTopRightWeight r s lam) + 1)
    set k := r * s * k₁
    have hk_eq : k = r * s * k₁ := rfl
    have hc_dvd : c ∣ k₁ := dvd_mul_right c _
    obtain ⟨hv_w, hle_w⟩ := le_mul_cutoff (a := v) (b := maxTopRightWeight r s lam) hr hs hc
    have hle : lam ≤ rskDiagram r s k := (maxTopRightWeight_le_iff hr hs).mp hle_w
    have hgt_k : ∀ w : ℤ, (k : ℤ) < w → ∀ i : ZMod c, S (w, i) = boringArrivalWord r s c w i :=
      fun w hw i ↦ hgt w (lt_of_le_of_lt (by exact_mod_cast hv_w) hw) i
    have hroot := head?_root_south_of_isTree hr hs hk_eq hc_dvd hle hperm hgt_k hpick hTree
    obtain ⟨arr, harr, hne, hne_dir, hrt_dir⟩ :=
      exists_cutoff_arr_of_perm hr hs hk_eq hc_dvd hle hperm hroot
    have _ := finite_cutoffVert hr hs c lam k; have _ := finite_cutoffEdge hr hs c lam k
    let _ := Fintype.ofFinite (CutoffVert r s c lam k)
    let _ := Fintype.ofFinite (CutoffEdge r s c lam k)
    let rt := cutoffRoot hr hs hk_eq hc_dvd hle
    let T_cut := DirectedMultigraph.firstArrivalTreeEdges rt arr
    let G_cut := (cutoffGraph r s c lam k).toDirectedMultigraph.restrictGraph T_cut
    have hfor : G_cut.IsForest := Graph.isForest_def.mpr fun _ _ hp ↦
      (Graph.isForest_def.mp hTree.isForest) _
        (toPickWalk_isCycle hr hs hk_eq hc_dvd hle hpick harr hne hne_dir _ hp)
    have hV_eq : V(G_cut).ncard = E(G_cut).ncard + 1 := by
      rw [DirectedMultigraph.restrictGraph_vertexSet, DirectedMultigraph.restrictGraph_edgeSet,
        Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_coe_finset]
      obtain ⟨hr', huniq, _⟩ := firstArrivalTreeEdges_indeg _ harr hne
      have heq_card : T_cut.card = Fintype.card {v : CutoffVert r s c lam k // v ≠ rt} := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun e ↦ ⟨(cutoffGraph r s c lam k).tgt e.1, hr' e.1 e.2⟩
            invFun := fun v ↦ ⟨(huniq v.1 v.2).choose, (huniq v.1 v.2).choose_spec.1.1⟩
            left_inv := fun e ↦ Subtype.ext
              ((huniq _ (hr' e.1 e.2)).choose_spec.2 e.1 ⟨e.2, rfl⟩).symm
            right_inv := fun v ↦ Subtype.ext (huniq v.1 v.2).choose_spec.1.2 }
      have hrt1 : Fintype.card {v : CutoffVert r s c lam k // v = rt} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨rt, rfl⟩, fun x ↦ Subtype.ext x.2⟩
      rw [heq_card, Fintype.card_subtype_compl, hrt1]
      have hpos : 0 < Fintype.card (CutoffVert r s c lam k) := Fintype.card_pos_iff.mpr ⟨rt⟩
      omega
    have hOut : (cutoffGraph r s c lam k).toDirectedMultigraph.IsOutTree rt T_cut :=
      (DirectedMultigraph.isOutTree_firstArrivalTreeEdges_iff_isTree harr hne).mpr
        (Graph.isTree_iff_isForest_and_ncard_vertexSet_eq.mpr ⟨hfor, hV_eq⟩)
    obtain ⟨μ, hμ_le, hμ_ne, hμ_rt, hμ_out⟩ :=
      (exists_youngDiagram_cutoff_iff hr hs hk_eq hc_dvd hle harr hne).mpr hOut
    refine ⟨μ, fun u ↦ ?_⟩
    rcases le_or_gt u.1 (k : ℤ) with hu_le | hu_gt
    · by_cases hm : IsMrscVert r s c lam u
      · let uc : CutoffVert r s c lam k := ⟨u, hm, hu_le⟩
        by_cases hur : uc = rt
        · rw [show u = ((k : ℤ), 0) from
              (congrArg Subtype.val hur).trans (cutoffRoot_coe hr hs hk_eq hc_dvd hle),
            hμ_rt, hrt_dir]
        · exact (hμ_ne uc hur).trans (hne_dir uc hur)
      · have hlam0 := (mrscArrivalWord_eq_nil_iff hr hs).mpr hm
        rw [hμ_out u hu_le hm, List.eq_nil_of_length_eq_zero ((hperm u).length_eq.trans (by
          rw [hlam0]; rfl))]
    · rw [mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram hr hs hμ_le hu_gt, hgt_k u.1 hu_gt]

end Papers.arxiv_2208_09310
end
