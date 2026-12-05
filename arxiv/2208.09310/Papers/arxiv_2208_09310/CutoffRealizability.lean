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

public import Papers.arxiv_2208_09310.CutoffGraph

import Mathlib.Tactic.Linarith

/-!
# Finite-Cutoff First-Arrival Realizability and Arrival-Word Injectivity

Formalizes the finite-cutoff equivalence between realizable arrival assignments on $M^{\le k}$
and `(k, [0])`-rooted out-arborescences (`exists_youngDiagram_cutoff_iff`), together with the
full injectivity of `mrscArrivalWord r s c` on `YoungDiagram` (`mrscArrivalWord_injective`),
from §5.2 of Eve Vidalis, *A Combinatorial Proof of Buryak-Feigin-Nakajima*
(`arXiv:2208.09310v2`), under standard Lean axioms.

## Main declarations

- `IsFirstArrivalChoice`, `firstArrivalGraph`, `exists_isFirstArrivalChoice`: first-arrival edge
  choice `pick` and undirected first-arrival subgraph $T_S \subseteq M_{r,s,c}(\lambda)$.
- `exists_youngDiagram_of_cutoffTour`, `sameMrscGraph_of_cutoff_words`,
  `firstArrivalTreeEdges_indeg`, `exists_youngDiagram_cutoff_iff`, `exists_cutoff_arr_of_perm`:
  anchored Eulerian tour and out-arborescence realizability on $M^{\le k}$.
- `mrscArrivalWord_injective`: injectivity of the arrival-word family `mrscArrivalWord r s c` on
  `YoungDiagram` for `0 < r`, `0 < s`.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §§5.1–5.2)

- Prop. `image works` (1845–1913, finite-cutoff realizability): `IsFirstArrivalChoice`,
  `firstArrivalGraph`, `exists_youngDiagram_cutoff_iff`, `exists_cutoff_arr_of_perm`.
- §5.1 arrival-word recovery: `mrscArrivalWord_injective`.

-/

public section
open scoped BigOperators Graph

namespace Papers.arxiv_2208_09310
open YoungDiagram

private theorem eq_of_perm_of_pairwise_lt :
    ∀ {l₁ l₂ : List ℤ}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: _, b :: _, hp, h₁, h₂ => by
    obtain ⟨ha₁, ht₁⟩ := List.pairwise_cons.mp h₁
    obtain ⟨hb₂, ht₂⟩ := List.pairwise_cons.mp h₂
    have hab : a = b := by
      rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hb'; · rfl
      rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | ha'; · rfl
      exact absurd ((ha₁ b hb').trans (hb₂ a ha')) (lt_irrefl a)
    subst hab; exact congrArg (a :: ·)
      (eq_of_perm_of_pairwise_lt (by simpa using List.cons_perm_iff_perm_erase.mp hp) ht₁ ht₂)

private theorem exists_perm_map_eq {α β : Type*} :
    ∀ (w : List β) (l : List α) (f : α → β), w.Perm (l.map f) →
      ∃ l' : List α, l'.Perm l ∧ l'.map f = w
  | [], l, _, hp => ⟨[], by simpa using hp.symm, rfl⟩
  | _ :: w', l, f, hp => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hp.subset List.mem_cons_self)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    have hperm : (a :: (l₁ ++ l₂)).Perm (l₁ ++ a :: l₂) := List.perm_middle.symm
    obtain ⟨l'', hl'', hm''⟩ :=
      exists_perm_map_eq w' (l₁ ++ l₂) f ((hp.trans (hperm.symm.map f)).cons_inv)
    exact ⟨a :: l'', (hl''.cons a).trans hperm, by simp [hm'']⟩

private theorem perm_replicate_eq {α : Type*} {l : List α} {n : ℕ} {a : α}
    (hp : l.Perm (List.replicate n a)) : l = List.replicate n a :=
  List.eq_replicate_iff.mpr ⟨hp.length_eq.trans (List.length_replicate ..),
    fun _ hx ↦ List.eq_of_mem_replicate (hp.subset hx)⟩

private theorem list_split_pairwise_lt :
    ∀ {l : List ℤ}, l.Pairwise (· < ·) → ∀ {a : ℤ}, a ∈ l →
      ∃ pref : List ℤ, l = pref ++ a :: l.filter (fun j ↦ decide (a < j))
  | [], _, _, ha => by simp at ha
  | x :: tl, hp, a, ha => by
    obtain ⟨hx_lt, htl_p⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp ha with rfl | hmem
    · refine ⟨[], ?_⟩; rw [List.filter_cons]; split_ifs with h
      · exact absurd (of_decide_eq_true h) (lt_irrefl a)
      · rw [List.filter_eq_self.mpr fun y hy ↦ decide_eq_true (hx_lt y hy)]; rfl
    · obtain ⟨pref, hpref⟩ := list_split_pairwise_lt htl_p hmem
      refine ⟨x :: pref, ?_⟩; rw [List.filter_cons]; split_ifs with h
      · exact absurd (of_decide_eq_true h) (hx_lt a hmem).not_gt
      · exact congrArg (x :: ·) hpref

/-! ### 1. First-arrival graphs and finite-cutoff realizability -/

/-- Predicate that `pick` selects a valid first-arrival edge at every active vertex of `M`
matching the first letter of `S`. -/
def IsFirstArrivalChoice (r s c : ℕ) (lam : YoungDiagram)
    (S : ℤ × ZMod c → List SEDir) (pick : MrscVert r s c lam → BoundaryEdge lam) : Prop :=
  ∀ u : MrscVert r s c lam, (mrscGraph r s c lam).tgt (pick u) = u ∧
    (S u.1).head? = some ((mrscGraph r s c lam).dir (pick u))

theorem isFirstArrivalChoice_def (r s c : ℕ) (lam : YoungDiagram)
    (S : ℤ × ZMod c → List SEDir) (pick : MrscVert r s c lam → BoundaryEdge lam) :
    IsFirstArrivalChoice r s c lam S pick ↔ ∀ u : MrscVert r s c lam,
      (mrscGraph r s c lam).tgt (pick u) = u ∧
        (S u.1).head? = some ((mrscGraph r s c lam).dir (pick u)) := Iff.rfl

/-- First-arrival graph $T_S$ as an undirected subgraph of `M_{r,s,c}(lam)` restricted to
`Set.range pick`. -/
def firstArrivalGraph (r s c : ℕ) (lam : YoungDiagram)
    (pick : MrscVert r s c lam → BoundaryEdge lam) :
    Graph (MrscVert r s c lam) (BoundaryEdge lam) :=
  (mrscGraph r s c lam).toDirectedMultigraph.toGraph.restrict (Set.range pick)

theorem firstArrivalGraph_def (r s c : ℕ) (lam : YoungDiagram)
    (pick : MrscVert r s c lam → BoundaryEdge lam) :
    firstArrivalGraph r s c lam pick =
      (mrscGraph r s c lam).toDirectedMultigraph.toGraph.restrict (Set.range pick) := by
  rw [firstArrivalGraph]

theorem exists_isFirstArrivalChoice {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (lam : YoungDiagram) {S : ℤ × ZMod c → List SEDir}
    (hperm : ∀ u, (S u).Perm (mrscArrivalWord r s c lam u)) :
    ∃ pick, IsFirstArrivalChoice r s c lam S pick := by
  classical
  have h1 : ∀ u : MrscVert r s c lam, ∃ e : BoundaryEdge lam,
      (mrscGraph r s c lam).tgt e = u ∧
        (S u.1).head? = some ((mrscGraph r s c lam).dir e) := fun u ↦ by
    have hne : S u.1 ≠ [] := fun h0 ↦ (mrscArrivalWord_ne_nil_iff hr hs).mpr u.2 <|
      List.eq_nil_of_length_eq_zero ((hperm u.1).length_eq.symm.trans (by simp [h0]))
    obtain ⟨d, _, hd⟩ := List.exists_cons_of_ne_nil hne
    have hmem : d ∈ mrscArrivalWord r s c lam u.1 := (hperm u.1).subset (hd ▸ List.mem_cons_self)
    cases d
    · obtain ⟨j, ht, hdir⟩ := (mrscSin_pos_iff hr hs).mp
        ((count_south_mrscArrivalWord hr hs lam u.1) ▸ List.count_pos_iff.mpr hmem)
      exact ⟨mrscTour r s c lam j, Subtype.ext ht, by simpa [hd] using hdir.symm⟩
    · obtain ⟨j, ht, hdir⟩ := (mrscEin_pos_iff hr hs).mp
        ((count_east_mrscArrivalWord hr hs lam u.1) ▸ List.count_pos_iff.mpr hmem)
      exact ⟨mrscTour r s c lam j, Subtype.ext ht, by simpa [hd] using hdir.symm⟩
  exact ⟨fun u ↦ (h1 u).choose, fun u ↦ (h1 u).choose_spec⟩

private theorem card_south_fin_eq {r s k₁ : ℕ} (g : Fin ((r + s) * k₁) → SEDir)
    {E : ℤ → SEDir} (hag : ∀ i : Fin ((r + s) * k₁), E (-((k₁ * s : ℕ) : ℤ) + 1 + i.1) = g i)
    (hgt : ∀ j : ℤ, ((k₁ * r : ℕ) : ℤ) < j → E j = .east) :
    Nat.card {j : ℤ // E j = .south ∧ -((k₁ * s : ℕ) : ℤ) < j} =
      Nat.card {i : Fin ((r + s) * k₁) // g i = .south} :=
  Nat.card_congr
    { toFun := fun ⟨j, hj, hlo⟩ ↦ by
        have hnot : ¬ ((k₁ * r : ℕ) : ℤ) < j := fun h ↦ by rw [hgt j h] at hj; cases hj
        obtain ⟨hidx, hid⟩ := cutoffIdx_spec (r := r) (s := s) (k₁ := k₁) hlo (not_lt.mp hnot)
        exact ⟨⟨_, hidx⟩, by rwa [← hag, hid]⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨-((k₁ * s : ℕ) : ℤ) + 1 + i.1, (hag i).trans hi, by omega⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by dsimp only; omega)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext (by dsimp only; omega)) }

private theorem card_south_gt_cutoff {r s k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) {ν : YoungDiagram} (hle : ν ≤ rskDiagram r s k) :
    Nat.card {j : ℤ // boundarySeq ν j = .south ∧ -((k₁ * s : ℕ) : ℤ) < j} = k₁ * s := by
  have hch := (isEventuallySE_boundarySeq ν).charge_eq_kCharge (-((k₁ * s : ℕ) : ℤ))
  rw [charge_boundarySeq, SEDir.kCharge_def] at hch
  have hE0 : Nat.card {j : ℤ // boundarySeq ν j = .east ∧ j ≤ -((k₁ * s : ℕ) : ℤ)} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨j, hjE, hjle⟩ ↦ by
      obtain ⟨_, ht⟩ := boundaryTour_le_neg_mul hr hs hk hle hjle
      rw [boundarySeq_apply, ht] at hjE; cases hjE⟩)
  omega

theorem exists_youngDiagram_of_cutoffTour {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {tour : Fin ((r + s) * k₁) → CutoffEdge r s c lam k}
    (htour : (cutoffGraph r s c lam k).toDirectedMultigraph.IsAnchoredEulerianTour
      (cutoffRoot hr hs hk hc_dvd hle) tour) :
    ∃ μ : YoungDiagram, μ ≤ rskDiagram r s k ∧
      (∀ u : CutoffVert r s c lam k, u ≠ cutoffRoot hr hs hk hc_dvd hle →
        mrscArrivalWord r s c μ u.1 =
          (((cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList tour u).map
            fun e ↦ e.1.dir)) ∧
      mrscArrivalWord r s c μ ((k : ℤ), 0) =
        .south :: (((cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList tour
          (cutoffRoot hr hs hk hc_dvd hle)).map fun e ↦ e.1.dir) ∧
      (∀ u : ℤ × ZMod c, u.1 ≤ (k : ℤ) → ¬ IsMrscVert r s c lam u →
        mrscArrivalWord r s c μ u = []) := by
  classical
  have hk_sum : (((r + s) * k₁ : ℕ) : ℤ) = ((k₁ * s : ℕ) : ℤ) + ((k₁ * r : ℕ) : ℤ) := by
    push_cast; ring
  let D : ℤ → SEDir := fun j ↦
    if _ : j ≤ -((k₁ * s : ℕ) : ℤ) then .south
    else if _ : ((k₁ * r : ℕ) : ℤ) < j then .east
    else (tour ⟨(j - (-((k₁ * s : ℕ) : ℤ) + 1)).toNat, by omega⟩).1.dir
  have hD_ev : SEDir.IsEventuallySE D :=
    ⟨max (k₁ * s) (k₁ * r) + 1, fun m hm ↦ ⟨by dsimp only [D]; split_ifs <;> first | rfl | omega,
      by dsimp only [D]; split_ifs <;> first | rfl | omega⟩⟩
  have hD_gt : ∀ j : ℤ, ((k₁ * r : ℕ) : ℤ) < j → D j = .east := fun j hj ↦ by
    dsimp only [D]; split_ifs <;> first | rfl | omega
  have hD_ag : ∀ i : Fin ((r + s) * k₁), D (-((k₁ * s : ℕ) : ℤ) + 1 + i.1) = (tour i).1.dir :=
    fun i ↦ by
      have hi2 : (i.1 : ℤ) < ((k₁ * s : ℕ) : ℤ) + ((k₁ * r : ℕ) : ℤ) := by
        rw [← hk_sum]; exact_mod_cast i.2
      dsimp only [D]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg (fun k : Fin ((r + s) * k₁) ↦ (tour k).1.dir) (Fin.ext (by simp))
  let φ := (Equiv.ofBijective tour htour.1).trans
    (Equiv.ofBijective (cutoffTour hr hs hk hle)
      (isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).1).symm
  have hφ : ∀ i, cutoffTour hr hs hk hle (φ i) = tour i := fun i ↦
    (Equiv.ofBijective (cutoffTour hr hs hk hle)
      (isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).1).apply_symm_apply (tour i)
  have hS_cnt : Nat.card {j : ℤ // D j = .south ∧ -((k₁ * s : ℕ) : ℤ) < j} = k₁ * s := by
    let eS : {i : Fin ((r + s) * k₁) // (tour i).1.dir = .south} ≃
        {i : Fin ((r + s) * k₁) // (cutoffTour hr hs hk hle i).1.dir = .south} :=
      { toFun := fun i ↦ ⟨φ i.1, (congrArg (fun e : CutoffEdge r s c lam k ↦ e.1.dir)
          (hφ i.1)).trans i.2⟩
        invFun := fun i ↦ ⟨φ.symm i.1, by
          have := congrArg (fun e : CutoffEdge r s c lam k ↦ e.1.dir) (hφ (φ.symm i.1))
          rw [φ.apply_symm_apply] at this; exact this.symm.trans i.2⟩
        left_inv := fun _ ↦ Subtype.ext (φ.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (φ.apply_symm_apply _) }
    rw [card_south_fin_eq (fun i ↦ (tour i).1.dir) hD_ag hD_gt, Nat.card_congr eS,
      ← card_south_fin_eq (E := boundarySeq lam) (fun i ↦ (cutoffTour hr hs hk hle i).1.dir)
        (fun i ↦ by rw [cutoffTour_apply_coe, mrscTour_apply, boundarySeq_apply])
        fun j hj ↦ by
          obtain ⟨_, ht⟩ := boundaryTour_gt_mul hr hs hk hle hj
          rw [boundarySeq_apply, ht]; rfl]
    exact card_south_gt_cutoff hr hs hk hle
  have hD_ch : SEDir.charge D = 0 := by
    rw [hD_ev.charge_eq_kCharge (-((k₁ * s : ℕ) : ℤ)), SEDir.kCharge_def]
    have hE0 : Nat.card {j : ℤ // D j = .east ∧ j ≤ -((k₁ * s : ℕ) : ℤ)} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨j, hjE, hjle⟩ ↦ by
        dsimp only [D] at hjE; rw [dite_eq_left hjle] at hjE; cases hjE⟩)
    rw [hE0, hS_cnt]; omega
  obtain ⟨μ, hμ_seq⟩ := (exists_boundarySeq_eq_iff D).mpr ⟨hD_ev, hD_ch⟩
  have hμ_col : μ.colLen 0 ≤ k₁ * s := by
    by_contra hlt; push Not at hlt
    have _ := (isEventuallySE_boundarySeq μ).finite_south_gt (-((k₁ * s : ℕ) : ℤ))
    let _ := Fintype.ofFinite {j : ℤ // boundarySeq μ j = .south ∧ -((k₁ * s : ℕ) : ℤ) < j}
    have hc := Fintype.card_le_of_injective (fun m : Fin (k₁ * s + 1) ↦
        (⟨μ.intBetaNumber m.1, boundarySeq_intBetaNumber μ m.1, by
          have := μ.strictAnti_intBetaNumber.antitone (Nat.lt_succ_iff.mp m.2)
          have : μ.intBetaNumber (k₁ * s) > -((k₁ * s : ℕ) : ℤ) := by
            rw [intBetaNumber_apply]
            have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt); omega
          omega⟩ : {j : ℤ // boundarySeq μ j = .south ∧ -((k₁ * s : ℕ) : ℤ) < j}))
      fun _ _ h ↦ Fin.ext (μ.strictAnti_intBetaNumber.injective (Subtype.mk.inj h))
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hμ_seq, hS_cnt] at hc; omega
  have hμ_row : μ.rowLen 0 ≤ k₁ * r := by
    by_contra hlt; push Not at hlt
    have hS := boundarySeq_intBetaNumber μ 0
    rw [hμ_seq, hD_gt _ (by rw [intBetaNumber_apply]; omega)] at hS; cases hS
  have htour_dir : ∀ i : Fin ((r + s) * k₁),
      (boundaryTour μ (-((k₁ * s : ℕ) : ℤ) + 1 + i.1)).dir = (tour i).1.dir := fun i ↦ by
    have := congrFun hμ_seq (-((k₁ * s : ℕ) : ℤ) + 1 + i.1)
    rw [boundarySeq_apply] at this; rw [this, hD_ag]
  have hroot_tgt : (mrscAmbientGraph r s c μ).tgt (mrscTour r s c μ (-((k₁ * s : ℕ) : ℤ))) =
      ((k : ℤ), 0) := by
    have hS : IsBoundarySouthStep μ 0 (k₁ * s) :=
      (isBoundarySouthStep_def _ _ _).mpr (Or.inl ⟨rfl, hμ_col⟩)
    have hb := boundaryTour_boundaryEdgeIndex (BoundaryEdge.south 0 (k₁ * s) hS)
    rw [show boundaryEdgeIndex (.south 0 (k₁ * s) hS) = -((k₁ * s : ℕ) : ℤ) by
      rw [boundaryEdgeIndex_south]; omega] at hb
    rw [mrscTour_apply, hb, mrscAmbientGraph_tgt, BoundaryEdge.tgtPt_south]
    exact mrscVertexMap_yAxis_cutoff hk hc_dvd
  have hvert_step : ∀ i : ℕ, (hi : i < (r + s) * k₁) →
      (mrscAmbientGraph r s c μ).tgt (mrscTour r s c μ (-((k₁ * s : ℕ) : ℤ) + 1 + i)) =
        ((cutoffGraph r s c lam k).tgt (tour ⟨i, hi⟩) : ℤ × ZMod c) := fun i ↦ by
    induction i with
    | zero =>
      intro hi
      have hcirc := (isCompleteCircuit_mrscAmbientTour r s c μ).2 (-((k₁ * s : ℕ) : ℤ))
      have hcirc' : (mrscAmbientGraph r s c μ).src
          (mrscTour r s c μ (-((k₁ * s : ℕ) : ℤ) + 1 + (0 : ℕ))) = ((k : ℤ), 0) := by
        simpa [add_assoc] using hcirc.symm.trans hroot_tgt
      have hsrc0 : ((cutoffGraph r s c lam k).src (tour ⟨0, hi⟩) : ℤ × ZMod c) = ((k : ℤ), 0) :=
        (congrArg Subtype.val (htour.src_zero hi)).trans (cutoffRoot_coe hr hs hk hc_dvd hle)
      rw [cutoffGraph_tgt_coe]
      exact mrscAmbientGraph_tgt_eq_of_src_eq_of_dir_eq
        (by rw [← cutoffGraph_src_coe, hcirc', hsrc0]) (htour_dir ⟨0, hi⟩)
    | succ i ih =>
      intro hi
      have hi' : i < (r + s) * k₁ := Nat.lt_of_succ_lt hi
      have hcirc := (isCompleteCircuit_mrscAmbientTour r s c μ).2 (-((k₁ * s : ℕ) : ℤ) + 1 + i)
      have hsrc : (mrscAmbientGraph r s c μ).src
          (mrscTour r s c μ (-((k₁ * s : ℕ) : ℤ) + 1 + ((i + 1 : ℕ) : ℤ))) =
          ((cutoffGraph r s c lam k).tgt (tour ⟨i, hi'⟩) : ℤ × ZMod c) := by
        rw [show -((k₁ * s : ℕ) : ℤ) + 1 + ((i + 1 : ℕ) : ℤ) =
          (-((k₁ * s : ℕ) : ℤ) + 1 + (i : ℤ)) + 1 by push_cast; ring, ← hcirc]; exact ih hi'
      rw [cutoffGraph_tgt_coe]
      exact mrscAmbientGraph_tgt_eq_of_src_eq_of_dir_eq
        (by rw [← cutoffGraph_src_coe, hsrc, congrArg Subtype.val (htour.tgt_eq_src_succ hi)])
        (htour_dir ⟨i + 1, hi⟩)
  have hμ_le : μ ≤ rskDiagram r s k := fun ⟨y₀, x₀⟩ hmem ↦ by
    rw [mem_rskDiagram_iff hr hs]; dsimp only
    have hx₀ : x₀ < k₁ * r :=
      (mem_iff_lt_rowLen.mp hmem).trans_le ((μ.rowLen_anti 0 y₀ (Nat.zero_le _)).trans hμ_row)
    let y₁ := μ.colLen x₀
    have hy₁_ge : y₀ + 1 ≤ y₁ := mem_iff_lt_colLen.mp hmem
    have hy₁_le : y₁ ≤ k₁ * s := (μ.colLen_anti 0 x₀ (Nat.zero_le _)).trans hμ_col
    let e := BoundaryEdge.east x₀ y₁ (isBoundaryEastStep_iff.mpr rfl)
    obtain ⟨hidx, hid⟩ := cutoffIdx_spec (r := r) (s := s) (k₁ := k₁)
      (j := (x₀ : ℤ) + 1 - y₁) (by omega) (by omega)
    have htgt_le : ((mrscAmbientGraph r s c μ).tgt e).1 ≤ (k : ℤ) := by
      have he_tour : mrscTour r s c μ (-((k₁ * s : ℕ) : ℤ) + 1 +
          (((x₀ : ℤ) + 1 - y₁ - (-((k₁ * s : ℕ) : ℤ) + 1)).toNat : ℤ)) = e := by
        rw [hid, mrscTour_apply, ← show boundaryEdgeIndex e = (x₀ : ℤ) + 1 - y₁ by
          rw [boundaryEdgeIndex_east], boundaryTour_boundaryEdgeIndex]
      rw [← he_tour, hvert_step _ hidx, cutoffGraph_tgt_coe]; exact (tour ⟨_, hidx⟩).2.2
    rw [mrscAmbientGraph_tgt, BoundaryEdge.tgtPt_east, mrscVertexMap_apply] at htgt_le
    dsimp only at htgt_le; have : s * (x₀ + 1) + r * y₁ ≤ k := by exact_mod_cast htgt_le
    nlinarith
  have hroot_card : mrscEin r s c μ ((k : ℤ), 0) = mrscEin r s c lam ((k : ℤ), 0) := by
    have _ := finite_cutoffEdge hr hs c lam k
    let _ := Fintype.ofFinite (CutoffEdge r s c lam k)
    have h1 : ∀ i : Fin ((r + s) * k₁),
        (cutoffGraph r s c lam k).tgt (tour i) = cutoffRoot hr hs hk hc_dvd hle ↔
          (mrscAmbientGraph r s c μ).tgt (mrscTour r s c μ (-((k₁ * s : ℕ) : ℤ) + 1 + i.1)) =
            ((k : ℤ), 0) := fun i ↦ by
      have hv := hvert_step i.1 i.2
      rw [congrArg tour (Fin.eta i i.2)] at hv
      rw [cutoffGraph_tgt_coe] at hv
      rw [Subtype.ext_iff, cutoffRoot_coe, cutoffGraph_tgt_coe, ← hv]
    have hbd_root : ∀ {e : BoundaryEdge μ}, (mrscAmbientGraph r s c μ).tgt e = ((k : ℤ), 0) →
        (mrscAmbientGraph r s c μ).dir e = .east →
        -((k₁ * s : ℕ) : ℤ) < boundaryEdgeIndex e ∧ boundaryEdgeIndex e ≤ ((k₁ * r : ℕ) : ℤ) :=
      fun {e} htgt hdir ↦ by
        have hsrc := congrArg Prod.fst (mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c)
          hdir)
        dsimp only at hsrc; rw [htgt] at hsrc; dsimp only at hsrc
        exact (boundaryEdge_cutoff_iff (c := c) hr hs hk hμ_le e).mp ⟨by omega, by rw [htgt]⟩
    have heq_len : mrscEin r s c μ ((k : ℤ), 0) =
        ((cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList tour
          (cutoffRoot hr hs hk hc_dvd hle)).length := by
      rw [DirectedMultigraph.length_tourArrivalList _ htour.1, DirectedMultigraph.indeg_def,
        DirectedMultigraph.inEdges_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
        mrscEin_eq_card_edges]
      refine (Nat.card_congr
        { toFun := fun ⟨e, htgt, hdir⟩ ↦ by
            have hbd := hbd_root htgt hdir
            obtain ⟨hidx, hid⟩ := cutoffIdx_spec (r := r) (s := s) (k₁ := k₁) hbd.1 hbd.2
            exact ⟨⟨_, hidx⟩, (h1 ⟨_, hidx⟩).mpr
              (by rw [hid, mrscTour_apply, boundaryTour_boundaryEdgeIndex]; exact htgt)⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨mrscTour r s c μ (-((k₁ * s : ℕ) : ℤ) + 1 + i.1),
            (h1 i).mp hi, by
              rw [mrscAmbientGraph_dir, mrscTour_apply, htour_dir i]
              exact cutoffEdge_tgt_root_dir_east hr _
                ((congrArg Subtype.val hi).trans (cutoffRoot_coe ..))⟩
          left_inv := fun ⟨e, htgt, hdir⟩ ↦ Subtype.ext <| by
            dsimp only; have hbd := hbd_root htgt hdir
            rw [(cutoffIdx_spec (r := r) (s := s) (k₁ := k₁) hbd.1 hbd.2).2,
              mrscTour_apply, boundaryTour_boundaryEdgeIndex]
          right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (Fin.ext (by
            dsimp only; rw [mrscTour_apply, boundaryEdgeIndex_boundaryTour]; omega)) }).trans
        (Nat.card_congr ((Equiv.ofBijective tour htour.1).subtypeEquiv fun _ ↦ by simp))
    have hlam_len := congrArg List.length
      (map_dir_cutoffRoot_arr_eq hr hs hk hc_dvd hle htour.isArrivalAssignment)
    rw [List.length_map, List.length_replicate] at hlam_len; rw [heq_len, hlam_len]
  refine ⟨μ, hμ_le, fun u hne ↦ tourArrivalList_cutoff_map_dir hr hs hk hc_dvd hle hμ_le
    htour_dir (fun i ↦ hvert_step i.1 i.2) hne, ?_, fun u hu_le hnot ↦ ?_⟩
  · rw [mrscArrivalWord_cutoffRoot_eq hr hs hk hc_dvd hμ_le, hroot_card,
      ← map_dir_cutoffRoot_arr_eq hr hs hk hc_dvd hle htour.isArrivalAssignment]
  · rw [mrscArrivalWord_eq_nil_iff hr hs]; rintro ⟨⟨p, hp⟩, hu⟩
    obtain ⟨e, he⟩ := isBoundaryVert_iff_exists_tgtPt.mp hp
    have htgt : (mrscAmbientGraph r s c μ).tgt e = u := by rw [mrscAmbientGraph_tgt, he, hu]
    have hne_rt : u ≠ ((k : ℤ), 0) := fun heq ↦
      hnot (heq ▸ cutoffRoot_coe hr hs hk hc_dvd hle ▸ (cutoffRoot hr hs hk hc_dvd hle).2.1)
    have hbd := (boundaryEdge_cutoff_iff hr hs hk hμ_le e).mp
      ⟨tgt_cutoff_src_le_of_ne_root hr hs hk hc_dvd hμ_le (htgt ▸ hu_le) (htgt ▸ hne_rt),
        htgt ▸ hu_le⟩
    obtain ⟨hidx, hid⟩ := cutoffIdx_spec (r := r) (s := s) (k₁ := k₁) hbd.1 hbd.2
    have hu_eq := hvert_step _ hidx
    rw [hid, mrscTour_apply, boundaryTour_boundaryEdgeIndex, htgt] at hu_eq
    exact hnot (hu_eq ▸ ((cutoffGraph r s c lam k).tgt (tour ⟨_, hidx⟩)).2.1)

theorem sameMrscGraph_of_cutoff_words {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam μ : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (hμ_le : μ ≤ rskDiagram r s k)
    (hperm_rt : mrscEin r s c μ ((k : ℤ), 0) = mrscEin r s c lam ((k : ℤ), 0))
    (hperm_ne : ∀ u : CutoffVert r s c lam k, u ≠ cutoffRoot hr hs hk hc_dvd hle →
      (mrscArrivalWord r s c μ u.1).Perm (mrscArrivalWord r s c lam u.1))
    (h_empty : ∀ u : ℤ × ZMod c, u.1 ≤ (k : ℤ) → ¬ IsMrscVert r s c lam u →
      mrscArrivalWord r s c μ u = []) : SameMrscGraph r s c lam μ := by
  rw [sameMrscGraph_iff_mrscEin_mrscSin hr hs]; intro u
  rcases le_or_gt u.1 (k : ℤ) with hu_le | hu_gt
  · by_cases hm : IsMrscVert r s c lam u
    · by_cases hu_rt : (⟨u, hm, hu_le⟩ : CutoffVert r s c lam k) = cutoffRoot hr hs hk hc_dvd hle
      · rw [show u = ((k : ℤ), 0) from (congrArg Subtype.val hu_rt).trans
            (cutoffRoot_coe hr hs hk hc_dvd hle), hperm_rt,
          mrscSin_cutoffRoot_eq_one hr hs hk hc_dvd hμ_le,
          mrscSin_cutoffRoot_eq_one hr hs hk hc_dvd hle]
        exact ⟨rfl, rfl⟩
      · have hp := hperm_ne ⟨u, hm, hu_le⟩ hu_rt
        rw [← count_east_mrscArrivalWord hr hs lam, ← count_east_mrscArrivalWord hr hs μ,
          ← count_south_mrscArrivalWord hr hs lam, ← count_south_mrscArrivalWord hr hs μ]
        exact ⟨hp.symm.count_eq .east, hp.symm.count_eq .south⟩
    · rw [← count_east_mrscArrivalWord hr hs lam, ← count_east_mrscArrivalWord hr hs μ,
        ← count_south_mrscArrivalWord hr hs lam, ← count_south_mrscArrivalWord hr hs μ,
        (mrscArrivalWord_eq_nil_iff hr hs).mpr hm, h_empty u hu_le hm]
      exact ⟨rfl, rfl⟩
  · rw [← count_east_mrscArrivalWord hr hs lam, ← count_east_mrscArrivalWord hr hs μ,
      ← count_south_mrscArrivalWord hr hs lam, ← count_south_mrscArrivalWord hr hs μ,
      mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram hr hs hle hu_gt,
      mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram hr hs hμ_le hu_gt]
    exact ⟨rfl, rfl⟩

theorem firstArrivalTreeEdges_indeg {V E : Type*} (G : DirectedMultigraph V E)
    [Fintype V] [Fintype E] {rt : V} {arr : V → List E}
    (harr : G.IsArrivalAssignment arr) (hne : ∀ v ≠ rt, arr v ≠ []) :
    (∀ e ∈ DirectedMultigraph.firstArrivalTreeEdges rt arr, G.tgt e ≠ rt) ∧
    (∀ v, v ≠ rt → ∃! e ∈ DirectedMultigraph.firstArrivalTreeEdges rt arr, G.tgt e = v) ∧
    (∀ {e}, e ∈ DirectedMultigraph.firstArrivalTreeEdges rt arr →
      G.tgt e ≠ rt ∧ (arr (G.tgt e)).head? = some e) := by
  refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_, fun {e} he ↦ ?_⟩
  · rcases (DirectedMultigraph.mem_firstArrivalTreeEdges _ _ _).mp he with ⟨v, hv, hh⟩
    exact (((harr v).2 e).mp (List.mem_of_head? hh)).symm ▸ hv
  · refine ⟨(arr v).head (hne v hv), ⟨(DirectedMultigraph.mem_firstArrivalTreeEdges _ _ _).mpr
      ⟨v, hv, List.head?_eq_some_head (hne v hv)⟩, ((harr v).2 _).mp (List.head_mem (hne v hv))⟩,
      fun e' ⟨he'T, ht'⟩ ↦ ?_⟩
    rcases (DirectedMultigraph.mem_firstArrivalTreeEdges _ _ _).mp he'T with ⟨w, -, hh'⟩
    have hw : w = v := (((harr w).2 e').mp (List.mem_of_head? hh')).symm.trans ht'
    rw [hw] at hh'; exact Option.some.inj (hh'.symm.trans (List.head?_eq_some_head (hne v hv)))
  · rcases (DirectedMultigraph.mem_firstArrivalTreeEdges _ _ _).mp he with ⟨v, hv, hh⟩
    exact (((harr v).2 e).mp (List.mem_of_head? hh)) ▸ ⟨hv, hh⟩

/-- Finite-cutoff characterization: under `lam ≤ rskDiagram r s k`, an arrival assignment `arr`
on `cutoffGraph r s c lam k` realizes a Young diagram `μ ≤ rskDiagram r s k` with arrival words
matching `arr` iff `firstArrivalTreeEdges` is a `(cutoffRoot)`-rooted out-arborescence. -/
theorem exists_youngDiagram_cutoff_iff {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k)
    [Fintype (CutoffVert r s c lam k)] [Fintype (CutoffEdge r s c lam k)]
    {arr : CutoffVert r s c lam k → List (CutoffEdge r s c lam k)}
    (harr : (cutoffGraph r s c lam k).toDirectedMultigraph.IsArrivalAssignment arr)
    (hne : ∀ v ≠ cutoffRoot hr hs hk hc_dvd hle, arr v ≠ []) :
    (∃ μ : YoungDiagram, μ ≤ rskDiagram r s k ∧
      (∀ u : CutoffVert r s c lam k, u ≠ cutoffRoot hr hs hk hc_dvd hle →
        mrscArrivalWord r s c μ u.1 = (arr u).map fun e ↦ e.1.dir) ∧
      mrscArrivalWord r s c μ ((k : ℤ), 0) =
        .south :: ((arr (cutoffRoot hr hs hk hc_dvd hle)).map fun e ↦ e.1.dir) ∧
      (∀ u : ℤ × ZMod c, u.1 ≤ (k : ℤ) → ¬ IsMrscVert r s c lam u →
        mrscArrivalWord r s c μ u = [])) ↔
      (cutoffGraph r s c lam k).toDirectedMultigraph.IsOutTree
        (cutoffRoot hr hs hk hc_dvd hle)
        (DirectedMultigraph.firstArrivalTreeEdges (cutoffRoot hr hs hk hc_dvd hle) arr) := by
  have hbal := isBalanced_cutoffGraph hr hs hk hc_dvd hle
  constructor
  · rintro ⟨μ, hμ_le, hμ_ne, hμ_root, hμ_empty⟩
    have hperm_ne : ∀ u : CutoffVert r s c lam k, u ≠ cutoffRoot hr hs hk hc_dvd hle →
        (mrscArrivalWord r s c μ u.1).Perm (mrscArrivalWord r s c lam u.1) := fun u hu ↦ by
      have hperm : (arr u).Perm ((cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList
            (cutoffTour hr hs hk hle) u) :=
        (List.perm_ext_iff_of_nodup (harr u).1 (DirectedMultigraph.nodup_tourArrivalList _
          (isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).1.1 u)).mpr fun e ↦ by
          rw [(harr u).2, DirectedMultigraph.mem_tourArrivalList_iff _
            (isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).1]
      rw [hμ_ne u hu, ← tourArrivalList_cutoffTour_map_dir hr hs hk hc_dvd hle hu]
      exact hperm.map _
    have hperm_rt : mrscEin r s c μ ((k : ℤ), 0) = mrscEin r s c lam ((k : ℤ), 0) := by
      have hcnt := congrArg (List.count SEDir.east) hμ_root
      rw [count_east_mrscArrivalWord hr hs, map_dir_cutoffRoot_arr_eq hr hs hk hc_dvd hle harr]
        at hcnt
      simpa using hcnt
    have hsame := sameMrscGraph_of_cutoff_words hr hs hk hc_dvd hle hμ_le hperm_rt hperm_ne hμ_empty
    obtain ⟨hr', huniq', hmem⟩ :=
      firstArrivalTreeEdges_indeg (cutoffGraph r s c lam k).toDirectedMultigraph harr hne
    refine isOutArborescence_of_dist_step (d := fun u : CutoffVert r s c lam k ↦
        cutoffTreeDist hr hs hk hc_dvd hμ_le ⟨u.1, (congrFun hsame.isMrscVert_eq u.1).mp u.2.1,
          u.2.2⟩) hr' huniq' fun e he ↦ ?_
    obtain ⟨hv, hhv⟩ := hmem he; set v := (cutoffGraph r s c lam k).tgt e
    let v_μ : CutoffVert r s c μ k := ⟨v.1, (congrFun hsame.isMrscVert_eq v.1).mp v.2.1, v.2.2⟩
    have hv_μ : v_μ ≠ cutoffRoot hr hs hk hc_dvd hμ_le := fun h ↦
      hv (Subtype.ext ((congrArg Subtype.val h).trans
        ((cutoffRoot_coe hr hs hk hc_dvd hμ_le).trans (cutoffRoot_coe hr hs hk hc_dvd hle).symm)))
    obtain ⟨e_μ, ⟨he_μ, htgt_μ⟩, _⟩ :=
      (isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hμ_le).2.1 v_μ hv_μ
    have hhd_μ := (head?_mrscArrivalWord_eq_of_mem_cutoffTreeEdges hr hs hk hc_dvd hμ_le he_μ).2
    rw [htgt_μ] at hhd_μ
    have hdir_e : e.1.dir = e_μ.1.dir := by
      have h1 := congrArg List.head? (hμ_ne v hv)
      rw [List.head?_map, hhv, Option.map_some] at h1
      exact Option.some.inj (h1.symm.trans hhd_μ)
    have hsrc_eq : ((cutoffGraph r s c lam k).src e : ℤ × ZMod c) =
        ((cutoffGraph r s c μ k).src e_μ : ℤ × ZMod c) := by
      rw [cutoffGraph_src_coe, cutoffGraph_src_coe]
      exact mrscAmbientGraph_src_eq_of_tgt_eq_of_dir_eq
        (by rw [← cutoffGraph_tgt_coe, ← cutoffGraph_tgt_coe (lam := μ), htgt_μ]) hdir_e
    have hdist := cutoffTreeDist_tgt hr hs hk hc_dvd hμ_le he_μ
    rw [htgt_μ] at hdist; rw [hdist]; congr 2; exact Subtype.ext hsrc_eq.symm
  · intro hT
    obtain ⟨tour, htour, harr_eq⟩ :=
      (DirectedMultigraph.exists_anchoredEulerianTour_arrivalList_iff hbal harr hne).mpr hT
    have hcard : (r + s) * k₁ = Fintype.card (CutoffEdge r s c lam k) :=
      (isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).card_eq
    let tour' : Fin ((r + s) * k₁) → CutoffEdge r s c lam k := tour ∘ Fin.cast hcard
    have htour' : (cutoffGraph r s c lam k).toDirectedMultigraph.IsAnchoredEulerianTour
        (cutoffRoot hr hs hk hc_dvd hle) tour' :=
      ⟨htour.1.comp (Fin.castOrderIso hcard).bijective, fun hm ↦
        ⟨htour.src_zero (hcard ▸ hm), (congrArg (fun j ↦ (cutoffGraph r s c lam k).tgt (tour j))
            (Fin.ext (by simp [hcard]))).trans (htour.tgt_last (hcard ▸ hm))⟩,
        fun i hi ↦ htour.tgt_eq_src_succ (hcard ▸ hi)⟩
    have harr_eq' : (cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList tour' = arr := by
      rw [← harr_eq]; funext u; simp only [DirectedMultigraph.tourArrivalList_def]
      congr 1; refine List.ext_getElem (by simp [hcard]) fun i hi _ ↦ by simp [tour']
    obtain ⟨μ, hμ_le, hμ_ne, hμ_root, hμ_out⟩ :=
      exists_youngDiagram_of_cutoffTour hr hs hk hc_dvd hle htour'
    exact ⟨μ, hμ_le, fun u hu ↦ harr_eq' ▸ hμ_ne u hu, harr_eq' ▸ hμ_root, hμ_out⟩

theorem exists_cutoff_arr_of_perm {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {S : ℤ × ZMod c → List SEDir}
    (hperm : ∀ u, (S u).Perm (mrscArrivalWord r s c lam u))
    (hroot : (S ((k : ℤ), 0)).head? = some .south) :
    ∃ arr : CutoffVert r s c lam k → List (CutoffEdge r s c lam k),
      (cutoffGraph r s c lam k).toDirectedMultigraph.IsArrivalAssignment arr ∧
      (∀ v ≠ cutoffRoot hr hs hk hc_dvd hle, arr v ≠ []) ∧
      (∀ u : CutoffVert r s c lam k, u ≠ cutoffRoot hr hs hk hc_dvd hle →
        (arr u).map (fun e ↦ e.1.dir) = S u.1) ∧
      .south :: ((arr (cutoffRoot hr hs hk hc_dvd hle)).map fun e ↦ e.1.dir) =
        S ((k : ℤ), 0) := by
  classical
  let rt := cutoffRoot hr hs hk hc_dvd hle
  let arr₀ := (cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList
    (cutoffTour hr hs hk hle)
  have harr₀ := (isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).isArrivalAssignment
  have hS_root : S ((k : ℤ), 0) = mrscArrivalWord r s c lam ((k : ℤ), 0) := by
    cases hS : S ((k : ℤ), 0) with
    | nil => simp [hS] at hroot
    | cons a rest =>
      rw [hS, List.head?_cons, Option.some.injEq] at hroot; subst hroot
      have hpm := hperm ((k : ℤ), 0)
      rw [hS, mrscArrivalWord_cutoffRoot_eq hr hs hk hc_dvd hle] at hpm
      rw [mrscArrivalWord_cutoffRoot_eq hr hs hk hc_dvd hle, perm_replicate_eq hpm.cons_inv]
  have h_ex : ∀ u : CutoffVert r s c lam k, ∃ l : List (CutoffEdge r s c lam k),
      l.Perm (arr₀ u) ∧ (u ≠ rt → l.map (fun e ↦ e.1.dir) = S u.1) := fun u ↦ by
    by_cases hu : u = rt
    · exact ⟨arr₀ u, List.Perm.refl _, fun h ↦ absurd hu h⟩
    · have hpu : (S u.1).Perm ((arr₀ u).map (fun e ↦ e.1.dir)) := by
        rw [tourArrivalList_cutoffTour_map_dir hr hs hk hc_dvd hle hu]; exact hperm u.1
      obtain ⟨l, hl_perm, hl_map⟩ := exists_perm_map_eq (S u.1) (arr₀ u) (fun e ↦ e.1.dir) hpu
      exact ⟨l, hl_perm, fun _ ↦ hl_map⟩
  let arr : CutoffVert r s c lam k → List (CutoffEdge r s c lam k) := fun u ↦
    if u = rt then arr₀ rt else (h_ex u).choose
  refine ⟨arr, fun u ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · dsimp only [arr]; split_ifs with hu
    · subst hu; exact harr₀ rt
    · have hp := (h_ex u).choose_spec.1
      exact ⟨hp.nodup_iff.mpr (harr₀ u).1, fun e ↦ hp.mem_iff.trans ((harr₀ u).2 e)⟩
  · dsimp only [arr]; rw [ite_eq_right hu]; intro hnil
    exact (mrscArrivalWord_ne_nil_iff hr hs).mpr u.2.1 <| List.eq_nil_of_length_eq_zero
      ((hperm u.1).length_eq.symm.trans (by rw [← (h_ex u).choose_spec.2 hu, hnil]; rfl))
  · dsimp only [arr]; rw [ite_eq_right hu]; exact (h_ex u).choose_spec.2 hu
  · dsimp only [arr]; rw [ite_eq_left rfl, hS_root,
      mrscArrivalWord_cutoffRoot_eq hr hs hk hc_dvd hle,
      map_dir_cutoffRoot_arr_eq hr hs hk hc_dvd hle harr₀]

/-- Injectivity of `mrscArrivalWord r s c` on `YoungDiagram` for `0 < r` and `0 < s`. -/
theorem mrscArrivalWord_injective {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) :
    Function.Injective (mrscArrivalWord r s c) := by
  classical
  intro lam₁ lam₂ hwords; by_contra hne
  obtain ⟨j_wit, hj_wit⟩ := Function.ne_iff.mp fun hs_eq ↦ hne (boundarySeq_injective hs_eq)
  let M := max (lam₁.rowLen 0) (lam₂.rowLen 0) + 1
  have hE_of : ∀ (ν : YoungDiagram) (j : ℤ), (ν.rowLen 0 : ℤ) < j → boundarySeq ν j = .east :=
    fun ν j hj ↦ by
      rw [boundarySeq_eq_east_iff]; rintro ⟨y, rfl⟩
      rw [intBetaNumber_apply] at hj; have := ν.rowLen_anti 0 y (Nat.zero_le y); omega
  have htgt_gtM : ∀ (ν : YoungDiagram) (j : ℤ), ν.rowLen 0 < M → (M : ℤ) ≤ j →
      (boundaryTour ν j).tgtPt = (j.toNat, 0) := fun ν j hM hj ↦ by
    have hcol : ν.colLen (j.toNat - 1) = 0 := Nat.eq_zero_of_not_pos fun hc ↦ by
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hc); omega
    have hE : IsBoundaryEastStep ν (j.toNat - 1) 0 := isBoundaryEastStep_iff.mpr hcol.symm
    have hid : boundaryEdgeIndex (BoundaryEdge.east (j.toNat - 1) 0 hE) = j := by
      rw [boundaryEdgeIndex_east]; omega
    rw [← hid, boundaryTour_boundaryEdgeIndex, BoundaryEdge.tgtPt_east]
    exact Prod.ext (by omega) rfl
  have hE_gt : ∀ j : ℤ, (M : ℤ) ≤ j → boundarySeq lam₁ j = boundarySeq lam₂ j := fun j hj ↦ by
    rw [hE_of lam₁ j (by omega), hE_of lam₂ j (by omega)]
  have hj_wit_le : j_wit ≤ (M : ℤ) := not_lt.mp fun hgt ↦ hj_wit (hE_gt j_wit hgt.le)
  have hex : ∃ n : ℕ, boundarySeq lam₁ ((M : ℤ) - n) ≠ boundarySeq lam₂ ((M : ℤ) - n) :=
    ⟨((M : ℤ) - j_wit).toNat, by rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel]⟩
  let n₀ := Nat.find hex; let j₀ : ℤ := (M : ℤ) - n₀
  have heq_gt : ∀ j : ℤ, j₀ < j → boundarySeq lam₁ j = boundarySeq lam₂ j := fun j hj ↦ by
    rcases le_or_gt j (M : ℤ) with hjM | hjM
    · have hm := not_not.mp (Nat.find_min hex (show ((M : ℤ) - j).toNat < n₀ by omega))
      rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at hm
    · exact hE_gt j hjM.le
  have htgt_leM : ∀ n : ℕ, j₀ ≤ (M : ℤ) - n →
      (boundaryTour lam₁ ((M : ℤ) - n)).tgtPt = (boundaryTour lam₂ ((M : ℤ) - n)).tgtPt := by
    intro n; induction n with
    | zero => intro _; simp only [Nat.cast_zero, sub_zero]
              rw [htgt_gtM lam₁ M (by omega) le_rfl, htgt_gtM lam₂ M (by omega) le_rfl]
    | succ n ih =>
      intro hge; set j := (M : ℤ) - n
      have hsrc : (boundaryTour lam₁ j).srcPt = (boundaryTour lam₂ j).srcPt := by
        have hd := heq_gt j (by omega); have ht := ih (by omega)
        rw [boundarySeq_apply lam₁ j, boundarySeq_apply lam₂ j] at hd
        cases e₁ : boundaryTour lam₁ j <;> cases e₂ : boundaryTour lam₂ j <;>
          simp only [e₁, e₂, BoundaryEdge.dir_south, BoundaryEdge.dir_east,
            BoundaryEdge.srcPt_south, BoundaryEdge.srcPt_east, BoundaryEdge.tgtPt_south,
            BoundaryEdge.tgtPt_east, Prod.mk.injEq] at hd ht ⊢
        all_goals first | (cases hd; done) |
          (obtain ⟨ht1, ht2⟩ := ht; exact ⟨by omega, by omega⟩)
      have hc₁ := congrArg Subtype.val ((isCompleteCircuit_boundaryTour lam₁).2 (j - 1))
      have hc₂ := congrArg Subtype.val ((isCompleteCircuit_boundaryTour lam₂).2 (j - 1))
      simp only [boundaryGraph_tgt_coe, boundaryGraph_src_coe, sub_add_cancel] at hc₁ hc₂
      rw [show (M : ℤ) - ((n + 1 : ℕ) : ℤ) = j - 1 by push_cast; ring, hc₁, hc₂, hsrc]
  have htgt_ge : ∀ j : ℤ, j₀ ≤ j → (boundaryTour lam₁ j).tgtPt = (boundaryTour lam₂ j).tgtPt :=
    fun j hj ↦ by
      rcases le_or_gt j (M : ℤ) with hjM | hjM
      · have h := htgt_leM ((M : ℤ) - j).toNat (by omega)
        rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at h
      · rw [htgt_gtM lam₁ j (by omega) hjM.le, htgt_gtM lam₂ j (by omega) hjM.le]
  let u := (mrscAmbientGraph r s c lam₁).tgt (mrscTour r s c lam₁ j₀)
  have hu₁ : (mrscAmbientGraph r s c lam₁).tgt (mrscTour r s c lam₁ j₀) = u := rfl
  have hu₂ : (mrscAmbientGraph r s c lam₂).tgt (mrscTour r s c lam₂ j₀) = u := by
    rw [mrscTour_apply, mrscAmbientGraph_tgt, ← htgt_ge j₀ le_rfl]; exact hu₁
  obtain ⟨pref₁, hsp₁⟩ := list_split_pairwise_lt (pairwise_lt_mrscArrivalIndices r s c lam₁ u)
    ((mem_mrscArrivalIndices_iff (lam := lam₁) hr hs).mpr hu₁)
  obtain ⟨pref₂, hsp₂⟩ := list_split_pairwise_lt (pairwise_lt_mrscArrivalIndices r s c lam₂ u)
    ((mem_mrscArrivalIndices_iff (lam := lam₂) hr hs).mpr hu₂)
  set suf₁ := (mrscArrivalIndices r s c lam₁ u).filter (fun j ↦ decide (j₀ < j))
  set suf₂ := (mrscArrivalIndices r s c lam₂ u).filter (fun j ↦ decide (j₀ < j))
  have hsuf_eq : suf₁ = suf₂ := eq_of_perm_of_pairwise_lt
    ((List.perm_ext_iff_of_nodup ((nodup_mrscArrivalIndices r s c lam₁ u).filter _)
      ((nodup_mrscArrivalIndices r s c lam₂ u).filter _)).mpr fun j ↦ by
      simp only [List.mem_filter, mem_mrscArrivalIndices_iff hr hs, decide_eq_true_eq]
      exact and_congr_left fun hgt ↦
        by simp only [mrscTour_apply, mrscAmbientGraph_tgt, htgt_ge j hgt.le])
    ((pairwise_lt_mrscArrivalIndices r s c lam₁ u).filter _)
    ((pairwise_lt_mrscArrivalIndices r s c lam₂ u).filter _)
  have hw := congrArg List.reverse (congrFun hwords u)
  rw [mrscArrivalWord_def, mrscArrivalWord_def, hsp₁, hsp₂, hsuf_eq] at hw
  simp only [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons,
    List.append_assoc, List.cons_append] at hw
  have hsuf_map : (suf₂.map fun j ↦ (mrscAmbientGraph r s c lam₁).dir (mrscTour r s c lam₁ j)) =
      (suf₂.map fun j ↦ (mrscAmbientGraph r s c lam₂).dir (mrscTour r s c lam₂ j)) :=
    List.map_congr_left fun j hj ↦ heq_gt j (of_decide_eq_true (List.mem_filter.mp hj).2)
  rw [hsuf_map] at hw
  have hhd := congrArg List.head? (List.append_cancel_left hw)
  simp only [List.head?_cons, Option.some.injEq] at hhd; exact Nat.find_spec hex hhd

end Papers.arxiv_2208_09310
end
