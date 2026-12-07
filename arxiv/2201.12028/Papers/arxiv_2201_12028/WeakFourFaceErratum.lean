module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028v1, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12028.ReducibleConfigs
public import Papers.arxiv_2201_12028.Fig9Gadgets

/-!
# Witness for Allowed Chords in Lemma 4.8

Constructs an explicit `50`-vertex connected planar graph `erratumGraph` with `δ ≥ 3`,
`CliqueFree 3`, `HasNoNormAdjFourCycle`, and a `(4, 4, 4, 4)`-face `(2, 4, 7, 3)` containing
three weak `4`-vertices (`2, 4, 7`, with `7` on the `(4, 3, 5, 3)`-face `(7, 8, 12, 9)`), whose
`10`-vertex induced subgraph on `{0..9}` is isomorphic to `fig9dChordGraph` (with chord `3–6` /
`v₄–v₇`), witnessing that the unqualified induced-subgraph statement on line 808 of
`2021-10-16.tex` admits extra chords.

## Main declarations

* `Papers.arxiv_2201_12028.erratumNbrs`, `Papers.arxiv_2201_12028.erratumGraph`:
  the `50`-vertex planar counterexample graph.
* `Papers.arxiv_2201_12028.erratumGraph_connected`,
  `Papers.arxiv_2201_12028.erratumGraph_min_degree`,
  `Papers.arxiv_2201_12028.erratumGraph_cliqueFree`,
  `Papers.arxiv_2201_12028.erratumGraph_hasNoNormAdjFourCycle`: structural hypotheses.
* `Papers.arxiv_2201_12028.erratumPlanarRotation`,
  `Papers.arxiv_2201_12028.erratumGraph_isWagnerPlanar`,
  `Papers.arxiv_2201_12028.erratumGraph_isGraphRotation`,
  `Papers.arxiv_2201_12028.erratumGraph_rotationGenus_zero`: genus-`0` planar rotation system.
* `Papers.arxiv_2201_12028.erratumGraphInduceFig9dChord`,
  `Papers.arxiv_2201_12028.erratumGraph_induce_not_iso_cor4p3p3pLeft`,
  `Papers.arxiv_2201_12028.erratumGraph_has_4444_with_three_weak_4353`: explicit witness for the
  allowed chord `v₄–v₇`.

## Source correspondence

Counterexample to the unqualified induced-subgraph step at line 808 (`G'` in Figure 9 `(d)`,
`3.png`) in `2021-10-16.tex`, while confirming Lemma 4.8 holds unconditionally via
`isMultiDpColorable_fig9d_chord`.

## Formalization notes

This module provides the executable counterexample documented under `## Formalization Notes` in
`README.md`.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph Equiv

section ErratumGraph

/-- Cyclic neighbor list defining both adjacency and the planar rotation at each vertex of
`erratumGraph` (`0..9 ↔ v₁..v₁₀`, `10=y_p`, `11=y_q`, `12=c_r`, `13..49` gadget vertices). -/
def erratumNbrs (u : Fin 50) : List (Fin 50) :=
  match u.1 with
  | 0 => [1, 24, 10]
  | 1 => [2, 13, 0]
  | 2 => [4, 3, 1, 10]
  | 3 => [14, 2, 7, 6]
  | 4 => [7, 2, 11, 5]
  | 5 => [6, 43, 4]
  | 6 => [3, 5, 11]
  | 7 => [3, 4, 8, 9]
  | 8 => [7, 42, 12]
  | 9 => [12, 32, 7]
  | 10 => [22, 19, 2, 0]
  | 11 => [4, 18, 15, 6]
  | 12 => [40, 37, 34, 9, 8]
  | 13 => [25, 1, 14]
  | 14 => [13, 3, 15]
  | 15 => [14, 11, 16]
  | 16 => [15, 17, 26]
  | 17 => [16, 18, 27]
  | 18 => [17, 11, 19]
  | 19 => [18, 10, 20]
  | 20 => [19, 21, 28]
  | 21 => [20, 22, 29]
  | 22 => [21, 10, 23]
  | 23 => [22, 24, 30]
  | 24 => [23, 0, 25]
  | 25 => [24, 13, 31]
  | 26 => [31, 16, 27]
  | 27 => [26, 17, 28]
  | 28 => [27, 20, 29]
  | 29 => [28, 21, 30]
  | 30 => [29, 23, 31]
  | 31 => [30, 25, 26]
  | 32 => [43, 9, 33]
  | 33 => [32, 34, 44]
  | 34 => [33, 12, 35]
  | 35 => [34, 36, 45]
  | 36 => [35, 37, 46]
  | 37 => [36, 12, 38]
  | 38 => [37, 39, 47]
  | 39 => [38, 40, 48]
  | 40 => [39, 12, 41]
  | 41 => [40, 42, 49]
  | 42 => [41, 8, 43]
  | 43 => [42, 5, 32]
  | 44 => [49, 33, 45]
  | 45 => [44, 35, 46]
  | 46 => [45, 36, 47]
  | 47 => [46, 38, 48]
  | 48 => [47, 39, 49]
  | 49 => [48, 41, 44]
  | _ => []

@[simp] theorem erratumNbrs_nodup (u : Fin 50) : (erratumNbrs u).Nodup := by
  fin_cases u <;> decide

private lemma erratumNbrs_all_true {p : Fin 50 → Fin 50 → Bool}
    (h : (List.finRange 50).all (fun u ↦ (erratumNbrs u).all (fun v ↦ p u v)) = true)
    (u v : Fin 50) (hv : v ∈ erratumNbrs u) : p u v = true := by
  rw [List.all_eq_true] at h
  have hu := h u (List.mem_finRange u)
  rw [List.all_eq_true] at hu
  exact hu v hv

private lemma erratumNbrs_symm (u v : Fin 50) (h : v ∈ erratumNbrs u) : u ∈ erratumNbrs v := by
  have h1 := erratumNbrs_all_true
    (p := fun a b ↦ decide (a ∈ erratumNbrs b)) (by decide) u v h
  exact of_decide_eq_true h1

private lemma erratumNbrs_loopless (u : Fin 50) : u ∉ erratumNbrs u := by
  fin_cases u <;> decide

/-- Explicit `50`-vertex connected planar graph with `δ ≥ 3`, `CliqueFree 3`,
`HasNoNormAdjFourCycle`, and a `(4, 4, 4, 4)`-face realization of `fig9dChordGraph`. -/
def erratumGraph : SimpleGraph (Fin 50) where
  Adj u v := v ∈ erratumNbrs u
  symm := ⟨fun u v h ↦ erratumNbrs_symm u v h⟩
  loopless := ⟨fun u h ↦ erratumNbrs_loopless u h⟩

@[simp] theorem erratumGraph_adj (u v : Fin 50) :
    erratumGraph.Adj u v ↔ v ∈ erratumNbrs u := Iff.rfl

instance instDecidableRelErratumGraphAdj : DecidableRel erratumGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v ∈ erratumNbrs u))

theorem erratumGraph_degree (u : Fin 50) : erratumGraph.degree u = (erratumNbrs u).length := by
  rw [← erratumGraph.card_neighborFinset_eq_degree]
  have h : erratumGraph.neighborFinset u = (erratumNbrs u).toFinset := by
    ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [h, List.toFinset_card_of_nodup (erratumNbrs_nodup u)]

theorem erratumGraph_min_degree (u : Fin 50) : 3 ≤ erratumGraph.degree u := by
  rw [erratumGraph_degree]
  revert u; decide

private def erratumDist0 (u : Fin 50) : ℕ :=
  match u.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 3
  | 5 => 4 | 6 => 4 | 7 => 4 | 8 => 5 | 9 => 5
  | 10 => 1 | 11 => 4 | 12 => 6 | 13 => 2 | 14 => 3
  | 15 => 4 | 16 => 5 | 17 => 4 | 18 => 3 | 19 => 2
  | 20 => 3 | 21 => 3 | 22 => 2 | 23 => 2 | 24 => 1
  | 25 => 2 | 26 => 4 | 27 => 5 | 28 => 4 | 29 => 4
  | 30 => 3 | 31 => 3 | 32 => 6 | 33 => 7 | 34 => 7
  | 35 => 8 | 36 => 8 | 37 => 7 | 38 => 8 | 39 => 8
  | 40 => 7 | 41 => 7 | 42 => 6 | 43 => 5 | 44 => 8
  | 45 => 9 | 46 => 9 | 47 => 9 | 48 => 9 | 49 => 8
  | _ => 0

private lemma erratumDist0_zero (u : Fin 50) (h : erratumDist0 u = 0) : u = 0 := by
  revert u h; decide

private lemma erratumDist0_pred (u : Fin 50) {k : ℕ} (h : erratumDist0 u = k + 1) :
    ∃ w ∈ erratumNbrs u, erratumDist0 w = k := by
  have h1 : ∀ u : Fin 50,
      if erratumDist0 u = 0 then True
      else (erratumNbrs u).any (fun w ↦ decide (erratumDist0 w + 1 = erratumDist0 u)) = true := by
    decide
  have h2 := h1 u
  rw [h] at h2
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.any_eq_true,
    decide_eq_true_eq] at h2
  obtain ⟨w, hw, hwk⟩ := h2
  exact ⟨w, hw, by omega⟩

/-- `erratumGraph` is connected. -/
theorem erratumGraph_connected : erratumGraph.Connected := by
  have hreach : ∀ k (u : Fin 50), erratumDist0 u = k → erratumGraph.Reachable 0 u := by
    intro k
    induction k with
    | zero => intro u hu; rw [erratumDist0_zero u hu]
    | succ k ih =>
      intro u hu
      obtain ⟨w, hw, hk⟩ := erratumDist0_pred u hu
      exact (ih w hk).trans (Adj.reachable ((erratumGraph_adj w u).mpr (erratumNbrs_symm u w hw)))
  exact ⟨fun u v ↦ (hreach _ u rfl).symm.trans (hreach _ v rfl)⟩

/-- `erratumGraph` is triangle-free (`CliqueFree 3`). -/
theorem erratumGraph_cliqueFree : erratumGraph.CliqueFree 3 := by
  have hno : ∀ u : Fin 50, ∀ v ∈ erratumNbrs u, ∀ w ∈ erratumNbrs u, v ∉ erratumNbrs w := by
    intro u v hv w hw hvw
    have h1 := erratumNbrs_all_true
      (p := fun a b ↦ (erratumNbrs a).all (fun c ↦ decide (b ∉ erratumNbrs c)))
      (by decide) u v hv
    rw [List.all_eq_true] at h1
    exact (of_decide_eq_true (h1 w hw)) hvw
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hs.2
  have euv : v ∈ erratumNbrs u := hs.1 (by simp) (by simp) huv
  have euw : w ∈ erratumNbrs u := hs.1 (by simp) (by simp) huw
  have evw : v ∈ erratumNbrs w := hs.1 (by simp) (by simp) hvw.symm
  exact hno u v euv w euw evw

private def erratumCommon4Pairs (u v : Fin 50) : List (Fin 50 × Fin 50) :=
  (erratumNbrs u).flatMap fun d ↦
    (erratumNbrs v).filterMap fun c ↦
      if d ≠ v ∧ c ≠ u ∧ c ≠ d ∧ c ∈ erratumNbrs d then some (d, c) else none

private lemma erratumCommon4Pairs_len_le_one (u v : Fin 50) (hv : v ∈ erratumNbrs u) :
    (erratumCommon4Pairs u v).length ≤ 1 := by
  have h1 := erratumNbrs_all_true
    (p := fun a b ↦ decide ((erratumCommon4Pairs a b).length ≤ 1)) (by decide) u v hv
  exact of_decide_eq_true h1

private lemma mem_erratumCommon4Pairs {u v c d : Fin 50} (hdv : d ≠ v) (hcu : c ≠ u)
    (hcd : c ≠ d) (hvc : erratumGraph.Adj v c)
    (hcd_adj : erratumGraph.Adj c d) (hdu : erratumGraph.Adj d u) :
    (d, c) ∈ erratumCommon4Pairs u v := by
  refine List.mem_flatMap.mpr ⟨d, hdu.symm, List.mem_filterMap.mpr ⟨c, hvc, ?_⟩⟩
  have hcd_mem : c ∈ erratumNbrs d := (erratumGraph_adj d c).mp hcd_adj.symm
  simp [hdv, hcu, hcd, hcd_mem]

private lemma list_len_le_one_eq {α : Type*} {l : List α} (hl : l.length ≤ 1) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at ha
  · simp only [List.mem_singleton] at ha hb; exact ha.trans hb.symm
  · simp at hl

private lemma orient4_from_edge {V : Type*} {G : SimpleGraph V}
    {a b c d u v : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (e_ab : G.Adj a b) (e_bc : G.Adj b c) (e_cd : G.Adj c d) (e_da : G.Adj d a)
    (he : s(u, v) ∈ ({s(a, b), s(b, c), s(c, d), s(d, a)} : Set (Sym2 V))) :
    ∃ x y : V, y ≠ v ∧ x ≠ u ∧ x ≠ y ∧ G.Adj u v ∧ G.Adj v x ∧ G.Adj x y ∧ G.Adj y u ∧
      ({s(a, b), s(b, c), s(c, d), s(d, a)} : Set (Sym2 V)) =
        {s(u, v), s(v, x), s(x, y), s(y, u)} := by
  rcases he with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨c, d, hbd.symm, hac.symm, hcd, e_ab, e_bc, e_cd, e_da, rfl⟩
  · refine ⟨d, c, hac.symm, hbd.symm, hcd.symm, e_ab.symm, e_da.symm, e_cd.symm, e_bc.symm, ?_⟩
    ext e; simp [Sym2.eq_swap]; tauto
  · refine ⟨d, a, hac, hbd.symm, had.symm, e_bc, e_cd, e_da, e_ab, ?_⟩
    ext e; simp [Sym2.eq_swap]; tauto
  · refine ⟨a, d, hbd.symm, hac, had, e_bc.symm, e_ab.symm, e_da.symm, e_cd.symm, ?_⟩
    ext e; simp [Sym2.eq_swap]; tauto
  · refine ⟨a, b, hbd, hac, hab, e_cd, e_da, e_ab, e_bc, ?_⟩
    ext e; simp [Sym2.eq_swap]; tauto
  · refine ⟨b, a, hac, hbd, hab.symm, e_cd.symm, e_bc.symm, e_ab.symm, e_da.symm, ?_⟩
    ext e; simp [Sym2.eq_swap]; tauto
  · refine ⟨b, c, hac.symm, hbd, hbc, e_da, e_ab, e_bc, e_cd, ?_⟩
    ext e; simp [Sym2.eq_swap]; tauto
  · refine ⟨c, b, hbd, hac.symm, hbc.symm, e_da.symm, e_cd.symm, e_bc.symm, e_ab.symm, ?_⟩
    ext e; simp [Sym2.eq_swap]; tauto

/-- `erratumGraph` has no normally adjacent `4`-cycles (`HasNoNormAdjFourCycle`). -/
theorem erratumGraph_hasNoNormAdjFourCycle : erratumGraph.HasNoNormAdjFourCycle := by
  classical
  intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ hab₁ hac₁ had₁ hbc₁ hbd₁ hcd₁ e_ab₁ e_bc₁ e_cd₁ e_da₁
    hab₂ hac₂ had₂ hbc₂ hbd₂ hcd₂ e_ab₂ e_bc₂ e_cd₂ e_da₂ hcard
  have hne : (({s(a₁, b₁), s(b₁, c₁), s(c₁, d₁), s(d₁, a₁)} : Set (Sym2 (Fin 50))) ∩
      {s(a₂, b₂), s(b₂, c₂), s(c₂, d₂), s(d₂, a₂)}).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e, he1, he2⟩ := hne
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨x₁, y₁, hy1, hx1, hxy1, huv, hvx1, hxy1_adj, hy1u, hE1⟩ :=
    orient4_from_edge hab₁ hac₁ had₁ hbc₁ hbd₁ hcd₁ e_ab₁ e_bc₁ e_cd₁ e_da₁ he1
  obtain ⟨x₂, y₂, hy2, hx2, hxy2, _, hvx2, hxy2_adj, hy2u, hE2⟩ :=
    orient4_from_edge hab₂ hac₂ had₂ hbc₂ hbd₂ hcd₂ e_ab₂ e_bc₂ e_cd₂ e_da₂ he2
  have hm1 := mem_erratumCommon4Pairs hy1 hx1 hxy1 hvx1 hxy1_adj hy1u
  have hm2 := mem_erratumCommon4Pairs hy2 hx2 hxy2 hvx2 hxy2_adj hy2u
  have heq_pair := list_len_le_one_eq (erratumCommon4Pairs_len_le_one u v huv) hm1 hm2
  have hyeq : y₁ = y₂ := congrArg Prod.fst heq_pair
  have hxeq : x₁ = x₂ := congrArg Prod.snd heq_pair
  rw [hE1, hE2, hxeq, hyeq, Set.inter_self] at hcard
  have hpair : s(u, v) ≠ s(v, x₂) ∧ s(u, v) ≠ s(x₂, y₂) ∧ s(u, v) ≠ s(y₂, u) ∧
      s(v, x₂) ≠ s(x₂, y₂) ∧ s(v, x₂) ≠ s(y₂, u) ∧ s(x₂, y₂) ≠ s(y₂, u) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact huv.ne h1
    · exact hx2 h1.symm
    · exact hx2 h1.symm
    · exact hvx2.ne h2
    · exact hy2u.ne h1.symm
    · exact hy2 h2.symm
    · exact hvx2.ne h1
    · exact hy2 h1.symm
    · exact hy2 h1.symm
    · exact hxy2 h2
    · exact hxy2_adj.ne h1
    · exact hx2 h1
  rw [Set.ncard_insert_of_notMem (by simp [hpair.1, hpair.2.1, hpair.2.2.1]),
    Set.ncard_insert_of_notMem (by simp [hpair.2.2.2.1, hpair.2.2.2.2.1]),
    Set.ncard_pair hpair.2.2.2.2.2] at hcard
  omega

private def nextInCycleGoVal {α : Type*} [DecidableEq α] (h x : α) : List α → α
  | [] => h
  | [a] => if a = x then h else h
  | a :: b :: rest => if a = x then b else nextInCycleGoVal h x (b :: rest)

private def nextInCycle {α : Type*} [DecidableEq α] (l : List α) (x : α) : α :=
  match l with
  | [] => x
  | h :: t => nextInCycleGoVal h x (h :: t)

private def prevInCycle {α : Type*} [DecidableEq α] (l : List α) (x : α) : α :=
  nextInCycle l.reverse x

private lemma nextInCycleGoVal_mem {α : Type*} [DecidableEq α] (h x : α) (t : List α) :
    ∀ m : List α, (∀ z ∈ m, z ∈ h :: t) → nextInCycleGoVal h x m ∈ h :: t
  | [], _ => List.mem_cons_self
  | [a], _ => by dsimp only [nextInCycleGoVal]; split_ifs <;> exact List.mem_cons_self
  | a :: b :: rest, hm => by
    dsimp only [nextInCycleGoVal]
    split_ifs
    · exact hm b (by simp)
    · exact nextInCycleGoVal_mem h x t (b :: rest) fun z hz ↦ hm z (by simp [hz])

private lemma nextInCycle_mem {α : Type*} [DecidableEq α] (l : List α) (x : α)
    (hx : x ∈ l) : nextInCycle l x ∈ l := by
  cases l with
  | nil => simp at hx
  | cons h t => exact nextInCycleGoVal_mem h x t (h :: t) fun _ hz ↦ hz

private lemma nextInCycle_prevInCycle_step (u v : Fin 50) (hv : v ∈ erratumNbrs u) :
    prevInCycle (erratumNbrs u) (nextInCycle (erratumNbrs u) v) = v ∧
    nextInCycle (erratumNbrs u) (prevInCycle (erratumNbrs u) v) = v ∧
    prevInCycle (erratumNbrs u) v ∈ erratumNbrs u := by
  have h1 := erratumNbrs_all_true
    (p := fun a b ↦ decide (
      prevInCycle (erratumNbrs a) (nextInCycle (erratumNbrs a) b) = b ∧
      nextInCycle (erratumNbrs a) (prevInCycle (erratumNbrs a) b) = b ∧
      prevInCycle (erratumNbrs a) b ∈ erratumNbrs a))
    (by decide) u v hv
  exact of_decide_eq_true h1

private lemma nextInCycle_sameCycle (u v : Fin 50) (hv : v ∈ erratumNbrs u)
    (w : Fin 50) (hw : w ∈ erratumNbrs u) :
    ∃ k : Fin 5, ((nextInCycle (erratumNbrs u))^[k.1]) v = w := by
  have h1 := erratumNbrs_all_true
    (p := fun a b ↦ (erratumNbrs a).all fun c ↦
      (List.finRange 5).any fun k ↦ decide (((nextInCycle (erratumNbrs a))^[k.1]) b = c))
    (by decide) u v hv
  rw [List.all_eq_true] at h1
  have h2 := h1 w hw
  rw [List.any_eq_true] at h2
  obtain ⟨k, _, hk⟩ := h2
  exact ⟨k, of_decide_eq_true hk⟩
private def erratumFaceRep (i : Fin 31) : Fin 50 × Fin 50 :=
  match i.1 with
  | 0 => (0, 1)
  | 1 => (0, 24)
  | 2 => (0, 10)
  | 3 => (1, 2)
  | 4 => (2, 4)
  | 5 => (2, 10)
  | 6 => (3, 7)
  | 7 => (3, 6)
  | 8 => (4, 11)
  | 9 => (4, 5)
  | 10 => (7, 8)
  | 11 => (8, 42)
  | 12 => (9, 12)
  | 13 => (10, 22)
  | 14 => (11, 18)
  | 15 => (12, 40)
  | 16 => (12, 37)
  | 17 => (13, 14)
  | 18 => (16, 17)
  | 19 => (17, 18)
  | 20 => (20, 21)
  | 21 => (21, 22)
  | 22 => (23, 24)
  | 23 => (26, 27)
  | 24 => (32, 33)
  | 25 => (33, 34)
  | 26 => (35, 36)
  | 27 => (36, 37)
  | 28 => (38, 39)
  | 29 => (39, 40)
  | 30 => (44, 45)
  | _ => (0, 1)

private def erratumFaceId (p : Fin 50 × Fin 50) : Fin 31 :=
  match p.1.1 with
  | 0 => match p.2.1 with | 1 => 0 | 24 => 1 | 10 => 2 | _ => 0
  | 1 => match p.2.1 with | 2 => 3 | 13 => 0 | 0 => 2 | _ => 0
  | 2 => match p.2.1 with | 4 => 4 | 3 => 3 | 1 => 2 | 10 => 5 | _ => 0
  | 3 => match p.2.1 with | 14 => 3 | 2 => 4 | 7 => 6 | 6 => 7 | _ => 0
  | 4 => match p.2.1 with | 7 => 4 | 2 => 5 | 11 => 8 | 5 => 9 | _ => 0
  | 5 => match p.2.1 with | 6 => 6 | 43 => 9 | 4 => 8 | _ => 0
  | 6 => match p.2.1 with | 3 => 6 | 5 => 8 | 11 => 7 | _ => 0
  | 7 => match p.2.1 with | 3 => 4 | 4 => 9 | 8 => 10 | 9 => 6 | _ => 0
  | 8 => match p.2.1 with | 7 => 9 | 42 => 11 | 12 => 10 | _ => 0
  | 9 => match p.2.1 with | 12 => 12 | 32 => 6 | 7 => 10 | _ => 0
  | 10 => match p.2.1 with | 22 => 13 | 19 => 5 | 2 => 2 | 0 => 1 | _ => 0
  | 11 => match p.2.1 with | 4 => 5 | 18 => 14 | 15 => 7 | 6 => 8 | _ => 0
  | 12 => match p.2.1 with | 40 => 15 | 37 => 16 | 34 => 12 | 9 => 10 | 8 => 11 | _ => 0
  | 13 => match p.2.1 with | 25 => 0 | 1 => 3 | 14 => 17 | _ => 0
  | 14 => match p.2.1 with | 13 => 3 | 3 => 7 | 15 => 17 | _ => 0
  | 15 => match p.2.1 with | 14 => 7 | 11 => 14 | 16 => 17 | _ => 0
  | 16 => match p.2.1 with | 15 => 14 | 17 => 18 | 26 => 17 | _ => 0
  | 17 => match p.2.1 with | 16 => 14 | 18 => 19 | 27 => 18 | _ => 0
  | 18 => match p.2.1 with | 17 => 14 | 11 => 5 | 19 => 19 | _ => 0
  | 19 => match p.2.1 with | 18 => 5 | 10 => 13 | 20 => 19 | _ => 0
  | 20 => match p.2.1 with | 19 => 13 | 21 => 20 | 28 => 19 | _ => 0
  | 21 => match p.2.1 with | 20 => 13 | 22 => 21 | 29 => 20 | _ => 0
  | 22 => match p.2.1 with | 21 => 13 | 10 => 1 | 23 => 21 | _ => 0
  | 23 => match p.2.1 with | 22 => 1 | 24 => 22 | 30 => 21 | _ => 0
  | 24 => match p.2.1 with | 23 => 1 | 0 => 0 | 25 => 22 | _ => 0
  | 25 => match p.2.1 with | 24 => 0 | 13 => 17 | 31 => 22 | _ => 0
  | 26 => match p.2.1 with | 31 => 17 | 16 => 18 | 27 => 23 | _ => 0
  | 27 => match p.2.1 with | 26 => 18 | 17 => 19 | 28 => 23 | _ => 0
  | 28 => match p.2.1 with | 27 => 19 | 20 => 20 | 29 => 23 | _ => 0
  | 29 => match p.2.1 with | 28 => 20 | 21 => 21 | 30 => 23 | _ => 0
  | 30 => match p.2.1 with | 29 => 21 | 23 => 22 | 31 => 23 | _ => 0
  | 31 => match p.2.1 with | 30 => 22 | 25 => 17 | 26 => 23 | _ => 0
  | 32 => match p.2.1 with | 43 => 6 | 9 => 12 | 33 => 24 | _ => 0
  | 33 => match p.2.1 with | 32 => 12 | 34 => 25 | 44 => 24 | _ => 0
  | 34 => match p.2.1 with | 33 => 12 | 12 => 16 | 35 => 25 | _ => 0
  | 35 => match p.2.1 with | 34 => 16 | 36 => 26 | 45 => 25 | _ => 0
  | 36 => match p.2.1 with | 35 => 16 | 37 => 27 | 46 => 26 | _ => 0
  | 37 => match p.2.1 with | 36 => 16 | 12 => 15 | 38 => 27 | _ => 0
  | 38 => match p.2.1 with | 37 => 15 | 39 => 28 | 47 => 27 | _ => 0
  | 39 => match p.2.1 with | 38 => 15 | 40 => 29 | 48 => 28 | _ => 0
  | 40 => match p.2.1 with | 39 => 15 | 12 => 11 | 41 => 29 | _ => 0
  | 41 => match p.2.1 with | 40 => 11 | 42 => 24 | 49 => 29 | _ => 0
  | 42 => match p.2.1 with | 41 => 11 | 8 => 9 | 43 => 24 | _ => 0
  | 43 => match p.2.1 with | 42 => 9 | 5 => 6 | 32 => 24 | _ => 0
  | 44 => match p.2.1 with | 49 => 24 | 33 => 25 | 45 => 30 | _ => 0
  | 45 => match p.2.1 with | 44 => 25 | 35 => 26 | 46 => 30 | _ => 0
  | 46 => match p.2.1 with | 45 => 26 | 36 => 27 | 47 => 30 | _ => 0
  | 47 => match p.2.1 with | 46 => 27 | 38 => 28 | 48 => 30 | _ => 0
  | 48 => match p.2.1 with | 47 => 28 | 39 => 29 | 49 => 30 | _ => 0
  | 49 => match p.2.1 with | 48 => 29 | 41 => 24 | 44 => 30 | _ => 0
  | _ => 0

private def erratumHead (u : Fin 50) : Fin 50 := (erratumNbrs u).headD 0

private lemma erratumHead_mem (u : Fin 50) : erratumHead u ∈ erratumNbrs u := by
  fin_cases u <;> decide

private def erratumRotFun (d : erratumGraph.Dart) : erratumGraph.Dart :=
  ⟨(d.fst, nextInCycle (erratumNbrs d.fst) d.snd),
    nextInCycle_mem (erratumNbrs d.fst) d.snd d.adj⟩

private def erratumRotInv (d : erratumGraph.Dart) : erratumGraph.Dart :=
  ⟨(d.fst, prevInCycle (erratumNbrs d.fst) d.snd),
    (nextInCycle_prevInCycle_step d.fst d.snd d.adj).2.2⟩

private def erratumRotPerm : Perm erratumGraph.Dart where
  toFun := erratumRotFun
  invFun := erratumRotInv
  left_inv d := Dart.ext _ _ (Prod.ext rfl (nextInCycle_prevInCycle_step d.fst d.snd d.adj).1)
  right_inv d := Dart.ext _ _ (Prod.ext rfl (nextInCycle_prevInCycle_step d.fst d.snd d.adj).2.1)

private lemma erratumRotPerm_fst (d : erratumGraph.Dart) :
    (erratumRotPerm d).fst = d.fst := rfl

private lemma erratumRotPerm_inv_fst (d : erratumGraph.Dart) :
    (erratumRotPerm⁻¹ d).fst = d.fst := rfl

private lemma erratumRotPerm_pow_fst (k : ℕ) (d : erratumGraph.Dart) :
    ((erratumRotPerm ^ k) d).fst = d.fst := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, erratumRotPerm_fst, ih]

private lemma erratumRotPerm_pow_snd (k : ℕ) (d : erratumGraph.Dart) :
    ((erratumRotPerm ^ k) d).snd = ((nextInCycle (erratumNbrs d.fst))^[k]) d.snd := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ']
    dsimp [Function.comp]
    change nextInCycle (erratumNbrs ((erratumRotPerm ^ k) d).fst) ((erratumRotPerm ^ k) d).snd = _
    rw [erratumRotPerm_pow_fst, ih]

private lemma erratumRotPerm_zpow_fst (k : ℤ) (d : erratumGraph.Dart) :
    ((erratumRotPerm ^ k) d).fst = d.fst := by
  induction k using Int.induction_on generalizing d with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Perm.mul_apply, ih, erratumRotPerm_fst]
  | pred k ih => rw [zpow_sub_one, Perm.mul_apply, ih, erratumRotPerm_inv_fst]

private lemma erratumRotPerm_sameCycle_of_fst_eq (d₁ d₂ : erratumGraph.Dart)
    (hf : d₁.fst = d₂.fst) : erratumRotPerm.SameCycle d₁ d₂ := by
  obtain ⟨k, hk⟩ := nextInCycle_sameCycle d₁.fst d₁.snd d₁.adj d₂.snd (hf ▸ d₂.adj)
  refine ⟨(k.1 : ℤ), ?_⟩
  rw [zpow_natCast]
  exact Dart.ext _ _ (Prod.ext (by rw [erratumRotPerm_pow_fst, hf])
    (by rw [erratumRotPerm_pow_snd, hk]))

private def erratumFaceStep (p : Fin 50 × Fin 50) : Fin 50 × Fin 50 :=
  (nextInCycle (erratumNbrs p.1) p.2, p.1)

private lemma erratumFaceStep_id (u v : Fin 50) (hv : v ∈ erratumNbrs u) :
    erratumFaceId (erratumFaceStep (u, v)) = erratumFaceId (u, v) := by
  have h1 := erratumNbrs_all_true
    (p := fun a b ↦ decide (erratumFaceId (erratumFaceStep (a, b)) = erratumFaceId (a, b)))
    (by decide) u v hv
  exact of_decide_eq_true h1

private lemma erratumFaceRep_valid :
    ∀ i : Fin 31, (erratumFaceRep i).2 ∈ erratumNbrs (erratumFaceRep i).1 ∧
      erratumFaceId (erratumFaceRep i) = i := by
  decide

private lemma erratumFaceStep_reach (u v : Fin 50) (hv : v ∈ erratumNbrs u) :
    ∃ k : Fin 7, (erratumFaceStep^[k.1]) (erratumFaceRep (erratumFaceId (u, v))) = (u, v) := by
  have h1 := erratumNbrs_all_true
    (p := fun a b ↦ (List.finRange 7).any fun k ↦
      decide ((erratumFaceStep^[k.1]) (erratumFaceRep (erratumFaceId (a, b))) = (a, b)))
    (by decide) u v hv
  rw [List.any_eq_true] at h1
  obtain ⟨k, _, hk⟩ := h1
  exact ⟨k, of_decide_eq_true hk⟩

private lemma erratumFacePerm_toProd (d : erratumGraph.Dart) :
    ((dartRev erratumGraph * erratumRotPerm) d).toProd = erratumFaceStep d.toProd := rfl

private lemma erratumFacePerm_pow_toProd (k : ℕ) (d : erratumGraph.Dart) :
    (((dartRev erratumGraph * erratumRotPerm) ^ k) d).toProd =
      (erratumFaceStep^[k]) d.toProd := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ']
    dsimp [Function.comp]
    exact (erratumFacePerm_toProd _).trans (congrArg erratumFaceStep ih)

private lemma erratumFacePerm_id_step (d : erratumGraph.Dart) :
    erratumFaceId (((dartRev erratumGraph * erratumRotPerm) d).toProd) =
      erratumFaceId d.toProd := by
  rw [erratumFacePerm_toProd]
  exact erratumFaceStep_id d.fst d.snd d.adj

private lemma erratumFacePerm_id_zpow (k : ℤ) (d : erratumGraph.Dart) :
    erratumFaceId ((((dartRev erratumGraph * erratumRotPerm) ^ k) d).toProd) =
      erratumFaceId d.toProd := by
  let f := dartRev erratumGraph * erratumRotPerm
  have hinv : ∀ x : erratumGraph.Dart, erratumFaceId ((f⁻¹ x).toProd) = erratumFaceId x.toProd := by
    intro x
    have hs := erratumFacePerm_id_step (f⁻¹ x)
    have hfx : f (f⁻¹ x) = x := Equiv.apply_symm_apply f x
    rw [hfx] at hs
    exact hs.symm
  induction k using Int.induction_on generalizing d with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Perm.mul_apply, ih, erratumFacePerm_id_step]
  | pred k ih => rw [zpow_sub_one, Perm.mul_apply, ih, hinv]

private def erratumRotQuotEquiv :
    Quotient (Perm.SameCycle.setoid erratumRotPerm) ≃ Fin 50 where
  toFun := Quotient.lift (fun d : erratumGraph.Dart ↦ d.fst)
    fun _ _ ⟨k, hk⟩ ↦ by rw [← hk, erratumRotPerm_zpow_fst]
  invFun u := ⟦⟨(u, erratumHead u), erratumHead_mem u⟩⟧
  left_inv q := Quotient.inductionOn q fun d ↦
    Quotient.sound (erratumRotPerm_sameCycle_of_fst_eq _ _ rfl)
  right_inv _ := rfl

private def erratumFaceQuotEquiv :
    Quotient (Perm.SameCycle.setoid (dartRev erratumGraph * erratumRotPerm)) ≃ Fin 31 where
  toFun := Quotient.lift (fun d : erratumGraph.Dart ↦ erratumFaceId d.toProd)
    fun _ _ ⟨k, hk⟩ ↦ by rw [← hk, erratumFacePerm_id_zpow]
  invFun i := ⟦⟨erratumFaceRep i, (erratumFaceRep_valid i).1⟩⟧
  left_inv q := Quotient.inductionOn q fun d ↦ Quotient.sound <| by
    obtain ⟨k, hk⟩ := erratumFaceStep_reach d.fst d.snd d.adj
    refine ⟨(k.1 : ℤ), ?_⟩
    rw [zpow_natCast]
    exact Dart.ext _ _ (by exact (erratumFacePerm_pow_toProd k.1 _).trans hk)
  right_inv i := (erratumFaceRep_valid i).2

private lemma erratumDart_card : Nat.card erratumGraph.Dart = 158 := by
  have h1 : Fintype.card erratumGraph.Dart = ∑ u : Fin 50, erratumGraph.degree u := by
    rw [erratumGraph.dart_card_eq_twice_card_edges, ← erratumGraph.sum_degrees_eq_twice_card_edges]
  have h2 : ∑ u : Fin 50, erratumGraph.degree u = ∑ u : Fin 50, (erratumNbrs u).length :=
    Finset.sum_congr rfl fun u _ ↦ erratumGraph_degree u
  have h3 : (∑ u : Fin 50, (erratumNbrs u).length) = 158 := by decide
  rw [Nat.card_eq_fintype_card, h1, h2, h3]

/-- Genus-`0` planar rotation system on `erratumGraph`. -/
def erratumPlanarRotation : PlanarRotation erratumGraph where
  rot := erratumRotPerm
  fst_rot := erratumRotPerm_fst
  sameCycle_of_fst_eq := erratumRotPerm_sameCycle_of_fst_eq
  euler_eq_two := by
    have hV : TauCeti.orbitCount erratumRotPerm = 50 := by
      rw [TauCeti.orbitCount_def, Nat.card_congr erratumRotQuotEquiv,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hF : TauCeti.orbitCount (dartRev erratumGraph * erratumRotPerm) = 31 := by
      rw [TauCeti.orbitCount_def, Nat.card_congr erratumFaceQuotEquiv,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hpm := (dartRev_isPerfectMatching erratumGraph).two_mul_orbitCount
    have hD := erratumDart_card
    have hE : TauCeti.orbitCount (dartRev erratumGraph) = 79 := by omega
    rw [hV, hE, hF, hD]
    norm_num

private lemma erratumPlanarRotation_rot : erratumPlanarRotation.rot = erratumRotPerm := rfl

theorem erratumGraph_isWagnerPlanar : erratumGraph.IsWagnerPlanar :=
  erratumPlanarRotation.isWagnerPlanar erratumGraph_connected ⟨⟨(0, 1), by decide⟩⟩

theorem erratumGraph_isGraphRotation : IsGraphRotation erratumGraph erratumPlanarRotation.rot :=
  erratumPlanarRotation.isGraphRotation

theorem erratumGraph_rotationGenus_zero :
    rotationGenus erratumGraph erratumPlanarRotation.rot = 0 :=
  erratumPlanarRotation.rotationGenus_eq_zero erratumGraph_connected ⟨⟨(0, 1), by decide⟩⟩

end ErratumGraph

section ErratumWitness

private lemma erratumSameFace_iff (d₁ d₂ : erratumGraph.Dart) :
    rotationFaceOf erratumGraph erratumPlanarRotation.rot d₁ =
      rotationFaceOf erratumGraph erratumPlanarRotation.rot d₂ ↔
    erratumFaceId d₁.toProd = erratumFaceId d₂.toProd := by
  constructor
  · intro h
    rw [rotationFaceOf_eq_iff] at h
    have hsc : (dartRev erratumGraph * erratumRotPerm).SameCycle d₁ d₂ := by
      have hinv : (rotationFacePerm erratumGraph erratumPlanarRotation.rot)⁻¹ =
          dartRev erratumGraph * erratumRotPerm := by
        ext d <;> rfl
      have hs := h.symm
      rw [← Perm.sameCycle_inv, hinv] at hs
      exact hs.symm
    obtain ⟨k, hk⟩ := hsc
    rw [← hk, erratumFacePerm_id_zpow]
  · intro h
    have hq : (⟦d₁⟧ : Quotient (Perm.SameCycle.setoid (dartRev erratumGraph * erratumRotPerm))) =
        ⟦d₂⟧ :=
      erratumFaceQuotEquiv.injective h
    have hsc : (dartRev erratumGraph * erratumRotPerm).SameCycle d₁ d₂ := Quotient.exact hq
    have hinv : (dartRev erratumGraph * erratumRotPerm)⁻¹ =
        rotationFacePerm erratumGraph erratumPlanarRotation.rot := by
      ext d <;> rfl
    rw [rotationFaceOf_eq_iff]
    have hs := hsc.symm
    rw [← Perm.sameCycle_inv, hinv] at hs
    exact hs.symm

private lemma mem_erratumFaceDarts_iff (d₀ d : erratumGraph.Dart) :
    d ∈ rotationFaceDarts erratumGraph erratumPlanarRotation.rot
      (rotationFaceOf erratumGraph erratumPlanarRotation.rot d₀) ↔
      erratumFaceId d.toProd = erratumFaceId d₀.toProd := by
  rw [mem_rotationFaceDarts_iff, erratumSameFace_iff]

/-- The induced subgraph of `erratumGraph` on `{0..9}` is isomorphic to `fig9dChordGraph`
(containing chord `3–6` / `v₄–v₇`), rather than the unchorded Figure 9 `(d)` graph. -/
def erratumGraphInduceFig9dChord :
    erratumGraph.induce (Set.range (fun i : Fin 10 ↦ (⟨i.1, by omega⟩ : Fin 50))) ≃g
      fig9dChordGraph where
  toFun v := ⟨v.1.1, by obtain ⟨x, ⟨i, hi⟩⟩ := v; rw [← congrArg Fin.val hi]; exact i.2⟩
  invFun i := ⟨⟨i.1, by omega⟩, i, rfl⟩
  left_inv v := by obtain ⟨x, ⟨i, hi⟩⟩ := v; exact Subtype.ext (by dsimp)
  right_inv i := by ext; rfl
  map_rel_iff' {u v} := by
    obtain ⟨u, i, rfl⟩ := u
    obtain ⟨v, j, rfl⟩ := v
    change (fig9dChordGraph.Adj i j ↔ erratumGraph.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)
    fin_cases i <;> fin_cases j <;> decide

theorem erratumGraph_induce_not_iso_cor4p3p3pLeft :
    IsEmpty (erratumGraph.induce (Set.range (fun i : Fin 10 ↦ (⟨i.1, by omega⟩ : Fin 50))) ≃g
      cor4p3p3pLeftGraph) := by
  refine ⟨fun e ↦ ?_⟩
  let e' : fig9dChordGraph ≃g cor4p3p3pLeftGraph := erratumGraphInduceFig9dChord.symm.trans e
  have h1 : Fintype.card fig9dChordGraph.edgeSet = 11 := by
    rw [Fintype.card_subtype]
    decide
  have h2 : Fintype.card cor4p3p3pLeftGraph.edgeSet = 10 := by
    rw [Fintype.card_subtype]
    decide
  have heq : Fintype.card fig9dChordGraph.edgeSet = Fintype.card cor4p3p3pLeftGraph.edgeSet :=
    Fintype.card_congr (e'.mapEdgeSet)
  omega

private def erratumPrevStep (p : Fin 50 × Fin 50) : Fin 50 × Fin 50 :=
  (p.2, prevInCycle (erratumNbrs p.2) p.1)

private lemma erratum_face_deg_four_spec {i : Fin 31} {k₀ k₁ k₂ k₃ : ℕ}
    (d₀ d₁ d₂ d₃ : erratumGraph.Dart)
    (hspec : erratumFaceId d₀.toProd = i ∧
      d₀ ≠ d₁ ∧ d₀ ≠ d₂ ∧ d₀ ≠ d₃ ∧ d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃ ∧
      erratumPrevStep d₀.toProd = d₁.toProd ∧
      erratumPrevStep d₁.toProd = d₂.toProd ∧
      erratumPrevStep d₂.toProd = d₃.toProd ∧
      (erratumNbrs d₀.fst).length = k₀ ∧ (erratumNbrs d₁.fst).length = k₁ ∧
      (erratumNbrs d₂.fst).length = k₂ ∧ (erratumNbrs d₃.fst).length = k₃)
    (hall : (List.finRange 50).all (fun u ↦ (erratumNbrs u).all (fun v ↦
      decide (erratumFaceId (u, v) = i ↔
        (u, v) = d₀.toProd ∨ (u, v) = d₁.toProd ∨
        (u, v) = d₂.toProd ∨ (u, v) = d₃.toProd))) = true) :
    let f := rotationFaceOf erratumGraph erratumPlanarRotation.rot d₀
    rotationFaceDegree erratumGraph erratumPlanarRotation.rot f = 4 ∧
    IsFourFaceDeg erratumGraph erratumPlanarRotation.rot f k₀ k₁ k₂ k₃ ∧
    d₀ ∈ rotationFaceDarts erratumGraph erratumPlanarRotation.rot f ∧
    d₁ ∈ rotationFaceDarts erratumGraph erratumPlanarRotation.rot f ∧
    d₂ ∈ rotationFaceDarts erratumGraph erratumPlanarRotation.rot f ∧
    rotationFaceDarts erratumGraph erratumPlanarRotation.rot f = {d₀, d₁, d₂, d₃} := by
  obtain ⟨h0, h01, h02, h03, h12, h13, h23, hs1, hs2, hs3, dk0, dk1, dk2, dk3⟩ := hspec
  have hdarts : rotationFaceDarts erratumGraph erratumPlanarRotation.rot
      (rotationFaceOf erratumGraph erratumPlanarRotation.rot d₀) = {d₀, d₁, d₂, d₃} := by
    ext d
    rw [mem_erratumFaceDarts_iff, h0]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hx := of_decide_eq_true (erratumNbrs_all_true hall d.fst d.snd d.adj)
    simpa [Dart.ext_iff] using hx
  have hdeg : rotationFaceDegree erratumGraph erratumPlanarRotation.rot
      (rotationFaceOf erratumGraph erratumPlanarRotation.rot d₀) = 4 := by
    rw [rotationFaceDegree_def, hdarts]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have step : ∀ a b : erratumGraph.Dart, erratumPrevStep a.toProd = b.toProd →
      rotationFacePerm erratumGraph erratumPlanarRotation.rot a = b := fun a b hab ↦ by
    rw [rotationFacePerm_apply, erratumPlanarRotation_rot]
    exact Dart.ext _ _ hab
  have r1 := step d₀ d₁ hs1
  have r2 := step d₁ d₂ hs2
  have r3 := step d₂ d₃ hs3
  have hd0 : d₀ ∈ rotationFaceDarts erratumGraph erratumPlanarRotation.rot
      (rotationFaceOf erratumGraph erratumPlanarRotation.rot d₀) := by rw [hdarts]; simp
  refine ⟨hdeg, isFourFaceDeg_iff.mpr ⟨hdeg, d₀, hd0, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩,
    hd0, by rw [hdarts]; simp, by rw [hdarts]; simp, hdarts⟩
  · rw [erratumGraph_degree]; exact dk0
  · rw [r1, erratumGraph_degree]; exact dk1
  · rw [r1, r2, erratumGraph_degree]; exact dk2
  · rw [r1, r2, r3, erratumGraph_degree]; exact dk3

private lemma erratum_f4_spec :
    let d₀ : erratumGraph.Dart := ⟨(2, 4), by decide⟩
    let f₄ := rotationFaceOf erratumGraph erratumPlanarRotation.rot d₀
    rotationFaceDegree erratumGraph erratumPlanarRotation.rot f₄ = 4 ∧
    faceThreeVertexCount erratumGraph erratumPlanarRotation.rot f₄ = 0 ∧
    IsFourFourFourFourFace erratumGraph erratumPlanarRotation.rot f₄ ∧
    FaceIncident erratumGraph erratumPlanarRotation.rot 2 f₄ ∧
    FaceIncident erratumGraph erratumPlanarRotation.rot 4 f₄ ∧
    FaceIncident erratumGraph erratumPlanarRotation.rot 7 f₄ := by
  let d₀ : erratumGraph.Dart := ⟨(2, 4), by decide⟩
  let d₁ : erratumGraph.Dart := ⟨(4, 7), by decide⟩
  let d₂ : erratumGraph.Dart := ⟨(7, 3), by decide⟩
  let d₃ : erratumGraph.Dart := ⟨(3, 2), by decide⟩
  obtain ⟨hdeg, h4444, hd0, hd1, hd2, hdarts⟩ :=
    erratum_face_deg_four_spec (i := 4) (k₀ := 4) (k₁ := 4) (k₂ := 4) (k₃ := 4)
      d₀ d₁ d₂ d₃ (by decide) (by decide)
  have hd3_all : ∀ u ∈ ({d₀, d₁, d₂, d₃} : Finset erratumGraph.Dart),
      erratumGraph.degree u.fst ≠ 3 := fun u hu ↦ by
    rcases by simpa using hu with rfl | rfl | rfl | rfl <;>
      (rw [erratumGraph_degree]; decide)
  refine ⟨hdeg, ?_, isFourFourFourFourFace_iff.mpr h4444,
    faceIncident_iff.mpr ⟨d₀, hd0, rfl⟩,
    faceIncident_iff.mpr ⟨d₁, hd1, rfl⟩,
    faceIncident_iff.mpr ⟨d₂, hd2, rfl⟩⟩
  rw [faceThreeVertexCount_def, hdarts, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun d hd ↦ hd3_all d hd

private lemma erratum_f2_light :
    let f₂ := rotationFaceOf erratumGraph erratumPlanarRotation.rot ⟨(10, 2), by decide⟩
    rotationFaceDegree erratumGraph erratumPlanarRotation.rot f₂ = 4 ∧
    IsLightFourFace erratumGraph erratumPlanarRotation.rot f₂ ∧
    FaceIncident erratumGraph erratumPlanarRotation.rot 2 f₂ := by
  let d₀ : erratumGraph.Dart := ⟨(10, 2), by decide⟩
  let d₁ : erratumGraph.Dart := ⟨(2, 1), by decide⟩
  let d₂ : erratumGraph.Dart := ⟨(1, 0), by decide⟩
  let d₃ : erratumGraph.Dart := ⟨(0, 10), by decide⟩
  obtain ⟨hdeg, h4433, _, hd1, _, _⟩ :=
    erratum_face_deg_four_spec (i := 2) (k₀ := 4) (k₁ := 4) (k₂ := 3) (k₃ := 3)
      d₀ d₁ d₂ d₃ (by decide) (by decide)
  exact ⟨hdeg, isLightFourFace_iff.mpr (Or.inl (isFourFourThreeThreeFace_iff.mpr h4433)),
    faceIncident_iff.mpr ⟨d₁, hd1, rfl⟩⟩

private lemma erratum_f8_light :
    let f₈ := rotationFaceOf erratumGraph erratumPlanarRotation.rot ⟨(4, 11), by decide⟩
    rotationFaceDegree erratumGraph erratumPlanarRotation.rot f₈ = 4 ∧
    IsLightFourFace erratumGraph erratumPlanarRotation.rot f₈ ∧
    FaceIncident erratumGraph erratumPlanarRotation.rot 4 f₈ := by
  let d₀ : erratumGraph.Dart := ⟨(4, 11), by decide⟩
  let d₁ : erratumGraph.Dart := ⟨(11, 6), by decide⟩
  let d₂ : erratumGraph.Dart := ⟨(6, 5), by decide⟩
  let d₃ : erratumGraph.Dart := ⟨(5, 4), by decide⟩
  obtain ⟨hdeg, h4433, hd0, _, _, _⟩ :=
    erratum_face_deg_four_spec (i := 8) (k₀ := 4) (k₁ := 4) (k₂ := 3) (k₃ := 3)
      d₀ d₁ d₂ d₃ (by decide) (by decide)
  exact ⟨hdeg, isLightFourFace_iff.mpr (Or.inl (isFourFourThreeThreeFace_iff.mpr h4433)),
    faceIncident_iff.mpr ⟨d₀, hd0, rfl⟩⟩

private lemma erratum_f10_4353 :
    let f₁₀ := rotationFaceOf erratumGraph erratumPlanarRotation.rot ⟨(7, 8), by decide⟩
    rotationFaceDegree erratumGraph erratumPlanarRotation.rot f₁₀ = 4 ∧
    IsFourThreeFiveThreeFace erratumGraph erratumPlanarRotation.rot f₁₀ ∧
    FaceIncident erratumGraph erratumPlanarRotation.rot 7 f₁₀ := by
  let d₀ : erratumGraph.Dart := ⟨(7, 8), by decide⟩
  let d₁ : erratumGraph.Dart := ⟨(8, 12), by decide⟩
  let d₂ : erratumGraph.Dart := ⟨(12, 9), by decide⟩
  let d₃ : erratumGraph.Dart := ⟨(9, 7), by decide⟩
  obtain ⟨hdeg, h4353, hd0, _, _, _⟩ :=
    erratum_face_deg_four_spec (i := 10) (k₀ := 4) (k₁ := 3) (k₂ := 5) (k₃ := 3)
      d₀ d₁ d₂ d₃ (by decide) (by decide)
  exact ⟨hdeg, isFourThreeFiveThreeFace_iff.mpr h4353, faceIncident_iff.mpr ⟨d₀, hd0, rfl⟩⟩

/-- Counterexample witness to the unqualified induced-subgraph step on line 808 of
`2021-10-16.tex`: `erratumGraph` is connected, genus-`0` planar, has `δ ≥ 3`, is `CliqueFree 3`,
satisfies `HasNoNormAdjFourCycle`, and admits a `(4, 4, 4, 4)`-face `(2, 4, 7, 3)` containing
three weak `4`-vertices (`2, 4, 7`) with `7` incident to the `(4, 3, 5, 3)`-face `(7, 8, 12, 9)`,
while `{0..9}` induces `fig9dChordGraph` (with chord `3–6`). -/
theorem erratumGraph_has_4444_with_three_weak_4353 :
    ∃ (f l₀ : RotationFace erratumGraph erratumPlanarRotation.rot) (w₁ w₂ w₃ : Fin 50),
      [w₁, w₂, w₃].Nodup ∧
      IsFourFourFourFourFace erratumGraph erratumPlanarRotation.rot f ∧
      FaceIncident erratumGraph erratumPlanarRotation.rot w₁ f ∧
      FaceIncident erratumGraph erratumPlanarRotation.rot w₂ f ∧
      FaceIncident erratumGraph erratumPlanarRotation.rot w₃ f ∧
      IsWeakFourVertex erratumGraph erratumPlanarRotation.rot w₁ ∧
      IsWeakFourVertex erratumGraph erratumPlanarRotation.rot w₂ ∧
      IsWeakFourVertex erratumGraph erratumPlanarRotation.rot w₃ ∧
      FaceIncident erratumGraph erratumPlanarRotation.rot w₃ l₀ ∧
      IsFourThreeFiveThreeFace erratumGraph erratumPlanarRotation.rot l₀ := by
  let f₄ := rotationFaceOf erratumGraph erratumPlanarRotation.rot ⟨(2, 4), by decide⟩
  let f₂ := rotationFaceOf erratumGraph erratumPlanarRotation.rot ⟨(10, 2), by decide⟩
  let f₈ := rotationFaceOf erratumGraph erratumPlanarRotation.rot ⟨(4, 11), by decide⟩
  let f₁₀ := rotationFaceOf erratumGraph erratumPlanarRotation.rot ⟨(7, 8), by decide⟩
  obtain ⟨hdeg4, hc4, h4444, hi2, hi4, hi7⟩ := erratum_f4_spec
  obtain ⟨_, hl2, hi2_l⟩ := erratum_f2_light
  obtain ⟨_, hl8, hi4_l⟩ := erratum_f8_light
  obtain ⟨_, h4353, hi7_l⟩ := erratum_f10_4353
  have hmin2 : ∀ u : Fin 50, 2 ≤ erratumGraph.degree u := fun u ↦ by
    have := erratumGraph_min_degree u; omega
  have hne2 : f₂ ≠ f₄ := by
    intro h
    have heq := congrArg (faceThreeVertexCount erratumGraph erratumPlanarRotation.rot) h
    have h2 := (faceThreeVertexCount_eq_two_of_isLightFourFace
      erratumGraph_isGraphRotation hmin2 hl2).2
    exact absurd (h2.symm.trans (heq.trans hc4)) (by decide)
  have hne8 : f₈ ≠ f₄ := by
    intro h
    have heq := congrArg (faceThreeVertexCount erratumGraph erratumPlanarRotation.rot) h
    have h2 := (faceThreeVertexCount_eq_two_of_isLightFourFace
      erratumGraph_isGraphRotation hmin2 hl8).2
    exact absurd (h2.symm.trans (heq.trans hc4)) (by decide)
  have hne10 : f₁₀ ≠ f₄ := by
    intro h
    have heq := congrArg (faceThreeVertexCount erratumGraph erratumPlanarRotation.rot) h
    have hl10 : IsLightFourFace erratumGraph erratumPlanarRotation.rot f₁₀ :=
      isLightFourFace_iff.mpr (Or.inr (Or.inr h4353))
    have h2 := (faceThreeVertexCount_eq_two_of_isLightFourFace
      erratumGraph_isGraphRotation hmin2 hl10).2
    exact absurd (h2.symm.trans (heq.trans hc4)) (by decide)
  have hw2 : IsWeakFourVertex erratumGraph erratumPlanarRotation.rot 2 :=
    isWeakFourVertex_iff.mpr
      ⟨by rw [erratumGraph_degree]; decide, f₂, f₄, hne2, hi2_l, hi2, hl2, hdeg4, hc4⟩
  have hw4 : IsWeakFourVertex erratumGraph erratumPlanarRotation.rot 4 :=
    isWeakFourVertex_iff.mpr
      ⟨by rw [erratumGraph_degree]; decide, f₈, f₄, hne8, hi4_l, hi4, hl8, hdeg4, hc4⟩
  have hw7 : IsWeakFourVertex erratumGraph erratumPlanarRotation.rot 7 :=
    isWeakFourVertex_iff.mpr ⟨by rw [erratumGraph_degree]; decide, f₁₀, f₄, hne10, hi7_l, hi7,
      isLightFourFace_iff.mpr (Or.inr (Or.inr h4353)), hdeg4, hc4⟩
  exact ⟨f₄, f₁₀, 2, 4, 7, by decide, h4444, hi2, hi4, hi7, hw2, hw4, hw7, hi7_l, h4353⟩

end ErratumWitness

end Papers.arxiv_2201_12028

